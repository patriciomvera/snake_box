import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 57349) (lf 57349)) (lf 11476967587) (lf 69823350956079) (lf 7047258153)) (node (node (lf 24740957888517) (lf 10201096216) (lf 24740957888517) (lf 24740957888517)) (lf 10920940892388331929608) (lf 8486466157489704943750) (lf 13577312604388730732592)) (node (node (lf 99516339658901) (lf 105565196386356) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 132505178546321) (lf 3547567)) (node (node (lf 121508719730837) (lf 15302418532) (lf 121508719730837) (lf 121508719730837)) (lf 103366241058964) (lf 123160269275294) (lf 3440955))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (lf 55528894275589) (lf 35738356162593) (lf 1080992019110461640)) (node (node (lf 1302673) (lf 10469457948) (lf 1302673) (lf 1302673)) (lf 8560118009301034107016) (lf 647245) (lf 1040503)) (node (node (lf 118208171548823) (lf 13087719478) (lf 118208171548823) (lf 118208171548823)) (lf 62125695639569) (lf 5839052823) (lf 3293463)) (node (node (lf 10805829783) (lf 688207) (lf 10805829783) (lf 10805829783)) (lf 104465886920854) (lf 106993846205060452603936802) (lf 3260743))) (node (node (node (lf 13221666949) (lf 12214919222) (lf 13221666949) (lf 13221666949)) (lf 125906229436549) (lf 141300197695649) (lf 13429734148749317144652)) (node (node (lf 5436219409) (lf 100066832859176) (lf 5436219409) (lf 5436219409)) (lf 59926672416805) (lf 7315497029) (lf 17248919773)) (node (node (lf 88520954912905) (lf 1695802) (lf 88520954912905) (lf 88520954912905)) (lf 132504104607913) (lf 712729) (lf 3227943)) (node (node (lf 53330676293661) (lf 15301640276) (lf 53330676293661) (lf 53330676293661)) (lf 11584825526706189451290) (lf 129757741613220) (lf 3244383))) (node (node (node (lf 22541666230281) (lf 15033491552) (lf 22541666230281) (lf 22541666230281)) (lf 96218610196643) (lf 46734143692805) (lf 62129856897071)) (node (node (lf 10403111059) (lf 100067101294636) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488437388) (lf 909391) (lf 3187075)) (node (node (lf 87421711769747) (lf 125357211287616) (lf 87421711769747) (lf 87421711769747)) (lf 1482805) (lf 53332555767837) (lf 3522861)) (node (node (lf 123708011454621) (lf 131956831289446) (lf 123708011454621) (lf 123708011454621)) (lf 12953559221) (lf 130857387475110) (lf 3178857)))) (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29139809902627) (lf 69823216705591) (lf 7047028777)) (node (node (lf 95118293082253) (lf 13892780056) (lf 95118293082253) (lf 95118293082253)) (lf 128104447402149) (lf 4899512329) (lf 9445818464107210014896)) (node (node (lf 810733704834072708) (lf 12080242740) (lf 810733704834072708) (lf 810733704834072708)) (lf 26941189365801) (lf 5839167571) (lf 3326217)) (node (node (lf 8117414157133615939724) (lf 16107724912) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 65424633159703) (lf 12986944728738600452128) (lf 3375425))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 11806208975238779502624) (lf 7449976939)) (node (node (lf 1433735) (lf 109961632350236) (lf 1433735) (lf 1433735)) (lf 58827831877675) (lf 745551) (lf 8523800679)) (node (node (lf 6715326495144419672198) (lf 12214501430) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97318524526761) (lf 122060220711062) (lf 3293467)) (node (node (lf 12819095707) (lf 15033172047) (lf 12819095707) (lf 12819095707)) (lf 106115288719529) (lf 55531981545509) (lf 3195211))) (node (node (node (lf 188423) (lf 12886007872) (lf 188423) (lf 188423)) (lf 8412526040113556504708) (lf 9445602264933595545760) (lf 132507057823917)) (node (node (lf 10805715081) (lf 13087604776) (lf 10805715081) (lf 10805715081)) (lf 90673421184014633310388236) (lf 15906513101) (lf 1720444884563640414)) (node (node (lf 828750302635278484) (lf 15301640250) (lf 828750302635278484) (lf 828750302635278484)) (lf 8855234388183685070992) (lf 696393) (lf 3375401)) (node (node (lf 87046200935750735069642768) (lf 123159664394326) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738222026797) (lf 61029942616103) (lf 3342687))) (node (node (node (lf 92918464454789) (lf 15436144742) (lf 92918464454789) (lf 92918464454789)) (lf 127005338443943) (lf 125907840344261) (lf 110620845065368920025317422)) (node (node (lf 29139004465171) (lf 109962706092076) (lf 29139004465171) (lf 29139004465171)) (lf 7449485359) (lf 1958095) (lf 3252619)) (node (node (lf 1286173) (lf 13422362691) (lf 1286173) (lf 1286173)) (lf 1387141674136125460) (lf 15101305037) (lf 3375413)) (node (lf 123708011454609) (lf 103915996946589) (lf 57731273498697) (lf 3162479)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 69823216672799) (lf 128108608659625)) (node (node (lf 918820095555379332) (lf 125354526933016) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318121808009) (lf 114912455614601) (lf 9445818463007429755056)) (node (node (lf 30238650343447) (lf 123157382692916) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605737) (lf 5704933445) (lf 3244303)) (node (node (lf 2214846491) (lf 13893173320) (lf 2214846491) (lf 2214846491)) (lf 11437512780695877238806) (lf 1153045214564941984) (lf 3522881))) (node (node (node (lf 9463472261) (lf 10470088732) (lf 9463472261) (lf 9463472261)) (lf 95119098552453) (lf 106115691421857) (lf 1941613)) (node (node (lf 927837191354318982) (lf 117658213859356) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994736881380318601250) (lf 876635) (lf 7986667575)) (node (node (lf 1677910037) (lf 126456051843126) (lf 1677910037) (lf 1677910037)) (lf 132503030849705) (lf 122060220711062) (lf 3473693)) (node (node (lf 8191210140627843104918) (lf 15435874383) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288703129) (lf 13134550210374361710628) (lf 3244369))) (node (node (node (lf 1237127) (lf 1695751) (lf 1237127) (lf 1237127)) (lf 30239724216359) (lf 565315) (lf 15906676941)) (node (node (lf 14027202705) (lf 11274977320) (lf 14027202705) (lf 14027202705)) (lf 130304007577765) (lf 15906611405) (lf 14093884494345342271550)) (node (node (lf 1269787) (lf 12885450816) (lf 1269787) (lf 1269787)) (lf 3959857203) (lf 794649) (lf 3522857)) (node (node (lf 106113677910169) (lf 14362329174) (lf 106113677910169) (lf 106113677910169)) (lf 33539064438813) (lf 108203214782563847118569510) (lf 3309923))) (node (node (node (lf 92919001391241) (lf 1106046) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 918844288368394372) (lf 131957436039342)) (node (node (lf 29139004465157) (lf 117659287601196) (lf 29139004465157) (lf 29139004465157)) (lf 11879702699) (lf 62128917192721) (lf 3318163)) (node (node (lf 51131384602653) (lf 1695939) (lf 51131384602653) (lf 51131384602653)) (lf 103916265447589) (lf 1826911) (lf 3506485)) (node (lf 8265006124671624741008) (lf 864795044384964764) (lf 62129454243881) (lf 3309935)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 55528894308389) (lf 105565935550622) (lf 132506789388489)) (node (node (lf 647199) (lf 92369446043676) (lf 647199) (lf 647199)) (lf 8560118009301034123428) (lf 8560226109437932765320) (lf 811091)) (node (node (lf 84023517438318590189256710) (lf 12080627764) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62126769446957) (lf 1761367) (lf 3358995)) (node (node (lf 6375596059) (lf 125357748158536) (lf 6375596059) (lf 6375596059)) (lf 104465954168998) (lf 6913040483) (lf 3227973))) (node (node (node (lf 10000375941) (lf 11543830572) (lf 10000375941) (lf 10000375941)) (lf 125905424130181) (lf 106115557171377) (lf 62129722662989)) (node (node (lf 3288473609) (lf 131951865233436) (lf 3288473609) (lf 3288473609)) (lf 1417261) (lf 13826097346) (lf 2105533)) (node (node (lf 84122774184073) (lf 548922) (lf 84122774184073) (lf 84122774184073)) (lf 106114751766673) (lf 5839167513) (lf 3277089)) (node (node (lf 35736342749209) (lf 1032271) (lf 35736342749209) (lf 35736342749209)) (lf 33539064422427) (lf 130307497435301) (lf 3424597))) (node (node (node (lf 13745036271621) (lf 1106004) (lf 13745036271621) (lf 13745036271621)) (lf 56628540203047) (lf 1614019) (lf 1957999)) (node (node (lf 1812111379) (lf 126455112319016) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486564) (lf 1695823) (lf 17248821441)) (node (node (lf 50031738707987) (lf 13893107776) (lf 50031738707987) (lf 50031738707987)) (lf 3691405347) (lf 6376087579) (lf 3375405)) (node (node (lf 106113677893785) (lf 15033417824) (lf 106113677893785) (lf 106113677893785)) (lf 33538661785629) (lf 130857454854310) (lf 3457381))) (node (node (node (lf 6198790635083801870468) (lf 98966247473176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727649128487) (lf 98531217821735768159698950) (lf 13577312605488510992464)) (node (node (lf 86321931657363) (lf 131952938975276) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 132506252353741) (lf 3449251)) (node (node (lf 121506572230797) (lf 14362894422) (lf 121506572230797) (lf 121506572230797)) (lf 846777897163456660) (lf 69825364451359) (lf 3424567)) (node (lf 2886000675) (lf 35738356244511) (lf 7584161893) (lf 3441009))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (lf 11476983971) (lf 69823350956063) (lf 7584161865)) (node (node (lf 42334217805837) (lf 13087473688) (lf 42334217805837) (lf 42334217805837)) (lf 10920940892388331913224) (lf 1646665) (lf 141303419314385)) (node (node (lf 99516071190661) (lf 12080144436) (lf 99516071190661) (lf 99516071190661)) (lf 16040583343) (lf 132506252353681) (lf 3383707)) (node (node (lf 6936696433977169445004) (lf 15435874371) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1499191) (lf 122609909481630) (lf 3522875))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (lf 95119098552483) (lf 11806208975238779502624) (lf 1080992019110461608)) (node (node (lf 1433745) (lf 105563585773596) (lf 1433745) (lf 1433745)) (lf 1400875) (lf 630851) (lf 974951)) (node (node (lf 118209782161559) (lf 109963377180726) (lf 118209782161559) (lf 118209782161559)) (lf 62126769446929) (lf 52232641372183) (lf 3195163)) (node (node (lf 12819112095) (lf 1695828) (lf 12819112095) (lf 12819112095)) (lf 106115288719541) (lf 1876069) (lf 3342663))) (node (node (node (lf 13221798021) (lf 475143) (lf 13221798021) (lf 13221798021)) (lf 6641602578041397330052) (lf 141300197630113) (lf 13429720636300764741676)) (node (node (lf 10805715085) (lf 11274764328) (lf 10805715085) (lf 10805715085)) (lf 59927477723173) (lf 7315628109) (lf 17248919741)) (node (node (lf 101715631349909) (lf 688186) (lf 101715631349909) (lf 101715631349909)) (lf 132503030800529) (lf 6510256201) (lf 3260711)) (node (node (lf 35736342700049) (lf 15435874388) (lf 35736342700049) (lf 35736342700049)) (lf 11584834533905444192282) (lf 1062977070777794724) (lf 3277151))) (node (node (node (lf 40134926082057) (lf 15301640199) (lf 40134926082057) (lf 40134926082057)) (lf 100616656707747) (lf 55531042086981) (lf 69826572574767)) (node (node (lf 84672462880915) (lf 11543199788) (lf 84672462880915) (lf 84672462880915)) (lf 3288719403) (lf 1712335) (lf 3195139)) (node (node (lf 10604478619) (lf 126456722931776) (lf 10604478619) (lf 10604478619)) (lf 33538661720085) (lf 53332555702301) (lf 3178801)) (node (node (lf 106113677861009) (lf 15436071014) (lf 106113677861009) (lf 106113677861009)) (lf 106115557073053) (lf 1908841) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (lf 55528088969251) (lf 69823216705583) (lf 108807456308923179341512744)) (node (node (lf 95118293049477) (lf 10201235480) (lf 95118293049477) (lf 95118293049477)) (lf 101716705222823) (lf 99135754491495030974873608) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 13893009460) (lf 1237015) (lf 1237015)) (lf 35737416622125) (lf 6107603027) (lf 3178765)) (node (node (lf 8117414155484147122316) (lf 1032259) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11437260579116744491030) (lf 123710025113761) (lf 3408193))) (node (node (node (lf 4630683653) (lf 10200743943) (lf 4630683653) (lf 4630683653)) (lf 125905692565667) (lf 1441187619047604256) (lf 7315742763)) (node (node (lf 1433759) (lf 10469629980) (lf 1433759) (lf 1433759)) (lf 10994520702001000833058) (lf 876623) (lf 8523800663)) (node (node (lf 7895918115861830975622) (lf 117659958689846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751783085) (lf 14899929238) (lf 3375389)) (node (node (lf 12819095703) (lf 15034081376) (lf 12819095703) (lf 12819095703)) (lf 106115288719513) (lf 13134568226422340206660) (lf 3244363))) (node (node (node (lf 319495) (lf 1597575) (lf 319495) (lf 319495)) (lf 1368103) (lf 9445602264933595480224) (lf 16175177933)) (node (node (lf 11879456905) (lf 109962437656616) (lf 11879456905) (lf 11879456905)) (lf 90673421238059478307602444) (lf 14832738501) (lf 1720444884563640382)) (node (node (lf 828746454143238280) (lf 15435874362) (lf 828746454143238280) (lf 828746454143238280)) (lf 8855301943827497320592) (lf 5704851481) (lf 3408169)) (node (node (lf 88521357631641) (lf 125358687682646) (lf 88521357631641) (lf 88521357631641)) (lf 35738222026781) (lf 108203214782563847118798918) (lf 3408225))) (node (node (node (lf 92919001325701) (lf 16107044871) (lf 92919001325701) (lf 92919001325701)) (lf 127005875314855) (lf 112713432342661) (lf 110621361574202983892762670)) (node (node (lf 46732801122323) (lf 11543371820) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 1712209) (lf 3260675)) (node (node (lf 18143888236565) (lf 13423370312) (lf 18143888236565) (lf 18143888236565)) (lf 1387137825643986964) (lf 15101304989) (lf 3391797)) (node (lf 7084274890716363292816) (lf 12685058221) (lf 57731273498665) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (lf 24741763391493) (lf 106115691372719) (lf 132506789404873)) (node (node (lf 253969) (lf 126454038577176) (lf 253969) (lf 253969)) (lf 128105521160357) (lf 128106595147913) (lf 974947)) (node (node (lf 47832447000599) (lf 125356405981236) (lf 47832447000599) (lf 47832447000599)) (lf 26941055115281) (lf 5704933397) (lf 3260687)) (node (node (lf 2214846487) (lf 13422461000) (lf 2214846487) (lf 2214846487)) (lf 11437512784544503480342) (lf 9445746397716005126304) (lf 3547567))) (node (node (node (lf 10000343173) (lf 11274616839) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 141300197744825) (lf 62129722712165)) (node (node (lf 1187857) (lf 123155772080156) (lf 1187857) (lf 1187857)) (lf 96218878664867) (lf 12175328519692063703106) (lf 25233899624)) (node (node (lf 2214797335) (lf 131953610063926) (lf 2214797335) (lf 2214797335)) (lf 132504104607919) (lf 6510272597) (lf 3440927)) (node (node (lf 1318945) (lf 15436734566) (lf 1318945) (lf 1318945)) (lf 101716973658265) (lf 13134568224772871192612) (lf 3342673))) (node (node (node (lf 1368199) (lf 1105999) (lf 1368199) (lf 1368199)) (lf 56628003282983) (lf 581699) (lf 15906676909)) (node (node (lf 7674638256168252833928) (lf 117659019165736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130304812916909) (lf 14832738445) (lf 14093884494345342271550)) (node (node (lf 32437673631771) (lf 13087801408) (lf 32437673631771) (lf 32437673631771)) (lf 3557187619) (lf 598041) (lf 3195179)) (node (node (lf 123705863954585) (lf 125359358771296) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977645) (lf 128108608413863) (lf 3375461))) (node (node (node (lf 110511187435657) (lf 85772107743256) (lf 110511187435657) (lf 110511187435657)) (lf 8486285992611741450374) (lf 1026932878448541828) (lf 131407076245678)) (node (node (lf 46731190509573) (lf 123156845821996) (lf 46731190509573) (lf 46731190509573)) (lf 11879702695) (lf 101553310987325458780586000) (lf 3326211)) (node (node (lf 51131384569877) (lf 688195) (lf 51131384569877) (lf 51131384569877)) (lf 103916265447573) (lf 69825498701915) (lf 3522869)) (node (lf 1335331) (lf 1564735) (lf 7047274569) (lf 3342703)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528088969221) (lf 105565935485086) (lf 132506789388457)) (node (node (lf 647215) (lf 94568469331996) (lf 647215) (lf 647215)) (lf 8560081976655523119240) (lf 1044945627757707400) (lf 811059)) (node (node (lf 100615582834835) (lf 12214288438) (lf 100615582834835) (lf 100615582834835)) (lf 62125695672337) (lf 5839151127) (lf 3211543)) (node (node (lf 4228112407) (lf 126457259802696) (lf 4228112407) (lf 4228112407)) (lf 104465954168982) (lf 7181475939) (lf 3293509))) (node (node (node (lf 11074117765) (lf 12080021511) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 106115557171361) (lf 62129722662957)) (node (node (lf 5435957257) (lf 10470015004) (lf 5435957257) (lf 5435957257)) (lf 26941055131685) (lf 1679437) (lf 1941725)) (node (node (lf 101715094462613) (lf 1597498) (lf 101715094462613) (lf 101715094462613)) (lf 132504104607917) (lf 6510272585) (lf 3359011)) (node (node (lf 53330676293663) (lf 1695870) (lf 53330676293663) (lf 53330676293663)) (lf 34638576050203) (lf 129757943210180) (lf 3473749))) (node (node (node (lf 22541129293829) (lf 14362001415) (lf 22541129293829) (lf 22541129293829)) (lf 88858040197222780681601030) (lf 1630403) (lf 62129856929895)) (node (node (lf 1812127763) (lf 131952670539816) (lf 1812127763) (lf 1812127763)) (lf 8707655931444491223180) (lf 663631) (lf 141303419248833)) (node (node (lf 10404224882845128286226) (lf 12885590080) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3691405331) (lf 6107586587) (lf 3391789)) (node (node (lf 123705863938201) (lf 126459138850916) (lf 123705863938201) (lf 123705863938201)) (lf 11658630518499585720364) (lf 1071984270166769830) (lf 3359079))) (node (node (node (lf 7379382255801213173892) (lf 100065759117336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10920940892388331929636) (lf 127008023060679) (lf 13577312605488510992432)) (node (node (lf 99516071190675) (lf 11543756844) (lf 99516071190675) (lf 99516071190675)) (lf 12819226795) (lf 123709085556881) (lf 3482023)) (node (node (lf 121508719730843) (lf 15033172035) (lf 121508719730843) (lf 121508719730843)) (lf 103366442524836) (lf 69825364418591) (lf 3522871)) (node (lf 6644097059) (lf 69823350956091) (lf 62129454227529) (lf 3457393))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 286725) (lf 286725)) (lf 93469629776035) (lf 34638576148527) (lf 7584161833)) (node (node (lf 9887797112474236461060) (lf 109961363914776) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318121824421) (lf 40136939708425) (lf 141303419314353)) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (lf 8781505959783715651750) (lf 8855378520966094717072) (lf 3211529)) (node (node (lf 8117288054694580748428) (lf 15436636262) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 30239992635415) (lf 1843297) (lf 3244349))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (lf 99517145063587) (lf 1441187619047702576) (lf 1080992019110232232)) (node (node (lf 1695889) (lf 10469531676) (lf 1695889) (lf 1695889)) (lf 32438747504683) (lf 745549) (lf 974935)) (node (node (lf 118209782145171) (lf 12214460470) (lf 118209782145171) (lf 118209782145171)) (lf 91880723694654925561987088) (lf 122609976533143) (lf 3244315)) (node (node (lf 14966595743) (lf 14362001487) (lf 14966595743) (lf 14966595743)) (lf 101717107974313) (lf 59930162520133) (lf 3490121))) (node (node (node (lf 7231862348606289805445) (lf 1105978) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412490009117514285188) (lf 7121298999747529801888) (lf 16175177957)) (node (node (lf 11879456909) (lf 105564391079976) (lf 11879456909) (lf 11879456909)) (lf 90671650296583557193433100) (lf 14027432133) (lf 140753327849660)) (node (node (lf 6789122479188201341064) (lf 14362001466) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132504104607889) (lf 794709) (lf 3309863)) (node (node (lf 53330676293657) (lf 16107044948) (lf 53330676293657) (lf 53330676293657)) (lf 1548349) (lf 1892455) (lf 3293535))) (node (node (node (lf 79790579942186610048679940) (lf 15301927012) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127004935774371) (lf 55531042021381) (lf 69826438324327)) (node (node (lf 1220629) (lf 105564659515436) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 1695943) (lf 3219847)) (node (node (lf 10470252690) (lf 131954281152576) (lf 10470252690) (lf 10470252690)) (lf 11363464594523139899412) (lf 51132995575837) (lf 3260721)) (node (node (lf 123705863905425) (lf 16107159664) (lf 123705863905425) (lf 123705863905425)) (lf 12953559213) (lf 62129454243941) (lf 3195245)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (lf 29140078338083) (lf 69823216705567) (lf 132506789404901)) (node (node (lf 112711552966797) (lf 117657945423896) (lf 112711552966797) (lf 112711552966797)) (lf 97318121824393) (lf 128106595147973) (lf 9445818464107209818288)) (node (node (lf 17044108140563) (lf 12080283700) (lf 17044108140563) (lf 17044108140563)) (lf 35737416622121) (lf 5704933395) (lf 3162383)) (node (node (lf 8117414157133615890572) (lf 1597566) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11437512784544503578662) (lf 1153045214564942032) (lf 3440961))) (node (node (node (lf 4630814725) (lf 10201653272) (lf 4630814725) (lf 4630814725)) (lf 125906229436579) (lf 1441187618913386528) (lf 7449960547)) (node (node (lf 1695903) (lf 13892812828) (lf 1695903) (lf 1695903)) (lf 10994736874783114616866) (lf 745539) (lf 8523800631)) (node (node (lf 7896026205551422750854) (lf 123157516910646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132503030849709) (lf 14430027926) (lf 3391773)) (node (node (lf 14966579351) (lf 15301640271) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 13134568226422340206628) (lf 3260747))) (node (node (node (lf 581639) (lf 13422362631) (lf 581639) (lf 581639)) (lf 25841275035683) (lf 9445602264933327044768) (lf 16175177901)) (node (node (lf 11879587985) (lf 11274936360) (lf 11879587985) (lf 11879587985)) (lf 103915728511141) (lf 15906480325) (lf 1720444884563509310)) (node (node (lf 828750302635278472) (lf 16107044922) (lf 828750302635278472) (lf 828750302635278472)) (lf 8855301943827497287824) (lf 696345) (lf 3424553)) (node (node (lf 106113677910173) (lf 126458199326806) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504365) (lf 108203214782563847118798886) (lf 3490145))) (node (node (node (lf 110511187370117) (lf 16107233392) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298467) (lf 125907571875973) (lf 132507192058031)) (node (node (lf 29139004497941) (lf 13892943916) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 62128917192781) (lf 3285391)) (node (node (lf 51131384569883) (lf 1695811) (lf 51131384569883) (lf 51131384569883)) (lf 11363464594523139899412) (lf 14832738461) (lf 3424565)) (node (lf 8264866511433774596240) (lf 12685058205) (lf 7584161895) (lf 3244399)))) (node (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (lf 55528357437477) (lf 106115691372703) (lf 132506789404841)) (node (node (lf 385041) (lf 131951596797976) (lf 385041) (lf 385041)) (lf 128104984289417) (lf 1044949476249747652) (lf 974931)) (node (node (lf 47832446984211) (lf 126455917625396) (lf 47832446984211) (lf 47832446984211)) (lf 62125695672361) (lf 46734814781461) (lf 3293455)) (node (node (lf 4228128799) (lf 117661166649416) (lf 4228128799) (lf 4228128799)) (lf 105015642742935) (lf 1153045214564843680) (lf 3178821))) (node (node (node (lf 11074084997) (lf 11275395112) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 141300197744817) (lf 62129722712109)) (node (node (lf 1140957193) (lf 125354795368476) (lf 1140957193) (lf 1140957193)) (lf 11678351531) (lf 1695949) (lf 2105581)) (node (node (lf 2214797333) (lf 12214845494) (lf 2214797333) (lf 2214797333)) (lf 106114751766697) (lf 5839167561) (lf 3178785)) (node (node (lf 18144022470681) (lf 16107044943) (lf 18144022470681) (lf 18144022470681)) (lf 106115288604825) (lf 13134568226422339960868) (lf 3195219))) (node (node (node (lf 1630343) (lf 1695879) (lf 1630343) (lf 1630343)) (lf 56628540153895) (lf 680003) (lf 15906480301)) (node (node (lf 1204243) (lf 123156577386536) (lf 1204243) (lf 1204243)) (lf 130304007577741) (lf 15906480269) (lf 17248952545)) (node (node (lf 32437539397651) (lf 109964048269376) (lf 32437539397651) (lf 32437539397651)) (lf 3557187603) (lf 6241869851) (lf 3260715)) (node (node (lf 123708011454623) (lf 126458870415456) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977629) (lf 131407143297191) (lf 3391845))) (node (node (node (lf 110512261177481) (lf 92369177608216) (lf 110512261177481) (lf 110512261177481)) (lf 8486322024707295297670) (lf 1630279) (lf 1974385)) (node (node (lf 46732801187861) (lf 125355869110316) (lf 46732801187861) (lf 46732801187861)) (lf 12819243183) (lf 123709085556937) (lf 3350935)) (node (node (lf 85835946946058649289785356) (lf 1597524) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 101716973625493) (lf 69825498701911) (lf 3359031)) (node (lf 2617548835) (lf 35738356244535) (lf 7047274537) (lf 3375473)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 29140078338053) (lf 105015575691422) (lf 128108474212521)) (node (node (lf 9961593105864873607174) (lf 98966515908636) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118005452542083208) (lf 1044949476249747592) (lf 679987)) (node (node (lf 118207768879251) (lf 105565330604086) (lf 118207768879251) (lf 118207768879251)) (lf 35737416572945) (lf 6376054855) (lf 3227927)) (node (node (lf 6375596055) (lf 131954818023496) (lf 6375596055) (lf 6375596055)) (lf 101167352037526) (lf 6778806307) (lf 3211591))) (node (node (node (lf 13221601413) (lf 12080701492) (lf 13221601413) (lf 13221601413)) (lf 125906229502117) (lf 106115557105825) (lf 62129722466349)) (node (node (lf 3288604689) (lf 94569274638376) (lf 3288604689) (lf 3288604689)) (lf 59926672416811) (lf 5436448837) (lf 1941693)) (node (node (lf 88520954929289) (lf 13422362682) (lf 88520954929289) (lf 88520954929289)) (lf 132503030833297) (lf 794711) (lf 3162407)) (node (node (lf 35736342732825) (lf 14362001492) (lf 35736342732825) (lf 35736342732825)) (lf 11584834534455804051498) (lf 129757943210148) (lf 3490133))) (node (node (node (lf 40133315338245) (lf 14362402902) (lf 40133315338245) (lf 40133315338245)) (lf 88859811084653856798556166) (lf 1613893) (lf 69826572574827)) (node (node (lf 82814444134824463330082835) (lf 11275321384) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488486540) (lf 647239) (lf 141303352131776)) (node (node (lf 10404368998033204142098) (lf 117660629778496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959840803) (lf 1810525) (lf 3440941)) (node (node (lf 106113677893777) (lf 131956697071716) (lf 106113677893777) (lf 106113677893777)) (lf 106115557138605) (lf 127558852591782) (lf 3424615))) (node (node (node (lf 7379454313395251101828) (lf 10201022488) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 89464347790445215167578120) (lf 7896134315035445444742) (lf 111225344864161882050265136)) (node (node (lf 99516339626131) (lf 100067638165556) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 132506252353737) (lf 3490053)) (node (node (lf 88521223348365) (lf 15033983072) (lf 88521223348365) (lf 88521223348365)) (lf 103366442524820) (lf 105784551419033653416149022) (lf 3359035)) (node (lf 87650737709102135901454371) (lf 35738356211759) (lf 62129454227497) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3539315) (lf 548869) (lf 548869)) (lf 1351717) (lf 34638576148511) (lf 62129453998121)) (node (node (lf 86321394720901) (lf 10201194520) (lf 86321394720901) (lf 86321394720901)) (lf 101716168335525) (lf 44535120437257) (lf 9445818464107210014928)) (node (node (lf 702645114753925252) (lf 109963242962996) (lf 702645114753925252) (lf 702645114753925252)) (lf 1450033) (lf 8855446076609906966672) (lf 3227913)) (node (node (lf 8117414157133615939732) (lf 16107044931) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638307581975) (lf 6510338081) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (lf 125905424130211) (lf 1441187619047702560) (lf 1080992018976014504)) (node (node (lf 1302663) (lf 13087506460) (lf 1302663) (lf 1302663)) (lf 32438613270563) (lf 876621) (lf 974903)) (node (node (lf 118209782210711) (lf 13893025846) (lf 118209782210711) (lf 118209782210711)) (lf 91882494582086001678942224) (lf 14899929286) (lf 3277083)) (node (node (lf 10671579287) (lf 14362992726) (lf 10671579287) (lf 10671579287)) (lf 101717107974297) (lf 59930162520101) (lf 3162443))) (node (node (node (lf 73735) (lf 12885426183) (lf 73735) (lf 73735)) (lf 8412526037914533249156) (lf 9445602264933595545776) (lf 132507057823949)) (node (node (lf 14026940557) (lf 11274838056) (lf 14026940557) (lf 14026940557)) (lf 90673421238059478307651620) (lf 14832771277) (lf 69826438225983)) (node (node (lf 720660063086346376) (lf 15033172026) (lf 720660063086346376) (lf 720660063086346376)) (lf 7084346957107568115856) (lf 6510256153) (lf 3326247)) (node (node (lf 53330676293649) (lf 1032276) (lf 53330676293649) (lf 53330676293649)) (lf 35738222026805) (lf 57731273482279) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 15435874311) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 100617059377319) (lf 97926090784102505085681668) (lf 69826438291503)) (node (node (lf 29138736029715) (lf 13087637548) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 1827023) (lf 3227907)) (node (node (lf 10604470418) (lf 12885934144) (lf 10604470418) (lf 10604470418)) (lf 1387141674136125476) (lf 12839366271999406669900) (lf 3326257)) (node (lf 123708011454617) (lf 12953559197) (lf 7047274597) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (lf 55528894275619) (lf 69823216672815) (lf 128108608659657)) (node (node (lf 774704907479523460) (lf 123155503644696) (lf 774704907479523460) (lf 774704907479523460)) (lf 128105521160359) (lf 110514274869385) (lf 9445818464106941382832)) (node (node (lf 30238247673875) (lf 117659824472116) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446959) (lf 102157552558725185994768402) (lf 3211535)) (node (node (lf 1302559) (lf 13422420040) (lf 1302559) (lf 1302559)) (lf 11437512784544503578646) (lf 1013431976714698912) (lf 3473729))) (node (node (node (lf 78582687194285503361908741) (lf 10469212167) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517413531813) (lf 106115691421873) (lf 7449960491)) (node (node (lf 1695919) (lf 10469670940) (lf 1695919) (lf 1695919)) (lf 10994736881380318609451) (lf 876611) (lf 7986798647)) (node (node (lf 1253401) (lf 125356540198966) (lf 1253401) (lf 1253401)) (lf 106114751783081) (lf 122060220711062) (lf 3440925)) (node (node (lf 14966841503) (lf 15302516836) (lf 14966841503) (lf 14966841503)) (lf 106115288703145) (lf 107598382910851810972958756) (lf 3342667))) (node (node (node (lf 1122439) (lf 13422878792) (lf 1122439) (lf 1122439)) (lf 30239321546787) (lf 9445602263833815416992) (lf 132507057627309)) (node (node (lf 14027071633) (lf 13892911144) (lf 14027071633) (lf 14027071633)) (lf 97318390243469) (lf 13758931085) (lf 1720444884026638398)) (node (node (lf 828750302635262088) (lf 1032250) (lf 828750302635262088) (lf 828750302635262088)) (lf 3691421747) (lf 794697) (lf 3457321)) (node (node (lf 123705863954589) (lf 131955757547606) (lf 123705863954589) (lf 123705863954589)) (lf 33539064504349) (lf 108203214755541699262988326) (lf 3514795))) (node (node (node (lf 110512261111941) (lf 1032199) (lf 110512261111941) (lf 110512261111941)) (lf 127005875364007) (lf 125907840311429) (lf 131957436235982)) (node (node (lf 46732801155093) (lf 11543412780) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 62128917192777) (lf 3293443)) (node (node (lf 33537319477269) (lf 1597519) (lf 33537319477269) (lf 33537319477269)) (lf 1387141674136010772) (lf 123160135041180) (lf 3473717)) (node (lf 8265006124671624773776) (lf 12684992669) (lf 62129454243913) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (lf 29139809902597) (lf 105565935550638) (lf 128108608430249)) (node (node (lf 647185) (lf 10201579544) (lf 647185) (lf 647185)) (lf 6789194545579406164104) (lf 936859236700815496) (lf 974899)) (node (node (lf 84022336846697872777953286) (lf 131953475846196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737416605713) (lf 12544200348022960848916) (lf 3326223)) (node (node (lf 6375612447) (lf 123158724870216) (lf 6375612447) (lf 6375612447)) (lf 855785096552431766) (lf 1153045214430625952) (lf 3195205))) (node (node (node (lf 13221568645) (lf 11543085063) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 141300197744801) (lf 59930565189677)) (node (node (lf 2214731785) (lf 126454307012636) (lf 2214731785) (lf 2214731785)) (lf 11678343330) (lf 1679555) (lf 2105565)) (node (node (lf 88520954929301) (lf 12885426234) (lf 88520954929301) (lf 88520954929301)) (lf 132503030833321) (lf 712789) (lf 3244321)) (node (node (lf 35736342749213) (lf 16107823216) (lf 35736342749213) (lf 35736342749213)) (lf 34638710399003) (lf 130307766132901) (lf 3391829))) (node (node (node (lf 1122313) (lf 688135) (lf 1122313) (lf 1122313)) (lf 56628540137507) (lf 811075) (lf 1080994217999302828)) (node (node (lf 1543675923) (lf 125355600674856) (lf 1543675923) (lf 1543675923)) (lf 6936768500368374268044) (lf 8707854109071898083468) (lf 17248952513)) (node (node (lf 50031738724379) (lf 12885549120) (lf 50031738724379) (lf 50031738724379)) (lf 3959873587) (lf 6376087635) (lf 3309867)) (node (node (lf 88521223381137) (lf 131956428636256) (lf 88521223381137) (lf 88521223381137)) (lf 35738221912093) (lf 130857454854342) (lf 3424613))) (node (node (node (lf 110512261243017) (lf 94568200896536) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 98530627489893313900199942) (lf 62129856913457)) (node (node (lf 46732801122309) (lf 126455380754476) (lf 46732801122309) (lf 46732801122309)) (lf 16040468655) (lf 132505178579145) (lf 3416479)) (node (node (lf 85837127663781805736230924) (lf 14362001475) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103915996881045) (lf 69825498701855) (lf 3408183)) (node (lf 2885984291) (lf 35738356244527) (lf 57731273269289) (lf 3408241)))) (node (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (lf 55528894341157) (lf 1581121) (lf 132506789159081)) (node (node (lf 1187975) (lf 100066027552796) (lf 1187975) (lf 1187975)) (lf 8560118009301034123400) (lf 1044949476249731208) (lf 1666396739890462770)) (node (node (lf 100615985504407) (lf 12214362166) (lf 100615985504407) (lf 100615985504407)) (lf 62126769446953) (lf 6376054807) (lf 3277079)) (node (node (lf 86441664369572614550798358) (lf 13422805064) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855785096552431766) (lf 7181492323) (lf 3227975))) (node (node (node (lf 11074183301) (lf 12214255623) (lf 11074183301) (lf 11074183301)) (lf 125905692565637) (lf 141300197695665) (lf 59930162339885)) (node (node (lf 5436088337) (lf 98967321215016) (lf 5436088337) (lf 5436088337)) (lf 59927477723179) (lf 7315529805) (lf 1810621)) (node (node (lf 101715094462601) (lf 647226) (lf 101715094462601) (lf 101715094462601)) (lf 106114751733905) (lf 712777) (lf 3211559)) (node (node (lf 35736342732817) (lf 15033172052) (lf 35736342732817) (lf 35736342732817)) (lf 11584834534455804051482) (lf 127558718357668) (lf 3178845))) (node (node (node (lf 22541666164741) (lf 15033171975) (lf 22541666164741) (lf 22541666164741)) (lf 88859811120685952352403462) (lf 55531042054213) (lf 69826572574823)) (node (node (lf 10134659219) (lf 98967589650476) (lf 10134659219) (lf 10134659219)) (lf 8707709974640019669132) (lf 778319) (lf 3162371)) (node (node (lf 10404369013426501148690) (lf 123158187999296) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3959840787) (lf 51133398294557) (lf 3457325)) (node (node (lf 123705863938193) (lf 15301853284) (lf 123705863938193) (lf 123705863938193)) (lf 106115557138589) (lf 1071984270166769830) (lf 3457383))) (node (node (node (lf 24740957921293) (lf 105563317338136) (lf 24740957921293) (lf 24740957921293)) (lf 10920940888539839889416) (lf 8486430125394151096454) (lf 13577312605488242360368)) (node (node (lf 86321931657349) (lf 12080070708) (lf 86321931657349) (lf 86321931657349)) (lf 12819226791) (lf 123709085524113) (lf 3514795)) (node (node (lf 121506572181645) (lf 15301640259) (lf 121506572181645) (lf 121506572181645)) (lf 101167217803412) (lf 123710025162911) (lf 3391803)) (node (lf 11208532131) (lf 69823350956087) (lf 7047258185) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c44b88dd0cfb16bc2b387e28b5f178c14e829b0766237c2f68337122d159e2b389130466237a2b3ca7b045e23d2287c50f118a22f446b8875117e0f742e38a668a1f159c2878a7c8acf1584545450f8a3605dc39587030fb6172c2f1829d0a1e1f8a28dc3b3076a2402287c29f094e240419a88de894f151454d42bf8126025402c805b04b60e141c483870496042c02e8057000a000c000850f0232129c28d83d907ae0f440b682bf11861efc372873f04ba159c543887d0b32092c05d80b900b6017404a80930046009402b8005000629fc2f285af0fa61f5438186f710021fdc33e865b05621d54376872702be156c34f4a878f6a29f22b3c05b00ba01640118021004a015c54387bb0df61f642b385990b65159e125856714fb2214539ca7d11211efe04a80050ea629d45394567927a042c2998a9b1512240228dc10b0496024c04a805900b6096c1c383850002000c2878119094e02e405b80970046008400f80070a36108c3c586f70e5a1d6c0bb82cb0aaa18ac25987a70dc21efc2b34aa98bce1aca540c975003529c6284869e8acf14dc2b349f989fa12722b3c53d0acd1f8e4838237133119064898981044a27e228dc10b0496024c04a805900b6096c1c383850002000c2878119094e0e2405c80b7012e008c010801f000e0014540836514e21da43b5876d0f4e1ea438186f70df21b843728801101a1d743f1873f0596097431586410b32146c34f46418c822a962f686b2952f21644d180b0952713f42cb4a818216092c049809500b2016c12d8387070a0004001850f0232129c05c80b700ba008c0108025003e015c0028a930aaa29cc372873f04ba2a9454b8a81154f166431d85e505962a842d74aa58002024c02c80030a1e2a8e29b811895431d7454fc8110fad2a3e49d884500352a2e5478a8b0b8e2a6c465895513320f8454ec23706f52a6e2e38a9914f62a0e541814c9533158c0a64a9382ee1cbc39886f90df61ee43af82cb150e2a5c31d8a81952629fe54089930b8e23444ad8a7f13892a5e54787b58f6a243254ac61d0b751ed63ac89928ac725840f389d2894f02e405b805b00ba016404a80930046008400f8057000a000c25284a70ac60f440af82b10e4e1fbc3aa456395221bdc3c584230ac60d943b686f90e5e1d743da4a918e5a1d6c3dac17709860b2a2b1c7b505961d7c37d873102ee158c2b2888b15222a2a549c88510fe21d443c8895075e29fe30f8a7e9503241c45f89170c3e2a02548c5c7137e29e44ad4a8f910a224443a8a7d8c3a29f2545c901117e2a264888a85876a29e60f3814c8f6b18fc31e853714f1143e049809500b2016c12d8385017202dc04b80230042007c00380050006000438d871f0dca1bb439187530f521ed43a1825d14e229d40af8a7307a2024c04a805900b6096c1c48387049602e405b805d0046008400f80570a1e05dc395872d0e621c0c37b86fb103e1e2c406875f08460b2c31f863d150a151453cca7915122a2c3ac88910c322252542c24b150a1acc546c5c90d952a2e4898619122d2a2646589990c36267253cca7d14f22a02542c10b150a1aca543c5090a2d2a162f18a7d1502171c0a68a83053a08dc4ef4a83918a079c46a4a81920222fc48b83b514ff0d0414f4a798b8e1d644658a7913311d664e08a7b11a1171e1d883b31189143e049809500b2016c12d8385071202e4011801f000e000c261856505961d643ad87030dee200440685c70a36143a53ec87f112221d443c83af14f129ee30e83b314f308dc14e4a7786821a3a2e3c69f0b8e1aca53ac4b102ae0ac2539c7a90e46025c04980070006057c15484b294e30f641b2876d0df21cbc3ae81770596130c2aa862b0965096e00280030002045c12d871f0fde1d0a3a4ca230e9129be20486cc94db0274259870f10361ea2095c399073a06ac0954a6b87fe289e51384248f9b1f3c3e647f594be1fd2534c4d10971299e11e837a94cb0f141bd4a4d949a207a3eec8110fb91dee1f0837c8e031c043bd4a6387aa29860e0842694bf208440f4a5d8fba20444124a5b9022203a52cc6110bb1295e1168241003529562b886c894a720943bcc8110ef1294613585dc949f09542e641c5838a10aa526c8210f11292e2a089948ee71c043b94a4983ca02c2523c8010d3d29161a081d10899290e35785cd0d360e42520c08905c11c5e3d186f5813a1bd438b4a3f84220d9a51ec21f06cd28ee101827494731c0440b4a3784320d9a51ac1c5084d28ce17082dd04020ada518c81d0f1528be511880a945b0f841d7844694571f4c514c8210fb5289e1c68a258f12288e41087749443006c13980df0739287e00680150489287640788110f19286e004809d0dc6206c3874a1980121b9e37486e6942f1dbc50ac7fd0fb1284e1a7836894231c043c84a0f903a1eda506c5690971282e00484b30dce20243d54a098df21db2503c80d140b20743b547638e1a20643b141df83be073c0584a0387c607842254a01844a08d400d49ff8c2a09ac14f49fd84aa173434d838c93f70ecc1bd837d13f308d44fbc0fb003519862b684b884b3096433085cc93e727cc4fac53d0a9e26524f9c9c90a7e265a4f8c9bd0a7a26fa4f7c9310bda24ca4f6c9ed13b617b44ee49ed8bf2179c4f049eb925e17e449949e987920fd44f3c3190849) (q (ReplayFast.packedGroup 6 0xdac3b5876f0dee1bec40687d9100229ce539888a95871acc2f3825d0e861bb438f853d023129ce2a2888f14e62ace556889494e713f436d881f8c9a1a42400c5e30c2e16c42cc88928da3015c00f80250042008c059805900ba016c05b810b02a2092c049809504b60e2400e80b9070e0e140b682bf0a1e20041b587690ed61db43b787030dee1be437d881f101a1cbc3ec86d112aa23a41da833515160a7a368ca73076a1b44557c5e30c2e16c42cc89628da329cc1da895b0a8a257c5568acb0da22592556c5f90d652aae23d85dc8da321244ac89530b4613f424f8aa108e602c426684cb03a61a2c2c786590ae21b444b34aa192a6168c24f8473099a1a2c3368aa912c529ce5398a8b8bc61aca539c29f14e6256442488e5065202c44ad814d03a6257c2b08937079e05da539c335065e20e44768aaa9003015c00f80250042008c059805900ba016c05b810b02a2092c049809504b6007405c8387070a05b415f8ab30abb015c059805d021629d4545861d0aba0ed447287e3846629f23ddc11902be1d6638d881b0e45157630e829d053e08cc41c88ed155a2392287c50f10ee21fc40088788a1f157456442bf85920afc253c3d708460b143c583b9903a1d6a164c3d906ca0b14253876c857f0afc442887f10f229cc1dc861f05910ee61d7829f06820b263ac8894857f0ee415f89070592187c3ac89168593240441e890b0a362aba15fc51b0a1e25ac4c8884f12aa0afc2f182c9133a0d0414b87e314010b2631d82c88a1f146c28782250f76178c30f82c90c762594436898900361f8e1f08acc8f77089428d829f0eb20aac4a98849150d0aae1a0832f05551d6631d85f905910aae4368989136e0aaa2d9ca0101f6052a155c2ab0035143e14b829d0bc6187c164863b12ca0cbc28742c9859216d2287c86d136e2aaa164caa10591129e408875c8773146c1dc890b107a241c48989010c3a2aba1dcc51b0772264442789550fc6143a1dcc4a70eb10afe14e829f14020cbc155c0fb016207440a2416d857e0ee43dd82ab00b6016402e88cb106a233c46480951586168c0498023004a015c00e800500060004468816d0b6216cc2f1862b055a1d4c372871b0e7e046412e85190b8a179424088db093a126c27b84728557016c02c8875117a0254561809304b60e140118021004a00740028001159e0aac45f4acf918a20d446485c707ba1f04114801b159b03ec1be47bb812a016c15f83b91586024c02c825b070a0e1c12580b9016e01740118021004a015c3dd888510ee2b3443f8ab110f208bc56788950c3e0cdc14d4acd80b221dc04a805b1586092c0118021004a015c002800110020aac43c4801866a08bc1d782968f77025402d82bf07722b0c049805904b60e141c3824b017202dc0118021004a015c3dd8acd156220041d9890c959f17e4567480191de2b44400829c95a3178c567c5b10faa1bdc3c5842a959b025402d8ac30496008c010802500ae00140008ac905570dac3b786fb0fb20aaa565cacb066a0cdc4b24acb91ca0d0447c4ac98a3623bc4ad8335052e2006117890c8f77025402d82bf07722b0c049805904b60e141258151021602cc0118021004a015c002800110020dac2ae816d055716c42d9862b055a1d4c372873f0bce09720b6c2bf0126025402c805b04b60e1c05c80b700420094002800300021f543ec86f70df61e2c3dd8423079605b415585170ea61424563c6e50e360462562c7d514e31bdc40686b29003025402d8ac30126016412d83850712008c0128005000600043b4876f0e061bec40087d90b6618ac15687530dca1c6c53881189587001400085990b360974560c2ad14fe1cfa2aec51b0aba2b0411789010a8a05340f3891095830a5c19a832912b2212455fc0b1157b15140a681d312bd157628d88e511be239c41c855d150f280407d80e28abb23b441c850f955a0a5a1dcc2bf0126025402c805b04b60e141c380b9016e008c010801f0a1e2ac454388bd11ae2344462836b0eda1be439783b90aba158446a865307ca1b6436243b982ee0ee44614a878042008c05b80b90126025402c805b04b60e1c1c2850f15620afc125805d00ae2a1c4428877112221fc19a8abb8466187414d4a878042008c05b80b90126025402c805b04b60e1c1c2850f15620afc125805d00ae2a1c53a4ab187aa2ac41b28ab9940a1e2a53acab314ea2ade4e0823311dd29d653a861d053a2ad61da895a950f143c15f8093012a016402d825b070a0e1c12580b9016e0174011802100ae0dac3b586f70f162ac45438ab392aa266447483b5066a08cc14b4ab187aa108a543c10b0166015c5438a8b0c3a08cc472883911da0ed4557c29f155b0cbc555c0b103a20532545c961076a2a262a28a98950f015c53a861d053a0ed453e88e494ff206c3a94a7d8ca616f253ac96111ea0ed453a450f80b2016c125805d00ae143c3dac7b5111529d619a829694cf0f2c4614a3188d217023e0c8c50b8e0f741bd450f8a6e143a3aac3eb06f51cae0bb84230b3f28c4396450f857e024c04a805900b6096c1c483870496042c05c80b700ba025c010801f00ae001c00280030002046438d871d0e3e1b9437486ed0ea61f043a187a105560ab453a825d08ee0ee42cf862f0a1e108c3c4878b0e061bdc3ed881f0e5a172c0bb85610afa) (ReplayFast.packedGroup 6 0x254c480895b045e15144af814d0296074c07d80b100362bf61948abf84c20a5a54cc84912b20a7415082f3157d1eee085805d00ae1eec54c899295f31a9c1a7836b14e329c43b54adb87ca111a54cc3b50a8a29e44cb4a89869e0daa53ac5990bce16c23ddc2ab02da05a4085805d0166008c010802500ae00743dd8a990bc6187c30b861d151229d455bc86510da21a42cc86a30b621f4c38187db0b9a197c4384a758c2e187455b83b5066a29d41448af915b62a5a57cca3b15bb0f943dc4a75876a0ae453a8afd152e10541cb4ab7876a2b7c57e89c095130ed453c8335156e2b745448545135602c40e8841516052b762a28860951329e45444ab7876a29e456f8a899512151449689d5069e166457c4a99876a0cd415c82a1053e014c54c8ab716022b72581c3e508892c0656c826915f92bfe1c4801a95fb24a44e18afb869e16642f38af986d62bde50b85b095330cd41da829f00a60a841198a9915b92bd61e7894695e70d444a34af1869e0e32577c4b512e2138c272847309312a661da829f14f22b64134854513aa24b41a7836b0ede1ff454c85990bce1f642d847bb876a29e4261822f07ba0ed41bd47b985ae0b6426a80908ac302dc02c809300460084012801f000600043dc85610a2e0f3c2ad85090f752bb60a681d101622b7e1338ade95d7098c1cb4ad586c22b52574c2f515cf068c0584ae588b2116c25b89710a0e125a571c26307392b864e28aa713852b7e20983968847108c48b4add829a074455880b095b710541cd4ad9865e099c14f4ab189c6139424e47b98ac205dc39786f90eda1ee41b6869d0a2d1d7e3fe875e85570174155896b109e2554474838715612b564b5884f1563241c51cc3e10a1d0aae0858057055628e44724a87865e02c251cc3b514f223cc2a288ee855705b408580bb017202cc0118025003e015c00e82ab070e146c393c727120127ee3fb87ad903a1f52393ca79098724441ddc54512190e1e0b680b9016e016404b80930046008400f8007000600041ec836f0ed21db438186f90eea1cbc3ae817705960b142aa84c30c5612cc3df87ad0dca1bb438d8727022e04640af86b107750b26150829f03fe0922155c38705920aac30f861713f626244c28aa707a224ea4fdc9fb0a1e21b44348aa707a221124fdc3c507c2259455389628a1f0ecc4fd84a7844a0dea155c2ab0713116422d849a85570e1c16483b30712004c0298849053e0aac211c63b0bf216d43ea86f70fee1a021c4c151150e0ecc14e82a106fe0dec07d83c50036098c1328389123a258c35385990bce16c43e987d70e061be43ba875d126e0b141ddc35707760e321c4c3b3087a05321c3c2370c3a16f453d83b30c3a08dc15082f30c8a0d2c1c2c3e106f50b261d98a99057f15144e0416d817202dc02d805d00b2025404980230042009400f825b070e0e241c2816d057e232c1648ab1117e129c45e850f11ae28e42f1872b11b6184c46c85990b621f5437b878b14ce108a51cc05b11ae008401180b70172024c04a805904b60e1c1c28ab1117e21d402e88cb0712042c0598057003a1cac51c88da9587096c1c48387000a000c000842b0f1a1be44078ac295a71bc43904a39906a233c46488d10a8a235427e849f08e6133426584cf14722b4c0a381d301620cb434582fd05ba0dc416d4ad382861b542cb4a39829a052c0e980fb0162006c196822905660b6a3e0c49d09361314239450f847a28e453e42c980b6016443a805d1196024c04a825b070a0e2408580b9016e008c010801f00ae007416488bd0a1e22fc3e0836b0ed61bdc4068a8b118a27dc46a88d71192193c55688da8c9f0cec27e86db093e1a44327847293ef151446847c180b6007402b80210216024c04a805904b60e2443a850f117e0e14011836b0ed61bdc4068a8b00b62344049809500b2016c12d801d00ae0084085838900ba232c43a850f117e008c1c288c506d61dac37b880d000a000c000854511aa1cc446d86b30bda09743a186ed0e3e2a8a398c64906761b4627e86db0d21143e2e3883511921f040a5822913ed0b2616488bf0b8e2a0c46885610a1e0b140bb875f0ffa1cc2287c3d111850afe0b68093012a016402d825b070a0e241c3824b02a2042c05c80b700ba02cc0118021004a007c02b801d057e143c55886d1110a21dc43c8ad315ae187c56a4ad7845e0a6c19b8ad58e562252569c87910ee08bc442889115a3187453e46d18042008c05b80b90126025402c805b04b60e1c1c28ab10712092c085805d0166009400f80570da216cc48388e9076608bc14b83370e5626722d9c5b30bc6187c30b872b13c22b3e2cc85b115971f5437b880d155116ce2d983b30e56245c215878d0df2203c48685450d6624442f3853709fa245448787b588f612722d9c29f0b660a72395c5f90f6916ce2d98329045e242c41e80b1029a074c48888ff07961cac2b0890c8b67239c41c85b311bd2b2640786b29473178c3dac42b0f231e4451c86b28da3015c1258021004602dc05c8093012a016402d825b070e0e14558838900ba0014001800108561e3437c880f0d6619f412e87430dda1c7c08c85370f69143e00e8057003e009401080230166016402e805b016e02e408581510496024c04a825b070e0e241c2816d057e143c368888510ee21fc19a8abb1122))) (q (q (ReplayFast.packedGroup 6 0x25c0498023004a001c001800104ea178c14389070c2e187448a891305a71a8c2cc85b10fa61c0c3ed85cf0a42046423b871f0fde1e82143c2750bc605b402e8023004a015c1438053109e29ec30f8617156d0a1e085805d0166015c00e828712d626444c982ab8a8a265c1d9814d0296074c07d80b100362804178428780ae042c1d982750c3a185c30f85e30166008c012801d029a0aac143845908b625d457284970b1614a429b8978850f0ecc0a6814b01f608bc143801b0b660b4c54885451476270a548c9d514771a8c56747bf8d6619f637d8812850f26bc4c0828700360b4e0e98afd01610aae13a861d0c2e187c0af80b90046009400f82d31302239c4c482ab13090b4e08580570766053400f8025004602e40af82750c3e185c30e82d303a6052c07d80b3003a006c50085b301620bc6130829705e208122d9c4b509c61394239849685a70a1c169854511de0f5c57042d391e6275c4ea82ab87ae2a9a143ca99138109d602e8057003a09d4425805300aa20f44278a7b0f8109d6085805d0166015c00e8275120e0ecc4c8896b029a052c07d801b1402264c14e854504c22c0c4cb427582be05b408580b9016e017405980230042009400f8057003a0aac16987bf075a23f43538275050e0ae44868545122228ec14585b2850f0eb447e82b9050e16ce33e85b29477168c353890b120a0a6c2ea89170e5619f61ff89188bab1f0427e849f08e6133434583010baa19ca13ac3ad11fa1a9c15c8169122624342a2891104ea0a2c51d878d0df2203c29b86b3121e19f43dc8914947710b4324c3cb11fd09d6486823311fa1a9c4858abb05b6245c32480b103a6051c084801504ea1ee4515c537121d1ee623d852c8c9309a417c89150f7217b41e28ada85b7192427e868b093e127418085d508d228ec04882da8f7f05343df89131216241448687c10a8a11d448881d301620ca414f826704d223f457d89148f7f242c11982a1121a0ca42a280b103a62442169c3b3045e0a8451582d31565130e37b878b08590aae15583b311be057c48683b987ae02e405b80590126008c010801f0006000456e42ab8216015c0a6815f003a015c00f8025004602cc05c810b02da0aac51588df07ae168c164890b09861efc0e980b105ea0cc41cb891711fa17e431d86a70d660b2c1dc880c8f7f0f5c05c80b700b2024c0118021003e000c0008911085a1e2c37b875b15220b143df8ac78a7a2b1a261c90b05e602c40e984c295972b2c53a4a2b8b462bbc0a6814b01f60e24500801b053a09845158b0383a602c2515c5a300361f04131826508ea2c0c2a289c30d4628aa581c92d13aa2bee3538a2b8bce166453a8a2b0b9d0aae0af810b017202dc02c80b30126008c010801f00ae000c00082ab11be0f5c4868add885a1e2c37b875b15220b1429b8ac70f7d2b6e3c8842c8557107c1558ab314f608dc179856106952ace4d789c10a8a274c0a6814b03a6190405882f305392a662a289d294e70fac47447bb845e1d52169c37b05a616f22b0c6450b790aae14f80530542052c07d83891401057e0b6805d00b2008c01282ab110a1eec02c82ab10fe2c0c19a8057003e009401080230166017405c816d153222140af83a910f61a9c544876b0dee20342b0823314e622422b0c0590556222c02b8059055621fc58183350536057c1d4887b0d4e05b400e801f004a008401180b300ba02e4085815115320d3c54487690e061dd41c683f30ee21bfc3de8889105a05a42b0888f156602c40ea81b10afe14dc4464ab3866a0be456e415f80b20aac43f8b03066a015c00f80250042008c059805d017205b454c829f054207fc119889115f62acc43d826b160a057a559c6a7069e2a243b4876b0e061bdc3ba880d071a0fcc56d86d71565057e02c882d016e024c0118021004a007c0018001112609d453a83830fae1f6408b86f90df61c6c397876f0dca05dc1b687230aaa0d440af4afb95b209a443d8afb11252c161e7887c9607015c00f8025004602cc02c805d017205b41558a99070e21da54cc87f110a21e42ae87bb8bc6187c30b861d112a224c44886a30b3229d43e987030fb61d762e6865f112d15761d7855d11160ebc444882d0f7602c454c823711220f845818341112a17e431d85b50fae1be43ae887d07a20b2a581c545111e0754580c6d9089d2a661d783848f770ebc197829f05fe151444786d91459157643b8335045e0a82155c16d0216017405980230042009402b801d05561eec4aa8a99075a146c48e8a890ede1bec3ec855d0c2e18744b18a7512c115763dd855d12b52af6111832904c20a6a2aec01d00ae009401080230166042c0a882ab0f7601744aa816d15320eb448e86a70a360d3c54487690e061dd41c683f3109225642a2895f0aba02c40e981b10afe2a8629b895c8abb007402b80250042008c059810b05561eec02e895502da2a6428d8169065215741438b0305f2258432982db0b86133c048455d85560ca402e87bb12aa0094010801d00ae008c059810b02da2a6428d83ad123a2a242a2895f0ed61bdc40686a705721574556896509fa2a8254cca990bc6187c30b861d12ca258c4b085990d4629d43e987030fb6173432f89669533256c580884912b22a641198961157a02c4194829f160709a4133896315f62472580c84912b2) (ReplayFast.packedGroup 6 0x2dc05c810b02fa20f44858007098623f41d682c489870d5c1fa842d0f121c0c3be83be82fb130c1e3817d075a246c544876b0dee1e2c21583ff129d18ae0ed814682fb130c1e38845029a052c0e580f902fa18aa2d9cab10c3a16ca3b6c3890c3e2b92315c3c7078a24ec4a08ab3003602c411182b306520b5a143c007017202dc0118021003e0a1c315810b00ae228c1da8ab70e4f1514374462b803e008401180b70172001c143862b076a146c0ad89368c57015c00f8021004602dc05c810b000e0a1c393801f0042008c05b80070c5621140adc351079e056a315c057003e008401180b70172042c00382870c560f3c49b8a790dff251c2a289428c57015c00f8021004602cc05b80b90216001c14381750e5e1be43b68a8906da0d4431546498aea1b32315c94112362bb449b4287850e227454184c2850f0a1c3248116884702c400d832904462afa143c3d5050d0d961d9810106f90bc656a8954858b05340e580b104ce0e72143c1750e5e1be43b6836e82b705d41b28a090e5d045e1438174800f042c02d805900ae001c0ad889910ea0b1445f8117020223142e381d90289045e02d815b022e2342162c05b02b60bc43b886ff0f7a108c46842b1858a0b2c31582b08f6f15ac2cb84f509711c8e0a681d90aab23142618275878e230a0adc0590aaa09d40ad83af10fe045c445415b80b2155413a800710e60fb40ad83b781fa0df20adc82d110628041bd4117800e02e405b80590126000c000842314761edc08b86f70e361e2c372842d08561c8c1db815a95c30df41bd80fd14012b6e4a9884915b52b76430897d15b51556085805704ea0ecc56e85548f9725d442c8ada8aab001c13a83b3115e108c3db86f70f961e2c003810b017602e405b80590126015c2aa8ab7085a10ac1db88a095bb04040a54adb87da143a563c4f50b2d155600180010aaa057456387228aab15642aa858884eb09d402c887905e21dc437f87bd0846222a55ac4c3078e21f213ac0070216015c13a8ab51202227428d8730956f228c53c88b2956b001c085805705e21dc437f87bd08461ba655a88af0b17162c0a642f1800e016404980230042000c0008a8906d6045c1a8871d02b61ba4392427584ea0eb417888fd121a28ee00380b9016e016404984230f6e1bdc3c58a3a954715ac0ed8a929477000c000842b07ea2a8a320c4c3078e24f2178c2f10ee21bfc3de8423017202dc01180210986156e1e389428847001c02c80930042009400180010a6e046438d86e50e4605742ad85550a2d09d602e8275120e017455b899284eb008c01282750bc6185c30e8423122a28ec489442385e21dac37b880d156e1acc35189c284eb042c02b814d0296001c05d80b90166008c012801d07122ac456d883d113a09d407c81cb003602c455e826111be0a7421182270c812b6e02b810b000e02e405b80b30046008400e8ab7071205340a58859115e03e40e584c300362a5c1e98abd11dd2ade00380b9016e016404980230042000c00084c3078e2a8e0ad87230dca1c6c5514ab387a60f1c4714a83878e22823d0c29f03fe0a82398c1d90299162e0ec895a8a43099c058438787fe225a178c00700b2024c0118021000600041b7836b078e0d3c178815a84eb20f444e814b029a03e40e5801b01620984198829e82db076c0a6415f844e0a72003c10b00b6016402b815f10ea001c398805b02be02e413a80b702da178c359880f0df21e34533842c82db1a8446e400784ea178c02d805902be0174465816d012e024c0118021004a001c0018001117e0e1c30c861311ae2364351859914ea1f4c3ec87030df61f6c3b785cf1512045c38f86ed0f42148423b438782be016c02b80210046042c02e88cb00b221d445f858b156509d602d805902be21d4085805704ea0e1c398c5c70c9f27dc541438780b6057c4688545156e057c02d88bf04ea231402e88cb1192015c00e88d5070e22f4398864e956f057c02d80570042008c085805d1196016443a82751567236c45f88c511a2151454183ab11821a9c544876b0dee203435985ed11b21ee41dcc53711a509d600e805700b6057c02e88cb156609d446d88c911a215141dc88d5117a13f436a83eb1576193424f86c5099611ca559c15f00b6008401180b701722aca13ac05b02be09d4468459f87d608a41c042758042008c02d80b70172057c02c8875156e167c45f83a711821a9c1dc88bd1576235c13a872a957708f453e4ab780b6057c2c588bf00b6057c464801d106a016443a810b00ae23440a580fb00360ee454888bc9567167c45f4a9184521d52169c81d0e5909d61ff88dc82bf05b402e8059012e024c0118025000e000c0008275110a057c2f186170c3a224c1698890903f0fac2eac64d0d890d2e1f5834a85b70cdc40f415f84ea01640af888b0a8a223c5488879111220b4441805d110a05a40598057003a2adc1d2887b0d4e2aec44a8ab3045e0cdc14d82db0ba92aee13a8059016e057c02e8885021602e455d8acf879621f255dc42d0f1a1be440786b30a6e17b444687b9112507ae2c68597034a07aa55bc27500b2057c4458a9110f21eec559c3b910ed2a66135829c9523162c0af459f87aa130a13ac15f04ea162e1ea80b9016e008c01084c386de130c3b542f18eb2045a143c59f085909d60b6805d00b2)) (q (ReplayFast.packedGroup 6 0x10ce35086b286531b843d384b2850f048c3dc41df86a20f1c1b3417d8b3216b20bac81b0dc5056e2788680822f120430b847c812b1b1432584b8812702e405b842a80bb18a431685aa80b71a5c3664059942e0d9a00fc9c50daa26fa003c1d903b6257a002c6ad08120e3a001c1e71601000602d805d0002016443a810b00ae000c080814703b627dc46a40038002016c02c805d10ea042c02b8003083e0ec43274003803e008402d80b7000e017405c88c51132299c08b400180ba016c45f805910ea233c4648007021602e405b80b3012a024c0118021004a007c02b8005000600040ba815b113205f40ec83e70756230c46088d106a21a9c54487690ede1c0c37d87750efa1f6429b811911a61c7c3768743050e0f3445e81df07e610cc1c6825d14ea235c32986610d890a1e02d805d1186001c1df840911b9077e41a88cf03be151446a41df8ad61b645018591065615fc058417d8aaa22fa0bac15b0e4622620adc15b1185017602c817d00ae007c01280230166017405c80bb02ea21fc4168883110a077c1d783e106520dec439822f046e21dc448855d1002178c30f86170faa225444986f7112e18ec3fb825b8cbe19e20efc05902fa007402b80250042008c02e805b10f2221404a8093050e077c2f1861f0c2e187444a889311221a8c2cc8a750fa61f6438186fb0fb61dbc544825b0eb9077e43e888b06a20f3443b836b0ede1bec3ec8537111a1f8c0ef428782fa01640108023000e05d443f887910fa0d441b687690e061df414383a910f6225c20483be850f01640be887900b205f443e805902fa0084011810b000e0d441b687690e061df41df83f3112e1024143438788f614c2178c56b10e505d602c817d00460174442802502ea178c30b861d112622443518ac5100105d602c817d003a015c0108023016e02e455a887902ea0f14178838710ee0f2443e4387910620b419483a510f608bc1c080fd00360e1c2b38a7d1121159e11783a510f61a9c56b872b0516080c44a864d05b10bc6567887285631ea425941df910622443e08a7508f6224a0bac17d00b2008400f8007016e0bc40ba8873105a220c01180b9156a21e419483a5085a21ec3c686a70df2203c545817d00b2222c05c80b700b205f4441882d003a015c00f80210046001c02e8885156a21e4178817510e60ca4216878d0df2203c3c586f70eb61e24381877d074a21ec35380950126001400180010d6614dc2a28119111a223c38d86e50ea6077c43b82b106ae0fd41df41df910620b41f68889045e0e0407e801b157a077c3db86d5112a17b4449826515550ca61f68ae085e31cb437b878b016e0aae05c842c850f0e6c43d417d800e042c05b805b00ba02cc0118021004a007c02b801d02fa0ecc14382ab020205140ec8ada85570bc41d982ab06520f142c5850e85570ecc1558329909221642a28a7910c10aae155895b12ea28e2155c2ab0a8a162c51c895e85570ecc2c28a79156e162c0a6814b065205d40e980fb0e5e02c4500801b0df209843eb8a9b155e0a72143c17d021601740598057003a0a1c4c9884f132225ac155428782fa108c14344c3846e0dfa211c10107da0ecc1be428782fa0a1c211883107962112211c3c50846229c2874423878a0f2c49d850e850f015c0be8007016e008c0108025003e0074143884b00a601544188a7b02ea21943e0872f0c2e1be443487d714e90a1e00380b9016e008400f8287022e22ba143c01d00ae042c0be8329000e02e405b80b300460084012801f050d0ca64b885b2850f0ecc0a580fb029a045c4538a0100360a1c05881d30a8a22ca143c3b304c229ec14b829d116a0ca41988617113622e455388b682fb001c08580b9016e01740118021003e015c00e817d12d6213c483864112aa0ed414388a903b2051407c801b127a108c1e688e9066a088c3d082970bc6098c57c892288470ed41a8836d0ed21c0c3be83bf07e62bac4918409133d0a1e0ad893c82fb042c02b828702fa108c28d87311201108e0858057084621241da8730884705a408580590166024c02b801d000600042618423076a1ba429b81190e3e1bb43a18567003a015c0598423076a05a41d6891d0dd214dc4ae858b03b6051c07c801b126e00840118a890ed21c0c3ba834f0d4e256402d80b3012a015c0028001079a23942b58af90bc62af4058857f0b1e13f44b289670bda102412e838c8847162c0a681d912b2108c47283cd126d162e4a98a850ed9130e26181690216015c2c583b50e4e257a2c5c10b00ae05342c581d90acf15144af44c3800e042c011802100ae05b41d683b506de247449b8769069e1c0c3be83bf058b10244b3417d850e007402b8021004602cc05b80b9021605f447f82c5050e007402b8021004602cc05b80b9021605f441e890b120a016c02c809501260f2446f84c31222108c1d688fd0d4e0d5c1fa842b0f121c0c3ba838d04962b0c489856715a1108e0a6814b039603e421144c3803a015c0108023016602dc05c810b050e05f416283c911be20f4482805b00b202540498005000600040ed816d028e0eb448680f911fa006c353835707ea088c21587890f1a1c0c37c8775101e0e3429b86b3049604642d7872104ba1bc43a242c5850e007402b8021004602cc05b80b9021605f447f8287003a015c01080230166) (ReplayFast.packedGroup 6 0x1c9e1e783688e330e741cd82ff15cd1c3e13383988e170f7c1bc470380ee126a33ec0570cf91be610c8a888def117c50b46e1821615c4298467d84960a02330c1130d620e3a287c339065602c2246c76301390dd64ec86d912cd0986387809c82b31dd43818789084d04ee2628690821f16642e54095938e009e13087f70a92267c04a898d137612e44ba813b004e1afc1f5854513b22b0c4b383c511ba23ec18885370f7a2742013c095004e0e041bd897504c223743fb89670a92267c087894e827725d413088dd0fee259c0138549133e02544a786b906f60e04087c54d0a6e225c4e883a702761ee451c893513c61acc1ab83f5016b205c3808720804f098446e87f712ce02544c689bb097212341f68027063e279432587271405009e04a802706ea12341f6898d137619843fb89670972253c0ac83c911f602340c681b3021e02d4215410f812a009c3fb8967021e253a0acc0b5012a009c3fb8967129e1094087c3f5126a0e9c54540dd8cfa1d3a05ac78d0df2203c5458027012a0e9c49a8975010b1a9c3594027812a12341f68169040e098446e87f712ce26344dd84b90976253c438898b10de26e41be80e501fa04040828a570036225c4ef81f3045207fc47d83c90622021405a802713ca192c393876c816b1fdc2128966810b0fcc1fa8a00804f18ec2fe87890f161e3438186f70df21c643ad87d50e9a0b1c16585ad0b6a0a0c13d82a5055202d401386990d361664042870b0dc21b7c39e87a70012097c259810f02b20372246c7f712ce025445d848d07d628344ec81c10a1d283635f86b90a92267c4c689bb09722b0c04a83eb0a1d1ef62168a390f21143e13088dd0fee259c47d8311129e0f2c2a4899f12ea10b42a685370f1a225c4e886f90f7a2b22246c8bb0a1e123237dc6fb0e9d143e3fb8967129e0f2c103826111ba02544c689bb097225d42a2854d1472276444b850f13ca1acc18f880f10261be437d878d0e9e109413d83f5049624d41d3872c92eb098446e8549133e26344dd84b90bc618044ef865112e928061cc89348a1f192c393448d8a6e2742130c98d137612e404a8549133e21c42a2854d0a6e276444b89d1141a13d403b850f07660fb435c86bd07d62b1c0e9872f03ca058c500837f01f6040c09b801b011e14b413084d7091a0a72500c50f14020ddc08e80e2959f09ac1cc4ac383662b1a393c6d50e4d288600a80df14420e7417f839a957f132426386c49517153444b47f78a92267c4c689bb09722a2c2a287f68f7f09ec3df874e957b20443a64ab7846e2ad61d7837a955f08f41c04aa7899e170254dc60d0b7929ae092839c94630f2c5184a498d4e24d23d5c7ab096528c60de84268e971eb43a54a178b3216aa48cc1230a5917ee22f85fb0b69069e125827a81c303840d347db87ea10923ecc12307351dae1f98398878308cc2de4095923226344dd84b9129e285c3308a6b0782259c1f38095101a1bdc3b587d91492081c3ed8a3113bd29261a8836706d60f3407280ef11f6225c04681d903191f6e103821f043223ec46e808d066a0b823ecc94f06a226344dd8a49097102564c689bb012a27944a7835109722a2c3ed86c50c62194432a89df11f617e410f83670ede1bec3ec85ad0d261aca3fbc54d13b21fdc44b4a8b8db2280e2a289d8878329ac4c689bb142e198448c853713a212e42a2854d1472276444b84f503b6165c35a86d513ca0f0450186b28783253c405880d101e1c0c37b86f90efa1dac3c683c103bd2a1635189e28783253c1e3898d137619841a884b9040e0f0447d821115090f061f7808d05be0b841518307078210b40a881b303112a1610f88dd13be29f630e85bc94d715244cf4a6782460eb41cd4a518b32277a524c6b50ca219543ed89df147a23ea51dc6110b79025636b8094942f246445d894f079e03d41a8853713a20da43b586f7101a1e2c4c689bb0972285c51d85450a9a15244ec8897133e28343fb8ac70d66259c0d9842707e60fd449a812307361ee41d689e30bea237251dc5371472274250bc53713a2285c51cc54d0a92225c3de899e942f253c1e780f506a20da43b586f7101a1ad44c689bb097215142a489d9133e1b5435989e51407178c2fc89df12eb11a42dd493b87ce076436284d50319212e1a08690900304f414b47f7941a079c56347db937626341e283cf079a22ec47d86610faf195436247bd8d461a9c4f182871269084e10982828f6f0f24212476d8a8e27623aec10b0f711d4e04682e085f30944202838c856f0be410182b6834f069c0b34743879a1cc61a88a3e8e5f074c524472d82460e72393ca0d0d891c8e23d860f0bb91c86357825507191bc6024804b07211bb62f5825504f51ba61a783d314d517de12a85f704fd1b9604a84cb0971193e50383668b67078c19f83b5089915760d280cd016115562aa88a90a9222ba2aac5550aba22cc2f188ad114e16cc32088b108f6193c45c84fd092a127425c8469115e22d42a6860110e601dc44c464f88f6178c45688310c0a22642ee8269115e15344398077093a13fc058857f0a4d190629b88ae8c53047c05845b3916e17b445c85e7116a17d444c88af0a9a21cc2f188b309fa01dc24f84690b5f22b445384b88b170cc4058456788f629422aec545115d155635986a111750cce1a283330161)))) (q (q (q (ReplayFast.packedGroup 6 0x197415846498d56192259cc6a90cbe1b2a59bc6af04aa17ac2cc85ce966b13e42cb4985801e2612599c3e50ba92cc62b9857714d9181e031860705050b2e189807f05952c764d183e512432c744904b2f91da23e43258b09801e2c22596c0170fbd2cae00c8017001e1ff2590cb210d992ca600c8017001e200a593c6ad04a2198c1c68b2594a61b2a4c4c94113112c8e0778368948f05445234b218ae216424c4cb1d13112a0658e8a80963f042c0024b1782162c5a3abc62f055b00243ab82ac963b1b1432a800e9613005c00c87ce95b3036c3acc15d0eb20462543c65916291ede18887b695031b1432a8a4b8032005c40349898d8a19544c2c019002e2a3a490c6c50caa204600c8810880b101449044198ab210624c0c2a5143525f618a868092f31ee44ea497192de226c1e488a092df0f2c1eb88e2854f0a9c1de496b883a02841a449538d5a0e32490c357054a0ef2482c9d30c022352463c8cd118e286a473c6f50f9123260858b08914f0cd41da8444910726ac2a88888906320c44d548599322153c4d54855900e15043f74853869e20641b48839940a1dda418c53d134d20b64168a4b110920b629f8553111920862a8854f110920761a983551431206e03480d290330d3c1c74811802e1fea3e0c0110f81006e436801a901321844044807905a201a402c8411009200e42488028ffb20f43fe47fb90b22a023f7c85d0ff51fa643487ee8fcb20c43f447df90ca1f923e8c8350fbd1f3e41c87d08f8f213c3e7411789ca045a3c3c8530f0d116e02a845a89031394240447d89ca11f223fc4e508fd12e642a87c6809b1374026447789ba11da026c453009911de22984768033006425c400f801e12e200bc0170971006e4c4801a901325f400d48079106006a402c9210035200e4a9801a8ffb241400d47fb92f2006a3f7c98500351fa6453801a8fcb260400d47df9192006a3e8c8e700351f3e4b5801a8f8f25c400d478792de006a22dc45b003512de25b801a88b3116400d46f38f0e1bca3b3c7870ecd1d1e3c387468e131e1c384409d8f8e0272004c7c700111e6e3e3879a8e531f1c39447c58f8e1f12375c7ef0dd51d0640487408e3b202438e479f90121e7a158c81b05611b8e40d86e28f4b206c3f2479790361e5a37ec8190df91e4e40c87e88ea31e4c3a847618f261d82388c8110e211c3640e870c8eff20743bf402f8f9e00ba39dc7cf0f491cce3fe87fa8e2b1ff43ef41fd904207f234fc8070d3d1c46402869e8e1b200c34f45a18fa216820fec73b03f9067e399819e813b1c5404e46fd8e1a0272377c711013900be37e802e80131bbc00446eb8dd60022379c6f3001114be307852e944301445434521875a1482506c98b14191f0600b8a208dd31ab437444b389c212ca372c4590dc90e261c487c0927715b449d4aa98d462aa212cc6af04b129161da8a4491bb187c46e417d8bce05f208bc45b022d00161ab800494f70ea456c466b80ee29ea12fc04b04bd0976025825c8b43115c2d0466989c219a22bec4e10cd511e626f857c88cf11442334067808e019a032c04700c90136026847888ef013423b44f389b613ca08cc04902311576273855c88e31164238407d809e01f203cc04f00f101ee027807a8a0b138c282450789c6141a096c051025904a6028812884e7014c139427180a609c24f8cae113e1160627385808cdf13a4337467189d219c22c1c4e70b05120622d848088fb116c23e467389d219ca23fc45b08fd2c6e32f8b198b32173258bc531134d2c5623d85d68e0711ec38147138e2602720bac119001205d438d411382262512371c6e300112ba63bf881d1045291e07281868fd7180430289dc8f071e4c3c1477d90421df23d4c0cd15d11c9634d85ac8dcf04941cd433d9042291a196c33d065a02c220cc15d00121b9c3924417883202ac20b44b3896619a43d4881b0fd51d9652f880a8e731d943f78738962714dc2a6888c824f049c1cd44d189a2134c16e4b1182360422587c1230a512c363028432961701dc0a744c7898e134434647358e6a0272584c0e5028d2c1e2a48545132d2c1632c85e0960717fc46547358e1a206439a4b018146028420e4afd824215fc2944afb89ce138c2ca4aef84aa197c2e847138fde1c4a291c5230b9d29263508a4895db15142a6888e95d7081c14d4ae7843223d2572c34f0e412b862a28a698a6e2722506ca0d14d111ce22c847295bf0ed42274adb88f6149a56bc3070d19145634c85150b612b5627484e50bbd14861cd8399023e1482534ca690d212b4601f8108959319643654ac3835602c2545c26b0e462242542c6a11509295626584c7092914be23d85d70a5e196452a4a878892113c0d58a8694af105420980b09473087c10888d6942f0d3c51f4a03940618242f988d8941b116422d84949407232c2fa899a94030cfc54349df89fe16524cfc12302991ed603b87b4931b01c4069498b89d2138c34749758c0a1aca4b3c6190b7524d608585710a5523761a18075053d21c604481d703191b7e40c86df00111e66404879890df09ac407c077053d1fde30785d68e0f202438347d587522b7a3dec9e30d5e24d23d7c335088d1e9e26980908eeb0f843b6c3af06f11d8e3d784b28eb708642fe82828e9f16642f586ed0e9616b23a6c351078e0da239ec34f0721) (ReplayFast.packedGroup 6 0x8841b5458b8d5a03d45f843438686162a5f8c3d507fe214a5f7c34f07fe0e3a5f6c03f020d1c5e23b879f0f55094e2e685cb04a61c5c23b4129834204a25f5c4fd093d2f9e538836897ab0eac0918be714f11c9e07687268c530eac52b8399073609bc31446378c6e2f525f4c3a707392f9e1d581e700e6295c226474f842a0c5431d874e97cb0d641ad86e28913122401285510a8a019c23387970e091aae35585750d912f8e19d83dd089d0f7e1ef837c97c317742eb830104e12f7e12087ce820b227c082880497bb04943dc40fd87d203f41c04bdb86ae10243908bd994a62ce25ebc99708f62722520c33914812f562cd8b4497a72524391893c83230fe40c8842697a30d742ce870c979f0d7c286870c979b0bb4174827a832306441df4bcb85d212ca3c7c99d139e1c8c4f042f986ae0be2088c35702221e3a186c30d080210925e4c26d0bb12f1e10486e2978b10243654bc38aa6264a5e0c65d0d952efe378883e841716741054bbd8c1e16f25d6c0ab17592eee50e8424975b23445b5c54d10e9196e32d85ca84270e8c2278b6b0891017e02f82129747070c3774b8b850607d41404a8184be0a023fbc20705051e3e203838e81572a044a1888b015606f444587f70f1e27142a9855113262a4c4df478f812a2e2c486878f08652e2e04a86a107c20fac4ad88ef07f61edc2a88789137e2c8652f8b20966315c436647f78d8a1fdc4e289218c9620423fbc88b012a1a8436286311342268c42b892111de204418a84bb157e19444e082150aa210cc4df880b102e20342c98a5f0ea21eb42b88b7f0506181c2da86cd00be0184233840d166102ae05581bd8c0218242fa86051382264c4e189c50c8a2d8440840ab928602ac3a989c70d4206f448686b30f1f205c508877306121d0c4ad83e511dd06f633a83c5138e1a841f083eb12b62eb447783fb149a1edc3c789c30f1218ec52f89c10aa615043658993137a19643fb40ab9286271c35080ab121a1acc40b8a11037a271400f86d712b60fec1e38a34837b24344e386a10d66205c50881bd06130fec18f83c7084902ae4a1830901561d4e2a8801e815720444e38943015623bc0de83150cea271c1e4878f149a18ec3a940ab815606f64ad86d90aa226fa055c67510221a844a1841f07f60c7c05588af079606f4526872b0ea7270c2a989c116c2264a055c811134602340c6818901fa04140b387fb015602841a6875286130c244e0865110211e3e18a86a1083e0fec3db86dd0f121e3c52f87330d9a1a042b884eb0b1d0c2631889c70d42268442b86b31016205c406881314be28443a887ad0e662b6c47787b7042a256c18485b50db21b5c4df89c517020c543408607171613b4278846716631e643774adb8caa20464d1881095032b6c2a68a810c0218242fa86051122221444988951496192c5b04a8190fa225c54083c50d421acc40b8a110ee62cc443c83510e860da443b80f507de21ca598c3e107d621fc3db8876950321f444b86c50d422224359880b102e204c52f8a110ea21dcc3998a8110ee1edc3a1887f10f2292c25d864b0ca222544488315042a2d945984a4b9112003c5254b3191122a0443b83090d8a18c4443882b110219d418a86570d020a0c5d18abf01761b342b88b310b26223a596cbb516590c4e189828297732ca432589648613102c18486cb05da09ea5dbc64d0caa2e7a5dac6450ca22e7e4db8019001e2e7a596c9dd135e192c00c800f16592e363268b8c976723e432288f497631edc46f4baf91be19545954bad862a0c7c4724adb95b62eae2a6887c975310442078260974f15dc366420b841616b25d2c3a306f52b6e2a68adb10fe1b645764a4b9112292a5d1c3f3081221ec1d1839906f6092c103827a85631a0415884f104c12b6e56d88950daa2bb2530c3cb14c11d4e114875300312b6e44b83fb0d421814359880b14be2db436688930ae215245898adb1109008e13d802305012e8607e8105100d2e7e00b801a8f6f0fec3db4b9d8506081c1c04b9b85d21b2a5ccc45506ae247a5cbc3e107da228a5cac3a306f92e4e26d84e10cfd2e461f583ed11352e3e2798680971b194c4ee4b8b80be00b41414b898dc61cfa5c3c6d90dae275a3fbc47b0fed2cfe3078b3e970b26a436a89b487ef0c341fb842496c706745b14195832a065c3664b8389c2137c364445588aa115c19e4b818aee2d8a158c6810cf613b41584b7f88162df633186ca96f711943714b6f919e2dba5bcc6590bb12c16365824b16092dde11d837896af0f1c5ab4b758c721eaa5b9c3fb0d992dc632285ba96df003c00c80170fa12db61fd8b3896b70f945ad4b6b882a0cca5b4c65f0d521b225b3c6330b3616b25b2c65d0c6619ea5b1c40d0d99259e234896696c311a430785ba96bf197c59c87f58fea19ea5aec3030ce12046007881094630fec5184b5b889e112420a850e965325645944b598bc226ca5abc74d07f62d5a573c21115cd2d5e55c842696ab297c59c4b538e2a1dba5a8c40108061bba59acb2b166a24425a7c64b13092d363628b4b8c962d0a5a4c65116552d1e1fd86489657242c5954b45842a16b25a1c9270032003c00b880493f727ec33d42ff85fe09ca5a0c54713a92cf62eb8b3d0bb92cfe23d87230bae2cf6180867096770b3409d4a4d87f610945268b388563)) (q (ReplayFast.packedGroup 6 0xfec48d4c4f98b20e6410282fb0835082610b8209143130fe1d5839a8e6b1cd40e44c2980b61c825f7c6ad17dd2de61258b7898430ed403881448e2f114c38b4c1787c6305a601c4e118412ece0258c2893fb1abc4fe406f847201ba38bc4df0e2d29c61d48c02841f114410740ab84ee02aa463c833118d1c6662a87188f831844538472786a21c9a37bc00d0f8117a62f486f6969f2d3c5584ba18c3a313a4b3c64712cd29061f18a40965f2edc5974b8d8c8a30fa599c10117412c265c68bb28ec71b5c59946f391da2c2208bc055022d120602a848088ff015423f417982a205e41e182a305b9196e285850d0de61e8c3b184770cb531a61f08bf88d3f1c0434f4c6781be05325e3c103046a0dfa2e1c36906ce03c45e3415982b22bc2264c5990bd216b2037c61d08da01bc26485c298bf09ac63347178aea15cc38b4c0398be300c52b4c678c221772632c05100aa14b258ecb1d11dd04ae62a812a88fb015423e412794ae049c0584c6387ce15b43624c61843e18ec5ea47af87ca1eba034c33f00d20a8262fc44708920cbc61a4c5d84ca176262dc1250a6131661ce81ab0731315e339868e98ab0144029839c806b0a6401a829e80df01bc236849898a7083450c4c518d52100433386ca989f01bc626c239054113262648506820b227c1f6889f076e0dec1be8225020913362668472988b257418c88f09877256c18c88ee983f258c18c88f69823102459c4ba78d5a2ea45d3826097ab16642f285ac97571aa458d43e987d20de22e6c5990bca17325a7c4b509c6139401b8494884301dc15041c7838e10841de81f705c6286a588c6450dca1702555c26d07392a9e03e814c95330524019814c806f00dc2394a7781ea03b44454a718472089c22d85dc930b0c7c212494f8dae29da2efc61708f6177a422c0ad015e107226ac4d5154d1cee1d88acc8dff0f441df448b91c20844460439f8d3216aa026c943009a15144a342ab876a0cfc1978a570162068608f839e81bb0d041d4826b13fe237403b8a57089a0e7c0d081ec809b013449b82ab09160372352c6171555122e61d89410d66178c2ff85f9127a25341a08b4f0da10aae155804d126e205c3b980dd0006238c1ec821f189a0dba001c3b507ca0cd400140dd81ba0aae43e854d12850376461806501ba1bfa107c6df0f2a119a06ec04d126e1b640268937043218044a08845128603d429b8af9128a246c5ea8123129e0eac1838a790d42015c35980dd050501364a182ab12961a8c2f380f5009a0f544218939127e1acc40b877306de0da410c820f04420d3c461848b12360fcc29b854d128a299c43e42ab928603d41ea82ab1186180410c873b06dd0aae4a18bab00ca185c15586a50d4e25142b3891a8557019403b8617128603d41ea816906c215144a38985069e0aac48d83ad04d60e7460f8b10930b0da4502880d0d6614dc2fc8945129a11ec4fc47b5875a2a62245c6a30d66205c50883d5091610923cec24b05351cee61d8a708e0b0eb408f814c8b530eb44ff457b829e06840a542ab928221141a782ab12360eb4135829f0f52053a275c7410ddd122e35183d50d66202c40b8a2914221dcc21381b7037e122c3778a19103a311a245c2e905ca1732032c06512790aae1a7891b04d60eb41cc40658a92250a026c3d5108624e434d86930b321674275857b127a17fc3da86b3102e205450887730e760da41b380e901da03c42d486e30f3a1c140268065037e0aaa026c48b0a7e01322bdc59912960f542bd86170f6a230a2bdc57b0dfd1ed6349869b0c02086432786b28af715ec4a684fd0f6915ee27585991296166c349869b07aa210c49c893f0bf21acc40588171026288c52f87730e6631141b483670fda03b410382190b4e21f446186790d0201dc32c82e9060e0c8c58a86ef0afa0a6c4a2857b18211ed64a089850daa1a4c34d841f02d20d8432585690d8a0fc462588c30c02313a275c4eb0b32252c20f816918a2178c2ff86010bf224f4461894d0f6a251c36a8c53128a14dc4a14c53928211ec24a849d130a01dc03a84cb03d51ed629e8551128a1ed443e4c518d261a6c627c3d50d66205c3b98369189b03d44a14c4b8daa0b6a624c20f044220743718c4781d20da2622c69b0b3a0da407480f11431310e1b3869b0b6131061078a18987f18342dd4c3d843216d261ac1dd186930ee350894e97a718145e9826b118530e63918944986f08dc2b04bd38c0617e45e94c35839a02c2619c4fd0d1d02ee05c80bb0d0130c60ec8ade985f1a8c2fa86b2985b0d3c1b34c2b860e0a7a614c251049e286a613c6cb14a60e4a3fac7f50d952c9641187ad0b55175e35685dd0bae092c32c8b2515e130963928366982f07740e68a57182d308e2fe821904f53086331865d14d9307e019803f0539307601b8043053917be27785ef04b5043e2f286a90cbe043a58dc5e51635306e11d8a8e98330e941bd4c178a1e111a60ac103151d304e135839c9823092c135891b0d5a0ffc02d838c96eb18cc5ba4c0f8fba209459c4c0d821614a2605c6910d0e0bdc3394be18bba07fc5f04c09869e28da603c98911c530162a1893c98070774600c33f089d2ffe1f08b9497fb08b41bd4bfb87c22ada5fcc6450dca16ea5fbc235044a2a3a5fac94113092fce4a086511309158630d856097e3) (ReplayFast.packedGroup 6 0x136450941c787a6279a0ddc1bb038d02d64dd80b507e6202c52f87bf014a02bc056841d052b2ce44d9826b192102d64a084e3124e202c51184e509ce0d5c56a80b51112198458b838e816b138c4938ad50b9a205c3b9880b14461efc1da84b9121620640858295078a284c07280b502910a5608584b912161efc1da8ad5102e1dcc4058a5f014a139427488ad142603944d580b5088a0a544dd85db167226ca05ac1e7016922b625c890b0f7e0f3c1e688ad11da076445349ab8f7e0ed40a544b98f7e0ed425c45cd89c6202c51185cc89730f84644873b097225b611a868a8b9b092c493894106ae2b541c644e3902e1dcc4058a5f14521efc05284e509ce0ea44dd88cf1366197c1cc8b69049617344d7896d0a4e22243df84e309ce269c2ba89411356322c456872717f6242a4b6c9bb12da269c2ba89ab0db22b124b6c123187d233e56787bf8f7e233a428c5f901091366014896d10a21364213881915e2035c0c98a1b83ea286a422c7730e851c2e38589a68a63139427385308f7f21143df895895ab10244dd47bf95aa26ac36c87be95ab161405a4ab184aa2c6a516c3ab03b211124bacc7706dd21164ba8927108a222438589a70a6e268a4dbc101110512d625a8c9692eb26ec4d183ff12ea202c511853716b2269a4bac6a712ea029242cc08b01fe0632418ca5f16d11d2e3a5827e8e1713942738b0e8d17040c1bc41fd82020fb444141f182021c2a0d3c59d03f902d627284e70a4e20c2052c0a5034e26dc27184e90d161a1c36b86d510b226ac4dd8959060e02bc25a894107f607c41e483cb078e23b42d7890b066e233c2a888890202167c441892704e20d5c56a89b3016a30ba441c3a706f9071650e81c490b326ec4ac8307096a0f145fa81f19356139427383fb084a1e245118a5f168e269c4418529145a042c0028926814b2bec05284e3034e13a44db86d50d1a0c1c14585e3096a26ec359881714222fd427184e7096a0fec215842503660f2c2c9856b0b5d029657d85e3191a202c5118a5f10b202944938ab11356139427389bb0c9225044d38c0d000905fe1fa8a60814b178c1458c8d102e1dcc508880b14be1df44d584b5137602944858bf512da214426c83511702077c3a683c707f60efc0148425084e03640e340a5937626ac27284e7014a25045a383fb134e316c6398755074e28d444440a587d626ac20f81a709ca02bc05680a509ce12d44a08b4707960fec4d385af18b631cc3aa8381074e0e9444481f1038a2eb4183817f146521662f18c8d10b2205a646c085191921664db8afb11da12d45088859135e186c46789bb0f6e2fd242cc751136e2bec4768859119e08546494859936e187c42c4c9793760fec5fa4c9580ce1c1c3774c9390b2220c309861f145a26cc467892706221bb2646c927145a220a5acc4e509ce13a4294810b16b20d3260cc25506992bee0d389b709c613a44ac8afb119e0d0460c4b59849609545ac4afb95f6249c4dd8c8d049609544d98c9189ca13a42f04c8d8d4e178c359880b1446250463cc35718f12bee4ac8afb192131ce114823b0971306636b868c908b1394273854110892ed61f08ba517da2e5257dc9b7145a1b6c5624a2d89ca139c57d41a7976a069a145c6a11375069e4d789b7034e0a2c3188b2f145a26cc30989910a92268a516c9bb0d42085451647bf958a32420d3c28b136e2ed40d386d7135e18c427184e90d1e0c1c19d88ed042a1efc60c89b28f7f26bc47682150c022b544dd824b0d421efa60cc9af169f1a8c51641a785162ed45db8959135e180431888ed042a0c444dd86a1145a1acc4d9881715aa1d440d34afb961e20c2562c1e715f52ac61ff89ba93171dcc0ef4953843209fa145cbb70515211629389a68517233c35a828a851f01dc558428b908a23b431889b709c613a4145828f12b20d04646868f135e185414489b312820e14485821f06a20f34639428f936e2114596828b11da18c44dd8953158a242a145c28f0516262a562c21f04961a8451689b30c2a09ac4c58927060e1ba2516c5e7158a05f24a9c645169e0a2435e837a929f0d3c1ff8952908b23b44db8c9313662cb44228a2d124e18c44a74a2d8d7a250442289590792324c4d98631145a3064485835118e70d9c639876e98330e941be84a706f60e7401f8c94945b081c10f8c191215253e2f3894112b20f241ab83f5010a202c40b880d0efa28443d683bd084a0aec0be4845992626cc31884e309d21b5c4a783410bc61af44a08599108a242c1a8821f079a01642d6484599120ebc516837b06fa211411a839d192b037c25c4c938c2a2b52648c9a3191f15344444c8d8c360d044c54b4f934615245a7899099171b640f0856b0b2532261d784a6990f17b43518ac518c1289e1258a2693f71fac46d474993f62f5234bc1b308550e4e55c8a1287171d24376434d87261a5c1c542d785ae0814179834c990b234430089c099071a6c349838c926b24d43664c8185ee19c2327c085069e193a63fc917063e22fa63ec9171672245263dcc7b18fa276c2f889dc98fb17ac2fe89e098f7235c46d85e511b131e6204895298ef03c440e4c7588822eb24fdc65f13f531ce50a817c98df087440e4b4d8dae31bc5a64c718bc61a22637c56d168531b60d481669587013c227844905ea032c5614c6b87fe))) (q (q (ReplayFast.packedGroup 6 0x48c65c891915c632d205ac0fb0236052a022c0451222257c24780b511660eb44df89f1160e03d409180770926053205ac48f016a27c2249c1b316ae251a022c48f008a21244fa8493196d27d62478cb7123202d44fa847e8f8309ac30887c10f6914c664980b0808b123c02283ad111227c4249c26b075a048c48c8a6b16362b8c298845a816b0eb465c80f90169033e1a1829e808b28e42498045019e28e46534c8b8c3e322a653cca7155214f44d2885b12ee22c40dd804c9473123c1d680cf024627cc03b8cad0299033e24789f300ee0eb466080b513e1011624783ad111201144f989f5090232fc03b83ad0c3a021c24e849b08da2bfc08d814d019e139a4fac3ad00ee048c0a68a3914cd27ce23f891913e5011624783ad111227d403b8cc1008a32fc05ac3ad024632e448c8ae301fe116a022c3ad00ee330430e808715fe02d407f84810af60112444c0a70152106c4444cc1823603e40a540b59972246407f80f9016932fe29e89ca93eb11fc48c89f488e3170400784709917140424e4ae18a7626f2247cc8b091e27544df8b07050e2b8265ec3a7024632e42968aab197703ec65ac10308b5082650887730411329e29e89cc9937205c35941bb902e1dcc0dd4c8b93e2123c639854f0a8a322a0ddc74d0376077a645c287132531ce2a289c2891f04bc24789a912f6217c46a895f18e6251c6238911074e03ec0818809185e205c50887b7152223ca639c8d510be25ec4d4812f128e311c4888c8b185d311e617880b102e1df4508877307ee08261ea8c7304120d546234c73861a31a42138c730859123e2478c5b8a8a256a5f4c3cb1935124e29e890e891f32ec65a89f10b8a048c296847f0a8a250c1fd8c5b03fa03ec0818be90736329c3fd81ff147205346588493091e2aa42df89c0997732d44f88cb98246052c0a480c909cd32d62a28cb512b532de29e895c898313041074cb58a8a0e9c62dc90d0a8a316c4684cb38a7a234a62dc545185e205c3b98a1110161df42ad8c5a9963202c40b8a5f14221b342c38426995f1c443c04c33986602b2656c39b1473068c51c841a99570f2c1e3889c80df109c21280bd06161cd2022c46d008a01bc1a18ba083af089411a87fa837700a41e3835107f6202c40b877d14220efc05681bb0849072e0e581d6934722244d1839699530af42d642ff85fe2fa2653c3c506fa03ec08187fb115e2a441eb88ee994b15b44ac4ca3884a109c18e873499430f4c1888c99042232341868403050602de05b873487ef0d441e380ad07ee064439a83fb017a109264fc545137928860278a20993b191430c85bc993726bc47f44d989b206a40c14c9987a60c442124c9784d62fa409183a718b20e6420d8c938606045a648c0fb0206200a645c8171422322a647c23b1011322e44183eb191623ca646c3110859322e3db894698ef01344a447fd81fe1ff23b5c3ad04d601dc30b829f060e1dac2124c73863a2d42634c1b7037e1bba104c20912eb25d41b34c5b91a226844b9885712860d441fd80ad03be1d341df8425042e06ea5d8cbb111fd313e55988ff0792237a4d9c9b30ff909d613a88be986b1d5411d8229110603ec3fd4c339572077a60bc0f901fe1fea5fdca1108492fe610881df15721eda5e1c3d506dd2d6e1d2826b044a313a095c01502552d6610f88f2837703640dd4b478246280258dc3ad04d60e5a58bc6a101290aae13582aa96230d143484afb84d60aac14f4ad581ca0512562c1e303a202c2561c073029d29c64268969131e266462086ee87fb0ff4187842483af075c0584a57801e005c00c87de82bf0d0c4ff408784c6057a022c239010e011251cc0a303dd288603980b08f7b1ef435486ad126128061d68c128a6301ac54c814b0a6200fc14b49e78c3e30ca4ddc54d1785045e2f081170bb126be4d783d5150526ce1e38a8e8ab7156c4ad49af926e0f3c45149ab87ce1c2a4d3c9a713ba17fc4ce49a78c0617e44cc49a384ce02c24c8c00f002e00643f74959802e003c00c8808928318243008998924f003c121490b802e006400787e8825709b409548ed80321f1a467c6090c0a2672456c64b09ee1a1a444c05100a60e5a3dfca3915ce22f2052c0a515851ea60528a008e5f029463442ab814a0aaa38cc0a51621049e05281268e17029453840dd814a0372372c0a5182d1a4e0528c348c5302945fc45db814a18a21a1c0a50685084e05282128b9b02945ad400f814a003a00bc0a5002d143e052850e8033029400c4547814a295a298c0a50f5114860528a2089d30294290432d814a0cb2273c0a50e310cce052833289cb029437244e3814a1cba058c0a5016113660b38182896b11ac24a441d8a8e270a14ac441086e0e6a147c6930c7617f45a2428b8ca61bca05ac05515fd02b61fd80ac814b0a2c05240ad878e109a052c9a3191e268c0528549132102964d180ad0f7e0294147861d135e214449385370e1502b614a890b014a205c50880b512b202b4493894113d223b44058a2307ea0d5c1c7810b0f7e14c44d38661111202be1d987ba815b1efc1d2880b14be26ec4a08959014a02bc0568b6d0836233c4d94295816a256425a80b512b20a541e38940852b02944058a5f0f7e10744938295137512e607a874c883b029405a8959102e2844212830f06461dcc4058a23185a) (ReplayFast.packedGroup 6 0x12741c48cbf09fe040c60e82a106f209a41a5439f873e145a673cacd1465339603b861f09fa27e436a8beb09020bcc11a84cd18150bce30f8077053a0a84179834309c604840a64ce380e2053a670c14d04ce138a5b8c61b16e11ff607c87fc99b7311465dc537139931160918cb912322b8c65d418f8b8a134c20f84810f76337c03b89f913da14dc2e289cb19b623c432f8c45031d337e29b8994862f0f5c0df83170851337608187e499b712044e789f98c3e27e21f4c22f07d1336611682410035335e1358c590732222436a861502be0d0c01a841b014601ec27e8889073231641a180b106061a3a66ac5691495319e420826904ca138c633880499a7085431d874899a3226411a87e4955f08dc5574ccf8b3217ac5a24033806601045f54c2789fe02c2519ca33045e089411a87ce946722f411d82290fa1134e20f8cce86b7288c52f835a89a30b941748c26898f15bc17ec4d109a6131c17e8a32999f011457648e791ce11e2666c3a50f752e6e5cd848c9997192c3624cb190ee1edc43e4be987f621f2384c7090f6512362468326951b01145468add95da26fa546c045144d294e2b986cc944f1544576888a87d304041f446e98052206406b86e8943709041bc49798c0202121c5c38b0e411ba6212842715e202f41728a1a808b011404a45c987fe288c52f8a8d129d0d661ff842700de064c0ca8a5317dd03360db81ee808b03344df895f008a24b41ff83590b9224441d9894706ae2c1c658807715ba22cc1e58a270dd20e244f8892d07fe0ecc4a38357160e32c456e88b30796289c4bc83eb11e61ba44e9847b13aa16642f380851016205c406877d067a28443d683bd0a22109415e85aa92f30ecc2538a628dd301dc1ab83b3046e19ac150824b060e0e3451287da8b9303344df895f008a24b41ff8359069e2fa403b8947078e32c4575808513e21ba445980f50b160da408587691446297c4a786cb0b9225e2374c0cd137e257c022892d06b2251c1e38be900ee32c45758537010a120c1ff86e913a6179c4ea8bd70bad32c62f186170c3e02144ea89d71016297c5b646e992be251c496861d13e21ba43f188f28dd30f1c03b861d15d602140b4834f07fe217c4d4812f14c230b410386e9193a275a374c3190bda1ba44ea8cad84961c8a624c427032601ba5f4c0cd160e26fa513c23500d60a8414e8307144d298e566880894c31da4504877d0f1a0644037479d834a16023acc16917d114ee495853b124507be13086ef189225d20c7c63b0fe9033665683590a8a256c1ff854f13e2264c066868b078a0fb4457894314c232c43c48a2314be31e4366824b0ae219ac1a689c11552270a066c3590a8a153c4c980770a7a256c656897310ae24343ac83ff025e05a40e083d514c605643c4878b0f1a092c5118a0514b62fbc6168a13010a042c06b8207005207d407285e3028e1b8c14d871b019a04640c781ee8eb3151448683590a9e264c03b853d12b632b41ff89a112e6215c09789430ab61d640dd87690f1202140ef80ad0fb6178c1038587060e1e742e84759878e0d3c1ff8a230efa297c5f783bf17021b3406d85590eb12fc607b8bf08d170ecc2538acd0ff6075c3454cc9894e2b344b68802953b0ecc54e4cb789c2137c3674aeb87fe202c40b8a2314221dcc4a78425185a092c1838aea98b708e462d4bc787662f1a647c0af11f9316e11388048ef30ffc3bc4c0d8f5a16c2247cc8f06f10d66247812f135225ec42f8045125a23544af89bf004627541ac890513e2257c359880b14be288c1ff875d160d0d664f889bf167e2c1a011c3ff0bea30bc405881706b21d440114a2f945e30ba49aca2314be24d440c4a2f945e2b92601c6010d652f6660186ca96ef142428681188bab0fbc2ea4a5d952232dc3aa4a438206006a4fec10316ed1de632f85f116722f6452e89fc8ba31de463c447584aa17d42e88a4308ea3032247c48f18b52c6612a8b18998f095463c4cc58a7a26f2247c9f1091e27da65fc3890086126a614c21b18511de63bc88250d99123e6568545025e1464022848f07fe32fc64286b31016288c52f8943198724d4002434d94be288c1a6448f891e270a65fcb3f197b153c4c9434d88f60e1c085834c996f08ec3f44cb584761f7a582c22d04821fa2247c48f185d1d7623d875d069b2c141a64b3f88f6183c59f8be1193932b602285229907289463c431d863a06fc2154b7986220f5c2124b1b81ea284a024c04900960d3251cc10315221f92333c22d1471148e2a2892886b731e45bc86ca817f02fc39a43599452288c12a85f5163630646418522804728a451183ff04aa1c8458d8c1913fa0d641ad819d0cce046438d871f00461b8a653c017001e1f1a649c38d071e04545d94c2988ca16c25aac46500cd2c6e5118a5f1851123e2fa83ff091d2abe120822d0fa128e6120880493eb0fac557484988be29d22e7c8e10792246a247c8170ea2202c52f8a29144609543908c1913fa320c2e7835b00b60124270866708a615dc08c871b0e3e2f94011c713063a008a022c045091e271a298c21f06dd124e07f8146891f009c022c045091e0eb4249804f00e2212465e826b09d2316429849f396aa202a424c48f092601dc4f940b5875a02d424d8389075a19ac043846d00a61162249c48f075a011405a89f1075a)) (q (ReplayFast.packedGroup 6 0x2074437856b07de26143b589f306a228e63a68a47077d27ce2a4893c930b32dc43384b890df32dc41784b8903b32dc41b84b88a5f07bc0c482d70cea085c297855f189e207434ec5e30bf21a7240ec6750d66202c52f86cb18fa1e9632c826b075a1cb408b452f83120b5c0f784d30b0a19d410b8425060e0c64297882514b6155421981fd0bc621bc3f188de8a5f109418c830f196e14bc666883b09731a5c36642038cea085c4f941898cea085c0c487890f1a297c52d8bd30a6e10cc5b685490bc6181436588d911962a1c469418985ae07bc26985850cea085c20f84b90f4a0f144d78ab3078e076c2b58bf5040602340c6818901f231b23d2c425084e2614191830f119a20cc46187350d2e0d44366873f95d2064225cc2d703de19d410b84b9084a10ac2af827511fe1edc302867509a60b5c47f890303de12e41c18585042e1acc4058817101a204c52f87510e6632dc40e8b3916fe1b2c0ca865d017e02dc340828317162a0439f87a50436190c25d8b2a8437086c2d38bcf0dc5157e1e281fd147225c225cc675063e31fc0fe889885af07bc33a821705ae157c3c4878b0f1a297c5028a5b086614dc5e985ed0bf2180c3668571172612e45d1c90f122a241c091838697270eb45788cdb132a272c135866a8abf07bc16b86750946085c20f8425060e0c642af86e98bc617b4301886f0fc62e4a2afc3190866202c40b8a5f0ee6157c07a874d009a238c59c894912961a9630887e28abf10cc4058a5f063219d42978ccd18fa09ac2a489070a6e1a94487452f883e238c46f8b6d192e23da16bc67503de128c10b82d7084a1e243c68a5f14b61acc29b85490c0a17b42fc88d31196236429788d685af0b5c3b48a0514be203436586770d65128e0b483c5079625c434a83a718350b5e33a831f0632230c45e82d7097231fa16bc3a707d6339c3aa41ef89a6161433a821703de21cc2b582d709461aca16bc87d110e20ac405881714be28445bf86cd0abe1a5c1e383c905ad1a5e2138425017a2e8a2afc875175a0c7c34b41ef83de128e2af84a283df21f41e58675042e10cc0f78817063e2fea357c3630dd1196e284865a819b0f5406644758d5e11d249ac289184102d603b80b48eb30c5466945d18d5a17422f5c6af0bd51c0e30b87028e5f1b5c3974695883e1d6232dc6950cb51ac658b8934869b1ac4649417b8d5a0d320bcc17b02f130861358ce88e9317943a445c9962e172257dc3a915f5056658b8158964f09dc63a44db881e2c9a05fc4db017d307e36a8cfc96331b5467b4af1874e31122e8c4090ba1214e58b885295630ecc66445eb8bd62c62513c6a91561277e0f289de80eb01d4645481983c630823fecb1710311a6e58b8af088af04043fe44518b0a289a126c3e1191107c61d881f081270864049845108ae16c2049c31f085632dc26985850432308c3ad80930d360dac5f880eb032a093234dc69b06aa0654614824c947307f41d38883159a28e2437c3ad0bc627b443789a697270c1c1d68c1f10de23a234ec7e31225128e302887485af21e4666887683df21d435988171422221c41584d30b0a1094213831906460c3c0db88770dde07bc6668878842f0fec1ff891b042e0fec43e83ad07e6341210bc69d080610041ff83fb09a6161443e893f10862f4c45088c3102e204c2b581fd03b6181450887730ea21ccc47f8ca111c6085c1fd83f304070fbc0fe841f17ea02340c4818d01c203e407f83a102ce26cc05081ff04060b5a10bc605184e0c7c5c9842d194202fc05b867f0d022e2c3ad82810506197c32e825f042e1cfc37187a50946190a613c0eb13df0d541b4469d87fe0fec34e891a93d7210426986b30a6e178c30189eb13de24ac61389228d3b0fec1f98d090d3a24fc49c88431a1a230c1d68d0497a71acc29b85ed128a2f4c4a5481d808e012c419831f0e6f1814140469d87aa20ac44088871a1a21d434e8323037e10b43c68a5b0abe1aca34ec82b1102221c686887507aa100c20084d30b0a2d440f7855f8bda17e439b41ef9056221c38987c310ea220407a86b31016205c4068773141e0da440e81ef0d3a14dc28b855f0e6e11e44184d0d8c0a342e1048c9a9a130fec68488fe98372a443aa8acd183534261fd83f31a0f21f41d38d058fb2340e29b8944903b25d440e836899db202c40b8a2314221dcc5f78427142633b46164c2780ee1c8c23d849d04d22bf46134d018bda27ce4f986b299ff070c191842a964b2ce42cc8b24983b1b2c33b842487d30ecc1f44a8b80ee307239bc54911262c4c5458884849b02dc0e4824d14321cda297c1230a5d0b0e16182829947202c40b8a5f1422328c36640b7808e02da066ca110ee610942138323061e0332238c3eb08e11c26033870909e511c6329823d0fae11c267ec8e90fae23b600b800f11d933ee3eb8a5699f30f144b885af0faf15a43eb483995ca20e46044cf787d6193467accd50d8933ce2b583ef0d892e8e0cb8734837306e45d14a8197162a02678c3bd19df07e412e45ab88a2115c2d5481d805a2072676c1930dd1328e1868427032e328a669c5f119a533ae201873499d3099c1428c56829701dc4fc814b02461202615c6bf152510a60d984e3085209a46154c6780ee1854150829d068615ec0818c66983b076c080814e869701dc30b847b0e06) (ReplayFast.packedGroup 6 0xc3c0dc42d38c3e312a167c61f06861e82161c1d30e0909d6021845882ef10042018a110ea208240bb842c843701dc4fc83ad0f6a0bcc240406d8c3201b42368bea842f1934679420387fe2c5c6168c330ed206cc59041fb957230b20cbc5990d3e1c820c7c64b149502d6081824106fd00ce0a5861f006602d20c4c6a115e215240c74177816e0a0a0b8c3fb194505960798789062e109c21281b706161bd404e87c90fe61d140ae88290e021e0c0f7415d8d961b3433484b10c5e18b423c83bd0a1232ba079c35714461df452f8c79077a1b2c176862f03de19a43a387f281070d5c04987b70f121e2c511877d14be0b4c0028c79080a0ef41df86cb0d9a0674127862f02aa055c33484b30fda1fcc2b2808314321bd407981bf02ed024e2a68092820b2e6449c40db874a304a049c6a1012502fe5108496812719d410b815d02e2024c05f87890f1a288c3be8a5f14b6155429b86b3073e21442a485ed020a059421184ad129e092c0c483c701b506264a58949187224f20b2c54910fa2c4c4488885112632b463c41058436234a05fc09302e2057426985850cea085c0cb856b03f6080c05f81db02ca04141b2827503120d3c16b83c705860ff416788290ed21e0c51c42d78a5e238a161c3c7183909d633a821702ca0414219827505850b3e52f8cb71446012421284270646065439a42759016288c4a7824b0ffa042c1a78a5f196e012422a8b390d9a1b2c67685710cb20f1c13a894a858719d410b809309a616140ae8171032e07ec0828203017e05941b284331016297c51188ff18f2001436686cb18fa092c08585710cb209d62958116820b059433a821709a616140ae8171017e20fc492839f1236202c52f8b7f0d9a1a5c1e388fd076604120b2c675042e134c2c2815d02e2024c0cb80bf03b607ec101856b083e105c4608165101614dc35988510a92234c2f6821b91ae232c59f88d882cb230c1ab81fb117a20d441988cd14461df452f8c7916fe1b34365824b0d2e196413a8101031a061c2cf8871011605443e883c301fa058415182c2817f19d410b809309a616140ae8171032e07ec43a8877017e17b42fc88930d4a224205fc87d02ba21ec1ab8675042e024c269858502e221d4219880b101a204c5118a5f0e6631e40028b7f16da092c5b1889302ca0c8c05f842a84070f141f78425084e23ac471883711c20c8c18783570e6a1cfc40e41fb85720c6421283c50792313c43e88c302020ecc56681b197ee0de20cbc41f115621cc417889f0aaa228444c880b13d2297c366889b16fe1a5c1e281b1076608bc56684a719ba0de20b2ca5f110e20ac04e87130e8a1c7c59c8b7704ba07ec38640bf905602fc33f86590bb2185c2a48884812705c40ae84d30b0a19d410b841f063e105c0cb87790c0a10cc4058817101a204c5118a5f094a28443b987510f5a1ccc0248cb7084a10ac0d98195017e1cd405b82030d0202cc1418b8b050218c4103824b059e059410d83090126252c4a48bbd13e5086e103863111fe240c48a8357000a086c4898bbd05671524483421b8b4e086c386871b16ed06c64d7889c82cb0f140b28101070105961e2889b11420014366810b0ae20e0407d81030fca0594009820503620acc05842cf85e202aa161c2cf060a02c20cbc31f02e2057426985850cea085c44f883f124a21ec1cf891b0c0a202c40b877d14be28443a886cd19462dfc1fb842b032e0f1447e80b702022e72101c0bf016e0b0c34041718cea085c28b8171015e080c3c48a230efa297c29b85491a020b5c06dc357000a2dfc0f78b630e8a2b4c1df80db02310b5e4a2893d0eba252a057c3cb07ae02bc34a420382e2145c33a8217084a109c1fe831905ae230c49f88e3015e14bc10188fe85af06dc0b885170cea085c1ab82d7101614dc35985ed0cee1b2c41487010f0600141df81ef01b61d14569811885af288c3be8a5f009232dc634874116da07ba057c87d118602bc47141ef86ae33c463c41718a2e057433a84d30b0a085c18f86050866202c40b88131446297c2528a110e66012465b8425063a2de4215816f02e206dc6348537013a1bd438387410fce1f243d981ef05ae1b3228bc15d0cea085c492887b073e246c40588170796297c50886cb084a0c7c18c8677118223841018c8e895b243c483875d12290e7e359860502ba19d41cf44a594be2df21cfc87b13d62302101c3d501ea057433a8217040610cc40b87731426238448f883f118224c406686a5125d0b5e23c84a5096215243218b8e83df32dc37a87b30f920984302843310261ccc406853705ae1b343d68a0f03de11e4256850b0a92145c27984650d022f942d2870c85af1814219880d0f5a283c0f788170ea2247c5ec8b390a1615245408b550a2d07be2318639073d062634e88de82bb19d410b81ef05ae06243c4878b0f1a1df452f8a0514b61ba40ae83c717a5057652d8c2717a61acc1a881df16da1d3428985f90d9a1b2c1de83bf0e2219740fb81990ab2057439485a08dd315545e9853703fa2db42a486cd0ae22e8a297c5e30bf21f8c4a441898cea085c29786e9078e2f4c4058a5f03de062459c894b0f4a1b2a374c675042e14bc0e381ef0312107c21283070dd219d410b84d30b0a0b5c2978425061e109c0d981c703de062410186b31016205c3be8a5f0ee6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1acc4058a5f0d961a8430086b31016041435086010d66202c5148a5f196e101403a8249144601240c7880d0f5a205c3a88773012605ec1a78219129e1be45f88bcd049e03ac28a8009067a1fc42cd866882f71a8430086b31016297c36685710cb210142c28a23102e28443a88075049209445148cb70092063c049854902f5094665b86010d420854188827b08560a0c1288195016d092635086010d66205c50880931266227c36a856b0baa23843db891a80eb101402d86a10c021acc4058a5f196e205c5088a2914462de410d8049031e1b2c35086010d66202c52f85850d9a09241ea80748493196435086010d66202c2a4881714222de452f80930d9a15c40bdc2490a6e05ea124c6d5031213f42ca81b308560c1c19341898312241a0bdc9e107fa05ec4e740758d421804359880b1446012440b8a11063a297c65b880d0f5a024c1868427036e1c4c04e82610f861fc433484af0962166c23c8c2900e9086e04989330a2e238436a88fd07d61f5c5a1418f8d42008c2298b3680eb2f941a6405b812610142c2882b110e21ec44a805b0daa01d4439856b0baa21dc0c7887907a6087c61687691412288c3c68c490ff9063e1f680cf831e1b1203ac40510ea024c44a86a1083e05a403a8817019e105c43c40cf883e1a84049889510ea05a403a880d0f5a205c508880b0efa2c6443e896f10ee0d5c07983bd0b32179c21282bb195101d636a86b30bce17fc589889300ea221202dc093112a1a8420286010d66205c50885d910f22c6465840438d42024c28484050b0a16840218863135a277436a805b11ae033c405881714be2844124821b116a244c2b585d50c5a23d2124c6a1080a1684021809313ba142402d88d7019e205c3b98a111016297c4d6897f10c6092448980f507aa0b3c1b48425084e06fc0db86cb05d231a4637848c8493107c20285a10086024c4ee850900b6235c1d68865192e05b6672814b8a922662067c3ad10ca1acc2f185370a92272c4cc812315e20a1c17984fd15c6052c625803f0491016e04989dd0daa1a8406788171422016c45a81fd0ad6244c2ea8c9911e9033e3598c2f128214dc4ed82871395016e4d6897f10c628441048b79122623d41d383eb15221d545668cb48087168435080930a12101420f80cf1016205c52f8a110ee605b402183f70946152402d83d30abe13f4256889905a6226a02dc09300b6159c2af405b8d42109421380bd184e32dc2c2821f06160dbc1b380e501ee0d4c02d81950d2e231c42683ad0ed6052a251c0930d420f541678425084e309c2a48221043e06fc0db85670d960ba453843f7883e0fdc10c8c99059e1524251855f095a26ba2afc6d51152085c47444a39932024c2b3893c859f03d45e140438daa205c508880b14be16142af8043043622742b585d511be313c41d8cb70d4217a210dc41f074e07f444c8af1043612042a480331151086e0fe8c971131010e2af88171422202c52f84a3117e20f41d68549120e13f430f80770436312c1618beb059e010c12444a38daa1a8425184270366152433b84fd0d3b2cc42ca467791962bc466f455f8daa205c508880b14be19dc2af889d0ad617545d8455f812607f42a488a90abe1a5621283110acd19fe3db88a08cef205c508880b14be024c5bc867705661a542b34677902e28445bc880b14be024c33b881714222de42a481888cef128c2b3c4fd0daa10942138307036616542b886cf0cb20c9e597868c831329cc60f416d8a12107c350840501261684067880b14be205c3b98a110312245c193856702d9190e1e3894c82db101404988b911b60eb4216807702da048c2d3c537139d159e04988db122e21ac65b80f507aa1094213842d06de06fc0db876b043e0d6c4f043278ee60fdc4a641898126107c1d381fd117207ac5bc88db0312325c4f04189874e06220f5c8f907d61d5411d8acd03d5033e35985e70c0217fc29b8567019e2364465828711a5033e36a85e3075a0c9c44484fd00ee086c1618935019d159e2f189fb13da269c2b389ce8b431a840498509080a161441588871122225436a85a110f2169c405881714be284420b88730ad6175443b862d87a617a60378195084d105e2028a77082d176650886d5110e22044158209193221cc10b88768b4f1acc2f185e70c0217fc589889310ea159c44245a18126225436a86a1083e2c6443e88770792169c359880b102e203452f8a110f5a1b2c21287b70cb20c1c43a85a111260b044f38884858317a416088488b4f179c300889310ea16861d28cd6864f17fc2f3899b168e26520e4c6cb084a109c17480bd032a0c9c39c81c88acb1a843008d0a8a130fec4a1850918d5145e04989330d4203d42a489230a2e205c35985e70c0214dc49888c10a5f24ac03b847b13f1145e27e83d5123e20fc492877304120dbc460821f0c3e312c470450981260fec1f9840517d2341c4a4894d11fe013445089f3095b1b54551442d8a920ff203ac47b19aa01d220bc093112a0f542a4888509fa221c440882b0ee608241b78875043e187c6258876880b1a8420f804509a6222a0bbc6a102ee326a0f5c01b045223e203ac4fd00ea07aa201c5e516490a9e1ae82a688031ab417843fd9326024c4ce43f78432077a1cfc7d710210d6e59c8c5109190c8e356835a85e3297c5118cc285af) (ReplayFast.packedGroup 6 0xcc45784050ad6161402e88ef00ea271400f85d480eb00f401984051382215c4d085090b0a1a842fc86b31016205c52f8a11084a0c3c25c405d807a222c01988af1382215c4d08509080a1614350814b138a12b44c985ff03121aca021c03d083e0174021855b1219010e01e807511de01741e28033115e10142b589c10d42180435988170ea228444058a5f1116076c4d085090b0a04042cf818d00861294045831f0ff610ac0ca80fd016e1fda03ac03d13821a8430086b3102e1d44508880b14be00cc457888b0a1210142c28c9904a224340fe892880bb00f44e086a10c021acc0198857134214242028585194500ce01e888b0a12101402e80af11a227044b98857134200cc4778075121a03344e280f30bc617fc62584fd132503ce4d0885712e6243406686a10d66202c40b8a5f14220572066c6a10bf2033464d407587d61a2a019c9c111a225cc42b89a10d42107c0a589c50066243410f8075102e1acc2f185e70bfe270c4c9807701e60c5c0fd892881e70eb444482c302bd01d65088773084a109c4ba830b18d100ce4e0814b138a234435083b3128600cc49480751326187c03b831713f21e2402a80f30b8a339203ac35702961a842ff86b31016205c406877d01e628443d683bd084a0aec15e84c8806723441d9814b138a107c5788bc7137a01d424080330a7e264a0a5c6a10bf20c645dd86b280eb036c5ad811b0ff5017601e89c112e6215c4d08509080a1a8430085650d66243440b8a1116f223bc1f58043063e10941e589428087161400f839e807b1014049803d1122277402188b5095a052a02dc3b31515010e049803d13ba010c4978509080a016c47a807500ba244c1ea82c080eb024c4ee89ad12fe218c02e891307aa082441480930d4233b458d86b3141225043c6869480bb1b541f58cfa80b7024c01e89dd008624bc4d6897f10c61a84284840507ae016c4898ced16361acc50485490bc61e3418b899880b700f420285091122010c497805b11ae0f5c04989dd10ca26b44318585076625240b285c502d9016e01e8043125e26b44bf88630d4214240118b7913b61e243c68a2314be296c35989410a6e1d744e5403d8086024c284840500b601d40bd803d078a017407f818f0daa06c40e483c7042e15ac6034217807a10140bd80930086142402d807500ba063c07f86d503622a0c0e4c6d5113a085c46f41b1878a0d9467c418f80ba03fc1e288b906ca0616321891681ff061446d405d878a0ae41e488c3189e0ecc56688a1020206c201ec17b00ba1424021807500b61a842028585007a03fc0c786b30aaa17fc256855e831f1a84049880b102e297c50881c8830b1b5445e8217113103fe04986a1130e21ac4da88b911b623e40ed856b07de0fa448b8ced0d66178c4f689a70a6e01dc4e7847b10b20e2201ec17b00ba1424021807500b61a842028585007a1b5407f80490d6615542f185e70bfe14dc0ed856b095a266c2c88597132a213c2bf850309f202c43368c5d194d01264058a2314be012465b821a81ff1a842c288cd1066226410d84ad16061aca01ec17b00ba1424021807500b61a8404984050b0a21ac4da88b911b6076c2b5818f13c2086c35985e3134e14dc03b89cf08f61c0c1c480ff007a18ac070818484371a840c4c80b102e297c50885e882f714240218075015e0174284804300ea016c3508093080a086c167817b0d66178c2f385ff0a6e0b4c1438b1b031213f403b8c4b093a23dc23d88f085a7236446582e911a505ee40588171446297c508817a859f086c02e8509008601d402d84050b0a0b4c2a4831d064e13f430f8077093a0bcc18b878b140a14dc1a5821f059d0d2e48a847b121d0c5e27e86d5062d0bce30f84fd00ee127402a85850766339423d82f30f12288c52f8049196e059468142f38c3e13f403b849d00aa1b542128429060e0bca193c98f109a24f40b2c0930d420d5c0b2431d8daa1a842f386b3102e28442128427060e06cc18e84fd0c3e0bca18ec6a10bce1acc4058a5f1446171423f86cd19be15c42948b1f12790b4e36a8549119613f416985e30bce236417483b8862f1094213830703660bce5068a9285d313f436a847b15fa12745b78a210c9619b434342d38d421acc405881714be284421381b30d39086e02e8509008601d402d809311b6086c47c8249122e0b0607a8a13050f1da45048a2314be1e340bd4249876608bc1f58a91159a290c1bc421b8a12010c03a809311b6017402d8405031e27842a483fd0436245c2c5810b0a6e1ee44e7421b8126107c1d9834b0b4d063e04989b510d6261c35085e70d66202c40b880d19da288c50887ad122e109421383b3058206cc1fe8077029a042c002894c82f732dc02486a102bb109421381bf036e2e6a02ec509008601d402d8093080a24cc460805d113e12b42a4892280bb024c49986a10a2e086c47e83d700ba1b2c4148823104a28443d68a5b084a1acc0bd85ff0a6e24c4297892280bb145c47e83b3012624cc36a88410cb201742f185e70bfe24c449184fd00ee319c3438beb046a133202ec5171236086c1eb88fd012624cc48f883f124a161435086b31016205c4068a5f14221eb418b8425084e0ba40db8713013a09843e187f102f619a40ae805d06be0d745bd417b876621042e282c119ca248a03ac6a10c02)) (q (ReplayFast.packedGroup 6 0xc541828ac50d26224c45b854d00bd0a3e1be80fb1126270c36c8b4084f3113c22484150f5105de0bb89cd0a6e270a10dc3e1174905de11d81770746048c1ce83e111062b341bd810314ba09e4582821a82ef05dc13dc54d138505de4f18963006609ec44980fb02ee0052143c023138509ee4f1896313861534449803d00460e9c5828a64826716140994015874e005408d82ff073509e65e382250fd1097e1f987d884a30de408187e883230fd41ab86a714221c043c187db084e0e341de819105ca02f413c84eb19dd08ee4e1854d112508a611d82290fd104ce54289d5008a04ca124c10107620f7a110cb51084e0b5c212421b83fe0912073c0e713dd085e03b86170539083e58b83510679047608e852c841b0efc1de815302aa2602101ca99154d07f61a88b17078e2f9a0fdc391071a066c08c40d982ca00a41de83bf0d9618bc0fb80d9055907d60b280290812001463c83bd0d96035c0fa8756825304dc06f812883d7092c34d41c984be119c3cd8744837f102417841b58c3218a20d8cb290ada228a0d3c40910a5067e57b836c833b152c43f41998f321ec2021c0431115065620683bf03321b320c7c5491115062636b871882f70d4410f83cd06cd05de1d284c282e32c5c546416d8fa6297c514810f0a3a2da20b2c40b077a0bac365410d962e2ab202fc5fd0d660f4431d85fd102e20344098a5b0ec21d443d6873305960b1c02f860717aa2d9c2da867b0d020a9425e820f08ce05543ca879306521bf42be8579081a06d4086819e82bf17f454f8a5b051e1aca0aec63b0e9101b618a806c826b25844728215118904ce2a888928263101c0ce87fc81ff0794562804481fb0e8c1cc40f984320a0a066c0cd026604d442940cd819a109c098839281e70d5c1fa8660819b109c51287fc816f088462040af929a0f2447c408b8316030c0c34083869e0d4448d406d8bfa085413d405b934a25dc42d8a6c80930abc0d34023804610b4011805b009200cc02186a1080a191436a808b00da11c405786b3185e178c30485370c5216f44c7884d12d223a44ca893d06e20ddc65c8083124502be202803300461b5403684710116191402d80490d42202c40b8a5f142210945bc83070d96196434684f90de501b602480230066191420286d500da0aca045c02307f627ca036c6a101ea27cc1fd874d0ed228245028a5f0f1a203436584250d6619641838c708047016c13b804900861a840498033080a107c036898710d626d44a683fb0116245c05785e30c1e1acc4f088170046284449987b7074e07aa057c6a1012602bc5bc87890f1a297c52d86cb185e196429b89e1162a273a057cabb11f1022e20f84050066010c02d827700da024c4a683fb136a21ac4c380490d421614623820913c220a430785370d962a1c4e7406d8c8a1b5427e86190c521a443438c9d059a0bdc1a381e51855016e02d842d00b601240b48033080a107c03680758a92232a036c6d5186e2dc430d87e307e2139202dc0490086024c019840500b621ac4da88db129a0fec03688f90d4a09244f0891701ea1d345ab8769141206fc0db8a5f0f1a0d6c212406d80ee187404989b510d6161429b89cf00da245c11b866b07662bc412582a112660c1c64187da80db0fec350835101ea1d345ab8769141206fc0db877d14be1e3437f83bd0d9a10940ab82e311cd016e0b4841f0c8a1b5427e86190d0e1a4431485bd05ee0b341f88c3706e20ddc41a834709c62b0a024c6a1012610142c2804900b601b443589b5119e01d4359406d80b6101403685490abd01b6024806d0aaa205c508867e80db012418884050daa00cc322805b00861a842c281db0ad61b141f6806d084a2c843c4406d86220fec49e893f108624e447f8609042205da02dc0490066010c3508093080a161402d886b136a22e4036807582e22532036c1db090609dc617853713c21e3c4e78b3f08f62f74136826f02462bf400d8a210925016e02482770086024c01984050b0a107c32286d509fa12b430c86290d0e1a44455882f0aaa327416682f71016205c44d834714be284464680b30d2a0c346754049808600cc20285370a9201244ca83fd119622a436a8c370ac2076c2b5893d120e081c04582031245012602180930066168c2028049161203fc30e805b078223e202dc61d095a1f8c44d4049880a00cc0498043016e152435085a30b0a012435985550bc6076c256898710d626d446d807700b6245c4a6835114c2309c3a681df01ca03dc106814f0dbe0eb43f0893300ea182a024c8171422010c0498033080a161405b842500920c1c057806d1172236c30e8077075a021c6608ba1003502de1fd83ff015e01b44a640af926612b444f406d895a01b444c408b875a048c5718149153203e43e340758d422bac35985c90ed21e2458d835880db0eb430d806d00ee27e4161808700aa0d0c57f829f02363382021c0930066101444a8043078a191436a8cf48087024c44a86a1006610145f4807510ea010c40b8a110bb2109443c8311163221da03acbe90066024c44a84050daa107c61b8b710c3613943f1807502d20fc203ac033080a186c3f188770ac2081c61b8879110e20ac2c2887d06a229840ef405d81ee08741b740438d6618244428967149500ce20f803d111600cc457804311a21f2c486855b007a) (ReplayFast.packedGroup 6 0x2244df83510e8603dc1b588f3125a03d41d588b308b210b2044c9bf095e257c1ba8b8704be1814586880b102e1df43b98751128e0d443a188f307ca03dc496813106d6039407780f5111e22cc00382bb07e610d420b887101121b040bc8182826303dc496895f161a205c3b9874311e60f941a887511016297c3be8605162e217c4bd813101ca03bc1b180f5111e0364459800707e60aea098cb0d102e1dcc3a188f30432274c329820701ee24b44af83e506a21d443028369079e22cc5208417026215344478007075628b4183842b0502047c156c057029904c607b892d161a205c3b9874311e608644e98653040e0d441b483cf1166290420b83e504962bb41d58a2d072e047c21540f7961a205c3b9874311e6202c52f8b1716fe1df4511885f12f62f6c63c8bc5081229bc127865d026203dc54486f9040e274c3298317160d03de1a880f701ea03ac15684190785097e4df88d515da12bc4af8b8706ea2c5c10b865f0972202c52f825f125a2f144a3425f895e257c1ba8b87042e12e44058a5f04be27c2261c3b5086a068423d425f876a097c59c44b98bda10ca25bc65f162e2f14258c7651549085e2588b170d66202c51184b70962257c1da89bf097224b42618217160d130e58b86b3102e1dcc4058a2312be0ed41038a8901ca03d445980070986042c0a444c3800a251a25cc3b5073a048c4f844b7849609ac4968c79128d12c630185f913a6265c4df853713e20c741c38303023a11b41328808895f26fc58b84d2894b047c058401380261aba251c3c507ca2d640cf44938a6a265a248c93b12b10cfe3b9817a817309541a78b1707222b940cd86ed12a60b9c05c8c9484f30cfc4c6400b801609e2240c00b13550af600582bc8577002c15d40ff801603fa0e5c00b039509d600582748557002c155447f80162b121bbc00b06ed11ee00587a8824f002c093447180161c2a06ec00b01b9116600586e488a7002c349432980160ca21a1c00b0685084e0058212885b002c2e6442b8016143a214c00b08b110760058afe8837002c25b44178016151a207c00b09d10cb6005832c8667002c199440b80161572058c00b016108361e8820c880f247444f8b4d12650fa6022880307c20dec1d883f6808b01143fd89b300450116005841f07d2201c350804508b21fec01980930046168c00d8b2d078a1b542e086c5047a15ac4b843fd87c20ebc22743f7900e0fa62a687fa8587171416141758b8a05d2094c5c5025100562e28014807b28ec01e4217842e00f2191c32300790f7e2d4803c81b7036c01e43d798be00f21e0c7c100790e865f0803c873f2aac01e42ab855600f2095c12b00790e4e52c803c87132b3c01e43878e0600f21bbcafb00790dc6500803c822f045c01e4365870e00f21afc5c518f50d762ef803c81bb037401e435b8b8a302a1acc5d700790d3659e803c86972a6c01e433d971a00f2194c5db00790c9e5ee803c863b2f5c01e431996c200f218bcbbd00790c3e5e4803c861b1714501430b8b8a1bda181c72300790bfe3dc803c84df09bc01e426984d200f217bc5d300790996132803c84db09b401e42f388f600f2178c66d007909ae135803c85d7185401e42e98c2200f216bc61700790b4e307803c859b184c01e42738b8a09ca11dc5e10079064e2ee803c8153171424040a78b8a188204fc5c508fd01564ff803c80a7183401e40518b8a1892027c3cf1635004e0c9842680230d3c167400b809e02544058a5f1446014c353801300160044632885d151e29bc28f8004809f014c35380a9014e027c3598a970bc6015402780510a6e15142a4885d10c2213c24e87b909fa00f42f6886c80a7014c42080550026002c028801118aa0eac296885480a7210405480a700a6014420d83a08047153401140d187e6214a01ecc7313aa034463989d5007a258c36c823b03ce270c2a482cd13350b3e58b8be6859b2b1c4854287902e20343b987ad055d00f64a589e3007a24541e3823b025e0a1a163c80b102e1df452f877301b2077a161c3030ce50b061fd80d8857b01dc091899f0faa2b1215dc3ab088a0c1c287811f028a19f41cb42af947a087c31d8724853b13c41908680851f07641da8b0a84f701dc1da82a084a311a454a4229940a2034601420187ce30c20bac5010146187c62b413380d63132094c6d70682191430d868902361f5433940d787ca062202fc0d702e900f602f896313861534094803d13c504a609989d513c6017c4b189c30a9a0a1c04983c513c21b54094413380be04ca0bbc40f0949017e02f83b10475017e1f0805e8253191406886c480bf09ec02f40d18ad2242a02fc89302521cec0bb805f18e627544e181e70b4621a429b8549139a266c10086d9089e0bd419980b11442188c06889df029a149424e420183ce06ac2bf8afd029a124436c859483e7202c3594177894e25b43f4412993b61cec5828bfd04a1017e02f844913861b642a289d480bf04a4449805f116e07840bb405f80be04a4449886903e61ea40ea817683e705a402f81291216110c1bd837d007e07cc2b487d70d8a194450f810683e7224c0bbc41d13a904a60bb837d0252079c4e1879d0a5632ea02fc37d02ee252c1bd803f040e111c1478b0504521fa447b81f3044a08040ff88d913b626c44c1886910ce1b5c3de89e10cde))) (q (q (ReplayFast.packedGroup 6 0x11659480170032003c02244f988b213a624284ea8957006449344a99286222c46889c5185e197c5ed880b1252297c1d58b390d560fcc3ec89bc86c7154444541d183a20d8a250c0170032003c210c5490f8d1066224844f082a10aa205c54d10ed0e3e20584b8846b0bcc24a41a7891e02c451084930939016e0f38148800710642108235170a26d40d3895700060e3c484881f11d6016c4dc4419884213a211ac9b9034e255c04989a0813711643624099846a040c3b6409789221a42001c0030831016e4d08023079224fa001c05b0006242202dc9b91342069c4ab84ab0952128404d8099012e024c2a68033136a14dc4438c9d067a016c11682c904e913d624e849b098a003a0d3c4f50006242421089a10a9a221c0f384e907c212bc55f81a689eb10841cf44f381620ccc178868e89d7079c25744e988b2069a0fac6ad03e907be20481ee89a31ab426841778d5a05da108c3b5042101561da805483a30eac0e84089879602220bcc3b502f109e60f1827889cb1ab45e244e38d5a29ba15ec3ab0579002e1d4800a81ff028c07f41718dae05c20f6c58503d913862c2856e89bf161436e44dd8b0a141a269c5850b01001e2ca8006899b163c00344c98b26001a263c591000d12e62c68006895f165c00341e583ca001a0f4c1e9000d073e0e7800683a7074c00341d583aa001a0f3c1e7000d12b627d80068947140c003449389fe001a248c4fd000d123e2bf8006890b13e400344598ad2001a21ac4f5000d076e0ed8006881f15ac00344058db6001a1fcc6d5000d07860f08006873f1b6400341718daa05c2001c003119a2c5c1fc89ad0c020e7c35943f9881e263c1c783f880070e3c207898f00060fe60d383778ca20c620d3c019002e003c3c34003886a26e41c7840f131e0b5c1fc8077080a0ddc1da81e70006249453c814f11d6042c072893f079a069a202c957137204bc01943df85e6064a1cbcc0916a617aa1c7c9b9162e0e3c5c1882514b616644d68aa5185e10144da438f89be138458b83df135a179c1c787dd104a0e5a1efcb1707be26d42f6838f0fba209426f8b6913710f7e1ef8405880a23321fcc3f9110d10162028435800e10862a289a0880b0fe444384050833263c207c5491341101630d807717d626e4202895706821b442dc827a880b268401183d5095a22aa1fcc54d13410f7e58b85f5071e28a44058c2e873f138440584df14be0e5e36489b8871f137427085ca871330ec4e2432388120c8a1bac3a719710c763518acb0bee121459b4305876227f2108c47f04ce20043ea405584220152140c77d14460d5c1c683bd04960a8c1824013869e2c5c359864f059e202c40b8a231422004c1c7425f8c3e10820ccc4bd08ce066427941978cb208ea0bcc1e319c505d60e58144826f09ac1d488dd082e0e22033c3b5101d001e0cb8ca5032e12bc4af8067170e275c003891107c205d414088f302f224b41d18b95042604dc0e8830b1769074612f81d1066504de1f08ba5172a00fc1d18317143e09145da8137073d0a061f0864d0676131a0bcc9d902f2065c03389d7137e2c1c241828114d10c5e029872e850314641408996832f12bc4af8067000e24441f0831712b105e60ba88d5095e257c4df8aed02f2274c10a89050d4e166412a894706ae31e420481970eee14446064281863a0b341404067937e2bb40038911095e257c1f083b10e76019c4798a9106e9019e257895f02f2274c4df817511aa019c4ec4179800e24441f083b10e762ff4404817914350dd60bc848e80cf2c3440687ad0c0a085431d85b508c60c54302815f0ff21a0410a8b0d0a92205c40687510f5a0a0c2da80bb08ca13cc3d887070a9a019a1a5c3b1164d0c5e4eb8b8719950b26179811c842f0f2c3ed41b78c8a0d2a05ac3a7016905d656e812f02ea257c20289d882eb001c48883e1075e09340ba8add02f3001c488810314c505d60038911075e1dea09eca05101a30ba098c417081d04a623f814c81bb0d441e7836681130fe40db8426800f05c4003854d137d001e044888f000e235406e841f128e04a449689d713b212dc10b412982f226fa06ec3b5137e0d041008131125a037409485b3148a11344d180b1024604f44e48a7b0c3e124a094c3b50682097c1f2894706a2080445980f506c2105c03883df02ea265c094861b13a6166422f84a282530d0420b807107be0ed4150829f0f420e5440c803f059204a4404425f86c6111c209847e81bb0ed42f180dd132e17cc1bb8211871201c420b40dd86820ed403b80dd14f605d423f8183882e11320bcc3b513e20af45834131876a0d0410088b315ea27644df8b1b0ed2288c4a38c7904962c1c03b861f053d03de1ec8530800f022407b89d7026209dc447841f137e217c4d489d902f2274c4828b0713e20c5c1f3800706c624b44a3825f030608421b1c3ab068b11242278345082d0c5e13b888f02f224144f889bf0a6e04c44e98b070906276442f89a9116603d410887690ede28544a3825f125a048c296831d14ea1664288820e84bf1da45118483000a097c08582fe850329542b7425f8ede285437d8769144629d423280b884232bcc1b5418381ca12420bcc9bf0a92265c4b389588263081c10c821113a6035c47940f7883e26fc07b89d90262251a07bc9d9111e251c58688170ee6) (ReplayFast.packedGroup 6 0x58c33880e3024b09ac1c940e3967220a43b9836d01ca038c0bc8125105907d6373839b023620b20dbc051007a204400b8019001e2dbc13a8a950841044e089803d0472089c20d8051013602540db81f50b7611a465e41f585d2187430d8289052606744c98a6b15c106de02881898a8a026a089c05113ee026a06bc1130a92035a04dc39f0135050e0f4841681af044c06b83e1007a08dc0a18aaf0e762daa0a1c3e1007a08b41208051012a050c36b86190d8a1f1c00b873b08a211620a1c22d0482050c39d8a8f0836116c3e38cd905a62f6c3338537123226420a1c22d048208dc0a181518a9a22520a1c54d10fa201c44282d317b6050c43d411381ae0f8401e822d048208dc04a894311a21fec089899305a618644e28bdb1252050e1d1830b1729044e01e83e1048208b43fd873b0999035e1f0803d045a01442dd8275002e1cec26584690d8a20841cf4051807a081c04a85a30c6219443228b2d0b6e2fcc32985b91022005c00c800f0de6024c401845b069a197c06b87c70bda01445a48aaf062a2d7c33d849b07e610243ff80570cce1d4413e824b01f9035e32880cb8a922042028c03d0b6e19143288017001e006422d834d012a168c59688110126200c32986f30d6a2fcc1b083cd0486032c25b8c5a807b050c01e890d16562d242e08469056500f60db803d078a062406b865109aa17042de846909961b141cf805102260f34477854311d1044e602894280a30b8416f833508560ce4221843f19020adc0288bad047611f4090820281af005c00c800f17ea10a41e6828b0b8100f60db80950b4600f440880170032003c5fa84290b7e17042f18b2d0ca61ad437980cb168612dc21982e9102e21145b740cb97ea0d44167843301ea205c2d7877309021d0c5b7403d8ca216f42f185c108d200f4167806586a2019201ec6510b82132c26a81b701ca00f41a88083027e0f9c631805f831606340708294807b039432885bd0bc6170423784cb098a11a426a81b7012a1a8402f803d013e032c1f38c630316063422981cd073e038422081dd0886076435984d30faa14a403d880b0a760a5c511824b0225032e072813f02a209e409880d3019601f6405843280bf035c32885c108de11a42de81b7012a017c35c83e700fa054653b8555140e045203ec13f01ca178c26286a100fa03fc218843b087a11fc359880b0196034c194839900a20c04346407d827e03942f186a100fa034c06581f281a7227c07a892880fb0eac069811f023610a40a7815100fa081405182b482a309b41ca805106661132069c3ab0291032e3be8a23000a102463c810b077e0ef4125815105460814071841a80bf039406b86510b7a178c2e0846f0996131423484d5036e025435086c503120e7c02886b31016205c511877d14be11543b983670052032c0698281175a06340978329027e2efc245819503ea001420482a70c92017a140ca5f0d4210dc228847f06520764245813f0812139432c8280827f250c07a88a0822731e41c8811310f9034e07280a30ce2034c07f845314ee04564578b2310e5034e00180a109a602cc1b38bad01a6063417b83ab027e2efc245852b08fa08ec125869b18f20e445d488c31142251408a85c285ef11141f98b010c920bdc46989450e8623c217bc72d05ee2462065c443087e2eb418680cb029d0c3603e814e81af19442de85e30b8211bc265846909aa06dc06b83e50d8a0b8416f833508560ce4221843f19020adc028807d175a08ec62c847d0106048456a82ce836f06dc594895b0ca2170423484fa836f0d2c0a180950d4206140db8c9d061a1acc40588170efa297c3b9830900460f140b8871886131a84486885712e6250c46883510ab6077c1fd874d17f203620c2c185121a250c46889c506122874586434b86962ca43288a7d042d0d2e2b08143012a1a840c2881112862714328803d09622db20c2c023012606120cec943125212dc4e24143812a0fa432885c108d2050c1c0837f07c206741d982171376010a10bc4fb12b506760a1837f07d219442e084cb07021ae44fa8469098a02541f083c506960e9c0ce84ff128623444c988ef12b624a43db87890a9e297c264857109c5067627e894311a2264c477895b12521edc1fd87890a9e10040e985830971050e1f486510b82132c1c483730d8a050c55b83b118e9050e04a86a107120fa432885bd0bc6170426583730d8a085c359880b14be067426284d50286231449b8561007a0e944b28c111239085e1f486510b820e241b9819d08d223443458216899b154c4454389833a0fa4328809506f61d541e283e1099a250c468895b0ac200f44e28389149913361bd83e1078a0fa432885c108d213f404a434b878a0f8427e82179376222a0cec09507d219442e085bd098a11a426585e309aa1a8428383730d8a0d2c10b86b31016297c29b814312aa24dc4ae819d074e06fc48e414386e61a842a6802300860e9c080814318d625c436682e10ae21a1426f84cc842f0fa432885c10996025426284690a0e0dcc362834b12b6264c4a180950d4226ec2a7818f0a7e007c1d38101137a0c7c49488af042e06fc3c445078d420dec3aa86b907c213fc4a1899312b623bc1fd87b70a9e1e24281ca5f0d9a15c425c44ff87c20f1427ec02309f715244aa43e9812a005c00c800f07d1)) (q (ReplayFast.packedGroup 6 0x114411f89290d4e1acc40b8a1102fe256c1d88a91047108fe1f583a7186908e61ee8305046f1cec3fd423385e6189a115c1d503d202c210bc013006627044a1881112421b1410b88af07de0fb4477890d043e154411c8c32842f1a844a183fb002600cc408812f146211443c484850a0508260de86a110ae25cc4868209193507f61f0868a834f27042fa86a3034d06fe04d8810834f19642f58a2903e50676248849c82c3264c2a789bb1116079c0b084af031711644084161890a204209dc4a3000d04663a18942820b288c663894281c30f3c4a140d585f602c204bc61f012d034e3238810815f004c019408b88b20112032c12306060bcc294826f034d017e1d3812309cd014e09183ab03ce0534028c073082e1f6201bc491059a0bcc01e8235095e127452a8036807b10140f481d509e500560fe890c802700f404a805f008a0054009822d044e08ac028893712b6239448088c50e8628144068b0d12ca259c27d4051989e008c486894311a22fe44774015812a017c0228051007a081c01d823f08de09042dd85e3002a1a8462786b30046205c486898b128500564ad85490a8a255422c843509ad004e009805f00a2025402280150632085a00ac05f0026256c04a804500a20054462825109f5005602f801312b6025449b80450836014401e820704ee17d400a89010486153443f805300c72814406843280a70d4406e836706d6228c1e280e50ada0234362818d02e2137c0ed401580be256c49b809504ee30bc4058a23198e247400a854d10fd004e04a805f008a106c06a8051007a081c009806504ee014c2fa808b047a02bc4a188ef06220f243db8a4d0f121e344e28a23157a259c6638283132624a40318015008502be35084bb0046153405783c512e2010c617856d136e202c3628c6b020a288c52f83f90d9a1b2c32485770ae61994071871d023230642e7408b812a017c022841b002600f4032805304ee1a8447f890d030a090c61783fb004615344b3880b078a32ac021809f1446297c2b6808d08ae063466386cd03b623f42ba819c80cb0194486808b117d019611b823d1186234445e83c90045014e028809500be011418c86a1007a019411e8053078a008c4a1899311de18243c887b680a700f411e805106320254070805301a618a2070c6a1015e250c4c988ef0aa61edc02187890a7e03ec4de8883037e24a2057c093015e008a069c6b7007a08f404a827700a20c64029833d07f2133c65e80230a9a25c40218b33136e062c1d080e102c211f4269852a80cb0254028805f008a0c6409d4013812a011425d8051007a0d84032801304ee0614121817100a60cf459d862880270d84350820701a60d441fd83c703be008c3b48a0912e623443be8a5f0f1a08cc1de83bf0d9a1b2c21285590c5e30ec5e540038006004a05cc0030171064600181908443000c11042a380062dd2106c00304190a560018a0a8373000c0dc429380061a5a145c003091901be001806e8413000c10441bb800606ea140c00318d109f6001865a84f3000c5d3427380062eca129c00304a5098600182b0840b000c5d44189800629b209fc0030de904f60018260813b000c04e40e380061eaa06bc0030ddd019604a83610d420114028803d040e019406983c703be008c50288d1101a094435985f31325034e4a188c30117008c1198c4e80cb0d841038277185e0614121880b102e05c43be8a5f0ee60c240ef8023078a26bc2b6898880bf00f4103809501ae019413b80e304e6017c4088bf5165612ac1a885f50a9a292c09e836b01ba03942d781d9185e202c40b8a230ea2331c5a183ab040a0aec21680e1082e1adc045405f81c6014404d845104f20144071809b012a09cc354806504ee00f4103812f00be020c2fa86b31016205c511877306d6034c6318171031212a2069c0d3198e04fa02fc27300ca09dc01e8205024609e402880e30136025413986a900ca00f410385f50d66205c3b9853d128a0d443a180dd06d623c445880e500bd09e602880e30136035c1dd420587560e7461f8413040909ce028827304f1017e2b68c63011a017a13cc051007a204400b801904ea16ec16984a084e70c64071809b031232f211cc1b30225080e25684ae81c700f406b806504ee0f94255809501c623fc486820306ee259c48b8bdb11fa08e42a6887884730eac11c820508261f64515423987561cb4515420381ae080c032420583fe09ca101c03d04ee0f9425580e3027506de2a4890c833b246448740e3812a0f9c35f86b9078a00f41038075140a203458680e3033a06dc0fac549133906de1f3803d040e0f1403a8a05101a1ae435f8095161a038c0ce89bb0a9215142748884833b264c4e285531116153c2744113890a12ba071cc2f06ed01d61b3836f06a204fa032c0d700a200f41038095036e044c1e283e700ca22fc46188d111320d4407a836d140a203403a84690b76178c219407580ea2342032c0d7036e044c02882510d72038c032813b85662432071c0510c360d0409d85ba80cb0f9c01e8207012a019407189931152248c49e899d01ea2a2457c84b70ed2178c19140e3833a180c071419d8d4215244a18929033a0ba435983231015019601e8239044e106c0328163933a038e2a489c480cb02541f383c5007a081c03283a903ea0fcc20b84150826) (ReplayFast.packedGroup 6 0x69e0f28493000d064624984ae830b14dc4e2417f938a153401989e482eb09941ef416b87be0d9412581658216034a0b0c3b107c22b3444c824d0fca3344081877482b30cbc23f41478b8e21fc1d788748267049c461887d126e09341d78775159a3052093c3e1126d049620281e70899043600988b481ff22642a280e787520e7c00582b303aa11ec22340d3962e1cf2066c49103b612ba05ec5f9055d02b620b870f024d022652486b2810f267c09180ff09cd00b6016802b06dd01be24e84c50935000e082894300de021c00189c680cb0cfc40b4015878e0d4440588170efa28443b983bd084a109c0ef874d01ce0b8c0fb81b900522862001c9c5128624341e38351162e215c4b9818507f601940448929000627040a585f9021a0b1c00a40038006180c4c983d705e615044de4089878e0332032c3fb078e00cc0328003962e215c4b984330006202c4948a5f15920492032c03305d2222c04483fb078e2c5c42b8603132601dc03289bd015a24a40c888290fc61b34477851f038e28945f740ad86e2046c1e0406580ca0bcc1ac892881132c5c42b897303761acc29e85510bc6180c22889bd011200ca043c105121a2c5c42b8973010e271c0dd86b30a7a15442f181bd0a9e11444de803311a202264c983df05920e1c132846d0ff5021e12089c680df041420f806f04ee30bc40588170efa297c3b98309138d01be0448161020a24344a183c706a22c5c42b897311a201bc4e085e70d660b3c40588170efa297c3b981df02f60b044e3406f915e02b40378087025e114405e408780de22bc056861b020a24341e3885712e6222c03b89c707f6021c49480030b921da43c481df0e9a1094213820701ca06cc14d81470496042c2e884d10b0e0a4a043c3ad010e04cc14f87fb182e099c08d817480df041448683c706a22c5c42b8973132617cc35982cf102e1dcc0ef89bb138e205c508880b14be1df41e38351162e0fec0ca81bb00de0362056c105121a0f1c58b8307015a264c2f986b3102e28440b240ad86860cc41838105121a02b41e381cb00ee1c1449483f50fb61e243c58a23140a1ff4464874c815b222c22885410922073c0e289bc81130584082890d1286107c58b816901121e2c3c68a0514b6077c3a686b3185e081c53b85e30be6179c4688993138202b419b816a815b01dc082890d078e034c12f829b075a092c49483f502b102260b08105121a250c58b8089140a20343598c2f0be6179c4688993138205fc18380d3015a271a0bfc105121a0f1c0b2c165084905ae1f8862881a7070405ec0d3012d0226082890d011219d41e3835110ae25cc0ef874d005203a40b28425084e02f40b589c704120efc3bf882318a20a04629828a82cb0fec4e3416192862c5c4e28aa51016297c0b241058026031608289c1018a19d40bf88ef12e60584445809512861a8401988111242256c25d8c6303fa0f8445788d1190a07441e886b31252202c406840906ae288c3be8a5f0f5a0efc36582f90c6e055c2594161818a15444e381a7037e05820d3c0c5138e0f840b0c21712b50416082845102c2256c13c89c682c304144458161132603142a08451137a12440f88333034d07c60ea81c5891e001a0d3c0c502c2264c0828451092207141098929034e248434641c591a2041444580c51382271c0f8892904860c1c1a0895b07fe09e40e28aa88487041444588d10aa203140b08993138e187c24882790d1e256c16183e1048507c64e3810503e209e4109895a84f30314120c41f042f022c10b41f186c604160f888d1020a271a0f8c9c7025e00cc0fe895a820b04bc019895b1382179c06283e103a224a40428105101506fe49081be82c307c44ad80c5090605820f8c55303e1084e062817f07c2084c0a1824084df13840f340c5818a250a130c74f062a085435385f90c7602140af8199102e20343fc87510f5a1a0433d8283179a18dc2da84ef09da00942be84670f361fc211cc315042a17e431d82510866057c4058817101a1fe441281770ea21eb434082830b6a13bc27684f1004a119c3cb827882cb2db44e340c5818a0f8411c40c59382031411c8261138a09bc46882b312520d5c1d783f30bf205fc47789c70d4207f444582b1115e0f44219880b14461df452f86610222059459c82910d990ace20b81e900150ac61bd83b703ad0a461ab81ef077e1d142ac87c508f109864e089c5018a09820aac15502ae0a520ccc5f903321aca137c24311a209860bf88ef138e09462fc84330333057c40b880d0ff21d443d6819884870ebc223844903aa11ea0ccc63b042a0c5414185b50d0202ec0128487033109061d18ba5088e11240f081d5176a11ec50f4239938227140bf88ef12b602541e483fb02950316228812f018a256c0f8c033138d031622889c5138205fc477863b0762271c11c88af03b204040f8844f0892081c18382f50e92031458083490a420a440a240c587620764224844f03e2040423880c5065108e61d889c102fe23bc42b897303fa23443ac82391252086c441803f048a09b43968cc484730c541e886a10bf218ec1ab840909b6057c3c087f9104a06541df815704c103160628a1f09b1030e17082d9018603560d180d482ff0fac00989c110222afc0bf85e3190a17e416d89c482ff0fac56d86c5102211642b688af1286)))) (q (q (q (ReplayFast.packedGroup 6 0x1b40be8c61199e081c4868ab511a101b64e386a1073e2ab44098733101a1eb440b87510bf218ec42b808111a20c5410a823900da082c33d8681050616d433184ed004a0722040c3e70102034e4e386a1155a030640b877302f6250a05ac65f08ee1e8c05a825b0cf6030409f8411167102d631a863d0e2e1b22037c02912b601bc46880b5121a182458b86b3102e1dcc08c40b5820a153c1cf406f92b60f9c0378081921a0ebc158406f9286271c00989c102f617fc0314069843e16d2014c02901ae23ba014c02911e214dc477402991de102c034889b0102238c1e788df034e23941e283b111de00a4037844f011315140f3407d85e608ea037c0691136020447183cf11be069c47283c50e76034c519815311ea02d4470820706ae01bc47783070716151409e406f816a23840ab809480d300a40d388e5002623d405a88e1012a238c20486f318c62cbc2fc806911be09240cd887680d31ac403e402991f6069c47281830262048c034802911be06b404083c5034e2394069873b00dd00a603488bd016a23840918b0d1016288c014816b016a2384586880b14be15c427188e2805328a4511865f005101be45e8605016a23840a988f50112202c5148a2705e60e82034c8e30342048c0988675035a05d417981a711ca0e1c1648077076a1f3c13a806f093a01a426e412382460b5c47181a1816a12dc47041238bc614642418081034e02d447088bd0342048c044880b1446297c47181af89c606bc002412397b628bc1ed87850f3e11dc09141a1816a23840abc40911c504c60d3839f11c9048e3538b0d101628a4091406784d2019a040c0b511c2020446f834f11de1524474813114260d9c0de8156826323bc2a281a711ca153443b81e7073e15244748a05101a23ec3b48a23034222f458688f9092204c425741a1834e239447785450a9a21dc0f3854911d223ec05a88e1076a06840ac41bd8102237c47781a711ca039407a80ef11360a3c43b408191de153404041af85e61b820cdc54d11dd02060d388e507c223bc05a88e110ee0ec439d80d3040e28cc0a988f50a8a0e7c0f3844f08920c1c1f9813d01020e2a09ec8ef016a069c47283e10e76034c51981530762035c0f3839f0892113c17a853711e209dc01b896a81af152447440d3834e23941d88384816f1d4439b404994460d3c069869b033604f406b8a7f0dc602dc02441ad8aa221da019c54d0065069e01388ee83432c7c471419d873e1b120c8c545073d00a6418857108e90086010802904fd062635385f5149d060e36b88f8830328844cf4179873e1122094c1e700a6112420a84170b06069a05ac8ef016a15342a2812882db0c3c119823a82af004c3df4139880a025a016c367188630941a98355005a130205ac8e5016a0d84627813911dd02d605a88ee82a708b45ef414185ae05d205ac8df11ca050420583a711ca15340a98acd016a00cc47d415388160e9c1bd4141878a04e601188fa81c702dc071413188b21bca094c5370a9221dc478805311d1047e17982ff023e149a091c5f115dd047e0d684d281030d5c471407f810201fc1ab813882370e7c1fe40a98c3e02a205ac0b5047a08b43e740ad8f22109a054c0770339027e0ab8153031101c601188ba80ab01541d6872d04d601c465c81410d46021a038c0a900aa048c1d6814d00ee01c4396826704d602c40d7809f161d02a65338055801625744e880a9121e01544ae83c7128902a60548423116102a6005895d13a204bc054890f0066002c4ae8a9d078a0152054c00b12ba27441ea8055804626f201cc1171291002e09883ad02da1cb4094854502da0eb409d847b053e00e402a8179044e002c0538583023d002e1d6803903ce053c056811b02f20894568839f075a079c0a780a90016105c0c0819082f300e41d681e7029e00fc056811b0fde14dc094416d82da0e541d68039050a099c23f84450d7211320b6c26708fe0eb40a64129875a04a453d847f02da05e43fd811b029905e60948a7b007200fc0bc416d80720eb40ff87a108f604ee20a81a0815b0eb4056412982520af44de853d075a015401c8129057a187c30e816d03ce056408d81d70ff6088c09d89c682db00fc4de853d03ce2c2a09dc9bd138a270448688ef02da3182094c99300720a241d6872d0a7e26f208fc1e7024a101409d8416815b1f540944039875a02b408f8039029904e6153820c807304e40568039075a01c4146818282b301dc0a6411f8272099c01c811e827300e4056800b075a06f423d842f0341047e08f83950b6602c2056c159042102a61d6844d0e0a11ea01cc0390a7e07041338179015a04e408f80b10236015401c85190152098c29b89930ff6010424b853d092502b60e0826708fe0eb40e2403980720704133817908fe098c02a83ad015a0534382811b024602c405489950fde01044de84970a8a124a056c3ad00ee01c4056899480730704133847f075a00e40e2c131029900e602a84830382099c0bc847f04c60eb408d811f02460e5409c847b01621fbc22282a1008200e440d8683014e1b0c2e0417988fe0eb40bc84a5029107061d684c3052e04c60388130822f0134450405584d60eb4396832901460aac02a8671022d06f61d68297042201c40c1417f802605fa0ddc1e503a602c2013c54d015e009a0dcc459173d) (ReplayFast.packedGroup 6 0x26c0fc83cd113a15244548161113e190409c88b082c30e7c1d1821b0252096c5da40c5818a009c4514115879a0d442aa88170ee60454398800b1131031600980c4818722641a088a10dae002c1da8161113a155440b877302f607cc11981530486113c58080d5018607f40f887a6818b031445c86d70a8a15342a48873115206b40da42698dae107c5cb821b17fe0744134415d840e086410d889c818b06440ae80c5113105760ae889f034222ea124c5491151057645a854d10e6071c18a821502ba22ea0e3c3ab02a6066c23f84130446111a062c007114100a60e38013012a03140148545011508f609b81c919220df2014c275038e00a407e83b1049209bc11e4275802615340624241875e0902135c40707ce227a07cc05701f109a612d8bec846308c40f9869084cf006c46d42018032080207fc46501fd080600b800f07ed051e2278b0105ea0802014c147005101b615c806c84cb0bf4014423f847e00a2061c0c30051098e182802884c31064014425f857212aa12dc2b9143d04d615c813484b317540144245999a00a2121c7af005109063dd8028847b2f8c014423b85722b9a11cc8a7005108d6215802884671d8c0144231865a00a2117c755005108b62cf8028844f0b540144223865600a210bc2d10051084e15c865684230fbc014420d866a00a2105c2b90489023e15c808e84130ae41a3420185720d220fec2dd00510236046802883f3195401441f785b200a20fac2e1005107ce326802883e308c401441d5845e00a20e7c3e3005105fe1ee802882a327142a2802383ae22540bf815707c20ec41cf81e7089e0bd40a880228373189c187415180361aec5cf8bb704060d22030c0610625008e0dc86c4803727142a289c502a225340f889e50812271401181d51172079c1da801b122e0f3c07a88530216073a00dc01b07c2008a0f8c9c5004624cc005815080370ecc4b6801a804725940ea88b9129a0f2c4e2802313c907560ea81df912a075e2a689c483ab07541da817f82fe25920eac9c50a8a05fc4b283e702fe259400581d9138a0e7c0ad81cf82b207d200dc4a7159a006a0e5cc0f1755029e14b829900ee029a0dec2ed05de1a6a010c34f162e202c51186f1102e1d443b9825500421be202ac91d00aa23120d0c65f021d063e2fa86a7031e1aca0cbc1a110f1063e12a880b144631e404a418987ea0b120c1c14d01be053a0b6c459132102e6082890c8043086401080b8821f004c2fa86a703e628a42f58255144606245288c79129102d62cc865f0d5a202c4098a2914be1ccc0878259026211dc05a87a30f3e1d9c15186790cf613c419241478caa0f9436b833b05fa1d8a09cc40917b60214179880b1446297c63c86cb0496065a09bc3eb005103f6228807c819f18ec4be407d912e010e09b8139019e010c43f83e1002601f410d8b950746039c01f80fd083207540f4842b0257105c22340fd90ea0e8c44888950bf21a8401482450c760c543ac812b04da03f41f987f50cb205b203ec87b1116033c44a86a1026e04e4021887f07c2004c44885f90d6620343d6880b14be288c29b888d028e072c362887d0c6231e427285fb169e092c32c807d1109051e02181cb040e04dc09c887f07c2004c44886c514960dec32a8183028d04de1cf813682fb010c43f413990f2072c09b80cf112a04e43628013012a21f41e283e7112221cc2fc843306a2205c3b98a7706d104e606788950026224404a8a4b10fa17e42198655102e0cfc014413790fe010c44b40e38d321444286850b01c6067a067c3f9112e010c43f81cb019e21e443e87630052004c448821f026e21d43a187690ede285409c8491095e00f42cc8a75041e1444445403d89220b3401e413787f2225c021887f0396033c43c87630052004c448821f10fa2c5c0bd87690ede297c50a81370273063c4424137808621fc1a084910c3e04e434786310cb205f401e8137099206f443d40cf87c2033a0e5c459149507265488028838f207c01441c58d4234020e0c64b008906fe22c8a56837b15c420486d2836b124427541ad88b2103c2d741a786ae10241de41a18a9a24320cdc42d0051060e10a802882f30cec014416b892205aa0bac4910b6a05f422e816b859a08d20adc449089e2c040d582f50161055e1f083b103ce05e20a9c3e5005103fe2cc845f08c609f2003c8b5083e155440b8773000e2e5c1f2889d02f600a2003c8b50aaa202c52f88bb02a603fc44f8641116210241ab86a70cea138c59c84e50ae2196400388730aaa202c511838d04960d742a988a8800f0e7c1da81e7098e1124003845916021414290836482a703fc44f84090c820d5c35382770aa221cc0b0889d096e1554405881714461df452f8773000a1a6c2718b8116fe13940bd85730cba2b641e181f9158233ba07fc41f04ee054c44e8b9701fe22ba0a9c00b10e6155440b877302f600a41f2855101cd04f63938c7681db03b407b41318ae61b22091c3d10dfe0a9c0aa41198472098206bc9230016232a060c31b02b501a62fc806880df05ec49b406d92b601bc03689c513260f9c36b81b50052030464283410402222c2a883e7037d030658b86b307ce264c36b81b513820414060890c80db01bc014806d020a004c486808181a62702036c95b07ce271c3508013138218ec556880d0f5a)) (q (ReplayFast.packedGroup 6 0x1ce2128a35063e007a035c3b5013201ac3b68225159a1f7a035c09901f609343ef405b80b6107c2b183b5049a055c08d8acd08f61f7c0d5806b0206051202dc91300b6107c2b183b5073e113c4a483cd0419016e489841f0ac6002c49783b5073e056c0ac89a70022039402d4061831a001a02fc5011621015e050849300e612740a6818305e604b2022c02912c9010e01489168073004c302860113ba00a429e85f50c02272c304811f133100de0a88029812a00dc0e08095006e004c02183f9008a121401c8105006600a403086908053025401b8013008a022c01c83f9020a00cc2a6807d00521214021805700be0bc43438061859a13ea02fc1bb0406082202bc331090a0e3c089403987f200dc0018037012a0114242808b002600e402183f90cea00cc480854d0a92044c25c807d12aa069406282cd0461010e009804307f200a40518491012a00dc33a8039020a00cc5dc804501160d6c362861f024e009c09a854d00fa044c25c81d303ca160c02f891d021e06241ab865915ae0e2a021c0a30922025401b83f9008a022c32586c506b60f142f1861f012a00e42cc83f90cea000c019893712022314021821900ae01d43b4876f142a0182051c03707f2000c01b8095006613ea02bc3f9081e0962021c095018a1534021403992c200cc4e040378072015c01b8013012d00de0098057007200dc22c81bf0c022dba01bc0570072321404a83f9014a235c4a08037036a028c4e540a580ae00e4642809507f218042ff88cb006e06d405188d2812f179c2fa88d680af00e404a8675012e015c3258b2d1242006400780170852116c2ff87c702d602a44c880a38a72010a02bc3410072178c1fc80570d22004c2428a570bfe23b204bc3410072178c1fc86750be6179c59680570d221214476406d83ce2b7a030c20f0a2216c202bc341012d00e61fc8057021a09dc030803900da1b141f0843b166901b6036840f08b20064007801716560f8400983b10416041c1c0406d87f208cc22c8029165500e6086827700ae0d8401c82330026054c0bc840f08b2062c00c800f002e091c239845b0a9a07d403e8091018e028c05080bf094100e602b83f900720f141ec81ad0d8900e606580390a9a029403e4039883e01b40098038814b079c052845917e9032e086836104ee034403e81e70196029422c818b0032003c00b825f14ae152464e87c68197168c030810d012a0fe40f383ab014a116407b818b0032003c00b8b430a921f1c2048839006d02961fc80a50226032a068c06100ae0fe42a6855303161b1421d80a5822612bc24888ec80c3043402b80950d420fe40528459090a026c631801304660f1400380d10086036c11d813d0ed21dbc5148a5f0df601842a685410aa6044c25c89c1045610c421e8571009a1a3432c82f106020e5c3698599073220fc206825281b70f840cb409f877a1bfc152809e81a30fe427c40a587f200640078017014a0fdc0da80f8814b003c00c810d04ee0fe410080a507c2004c014820b06f502960f3818b035a103c0078019002e116c1fc8b2b021203d407b89190292053c5a1810b0242029406d83c501a104360868057090a04541fc8459012a044c0f380430a9a234208ac3f9012a0d0404b86910d1a0bac1618115076a049208ac9bb008504365b783f90682015c04b80f9819623b202bc64b0032003c00b83f70c96006400780170852116c33a8b2d03e618c449085370a922644476891902d612440548497169616645b78057168a085412a874a81ef062c06fc53702d9000e001895a8127247449480931265009e01388d081b70ccc092402787c2009c46240cd870e24aa062c0c5043e168c04a803312ca033407a83d909f6151429b849112ba036c46280550c3e01dc064834f093e179c2cc845d033d036e2d180330a6e257407a84fb0a8a12440b4821f0c0203dc3b4876f0df628540ba863101b629d42cc8511041e045a06dc2cd05e61a4424e830701f1033604a80c50b4600cc4b280070a8a15244aa840f0199032603b861f05e613d401a40c582e2099c3008b170d66205c3b987431299021e0fc8b6e80a3014404340c383b6001a044c1f914ad02161068153089d01ee0e7800680e30f4c1ec806d000d01960f0800680bb013410c80dc800f001c457403d837a19ec17282e70d3500d616b807702820b2420e4007800e0f1401a889d00e22e5a01ac10d000e228401a815300ca155201ac5a3114600cc45d4007818a009c45180071172228445d80db010a227c02e889d062e22d436b85551016205c5118751000a31e4085824b006a180410a854d10e60ec4044844f060e0ab41414035862e22d436b889901860bac1a083af006a0a7c1fe8447019201ec0d181ed007901761ab8409018a229441783cd0aaa202c40b8a230efa1dcc63c81a7054e28fc02e8c27054a2e246774085804e228c00388b901b6228404281151139036e36b823302f207cc13285ae810b009c451800711721b5c0e880c500262e540148bb504d2037c06d4007800e14dc4584007804e228c45085450026001c44c88b5117617e409c8085113e05740628555102e1dcc03a889d04920e8c1cf8129064e2ed2042c6a108120d5c32080851016288c3be8a5f000a0efc27181950ab2153456c41398a8a004c0038899116a17e445d86a10b5e) (ReplayFast.packedGroup 6 0xe1c01a804100bd023e04a8003120201fe00e800100df15140694043803a000404a84090396012c021406b800219d45ae4059873e0f840f383b101b1003e1cf83e1074602740074043803a00042f2859906ae0254356863b1672072c2018823104e095c386871501fd00be32c86c703d60d72000c00102a200a40178151000100be04f80010a8a0d8436b80b8805b02b44454019926e001652f8a23035d00060168043000200b40714001805a02540018045005200040b18053030a273a000c933138a006c133801d00de0f6450b876f142a18dc3b88769069e261c43580f500b218fc051806b003a18fc3be8a23069e087c04a80050812083c00c807f02461694000802e80b30074133806f07b2006c50b876f142a18dc3af87690efa0d3c4c3886b043e025402c82cb08c60064035402d87760254037801d0d421514016808f01b600342f386b3102e1dcc076888a811f00b403780c5011d00b603783d9003a087c04a86a1003621ac01640c5812a007410f86a1018a1acc40b877301ba01aa062c01d0bce0032047c095000601bc1ec801d043e1a844b28847011e00b62a7802c811f00742f38601019101be0378917077600a2037c0c500de023c071c02903bd023e04a8003018a01bc0228029035a0e7c04789c5073e15244ce84eb086a084a037c0950d42007460188170ee61d0c4a6806f01c60032037c0950d42007460188170ee6000c4b2817100de06c40e086c481c7114400e80950d42300c40b87730e86000c0978021013e09ac063894c80eb092c03a40c584ce00a4062845081b715440be40c584ce00a40628267001a032604a8003118a14f44ae80c90a9e2552062c267018a031c0418029003a179c04a86a10a8a1acc40b877300e228f2063c0bf075602bc36b8344818b01cc2a280288043086440b8751101628a4300831d004102ce16b827a80c701ec03140b180f6083407b40a591a2002c494405f80ee0b5c585857b08f6017a04fc54500e500b635985450059026e56687c6812f04dc5584089874e08f200dc01d0bf2006a035c04d11fd019e032807b0895018e1d580b080b707541d98b9100cd007600e807912c1007600e81911381007615f801d0d7a00a4031805b0189018e46b8097011201ac4898949012a018c3a140898112007204bc7eb012e0032047c1ad01c500764e0801d125e15142a485370a9a26644e580531121007652b809500d6244c0548949079e102400e809b00d6244c2998b1b13961ac43b4401d82a62524204806b122602a41e7835101ea12ec4bf88630a8a116458d88530ed21dc43be83bd0dfe01fc15382a902aa027c00e821d01660004047802f08ba118426b8435133101ae05288d700f225841f0806b0189029605280c5818a2242052c0a504ee01e44b082bf073e00a41f083b1018e079c06cc14702ad029613b82bf00f225841cf83e117fe0e8c10d803f014a082c0ff80d911221cb44e085371395036603c896107c20afc1cf83a3014a09dc097800f01a306b40328bac814b09840a180a4818f01e44b083e107621cec01981c90fbd03162a689c08163098406380c5046a04aa052c4470892088c115409183d2300203cc003012900ee0fe81f700760242033c0ad06f1017658b822900b9017e033847e8063297c3be840901b10066204809e801b1b5c06d82cd001a22b40188028801b00a406d800d09ee00c2006c00d0d7a00a400c80318a8a204200cc6d701b60b3400680af0032017c0798691087a10e417880b107c200a407c80fb0062127403c811d0242033c0a4403188d6135c018849880331afc006400f86f61dec12d803f01a1003606d82cd0dae0064007800d0202005c27b864b115a017c36280f305e2132c24c807903a209c40c9401981b61b5c166801909ee192c05284950203036c01480f985e603ea007c02901f2003c07dc5451989003e06d82cd05e6003c27b84b481f300a42a287fa81ef0ed405f844e81e70bac42540db8052036c2a28992815302bc05486c481c702bc36240db8a9e00a2016c817101a1dcc3d6802c80b3086402c8c3c811b0234594406f80de032a068c169020d033e0b48108812305a4048408f82d2023a003c187000d032e1088006818f073400340c583ba001a05fc1d9000d02be1f38006815b0404003408d811a001a054c56d000d029636284cb002e003c00c8428813f0f4404f40a38a26038a03fc3d100fd01461d38050814317f4067409d875604a2034c63b00d1022e58e807280eb0eac09d403382fe098a00dc01b13f5000e019800280e7000c4ad401f91fa007c48e40238052008c48b403981e203a414a40038006025200fc5f9162e0f4c14386b28007000c4a14015897a12fc2da4003815e00541e4841f0ab6243400183fb0d42215c01c88d1048a24a400989c1003e075c26f8d0110a2202c40b880d1446297c508811101e631e45b98b7f19fe04fc04e87c90e8a11e412e855717a1007e09784510051005600a8551015d00560578029083e000c00f83fb0d4225cc42b803911a2004c4e0814b0bf2340405686b30386202c40b801514461df452f8a11121a2dfc11082450e8207bc049403992860fec350841f000600e403a879100e501d613b812f12860fec350841f00060f2c00380750cea0c7c26f840f00262eb44e081b30e5501d620f87530005))) (q (q (ReplayFast.packedGroup 6 0x461278003003a09cc50c82a30539003e0568bfe800f000400e8307046a01d461140038022000c0398001073e06b404540038022005c0618007001e02540018045035a000449b8095003a2c3440b87730196007c480821906a20dac0728018803f032c0568019811a018200bc007007a0252003c0070022000403d81ad165e0672003c0950022003c00e8b0d102e006410c854d00fa1dcc032800100f60e7c0d6819d00c607e4041836b01ca01840038227002e059c0d48066803300640088065000201ec0d6819d175e0ec401b4019802201940078011035a02aa007c00f00321534015807c80330254001800f008a00742fc84331016297c51180191202231449b84b709c613942a4853712aa00bc4ae400f8022000400f839f001d007e0088065000200940204019812a006400188c5012a0044000805b007900660008011035a008a008c01d003e004400c805d1219006600f8019073e0412008c0190002007c468820d02a600a41cf80e7003602e4036892914ee0384008402382fe06741208086803f010400f8023003200041d8803302fe152401a83b1006605fc0f3839f02ae072401b844f04c22b3420d8bf5046a20140c781ab05fe037a01bc17f073e06742278217045d00d60e4809a803f008c00c8001076200cc0bf81e70392007c56687d08047007401a86010032025435080010d66202c01b839f0046071c47e81a10a92241c29b839f0002071c47e809500ae243a01bc01d00ba00d600c80950006000400e803b006a179c006801a806b000400c803f006a00da01fc1e707560e7c0cd4035812a1a8401a86b28077079c45f851b003d00de0f38025118100d640b8773003a013c0264027841a02ca00cc095000600740398027003200d448080450bf210cc40b87730056013c49b4035918a000404b4019812a000c00e801900ba240200cc02700e602540018001006e19d4586880b0112024c0d085490a6e255400c895c8063025400e82950dc62f045b283210409009e04a804702f900961da801f873e021200ac031059d002613380010a8a01cc468845102f20ed40a981f30011003e04380a916dd002611986d704ca02c4121808503c6035401d40018002003c00a80248003007c00a81e700120ec400080950cea006c00e863b07c20e7c0ab844f07e60c1c0138b5f0069009e00483e1001e1524345401f801e152403940158a9e003e00080950d42007400f800f004e005400e8001012a003c3ac8277003e002401ac0010cea0f841cf815700b22e945ca809d00d600fc0dc820a802b003c00f809500021a8400e8015004f01f42a68198802b01cc04a80030012007c00e8001001e1d644238015123a2a841d383750e5a09b4648400f803e002401a80510096232c01388c1073e003c04e80d08097002401a8051003e0f8402580e700fa15344944051806a007c004839f020a00d400f80090706000433a805100b20102028c035003e0024020804b875e0f841cf8091049a079c39d80990a4205643e34035803e00d4015807d008f1534039404385ae0f7a015c095000600ac039403580e600d400f8040806b01cc04a800300122314558812712aa25440218aa1178e00d200fc009003e0144228853d04ee0ec4023821b17fe00fc10581ff0e5a327a023c52300020c5400e8979011e205c023804b016d014600f853d003a000404a87590006255408f895c803f007c00480950d42027c02988cb00a2154443a405191820144659405387c20934228800b0e760264402401f88a227dc004809f07c21cec1d8812f012a14f4001824d01321f1c3f78035018a081c06481328013002400f81b6804b154c03e401f803a000404a86a10a9219d400d801f0d65002604a800300020074037800912020154128883b002a23f4483854d10f2014c515401580020c5400e82150cea006c31d811912f215340af8817101a1fe43a887ad01420a0c2da801500490156004890d001222fc04a80031202034c0048095000601540cb4057800a23fa02ac8bf1202241c48188ff0086017c515400980de000404a867500361a8400e863b043e002418a815f180606643fc8817101a153405087510f5a00543ad8069004b02ec012870880130024040401f902e20343b987ad00e202f2004c06f00120254001854d00fa007c06b8954803f02542a6807d0006007c02a805300160ee202ac095005600f62a6817c805714dc02a401f803a000400f88c1005600f4020c54d00f900f616b839f03ce0ed403b805702b22c2c0c18521015e033c0208537019900ae00e821f01460002004c01d043e000404a867500361a841a786b3102e1dcc1b38071003a000433a801b043e18ec04a86a10d6620343d685ad0b3a2be4034802b1016288c4098733007a16ac1a786f1190e03bc075853700121bac3a2871f04ba07ea037c001012a0074037875900fe241c29e811f121d023e00e80010a8a046203fc01d0002025418a867500361a8431d815f18061fe440b880d018202843a887ad09da1d6c244806880df01bc047807f117e034e47e800b032d01be000801d01a601bc48340d3812a14f400180010cea006c00e8545010220ec481890f023e02d421940c9812a000432f867500361a8400e863b0812072c3fa824b060e029a062c001003a028e31d8b4e81030204000405f8a36) (ReplayFast.packedGroup 4 0x244688bab0cea197c05a820d076a092c12b81310bde029c3198639040e00e457c400b802e001c007834f012a000c29e89bd10ae01cc350801d000a000400689c500362ab4005880b102e203440a88131446297c3b987ad0f9a1ccc00a8219146e05dc37c8b6701e203a40b78173003e264c17980110b1213b42788049049e09cc018841114a5004600180950ae215cc2bb85290022059200ac017000614f44de800711a232f400b8073000201dc01382f305ae32fa007c01700e60004486817f076200cc0e482368017025435086b3102e1dcc405834f000a00041e7801501b9001e00380fc800b005c0398005000f15440014005800a006407e8383012a1aa4000807b002e02fc1d5800f018e002c486835f138a029435981c5102e0fcc3a8800708890066002801d0bce000c04a86a9002e24a400c890d0d66008400484b712850016000807b002e000c00e8005001a03f405f83ab001e002c48688d1138a2c5c60188170ea2001c2228413082a14f44de818119790016006801b00060254350800100f6005c4458929017e14f44de8019121a001435988d1101608e451183f30d36092c0218993003f153c0014019802e222c000807b005a00cc1168236800b007400b8929000625e4405853d137a32f400b8095000a250a00bc5450005)) (q (ReplayFast.packedGroup 1 0x1cc0018929014a017400b8001047e2432001c01710ae01cc003812f00060254350801d000a000429e800f0016179c359880b102600845148a5f0e66) (ReplayFast.packedGroup 0 0x4c00b807912e6001400b801d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h106 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u65 Z843 65),Z1562,(R u60 Z2662 60)⟩,⟨⟨Z264,Z3946,Z264,Z264⟩,(R Z995 u28 28),Z1817,(R Z2885 u64 64)⟩,⟨⟨Z478,Z4019,Z478,Z478⟩,(R u71 Z1174 71),Z2056,Z3339⟩,⟨⟨Z697,Z4092,Z697,Z697⟩,(R (R Z1339 u89 89) u122 122),(R (R Z2432 u109 109) u127 127),Z3593⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,Z884,Z1614,(R Z2694 u124 124)⟩,⟨⟨(R u71 Z320 71),(R Z3964 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1022,(R u37 Z1873 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z526,Z4037,Z526,Z526⟩,Z1201,(R u44 Z2179 44),Z3428⟩,⟨⟨(R u71 Z736 71),(R Z4114 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1393 u89 89) u123 123),Z2511,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3906,(R u65 Z70 65),(R u65 Z70 65)⟩,Z910,Z1651,(R Z2774 u62 62)⟩,⟨⟨(R u7 Z344 7),Z3982,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1089,(R u37 Z1911 37),(R u126 Z3198 126)⟩,⟨⟨Z583,(R Z4055 u93 93),Z583,Z583⟩,Z1226,(R u60 (R u44 Z2233 44) 60),Z3501⟩,⟨⟨Z774,(R Z4134 u106 106),Z774,Z774⟩,(R Z1472 u61 61),(R (R Z2592 u113 113) u122 122),Z3753⟩⟩,⟨⟨⟨Z158,Z3926,Z158,Z158⟩,Z944,Z1727,Z2813⟩,⟨⟨(R u65 Z424 65),Z4000,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1128,(R u37 (R u7 Z1974 7) 37),Z3318⟩,⟨⟨Z626,Z4073,Z626,Z626⟩,Z1288,Z2342,Z3534⟩,⟨⟨Z800,Z4158,Z800,Z800⟩,(R u126 Z1539 126),(R (R Z2646 u113 113) u123 123),Z3793⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z866,Z1566,(R u60 Z2667 60)⟩,⟨⟨Z287,Z3950,Z287,Z287⟩,Z1000,(R u44 Z1833 44),Z2907⟩,⟨⟨(R Z491 u106 106),Z4023,(R Z491 u106 106),(R Z491 u106 106)⟩,Z1183,(R u57 Z2067 57),Z3359⟩,⟨⟨Z702,Z4096,Z702,Z702⟩,Z1361,(R Z2459 u64 64),Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,(R Z1630 u64 64),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z328 71),Z3968,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1032,(R u37 Z1879 37),(R u57 Z3010 57)⟩,⟨⟨Z540,(R Z4041 u106 106),Z540,Z540⟩,Z1209,(R (R Z2218 u105 105) u108 108),Z3447⟩,⟨⟨(R u71 Z745 71),Z4118,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1425,Z2551,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3910,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z915,Z1655,Z2792⟩,⟨⟨(R u71 Z365 71),Z3986,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1099,(R u101 Z1934 101),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z595 u108 108),(R Z4059 u93 93),(R Z595 u108 108),(R Z595 u108 108)⟩,Z1231,(R u60 (R u44 Z2237 44) 60),Z3508⟩,⟨⟨Z780,Z4140,Z780,Z780⟩,Z1502,Z2601,Z3757⟩⟩,⟨⟨⟨Z179,Z3930,Z179,Z179⟩,Z950,Z1750,Z2829⟩,⟨⟨Z446,Z4005,Z446,Z446⟩,(R u7 Z1139 7),(R u101 (R u71 Z2000 71) 101),Z3322⟩,⟨⟨Z652,Z4079,Z652,Z652⟩,(R (R Z1311 u28 28) u58 58),(R u126 Z2369 126),Z3563⟩,⟨Z804,Z1543,Z2650,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,Z875,Z1572,Z2677⟩,⟨⟨(R Z295 u69 69),Z3954,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1008,Z1851,Z2911⟩,⟨⟨Z499,Z4027,Z499,Z499⟩,Z1193,(R u44 Z2119 44),Z3385⟩,⟨⟨(R u7 Z707 7),Z4104,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1365 u28 28),(R Z2484 u108 108),Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3898,(R u65 Z62 65),(R u65 Z62 65)⟩,Z902,Z1635,Z2753⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3972,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1049 u5 5),(R u37 Z1885 37),(R u57 Z3015 57)⟩,⟨⟨(R u44 Z550 44),Z4045,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1215,(R (R Z2222 u105 105) u123 123),Z3455⟩,⟨⟨Z754,Z4122,Z754,Z754⟩,Z1432,(R Z2565 u58 58),Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3918,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z922,(R u37 (R u1 Z1666 1) 37),(R u126 Z2796 126)⟩,⟨⟨(R u71 Z370 71),(R Z3990 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1115,(R u101 Z1939 101),(R Z3236 u64 64)⟩,⟨⟨Z599,Z4065,Z599,Z599⟩,(R u57 Z1242 57),(R u60 (R u44 Z2242 44) 60),Z3515⟩,⟨⟨Z790,(R Z4146 u127 127),Z790,Z790⟩,Z1508,Z2619,Z3773⟩⟩,⟨⟨⟨Z184,(R Z3938 u127 127),Z184,Z184⟩,Z964,(R Z1760 u106 106),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z457,Z4009,Z457,Z457⟩,(R u71 Z1158 71),Z2031,Z3326⟩,⟨⟨Z668,Z4084,Z668,Z668⟩,Z1325,Z2382,Z3569⟩,⟨Z809,(R Z1547 u93 93),Z2654,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,Z879,(R (R Z1602 u93 93) u127 127),Z2685⟩,⟨⟨(R u7 Z315 7),Z3960,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1018,Z1867,(R u57 Z2926 57)⟩,⟨⟨Z515,(R Z4033 u127 127),Z515,Z515⟩,Z1197,Z2170,Z3401⟩,⟨⟨(R u7 Z720 7),Z4108,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1389 u89 89) u123 123),(R u57 Z2490 57),Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3902,(R u65 Z66 65),(R u65 Z66 65)⟩,Z906,Z1643,Z2765⟩,⟨⟨(R u7 Z340 7),Z3976,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1076,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u126 (R u125 Z3188 125) 126)⟩,⟨⟨Z574,(R Z4051 u93 93),Z574,Z574⟩,Z1222,(R u44 Z2227 44),Z3472⟩,⟨⟨Z764,(R Z4130 u127 127),Z764,Z764⟩,Z1455,Z2586,Z3710⟩⟩,⟨⟨⟨Z152,(R Z3922 u106 106),Z152,Z152⟩,Z935,(R u101 (R u65 Z1692 65) 101),Z2806⟩,⟨⟨(R u1 Z392 1),Z3994,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1124,Z1958,(R u126 Z3306 126)⟩,⟨⟨Z618,Z4069,Z618,Z618⟩,(R u57 Z1250 57),(R u37 Z2291 37),Z3527⟩,⟨⟨Z796,(R Z4152 u127 127),Z796,Z796⟩,Z1517,(R (R Z2642 u113 113) u123 123),Z3780⟩⟩,⟨⟨⟨Z188,Z3942,Z188,Z188⟩,Z977,Z1791,(R Z2880 u64 64)⟩,⟨⟨Z467,Z4013,Z467,Z467⟩,(R u71 Z1167 71),Z2051,Z3333⟩,⟨⟨Z687,Z4088,Z687,Z687⟩,(R Z1335 u89 89),Z2398,Z3575⟩,⟨(R u1 Z823 1),Z1556,(R u60 Z2658 60),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z849 65),Z1563,(R u60 Z2664 60)⟩,⟨⟨Z267,Z3947,Z267,Z267⟩,(R Z996 u28 28),Z1818,Z2902⟩,⟨⟨Z480,Z4020,Z480,Z480⟩,(R u71 Z1175 71),Z2057,Z3341⟩,⟨⟨Z699,Z4093,Z699,Z699⟩,Z1341,(R (R Z2434 u109 109) u127 127),Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,Z891,(R Z1627 u28 28),(R Z2695 u124 124)⟩,⟨⟨(R u71 Z321 71),Z3965,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1023,(R u37 Z1874 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z529,Z4038,Z529,Z529⟩,Z1202,Z2188,Z3443⟩,⟨⟨(R u71 Z739 71),(R Z4115 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1421,Z2541,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3907 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,Z911,Z1652,(R Z2778 u62 62)⟩,⟨⟨(R u71 Z362 71),(R Z3983 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1094,(R u37 Z1913 37),(R u126 Z3199 126)⟩,⟨⟨Z584,(R (R Z4056 u93 93) u106 106),Z584,Z584⟩,Z1227,(R u44 Z2234 44),Z3503⟩,⟨⟨Z775,(R Z4135 u106 106),Z775,Z775⟩,(R Z1473 u61 61),(R Z2593 u122 122),Z3754⟩⟩,⟨⟨⟨Z161,Z3927,Z161,Z161⟩,Z945,Z1729,Z2815⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4001 u93 93),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1132 7),(R u101 (R u71 Z1988 71) 101),Z3319⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z4074,(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,Z1305,Z2344,Z3545⟩,⟨⟨Z801,(R Z4161 u127 127),Z801,Z801⟩,Z1540,Z2647,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,Z868,Z1568,Z2670⟩,⟨⟨Z290,(R Z3951 u106 106),Z290,Z290⟩,Z1001,Z1841,Z2908⟩,⟨⟨Z493,Z4024,Z493,Z493⟩,Z1184,(R u57 Z2070 57),Z3372⟩,⟨⟨Z703,(R Z4101 u127 127),Z703,Z703⟩,(R Z1362 u28 28),Z2470,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3895,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,(R (R Z1631 u28 28) u64 64),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z330 71),Z3969,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1044 u5 5),(R u37 Z1880 37),(R u57 Z3011 57)⟩,⟨⟨Z541,Z4042,Z541,Z541⟩,Z1210,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3451⟩,⟨⟨(R u71 Z748 71),Z4119,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1426,(R Z2562 u58 58),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3914,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z917,Z1656,(R u126 Z2793 126)⟩,⟨⟨(R u71 Z366 71),Z3987,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1102,(R u101 Z1936 101),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z596 u108 108),(R Z4060 u93 93),(R Z596 u108 108),(R Z596 u108 108)⟩,Z1232,(R u44 Z2238 44),Z3509⟩,⟨⟨Z785,Z4141,Z785,Z785⟩,Z1503,Z2615,Z3759⟩⟩,⟨⟨⟨Z181,Z3931,Z181,Z181⟩,Z952,Z1751,Z2832⟩,⟨⟨Z450,Z4006,Z450,Z450⟩,(R u7 Z1145 7),Z2011,Z3323⟩,⟨⟨Z653,Z4080,Z653,Z653⟩,(R (R Z1312 u28 28) u58 58),(R u126 Z2371 126),Z3564⟩,⟨Z805,(R u126 Z1544 126),Z2651,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,Z876,Z1584,Z2679⟩,⟨⟨(R u7 Z304 7),Z3955,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1011,Z1854,(R u57 Z2920 57)⟩,⟨⟨Z503,Z4028,Z503,Z503⟩,Z1194,(R u44 Z2121 44),Z3386⟩,⟨⟨(R u7 Z710 7),(R Z4105 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1366 u28 28),Z2485,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3899,(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,Z1639,Z2754⟩,⟨⟨Z334,Z3973,Z334,Z334⟩,Z1050,(R u37 (R Z1888 u5 5) 37),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨(R u44 Z553 44),Z4046,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1217,(R u44 Z2224 44),Z3463⟩,⟨⟨Z758,Z4123,Z758,Z758⟩,Z1434,(R Z2566 u58 58),Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3919,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z924,(R u37 (R u1 Z1672 1) 37),(R u126 Z2797 126)⟩,⟨⟨Z386,Z3991,Z386,Z386⟩,Z1117,(R u101 Z1940 101),(R Z3237 u61 61)⟩,⟨⟨Z602,Z4066,Z602,Z602⟩,(R u57 Z1244 57),(R u60 (R u44 Z2243 44) 60),Z3519⟩,⟨⟨Z791,Z4147,Z791,Z791⟩,Z1511,Z2630,Z3775⟩⟩,⟨⟨⟨Z185,Z3939,Z185,Z185⟩,Z966,(R Z1763 u106 106),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z458,Z4010,Z458,Z458⟩,(R u71 Z1161 71),Z2033,Z3327⟩,⟨⟨Z671,(R Z4085 u106 106),Z671,Z671⟩,Z1326,Z2385,Z3570⟩,⟨Z811,Z1553,(R u60 Z2655 60),Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z880,(R (R Z1603 u93 93) u127 127),Z2686⟩,⟨⟨(R u7 Z316 7),Z3961,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1019,(R Z1868 u108 108),(R u57 Z2927 57)⟩,⟨⟨Z522,(R Z4034 u93 93),Z522,Z522⟩,Z1198,(R u44 Z2174 44),Z3424⟩,⟨⟨(R u7 Z722 7),Z4109,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1390 u89 89) u123 123),(R u57 Z2493 57),Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3903,(R u65 Z67 65),(R u65 Z67 65)⟩,Z907,Z1644,Z2766⟩,⟨⟨(R u7 Z341 7),(R Z3979 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1077,Z1905,(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨Z575,(R Z4052 u93 93),Z575,Z575⟩,Z1223,(R u44 Z2228 44),Z3477⟩,⟨⟨Z768,(R Z4131 u127 127),Z768,Z768⟩,Z1461,(R (R Z2588 u113 113) u122 122),Z3712⟩⟩,⟨⟨⟨Z153,Z3923,Z153,Z153⟩,Z938,(R u101 (R u65 Z1698 65) 101),Z2807⟩,⟨⟨(R u1 Z398 1),Z3995,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1125,(R u37 (R u7 Z1962 7) 37),Z3310⟩,⟨⟨(R Z620 u5 5),(R Z4070 u106 106),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u57 Z1251 57),(R u37 Z2294 37),Z3528⟩,⟨⟨Z797,Z4153,Z797,Z797⟩,(R Z1522 u62 62),(R Z2643 u113 113),Z3784⟩⟩,⟨⟨⟨Z189,Z3943,Z189,Z189⟩,(R Z992 u28 28),Z1799,(R Z2881 u64 64)⟩,⟨⟨Z469,(R Z4016 u127 127),Z469,Z469⟩,(R u71 Z1169 71),Z2052,Z3335⟩,⟨⟨Z688,Z4089,Z688,Z688⟩,(R (R Z1336 u89 89) u122 122),Z2401,Z3579⟩,⟨(R u1 Z827 1),Z1557,Z2659,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z859 u89 89) u113 113),Z1564,(R u60 Z2665 60)⟩,⟨⟨(R Z269 u5 5),Z3948,(R Z269 u5 5),(R Z269 u5 5)⟩,Z997,Z1822,Z2903⟩,⟨⟨Z483,Z4021,Z483,Z483⟩,Z1177,Z2060,Z3352⟩,⟨⟨Z700,Z4094,Z700,Z700⟩,Z1355,Z2435,Z3601⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,Z892,(R (R Z1628 u28 28) u64 64),(R Z2698 u124 124)⟩,⟨⟨(R u71 Z322 71),Z3966,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1025,(R u37 Z1875 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z535,Z4039,Z535,Z535⟩,Z1203,Z2214,Z3445⟩,⟨⟨(R u71 Z740 71),Z4116,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1422,Z2547,Z3658⟩⟩,⟨⟨⟨Z87,(R Z3908 u93 93),Z87,Z87⟩,Z913,Z1653,(R u126 Z2790 126)⟩,⟨⟨(R u71 Z363 71),Z3984,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1097,(R u101 Z1932 101),(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z593,(R Z4057 u93 93),Z593,Z593⟩,Z1228,(R u60 (R u44 Z2235 44) 60),Z3505⟩,⟨⟨Z777,(R Z4136 u106 106),Z777,Z777⟩,Z1500,Z2594,Z3755⟩⟩,⟨⟨⟨Z162,Z3928,Z162,Z162⟩,Z947,Z1732,Z2817⟩,⟨⟨Z440,Z4002,Z440,Z440⟩,(R u7 Z1135 7),(R u101 (R u71 Z1997 71) 101),Z3320⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z4075,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,(R Z1309 u28 28),Z2347,Z3548⟩,⟨⟨Z802,(R Z4164 u127 127),Z802,Z802⟩,(R u126 Z1541 126),Z2648,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,Z869,Z1569,Z2674⟩,⟨⟨Z293,Z3952,Z293,Z293⟩,Z1002,Z1847,Z2909⟩,⟨⟨Z494,(R Z4025 u106 106),Z494,Z494⟩,Z1187,(R u57 Z2074 57),Z3382⟩,⟨⟨Z704,(R Z4102 u127 127),Z704,Z704⟩,(R Z1363 u28 28),(R Z2482 u108 108),Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3896,(R u1 Z45 1),(R u1 Z45 1)⟩,Z899,(R (R Z1632 u28 28) u64 64),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z331 71),Z3970,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1046 u5 5),(R u37 Z1882 37),(R u57 Z3012 57)⟩,⟨⟨Z545,Z4043,Z545,Z545⟩,Z1212,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3452⟩,⟨⟨(R u71 Z749 71),Z4120,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1428,(R Z2563 u58 58),Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3915,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z918,Z1657,(R u126 Z2794 126)⟩,⟨⟨(R u71 Z368 71),Z3988,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1113,(R u101 Z1937 101),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z597 u108 108),(R Z4061 u93 93),(R Z597 u108 108),(R Z597 u108 108)⟩,Z1233,(R u60 (R u44 Z2239 44) 60),Z3510⟩,⟨⟨Z787,Z4142,Z787,Z787⟩,Z1505,Z2616,Z3762⟩⟩,⟨⟨⟨Z182,Z3932,Z182,Z182⟩,Z958,Z1754,Z2839⟩,⟨⟨Z452,Z4007,Z452,Z452⟩,(R u7 Z1148 7),Z2025,Z3324⟩,⟨⟨Z662,Z4082,Z662,Z662⟩,(R Z1313 u58 58),(R u126 Z2375 126),Z3566⟩,⟨Z806,(R u126 Z1545 126),(R u60 Z2652 60),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,Z877,Z1585,Z2680⟩,⟨⟨(R u7 Z305 7),Z3956,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1015,(R Z1865 u108 108),(R u57 Z2921 57)⟩,⟨⟨Z509,Z4029,Z509,Z509⟩,Z1195,Z2126,Z3388⟩,⟨⟨(R u7 Z713 7),Z4106,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1384,(R Z2486 u108 108),Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3900,(R u65 Z64 65),(R u65 Z64 65)⟩,Z904,Z1641,Z2757⟩,⟨⟨(R u7 Z335 7),Z3974,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),(R u101 Z1889 101),(R u126 (R u125 Z3186 125) 126)⟩,⟨⟨(R u44 Z559 44),(R Z4049 u127 127),(R u44 Z559 44),(R u44 Z559 44)⟩,Z1219,(R u44 Z2225 44),Z3469⟩,⟨⟨Z759,Z4124,Z759,Z759⟩,Z1437,(R Z2567 u58 58),Z3699⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3920,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z926,(R u37 (R u1 Z1677 1) 37),(R u126 Z2799 126)⟩,⟨⟨Z387,Z3992,Z387,Z387⟩,Z1118,(R u101 Z1941 101),(R u126 Z3304 126)⟩,⟨⟨Z605,Z4067,Z605,Z605⟩,(R u57 Z1245 57),(R u37 Z2285 37),Z3522⟩,⟨⟨Z794,Z4148,Z794,Z794⟩,Z1512,Z2639,Z3776⟩⟩,⟨⟨⟨Z186,Z3940,Z186,Z186⟩,Z969,Z1765,Z2859⟩,⟨⟨Z459,Z4011,Z459,Z459⟩,(R u71 Z1163 71),Z2048,Z3328⟩,⟨⟨Z673,(R Z4086 u106 106),Z673,Z673⟩,Z1328,Z2388,Z3572⟩,⟨(R u1 Z814 1),Z1554,(R u60 Z2656 60),Z3826⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,Z881,(R (R Z1605 u93 93) u127 127),Z2689⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3962,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1020,(R Z1869 u108 108),(R u57 Z2928 57)⟩,⟨⟨Z523,Z4035,Z523,Z523⟩,Z1199,(R u44 Z2175 44),Z3425⟩,⟨⟨(R u7 Z723 7),Z4110,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1391 u89 89) u123 123),(R u57 Z2497 57),Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3904,(R u65 Z68 65),(R u65 Z68 65)⟩,Z908,Z1646,Z2769⟩,⟨⟨(R u7 Z342 7),Z3980,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1080,(R u37 Z1906 37),(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨Z577,(R Z4053 u93 93),Z577,Z577⟩,Z1224,(R u60 (R u44 Z2229 44) 60),Z3498⟩,⟨⟨Z770,(R Z4132 u106 106),Z770,Z770⟩,(R Z1469 u61 61),(R (R Z2589 u113 113) u122 122),Z3713⟩⟩,⟨⟨⟨Z154,Z3924,Z154,Z154⟩,Z940,Z1712,Z2808⟩,⟨⟨Z410,(R Z3998 u127 127),Z410,Z410⟩,Z1126,(R u37 (R u7 Z1971 7) 37),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R Z621 u5 5),Z4071,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1253 57),Z2329,Z3530⟩,⟨⟨Z798,Z4154,Z798,Z798⟩,Z1537,(R (R Z2644 u113 113) u123 123),Z3787⟩⟩,⟨⟨⟨Z190,(R Z3944 u93 93),Z190,Z190⟩,Z993,Z1813,Z2882⟩,⟨⟨Z472,Z4017,Z472,Z472⟩,(R u71 Z1171 71),Z2054,Z3336⟩,⟨⟨Z689,Z4090,Z689,Z689⟩,(R (R Z1337 u89 89) u122 122),Z2404,Z3589⟩,⟨Z833,Z1558,Z2660,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3841,(R u1 Z7 1),(R u1 Z7 1)⟩,Z864,Z1565,Z2666⟩,⟨⟨Z284,Z3949,Z284,Z284⟩,Z998,Z1831,Z2906⟩,⟨⟨(R Z488 u106 106),Z4022,(R Z488 u106 106),(R Z488 u106 106)⟩,Z1182,Z2061,Z3353⟩,⟨⟨Z701,Z4095,Z701,Z701⟩,Z1358,(R u44 Z2442 44),Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,Z894,(R (R Z1629 u28 28) u64 64),(R Z2699 u124 124)⟩,⟨⟨(R u71 Z327 71),Z3967,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1028,(R u37 Z1876 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z538,Z4040,Z538,Z538⟩,Z1205,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3446⟩,⟨⟨(R u71 Z742 71),Z4117,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1423,Z2548,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3909,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z914,Z1654,Z2791⟩,⟨⟨(R u71 Z364 71),Z3985,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1098,(R u101 Z1933 101),Z3231⟩,⟨⟨(R Z594 u108 108),(R Z4058 u93 93),(R Z594 u108 108),(R Z594 u108 108)⟩,Z1229,(R u44 Z2236 44),Z3506⟩,⟨⟨Z778,(R (R Z4139 u106 106) u127 127),Z778,Z778⟩,Z1501,Z2598,Z3756⟩⟩,⟨⟨⟨Z163,Z3929,Z163,Z163⟩,Z948,Z1734,Z2824⟩,⟨⟨Z443,Z4004,Z443,Z443⟩,(R u7 Z1137 7),(R u101 (R u71 Z1999 71) 101),Z3321⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z4078 u127 127),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,(R (R Z1310 u28 28) u58 58),(R Z2350 u62 62),Z3551⟩,⟨Z803,(R u126 Z1542 126),(R u60 Z2649 60),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,Z873,Z1571,Z2676⟩,⟨⟨(R Z294 u69 69),Z3953,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1005,Z1848,Z2910⟩,⟨⟨Z496,Z4026,Z496,Z496⟩,Z1191,Z2086,Z3384⟩,⟨⟨Z705,Z4103,Z705,Z705⟩,(R Z1364 u28 28),(R Z2483 u108 108),Z3617⟩⟩,⟨⟨⟨Z61,Z3897,Z61,Z61⟩,Z901,Z1634,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z332 71),(R Z3971 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1047 u5 5),(R u37 Z1883 37),(R u57 Z3014 57)⟩,⟨⟨Z546,Z4044,Z546,Z546⟩,Z1213,(R (R Z2221 u108 108) u123 123),Z3454⟩,⟨⟨(R u71 Z751 71),Z4121,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1431,Z2564,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3916,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z919,Z1658,Z2795⟩,⟨⟨(R u71 Z369 71),Z3989,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1114,(R u101 Z1938 101),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z598 u108 108),(R (R Z4064 u93 93) u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,(R u57 Z1239 57),(R u60 (R u44 Z2240 44) 60),Z3512⟩,⟨⟨Z788,Z4143,Z788,Z788⟩,Z1506,Z2618,Z3763⟩⟩,⟨⟨⟨Z183,(R Z3937 u127 127),Z183,Z183⟩,Z961,Z1757,(R (R Z2853 u117 117) u127 127)⟩,⟨⟨Z456,(R Z4008 u106 106),Z456,Z456⟩,(R u7 Z1149 7),Z2028,Z3325⟩,⟨⟨Z664,Z4083,Z664,Z664⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2377 u106 106) u109 109),Z3568⟩,⟨Z808,(R u126 Z1546 126),Z2653,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,Z878,(R (R Z1601 u93 93) u127 127),Z2683⟩,⟨⟨(R u7 Z306 7),(R Z3959 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1017,(R Z1866 u108 108),(R u57 Z2922 57)⟩,⟨⟨Z514,Z4030,Z514,Z514⟩,Z1196,(R Z2142 u58 58),Z3390⟩,⟨⟨(R u7 Z714 7),Z4107,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1388 u89 89),(R Z2487 u108 108),Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3901,(R u65 Z65 65),(R u65 Z65 65)⟩,Z905,Z1642,Z2760⟩,⟨⟨(R u7 Z339 7),Z3975,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R u101 Z1890 101),(R u126 (R u125 Z3187 125) 126)⟩,⟨⟨Z573,(R Z4050 u93 93),Z573,Z573⟩,Z1221,(R u60 (R u44 Z2226 44) 60),Z3471⟩,⟨⟨Z761,Z4125,Z761,Z761⟩,Z1450,Z2580,Z3708⟩⟩,⟨⟨⟨Z141,(R Z3921 u106 106),Z141,Z141⟩,Z932,(R u37 (R u1 Z1678 1) 37),(R Z2802 u117 117)⟩,⟨⟨(R u1 Z389 1),Z3993,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1123,Z1957,(R u126 Z3305 126)⟩,⟨⟨Z609,Z4068,Z609,Z609⟩,(R u57 Z1248 57),(R u37 Z2287 37),Z3524⟩,⟨⟨Z795,Z4149,Z795,Z795⟩,Z1514,(R (R Z2641 u113 113) u123 123),Z3778⟩⟩,⟨⟨⟨Z187,Z3941,Z187,Z187⟩,Z970,Z1787,Z2866⟩,⟨⟨Z460,Z4012,Z460,Z460⟩,(R u71 Z1165 71),Z2049,Z3331⟩,⟨⟨Z678,Z4087,Z678,Z678⟩,Z1331,Z2392,Z3574⟩,⟨(R u1 Z817 1),Z1555,Z2657,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,Z882,Z1606,Z2692⟩,⟨⟨(R u71 Z319 71),Z3963,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1021,(R Z1870 u108 108),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z525,Z4036,Z525,Z525⟩,Z1200,(R u44 Z2177 44),Z3427⟩,⟨⟨Z728,(R Z4113 u127 127),Z728,Z728⟩,(R Z1392 u123 123),(R u57 Z2499 57),Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3905,(R u65 Z69 65),(R u65 Z69 65)⟩,Z909,Z1650,Z2772⟩,⟨⟨(R u7 Z343 7),Z3981,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1085,(R u37 Z1908 37),(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨Z580,(R Z4054 u93 93),Z580,Z580⟩,Z1225,(R u60 (R u44 Z2231 44) 60),Z3500⟩,⟨⟨Z772,(R Z4133 u106 106),Z772,Z772⟩,(R Z1470 u61 61),(R (R Z2591 u113 113) u122 122),Z3742⟩⟩,⟨⟨⟨Z155,Z3925,Z155,Z155⟩,Z943,Z1726,Z2811⟩,⟨⟨(R u65 Z415 65),Z3999,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1127,(R u37 (R u7 Z1973 7) 37),Z3317⟩,⟨⟨(R Z625 u5 5),Z4072,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1254 57),Z2336,Z3531⟩,⟨⟨Z799,(R Z4157 u127 127),Z799,Z799⟩,Z1538,(R Z2645 u123 123),Z3789⟩⟩,⟨⟨⟨Z261,Z3945,Z261,Z261⟩,(R Z994 u28 28),Z1814,(R Z2884 u64 64)⟩,⟨⟨Z477,(R Z4018 u93 93),Z477,Z477⟩,(R u71 Z1172 71),Z2055,Z3337⟩,⟨⟨Z696,Z4091,Z696,Z696⟩,(R (R Z1338 u89 89) u122 122),Z2415,Z3591⟩,⟨(R u65 Z840 65),Z1560,(R u60 Z2661 60),Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
