import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1032199) (lf 57349) (lf 57349)) (lf 30239724216359) (lf 1827023) (lf 7584210993)) (node (node (lf 42334217805837) (lf 116559775957036) (lf 42334217805837) (lf 42334217805837)) (lf 26941189365801) (lf 66526963769431) (lf 3178761)) (node (node (lf 117110136348821) (lf 15436636262) (lf 117110136348821) (lf 117110136348821)) (lf 16711491737) (lf 69825498701911) (lf 3506487)) (node (lf 86441664369572614550798358) (lf 125908377247941) (lf 66528037642341) (lf 3359083))) (node (node (node (lf 872488965) (lf 125354526933016) (lf 872488965) (lf 872488965)) (lf 57727649128487) (lf 5839167571) (lf 8121147479)) (node (node (lf 1433759) (lf 117659824472116) (lf 1433759) (lf 1433759)) (lf 8855234388183685070992) (lf 119311441764553) (lf 3293463)) (node (node (lf 84022336846697872777953286) (lf 13422805064) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12685058205) (lf 1013431976446263456) (lf 3375433)) (node (lf 10805813401) (lf 40136939708425) (lf 132506789404841) (lf 3506553))) (node (node (node (lf 7231862348606289805445) (lf 117658213859356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736881380318601250) (lf 12544182333624451366932) (lf 8523735103)) (node (node (lf 1204243) (lf 125356540198966) (lf 1204243) (lf 1204243)) (lf 1387141674136010772) (lf 123709622395033) (lf 3178785)) (node (node (lf 10330573015638421454856) (lf 1695870) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12819292335) (lf 13134568226422339960868) (lf 3391829)) (node (lf 55528088969251) (lf 8560262142083443753096) (lf 9150666052578913616040) (lf 11274616839))) (node (node (node (lf 40134925950981) (lf 116559507521576) (lf 40134925950981) (lf 40134925950981)) (lf 3288719399) (lf 103367511405016791359471638) (lf 3252619)) (node (node (lf 46731190542357) (lf 16643981370) (lf 46731190542357) (lf 46731190542357)) (lf 1499317) (lf 53332555702301) (lf 3309867)) (node (node (lf 51129505521691) (lf 131956428636256) (lf 51129505521691) (lf 51129505521691)) (lf 55530505183301) (lf 130857454854342) (lf 3277151)) (node (lf 125906229436579) (lf 14832771277) (lf 16175177901) (lf 1695751)))) (node (node (node (node (lf 9518817198302440767492) (lf 94568200896536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137507) (lf 53331750363153) (lf 1085498367919390896)) (node (node (lf 774704907479523460) (lf 126455380754476) (lf 774704907479523460) (lf 774704907479523460)) (lf 62125695639569) (lf 66526426882073) (lf 3162383)) (node (node (lf 7822230220957885309074) (lf 16644595832) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 34638576050203) (lf 105784551419033653416149022) (lf 3440955)) (node (lf 14966579351) (lf 8412634141899923931268) (lf 66527500738601) (lf 3342703))) (node (node (node (lf 2483200005) (lf 10201579544) (lf 2483200005) (lf 2483200005)) (lf 10920940888539839889416) (lf 5839151123) (lf 8523800631)) (node (node (lf 2214731785) (lf 131953475846196) (lf 2214731785) (lf 2214731785)) (lf 3557187603) (lf 136904298930391) (lf 3473689)) (node (node (lf 118209782161559) (lf 14362992726) (lf 118209782161559) (lf 118209782161559)) (lf 1548445) (lf 6778806307) (lf 3539273)) (node (lf 15100813465) (lf 99135754491495030974873608) (lf 136905372803301) (lf 3416479))) (node (node (node (lf 319495) (lf 131951865233436) (lf 319495) (lf 319495)) (lf 59926672416811) (lf 121510330671253) (lf 8523817057)) (node (node (lf 10134659219) (lf 12214845494) (lf 10134659219) (lf 10134659219)) (lf 103366241058964) (lf 9150562459341049888920) (lf 3227943)) (node (node (lf 7969714099905612644488) (lf 126458065109076) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1548465) (lf 127558718357668) (lf 3539285)) (node (lf 24741763391493) (lf 876635) (lf 1941613) (lf 12080021511))) (node (node (node (lf 40134926082057) (lf 126455112319016) (lf 40134926082057) (lf 40134926082057)) (lf 4228243499) (lf 122609976533143) (lf 3326211)) (node (node (lf 29139004465157) (lf 647235) (lf 29139004465157) (lf 29139004465157)) (lf 1499289) (lf 123709890928845) (lf 3359023)) (node (node (lf 85837127663781805736230924) (lf 131956697071716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 55531042086981) (lf 1071984270166769830) (lf 3514795)) (node (lf 125906229502117) (lf 13758931085) (lf 130307497500845) (lf 14362001415)))) (node (node (node (node (lf 1597573) (lf 10201096216) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 132505178579145) (lf 974931)) (node (node (lf 385041) (lf 100067638165556) (lf 385041) (lf 385041)) (lf 16174686383) (lf 66526426865737) (lf 3293455)) (node (node (lf 30238247673875) (lf 13893173320) (lf 30238247673875) (lf 30238247673875)) (lf 11584834533905444192282) (lf 1843297) (lf 3547567)) (node (lf 18144022470681) (lf 98530627489893313900199942) (lf 62129453998121) (lf 3359091))) (node (node (node (lf 11074084997) (lf 100066027552796) (lf 11074084997) (lf 11074084997)) (lf 15637749927) (lf 48933972369429) (lf 1693419988264484952)) (node (node (lf 82209907429036952849055752) (lf 12214362166) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959840803) (lf 136903762043033) (lf 3244315)) (node (node (lf 7895918115861830975622) (lf 15302516836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1564735) (lf 57731139264581) (lf 3260747)) (node (lf 2886000675) (lf 128106595147973) (lf 136904835899561) (lf 3539327))) (node (node (node (lf 1368199) (lf 98967321215016) (lf 1368199) (lf 1368199)) (lf 90673421238059478307651620) (lf 118761551593620) (lf 211114689232992)) (node (node (lf 15944596496403) (lf 647226) (lf 15944596496403) (lf 15944596496403)) (lf 65424633159703) (lf 6107586587) (lf 3375401)) (node (node (lf 50031738724379) (lf 123159664394326) (lf 50031738724379) (lf 50031738724379)) (lf 1597507) (lf 61029942616103) (lf 3473751)) (node (lf 55528088969221) (lf 13826097346) (lf 62129722662957) (lf 475143))) (node (node (node (lf 110511187435657) (lf 98967589650476) (lf 110511187435657) (lf 110511187435657)) (lf 91277957943850287122169894) (lf 118761685827734) (lf 3449251)) (node (node (lf 117108257235091) (lf 14228676692) (lf 117108257235091) (lf 117108257235091)) (lf 1482921) (lf 123709890863261) (lf 3424565)) (node (node (lf 8117414157133615890572) (lf 136354877866086) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 97926090784102505085681668) (lf 66527500755045) (lf 3424613)) (node (lf 8412526040113757855906) (lf 8707854109071898083468) (lf 69826572574823) (lf 15301640199)))) (node (node (node (node (lf 1597587) (lf 13892780056) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 132505178546321) (lf 679987)) (node (node (lf 1302673) (lf 109963242962996) (lf 1302673) (lf 1302673)) (lf 16174686381) (lf 53332287234073) (lf 3358995)) (node (node (lf 47832447000599) (lf 125357748158536) (lf 47832447000599) (lf 47832447000599)) (lf 33539064438813) (lf 106389051217826615441096736) (lf 3211591)) (node (lf 53328528777233) (lf 7896134315035445444742) (lf 128108608659657) (lf 3375481))) (node (node (node (lf 13221601413) (lf 109961632350236) (lf 13221601413) (lf 13221601413)) (lf 32438747504683) (lf 48933972254741) (lf 1941693)) (node (node (lf 14026940553) (lf 13893025846) (lf 14026940553) (lf 14026940553)) (lf 1387141674136125476) (lf 136903762026697) (lf 3440925)) (node (node (lf 48929945346057) (lf 16107823216) (lf 48929945346057) (lf 48929945346057)) (lf 69823216705583) (lf 13134568226422340206628) (lf 3178833)) (node (lf 93469629776035) (lf 7969930299079227113608) (lf 132506789159081) (lf 10200743943))) (node (node (node (lf 22541129293829) (lf 13087604776) (lf 22541129293829) (lf 22541129293829)) (lf 8707709976289488486540) (lf 52232775720983) (lf 3187075)) (node (node (lf 46731190509587) (lf 15033172026) (lf 46731190509587) (lf 46731190509587)) (lf 11437512780695877238806) (lf 53332555816989) (lf 3522857)) (node (node (lf 10404368998033204142098) (lf 136353804124246) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 811075) (lf 108203214755541699262988326) (lf 3178845)) (node (lf 55528894275589) (lf 6241755205) (lf 16175177957) (lf 1597575))) (node (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 48934106603593) (lf 3514795)) (node (node (lf 117108525703317) (lf 15033983072) (lf 117108525703317) (lf 117108525703317)) (lf 16711590057) (lf 14832738461) (lf 3359031)) (node (node (lf 4228112411) (lf 16644030584) (lf 4228112411) (lf 4228112411)) (lf 112713432342661) (lf 62129454243881) (lf 3359079)) (node (lf 8412526040113757855876) (lf 778319) (lf 131957436039342) (lf 16107044871))))) (node (node (node (node (node (lf 155653) (lf 1106046) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 1958095) (lf 111225344864161882050265136)) (node (node (lf 9887797112474236461060) (lf 117659287601196) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26941055115281) (lf 53332287348761) (lf 3227913)) (node (node (lf 117110136283269) (lf 16107044931) (lf 117110136283269) (lf 117110136283269)) (lf 1116992775226982552) (lf 69825498701855) (lf 3522871)) (node (lf 14966595743) (lf 125907840311429) (lf 62129454227529) (lf 3178861))) (node (node (node (lf 1409359877) (lf 126454038577176) (lf 1409359877) (lf 1409359877)) (lf 57727112241161) (lf 6107603027) (lf 8121147447)) (node (node (lf 927837191354318982) (lf 123157382692916) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691421747) (lf 136903762043093) (lf 3326231)) (node (node (lf 84023517438318590189256710) (lf 14227767375) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1548469) (lf 1013430876934635680) (lf 3408201)) (node (lf 123705863938201) (lf 57729259970569) (lf 136904835915977) (lf 3539321))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 96218878664867) (lf 12544200348022960848916) (lf 69826438225983)) (node (node (lf 1812127763) (lf 126456051843126) (lf 1812127763) (lf 1812127763)) (lf 12685058197) (lf 136904298930329) (lf 3359011)) (node (node (lf 10330573015638421438472) (lf 117661971955796) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12819292319) (lf 130307766132901) (lf 3424597)) (node (lf 55528357404707) (lf 647245) (lf 7315742763) (lf 11275395112))) (node (node (node (lf 22541666230281) (lf 117659019165736) (lf 22541666230281) (lf 22541666230281)) (lf 4228259887) (lf 103367511432038939215052822) (lf 3285391)) (node (node (lf 29138736029701) (lf 1032250) (lf 29138736029701) (lf 29138736029701)) (lf 12282405033) (lf 51132995575837) (lf 3440941)) (node (node (lf 15944730714125) (lf 136354475212896) (lf 15944730714125) (lf 15944730714125)) (lf 55531042054213) (lf 130857454854310) (lf 3293535)) (node (lf 125905692598437) (lf 15906513101) (lf 132507057627309) (lf 1105999)))) (node (node (node (node (lf 1106053) (lf 98966247473176) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 101553310987325458780586000) (lf 1085498367650955440)) (node (node (lf 918820095555379332) (lf 131952938975276) (lf 918820095555379332) (lf 918820095555379332)) (lf 11216124826914795126800) (lf 53332287332425) (lf 3211535)) (node (node (lf 7822230220957683957892) (lf 1032259) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11584834534455804051498) (lf 123710025162911) (lf 3522875)) (node (lf 14966841503) (lf 8412670172895966150788) (lf 57731139051561) (lf 3441009))) (node (node (node (lf 78582687194285503361908741) (lf 92369446043676) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920940892388331929608) (lf 102157552558725185994768402) (lf 7986798647)) (node (node (lf 3288473609) (lf 136351522422836) (lf 3288473609) (lf 3288473609)) (lf 3959873587) (lf 123709622509721) (lf 3490073)) (node (node (lf 118209782145171) (lf 15033172047) (lf 118209782145171) (lf 118209782145171)) (lf 12685058221) (lf 6913024035) (lf 3162443)) (node (lf 15100813457) (lf 99135754527523827993837576) (lf 132506789388489) (lf 3359103))) (node (node (node (lf 581639) (lf 136349911810076) (lf 581639) (lf 581639)) (lf 59927477723173) (lf 120960776315076) (lf 8523751521)) (node (node (lf 10403094675) (lf 548922) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 6376104027) (lf 3260711)) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (lf 1548449) (lf 129757741613220) (lf 3359063)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 62129722712165) (lf 12080701492))) (node (node (node (lf 79791760533807327459983364) (lf 131952670539816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243495) (lf 122060287959238) (lf 3350935)) (node (node (lf 46731190509573) (lf 1695811) (lf 46731190509573) (lf 46731190509573)) (lf 2039991) (lf 15101305045) (lf 3244337)) (node (node (lf 8117414157133615939732) (lf 136354743648356) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 46734412128261) (lf 130857387475110) (lf 3228003)) (node (lf 125905692565637) (lf 15906611405) (lf 15906480301) (lf 14362402902)))) (node (node (node (node (lf 1204359) (lf 13087473688) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 132506252353741) (lf 974899)) (node (node (lf 647185) (lf 12080070708) (lf 647185) (lf 647185)) (lf 11879686313) (lf 48933972287513) (lf 3326223)) (node (node (lf 47830433718291) (lf 116561655005256) (lf 47830433718291) (lf 47830433718291)) (lf 1548349) (lf 53332690051105) (lf 3178821)) (node (lf 53328528793625) (lf 98531217785703672605851654) (lf 66527500509225) (lf 3391859))) (node (node (node (lf 13221568645) (lf 10469457948) (lf 13221568645) (lf 13221568645)) (lf 15637749925) (lf 51132995625029) (lf 16712016089)) (node (node (lf 14026940557) (lf 13087719478) (lf 14026940557) (lf 14026940557)) (lf 3959840787) (lf 123709622493385) (lf 3277083)) (node (node (lf 7896026205551422750854) (lf 15435874383) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638576148527) (lf 59930162520133) (lf 3293515)) (node (lf 87650737709102135901454371) (lf 128107668906183) (lf 128108474212521) (lf 3178881))) (node (node (node (lf 1630343) (lf 100066832859176) (lf 1630343) (lf 1630343)) (lf 90673421238057828838834188) (lf 120960574849172) (lf 211114689167456)) (node (node (lf 29138736029715) (lf 1695802) (lf 29138736029715) (lf 29138736029715)) (lf 11437260579116744491030) (lf 12765570287955625000986) (lf 3408169)) (node (node (lf 50029859659795) (lf 125358687682646) (lf 50029859659795) (lf 50029859659795)) (lf 565315) (lf 61029808365607) (lf 3490135)) (node (lf 29140078338053) (lf 1679437) (lf 62129722466349) (lf 1105978))) (node (node (node (lf 110512261243017) (lf 100067101294636) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 122060220711062) (lf 3457285)) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (lf 1482905) (lf 15101304989) (lf 3473717)) (node (node (lf 2214846487) (lf 15436071014) (lf 2214846487) (lf 2214846487)) (lf 97926681115943859833552900) (lf 57731273498697) (lf 3457381)) (node (lf 8412490009117514285188) (lf 1695823) (lf 62129856897071) (lf 15301927012)))) (node (node (node (node (lf 1597603) (lf 116558433779736) (lf 1597603) (lf 1597603)) (lf 22542605918217) (lf 132506252353681) (lf 1666396739890462770)) (node (node (lf 1433745) (lf 12080242740) (lf 1433745) (lf 1433745)) (lf 11879653521) (lf 66526963769369) (lf 3211543)) (node (node (lf 30238650327059) (lf 126457259802696) (lf 30238650327059) (lf 30238650327059)) (lf 33538661785629) (lf 1013431976714764496) (lf 3227975)) (node (lf 53328528744465) (lf 8486430125394151096454) (lf 128108608659625) (lf 3408249))) (node (node (node (lf 11074183301) (lf 10469629980) (lf 11074183301) (lf 11074183301)) (lf 32438613270563) (lf 51132995510293) (lf 1810621)) (node (node (lf 11879587985) (lf 116560447045686) (lf 11879587985) (lf 11879587985)) (lf 1387141674136125460) (lf 119311307448473) (lf 3490077)) (node (node (lf 10330320810210796666888) (lf 16643981391) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 69823216705567) (lf 107598382910851810972958756) (lf 3244369)) (node (lf 1351717) (lf 8560226109437932765320) (lf 136904835670185) (lf 10201653272))) (node (node (node (lf 40133315338245) (lf 109962437656616) (lf 40133315338245) (lf 40133315338245)) (lf 8707709974640019669132) (lf 52232641470487) (lf 3195139)) (node (node (lf 46732801122323) (lf 15301640250) (lf 46732801122323) (lf 46732801122323)) (lf 11437512784544503480342) (lf 51133398294557) (lf 3195179)) (node (node (lf 10404369013426501148690) (lf 14362329174) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1614019) (lf 131407277777095) (lf 3277149)) (node (lf 95119098552483) (lf 7315628109) (lf 132507057823949) (lf 13422362631))) (node (node (node (lf 24740957921293) (lf 109962706092076) (lf 24740957921293) (lf 24740957921293)) (lf 16040452263) (lf 66526426882133) (lf 3522821)) (node (node (lf 117110136316053) (lf 15301640259) (lf 117110136316053) (lf 117110136316053)) (lf 1384601) (lf 1008927826794610844) (lf 3408183)) (node (lf 4228112407) (lf 125908377215173) (lf 66527500755017) (lf 3408231)) (node (lf 1368103) (lf 909391) (lf 131407076245678) (lf 16107233392))))) (node (node (node (node (node (lf 286725) (lf 85772107743256) (lf 286725) (lf 286725)) (lf 56628540153895) (lf 1712209) (lf 1085498367919587536)) (node (node (lf 9887797121271134814221) (lf 123156845821996) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 62125695672361) (lf 66526426882121) (lf 3178765)) (node (node (lf 6641530511650192507012) (lf 16107724912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34638710399019) (lf 69825364451415) (lf 3359035)) (node (lf 12819095707) (lf 125908377182341) (lf 62129454227497) (lf 3211631))) (node (node (node (lf 2483101701) (lf 131951596797976) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 5704933395) (lf 8523800679)) (node (node (lf 1187857) (lf 125356405981236) (lf 1187857) (lf 1187857)) (lf 3959857203) (lf 119311441764505) (lf 3375385)) (node (node (lf 84023517546408279781031942) (lf 14228774996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12684992669) (lf 6913040483) (lf 3457353)) (node (lf 15100813469) (lf 99135754527527676485877828) (lf 136904835915945) (lf 3187075))) (node (node (node (lf 73735) (lf 125354795368476) (lf 73735) (lf 73735)) (lf 11678343330) (lf 12544200349672429617172) (lf 14093884494345342271550)) (node (node (lf 5570224147) (lf 131953610063926) (lf 5570224147) (lf 5570224147)) (lf 12148056213) (lf 136903761928345) (lf 3391779)) (node (node (lf 119307280490633) (lf 123159530176596) (lf 119307280490633) (lf 119307280490633)) (lf 105015575691422) (lf 129757943210180) (lf 3473749)) (node (lf 55528894275619) (lf 745549) (lf 7181459499) (lf 11543085063))) (node (node (node (lf 40133852274697) (lf 123156577386536) (lf 40133852274697) (lf 40133852274697)) (lf 7449485359) (lf 122610110881991) (lf 3293443)) (node (node (lf 46730922074117) (lf 13422362691) (lf 46730922074117) (lf 46730922074117)) (lf 16711606453) (lf 12839366271999406669900) (lf 3457325)) (node (node (lf 85835946946058649289785356) (lf 15033417824) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 46734143692805) (lf 1071984270166769830) (lf 3318163)) (node (lf 125906229469349) (lf 14832738501) (lf 15906676941) (lf 1695879)))) (node (node (node (node (lf 1204357) (lf 100065759117336) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 101553901350691461298487312) (lf 1085497268139327664)) (node (node (lf 918828892453707908) (lf 136350985551916) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702701) (lf 66526963769429) (lf 3244303)) (node (node (lf 7822230220957885309060) (lf 1597566) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11584834534455804051482) (lf 123160269275294) (lf 3309885)) (node (lf 8191210140627843104918) (lf 1630279) (lf 66528037642313) (lf 3457393))) (node (node (node (lf 9463472261) (lf 94568469331996) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331913224) (lf 1744981) (lf 7986667575)) (node (node (lf 5435957257) (lf 12080627764) (lf 5435957257) (lf 5435957257)) (lf 3691405347) (lf 136903762043081) (lf 3522841)) (node (node (lf 118209782210711) (lf 15034081376) (lf 118209782210711) (lf 118209782210711)) (lf 12685058205) (lf 106993846205060452603936802) (lf 3195211)) (node (lf 1335331) (lf 99135754527527676485877768) (lf 132506789388457) (lf 3383707))) (node (node (node (lf 1122439) (lf 10470015004) (lf 1122439) (lf 1122439)) (lf 59926403915789) (lf 990910679573102740) (lf 8121098337)) (node (node (lf 84672462880915) (lf 1597498) (lf 84672462880915) (lf 84672462880915)) (lf 30239992635415) (lf 6241869851) (lf 3309863)) (node (node (lf 32437673631771) (lf 136353669906516) (lf 32437673631771) (lf 32437673631771)) (lf 12685025441) (lf 1062977070777794724) (lf 3408215)) (node (lf 29139809902597) (lf 1695949) (lf 59930565189677) (lf 12214255623))) (node (node (node (lf 79791760605864921497911300) (lf 136350717116456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468967) (lf 999917878962077846) (lf 3391749)) (node (node (lf 46732801187861) (lf 1597519) (lf 46732801187861) (lf 46732801187861)) (lf 12282306713) (lf 123709890928797) (lf 3375413)) (node (node (lf 8117414157133615939724) (lf 15301853284) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 55530505150469) (lf 1908841) (lf 3375461)) (node (lf 125906229436549) (lf 14832738445) (lf 1080994217999302828) (lf 15033171975)))) (node (node (node (node (lf 1335431) (lf 109961363914776) (lf 1335431) (lf 1335431)) (lf 127005875298467) (lf 123709085556881) (lf 811091)) (node (node (lf 9961593105864873607174) (lf 12080144436) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833321) (lf 66526426865689) (lf 3440913)) (node (node (lf 30238650343447) (lf 117661166649416) (lf 30238650343447) (lf 30238650343447)) (lf 33539064504365) (lf 53332689952801) (lf 3227973)) (node (lf 18143888220177) (lf 98531217821735768159698950) (lf 132506789404901) (lf 3539315))) (node (node (node (lf 10000375941) (lf 10469531676) (lf 10000375941) (lf 10000375941)) (lf 8560081976655523119240) (lf 46734814781461) (lf 16712007896)) (node (node (lf 10805715081) (lf 109963377180726) (lf 10805715081) (lf 10805715081)) (lf 1482805) (lf 136904298930389) (lf 3326235)) (node (node (lf 1253401) (lf 15436734566) (lf 1253401) (lf 1253401)) (lf 34638576148511) (lf 59930162274341) (lf 3342667)) (node (lf 11208532131) (lf 119311039013061) (lf 136905372803273) (lf 3277185))) (node (node (node (lf 1122313) (lf 11274764328) (lf 1122313) (lf 1122313)) (lf 90673421238059478307602444) (lf 990910679573102740) (lf 211114286514272)) (node (node (lf 46730922074131) (lf 14227767354) (lf 46730922074131) (lf 46730922074131)) (lf 11437512784544503578662) (lf 1810525) (lf 3457321)) (node (node (lf 50031738707987) (lf 126458199326806) (lf 50031738707987) (lf 50031738707987)) (lf 581699) (lf 108203214782563847118798918) (lf 3539287)) (node (lf 55528894341157) (lf 5436448837) (lf 59930162339885) (lf 1597447))) (node (node (node (lf 6198790635083801870468) (lf 11543199788) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040468655) (lf 1777753) (lf 3482023)) (node (node (lf 117108525670547) (lf 14362894422) (lf 117108525670547) (lf 117108525670547)) (lf 2039989) (lf 14832804045) (lf 3506485)) (node (node (lf 4228128799) (lf 136355548954736) (lf 4228128799) (lf 4228128799)) (lf 117111747322053) (lf 57731273498665) (lf 3506533)) (node (lf 8412526037914533249156) (lf 663631) (lf 110620845065368920025317422) (lf 15435874311)))) (node (node (node (node (lf 873787397950718084) (lf 117657945423896) (lf 873787397950718084) (lf 873787397950718084)) (lf 57727112241189) (lf 8855378520966094717072) (lf 8523817079)) (node (node (lf 1302663) (lf 13893009460) (lf 1302663) (lf 1302663)) (lf 16174686377) (lf 66526426767385) (lf 3227927)) (node (node (lf 47832446984211) (lf 131954818023496) (lf 47832446984211) (lf 47832446984211)) (lf 1423171021246398492) (lf 1013431976714764448) (lf 3260743)) (node (lf 10625756950164884652048) (lf 8486466157489704943750) (lf 136905372803303) (lf 3449251))) (node (node (node (lf 13221666949) (lf 13892812828) (lf 13221666949) (lf 13221666949)) (lf 58827831877675) (lf 12544200349672429731908) (lf 15906611389)) (node (node (lf 14027071633) (lf 117659958689846) (lf 14027071633) (lf 14027071633)) (lf 1387137825643986964) (lf 136903762026649) (lf 3522845)) (node (node (lf 10330573015638421454868) (lf 16644694136) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 69823216672815) (lf 13134550210374361710628) (lf 3227987)) (node (lf 24741763391523) (lf 8560262138234951729288) (lf 9150634525732254580904) (lf 10469212167))) (node (node (node (lf 22541666164741) (lf 11274936360) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488437388) (lf 103367511432038939215151174) (lf 3219847)) (node (node (lf 15944596496389) (lf 15435874362) (lf 15944596496389) (lf 15944596496389)) (lf 12819292311) (lf 53332555767885) (lf 3244331)) (node (node (lf 10604470418) (lf 125359358771296) (lf 10604470418) (lf 10604470418)) (lf 1630403) (lf 131407277777063) (lf 3211615)) (node (lf 125905424130211) (lf 100344827939109294114897932) (lf 132507057823917) (lf 13422878792))) (node (node (node (lf 24740957888517) (lf 11543371820) (lf 24740957888517) (lf 24740957888517)) (lf 16040583343) (lf 48934106603545) (lf 3547567)) (node (node (lf 99516339626117) (lf 15302418532) (lf 99516339626117) (lf 99516339626117)) (lf 2039977) (lf 1826911) (lf 3424567)) (node (lf 6375596055) (lf 117111478853765) (lf 66527500754985) (lf 3457383)) (node (lf 30239321546787) (lf 1712335) (lf 1974385) (lf 16643981319))))) (node (node (node (node (node (lf 548869) (lf 92369177608216) (lf 548869) (lf 548869)) (lf 30239724199971) (lf 62128917192777) (lf 1085498367919587504)) (node (node (lf 112711552966797) (lf 125355869110316) (lf 112711552966797) (lf 112711552966797)) (lf 62125695672337) (lf 48934106505241) (lf 3195149)) (node (node (lf 7822122132367603810436) (lf 16643981379) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33539064422427) (lf 69825364418591) (lf 3391803)) (node (lf 14966579355) (lf 7822338331541218279556) (lf 66527500738633) (lf 3285391))) (node (node (node (lf 4630585349) (lf 136349643374616) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331929636) (lf 6107619411) (lf 8523800663)) (node (node (lf 1140957193) (lf 126455917625396) (lf 1140957193) (lf 1140957193)) (lf 3557187619) (lf 123709622509769) (lf 3408153)) (node (node (lf 118208171548823) (lf 14362001487) (lf 118208171548823) (lf 118208171548823)) (lf 1548461) (lf 7181475939) (lf 3490121)) (node (lf 123705863905425) (lf 99135164195684672269221896) (lf 128108608430249) (lf 3219847))) (node (node (node (lf 188423) (lf 126454307012636) (lf 188423) (lf 188423)) (lf 1417261) (lf 119311307415701) (lf 8523817073)) (node (node (lf 82814444134824463330082835) (lf 136351656640566) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103915996881045) (lf 9150593986187843240088) (lf 3211559)) (node (node (lf 14563877013) (lf 125358553464916) (lf 14563877013) (lf 14563877013)) (lf 1564861) (lf 129757943210148) (lf 3490133)) (node (lf 29140078370853) (lf 876621) (lf 13355938164705535475754) (lf 11543830572))) (node (node (node (lf 40134926016521) (lf 125355600674856) (lf 40134926016521) (lf 40134926016521)) (lf 3154468903) (lf 122610110881943) (lf 3318163)) (node (node (lf 46732801155093) (lf 13423370312) (lf 46732801155093) (lf 46732801155093)) (lf 1499305) (lf 12839366271999406604316) (lf 3522861)) (node (node (lf 85837127663781805736280084) (lf 126459138850916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 55530236715013) (lf 127558852591782) (lf 3408225)) (node (lf 125905424130181) (lf 15906480325) (lf 15906676909) (lf 14228185172)))) (node (node (node (node (lf 1335429) (lf 10201022488) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 123709085556937) (lf 974947)) (node (node (lf 253969) (lf 11543756844) (lf 253969) (lf 253969)) (lf 11879702697) (lf 53332287332377) (lf 3260687)) (node (node (lf 1237015) (lf 13422420040) (lf 1237015) (lf 1237015)) (lf 11584825526706189451290) (lf 122609909481630) (lf 3350935)) (node (lf 1318945) (lf 56630687899719) (lf 66528037642281) (lf 3482023))) (node (node (node (lf 10000343173) (lf 98966515908636) (lf 10000343173) (lf 10000343173)) (lf 11879653543) (lf 48933972369477) (lf 2039929)) (node (node (lf 3288604689) (lf 12214288438) (lf 3288604689) (lf 3288604689)) (lf 3691405331) (lf 119311441666201) (lf 3195163)) (node (node (lf 6715326495144419672198) (lf 15301640271) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12684992669) (lf 1876069) (lf 3244363)) (node (lf 2617548835) (lf 99135754527527676485861384) (lf 136904835899593) (lf 3441023))) (node (node (node (lf 1237127) (lf 94569274638376) (lf 1237127) (lf 1237127)) (lf 90671650296583557193433100) (lf 120960776315028) (lf 211114689233008)) (node (node (lf 1220629) (lf 13422362682) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 6376087579) (lf 3326247)) (node (node (lf 32437539397651) (lf 14228111444) (lf 32437539397651) (lf 32437539397651)) (lf 104466222547104) (lf 1892455) (lf 3424599)) (node (lf 55528894308389) (lf 1679555) (lf 62129722662989) (lf 12214919222))) (node (node (node (lf 110511187370117) (lf 11275321384) (lf 110511187370117) (lf 110511187370117)) (lf 7449600047) (lf 122060287959190) (lf 3416479)) (node (node (lf 46732801122309) (lf 14227767363) (lf 46732801122309) (lf 46732801122309)) (lf 16711606425) (lf 15101305037) (lf 3391797)) (node (node (lf 8117414155484147122316) (lf 131956831289446) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 55531042021381) (lf 62129454243941) (lf 3391845)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 1957999) (lf 15033491552)))) (node (node (node (node (lf 1335443) (lf 10201194520) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 132506252353737) (lf 811059)) (node (node (lf 1187975) (lf 13087703092) (lf 1187975) (lf 1187975)) (lf 11879686289) (lf 66526963769417) (lf 3490065)) (node (node (lf 47830836387863) (lf 123158724870216) (lf 47830836387863) (lf 47830836387863)) (lf 33539064504349) (lf 53332555735073) (lf 3342661)) (node (lf 53328528777241) (lf 127008023060679) (lf 136904835916005) (lf 3252619))) (node (node (node (lf 11074117765) (lf 13087506460) (lf 11074117765) (lf 11074117765)) (lf 1400875) (lf 51133264076869) (lf 1941725)) (node (node (lf 11879456905) (lf 12214460470) (lf 11879456905) (lf 11879456905)) (lf 11363464594523139899412) (lf 123709622493337) (lf 3391773)) (node (node (lf 13745439023113) (lf 16107044943) (lf 13745439023113) (lf 13745439023113)) (lf 69823216705591) (lf 13134568226422340206660) (lf 3539277)) (node (lf 11476967587) (lf 8560262142083443769540) (lf 136905372803241) (lf 3342721))) (node (node (node (lf 13745036271621) (lf 11274838056) (lf 13745036271621) (lf 13745036271621)) (lf 8707709976289488486564) (lf 1761367) (lf 3162371)) (node (node (lf 29139004465171) (lf 14362001466) (lf 29139004465171) (lf 29139004465171)) (lf 11437512784544503578646) (lf 53332555817045) (lf 3506473)) (node (node (lf 10404224882845128286226) (lf 131955757547606) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 680003) (lf 108203214782563847118798886) (lf 3359067)) (node (lf 55528357404677) (lf 7315529805) (lf 13429734148749317144652) (lf 1105987))) (node (node (node (lf 7379454317793767399558) (lf 11543273516) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 16040452267) (lf 53332287348821) (lf 3490053)) (node (node (lf 117110136283283) (lf 15033172035) (lf 117110136283283) (lf 117110136283283)) (lf 12148088985) (lf 14832803997) (lf 3522869)) (node (node (lf 2080595991) (lf 16107159664) (lf 2080595991) (lf 2080595991)) (lf 125907840344261) (lf 66528037642343) (lf 3539301)) (node (lf 8412526040113556504708) (lf 647239) (lf 132507192058031) (lf 15436144742)))) (node (node (node (node (lf 1089541) (lf 123155503644696) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 8855446076609906966672) (lf 8121147495)) (node (node (lf 1433735) (lf 116560312827956) (lf 1433735) (lf 1433735)) (lf 16174686353) (lf 123709622509781) (lf 3277079)) (node (node (lf 47832447049751) (lf 136352864600136) (lf 47832447049751) (lf 47832447049751)) (lf 12685058221) (lf 1013431976714698912) (lf 3342663)) (node (lf 15100813471) (lf 1646665) (lf 132506789404873) (lf 3473785))) (node (node (node (lf 13221798021) (lf 116558702215196) (lf 13221798021) (lf 13221798021)) (lf 10994736874783114616866) (lf 12544200349672429731860) (lf 15839494332)) (node (node (lf 7674638256168252833928) (lf 123157516910646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11363464594523139899412) (lf 136904298930377) (lf 3440927)) (node (node (lf 10330573011789929414664) (lf 1032271) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 69823216672799) (lf 13134568224772871192612) (lf 3375445)) (node (lf 29139809902627) (lf 8560262142083443769480) (lf 9150666052579047833768) (lf 10470088732))) (node (node (node (lf 40133852209157) (lf 13892911144) (lf 40133852209157) (lf 40133852209157)) (lf 1433647) (lf 103367511432038939215151126) (lf 3227907)) (node (node (lf 29139004497941) (lf 16107044922) (lf 29139004497941) (lf 29139004497941)) (lf 104465886920854) (lf 53332555767837) (lf 3260715)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 131407143297191) (lf 3244383)) (node (lf 125905692565667) (lf 14027432133) (lf 16175177933) (lf 647175))) (node (node (node (lf 42333143932933) (lf 13892943916) (lf 42333143932933) (lf 42333143932933)) (lf 1450033) (lf 53332287348809) (lf 3383707)) (node (node (lf 117108525670533) (lf 15435874371) (lf 117108525670533) (lf 117108525670533)) (lf 2039961) (lf 69825498701915) (lf 3473719)) (node (lf 6375858207) (lf 125907571875973) (lf 57731273269289) (lf 3539303)) (node (lf 56627600613411) (lf 1695943) (lf 62129856946225) (lf 16644104312))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3e3c786e4849f26343b7415b851e028a049c7a90edd001e16680ab0152015c049808f004a008c01080070006000418d82c10dda1bc433f86710df21ae4371816904aa093c26683db0b860f2c1e487310cba198c34d86b30242048c0ad862d08b11a86323880288b30aac18482d4859f1d0c26f89fc859b0b3c22c82cc8ccf199c3504449877e0ef41ef838a859b016402b880700b6216c0478091041a0b3408780ab004a008c013802100aa007c36d884f05e621445148867057a1bcc33a8773089215b429e852510d2167c2d1886b144221b2224ca0313ee219450084c1029228cc4308a27082e0f042248522946721642168a270bc70a6420b83c10c1a178c1c54a318bc228be4cd863e945b0c5c42a4a2980b2015c02d885b100e0bfc4368a290b56289a514c05900ae201c02d885b0f86217c42c810f014a015400f8a2910c212ec1bd83c10a9215140ef85e90bba007420f80f1145706a40a44a29811e024402b8059041a009c011805b10b6201c1798851004a0b3417f886d057a1bd433c87471422219450e8a27944221aa512c47b144710842204a218c8e21ba50ec5dd05321e72509c86d13ef192443746db8db614ea3cec4170c19116602a8021004e008c012805700b6016405581fb011e024410682cd059e11643ce82fb102a202414989f710420af437986f50cea19e43b9874714260bf44138a151036286402b88191026016c40a8055143a207c25984170782287e1ba83d0943b015c50dc64910512856508881f142a28664128a178c8e20a250ac4170bc21832509c56d0b4e14f429288229423137c2468444941f078c3d94a0b8f4e1aba3cec2fb13f5116622c86db86360adc12783078de21e7437142cf859e0c1c507805900ae201c0488a0b011e083416680250046009c002800105e6214415e86f30cea1dcc29e853f0b8608fc36d865d0d8e083c2b88a02941f024402c82cf060e023c02b820d059a0bec02b809100b2282c0128023004e001400082f110160af437986750ee614f429f85c3047e0bf436d88270cba15c4363820e941b0a4c14e888a9417001400085250a4e083c11f88f10d8d27f633886b902d11396337879b0c610c1e167808f0122015c02c820d059a02a40128023004213944fe884f10ce0af437886710d720c1c503c4d50bce2816193863e860f05a4183885493fb015c16781fb00b6015417d88151012208414989f783c616cc11a49f586f61522478c7a70db51ece2f3854689cb0b3c11b805900b6029400f84e510b6213c433885103d2057c19585e704b6022c3d5c3770a951d66220864f93321e6a29dc2f310a10b3e02b82cf06360c64407805913fd139602c805708b30bec4fe43c98122001436d83c913ed0f16478801c85a3105c1df42cf811e024402b8059041a0b3c16680010006281c09183c505a202ac054805b012600940118027004201540038005140a0adc4fa86ed0de21bcc37a872b0e5a1ccc33f86710cea19e432c865d0cce1e443d586b90dc61dcc3a387590f061ecc36386e102d2095410783c90b861164292853b0a7a186c2a8857108b6191432744598a9e115c22c84e5102a206c41088130f762064403837b0b660e741de84b30972207c413864d0bad13962eb84e50c9a282617d8a0385fe21b2466c37b0a8919463f389250145154e20b852288b3137c21084410c3611ec22c85530c8a194229dc5250ba215bc12a853b0dc61dc63ce87708dbf23343e9801c878f16cc2a243c5815602a402c80570122023c01280230042001400183c5078e280c18c815b04821acc3c386de9407280c15b86f10ce21ae4371816907b60952503c08f0122015c02c820d059a02ac0548093004a008c01080070d36197439689f5140b015c02c8a0393fa27fe17989fe940306a443249ff85f621424fec80713f70bc440549f9853a182a1e4c3c902a209024fbc72d0d5e024c04780070006056c11e83ca93eb0c6c15b86f10ce21ae4371816904aa0f6c26685c307950836002800300020484106869f0f0e1b2a4f9c5970c6927c62f289ef8a9627b61f2863e93d70b644f4c9ad0da1279e37c87ad0d49279604a83cb0d161e9c39649e38b5218d24f0c45307ce18fa4efc4b513bb13ac22749db87d60f42381c67d0e0527663d687aa8f5f046448a46fd8f5e1e7437e49d787020f423a7c7af0f3a1d3a4eac5d9070215124e9c5e507a11bde33e86f693a304fc4e7c6ef139b1ea435349cb936e1bd24e4c0f1089d271e3c8861a938b025403686890f4a1a024e1c62b0aae185c16c49c18e3e1a4e04a866b0d2506360a5818c937f071c15c49bd83aa0ae24ddc6f70c6219f43d149b9839e0ae24dbc6790e8d091615282ba836f097412c81b7048926d64d68798936718ac29281cb040a14e42ab89b18eda26be3d68778935b1eb437c49ab801a005c0f949a982d2059c03e814f029a269e00480950cb61e9c34549a58012268e330865e93431bcc4cfc78f0ee5267615182ba933713d41e849998f521d024cbc4ef07a1265606782c893270da44c8c0090796197c3cb872e931f19c4378498d8f521e6a4c5c79b13131ea43774987864a06941a749858c5a04642418460930713e41e845f3841617cc2ab4981928612044a2497f88ea120424b8915128625f61bd844a92f725ec4b3857712d125ee2c0857112dd) (q (ReplayFast.packedGroup 6 0x24344a083d10afa18c4246849112ca29bc490425b86ee15120b7c08702de096c0a58237061d29b6486894107a229b406780ed01ce2134414898314ef0ca40d0863f14eb0fbc0b84a6d91c624344a083d114d211ec31082a514da177c2f285eb12ee25b4447858103aa26ec15f4a6d91c624344a083d114d20a945364a73853a1832538c5b90c1929be4cb81a9098228fa536c42108f6188415d86ed0dde1bd433f866f0cf21e443cd87470c3618c451285310ada0d7c535c54512d929a64a0890d06260c5c18a884d111e260c533c5eb0c7d1b2e48689410d960f42532c3810a951cc60e4822c8cc70f2c331873094c70aac08881150c46002432d865d0d160254530c20106660b5252fc2050ab129761ba84a10895296e3b486aa896312c44f94a59862a295e15289be94ab164420383ac94a717944a0890d0c7e29441f289650a8a19342ca897693a70c8c4e98a51932e18fa527c3970b32159a526c62b040a0b52525c6231493125c3184a478ada14dc2a0852503aa073c44485a5109d29164c582ba9483011c02482d8946b15d41028226943f08142bf8228941f02441f283d093af262c15c498781ce0b020fcc7ad0e9507c60f8800f03f102ee0c180bb014520f64eb844a8e57079c1c28548811f20dc41e872b130e210c04788390b1a2124507841307a1283e395808f1072161c422858d1092164c415856d053a1764306408f8e56261c421856d107a20dc42686471092023c42285d9141e1512047c417106e20f42b6858910560a74047860c942f191c4264a0f86ee0f42501c83d106e0f424c3c64910991b2e4cd86ca8e571cac30e884c8e5720f441b863108ea21343248647108621243958839130e201424a883f09d6287c22549878e5620e420b8475107a20dc0d489970a4500d601a8039029211a41dc472b88ea20f441b8491093a20fc40284eb0352112c29183df07a11b2e1ba844a85230a7c14880a28d77106c29046598cb21cac1e5420d8c3610cc29b41218a4a14e2056c7a70cb5024631f808f8bbe0f4202cc3ab015a0e9202bc0e709260aec30c84408043268415c40079156073c4b540058c520cdc16b40018002016402b820d05e6201a000c6bb041a01644288057100e016c42d885f10b2001c08780a9014a024404780250046009c0108055000a000c00081211056068419482e9148221544298861054a188c51486ed0de61bd433f86750cf21be438287730e8e289409188630d3e12bc33186cb14060c54427898706620b541078a2110ce179c4c1863e940701641068855000e0c3419b886e930f0ca43e1885f130e2194326834f053221aa4c3c4f3130e1474146850b0145048609088548d77016402b820d1406201a106c2f100ae0bec0108023004a02a4003880b041a0ca440781211009083602b82fb003e01540138023004a016c02c82fd104e202c40a8091011e291435d856d0b72169c2d988251046208430f852514421db43b9867f0cea1de43798a29041a28d235dc80f062a202450b842d054a0c5440482e7057a203437786f30dea188c33786750cf21e6c3b98747144a207450788210d7611d4222863109aa160451b8824948b0bec02b8023004a001c405880f054a0afc376867f0e0a0b9c4068829066e0c32521c39708e528f639683ca8d77204c410844914420e5c411469d8cf21aea335c8af062a21ca29dc8d90c92238a266c6f7057d0596335873482430a9418b8165056e263c35c400780b2015c34e88070a76016402b869d100e001c415805b10b6043c02a8a3d10da06845208861099a1d1c33c86f50241290625d80f9029128f602c80570d3a0bfc40346af8b6a18d222ac4f706f6115234ec2f105f6015c51e880b000e20140a581210dea19e43a384cd10361a7440c88130d5d28fe20785228d5f13b40d283290c7e05b41f783d08d3b286c40f41578c92253a090c00700ae023c01280230006000451482bd02420a9434e81570cc21ac2268c4170982148a266c00700ae023c01180270006000451281230d361974357815909a213342214a3d80ae0bec51dc2fd104d28b64e58440944f03e450ec4f7089d0b364e582be800f016402b82cd100e0bcc003805900ae0b34403805b10b60094011802710a20bfc4368a270b56167c433886914421dcc33a86f314520ba442942cf8a7a1dcc33a86f30581001e02c8057059a201c1798059059a217c42c8851144e0b3c003884f0bc2178e1938a2e859f0084013802300b202a41668057100e280c42888610bc628b416745e3944e0b3402c885100ae201c02d885b10b2015400f88650982001c4278a1d0bc5289e166805900ae201c5138a0294730cac51bc5e10c7d28c625c86348e3b1e1c38e4a158cea1e7a4fdc39708e116ee2ec8546859b0b3402d8057004a009c17d881513f615b42dc85a70b6616ec4128823104228dc41349fb80ae0bec51c8293004e008c012805b13f6205417e82e7104e203451486f50cf21d1c50a8a179036285c41283271032204c5184a3980ae0bec4fd8007101128de30f852514421db433f8779146b155c2f8882894671bdc15e4a2985460af2510c5250ae214f2500c35b06ba0ef24fec2bd13ef268429e498d854a23623a1c2a305a91b9633c86f48db71dcc3c787448d7b19d4379445987fa0ffc1df42cf859e28421e4c67d0d79) (ReplayFast.packedGroup 6 0x24344a083d1038625b42f280bb0c7e29444c183e512ca21342a2854b0ada07944378a9b0f4219e435582e305e620a2171c0e11521070e05d81c30b0e162c4bc82f910dd070e0e186b912f10836542866f0f3618c430786110a7a1b6c22041c38386232417080ba8387070c437849106c602ec486894107a2188c318879b0cde1d043b782e3041a25dc17b888f039617442a042f7865617ac17b420d86c612440e1862305c618c43cd866f0e8221bc05d890d12820f442ef820d0396223c19582f7859218fc06784d508890b8e24886230c621e6c337876f06c602ec486894107a20f4c4858801127e06ec171420d8922188c318879b0cde1dbc1b185410b9224344a0893f1002242c1e883d301b221344c18a5f0175070e2488363017624344a083d107a6242c400893f038606ec106879b0cde1dbc171c0d90a8221342e48a78841b124432f41c389220d8c05d890d12820f441e988e31216200449f82e305ee232441482ab0c4618c43cc879b0cfe19bc3c8820d05920cb4195884d111e03840e1420d8ede1d0405d80cf05861104222861509aa0834330c5c90c7d070e3cc879b0cfe19bc3c887410ede0364220844503ae070c30886150c32108c2128a9d0419197e1718a9e81b31dbc3a08a850a7a03ac06c86150a4e14a4004843d0cbe136c330872f8e5e0f2a550ca9708792a7e46486230c612a762e68990953718c43118a9985c2232254bc4d50c7d2a163a0876f0ce129e64c18a5f865a18fa4e6c9cd0e811d2e04986d28e8f149429b46b985ea02ea28cc12908e102ee05d8979115a24344a083d10a3217242ef85e50bd62a144bb896d111e1bb437786f30dea075433f866f0cea19e43a586a70ee61d1c3bc89210d7218d423a84ad097e1314175895b12ca20a446484210c5a039c08c843f08be144e289813c8d7315b42d186b90a711de61b185830a8105be447816f10991d9e07686f189be166a35cc52512e519c629e86150881166e2458a8e8a33238c486894107a222b405d897914d229e44b682a51502213407682bb0dda1bbc37a867f0cde1da43bc86a70e8e0bfc414851909aa13bc4b2848f032e111421f813d06c6184430a8421021e24844ad84ad0c6a27ec23882fd05d615b44b9838d10de297c4644519817625e4471890d12820f444568a6914f225b4540884d01da0a9415d86f50ed21d1c17f88290de619d43b986f10ce21ae4377866f0ece1a9c502863f05fa0d2c437859b12ca137c24781971522111421f8169027a24841af842100f2043c1f8895b080a12b423784fd0a31166e447859b0a4628fc31a8413124225dc1b18a958ba2291a2cdc633097e166c4904a9386c6288a547c363088929e6486894114f22a36540884c94f322b447182a514f20ae437a86790e8e1bbc33786d3017625e44a0890d01da2a3c4b2899715122814490888f0b3615b42d485970b6225dc4b9886f050a2a32547c6f50cf21d1c377866f0d4e137c54785af0b622484437848b15220bfc4144a91832e15da547c6350a8a11d41af8444951b08b41138069040a20a417788c88b3718d42cd847509521104210895a951312fc543c5af0c6929e605d8979115a24344a083d10376151c2a585b107ca21bc0e38a788f57124c2bbc069028502ee456890d12820f4447180bb130615dc1948a870f3619bc3778a85151a06ec54487ab12d92a3615282b9057a0c5406780e7111e20a40438a8b834205c2544c1bb03aa073c447886f010e0a4c12e4a8591c60a944868941150a0f42543c90d128202444bb88e3054a0f44534863f0b9217942f5896d111e16040ea82b90de619d43b985390c1e18c43268a6f892a25945378828950716cc2a345779242124448689410176260c45688e3054a0f442bb8329012225dc2c686310f3619bc3778a83150b17942f58a6912da26f44474a83817624344a08a81930629ae194863e8b370d7c1b18a6a865f166c2a3416f865e05ba53dc0e70881294e197863e8aef183c490890d1282260c194809112ee163431f88e3054a24344a083d10b9217942f58a6912da223c1b181d5004214da05dc8ad11c60a94486894107a2213418b80ed05761bbc37a866f0cf21b4c3cd87470aee25cc05d8921092229b431886110c461104464835f06c625b42f28a530a9615140dd85950b3625dc4378327111e0a14116806905d220a2536c90d12820f442b685870b1a164c4b6897710de1794093c54507be29ca05dca6d12b624344a083d1072e02ec41484af13f611ac0938a6f0a1902ee471831701da0a94536895b05761bd433c87470de619d43b986ef0cde1e6c3538495017615b42cc859f0b4e18c44b6897710de183c30881cf087e14e426a85c90ba229e631f8327111d02ee24a8397121a25041e885670ac209ec2fc85df0822183405d83b70776129c02a8965032e050a05dc94110060d7c1f28a1112ca129c51f80bb0a3515de45688e3109a0c5c07682a505761bbc337879b121a25041e8861f14fe248453c8829092a18c42b685770ae225dc4b685df04b529e64568a6d12b6238c426831701da0a9415d86ef0cde1e6c53f89210dea19e43a3890d12820f4453c886f095e01cc53d89650c9a28444bb835f082216e41e04a7f8c3e124453ec57b0c6129ee486894114dd29e630f88ad109a238c18b80ed054a0aec377866f0f36))) (q (q (ReplayFast.packedGroup 6 0x20a40508941121a02ec4a7899b07a20c8c51783e70896114c23a84b50966033c4bc892105e221bc0c580690f46050c150c67d0d59024604882a110dd0ade3458094812302444bc8185105202844a0890d0176253c4cd83d111c6111c2f283e712da112c22984750972033c490806905ea22b453482b6888f061441480a10176253c486894107a2238c51785e306ea0e04490896d093219e4223890d1282061433788288bc724344a080bb129e28bc0488979030a20a4050899b11c6112c22984750972248403485e28cf301a41898447056f0a940e782b70ceb273c0a145e3819e0c4c1618143115a1aac15286e505750a8633c80919282243405d894f13360a84048867e8543111c0c288291282243405d894f07a20a841ba83e7124229b42f1866f81be2a32150c2a112da250448680bb129e266c1e88453019e178c2b685890b02161c43789771242177c2088a728bc70614414849b11c60a94486894107a229a415d86ef0cde1a9c3cd80bb129e266c318864d0c4618844bb88c912b6177c5408a5d109a248454882e710dd0a860c288290936250448680bb129e266c1e888e30bca0e042a28a2f08a6152c2b6831303760b1c45682a5048a193430f89770b2a25ca0c2c941121a02ec4a7899b07a2238c36589210df222b453482ff12f229b40c28965092e178c4b683810541178e486894107a202ec4a785e3111e1b2c49082ff12f2266c0c28965092e29b447186f9115a29a415281d50ce91ade29285548543112c22980cf0d6e0a822f1c5eb0bc519d615c86f30cea1dcc122860f0c4214f44ad835f094a112a0c2c1a903091be64a0890d0176253c4cd83d101f6114c1f38323145d1b2e05d894f09761b2a35bc2a514890a8625282a0848b275c31840a1814221bc122867985fa25e2122c0bb129e24344a083d10d6e0f9c5178245088f0c8c4564245921a25041e880bb129e1adc1c0896d06ea24842c383e7145e0c4c050886f1336238c122844f08ea111c414816f0cde1e6c318862305ce23220b7c2a50dde1c1c15d82b901be06ec0ea816e888f028417d886e848b0e044b683751242161c486894107ce28bc1ef818f1336111c12285230dde259433786790f3620a452582ed11911ade050886f1282243405d894f13360f44471844b08a6051c23a80cf105219e44b284b3093e24844ad86210d6e0bc445682a514d21ae64dd82ba848b033c18982c3048a22b235bc90d12820f442b6858d0b0e25dc4b685df0a8919e64a0890d0d6d02864a0890d0176253c4cd83d111c6028446482e910520b8417588ad12f20a9453486790896114c06782bb0dde19bc3cd818b12ca1ade0cb884d1502177c33fc64d12ed062e23a84b3093e24844ad8593031519e647182a5031e250448680bb129e266c1e8837507ce0e044908a8112da164c24e884d039e065c06f82bd12ca1bbc0ae866f093e1e6c150c95b0317188431840a18432063c4a0890d0176253c4cd83d111c60b2c0508829030a25940a3837507ce0e044908a2f12da162c191832705fe22b444789791496262c52c41478896051c2294185896e0572050c18f1282243405d894f13360f4409a80a10c722a04426819712ca0c8c18184b502bb148c1ef844a8143063c4a0890d0176253c4cd83d1145e274c04883ef0bd60f9c22584530316213407a816d02ba026405081850541062e0c78941032e259424f851f0a1e0264050818b05430a841a7465f830e057232ec5a30c690c2650a86d4844b19d436a41c3812a1ce43d2868882ab26d431840d98f3218c205dc0bb01b20bc443740d98176197c4b6865d064624344a083d107a6238c4858801127e036416480cf05ea0b841798979119220a431184950c621e643d0867f0cf21be435581c302aa072c0e8888f0bd608940e0884d060a065c5288964860b050c09e806314c508962f58a80838702ec32f896d0cba0c8c06c82f512f20bcc414849505c2232431186310f4219e4355879b0cde1d0435b87990cfe1be436182c9019e24344a083d111c6242c400893f03862594112876f1099089624a81971422050c1b782250609070e4a0890d0611036605d865f12da1974191890d12820f441e988e31216200449f81bb03860bd417082f312f223244148623092a18c43cc879b0f4219fc33786790d861be435b87410d561dbc42680d906de0c144b28309932e1ae4528430581c2125431182ab032e137c0a1813d087e087c0558a630c2a0b540d983050612059a3b7c941121a260c54086b9812217ac4bb8285111d19762c4876e838706ec32f896d017624344a083d107a6238c0aac1c3045a089c35c89791216200449f82e105e6232441482ab0c4608040fe806300ba125431887990cfe1a6437c879114c60b5c19a80950d16197432d872d0012035421280c702aa186c29383ca93a70f8c1f0863e8c9f188421086310c9e10fa0e1c0bb03861dbe17a897883871b5433a879f0da619bc3b780bb0646070c490890d12820f444e985c90a72183c318848d14dd274e36a86750f3e02ec4a0890d14a225942468a9a8cbf02ec0e18921121a25041e885e506ee15142a5856d0b5e16642d581bb03d225e44b98977111e187c142865f044e1b5433a879f0c6212344e989648cbf081454c42f987d2152a0e1c0bb0646070a17bc5950a8d070e35c89790922) (ReplayFast.packedGroup 6 0x102434447e7839608b23f2c62905a91f664ae858910c91f5e488849712591f563be84890ec51efe3c0849b0ef91eb6151879505761ea64c486fa8f4f1e9c40f849d122d1e9e24d8497102902fe0388419017d0a9e15382a913491e961f583e708a51e5e41581cf10891e5615182d68f2700641e2478f86b6114a016c4af00591e363168aa6803b1fec00e47818fde1e023bec7bb0ef91dae3ff876a8ed31f3c3b447658f961d921e2c7e707891d8e3f587628eaf1fdc3ab47538f7e1d4a39ec7f30e791cde40187368e671f0c39947278f8e1c9a392c7dd0e490f463f283d08e371f8c38d470f80861c3a1aec05306b90d463eb8350873b0ffc1ce439987fe0e621cdc3ff07350e561fb839487270fdc1c9439187ee0e421cac35507290e4e1aa839287230d541c843d18fb20f4200dc01b07a1004600883d0803300641e8401d920a00723c0c8f900391df6409801c8ed7242400e4769916600723b2c89700391d8e47a801c8eaf240400e4753906e007239ec8fd00391cde486801c8e67216400e472790f20072392c8e700391c6e476801c8e1f1f5400e435d86ba00721a8c35100390f3e1e7801c86b70d6c00e46698e1e19a235ac70f0d690f2e3b283ca812b1d9404a40098eca0022388c7650ec514b63cb852c88571e5c21546c98f2e1b22374c7970e351b9e3d38a3c8cb71e9c32d46878f4e1a1a33dc7a50cf500ae388802a8db31c4436c46c58e221b9a348c7a90d211a363d4868c8ccb1ea433246898ed21a22336c7690cd91b0e3b487528d7f1da439346738f1e19ca34cc78f0f191a5e3c7877c8d2b1e3c39245c78f5a171a269c7ad09a509c63d6827083671eb40d940c78f5a031a30dc7950c351a463c9861a8b8f1e042e3452d8ed614b2269c75709a510ae39e842a87bb1cdc1ee43cb8e660f2a138c6e904e106ce36181b28d1b1b140d941818d7e0602063c699018d02c634a80b08d131a5c05840958d22025233dc689012919de3468094805719ec01546738ce600aa336c67700551996336802a8013199400446698cd200223c8c319135118863b98790806b011c310402d805a00d2396c3fb0e590b8e24582e28c9f11ec3274a0186b6283a224ca01089126ce2ba89b2938b01144e2497f891a25fa553c47d154d0576274815c94ef13e453b45f38c5617ca4c1c1a909a104862b88120800b0aac002421180920842107c049041d10ae1ab842a8a5b0d6429645f587f617d2284c3f90a110dce1a9837286e30d4c1b8406d808a01b2035c04500d50e5602583948727012c1c9439180960e42205c3f5081510361fa840c824b011c0924123808e048a1c3c35b070d01d6026807480ef013403b441d87fa107220fc3fd083d04c602781308267013c099412f809e04ba10bc051042d26064c189808a1b1004286438986b60e222fcc4030bf1143e200850e873b0d741ce439986ba0e622fdc4030bf50e6e1ae839a955717c4554c5250aad2a9e210811908bd2a9634f868f8d1e02523c4c123015b0024056869a8d471a8c38787889547046446b465b8cb6002254fc36307552a761028228953716242c789689533043c238470b8f3e267c2a046cf8e221c2a0b2c3cb02ca1b3a382c7ad0e092a4630b8538951b14e430b82bc938f164c31849a38f5a271a358c1590012268c358472d879617d439687a70f090a5e14b82ba950b0fac1f68258950304a4236473591a61cd253cc3e107d61822537c1cf12d129b62ee854c94d3161c3184a63886a10f2360c6c10129297e248848d122d1b0634487a50d8129462f78606868b026c04c8344949710041fe85208f0f07ec1028a4f11111a3e3c3868e948b123424a881e945f073c4434a15854629324c1c48d08f625423c8c79113050e2e1ad838a93b70cc41a749d78546188c2c481cf048926d615e828d044d10d630a84350a79266e210843e932f100c1ff85689307276c306434387ca0f841db434186860d04051483d83aa071c4334801854626fa14dc29b0b2615ec434479186b60d741db429b90b615f448d415b8536056a3b9c40307fa182a3b7c42108c11d1e2d585448e83184c30886ca8e6b1f4c051471589fa11ba383c1e70a8d1be6248820c8caf1e9432b80088ddf1e5c38a46e5823204fa36ac5990ac11a0e3cb86828d970aec4e5843e8d7b0fb404546b98e6a0f2a356c48f01ce19fa355c1cf0b0a08b2345c5250aea28d43a585388cff050c4e782ba8cfb0a8c16c4679862e0aea337c33105bd188608a8111134d178e0e78a2889cb0d8c3a34447857a0a5e30c843e851b1af436a418b823218b416b4185871e15620b7c297051a028a050c499152102464a0890d0176253c4cd83d111c602444b280a112da17941c0883d0a8a152c517845308ea12d424f856d03760c4c163897912b622b431082a5048902860488965030a20a44a0890d0176253c4cd83d111c602844568a690316111c22789df08ea12cc24f89791242256c536862109ca05ba223c90d128202ec4a7818b145e02444b2899b07a2033c223834b02b9111e05088ad11c624344a083d114d20a9404889650176253c23a84b50966127c4bc892112b629b431086b88317238c486894107a202844568a69054a02444b280bb129e266c2ef85eb07ce25dc447844b03aa11d425a849f12f2256c2c08621048902860488965030a)) (q (ReplayFast.packedGroup 6 0x2ec423a84a9097e235c467811900d204fa5d8c523147e104c46788df050a2b420aec8d3096a13ac5e289a917620d2c0ae4add8b160d8c56e4bcd81ce1eb25e5c6db08792f261468ad0978f234c5e04bc591a6112c1f389a897871ddc36c8ad095bb2b74342c0e70d09060e0c1850e9763234c5d84bc189de26a25dfc5af0a891b7e07b81030dbd2ef65d689c097772eb431f4bb98f460a840504bad91a62eb25dbc19702792ed62ec8a010a892ece4698bab176326a4277863e975f234c4d44bab91a62eaa5d6c4f513512eae2f289a88b7716b42dd4ba993960aea5d3c4a308d52e963088421084a156432d871907212e8e1b1858b0b361b6c2a04ba183b20af25c5c18b17161e325cfc6350b3a16d41cd40579312266402b4685839e1a1430b8615145a0af25cec1cf054626d2342c1cf0d092e6e34b86fe9733112c227803d07112e5e27484130a452de602e80dd028519e606f8678822f17345bc4113822e044c4d34b9583960a142e8868a855b0ab4157865a972726fc0e386f3044a287a13dc5670ac209ec10b4b91895218d24e6c441139a04fa5c7c61508791ae620b84bf0a451ad618680c306160c342e181590d6a1ae25c6c62b092610841c7811911ce0b625c5c6c30e012e264178b87864a21c25c2c12b13f5288e23e8a22970711f44cd4b81829a06440b34af9872e2be25bfc8990b46229a597c151165d2dce4958b7296fb245c1cb895096f710942204b798a4e2bfa3c2c7850be909b61368265044d276e13f89da96ef149c29b4a618556298219ac2ab022a0cd2294c72f0a5226925bac09313320dbc0e8867084d30c34134823e86230cdc1884b738fda23dc4f24b71832604540a04b6f893a244a18fc321063e20b25b6c17706192dae002888e96d329043e64b3d8a522cf25b3c5990a8d2d965898b3113c92d8e191863f0bbe2c92398c05d0e612d860ac830c96bf06f40fe822696bb0b5447e82d696b70e442ac4b5980ba07441164335866a0b5a0e1c1c308152d5e2ef8665924a1992507c8190022283a5aac63f158f2d2c5634b538bbe2b025a8c28304592d3e031819502852d362f085eb16752d2e2ec85e5167724e400d801116752b1e4b489310bbe006c0088ac6969318fc0b883ef15812d1e57e85eb10e52d161528abc968721c42f58ac096830cfc19e82b6951b17242f388db039e2a3259fc313064e261c0e38874967b070429c4a0f9032283a273c5e70a95132e265843f0eb6139a59dc01900392ce6034822891632cb415588b08e1b14ac2ac400980121c323adc43f07b21102273c6630eb6139a59bc65b0d8d2cd6211815109b6132c26946d5872e1b52599c4cb0a112cc61ab835308812bbe2cc8aee8997108c265843e965f108c26b84ff09a51b062108425015b02b4092419d8d820672596c35706b2268a595c43513452c9642f8b24965311d422084450842218c25484df10c92c9e2ec8544964b004400d80190e652c8e2e585270a712c8621184d7087d2c7e49e85e512091d1e1bb8746963b0ddc2cc854496370ca441f466580221992342c53d0eee1dd437b89b7057a186453d408384aa0944041823d0cb21a1258cc2eb10e52c5e4c389cf0f5528be0e38a2e962b104c3064b13808e011409f4af995f211c2588c6970de52c3e45084a911452c3629285750a712c1e07084df160e0b8a585c3ab0a7a024c3914b098eee14f2583c6a71332166a582c5df13512c0e2ef8afc96031794560c89d15812bfe0e5853895fb22e400d801100321da257dc1f90d492be6096850d08d52bde24780e109be10fa57ac5970a8d2bb62b08aed0acd2bce0fd856695e30d7c29e4aef872e293c2b08aed84f617e2575c3630a792ba608c862d05561bb437a89ad03f2296c0c582d908c204fc19a8333040a01a40318ae78cee1ba41c94ae58c5608142ba8ae48a270464210848f0dda1bd40fc8a5b136e144a572c5250ab1295607382bd0de608940348a1f01ce0af437a86f314b61afc112848f15a601a42c887ab045229540c9820110f1144e3c68513087d2b8e2568a8695c3162c1b1867095bf16a430349a9802226a256ec475092618d42d188ce95b70c9c4e04ad9927a18fc56bc5df120928de1938a36920b00444824ad58f520af2556c93d15662ab2281c4ff0a062792569c0630336050a568c0690b2208b2567c23b0a5606ca566c05d0451031e2128111018d2b2e141807b04a91e4e492832715661e4a564c87f1116177c557c011155d2b1e00c873c958b109421f4ac3913a18fc2ef8ac1803600640088764957f22741938a05156617ac00d80190ec903f607e80f30ed5270646989c0957b039c15d4abb8ba21de255cc5a3156f12b431a49c19566270254fc58b153d2ad600486e1047d2ace31f85eb00212ac611e8990955f006400d8726955b18fc2f58904954f29344f48226947b0cdc31482ab000a23f416a4a0f803600643be49c18c7e17ac4d4c01b00321b7a486c06914a92426034849914a91e4e31f85eb0ccb006c3c941c981d601f41b280610392199247ec20111f9241600d80190ed5240611c89a691fb07f401a48f98be217444d948f5827e279c00248ed86ca1112473c7010d861182459c03504020a04115489783fa06f4114487987ee27041ca48598b2e15242a383e7070d20de11d830a9027167431a468980f6) (ReplayFast.packedGroup 6 0x172454b46f98012238442a8589039e1be440780df17f6235c31887a30f361bdc4cc809305820af4189831b177a186443a88d5151a2a5c21f48d78012238442a8589039e1be44078c0911b2057c15a8475093a125424488cf11aa235c2758bbd180a113c225852506fa237408280c913f5302600488e1180f192404846f990aa1be44714bc1844e2e7618486308df300244708bc1119e1be446a864911b206a425b8b9c8df3073c2c480ed06c61be25e0c00911c22f0429d4bbd86260c6c5de88748e27195c389837097f3093c29c4bc191a62fe446f8bc11305301627582cf889e112c067835f059d300e364867684cb0994130855697f700245fd88e0980307144d24bff8b2a15125fec1cf0a812fee30e88e297f300244708bf78c8e0242528c5b914a12fd60908bf3849e18c25f8c4a3089d274623e81190546039c4e88abc97df04641508703028205d40c54bed840207f44d34beb843604fa5f4c189025d2f9e14c85dd0a8a151c30681eb07be0e1a5f2c35f08952f8e4d689af05b21564087838d08e12e6e3158119090e0e3c5f184610c32185416c8b9b0ab12f8e31587550ea21c0c34b82d90c2e156235cc4bf082e0edc1df803300ea02d405b86210d712f863158119071e1dba5efc13f01aa039432d4bdd855a0b625edc1d510e92f663158205143e0e842ac46758cea0b025ebc4b90d5d2f5654882b897a70d8c3424bd18b0a073c1134bcf945a0b025ddc35f08a51ade2b786250be21ada555c56f15552ec6067844e973b234c275852308960f7c4d44b3f88e211ac0c480c9025d1f463e88544962f108422e4b0d88a2113c27a8388839b037c0e64af38c2a14fa56ec0e7162d28c62d4854507be281e306860504ea17ea4edc5b5156d270606f80a09373073c58649858c3218445ae47d38ace06d413d47d1807e0e1a390c2a301ce144c55e47178cd21c5a28ac2a3137106fe25c865c82bb270443a410d81be0b02004c009037e237a004c515021a235c0ae88d905fe203c24180090ada16dc2d485b50b3a215446d88cf11ba01a41c787d111aa10841b182eb075622bc39081f913091f464698b051775145617f880f0012057446c831306460ca41938893106621d406f81bf11be16dc2d485b510aa20f446781cd8582273c05041bf82ba073446c410d821a0bfc407410d8012057446c81bf021a215222ac9cb0b3504362db845482130424006810c837f06fc17588ae88ab237c0e6c64b11c506fe5e881bf019e037c073883311aa128c50e41bf801215b40ae88d908aa23743158205037e233c2d785b511b6237c29285e3039e2e7437686f3135e267c2ab85ff0a7106fe0ae88d90012115446e82a30ada232c46881bf057a0aec2f181c70626236c43a85a9177a237c46a864b017506fe1518499040a18ac03489e70dda1bd437989ad14b608945268ad3143e08ac0df81cd04c600d222ac56d119623442cb859d0b46236c46f88cf0bc6073c203806909321bd43798a5b0d7e089409f8ad3075e08a41b388fc8013057446c88d30fa20bac45782f511260a8c00488dd0c6a0bfc17e880f10aa115446b84ad0946233c46a80e715ba236c5e782bd14aa1bd446f8a5b176a0b8c194883288ab002446e82fd10aa0bfc407863508ea0bd444982eb115e234c3e984570c5a046422a88d50972233c1cc80690a2a033c06f883306522eec3d289a88a2b0a8c57989e688ab0a8c0ae88d901ce144c15e85e3179e236a004c009156e235c5d8800905fe203c17a889302ba0bac4578a3111aa039c102862b0546236408c851305b20af42f186fb038e236c4cc8875140e2e0a004c2eb115e0bd444982a308aa057446c88cf05fe0bf44078855040a01a428a88d70012235418ec4a30c69002646782ff101e0bf442a806905d622bc102815d11b2126431582f511260a8c22a87d11196039c4f38111167e296c17181431066063c19480090dda1bcc4d68225149a276c115400981ce2af415e81c7037e0734004831c967f039c03482050546234c46588d10e021b5c37a8a4d0456287c59f85e304c606fc0e688db006a2ed414488de93cf0b644f3813e8a2b1264315838f02320b6437f87010d2a296c36183ad028214542314bb389be108421f8bd508b911565d9845517a30bd44494bb397a223745e988ce88ab115417588af05462f4446e8bb311b6057446c88d305fe203c31a84b9095a235446b8513157a0c4c5da88df0af22ec25eac9990e9911565d988db019e2f5446782ff101e039c06f88d5106612e422a4bd597a223745e9c57f17612f465d988db11a627cc17f82fd05ea203c42a889317a2039c06f88d5106612e419488cf176a164446f4bd19766236c17e885505ea224c5e782eb115e0a8c17f880f13e6057446c88d3057a1bd452d8bd1119e164405088df10660ca45da4bd1957212e446b851311a92f3e0dd81c715ea179c43a4bb385d622bc0ae88d91766237431a82ff05fa0bd440788551126162c4678ab90972235c46a8bc581ce144c2f14bb38aea2ec617e8854972b165c5c8415d82ba235446989a909de2b6c43a8bb10c7e2ecc2ef88db11be0bfc17e82f505d6203c42a8893115e2e5446e8add119e12fc32e4bb191a626a40ae88d50646224c194883301da13bc56d887505fe0bf4175834b101e21544578b3f038e1bd43798a5b044a)))) (q (q (q (ReplayFast.packedGroup 6 0x18744a04139926224e422c856d05ca24f411785c911d60fcc1fe8401079a2b240e58139128218740a289350b3e2444385892506c231cc5f584eb140624a428d851f090a12dc0c7863110321e8c3cd806905421b6404987e702822de459e82810506044a1b0c1cb12221874385892511d61f841ff8403125a1f5c31887990f461e6c0fc86d90126045c57f85410c2a0d842b581fb044e08a4140828300d20e84281881908ba235c4944145928218741fe840117b2192423a892d0a361a2c2758144827324c40e5856d127a22e4311894117da292c488859f126a081409089b317b21db43bb864108ea26b436c868b05a608a409c88189497188c49883cd073e1c2c4928beb149624a452d84850f4218c2385c49106c61c2c3184bed8c9224b25b0c10f08e5292e27583fd0802146c28f849f096e11d40c7892917da206222cc2e5127a08bc49c8b4b126216242e483fd0806182c13f829910fe072c2b089350c3e04843bb80930db21e6c318822d08ea292c02a84590fad292e1fe840108ea2d84275851a932f2064345c1a914950b961728ac6897b12f425c881918662442172c22f0b9224e45a6887f0d1616744cb82e5126a18bc44e89b90eee1bdc52c88e0932f167449a887f1172234c15582f5113a0c5463b468b90fe072c2e483fd0806182c13f82eb1172158434589348ee7073c114422f969a08ba118c46b125108be42f8997127208c411787728ac30ffc2018560932f21fc49c8997158d27e662586f2932f265c49a85c907fa100c4fc856d11a61494178889d054a075418a80210a71265e2d08996828b249424a8818805f0514017807498f30abc08882d896c3249423a849116c2244263bc1cf004226e263ac4f9003531ce0d284f30a3d076e0ee81db0bd931c64358a9b12e931be0bd813c98db25cc323897098d7251c073882098d308144da4c679866247216dc967039e229a169c2db0c260b4a632cbd31169318e43089470b122532630c9cf02791a0623e84210232118213ac2750bf1195e32b868094df039c4134a6590d629bc45445e983be17a45324c5f8bfa315c2c1886698bb0a8c0c54bed82322fb262dc5eb003515be2b78c5912ce15e44b44c598aea16144b7456f90ce21ac2b7886898af315c2c285911231315e4b4858b12391f9619b87e498ab13d457e4c538df20af2628c0e7087d2dd60728b74989f03545624c4d86122b42625c99f024131261b18491151928ce51987a28337066c0318140988f2f4c4604c4585fe1ae2621c999088d310627c8afc97ff1a3c34f812497e71abc4a54bed80d205025ecc52517e62bfa586c1cb0fce17443a587788fcf162c3f3412f88d62cfc0c48b0d001a04ba5d2c1cf0a4a0a8c315820505b21bec37f8093044a1a5c5ec853c962315d4292862b040a178c58885589663137c076842108ee1b2a265cb31099528c61ab8ba48bb7176c518468986ae1a22063c0d5018d132e1fc84ca974b18545d24a55854629525ecc57f17b12e4e1518b9297c30d4c5f0498580922fb2389c3571309044e02381128a070fe428146c3890e1b0a360c3530e251a2602386c08333066434446b98b6a1ae25cfc053173d19e61528678959f0ac456740c7855e031a272c57309c92d865b084588e8f176c3a34879809621e2564cb4d15912e262ec8bfe863f0c7c5c44aaf90fe2aba482c93d12090e76029839c8737014c1cd48e18012238261fc32317692b5615180e715aa0b6261ec18b18771c0c30d4c39851a0ae261bc11909062eda619c2051865269e0338061134d30d61b381d90a7930ce2bf8b9a98630f7c20e44698a4a15cc29c446788d2119c1dc4c2f8a022e2a616c0ff0ed530ae1b18440876711cc1d9846e985303fc07a8764984f13e45924c25809e014c2384c238f2622021ccc0530731308619484f90c7d30560ea85d11829307e07086f0983b0e242294c1b825611ca0c2c5730a4a0612204c409075d2f861b0836713211b0e292857306c62f84361853c983317ec30546c38d861dd260bc44f089603dc1ad4c158a4a15bc29c4c138c4a2aaa608cc111826251424189429827123c23e89509823206c40f847710392d861e683fd07fe30341db46b38d1e1acc5b04a018bb228042a54c0f81c6017c0a149dd893e2772548ca91057d3036019838a97a7124c2c58bd2981703b406f881a97f719345fcc64712c92fae24f84eb17312b5e49e8ad68ad3169c1cb856897b701a424c814285f30fbc17c4bc786320c325dec019002204125ddc873038e214a582c2a30c46091256dc0ed0c9d154e2598552952f2fac16c4a8d8882185429b46f98c26185c5fc86308a77002447086f90a7514a629385289353033c5dd48e38be2155a46bc129094a11c237cc6f90012238446b829d1609235e37c88e311ba149446b82fb101d235e5fd88d700122384546863108ea125446a84eb177a2b6c5ed8c0491c72a5c00488e111a6238c32388df0b42183420989a8952f00244708a97160b237c32388e2952f234c5824a8d8df2002447088d31519235e37c800911c2234c46b8a8d8ada161c2c088cf11be0a74582879c91af1e8c37b800911c22a3440780df11ae125446a84eb177a2b6c5ed82c0951b0bec37c48d781be235c0ea8875178e2b6a46bc79b012626643d186f705820af41898bbd0c2e186446a8539087e) (ReplayFast.packedGroup 6 0x24323bac6130eee1dd437b86bf057a26a41d747318c3a020c05a81cd12d6161415a80070bd213ac32589628bd3183c309844b0bd2113a335c959123e128439884eb10be112a2f4c0cf06be27f205ac0830c4e18a431286d5016a17a42ce856185d6231205ac6290106073432580b505d613ac45f40b58c52189436a82190ac20e7c62f860f016a2fc4251844b007a0e241f382eb118222fc0e78a050cd6301205ac6270c5202d22f4c31d016915860df88d285f312844be41cd8c3a238431381cd12b2020c21686290c4a184c17c84eb08b2258c06f831705761bd452d80a1123e128439842f98c3a073431389590c4a25c404185e912ea15844b1849f05f2112a2f4c2f917111586288861d11c218940e68971010615842b68599123e01a42f4888d038e0c543f045e98c26179c48283810bd2114c2a580cf007606ec3b582bd01ea1bd442587e594b602822b0c61d11c218940e68083085a189c314856100d2164443f87e5111a071c3f0c2850fc121fe18a888d0fcb179c2a282f9870224120e6c0830c4e18a431282eb118622f42cb831c810718a431280830daa020c31481cd05d622ea0e6c7e501060be42cb81cd0bfa189c43f8aed07322e44314808311730bac45f487f8a5e0e7c544887e85f3020c313862905f2020c31488b917a6234e17588b49173020c314881985d623023f2c64b039b18943148627039a020a3a0c313057119a648a894317a6254a0e6c2190daa0be405a866905d60c4c1938329118a22d45dd88310b3a2e440e688be8dab0bac461466982720be417588c5116a22ec2ce8bb5188d18464b487e512390be655c80b585d622f2041c6270c4a1874308861312e225644a680e7016a258c2478083111a071c15e86f50de626dc112899f15ee314453d884b09aa0d7c19482f912d619a456c89748cd3183c3a042f9971225d41428ad115de247a041c0830c3a18944b882b5064e19a40dd80070bce152c5b3825d00720be41c346698c3a253405a8963091e039c3088613057a1bd44db8c5109aa28dc13a437f8b0a14e205ac61d016a1b5444640b58c3a039c31488c70c4e256431289710c22184c0e382bd0dea1bcc33489b7133e0a1405a897512d60dfc5c4849306be29ea041c61d129a039c309827f0106258c36a888d038e0af4334c1c70c3a18a4463862712b218944b886110dea1bcc4db8225133e02d44b5837f09262b4453d897506be2e221bfc96b12b225c448f8669094e166410a8b850ed62c7c1bf8544816b086409a860f17a6247c05a89750e8317442c28afe8dab0c9c55684ef1209020e30e894d11c2020c446829904eb192c4ba4083891e09fc30e80e70c4e256431289710c22071c18a8a590e821bd437984d509ba137c26b8a5b136e08941478ad314f60d7c041896b171225d413a8ad10daa247a041c84b0652241c49d836f0cc2020a05ac397094e167c20b8819120a0efc1bc83e5147e02d403a489d8b522e4243fc951122e257425689f28e971d2c29e485f86ea241240cc59f082e0eda3f2cbd312951f863098c3904591cc64b88959118e2be448f47018bce2aba345c95517e22522334c97112b2247c527896a8ac325c44ac88c7129a247c2508af8897b273c15e4459929a13dc425444789ee13d4501414586c629ea09cc13905fa0512201c03f07111006334871e87ff04645e64145828a217a09cc93d17ee04e21fec2051555051609c8145127a191c4a043f3839e314a108cc0304210f363a58228828b051417a889c828b0bac3178941028a22e4182c33711c108c609f89cf0bc505163178145054a23820a2c14505d622e20a2c3cd128204e420083fd0c9624b46398a03097a206406f862904621bec38089891332296c2f18931028a0c1449a83f3097e12a4102892512222e344944305879a250409c840107fa192c4968c73140612f440c80df0a42146c0c784d509d624945c187ab12522b8c48842318462062c49441458b2e158209cc3051262051409c893907fe0ff4200840305d60bf417f82f50c0a22e422c885f103222742da8935122230cc5e98446897b130c3454459828a24e42ce8560888f24a45d3892487e70ffc2008ba7097a24a2182c939028a100c1fe81390b521812019c03300e90b960e382c0828b051409c893907fa100c30242d380d61a0c33b422f840a0b4a0a2c13912720ff4201814510be0a7430441458ada24f409c893907fa10041e68403045e22e4172892d0c1209fc14c887f18e61164501894109aa13ac4928447028a1e643d1879b135a0a8436c899916be0c141f98819095624a432780ed05e622721f9cb5f11d61f841f9873101c2313c5a7843f0e27196c5a08712860b11642758925088e0f3420083fd18e6280c47587e107e61484345818f10322de4070830511a5111e23a8495132d0b96172893c86c30aac3f2423187fe10045b082d6845f08bc40c8231088e0d820a2c1450c61292e16084d50faf0c4c31f423187fe100423a84890461111e49c83fd0272100c304829910fe051411788190ada10041e686310f461e6c37b899918e6280c22c84d509d6249407082e1113a071c223445987fa100431f834d0a3d08be2b683610d16051423a86310f461bdc1174361925a0b963248940845f24e41fe81390806182414c887f079a0b8444e8a59175d04e65a58138828b)) (q (ReplayFast.packedGroup 6 0xac441b49df819e277a196c32d105d337e42088311866211a39cc0df0ce919ee01c8452881b19ec39c840c99bb1a9409f4cdb81be1eb266bccd7089d336601e8c1699af112c01e80f506b5335625a8812825f128c0974cd383f626b43a14cd18b2a0bdc2a28215199f00fc1ad4a538bc2294a666c5e7070a152a65cc0f501fe1df2652c52518762932623c5df141d30f61f3844a9797012c024855885a301cc26082d0919705dc0618bfe916322c4465407180e20ee2333c6cd0cce048a1b5c2ab19720d8206ec36b0889017e06e805e83870fd40e14b7b8ae62f2a385c5870e1514a630f85289553020c5bd499b8c562aa223bc47713352f6623b8c46976718b461e405f86ce017a0e1c045038514a62ba8bd886b30d642944b7b88ee2eca3d6c0830f590916041824485530aa45bd4aa98aea2aa2623c627188d0616316818487ff18b41ff43fd8c4a0ff25d2c57f17492b560418ad4979b020c5e64ae780962b9a622c2fd18891e5604187948e87020c3a14c938a2232925b0c21919250fa62758b6080730fa401c4ccb8c2a110a664c0db05520aea549c2ad05ad272e23c899d13962a4a33fc0650cfd331e1518abc998b11e45494b7f96fe18d2661c019002224b2660cac90c7d216643d87e110b132fe5018a6789de299a5cfca150f521452529c4f314a52e565ca8ca28d7312fc5cf86b8997b30cc4504cbb9866230265cc30b161306c410741d780d208aa0e1c06300d2070a02fc07d03ae017c0158b08964f16b459342d18b720b42540c4ab150132de0f081ed00390d561aa83590aa932d6292857515fd32ce210847b087d03f607e884a97ff011c5ff4a8580d2164c1164a7989f609de54283ed14f206de13b81b6988323145818c40886710cc29f4c279056213c43585e1184e18fa620c831188218fa531c58b14c532c650784f9195f177c31f499388920e2c03a80b9076d155e1358556838b07144c94cad884a268a655c369088932a627c8a0e988726246214ca1855232821edc35706a623bc53d881087b30f641ed4ca58936291440d4b7b81b62ea45bd47078e0e0e1a0d7c1af041d28b6077836f145a3292653c0ef06de32944e584449943036c6504ca581de2e825bdc0db16f532561f385ec958b036c562432d865a22a45c3cc9515851a4621a8690865b0cb45c34ca3873209ea650c4250d952aa61028aa8993f08141b04c9183a2324264ec20506c2238264dc1e103da1daa21cc575142a149437d89890126178c21c853c95df0e5c2cc8aef0fa6316a0c2c205030932662d4866a992f03b44ce4c8d83c2323201cc039071109ee2cb827a880310041c94c9589f22b02649c29b12e215fc48f43db87b6150242cc01900221c9213dc27b0ace003c0da885899230dbc29e4c8f910e0d8c43d4c8d83da1da2645c1d5058132260ef84e68f3f1a543cf4c8797f6258a240c48108ee2532642c011070d320e32588489903192c4454c7f846e06e263ec37b0b560eda466c5ab119931ee223883e976703b45d94c758c9622a2639c64b00392f2e2928363179614f262fc4f914010a5e4c48999052d01c6026807098b717642d585469337137c076899a989714ec46d4c478a022c5a573c3f715cd1fa6023804b0ede1fa2531c36301262664531859a8427084c2d08566979f073c1b18bce96db165c57646b596da1ad261fc385171130e62088904977713d450745d38bca006a108c0490421020e041861d012102062e9808104a9020e0418bbb104e25e43148c2d85d2231a14fc29f0c19301628684729777020c5dd4c038c9620925f8c5eb141d2eee17f82eb17752fb65bc884a97d3004400c801b0e792ef62cb8566842b08542b3407180e2028a5ddc8290c5220325dac4eb174f0e142254b8d870a15125b7c49516dd2e1607a8c2c96f313e44824b67967e11425b0c4f514012be657c89690b0e247257cc58d0b022462559c73108a128fe27484b3147d2aae008801900361d8a500c0190022006c3c049fd8b26162448c49a9802207ba1c2c3850702265e1e889418032006c1ad493d8032006c00887569273093c29e4935894e13ac4be493181920412496c01b0e491d0637b87409253164c2c7891c924b177c208860492232514279883e828b124c0a2490d9236121c4aa412f825e11c2475c83d145e213a235cbe908d5020e041809090ff13b417c4139827231d20adc13902b51f9609c8c3e8fc304e462d477582722802398c139177919ae09c8bb4802304e4008401982720062330c139156505be09c816e803704e400d434182720d02148c1390521028e09c80a28c2710041ca460f862e238225ec2e7118d020e25e861d0c52231c04185e985ce21b201ec44b007a113a2d2c4f5120912f631482eb0106116617e8852880f123c2498916839b0c4c33040b58b4a18d2041c0b50c3a101c4ba81cd12d60ad40038627010610b44ac86290c4a184c33585e908b213ac06f84bd12c517a62c58613146e17a456c888d093e0c4c19489bf12c6212c37a80df0fc9101e15a81cd0c3a02d4003862712b2020c21686290c4a184c3358731093e258c203845901be12f625e80a0880f187431286290c4e020c05a866b12b21cc424f8963080e11d410c81cd0bfa0e7c2e0806912d6161415a800712e2183c30987750a7a0d7c22980cf057a2bb437a838d0d7e) (ReplayFast.packedGroup 6 0xc9c53341c385d6230c17e8869104603cc45380e712661fd423e8421004a2e0c26a8d3b11ba2ba44ce417581e6229c41180e70bc61bcc4cf8b230d32089437a8a5b0dda26b41518d33010624cc47f87f511122a542e88afb050a0da41b78aff167a0804116861500c62d740ba81c30c82180a36ac6d51a66257c48d80f3114e208c17e88691a6201a4249839b01ce354c4aa84a9133a1bd452d8d55953204fa698cd3312be34c469d4d53904603cc45380e712661fd401289d11706135469d4a9581e6229c54a88889a93296446e4d2f9a5e2522273ca771279078e0f184e69a8b2d1446e43c786ee0f1a69dc0f3114e0c4c31f893d11ba17ac18a88889a6f192c0484d339a6634dc4b743b1967e0ec41cd4d339a6603cc4538d3b1a9221a40e788dd054a354c423831705721bd452d89711a8a246c17f89db05d6208c4aa8467118535164b880f3114e34ec6a48869039e23741528d53108e0c5c15c86f514b635126a9cd4d1279354619484f718f9353e2ef893c9a9b177c6104d4b854a075467f4d3b92ce34ec07988a71a96211c18b88dc9a77259c69d88471a971764610893c894b12942274d41854a0c3a535c4f70bb229aa69dc9671a76350448d80f3114e0bac57188c312aa0a8c5988d0d129135066a088691a930bf469d4d4593820bfc4114d41873e03cc45380831a8225c45b084970c621e8c37b8d45048a26fc0dd88891a8f0c9c3ba4d4581e6229c15288dc9a8316a417f8823032e03cc4538739038e2224193866a8e73126403487389a5f13d449e42d18b12161c43482d1123503ce079895f05ea34ea079c3231a82211c0d284f31a5e18fc49e83ef02e205b4079865e9a830bd44b88d4109a5350e4d68a610cee2694063c14f018d35061918d3511120b8446182f512e2188c178886905e6208c4998d3912ce16240e58d4112921254070820d11ba18c41b487990f461e6c4d682a11332024c19a8a61169e2cd408b8b649a830c8c2758c7d995e24f25eec417096631f2573c39315ce1c641008bdc9a7f04540c8813c9a7b016c3394d3b980e25c269cc5d91a6218fa36dc6db157534de32589729a6b299c49e4d338c9225ca698c4ef127934be28f89d312791c4e5ba822d044e018c0fe87129167124448d44d397ee25ba1bac3751a0105e644b88b282eb05e40ba817f018e10dc26989909a5b126c244849d12be255449a891a9a5713a45594d29832e1ce20d7c879040a2ffa012c11901ce0a8c041873f0e9226b40fc86f70542317416c876f057a04fc09e817504d62a5c01280a9138a02541c786cd035d349e04182a513450c1e0e38285057e0c1c12a4d2586521dd2691c5a515b12406186830b029a053c4804cdb862a23524a0c2d905aa05ec091437d915e0ae21bac37d06ea2502600cb9f0a2a255460086ec986f046466d49e187a2006c008801906b6112a10dc0cf01be086c0df8d23108204644f08327105a30dc00449e19406111c4f04d23865213dc690c63f08a61e9400883888437211419484f70c7e1e945f441af843606ba115c2890455347e0e382269a3b2a644f3474b8a4a0d8c2c5874b143d30de68787a90009119e06f8c3688cb11941cc41318312119c0984bdf823210843cc81f908c21e343d182a1135a0b640c581fd040a08040bf8ae70726018c5ef87189377188c2c489bb0bc52b862d5866a94c71624318443b8b162dd4049899914c62b8406a843a91db039447649a78822281a0ebc57f03ad15661c7857f040a0a8c04182b90dda1bcc4d689af044a293416c8559143e0cfc19e811d0a56269a05bc0b70136106460c4d1b866e1eb268cc12f0946204c1cd4d178bc61bcc4cf82250b16073c2928b11143e0e8429e49f793ee0afa377c6ef0e7534562808462972b27cc17584b5172931fe15586cf0e0631fc16a4d13900e0c4c19383231012202c15281c70489344623a8491174e206a687c2a503aa0c5415c4d0d89722a1a5f2cbe50a81342e24d863094d312745344d09933617fc51a47e18fc218fa683c4a30731341615f87710c2e0dfa681c4a30895340624f844a8db71b6c6624afb850a2bea4e1c4eb089515e64d789ad0be215e410289c299ff161c3cac49d04891d5e3ab85710e7905f60be879498c331844ce4cef928a128c4a84c01935a3172234c1d508d11376677899c89af0764600443b89ba135c21d8ce889e313c41e84cfd810612542c383630c62015c3cd485990f617ac42c43b388e60ecc1cd4cfb92ba245c5e9886499f307543bc4cab89ba32aa457c2a3054a22ba138c23904e1312629f836f0d611b2e15286ca849f161c318824f189133de37c824499eb108c21f4c6f94fe245a57dc5850396089a0dec1bd159f07fc5674af387f22bca3f4c47d08ae1fa457d8b1282eb05d46374cf3920e1ff449d890507a62792678c0e7198e11f4677c11918c119a6334886299db1bb40fc878c95e70fdc58b892681bb039406e444395e6110a675c4fd0f1933a61ac853c997f294c65f43ab86ca0eaa58acb150fa31f442a347078bb22c9c2d6870699cf03bc0e982c0988f311c31f4ce58026002c3be49398c2e24e2105c2d505ae082c104803498ff0c2c0fd8c7e99c7192c4354031897216bc01849f589d6265e01e844b06ea265a018c37b077a0edc05c8075006227d2670c05501262bc657883bc906f))) (q (q (ReplayFast.packedGroup 6 0x17e40ba805300a200540278565005a096c3ee84d119ca30cc3f5847102161ffc0ba8c330fd60274029804f09cf12a460244d182160bfc3ff425b813e08d42fc805300a2159401688030ff6096c3f983b182ea0814609877f0e06027c04e809706c21cd211ac10b0ffe05d4029804d002a002c00984d10ada0f443e184e70fba104411a84ad098a0eec25c84bf0fd633941f28377078a1e043f98bc507621f2a273c56d00a601442bf85670fed134608587ff013e027404b84e70ca217d427887dd02161ffc17f810b07a21f0c01687ff0bb613422fac10b0ffe014c02885f489cf042c3ff805300a2139c3fb85f58b3a159a273c10b0ffe027c2a785fb09e21f742fa87cb09ce039c31ec2ff0f75139e1e887c302ea081408587ff1a2e139c56f87f28beb042c17a87fe89e316d44d344e782ea0a8c13f82990f8e071c4da44d1873e042c3ff81750596014c00a8ce5025e30cc3f543d182160bf43ff423582161ffc029804d0b6a0efa0fbc2a3137a07544fc410d937a268460a410b87a20054009800b021613bc086410b8016004c00a84d10ea605d431188030c8e19243fd87ef146e1f1c1d887cb0bea0c6c085899d13121e6c11a86310ada07dc3f985d9171908d640186470ff619243f780150016004c23a8c250fd61f5424289830fb9042e0058013002a13443a98a370f8e1f2c18d85f502ea188c1e282350216267437b87a30c6211ec24a87eb09ce1eea1d8c323076218fa11aca3700a6014400a800b002615b411a87e509e108d62b68015001607dc3f985d905b6151c14e81ee83ef15b4028804d002a002c297858903ee08d43e144f18ace1d5a268c0150016004c08684f1065218fc35084d08beb033c04f809d012e013402780ed01be19443dd84b71455154e18b8c9689cf013402784ab1455134e5e080ab045113463fd83b18bbe0f421bac069153908d614e823485a330943f5429b81c62e820e1c56b0fed069e2f3872682eb0054005801302ea1e043e780910c920bac3ff41758f9e0144027809105be0f44175834709de1ffc31f86470247177c3fd410d8f02192439b40f3802a002c009873681972f4c3f940bf904a21ac4ab8c6711890236065865e805b0dd407988a7005a02344a480ed108e033c273810c811b0ec40468970805b043414d802d12aa02340e18948811b134c699895f021a12dc0d4868a805b05d40168949021a34cc4af84ab035213ac2918d0112e60f7c3238beb09a225ba016c10d1a66257c25580f3114e05d44b381d50352134c016808d0a3a14842798417108e0e6c48d831b15020b442488552811b25cc699895f021a06a407988a701061fdc27e850b05220d3c17482fb06260b04461886911ba1bb419b89d713b21244322891b0bde134420b863d0c1100b60ba896709a625cc2fe810d1a66257c25584570c5e091c0d487f7034e13f428582910246026c20d8523183213bc279802d05f616f2016c0bf005a0232091c33101e6229c0ba896703aa043409a80830fee0d0405188c3115e237412f8a29062a1bb43d6870513b20c341858645018605dc11e85f50d46048a0d3c0f3114e0754699895f021a06a43fb851d034e14842798341082e211c461839b12360c6c168847989222c120bac10d08f2255417f897109a605d44a48d3312be043417f89711a6203cc25588a701061fdc46e82a5057626243cd86990a160a4416d856d0b5622cc318469981e62524699895f021a06a445380830a3a148427784170e0e246c434858f8922271a23cc479129205d60868d3302ea257a2a9cb05118511e608681c305370bfc4b841c381e6229c14d891b038621a46a480f3114e11ec0868d3312be020c37a8989136e1e6c659863109aa163c4c1896e8537043417f8971038611e41cf80f3114e020c434829b038e271c32787a309aa1bdc69d82c087630bfc08641c385f604320d3c1a70d7505d625b8bb4821b04341d8896e821b05d4086834b18f905d60e18d2e821b25cc699895f0386252407988a702ea25c441180830aa6246c24e869912aa043417388c302321ae43d1863114d215b44b389d512791ae6381800511b904360e1810d12911a66699895f0386252424f868b972e24f20e1c1c3104603cc4538d311a890dd63458888838b2664621844519ea2b140ec81c4838705d44b884d301e6229c0ba89711046125404189890f3618c42b68d3312be10b41ba89670b1229a4434891b053a105c0e143759a66257c69c834905b507362c486310f461e6c37b8c4318a6261c26a81cc821b21a407988a702ea25c44118d3312be020c3fb84eb021a26243cd869912ce16245348631123612241ba89548d3321a408689890f3634cc4af84eb01e6229c0ba89711046020c6968ba70c6212cc14d410d9a66257c27583b112de34ec41180f3114e1a2c6a88889108e071c086468b9a66257c1938d34876305d463642db8bb21e7458a41c39a9e18320bac9731a66257c0ba8949096a0bf4434882305b6246c03482eb09d618d40e18457121a230c08c88dd13be23d216dc1751a66257c4a482eb09d612d431a81c308ae0e7417e886911ba34ec461882301e6229c0488031066e30044b341c39a66257c4a484b512aa1a2c1d88d0082eb34cc4af80f30daa0bf417588690d72230c4b78973038625545c88ae30ada259c16d893d02ea) (ReplayFast.packedGroup 6 0x14bc53289370ff2036c07782050a4a0a8c0418ba506c61d2c29e80670eda1ddc4d689af0db228540c28a3502f6098c552894081df03bc43586a30a4a0a8c15a852f14ca020c49b87f905a608944cf80ab086a30ea169c0ef10d61a8c29282a3056a14bc5328083126e1fe437f80ab0da21b4c0498b2a81570814151808305b228540bd8a350ee6098c05582d284cb081429282a30106039c56a8a29162226d408c81150dda1bcc1c889af044a1c7c132877300c61a4a1dec38d072e1a044ab43b18976070a1c3c4f51675002e0058cce86b7002c66b434180161d5a172c00b19b10b46005878e82b7002c0ad42918016305a0b7c00b02dd09ce005835a84b7002c1e7423580160d0210dc00b0521028e00580a282f309cc10b417586322402091c1cb0e15042e2758d0081e7125431840d987221c32065c31b05c902b636c82a1169e01a40bc813e813b0c5404e409f865213dc5aa409d8652024427b86490c7e25842e481a516962b1c59d81d519ee28fc57c4097862a352a029c315054a071c028c5930f29013e02380ac809b037c5db40438c3a0b843b482f105e61ccc3be8013005a0362018c46b08e100b619b82ab06ba26b44ec8361000a29340c581fb021e15943b18473002b17bc27e86448027002c3be835b08ea12543df89c30789002e1e88051002a002c0098043005a1c940df800b002a004c028810b00a20bfc0ba82a3001600540098733040a03cc0218051005a1c9425c804f0ec618b4065878100a601343be803102321cf416c85250aea192c0e786fb003a024c2da8af0805b0054009800b0e6e0054009800b00a200b417f877c805b0054009800b013a00740218097009e1d8c028873302ea01a461981190f8600b417a8765043608c204ec0150026002c0658234809f0144029804f094611c204bc0150016004c065878100a6013c23a847f08e21d8a021c0130016005402184d10ef9010e00a80130016096c3b18097013e02743288733019601440918053009a0bd43b280430e7a0e2c5e98725095a0b4422440438026002c00a805105ea1d9412d87630e6605d41658053009e2b8c13d80430c6611c2021c0150016004c3b1805115c61c940348123070e025c04f809d0ca205d40218313064e2e4c39341a7943e310c3694043802a002c009876300a22b8c39280cb0f0205d4021866b003a29540dd81c7034e153212dc0150026002c04b809f013a1944065878102ea1ccc028825b0e4a0bd43b28bc50546039c39e85130b5e0af40dd81c70f661c9a168c3b90b6a107a12dc0150026002c04b809f013a1944399805104b60ef439e410b85ea1d92065c051002a002c009810b095212d425f84c30ec61c94065877c82170f440ba82cb00a2027c04e809700a6005400580130e660bfc3be810b003a311439282d10e7a0ec43b1812f0ca20ef617a8bd30ec90ec600a800b0026014c028810b003a311439282ff0efa1ccc0ba8c330f76032a168c0150016004c0298051188a1c9417f877d0e6605d444e87cb18661d8a085c0150026002c02882ff0efa1ccc085872507620b443e543b1802a004c005805105fe1df4399810b0e4a01a40ba82cb0246027c04e809700a61cf41c482f50eca2f4c328812f0ec604642438231019e037c22684ed0ea5042e02882ff0016005400987330246014c39b810b0e7a0ec42ca81bf1325042e0ba800b002a004c028804d05fe1df404f809d012e014c3f1804315c600c42d787630ca20ef417a847d08420d7c3b2802514f5014608587fe805b1fcc028802c816f153c05b421b843600b23e5cb9500590cbe197802c8767153c1d947c78a9e337a05ac0b500591f0e61f802c8f773354016475799a200b232ec65d0059084e109802c8e6b153c5b047078fa600b236acca300591aee5b6802c84f709ec01646b995de00b210ac21500591a8e2a78c588adf153c2b746a1948600b22b4c56900591a662a78a068d172bb401642f785ee00b20dfc1bf005918f65c4802c8bb7153c2ed45fb96fa00b22fccb1d005917de57a802c8beb2ae401645bf902600b2258c4b1005916f6527802c8b4f27ec01645a393e600b22afc55f00590e5e1cb802c8b4317dc016455d8aba00b22adc55b0059165e2cb802c8b3f1684016459d8b4e00b22ccc54f0b7916562d1802c8ad7166401645678b3e00b22b2c56b0059158e2b1802c89e3159c01644e78a9e25ea1cec54f07390e6e2a7839a87c7165401643218b3a00b20e1c54f0b7d048e27387dd0246070c08587ff02ea1f8c02180150016004c1f18475098612d42548ce5078a1fac19087c305e21f2c0738025198a17943f94321802a048c08587ff09863394009800b096a0f1425487eb084205d408c847509ce1f740e183ef07d601a412d87f306c62f4c3e589cd019e03843a981a5064205c2065c0150026002c1e2810b0ffe0bf417a87c30f96096c06543e3813a048c0e183e307d6146c612850e89cf048c0e183e307ce042c3ff8053009a12fc1dc405182161ffc02980511779048e0e18123002a002c0098235846a1e0212dc39f02161ffc0ba82cb00a60864619827b0fed08d632588028387070c1e887c2838708d43fd809f00a601442fc825b0386042c3ff863d1006042c3ff8175013a014c02783b10fe616bc3ee8c330fd6139c168c17518660b4212dc235013e)) (q (ReplayFast.packedGroup 6 0x21943118965041a15f410283810c62098c3cc420d92ca03744328843036a13545fc896105ee251401f88a3083e25743ec8407073e08344a8864f01c20bcc40f44078c46245c52f86310f3626640498406883f0f8c3f2440786c6072c5c7853c841b115c43286230596210c26a89450fda23dc49589170d72101c4ae87d908ea12bc0e58631103e1e643d1879b01c226b415086d91332024c21f820d169e34fc6278cf5022e1c4c1b4828116e506d65fc803f11460c8c0da8a0087030bdc4a283811489101e2fd856708e5098e4d68262870300fc17988a285ef00fc451832314020fa45fc81b5995e25820bdc5d905ed05de3ac863081df12842d340dd807e0bc4451403f880e221401f80ef02ee037445f81b510ca05ec0da8865038e258c0418a0107021f645fb846b12c10e0640f83810bca18f42a285f912c215b448b87a7050a313431841b592c606d445f82a312c6207c20f846b917e258c40f808301220fa450088d90bbe308418a8337108630dc33c8951131229743cd87a70c61107e14e856d140223642ef89d5062a18344ae841103aa33fc48b40dd910a0374173886481bb258c10c8083190e258423589890f36037420f44d187d2265a0bbc2e902ed107e4328631138e15f43ec891706f618f20bbc407110a0bec43288bf08d603bc17d8865190e258420f80ef12c6020c37689ad11b229842038885062a1bcc14782250e0a0a8c0e387ed11ee24ac4b28361000a0cdc0fe830b061a08f4061817714020f4c610884302a2264432c89e50f062b2c00082830bae1624116417b8546101c44281c701de258c04187ed125615f410284d1067e089c141828108d61bb44d68a4d05b205ec34987b704c6194a268c6d3131211ae52c88d8889320dc0ba44358bca07742a5420f86c200141078111166d101e0778963007e06d41e8c3e9146d0f161528317057107161cc84f081bb1e9c1f48475132d00fe06e80ef12c600fc0e283c4879f1e8c37b879b1496310a0e2c865128a039c0418407038a1e8c37b8434838b21944a2849501e6271c23587d881bb03bc4b1803f128a0f1406e82e7117d037620f808301ce12540e280f30ada2594151829d0fda23dc49586070bde0f3c4ae866b06260c9c19488d9198e221442183370dda1bd41ff87ad0e0a27644db8115022220dc1858645166a08f4599875f0eba269437384e301b90f3e14e808301ce12540e280f30ada18345348917082228020e2c29d0fda23dc49587990f461e6c37b8999145226740dd83130eea25740ea8885146e178426a8257038a111411b852706c614d448b8a510b8d0f161e28960807f207c01f82fb10c906d65fd896082530c6c645403f81de258c1e28961080e086440f894501061fb44958965007e25743ec81b507a218c423a898102520ba445f88d908920f3c21a41298106086440f803f0fb20f443188981128a11ec23a840712ba06d41cf89650fda24ac42180ed086a1bb4379899f11b2112445f812908e217ec5108525085e349a224c6ed135a0e7c002844908ff043c2d34473868613ea224c6f3133e089437689ad14420dbc05543d1903e101c4a287a30dee0f4421ac98d05790f3e06783ce883f177c50041b58106245c52f83630e1618c410685c90f3603b44cc8093108610d41948aa0807f101c10c894501060ad42ec88d9054a107c15c86f5131226dc3cd84490cd60c9c194884301da11cc17b863d06be00fc51281ef12a206d42de891714be271a239c945080e236420f82a5057226243cd8a7f08d7245c3a38a0088930f8c2d58c6e880f06ec0e781c712ba351c44243c592ca03bc3238962867f0a1468f426386c223620c2c4c50cb903be1318965030a257419f832701de221219fc18512ba101c077c1d5128a061417f881f078a245c073895d01061fb447b892b11720bf407782a310ca1bb44d681f90892254460884210232062c5168ad504621dbc19f820500c62b9a203c945030a0bfc40f83c5122e039c4ae87ed12560bf443281cf117203bc203844993b617d43518264880f1bd44db881f128a1fb44958951182210845748b8309aa05721e2c39f05fa33ea0d3c317057d061631788e1128a0bfc40f841f078a101c0738917030a135431b82fd140221941f280690a8a152c2cb81bb034e22e220fc315062e221442185e7184228021e8c0cf01da210c1e7ca7714010f1657182ff05d6254440f88bf066e0ffa0c2c00914020f142f28c21110a210c0c282d386ee2efa0c2c18505fe207a0c2c917054a0c5417e8865038e03b415f86f514b61bb44d686f311ee24ac2038069030a2d3c2cb88b90a8a28f41af807d0ce5098e4b283e9078a221413182ff103e343448b8a01070a17946108545108606142cb426392ba098c1f48009078a221418a82a505a631dc2e485d10c7e25841948bd710860bfc48b8185103d0b4e1f483c5110a002421681bf05fe245c169881e878b0c9c3f08661140a1e042f5801885a701a468786ed0de626b411287e7050a25842df8cef11720464002426385fa21920c2c0df05fa21940e380cb00d21bcc1128a1f117103be17a82fd1172228c2f1886481b71bdc6874067856a14bc532886b126e1fe4351806717a60992033c86b0d46149415a852f14ca24dc3fc80671452345c37686f3135a08944cf8c910155019e43586a3056a) (ReplayFast.packedGroup 6 0x1c9415283170f2913b620384f509d719244a640039106000c10081af0f0e0eac43d44e9872e11ac1db440f8826103c24f40bd894202f424f44e38c7e1f845d38c9489a3101c31f43a5882e1832064c0c911360e9417a893a874b032444d832309c624fc3238937074a131e2038cae8987028c10d85a10c15130623184bf83521222224c319089109962ba8264805b18a4016420b8c56082a1b5c33706d50fde3158ca4835f0fdc0d743758afe0dd221cc1cf087112de3138d14896b174467c44b387d22442255c511098d12a6288850c807f148401f44a78a3e00fa250c51d007d127e28d803e8913148c01f41ab835600fa0cfc19f007d06a60d4803e890b127c01f4473895600fa235c4a7007d118e260803e882b105401f441b883600fa20bc417007d1176285803e8827104c01f440f89d200fa203c4ef007d0fee207803e87f313b401f41a3834600fa1fac4f3007d0f0e25b803e86e7130c01f42f9895200fa17bc4b5007d06960d2803e821712cc01f40c986e624ec085890f05f203242b3853481930dcc49d853505f20dcc49d810b121e138c01f83c305ee217404183a509de177c61083a9146e260c41d892f11d6205c06480ed0b120f3c07943c38216243c1b9893b1246138c1d6c03f096613421d4c5e50bf10e9600d801900221c6a17bc373127613ec49f810b121e0fe417d881705ce22dc17b82a3094e12cc493892308e62e2a17bc373127624fc17d881705ee0be4085890f0b3a22dc1d28647126e105c14e86210a450e960c781a51076037c1d2892307520c5c46843a98216243c17c8c6119e2043c2d3892685ef0be4085890f0b3a0dcc49d82fb019311d440b84950912248c49384eb072e2774238803d05ee032410a871a874b042c4fa890e85b70e5c278410b86e624ec250893f05f20ea442e89370b3e0f0c01f839f06e624ec0858475093a12142488817124e248c0d48b9705b62faa085c93701060dcc49d82f9075221741e1803f07f61e643d086bf0f461bdc0fc859f07f20fdc1fa82db125e161c1d683a506be0d8c491840702160f4440b892710fa117423181d50c3204dc15e43fb8b3e18c42c3892f05b70a74593838505b50f0e1b984e312750ea61b9893b0b26020c1fa83f70752205c1e183fb074a0d7c235892306c624bc1b9893b05f218f429a446b86be24fc203c3731276101c324803e880f12dc4e143fb81060fd41fb837312760ea440b839f08ea125c2428491007e248c493893f0c8e24dc0d484eb172e2e9c5f543c381060fd41fb837312760ea440b87290d7e1bdc3d089c708ea125c2428491124e248c49f803f06e624ec3238937144e27741e8883b019e032c43e43a98b26127403483ad0f3e18c21b9c2fd10ba0bfc40b82f905d622dc15183fb121e0dcc49180e717a624bc1d487290dee0af40dd81c70bee179c43e43a985f20bf417583fb10ba0bfc40b890f06e6248c5e9892f0f9600fc249806907ee0fd448483a7126e0d7c31e437385d60dcc49382ff102e0bf442e83fb121e01a417c83f707ea128c2df8635126e15b41e18909075200fc1af810a87870bf442e82f906e6249c25185a3125e22dc17f88170e521bdc2f180cf01be287441d437385fe205c17e885d07f6243c03488b7054623a41e187df07f20fdc1fa8083090e046423187550ea20a843818695027e0b641d383ad01ce034c07181fd0b161c5c1b943fb916e0bfc40b82fd10ba0be41fc83f7010606fc49180e70bea249c1fd847d162e00fc3aa8a890dee178c49743fb85fe205c24780e705460bf442e8083124e2bcc08c85130eaa0af41508703152d0dee25f803e85f30be449d83f907f6020c49f82eb11a222dc19b86450f621c0c50a82fd10b90be649f82f90c8e24da17cc2f90a4a24bc30b80830bb20dec42e857d11a2101c3188649007e153c189832710fa26fc37689ad08d6205c25780f30912243c4918935124d153e2ec866b0c7e16ac27584ef121e29fc33244078f461bdc52c864910fa00fc1938d47197e06ec1e2437b85f21494497861706f616ec2d687a303761d0433542f9894224dc04182f9125e15c420389af0f321dfc37b8631127e192401f854f10fa0f44529892310761254076881705f60ba442e85e3116d153e17c892f0ae2020c203877f0dee343c468454d863626f217cc2f90a6b24dc250c647127d0be617c885d0b5a0dec3d186f705f6205c250866a86f70dec17d881686f70dec27dc03f09c7192449f44a18652234433c883a86f7020c257890f026a0ad427184a106f612cc274844a89c716b414e82da895f127453e44a186f62f74259839d10fe2aca17cc083056a15f4203877f135e1c0c3cc863108ea128440b8d0b01e61274244803f1246243c493837b05f221fc69544a18bb211ae2be80830c6211d423589230942249c24288cd121d128604188cd0736235c45b82a3040a2a6416c4473866e2342235c475091a29fc23d803f121e249c0d484170b561e74290850b0435101e1fb83fb0aa90e060df8d070c690a2e18a88e0815f02bc375828a86e3050c09f817317fd003e00b800f02090bde1cb8b3e84c70f541b886ef081503760fd84f0807f03744b1803f05ea228a106c1cb157506d65e1877881bb06d462f81b517f2258417b803f1146083444280dd05c222fa106c3230bc20a6453c40dd81ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4030867282f70584041801d11c2003c04885bb05fa253458f8905120e1ff44ba854b0a8e2a0c19783d307be0f942f88c210c7e212c189832701da223417388c7066e075c3d886450c9613f40bd41d781920a9437b86cf057e2f1c185883703a605440a78ab082f72534253849f0352132441383b3021e2f320b0c01d02c20bc417e88aa82c300744708091001e05840bd8b01158222ac4288c210a96151c2fb837707ca0e0c2d48899140a18fc454887106260a1417f889110a20814155880b0212075c0dc86d082f7007419182f5163e27bc482416185c2007417588aa803b032400780910c3a00740ed87c91126227c5808ac10a96151c1e9835f06ee0f942b6889909221924323863f184222a41898327105e05ec2d6887110a2055444886310f321e8c3cd87a10e0a0a844cc86bf05d2202c03480e102860ebc0bb8445169e06440b0840d0c3208e418741558c3a055464f41db83b60c4c4f881e38032006c0088baf04e60c54380854a83b7024429781db0032006c00882730a96191c56341db8bca151c2b6854b07ca0f7c1bb835f001e024430e81db03c60aec4c486490f3618c423a8b6f091206a4688881483c7186415288d5119e12440bb41db8bca003c0ed82a51842051a0edc5e50a960e0c2a3800f012227c419481db1816023c4c5803a83b7076c32481a883b7051c067856d07ca0f7c30e82e903b606e43cc86310c9211d424441db906203b445d41b98e0a26b4002833706c2043c186830b03f6052c11b81b9019a096a0a3c8d501da20ca021c36105b22a8c407403b907e2af4402401d803a0c8c164401d803a17942a583e5058618fa00ec0910032006c0088baf04e615242b68042801f02442978385003a003c2a58ac700762c0417a85bc801f051c2a181db09ea18fc0f1838503b613d422982c70466007404883290c92003a119c01d007622aa0f1c1db09ea051c2a1801d012216a4291863f00760c8c63a41db828e150c00e809100762b04191863f07d2192417a85a4828f00741c285450a92143431b82c508a502763258b3a803b0e140a385450a921cac2f285d90c6e076c0f2801908a62c0404e801c828f0e142d682330a96179431b801900360044229809d05e22c0400ec10502be0072078c647115102761c28091174e114c1e180f118e500ee00e8385056a14342b68451097614d4288401d870a0ad422384530076143422884bb003a03e404e854b199a17945d58b1f164a2abc0298a0e813b00741948385088e0ad401d809d0a19007615a803b003a0244325800e80770e14223845303c6051c501882d1066179421a8315054a152c2a281bb007615b422884bb0ea6212c07887951009051e1c2801d0bfa111c2298091028e15142a485e503b60bf43238b84828f0ca41c28447003a024425d809d0b7a152a04ec5430c7d00761c2844708a614bc563854b0a8a00ec00e85ad03ba212459d80f504b500762978ac7070a151425d85950ada111c229854b00762e9c23a8147026a007453584ee803b212446f897501ea027400e8c891115051e1c2852f158e15142238453085a0ad40a383e3104a03e44244511870a0ad4286842d028e0f8c048815f0a22003e1f4800f07862e9a29ac15f073e024415a813509de003c288cd370a21003e1c283e908a61cc400785e50a9618fc01d832703dd1446324897489df0e142168091056a17642a581bb09de114c51b803b001e07ba25dc451085a024415a85a90b62165c29181470a22338a228c09108a216a42d785230c962472228c385056a14d40af84bb0a9606ec2b685b308a2114c23a8bad0b8e16922d9c385056a14d40af84bb0a9610b4048803b0ba604142d9813503ba051c1f1856b123a191c48f45d3870a0ad429a815f0976152c0dd856d003213d45d384750b2a233c48f85c7854a0c5c12245b3870a0ad429a815f0976152c01d842d020a1c9409a856b0b66051a25dc3850bca18dc00c801b00222e9c2298725097604122dec647163d14d629a80910b2a20e448f8a6b0b3b191c48e4595812216ac1d682750aab301c1d64535870a111c22985af107203fc07a83290e4a174c31f45118a460024048852f00d2144429a8c830a9f192c04f4535893201a418b8d29038e3202291c3e905ee2e9a288c009070a179c502854b088e0fa40dd8317093234a2276c511026a199446a88610bca13b42d485af12963084489883f00d2302c18b8521110228141f284070a9612640dd8d288a430a140e38bc9019513b643088d50cca1444048894d09da14840e18913146e014c4404521929a147c048451181220ad40a3866511aa206c17f894d0a22147e2d5864712951446430894d054a17942b681c31226308441f8317070e091423a8497080e0ec620984be870f06ec0e38d471101051e04883850a1a051c2d482ff104a2eec5d3864b05ed051e1c2850d01220e1c288814707621476691851b8c920fa20a3c3850c76051a288c3850a1a0e1c2d5856d101e209c5dd8815076234446894387870a14342b681c3075a0e1c507880f104e2eec52e83b112fe344a1c3c3850a1a070c1c384bb0c7625f2286c5450a9217942f3850b803626a21c3c09107620e1c32385a4876318fc2f285d90cca283c5d382ff076113ee32483ac89e703845dc80f289df31ec27689050032006c0088baf141e) (ReplayFast.packedGroup 6 0x18f4383844906be0e3402c40ad803a0864193850b00a202440dd8893001e227c4388329105e226424885930c3a271c3d187990e0a1e6c0e480fd015a0ba440540ad81921b6415087c9112a01a40708b4f027e08a40568449021e07ec337889081fb0324048801d0376224c007889f1132124430e89c70f3607243d186d905421f2444a82ab05620acc448865b0d360ba4405806901c22d3c5428143027e0a040c8811302490146048861d065218ec189801d0376003c09389890f36191c07e805102f624a448e84910c6105ee194800f003a06ec189812713121e6c047863b0122187432380fd00a203b437a89b702f6271c0ed82a5119d076e007863b02f60c4c0b0801d03760244122856d0c921514209835f0c1a28941a6821b122a1174253417b88ea2dbc248848d07622052028c8d51226252c1528051138e206c23a84970761051e209848881fb0244323800f07521d1c2be80fd1295049e15c82c1054a051a07ec61d0c8e18c4079864908ea20941fd84be8183000c048817b01fa030443681270e8e0dc2093c85110b60584093856d0b1a151443583df03af0d243064127801e218442d849110aa0a94189801d0376091200bc00d002e07ba060c00302f603f4193832906260f4c0078161003a06ec04881e703ba096c06083c7024e23844a6888d1156212c48f82a501da0afc37686f30e0a059419b84bc82cb03243fe8907061a0c2c41b814d02a208e411e8cf3132201ec1b28d3c824f0244093816501e1049e0b085ad024d0596193832906260f4c00e81bb001e0244173859d019222bc0ed858d0af6252c46f888b118a1fe4481884909220cdc07682bd03ae1bb43a489ad0e0a2cd41b0830b04ce08f40b2836a83b7191c4a58479118905ee0b0801d0122006400d8905164a002c2a285ad075503f60b0809109a203f40bd81db0b5a09d20edc16113da15120bdc161180e134207ec16114261342001c01d0122079407e800306e200740f28b2501222d8c32484068007024407e861d0552076c0bd856d003a06ec00182f3101e01a432380f311be1e8c1f186d9143e1032001c0c903b60aa407e8491012218740bd856d003a07a40f081ed0376087c43b872701820bcc404806901e61e643d187a1135a1b6435f8a8504520b8443982ab066e055416b833503160f8c44582890006261210fc1db055203f424880910c3a05ec2b6801d0376087c17082f30c8e10d4542830901e510d62b6880d104a05541f143ab8c8e2cea10fc491012218742b6821f173a0eaa10fc0910c3a15b4034821f0c621e644d6836105c20bcc40643ab85060a04142801d01220eac179840d8ada1034170880c881b024430e801d02c210341708c8c881b0c8c00c82e1188213cc26843ab8192124430e856d03760aac19b81550c6208a41f187990f4232dc48189ad0d7e030417982d7104a046408a88fd035e0eaa07ec2a903b605ec2b6801d03d207840f281610376024464d886d111a0bcc413806905c2231c07e8375045a0f8c142897481fb0bcc41388e1066e0aac31489050da226b438282d7021e03f4066814b178e0ece610884a81fb032436b8a5b0da21c1436984930ffa241c06780fd169e072422442a983b605ec2b6801d03d207940dd809105522384436888d123e15ac2d58975050a0e0c1d7c2e1118d0e0e1558337040a2a9a154c01d03ca0244154885b0b560dc6323886a855315b4191801d03c207b40b0800f01220aa41f185ab0c7e1c94467801905e6101c1708c9302aa22d2154c2f30ada191c48e882511be15ac24a815503c70b8446241db82f6003c048894d03b6147c48941db803a0794007886105e6206c46a81bb0122191c4a583e305c222ec64f81c393d20dd20bdc323003a07840b08545001627b400c41618a5e2b1c048801d0bca00640b08b010c8e0bd464d4161803a1794008801b012214bc56385e7056a07bc17e85bc803b14bc00e88e102c20a940bd81c30552076c2f28ac70bce006400d801103c62c945578273038e0a142a485af0e4a0b14197c2ff141d0b160738bc9057d076e00781c303b6152c2a3863f0b5e0f9464242a983b6003c4f8866483b7070c0bd8161001e18e42a385f709da070c31c85470b5e16a42b685f702f600744708161054a076c42d891d06520c9c41c887b01da071c14289b5040a234a0edc161038618e42a385a90a960d7c31d831302f6007447082a50122076c592886b07be0ca4415864b05520b0e1a58488855303b45d48b2883b705840e186390a8e16a42a5835f0bee0074470809103b60bfc02bc31306520c9c402882d1092015c0e382850da62b420edc2ff01da0c4c15282bb0dda26b464f832705d621cc46285211019070e0bd801d11c205841528091001e253458f890510da152c2a3835f06ee0f9448f81db06720cdc46382c3038628dc56c8d25111a0c4c42581c701da0afc37a8a5b136e08cc06480ed092601a45118b4f05520dc2161c01d012223840ed8337118e241458f854b06ee247c1f2854702f621b4007894d02c20f8c4ba8c210c7e212c19380ed111a1484119c2e9104d076e00e8905163e152c1f287d7003a241458f854b06ee247c1f2835f07a60584007817b10da2534470863f01921ff448382a506520c9c425888d01da071c15f86ed0de61c145e3830b106e05440a7823d1322)) (q (ReplayFast.packedGroup 6 0xbfc40d8387193234a458d41738b720e920b0c37b05f20e62095c4170199034620b856708d60e5c06684e909120efc1a18c0c819b06ac0cf84c2817f053c0688166813b037c29040598e3a1d8200ec2f70c69005e04182a505761bb44d683350a26062c67889d1066602a40ce400f830a12c436a400b80060bf400582f50005002e001800f0016227c430801709da165a00bc00f02c2000c3328c21107e0acc489854507ca0f7c17f87930c7e206c605888106921484306894a8017007400b81df0016000c0b08091140a0c9c64c8059164a02fc435400b8006058400e85af0566151400c800a80b3005c0b08a05001e01642a283e50fa101660d6800300120a9400b832719320584502801d03d6077c0dd800f012215b42cb839b025605cc0c3809d05fe1df465487b91022042440280cd00b220320c3c407065d02760c38c8309f202720c3c2a5062e03b415f86f5136e11dc15b41738e4a247405f80188257002415284d501ce0af437686f50de626b452d89b7044a327c0b988d2819b04ac60d80cd030e12a20b9c06909261eac09f8229087e23b40b981ff0d1106b60018017064e32640b08a0501222b0445480bf8c96101a00bc003001202440b0801d0376142c1598017113221c44288c21105e02fc2a2863505d60f941ef82ff08ea224431f880b069201a4070860d11ea22a408c864b161d02fe2b685a90b2e22a4142838300af0bac4484017803a142c00b816100ae002c2a282b30006165c1cd85a90ada003c048800902c200740dd8c21035a0bfc1758633006202fc15482c110f622d41428382855320543dc8811100a203440e831705510b0607382a5057a1bd452d86ed135a0b0416941ad8b2e0e6c152884f10560c5417f80ed057e1bb44d6880705d618cc4298031066e317443140578006024400482a50106007428582b307a605840dd81ad00ae213c3e0885710b6308418a882b01da0afc37686f5135a1c1452d89b705fe0bac403885309260cdc19a80c7166a0c2c11c823d04ea07740ca8c0e80af0074007800301220024152850b056605840dd8057184220b418b80ed057e1bb437a89ad14b60b4e41680ed10f60bfc40480a105d621cc64f85a305f21b5202bc01d0006024400482a50106142c15983d302c206ec18a8c2100ae20e407682bf0dda1bd44d6870514b626dc17f881505d622d464f833714c20cd42d1830b178e11d411e8151169e077202bc161001e000c048801d056600240dd8a590dea296c16085970b460bfc17585450daa0d7c1f283df05f218fc1a4860d0c96015c4e088248583296437982250dda26b42ed8c9f05fe15841428ad105d6203215bc64b12ad0ace001816105a50326064844881570324055426581920992158c0c91a850aa60648558842303241084025819200920bac0c902e90a26064843a84eb03244c8422d819233a2105c0c90415087e06488ca843703241ac41ef81922f820f6c0c90d6507a6064898483cf032435a419d819206720f2c0c91681078606489e483bb03245b241db81920f2a0e4c0c90cc505ee06486e682cb0324347413181920ada04ac0c90129049e06488fc8227032439740c1819219da056c0c9147900d60648034810f03244e2405181921e42001c01d0376003c0488003018201440568625010e19945d7890515820a942be80f1141e049c0898798824f004400d8019001e1994048864714fe2cec5708724822726b464f82e915f903c60738a3301e5021e02880c1001e058400e81bb01221344078808718421924470894d104e212c18b819715ba247c3a3827481fb29bc4a6408781e2058402884d1012202b4060801d03760ba432488e1118e327c37d8989145229641e280cf111a212c0438b79151503c60b0805109a2024400180f0815b01440018161012203f426880f102c203f42fc805109a202b4060800f003a06ec048811311c2253448f82a5024e30844258317057e1bd452d89c10465049e07382328227192426840fd803a03f404840ad803a024405680fd8032006c482800b0c7a0eaa056c0510006058404884d1015a03c632488aa815b05842fc805109a20304007801d0376024432488af09a223844a689070ffa231c48f83b300b30cdc2458317078a03b426f8b310dda1bd43d68ca1135a1c1452d89b706c20c344e0844503fa05341b2878880a3030410c800f0006058400e81bb01220c4c19483270a160f4c02888e1129a2234455884b054a03b415f86ed0de626b43828059118e327c19b85f9061a247c0a7816480b3003c001805111562384152801d03760c4c194884b129a03b415f86f514b60c9c44680c10432142c00b863b02c201642fc891f05d2209c29087ab05c625d40c784130682129c232848880b30ba4007800300a222ac47082a5003a06ec18983291096253407682bf0de6089437a8a5b064e223406082190a16005c31d81610122209c1a3834b00b20ddc3a3854512ea15b4142833f0c9608b40fd83fb00aa0b7c09884a680b3032407687fd123e1cd429087ab00d20b8c32a8191032a08a43da82030d1d014600e800301820864193850b0122014402c874701e1016600180c10192007410c83270a16014444c8593001e227c2488329105e21c43e488951126024430e89c70f321e6c3d0870503921afc07880fd015a22440aa833707c6) (ReplayFast.packedGroup 6 0x21cc1ad80291012188c279888714d21e8c3cc89ad073e0cfc43882e511060d6c0e688730c46143416342e5839a21cc08c8b6a858f133c242844f17320b941f380910c7e0cdc18982c718fd0cfe0e6887306b600a44048623110e29a43d186f70f3226b41cf8679105a223c0e6887305560d6c19b86490316220c24284ba8053223c1ad802909f503ee31f8c95089500a62fe802906263302014c02910e203ec19f835a805300a41ad81cd10e6188c3178003110e161c31887a30dee2674067833f911e192419f4029873e0d6c23a849d092e2024014844b00162e641ef84be80530d6c24b83e88047008c0148228855f0abc65641cd80160d6c26b82e110e20ba440480e701060b9c42784a5110e28bc0e645118b262ce2286c35b0c92223a27dc6471115129626b835b092a129226bc4d705c221c2279c35b09df18bc00144d79102223c26b84ed89f60d6a26bc35b010621ec173884f05d2202424e89c70f461bdc00588eb09ad138e447864706b5135e5578875054a0f1415e882d019e1e9461044cf890a112a264c4fd0a020fa40858417093d130e26b81128953101c55744a585d22022069c0d303d111e610282d688cb128c1758b6686b72234264888d1632223417e8465105a0ca423c800b110e12a4427835b11062f1444084f7012218fc3258ac886b7213c1658887111a11e409a84a510f62f4c44084a31a3213dc1ad84e30895129644684a913b61292232c4790016221c44684a901be119442788eb0bc61bb437a86f3135e296c112899f1382119c43d88830bea276c4cd8a35137217fc44544a9911a130c17b8881095210ac43d8465109e11e4005888717a6132617a88708987130c44684a9085621ec232884f08f2168c17a888710e22f4c44083e9187a2782261c88d095210ac43d8465109e11e40058887155e101c268832310e22f4c44082f708960f7c16144a9911a130c43a84a905ee22041bd887b08f2002c4438c8f155e14942b984d118420c4c191882d10e2037c17e88eb054a27da261c88d09520be4441837b10f60e3c17b88810b9202ec0058887159213944d886b68953223417588730c6a15b425484bd8016221a254c88d05fa213c10284790a5e12f443d839b173612a225ec88d05fa213c17a8871039e11e43e2839f04ca0eb44404145804a051225dc1a507f212c62258b9907be1222254c883073e221c23c8135111a0bac17a812f10e22f4c44044a59116192c447447990120bfc446446585fa2232215c37b0cb9031606281190855114603e807b02eb0aac0ba444985e221b221dcd23129910d618a81d513ed10a601e8931089d1036005896a87c71bd437989b7133e2a320cec47701da0b32039c5b900e6118c0ce43e182a205340f043a98752236a1e5c96d078f191c4b441a7854a069a1dfc5250ae62baa1dac96d0767192c4b443b1990621320bac83702e90eae4ab895b1826254a1d4c53b106505260a4864d0c9625e20a4c975026719244bb40b9889a30c404c80b90292272425282e902650e9624e83ad12390e1e2038b3a8707071c2c9824486ef0eb44a5437183f615b42f785510ac50d9e23585a686b3042c20b848886870fe41e180f91392128432f816a815302a404343418c8e212208ec429023a117a081c00b11b503de07b810304b50cfe1e1844e865f002c42240d98232045406080350dd20362184c2ad15260b5408881fd0cb50b8e075836f199632420e8c1d115990b5e041867c8457018c11542d38b6a0e9206dc0db0f450b060ea8b04852b05841bd827a82af0b044a682950646055c0e1cb5703850b0605b8295852a0bd44a642b785560dac18686cd099e1c442844295852a252a159c14f02a209d214ac647129d09fe14a8a70836f06dc12c4227833e06ac05141c389a219920cec417077d061e05b894d040a15f410c861f1226061c4a38599033a271c3cc87a30f3626bc36c8093133617bc0e1860704fe0a6411381cb1101070e2e485e1196a22020cec913016e253423a849716de206c0d4819d091206b62038664833b104c3324187800602de4a782eb05fa22ec4308187016e1bb44d68c9f11a902de17e886105d622ec0c3819d054602dc31981ad03860ae41598cdb11010ace0ce808305d622ec17e8861030e02dc0d684ad12860a8c10282ff1036046416c86ff0d2e18cc0e182b906260acc2f786fb01260a6430385c90bba26e44a342b3933632644a341c38376071c0e78881128e29b42ee83b50d3106b605b863305fa21840ce8913035a071c0e7888117ce251a0d6c187033a0bac45d82fd10c20bfc40d894f038606b205bc187033a0bac45d82fd10c20bfc40d89e3128e02dc489839b18662e9454c8942816f17f45f94033882e0edc1df80b70065061e2df819d05fa21840c382ff10360bac45d832106f6058417c827b0566251a141c2f90c69061e190818711020a642f08a370c1a0f8433241878b7e11d417588bb129e235419b82fd10c20bfc40d819d030e244c2fa894318ba1bec4c48a58830f067418a82fd10c2071c17588bb129e0cdc15182ff103623bc0348187128e343c2c586ed0de626b43828225133e0c2c3f38283049202b41b385408567244c2c5806912860e6408c81eb89e207ec0efc2a3010627ac3b941c3866e23520d6c1c31429067617a889e830f0bd444f82fd10c2))) (q (q (ReplayFast.packedGroup 6 0x72c2c586a50d4e1aa40fc8093044a047422f88970c2a109c08b81ef0a790b4602b88a90c5e22b410682eb11220bfc40585bf0946228408c819d05fa2144034847505a2050435289ad06010b4602b88a9041a16fc17b82ff101606741cf8197105e0c7c168420d8016015c454819d073e08342db885105fe202c196889f05d6224468c8cbc865b015c454820d0b6e214400588a5070a072c1964385833a002c45282ff1016015c454820d0b6e214403482eb0e962242196c32d05fe202c070819d0926015c454820d0b6e2144034839f07360bac3198891186622846aa8057115208342db8851115a1a944d68c9f00110cb602b832c841b083417f880a841b0bac448819d070a0a0c10688a0870b04d402b88a905d6224400588a5033a0e7c1c288a11a320bf444f8851160e01a4417874b07fb072c18f8b86870b0bac448819d041b30cc24b40bd8eaa1c0c002889280af06741cf83fd00ae0bf405e85a305d6058417b827a817b06741fe80bc80af0ff40ce8057017b0834452405785fe202c0ce839f0736015c44f82eb11220bf44288c3311420e14232405785fe202c0ce83fd017a0be445082fd10a230cc02b40bd85fa22b417588910be2189442880bd09fa224c19b8c9f0dfa191205ec3fd115a067417f880b05d622444288c33114201a4249839f073617f405e846d07ea043c417857901c233721fec64b11590c0600288e0833b067444c84b9113e12b4450842106f622b428083fd10160bac448878d0e9a266457b882f06522e1c63a400f86020bbc00743fd913213140ce4373853200a2106c3fd081a0bdc44f82f9114210841b9880b08ea1074615874505fa267c428820d157e00a220ec0cf01c220bc19481a51691103617f880b081a11a420e849785fa2142234c3e9157d107603483e90b0600a42e8828503961f9c369809317c9103617f880b113e0ff420e863f15820bf42f58851081a00a220ec89f05fe202c193802905fa2144206c069050a2c321fec407158102f6250849f017a0d2c4e9841c833b22643578899033a2a1c452419d85fa21444548b7f05d62244456862f07fa1dfc3818c9c830b1c840ce8805109a0614324884a8807105c2b384e887070c4c193810d00510d9e193802886b70c8c193882f1a1e00a21a1c67918950ab606f812884df17342ea817a84b710942118274841709bc2ab41cd85d6214a0aac57d02a9070e18c8bc7106e0aca0c9c0830b1d03fe37b8093152103d619481010386027c105825b034a064c07f80f5039a24b212dc6491241082e0808555038504060e1809f0202247c19482ad0759040608081c3013e13dc014832905fa0bac005863f001222bc2e483150416096c16cc4b9132d096e42d8c771231082e27b83290c7e06fc0c980ff01ea1c9412d801b07320f9c68141018386040410584f706520bd45c3800b01f504060e184f7013e22ac48f810110be114a105c4b905ee0ca416c41c38416252c4a780b7129a192419481c28417027c014820b129e244c323894d0c9610aa105c00b128e055c44f8c150eee1bdc68788d4813f00a404f820b0686027c014820b10c202dc17a82ff0016252c44f881b11d60a1456886d313122964004434390c2055c44f894d06522fdc4a581c311aa125c18a82a50705082e17e820b05e2227a105c94d05f6206c0058947012e235204fc329073e082c04f82d985a202440c9810118e90b4627b8ac30202064a04fc39f013e064e27b800b1a41027e10584f7073e00a404f80910012002c31f85c90326006c1f385df1a060e6412d82d10de6343c1da42d1933e11a42a7425b89ee18fc00d83e70896177c319868a832717241528029062a03d407f80f9019e32e412d873d093207544de82fd0dda1bd43798b25005a296c112899f196a01a42c58bdb15a608a43f38b3d03260984108409f841600a4168840d0c9a027a168cc0905a2161c2c18d2312e90b4668789890f36020c52482ad9a460522127c5e9118d08be0ea8540841700a427b81a500160d0c0e68baf003600644f0801105ee1dac168810117d2283c04b8c28839b13dc31f89d30f4a0fbc25380f50cbe05b20aeca690f36266424e80e7049d0366043833d041500a606c835b00520c4c0488649045d03661ad80910c8e2b22014c02911020d6c06c848d092a20240d48475092221ec44786471116105c254848881b3223c0e6887306b6036443884bd13ae213c271888b141a057443d8649159205ca0aec15d109e0d6c06c88710052220400582fb110e33f4404415d86b600a44408491039a21cc06c887113ae12f206cc029055a14341ad8881092a073443983230c46002c443822f0b92036443d870b14d206ec3cd8999132a093a06cc00b110e07344398881073e036416c83230016221c1ad822f05e2213c2c481cd10e6188c0798799135a05741f58aae82bb0c8c0e6887316d6057216cc10f02320d9c44140d981b20bc4427422f89a22aba06cc35b039a21cc311857d01e61e8c36c8799135e07e44d6879b092a21dc3e28b751336036408c878d045e190c44742ad85e6202206cc5890c4608144cd8ae518f20e4438c83090cb60ab413781c105b2134c06c40298052223a095c3e902560d62014c4ed10f600a428d835a867f0eb4005867a85cb1b240604029805221d2163c4530f4a100c1644029839a) (ReplayFast.packedGroup 6 0xbf440382070856168c40a8c571042174468786f3133e12d4117881b06be08861f4844a840f04340a141219052086c51b80290446202c1158313065220144078121040e0bac17e834b044212242098a0e8443201c406881505f20bdc40e881b1816272c11086d51041081e20b837b0585048610d8223101608ac40782a5062628dc0148827000620840ea8121100e162452c82450dda1bcc23a899f040e105c24480cd0a4a2884693842f075a206a066c4170ace0332103c21b0446202c090822b101e209c51b8029100e29644c4879b0de6267c001882103aa0a941898589048a11d440a81931036112c1038b9906be0f9c113834d082628842d08608824320a410d8223101628dc014800310420754413822b101e0a9418980831a1e1bb437989d9133e048440a8587048a124440d834b040d048614e84170b7205cc30585c90bde048406682e7094e08a4406422b8436311a111c323188d08860e381a70dda26b4175880d066e285210ec2a50869086e2038a0e840f11d4244835908262e620e2ca390051050e0058820827f0ccc103874281c7254c4508959117a275c43140d382160fa460e4085840a08642b6800f0b1202140698a9b13fa25b43248417019a038c08ec40717d1038e32484170c5e07041ac84a71042318c27e81190f1a1d54381800511b5034e277800e810b003c10281fb001616242b689fd05b6254a007c11d001e00fe17a8056801f07140078205023a15b401f8221010a039c14180b701c623bc2d1868b0bea11d41c680d3128502160058221038a003c08e8223043a08141008a290dea296c35f89b7010a23ec4a3827b091e254c0a1813f16e22b4c2fa811110f207a410d8918810b087451486f3133e1bd44db8a5b038a003c09a811d044608040248585024e123c5908143027e32ac1ed8b7115a6065c08881dd026207a4293868706de14fc33985cd010908860e2800f023a087410282cb04320884141822b14510a0e09a8c6b01ce1614093422b8dea296c10c82cb040a04740e28221001e088c2b6822b128e09ec141895284f7046423e813e84571bd452d800f023a088c2c5822b08ea0dec17c87af027d08ae08e856d0c6908a627e83370c89049e05b894a807f0714007811d043a15b410282cb0432253c0738a290dda07e4093822112da16142c589771242105c068837b019a00fc675895a84430a542d141278dea26dc35f8a5b038a253c485800f023a088c1028201091e144c5b88ad3028604fc4ad8879024e17d4490821b91da0d9428b83a6838b04742b6831d043608142b681fb0389034e1518223023212dc3aa82a117de034a10dc11d040a06fa0b0c3810d75003e08e800f0436081417f88250b2206fc40a400f8436047400782ff1049003e0078205023a0b2c2c2864b05fe20840b085a2801f086c102811d12ee20a42c2800f12d9086e08e82f503f6081408e82ff10520b2c02b85bf02c208840df88150f86086a110c56d05fe02dc278838d0442207455b88150016086a110c501155220141948cb082c308640b0837b05ee09ec40a821b8b16208208ec56d001625ac2c2858b12ea247c08e80290532178461c860c841b108408c818b08fa239a0e0c417098104764bc88e1066e0474455800b12d6162c48f858512ea18a42b6820503f60c8c691894d0382241416d84f10ac613444ac838d0bde14045ec81d18e9e19120e0c00b12d6161456b8974823b002c4b5858b123e15b410281fb023a0b6c4ac411d840a25e4005896b0b0a25d42c5891f0546091c3148907044208741008049023a253407a8d230992212c189854d11c21bb437983370e0a2764147830b0c8a2f1c228823d02a209542ea872c823b25e4005896b0b0a25d4102858b123e0a8c483822303fa012421684210382083451681d10a0204743aa86f71a1e238208ec62917b2047420041d1882e06a423181d0841b11d424084170352074624481c9880e24120e0c42d104e03f408c847d0461066e4ec81130e5a072429686450ec2349c22d850881c7252c2c8891281a7088c09f819b01c6034a01ac585023223cc102820d0da21bb411581d1043600d40e08229026e178c17a88a08437149431585850c5e17cc3bf870314c22382106c2050a5e04642fe89af075507fe3158be283bf077c67086fa835f0a9418b8b30833b101c1fa8a0282830aac19b830a824b015c455849b092a227c24e83ad11310356092804f0d3e14ac0ff871d16b502f629581ff11c5015e3e488ad033a015c454800b114a08342df82fd08ea0bac42882ff1122202c0348141017a228417c8b07105e035408a8111001206bc1fe8288835f0d8c314858b0df61c8c1b08a61153e10240d740d58c5e22b402b88a9041a0bf44288141033a002c45282ff101616fc05e88a105f20bac4488475112a1f244708069000a23d437d86ff01ca035414486950382184c54f40bd833a002c452814106c622b402b88a9041a0bf442882ff101601a42c582eb112216fc23a87c9023210844e680e501aa038441780bd0f1a141400483fd084204641558337000a2ecc37d821b1332024c1ec843c817b22b4175889105fe202c08c80bc8283067445680571152083417e885105fe202c03482eb112218a42df8475001622943e4889f05ee128c450850102320b4412383010282065c07a882e8603)) (q (ReplayFast.packedGroup 6 0xbf40e6845700160bd402b883d008218bc1108027123222d418d826502020962110c45705ea015c175804105fe15fc0348271090e0e3c2928bd3161602dc1af82f704410a26464886f186624820e6c2f500ae020c175800b05fa01042fe8289024e039c21585bf05f219a40e687e90525073617a8057051210ac020800b05fa0e6433481cd062a00220e6c5fd0512049c17a805700820bf4005883d130e1bb44d6842b01ce0c84175862f08fa108447084f103f60d840e688c1179e22d2149c8c912da24840a2895a85130bdc2df403385fe00ca020c2ff008100ce1bd8032830710cc30d403d807a0e24209840f0306122213fc27f11c10a0e5638c2117d109de0e3827685030bfc015427f839615d42928205193e0cdc15586fb0dfe0fdc5ba8697146208ec346427d8052330a13cc317001109de0cb831b0e71009e45a8919122a046410280270a29008e2ba82650f72008a138c953197620820a2c48708420512132c0e71622012c0e7826484db0efc4d08a2884bb005c43540e586de0394338425990721f1c4024247823223d2115c3e707d6112a014c22b005103ee12380fa81eb091c07a409f848e027a080c2470201095e13b8028848709fc01441b7836e00a2117c3d10051088e123850a8417091c4d54203848e28ba0b7c16f005107e651b802883ef2ab401441f3848e291a0f1ca050051066e1218028831b091c2f6417f852600a20aec24703e50226123808882930964014413f8bd600a2099c2570051047e12e80288177178401440ad864a00a2053c7050385005600a82f31049005600b886b1296005430f857d01e61e644d680bb11be327c0f14015802e21ac4a5849512061fe417088c50c46002c4b48a9b01e61e643cd87a1135a07e44ec8b750d7e02ec46f82ab015a0d8419b800500c607ec184818b021e1c644ab8395153e24741de86a1002a1592043c06316a101b64d7826d0502080c1058270804f1bb44d682d6802f0bf40a4815d0446005c424802701be01b2013c02700db0bec412402792ee0bf44ba88df0556005c424831705761bb44d68623004e0cdc1b08005186e043c4ab83a5090a0aec4c4879b0dda276431883710e2a1912013c8df002e212417e89750432240c3fc894b02ba188c155817f05e222a418b80ed05761bb44d6870513b2047c0ad8335004e01b44bb833706c230dc15b83710c8901b6155833305aa099c1854027855603b418b82bb0dda26b43118335018e056c37a89b70d3a137c50881970d5a05a41d18027014e021c036813f0cad047e17e897502660bc445482fd12ea252c46f815d0556005c42480ed062e0aec4c4879b0dea26dc376817f0c46240c0c6895708f610845128b350c621d6c4bb8705135a0cdc1b080050282349c13381b1023e14c42e2819a831b0bc4454894b11be05741558017109203b418b82bb0dda1c144d6817f0432115c4bb833706c200140a0830d04ce2c240a6814f0ccd05fe11182fd12ea252c46f801710920bec412815b0016139a0aec2e71189056e04186790147262c079401785fa005c0a481a4802f0ca446f82f111520bec412817f1296039c17388c50546057c17e87f901460d3c0ad8a0d062a331c00b86ed12ae26b4382897702920cdc002845d061a043c0c640a38652237c17d882505fa25d40bf894b092a0bc4454808305ce23140af87f906620d140a483f50c7e002c2e4896902ba2474117895708d6128422e80a3159209e413e831503ee15a2117c0e7054610840128b8b1766149c265417f885a05fc07a422385e222a20bfcb4d02fd086e17f8974840f183c4ba87490dee331c2b0400f8b9205fc007884882ff308459d400f92ea238415283150baa173448187f905fa21ac17f82eb1a1e209446286ed0de60cdc4d68705044a0d840a081c3001e09245ac417d82fe05f2092c1251015077640281191081008e102899b039e1dfc37b87030db2008c2f14185880e2aaa05ac157113d008e01180aa80c303845a7843f0eb6136c0ee402b843608bc014880f040e201418c8229101a20a419b800b104200ac40d8bbb0446202c0ea81b9104e0bf45eb88071a320aa4400839906421bb466984f0805720a4090802b0c92209a015c121040e201426f822f0052203c18c8229101a0aac4148337141e0f4c00588210f72204417e88070396061440a848b06c602d45d184450b9a1cfc3a4870508a2070c030802a816b03b405a418580162084117802905fa201c0e58a0f0bbe203c1038805063208a440682ab024216d44ed8411103a1a6417a81851015081e50782071a9a2092117c829141e0484601822b8bd60c9c14c8277146d08a60dc82eb104d086e41282078242192c41441f1865600a20dcca1b0241050e15589a28243010441381211431042630a842f084a108c26189f680ef12d44d08d0e8083050c10d804100522fc450240418436010417b881b05f220741bd8815141e01dc05ac2f5101501de090882503aa1b6c06780ed100a30840d2832914e9010610d82eb101a08a42158207001602d417a880b0546208431f880f1052283c4e983ef07ce17ac244844b005207c40d281ab062a343c08480770dda01040dc4229840e002c41082eb101a0484412821b0c7e203c50782ab0bd60bd4014880b062a0432103c32700520c8c40582eb115e203c1898121104a) (ReplayFast.packedGroup 6 0x280a01dc315054a0024425842d011e1e8c37b803b14ae0bb441540a18016028205bc5ad0cd50286050882b05ce20cc04f8849108a0024425808f0f461bdc05b81f91a1e20bc191863f0bbe280a05bc0091096028404787a30dee211404f8849105620cc05b80bb1a1e040205bc0091096211404f8849014202dc40284951062023c3cd899909aa313c419861f0f3226b419a87a30dee1c14155882b053a14942b888350f7a21341b089a30412108c06e810185e220ba06ec2ab053603c46638d0f0d6206ec1898311046e04ca05bc2fb1055028604f88490012212c050848d092a12444028839033a0702050c84d1066027c4248009109621142b8861f02aa20c405080b7005a0ba441781b9054a03c205bc8450142002442582e1105e0a9418a82448143073c170882e813f002450b884a80130bfc0044023933e12d2004c80505fa20ac17a82eb00ae20c404182a300120814011883904b20e6c034809f05f2028407384931a39028617c883f167e12cc227409f804a0ec2011c84d05d620c400482f500ae009442485f1013e0cbc1cf82fd1056008c1d6883e813f0094641400985d620c417a8057100a0bf44158009107e027c41c85f5085621045e2832e813f0bf44158bd3065d002642682f500ae201417e882b004a21240df883900d2027c325884510720bf4415802510920fa400480a1050a296414687e68143078c09f8a02813f00942cb816080bb160c42d402d805a0bcc015402d813e002c02e8157012200940148905175e2fa400d80110032187424a85890c621e6401682e115f9027e014804280bb07c404881c5004a1472021c2f1164900f66768cc6804b009401e804309ee07e2021c03d004a10b43178100804b002c01e805d17ae0092013c337173d009601e82ff05d6009417a8057004e010c40688b504ee31540fc4043807a0bfc1758043004a0bd402b8027013e20844b689531232037c2418069048e002204fc2f500ae009401382ff0056037c2f186f514b6119c050891480c7037c08c80690461017601e82ff05d6010c01282f500ae0bf44028831108a1e5c0ee805d04b220e41cc832100d2162c0f5405d85ea015c01e80250b6a12e40df8525040a11e41ce857503bd010e4ed8d18807b0a0431788e10bfa009c17582f500ae0094093803d008622bc04180e7091e017466386ed0dea26b43828a5b136e2da4530833515a62c840988a0b01220cdc002830d0222056202ec09105ea015c31788e1062a0bac17f8027004a17f4093803d115e010c031805d066e30bc01282f500ae17f464c81f9050600a409c8019155600445e989db0e49017617f802705d60bd402b80250bfa049c01e88af0086018c402884d066e30bc420805d062a276c64c827d17a6211202ec805091e039c3de808300ba00ea031c08306260ca4402884d0f7a00ec073848f066e017637686f50f5a26b43828a5b136e044408a8a6115a62c840f6404398820ca4418403d85fe00ac17a805705fe302c2fe8127004e18bc00588e1035e009c0cb848f09be009417a805701060bf4175862f11c222bc18b8b450d961ab414b86ed0dea1854022806900ba018c353869d027a05a40b38b8100f200f4021837304fa0d9c05d85b5036e181a021c705107a08ec18581b303fa09ac10f403d86ae0ac4344402580160bf401e80b7004a0bfc1758d1910c6201c013885b0932214c17a80570086065c06f827909b9010e4158447013e07e201ec2f500ae0bf443382ff100e009c012885b09320bac42982a30106039c01e86f50de61bdc4db899f0b361d9c61584d5105618540fc8329107a18fc2e48182807b0bf417f880705ea015c07382eb10a60a8c31785fd057a0aec41e83130c1e309a012c02500862a1a012cbd705fa0bd402b82eb10a60bfc01385fd024e276c403848f01ce0a8c3e088630e420094289831308ee00f415e40438b6a0bd402b82fd05d6214c15187c105fe201c01385fd08ea12e4256812710c6039c39080250a260c4c23b82bd0cd600f641e8c26804f009c1b9803d01760b4a01ec00b05ea015c17e82eb01ba214c437804305f217f401e8127008218bc2df839b08e2043c0978313060a2f32097c4c71649037602182f900820bd402b85fd007a049c07382eb010603744608919054601a424985bf0736081468e40dd80860be402082f500ae17f401e812705d62f4c45a82650b7d010e02082f500ae17f401e812701ce0bac04182fd0cd21fa4021886710a6051442d40438082009c17a80570bfa00f4093804317a609f2021c04105ea015c17585fd007a049c04180e705fa19a423e8399118224641518c33023201a44f3832101b900f6013822e806700f4225402785fa073401385b50066276c1ce4027839a0bd402b82eb0016010417f839b004e08840218919116a2454132812f016d010e110802705ea015c175800b00820bfc2fe8043118222f468c8bd3024d010e1108027039a0bf400582f500ae20f4041804105fe0a8c10283750da21b4c4d68989030e010c4ad418785ea015c151839b05d6010417f812f030e039c15e4221804e073417e800b05ea015c41e82eb00820bfc2fe886710a6216c4318d19024e039c1364027839a0bf400582f500ae20f417580410c5e0a24013886710a6216c3618119020220ac18d80df1a362382013c2ff05d6)))) (q (q (q (ReplayFast.packedGroup 6 0xcec0534033853a05ca009c02500262b5c482840709a2308400181f906260c8c004896b11c206dc0ea82a5006606a40e08147123e11d41e1894d01da060a019c025080e000c4b584d1064606dc47082a503f20754610800906260f4c3fe89070122048406f82bf0dda1bd4379870514b626dc4cf805f0066253402180e5166a070c0bd833706720cec4638131169e17a2021c40703f20094001896b03aa0a9415f86f3133e017c37683d30ffa241c23a84930212051c48f8d270a4a0332019c4d111c2308400483230626101c0fc80250006104c1e983ad123e010c23a8147006610a41a684710c1a18241cd855a808706dc09080df054a010c0ca867e80870094001896b036e075415280df057e1bcc4cf805f0dda1c1404887fd120e17f4053833b0085017e29385cd0a71010e053833902ca1ed432a40138122009430e81c500260864021805f00e2000c31f831306460ca41a3834906962b04452882f112a1f2444983d30826051c04b81cb094e1834304847502420c0c27e85ef0c621e643d1879b13b21b644cc80930c8a021c08b83390676078404c889f021612142cc850f0aba062416f409981c22cd2038c05f004a0fd420383e90036004400c8ac10646000c179815d020e0b2202fc1f9080e00b45604043802608640e280910c3a009415a805f03f2002c117836706e60fd4203819d030a02dc5f4801b0022006407681cf03ea0e2c1ae80db023e048404580b305d211cc04d809915fa01c402189ba80bf071402f83130636067431f405f8026071c0e280910c3a034405a80db00be048206dc49501e6039c1e740b5804a03d400183a880bf0ba402f81a9016a101c5d740d18026071c15a8219054a091423a80db024206a406880b5080e02dc00d80110032088c5f4849118b61c9206dc2a50026071c048861d01e2038c06d40d18a5e0ad40098091004a06a417480b5080e0fa40c280b70036004400c8afd09221c9419b8b9f01a102d623a80b5028e12440e6866481c7004c0e2815b00a602dc31f834b016902de1f481ac816b051c24484171985029e1858bc704720f8204bc025080e000c0fc83d30432024430e81a90382051c23a847307860ba40718097114a22543e48893113202d4448812306c6108415583370b9a05dc31880eb014e1e6204bc20300bf22bc12240438922330a009c1c500260c8c268804280270714048802500260f4c203841309a2308400181f90626002404b88a51126214414e81730c1a22642cf852513fe0484092805f05ce1f2444a861d112218c419b82ab0f321c140a0823d0385025e0128013080e000c0e28c210012134418981f9082602dc42a883d054a025c23a8244812f0094203800310ce07e40a381a90242025c0ad885b075a218205bc1f9004a000c048829d02e618342cf82fb0c3a04841a189890f3618c4257847516de246429281d5059d004e5928ac1053a07140b98cc30032004400d80910c3a06e417d8121002612bc3d1879b0dee266405b8329175e19e400440b7853a05cc661863f016e13540ce83e9035a2fa40708a8e813f0c4c194809f133906e614e81c50036004400c827306ba18f42cf821317d2183457e841b03ba0bec0dc41dd837607540fc836707ea1af408f41b98022006c00c801301220484151861d037203c41178664838b024430e85fd0bbe02ec563801b002200640ee8121002607140ef8b0303d22c941788b5303aa0a8c0dc41e9812218740ee81210bbe004400d8019002607140ef8b030bfa2b1c318870f06a202ec2ec85c903961be40dc8ac103d22d5c3858bdf1986034455541e9803600441f48291021612140698cc31556033c36f8069048d06e60dc82c083bf177c008801b00320d742fe8ac7017617241098b2503960b8437c8b53037209120e2c5df0022006c00c81dd002617f456380bb0b92071429481d5164a0bc456041dd8bbe006c008801904e60d742fe8ac7017617240e68b5703ba11d423d84911556330c28c8403082e01cc1dc8b030a4a2c9402a8aff039608141e641dd8bbe07741798ac083bb177c0e68b570036004400c827306ba17f456380bb0b92024430e81d50e16071466184170ace118c1db41cd87d20f0c4f041b981e203720c2c4d5033a06b40c281b91209071630f8bf483732b6c56041b780ae22aa0d9c1ff0da1069643681a3804a09720c3c6150a6211020c1c363057e27dc37a8615136e30aa0b0c08314c504a6076812882b31bdc0d34155827e2c920a2c1db0dc101de03b88e0827b170c55a413983460022097c13f17d1045604880250203192c12e40f981f20022056c0ad0011037618d80db81ea0022050c3f90011023604684a6813f037c0044081850a071c040408f834a002201dc53b039e0f12004c84d0012212c1a0883300162114004884b011e1e8c37b835b007620fc5018447195d00ee01d809f064620ba04fc32f007620cc004884b06ce036c047403b8142027c4248833109a037401d8831020220bc20f88450012212c30e8835011e1e643d1879b135a1b640028361022a04bc1798804825f072c2c48495066a04440438b7503d10456178882a82030aac19b80a10012212c41a87bd062a023c3cc87a3135a1c1437b8361028220dc4df8ce7199208e459b8b088077027c42480dd10660b8401d882e81bb07e41b980bb04ae) (ReplayFast.packedGroup 6 0x3aa00fcbe90122007c268864912d600941d9401f86ce236c19b80e5114a05dc18b82a501da0f4c47d87f1021e101c64b87ad0dda1bd4382830b178e05c441b823d0566029c00f81d3014a0004044866d06be0d941f883fb1231043e07288a5062e0394452864912d60cdc47d87f1192e1bb437a82ff0e0a1a74410817101e903ae00983c681cb039417a80eb12d5039617a896b021e0394048410f85ea25ac326896881df00941da40d3804a0fa40af408b85fe25aa01bc149026600dc04540d195f2048c4b58583123d01d60418630807300e40c4406f890a05b202dc10f01dd00e601c80e280ab0cdc0b9836d014d00be19b80a68053263c3b88bd4801b0034048401b91c20c540db400d8026016c0068411004a0702006c00d0c72016c2b381d70019006631d800d80b6159c00d806f001a00a400c84110bbe2494069863f038a16841f283bb00ea0ba410b84f08053006c037805b0ace006420885df02ee034c31f860d0c0a0f9402a83728037016c57080250ace004c00d84110bbe05dc01480d302ea07143028055042a0edc1dd84f10e0e00bc0fd82c90c9201ce4b5886d11c2231c06681b680ab17bc08e805b002600941c683970abe0152037c11d00b6159c0098025025201bc09880110822177c0bb837901a6183430283730bde13c41c6805580e60b8402a40738c9225344ac88e1118e189c2808bd9066e074202ac05b15c2009408e856700260ba411a822905be12ac0cb8073021e0f0402a813b0d4e262432480d112d504c60988411002104c62b38013004a00442ef8379038a183430281790abe0ba425583b680df016c5708025023a159c0098397002210442ef817706f218141dd83b7038a18342d0805500de11d41b982db042e0b8432485e9045201cc0db8007032e0c6c33a4129804a03943b5411d80261924096405b802604a402d8649036e0c8c096405b801604a401280e512d6247c02d856d016a21b412780250b4a04b44708337053a0a941b381d503060c4c3fe89070106004c08e8905038a181c1e983df0bde114c06782bf0dda1bcc38289d902822f1c0b888370c8a08f411c814f02a20acc28181ef1a79016e07280250252002c4b5891f00b6231c096818306ce004c12782770465016e09688e1054a0d9c0ea8183062600943fe89070026016c2a6405f866e1c144ec8141106e191411e8239038d016e19b86ed0dea1bcc382899f02822f1c41b805f0472053c0a6815103de15042ea8249045a04c402d8198838f196c3c24097802600944a6848b06c6025c17d80fc812f02ec0ea85c9012e0686151828b057d055e0ea80ed0de20c6c16641298026009409481c102ae0c8c012800b002617f42ef89d302ee0684072896b038a21b41798b0700a107162cf8a728343004c2fe81a08253004c2fe81290343192408241298342004c01284eb004a002c00981290c9225aa094c013004a04a40e0c649120904a601480130bbe05dc3b387490dee04a20bbc18302ee18fa0dcc4d509be06b60c1863e8343004c32481b6826304c40f0826f16ed00860e7802117f9062607c80a10899061e24386e482db08ac5cc415f85ee03ea045c15f011502260af8088801305b4004416b82d600220c2c1a10011060e194800882ef13e400441758c7e0f9400c8011003609ca053c319014d042621881088157073c0554173863205d20b8c31908a103ee00580fa80c7121c03141658c5a083207ac4df01e9020618d808082bb2f4c132400f8ba2003a05ec6250179056e24e857680cf005c03341478c2209720a2c02515b104b60128d228257004c1c3412584ce2c22091c01718e104760128ad6816b27f405a409b893a026a07bc0f70f49041e17b82c2820b247c012891c810f1ff401287f880db04b422e846e80a3209c01288248087241c012890280070a9404180251a460c4c00989070ffa209c06f819701961bb437a86f30e0a2b3c34e8225133e000c4b585750a4a045c63b85d5010e01b402884d90122010c0f040f581c2065c0b44047808e012416b87cc81e70f541eb854081e30c5446d40cb81be032a075c01307950396324801281c705c400440cd862a033206dc3610f52154a069c419053d0136413848f0099034615681b6819b14543d48360816b315c012891f0b1625aa059c0131151028e08b82748137024424d80130b390266185830d047e05440a2409787c61bd437989b7133e061c29f407381c2037c44f40338146261a009c025002615b40198ad700e60a743068413120901ce012803315ae004c2b6886d00e625ac2c5891f082e1834482834909a101ce01280028067002c019801300e6101c08e8589164901ce01980130ada17f40398ac710ce18fc4fe841703ad01ce01980130ada16242c3885b082e2c942ef81d709a101c62b8857d10cd00ce00980250bfa000c038857b0ae22b1c019891880e3009403883e9000608bc21680f5053a004c2b6812b00e6183431f84130646004400c89e1039a041406940738bfa177c04b8ac680e3004c2b685fd00e202642ef8ac716ae006c008801904e60d7405d85870e4a100c109841700e62aac58183bb0242015404d82f10ec9026e0ea82a301ce0af44e7827a81330a74009856d00661834005841317d2025e2c38cc280e30a74009856d0bfa15ec2b88ac7006618342098cc28087)) (q (ReplayFast.packedGroup 6 0x244325800180060004048801f001a18bc017825d002e00541f4832301f62cec31f83ad08ea12141e1802b11be17243d280f7123a17044ab83990a52033c0348215048e2312017c00300250036001800100260032001c0910c920004001800d85ea25d2001c025000601440438001003e0c8c00680c3091e00740178575023a00cc170808c8067007c006827f012100be17881a4803b05140128bec801f024402a801e80070bcc000c00f0166000400e801f001e0244001861d02420ab44c4879b14d2004c12e891d075a0222013c01304b90006007801305d2003c12e81a9003a0c6c001801f118a275c23a8001123a01c44a583e908962e64244841518610006462800f06ee000c07f825d003e007418d88010de6267c08b86f50dda275c15189030ff203b401385d5021203e400f85d50e0a26b415181d50122001419b8d27005e05c40e18533000219b2013c003003e097400e831b01fe2004379899f022e0a3c37687050546240c3fc81d5012200845658369005e03e200ec027003a22a2013c003003e009c60380330242004c04488df075a014c48e40338006301c09c801303060674052805f12960eb4019405f8b92000c00f81d501221874385891d0982010e1fd818c804f097400ec013001f301c001c05f003e06dc0488085000600940d18127001e0bfc02880cb0de6267c65a812f037e007417583e9020a07cc046806306be340c4ab4003810a06dc02f831b003e07544ba894d001a23840218003004e0ba404640a3803e07544dc80a302b21dda051c0d701d20a94048831b003e07544dc876d0eee1c140de86c501ce2694565823901920cec06040278122009c00f4043836e024404280c311c20a9400f8975001a1494009805f0636021c021824f066e028c02880df013e065c3d686ed0dea1c14693869d028205c4186823d02d2054427080c50225028e17d81a4810b017c00f81b7012210b40428025034604a400780510196051c379899f196a04bc2154085836e017c043804312ea004c006808511c2007c2ba852501da075404881a7043a1bb4379836906de06f46938b2f133e10940514085803e25d400981b700be0244006810f09be03b418d81d50086069412782a303421bb437a89ad14b61a7417d8051091e34fc07a8ca71a5201ec06c405f8306017c046808505d6030e21d8974810b030c4ba80850025030e02f82eb0119021602f808d01fa021c02181b7003e25d400682e90aea0144247868506d20dbc00f8525036e238400d8a59054a31dc37685cd037a096c693405f81fa086400f81b701220b2c151808500be004c02e897500ce003c4a5842b003603ac082408585460b2c0488183003e10b4096844701ba25d4007880105fe31dc47086ed0c7e01440df8337135a05b425180ee80bf017c039c1271299017e165809101fa06dc00f8073004a019c00781b705460b2c00f81d50106021c021809111c2006c1be8337019a1bb4379808503fa26b4382899f00420014186811706d20dbc061827509fe017a039c0fd0596024410c8975001a081403940fd836e068c127825d034a007c0ea80870086004c0c1800d05f604b42928051129a03f4092848f0dda1bd437989b7133e32ac5908705135a06dc151801f03aa020c04888e100360cdc002830d03ce0abc41b8335189104de17585e88267282451d880682630bc40914035854616140e78525040a04c40998479026e00d43b984a3036504ce29286fb0dfe024c11286971a120dfa098c2050a4a0a8c2c281cf0bc626d437686f3135e267c4cd85ff06fd02ae18b81cf01061d0c530808503fa008429c83690a4e0262025c4df01da15d42f18d1716221bb437a86f3009626b44db8225133e0b8c05540679296019c4544089904a02244a5412f804a014413b82ad020a1bd40df85f5136e049c23b89568253009410d40f1854a0c6c0ea82b900521bb438489ad01e21d0a04bc1b70bfa00940968105011a025c09280fd129a06e422a4125836e093c07e8a2882470bd4436410f83aa137c0ab8619021d04762928c1f06c61d243a283c9133e0efc29b824d049603d2073c25302c60c3a044c0e70111043e2458b7a80cf019c462408d918e00944624009833a038c0468008820721b44ba81b7013a247a07fc62f003e160409140f98a76224a078c30b061a08e4092814d05c903be462818b12ad03ae1b1802081cb319442940a785ea0bcc413408b8eaa03fc3a64089892a073c2c481610f460f3c37b85c907e501c60e7858906c612440c989390489017600f856f016a161421589748073007c05a805d04b900ce05083c301f200e200fc033180e007a019c01312d22fdc00fc01f05fa25aa00fc0e5114a219c07580a7107a0224410801f00e200cc24d80f1048900ce07288a501d6029c41e80891042219c00f80710066251c1d6891900a6040a019c0830065007e00f80ef12d5007e4b5881910ce029c4b5802512d20a1404480e5114a20f4075801f011618e4069408b81ca2294151802512d2219c410894718d60b1448c842b0ade31a2044c089011503c615288da81d7039445280f1014f04bc00f4071953601c400640a5833a06b200fc0e5114a2fa40bb801f128e13d431f8367011225ac01282ff05b225a44108919013a0bf443340898112024200fc01f012220644b580898c92) (ReplayFast.packedGroup 6 0x267c009825d004613545c1800d01b6050452082670362009c00d820f03b20dbc2214027803e173c2e58017854a0c5c0488001066e036c0a08267002d008e009825d000202440048367062e2d14379899f01060a9400f86ed165a1c144d6863f001a172419b80db02820ffc520801b04ce06c41b5820f0d8e07641b788f10a7e149c11f400d801a093a00dc091066e007c272802a80130244323812b00020d9c6604005800a0bfc00080090045005e0d8809880132fdc0008026800b00240008023007e00040048023004e0bac00b81210036007c00280350855001600080090046009c17582f7000a028404784b0804f0d9c013402386ce008a002c12101be006c05a801f0106002400080170bc60a8c37686f30dee26b4382899f008e23844588004802f0fa400b4005803e073c59183170122020c0008337000a0d840a08a61022207f455a80990b9e0db41ec80f300fe0f7200bcb4703c5002600b8001001207c45fb802787d2330200bc3ad17ee048400f801b0b12026c03a8029004e033c06f808f002d009e00f81cf0f461b6428880490dee009c15e402980262472013c01f0b121e6c04981cf0c2e14f41a987a30db20a840008a850a22056c61a8261054e02ba00dc01b00020d9c1f481550c7d006e000801b06ce0bf4011c3e903ed006e5fb8026802f000405680a1067e038a004c36707d22d0c31f400381220024001401582aa05dc5924009822a02440048100801f04c40db400980020d9c50485e902fe007c05d81f9005a002404b81bb023e0fb44824009800202ec61c82428007192c0d240018002024432380170066008c0018017002a234a001c01705ea06dc011800f085a000c00d80150fb623940218008801f003c011c0030036005c0008009013a0102007c003003600543ed88e512260024076800e8037006c17a8016803706dc00b80150002006c01182ff0006048417582fd10a60a8c0488017085a007c0ea8083002a00042e880d307d2002406e8383013e00a447082fd0dda1c245968337020e216c3e080f102e210140ca828700ca02c2011c023001a005a011c1b70006007c0008015002e075401782a300120c6c15c82fd0de6008c4304009800217f40478183014a00240c6402f85fa216a00dc5fd05fa00e200bc017002a247c04880010bfa00c400183e900360c8c31f80fb11c201bc163847507862564067882700d2091c1d7401b802e000c00d83e90062086421687fd120e005400085fd036e040c06e812103520f0c25084fd11c230b400f81cb00021744048802f0a2900c600b842d002a247c00085fd01a21ff44838091003e17441278629089206dc00181d501ba0a8c1f4801b0062209c06f82b901161bd43798a5b133e150429c835f0c2a133c4ac84870232061c1d0846080630fa4151842d01ba17f40d483c30912128447084fd005e0afc06780b8805f0cdc31486ed0de61c144ec828f02e2191430082548037060c04780a5120a00264e98008802f253400b801b036e0004142801f002a247c0e585d105e606d4413401b929a007c00a891f00ee000200bc00302620244127894d002a247c000801f036e075425a82a30eda1ddc38286f7024a06a4470801b066e0afc18680cf01da052c0c1819d02d5005600a80030759005600b80030856005c00180910002007c0178585050a072c00a839f0ba217c42928625196a26cc3b687770ee226bc37b86c50f162f2c1aa8603007a032c018812105de22ea01ec01700670bd40db4031850a0c6c07680811596095415f840b00fa0a9c39d402f802e0054000801f00060bf40918861085606dc17581d50636305407688530eee0a8c26640178122000400b864b0759005e4708091000600cc1918017129a005410c82e1118e00f4483839f066e0aac179882701c200bc4ac846b072e2cfc018820b059100f6000809111f2007a019c0170ffa241c00a839f036e00f4216800302160fa44708bb1054a0c6c00f80010b0a0a140e585d1012200cc0d383070e121e2c379807d00f603244cf8bfd0c82098c30140438636007c0008585050a072c2e888010546003c01480210de603a406b86e3044a02045af86c0807b00540db8017129a00f4470839f002a241c3fe80ed001e007c00085d103960c6c14280330dc6095403e825115961c2404882a5034e08e411d80c90de60cec112821117a1003e00f80010ba2072c18d828500661b8c12a807d04a22b2c04087090b0a024440082a3136a008437686f3040207f44d68225133e1aac08b800f04821b7437088f10d06269404a81db03ca01ac08d8153032205f40c0403d8002007c2e881b70ffa241c05188e08067263c68240178892005c12780150122000400f81b706360a8c4708337021a04cc06f8c370f5a016c4ac401790da0bc400b402f88fa1084048801f03162e2c0b28bb30df614141c9852713321c643ad817a8057007c29280910be20aac3148705135e27640a1830d0d6e1914211814d0722016428440178002007c0db80150636093c15181d5129a03b415f86f3133e305437689ad073e02440998003002e256423588e108fe001200bc2a30122007c210803d07fe2744678847d145a141c19e80a8802b000c00a837b011e00042fe819d014a010c24440158006023c0c180a5120a0fec004c3ef0011003609b84588007))) (q (q (ReplayFast.packedGroup 4 0xbcc470800f036e007c01d86ed0de626b4382899f185a003c0048001001a0bcc0db82a5120e007c04883370156009c009821a801f0024504800d80020034007801505d62d1c052401580020024008400f82420004004800f001a007c00b82fd002a2f4c0ae80a50856216200bc00100120034008c0ad033a07da006c00911c2003410c801f00020484070800f0106073c01d831717a60a9437686f50de61c144d78b2d14b61a744db899f002226e41b3801300ba008429c8b3d06d20dbc30a8527002e006c0148b8318a211d4015802312e900ae00f865d05d60392014c2a5062e038426d843703b62c4c37082b304d2350200dc01f06de0da407080910002063c113825f01320cec030847d086e02fc0b3804f0566011409d4011800200240078083054a007c59689af0e0a2f4c18b82b501c208642e48367002618fc268805d09aa0b8c5c1801b002200a44ba85cf0b96008a014c2eb15f9008e048800900021ff448f8959118e11ac036816f069e0cc416e830d0b4e02f415940118002063c0cf8227035605a40b7803700f2066c08f801103e9006e04182a501222cb438289ad062e000406d8a41018e29840a081fd0279003e0db82f503e207240fb400d8122007c004812101c2003c0418317054a2d1437686f50de626b43828b2d136e) (ReplayFast.packedGroup 3 0x1c00482ff00a2051c103847712ae17d4175806680132b240bb8b3a800f34dc0024003800a000c0488001003e241c0048135091e003426f80e10c9625d40fc8019005a18942ba81b7000e2f4c0ae868518860dbc3bd86a7009a238401d8317035e1bd4650869d17020352006c005000202441b3864b003a25d2004c00500060244000801f104e029c0db80090c960ba44ba88c703f2012c00c40098002029c0db8083000a000c003882701220d9c00f81850c960ba44ba88af118e0dcc0fc8019069e135429285750662285421c86fb1886024c34840058002001400480b71845002600682ff000200240088009001a)) (q (ReplayFast.packedGroup 1 0x40038b3a8003000409f84f503c5003604880090006001400083670c96030a004cc070009000e00280910c9210b40028001003e000c01282f500ae) (ReplayFast.packedGroup 0 0x580030002024400480050c9601ca000c00d004a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h58 h64 h92 h96 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3937 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,Z922,(R u101 (R u71 Z1999 71) 101),(R u64 Z2868 64)⟩,⟨⟨Z267,Z4008,Z267,Z267⟩,Z1183,Z2229,Z3351⟩,⟨⟨Z485,Z4094,Z485,Z485⟩,(R u92 Z1440 92),Z2388,Z3578⟩,⟨Z728,Z1755,Z2658,Z3801⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3954,(R u1 Z36 1),(R u1 Z36 1)⟩,Z977,(R u57 Z2067 57),(R u57 Z3002 57)⟩,⟨⟨(R u71 Z330 71),Z4026,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1231,Z2251,Z3428⟩,⟨⟨Z514,(R Z4113 u127 127),Z514,Z514⟩,(R u96 Z1538 96),(R Z2486 u128 128),Z3652⟩,⟨(R u96 Z796 96),Z1822,Z2680,Z3863⟩⟩,⟨⟨⟨Z87,Z3972,Z87,Z87⟩,(R Z1049 u5 5),(R Z2141 u58 58),(R u64 Z3220 64)⟩,⟨⟨Z387,Z4044,Z387,Z387⟩,(R (R Z1314 u28 28) u58 58),Z2267,Z3469⟩,⟨⟨(R Z571 u28 28),(R Z4131 u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u96 Z1584 96),(R Z2567 u58 58),Z3708⟩,⟨Z868,Z1870,Z2699,Z3899⟩⟩,⟨⟨⟨Z157,Z3990,Z157,Z157⟩,(R u7 Z1135 7),Z2194,Z3322⟩,⟨⟨Z453,(R Z4062 u93 93),Z453,Z453⟩,(R u96 (R u92 Z1421 92) 96),Z2344,Z3524⟩,⟨⟨Z656,Z4149,Z656,Z656⟩,Z1724,(R (R Z2641 u113 113) u123 123),Z3754⟩,⟨Z899,(R u101 Z1933 101),(R u126 Z2794 126),Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3941,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z932,Z2029,(R Z2909 u128 128)⟩,⟨⟨(R Z294 u69 69),Z4012,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1201,Z2233,Z3382⟩,⟨⟨Z489,Z4098,Z489,Z489⟩,Z1461,Z2404,Z3593⟩,⟨(R u71 Z749 71),Z1761,Z2662,Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3959 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z994 u28 28),(R u57 Z2080 57),(R u57 Z3012 57)⟩,⟨⟨(R u7 Z339 7),Z4030,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1245 57),Z2255,Z3436⟩,⟨⟨Z529,Z4117,Z529,Z529⟩,(R u126 (R u96 Z1542 96) 126),(R u57 Z2497 57),Z3660⟩,⟨(R u96 Z803 96),Z1841,Z2684,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3976,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1080,Z2161,(R u64 Z3270 64)⟩,⟨⟨(R u65 Z415 65),(R Z4049 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1339 u89 89) u122 122),Z2273,Z3501⟩,⟨⟨Z594,Z4135,Z594,Z594⟩,(R u96 (R u92 Z1643 92) 96),(R (R Z2591 u113 113) u122 122),Z3715⟩,⟨Z876,(R u37 Z1885 37),Z2753,Z3903⟩⟩,⟨⟨⟨Z161,Z3994,Z161,Z161⟩,(R u7 Z1143 7),Z2214,Z3327⟩,⟨⟨Z457,Z4081,Z457,Z457⟩,(R u96 (R u92 Z1426 92) 96),Z2366,Z3536⟩,⟨⟨Z678,Z4154,Z678,Z678⟩,Z1729,(R Z2645 u123 123),Z3763⟩,⟨Z908,(R u101 Z1938 101),Z2798,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3946,(R u65 Z23 65),(R u65 Z23 65)⟩,Z943,Z2049,(R u57 Z2921 57)⟩,⟨⟨(R u7 Z305 7),Z4017,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u96 Z1217 96),Z2237,Z3388⟩,⟨⟨Z496,Z4104,Z496,Z496⟩,(R Z1473 u61 61),Z2435,Z3620⟩,⟨Z759,Z1787,Z2666,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3963,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1005 92),Z2121,(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z360,Z4036,Z360,Z360⟩,(R u57 Z1253 57),Z2259,Z3445⟩,⟨⟨Z541,Z4121,Z541,Z541⟩,Z1553,Z2544,Z3666⟩,⟨(R u1 Z823 1),Z1847,Z2688,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3981,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1098,(R (R Z2167 u105 105) u122 122),(R u64 (R (R Z3287 u32 32) u62 62) 64)⟩,⟨⟨Z441,(R Z4054 u93 93),Z441,Z441⟩,Z1361,(R u37 Z2294 37),Z3508⟩,⟨⟨Z609,Z4140,Z609,Z609⟩,Z1659,Z2601,Z3721⟩,⟨Z880,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z2766,(R Z3907 u93 93)⟩⟩,⟨⟨⟨Z185,Z3999,Z185,Z185⟩,Z1151,(R (R Z2220 u105 105) u123 123),Z3333⟩,⟨⟨Z470,Z4086,Z470,Z470⟩,(R u96 (R u92 Z1431 92) 96),Z2370,Z3566⟩,⟨⟨Z704,Z4159,Z704,Z704⟩,Z1734,Z2649,Z3778⟩,⟨Z912,Z1957,Z2811,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,Z2056,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z320 71),Z4022,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u96 Z1223 96),Z2241,Z3401⟩,⟨⟨Z503,Z4108,Z503,Z503⟩,Z1508,Z2457,Z3644⟩,⟨Z773,Z1813,Z2676,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3968,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1025,Z2132,(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨(R u71 Z367 71),Z4040,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1310 u28 28) u58 58),Z2263,Z3454⟩,⟨⟨Z555,Z4125,Z555,Z555⟩,Z1568,(R Z2563 u58 58),Z3689⟩,⟨(R (R Z859 u89 89) u113 113),Z1866,Z2692,Z3895⟩⟩,⟨⟨⟨Z153,Z3986,Z153,Z153⟩,Z1126,Z2177,Z3318⟩,⟨⟨Z447,(R Z4058 u93 93),Z447,Z447⟩,(R Z1365 u28 28),Z2333,Z3515⟩,⟨⟨(R Z621 u5 5),Z4144,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u37 (R u1 Z1678 1) 37),Z2618,Z3742⟩,⟨Z884,(R u37 Z1910 37),(R u126 Z2790 126),Z3914⟩⟩,⟨⟨⟨Z247,Z4004,Z247,Z247⟩,(R u71 Z1172 71),Z2225,Z3337⟩,⟨⟨Z479,Z4090,Z479,Z479⟩,(R u92 Z1435 92),(R u126 Z2375 126),Z3572⟩,⟨⟨(R u7 Z719 7),(R Z4166 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1751,Z2654,Z3784⟩,⟨Z916,(R u37 (R u7 Z1973 7) 37),(R (R Z2856 u117 117) u127 127),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3938 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,Z924,(R u101 (R u71 Z2000 71) 101),Z2882⟩,⟨⟨(R Z269 u5 5),Z4009,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1194,Z2230,Z3353⟩,⟨⟨Z486,Z4095,Z486,Z486⟩,(R u92 Z1444 92),Z2392,Z3579⟩,⟨(R u71 Z740 71),Z1757,Z2659,Z3810⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,Z980,(R u57 Z2070 57),(R u57 Z3003 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4027,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1239 57),Z2252,Z3430⟩,⟨⟨Z515,Z4114,Z515,Z515⟩,(R u126 (R u96 Z1539 96) 126),(R Z2487 u128 128),Z3653⟩,⟨Z797,Z1834,Z2681,Z3864⟩⟩,⟨⟨⟨Z88,Z3973,Z88,Z88⟩,Z1050,(R Z2142 u58 58),Z3231⟩,⟨⟨(R u1 Z398 1),Z4045,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 Z1326 92),Z2268,Z3477⟩,⟨⟨(R Z572 u28 28),Z4132,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u96 Z1585 96),Z2580,Z3710⟩,⟨Z871,(R u37 Z1873 37),(R u37 Z2710 37),Z3900⟩⟩,⟨⟨⟨Z158,Z3991,Z158,Z158⟩,(R u7 Z1137 7),Z2195,Z3324⟩,⟨⟨Z454,(R (R Z4064 u93 93) u127 127),Z454,Z454⟩,(R u92 Z1422 92),Z2347,Z3530⟩,⟨⟨Z657,Z4150,Z657,Z657⟩,Z1726,(R (R Z2642 u113 113) u123 123),Z3755⟩,⟨Z903,(R u101 Z1934 101),Z2795,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3942,(R u65 Z19 65),(R u65 Z19 65)⟩,Z935,Z2033,(R Z2910 u128 128)⟩,⟨⟨(R Z295 u69 69),Z4013,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1206 u32 32),Z2234,Z3384⟩,⟨⟨Z491,(R Z4101 u127 127),Z491,Z491⟩,(R Z1469 u61 61),Z2415,Z3596⟩,⟨(R u71 Z751 71),Z1763,Z2663,Z3828⟩⟩,⟨⟨⟨Z61,Z3960,Z61,Z61⟩,(R Z995 u28 28),Z2086,(R u57 Z3014 57)⟩,⟨⟨(R u7 Z340 7),Z4031,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1248 57),Z2256,Z3437⟩,⟨⟨Z535,Z4118,Z535,Z535⟩,(R u126 Z1544 126),(R u57 Z2503 57),Z3661⟩,⟨(R u96 Z804 96),Z1842,Z2685,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3977,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1094,(R (R Z2164 u105 105) u122 122),(R u64 Z3272 64)⟩,⟨⟨(R u65 Z418 65),(R Z4051 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1341,(R u37 Z2278 37),Z3503⟩,⟨⟨Z599,Z4136,Z599,Z599⟩,(R u96 (R u92 Z1644 92) 96),(R (R Z2592 u113 113) u122 122),Z3716⟩,⟨Z877,(R u37 (R Z1888 u5 5) 37),Z2754,Z3904⟩⟩,⟨⟨⟨Z163,Z3995,Z163,Z163⟩,(R u7 Z1146 7),(R (R Z2217 u105 105) u123 123),Z3328⟩,⟨⟨Z458,Z4082,Z458,Z458⟩,(R u96 (R u92 Z1427 92) 96),(R u126 Z2367 126),Z3547⟩,⟨⟨Z701,Z4155,Z701,Z701⟩,Z1730,(R (R Z2646 u113 113) u123 123),Z3769⟩,⟨Z909,(R u101 Z1939 101),(R u126 Z2799 126),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,Z2051,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z306 7),(R Z4018 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u96 Z1219 96),Z2238,Z3390⟩,⟨⟨Z497,Z4105,Z497,Z497⟩,Z1500,Z2439,Z3632⟩,⟨Z765,Z1788,Z2667,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3964 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1011 92),Z2122,(R u92 Z3098 92)⟩,⟨⟨(R u71 Z364 71),Z4037,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1254 57),Z2260,Z3446⟩,⟨⟨Z545,Z4122,Z545,Z545⟩,Z1564,Z2547,Z3668⟩,⟨Z833,Z1852,Z2689,Z3887⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3982,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1101,(R (R Z2168 u105 105) u122 122),(R u64 (R (R Z3288 u32 32) u62 62) 64)⟩,⟨⟨Z443,(R Z4055 u93 93),Z443,Z443⟩,(R Z1362 u28 28),(R Z2299 u61 61),Z3509⟩,⟨⟨Z612,Z4141,Z612,Z612⟩,(R u37 (R u1 Z1666 1) 37),Z2607,Z3722⟩,⟨Z881,Z1905,Z2769,(R Z3908 u93 93)⟩⟩,⟨⟨⟨Z187,Z4000,Z187,Z187⟩,(R u71 Z1161 71),(R (R Z2222 u105 105) u123 123),Z3334⟩,⟨⟨Z472,Z4087,Z472,Z472⟩,(R u96 (R u92 Z1432 92) 96),(R u126 Z2371 126),Z3568⟩,⟨⟨(R u7 Z710 7),(R Z4161 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1737,Z2650,Z3780⟩,⟨Z913,Z1958,Z2813,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3951,(R u65 Z33 65),(R u65 Z33 65)⟩,Z973,Z2057,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z321 71),Z4023,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u96 Z1225 96),Z2242,Z3424⟩,⟨⟨Z505,Z4109,Z505,Z505⟩,Z1517,(R Z2482 u128 128),Z3645⟩,⟨Z776,Z1814,Z2677,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3969,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1028,Z2135,(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨(R u71 Z368 71),Z4041,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1311 u28 28) u58 58),Z2264,Z3456⟩,⟨⟨(R Z567 u28 28),Z4126,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1569,Z2564,Z3691⟩,⟨Z864,Z1867,Z2693,Z3896⟩⟩,⟨⟨⟨Z154,Z3987,Z154,Z154⟩,Z1127,Z2183,Z3319⟩,⟨⟨Z450,(R Z4059 u93 93),Z450,Z450⟩,(R Z1366 u28 28),Z2336,Z3519⟩,⟨⟨(R Z625 u5 5),(R Z4146 u127 127),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),Z2626,Z3746⟩,⟨Z891,(R u37 Z1913 37),Z2791,Z3915⟩⟩,⟨⟨⟨Z261,Z4005,Z261,Z261⟩,(R u71 Z1174 71),Z2226,Z3338⟩,⟨⟨Z482,Z4091,Z482,Z482⟩,(R u96 (R u92 Z1437 92) 96),(R Z2377 u109 109),Z3574⟩,⟨(R u7 Z722 7),Z1752,Z2655,Z3786⟩,⟨Z917,(R u37 (R u7 Z1974 7) 37),(R (R Z2858 u117 117) u127 127),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3939,(R u1 Z6 1),(R u1 Z6 1)⟩,Z926,Z2011,(R Z2906 u128 128)⟩,⟨⟨(R Z271 u5 5),Z4010,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1195,Z2231,Z3372⟩,⟨⟨Z487,Z4096,Z487,Z487⟩,Z1449,Z2394,Z3589⟩,⟨(R u71 Z745 71),Z1758,Z2660,Z3820⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3956,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,(R u57 Z2074 57),(R u57 Z3010 57)⟩,⟨⟨Z334,Z4028,Z334,Z334⟩,(R u57 Z1242 57),Z2253,Z3432⟩,⟨⟨Z519,Z4115,Z519,Z519⟩,(R u96 Z1540 96),(R u57 Z2490 57),Z3656⟩,⟨(R u96 Z800 96),Z1839,Z2682,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3974,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z2143 u58 58),(R Z3237 u61 61)⟩,⟨⟨(R u1 Z402 1),Z4046,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u92 Z1328 92),Z2269,Z3479⟩,⟨⟨Z587,Z4133,Z587,Z587⟩,(R (R Z1605 u93 93) u127 127),(R (R Z2588 u113 113) u122 122),Z3712⟩,⟨Z873,(R u37 Z1875 37),(R u37 Z2719 37),Z3901⟩⟩,⟨⟨⟨Z159,Z3992,Z159,Z159⟩,(R u7 Z1139 7),Z2201,Z3325⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,(R u92 Z1424 92),(R Z2350 u62 62),Z3531⟩,⟨⟨Z673,(R Z4152 u127 127),Z673,Z673⟩,Z1727,(R Z2643 u113 113),Z3756⟩,⟨Z905,(R u101 Z1936 101),(R u126 Z2796 126),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,Z938,Z2035,(R Z2911 u128 128)⟩,⟨⟨(R Z298 u69 69),Z4014,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1210 96),Z2235,Z3385⟩,⟨⟨Z492,(R Z4102 u127 127),Z492,Z492⟩,(R Z1470 u61 61),(R (R Z2432 u109 109) u127 127),Z3603⟩,⟨Z754,Z1765,Z2664,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3961,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z996 u28 28),Z2117,(R u57 Z3015 57)⟩,⟨⟨(R u7 Z341 7),(R Z4033 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1250 57),Z2257,Z3439⟩,⟨⟨Z538,Z4119,Z538,Z538⟩,(R u126 Z1545 126),Z2511,Z3663⟩,⟨Z811,Z1843,Z2686,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3979 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1095,(R Z2165 u105 105),(R u64 Z3281 64)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4052 u93 93),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1355,(R u37 Z2285 37),Z3505⟩,⟨⟨Z602,Z4137,Z602,Z602⟩,(R u96 Z1646 96),(R Z2593 u122 122),Z3718⟩,⟨Z878,(R u101 Z1889 101),Z2760,Z3905⟩⟩,⟨⟨⟨Z164,Z3996,Z164,Z164⟩,(R u7 Z1148 7),(R Z2218 u105 105),Z3330⟩,⟨⟨Z459,Z4083,Z459,Z459⟩,(R u92 Z1428 92),Z2368,Z3563⟩,⟨⟨Z702,(R Z4157 u127 127),Z702,Z702⟩,Z1731,Z2647,Z3775⟩,⟨Z910,(R u101 Z1940 101),(R Z2802 u117 117),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3948,(R u65 Z26 65),(R u65 Z26 65)⟩,Z958,Z2052,(R u57 Z2926 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4020,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1221,Z2239,Z3394⟩,⟨⟨Z499,Z4106,Z499,Z499⟩,Z1505,Z2444,Z3635⟩,⟨Z769,Z1791,Z2674,Z3841⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3966,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1019,Z2126,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z365 71),Z4038,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1288,Z2261,Z3449⟩,⟨⟨Z546,Z4123,Z546,Z546⟩,Z1565,Z2560,Z3670⟩,⟨(R u65 Z840 65),Z1855,Z2690,Z3890⟩⟩,⟨⟨⟨Z141,(R Z3983 u93 93),Z141,Z141⟩,Z1102,(R Z2169 u122 122),(R u64 (R (R Z3290 u32 32) u62 62) 64)⟩,⟨⟨Z444,(R Z4056 u93 93),Z444,Z444⟩,(R Z1363 u28 28),Z2329,Z3512⟩,⟨⟨Z618,Z4142,Z618,Z618⟩,(R u37 (R u1 Z1672 1) 37),Z2615,Z3724⟩,⟨Z882,(R u37 Z1906 37),Z2772,Z3912⟩⟩,⟨⟨⟨Z188,(R Z4001 u93 93),Z188,Z188⟩,(R u71 Z1165 71),Z2223,Z3335⟩,⟨⟨Z473,Z4088,Z473,Z473⟩,(R u96 (R u92 Z1433 92) 96),(R u126 Z2372 126),Z3569⟩,⟨⟨(R u7 Z713 7),Z4162,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1749,Z2651,Z3782⟩,⟨Z914,(R u37 (R u7 Z1962 7) 37),Z2829,Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3952,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z974,Z2060,(R u57 Z3000 57)⟩,⟨⟨(R u71 Z327 71),Z4024,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u96 Z1226 96),Z2243,Z3425⟩,⟨⟨Z509,Z4110,Z509,Z509⟩,(R (R Z1524 u32 32) u62 62),(R Z2484 u128 128),Z3647⟩,⟨(R Z782 u32 32),Z1817,Z2678,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3970,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1032,(R Z2138 u58 58),(R u126 Z3204 126)⟩,⟨⟨(R u71 Z369 71),Z4042,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1312 u28 28) u58 58),Z2265,Z3458⟩,⟨⟨(R Z569 u28 28),Z4127,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1571,(R Z2565 u58 58),Z3701⟩,⟨Z865,Z1868,Z2697,Z3897⟩⟩,⟨⟨⟨Z155,Z3988,Z155,Z155⟩,Z1128,Z2191,Z3320⟩,⟨⟨Z451,(R Z4060 u93 93),Z451,Z451⟩,(R u92 Z1373 92),Z2340,Z3521⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z4147,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,(R u101 (R u65 Z1698 65) 101),Z2627,Z3752⟩,⟨Z894,Z1931,Z2792,Z3916⟩⟩,⟨⟨⟨Z264,Z4006,Z264,Z264⟩,(R u71 Z1175 71),Z2227,Z3339⟩,⟨⟨Z483,Z4092,Z483,Z483⟩,(R u96 (R u92 Z1438 92) 96),Z2382,Z3575⟩,⟨(R u7 Z723 7),Z1753,Z2656,Z3789⟩,⟨Z919,(R u101 (R u71 Z1988 71) 101),Z2859,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3940,(R u1 Z7 1),(R u1 Z7 1)⟩,Z928,Z2028,(R Z2907 u128 128)⟩,⟨⟨Z293,Z4011,Z293,Z293⟩,Z1198,Z2232,Z3373⟩,⟨⟨Z488,Z4097,Z488,Z488⟩,Z1455,Z2401,Z3591⟩,⟨(R u71 Z746 71),Z1760,Z2661,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3957,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z992 u28 28),(R u57 Z2076 57),(R u57 Z3011 57)⟩,⟨⟨(R u7 Z335 7),Z4029,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1244 57),Z2254,Z3433⟩,⟨⟨Z526,Z4116,Z526,Z526⟩,(R u126 (R u96 Z1541 96) 126),(R u57 Z2493 57),Z3658⟩,⟨Z802,Z1840,Z2683,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3975,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1076,Z2158,(R u64 Z3269 64)⟩,⟨⟨Z410,Z4047,Z410,Z410⟩,Z1331,Z2272,Z3500⟩,⟨⟨(R u92 Z588 92),Z4134,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u96 (R u92 Z1633 92) 96),(R (R Z2589 u113 113) u122 122),Z3713⟩,⟨Z875,(R u37 Z1876 37),(R Z2722 u61 61),Z3902⟩⟩,⟨⟨⟨Z160,Z3993,Z160,Z160⟩,(R u7 Z1141 7),Z2203,Z3326⟩,⟨⟨Z456,Z4080,Z456,Z456⟩,(R u96 (R u92 Z1425 92) 96),(R Z2353 u62 62),Z3534⟩,⟨⟨Z675,Z4153,Z675,Z675⟩,Z1728,(R (R Z2644 u113 113) u123 123),Z3759⟩,⟨Z906,(R u101 Z1937 101),(R u126 Z2797 126),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3944 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,Z940,Z2048,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z304 7),(R Z4016 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u96 Z1213 96),Z2236,Z3386⟩,⟨⟨Z493,Z4103,Z493,Z493⟩,(R Z1472 u61 61),(R (R Z2434 u109 109) u127 127),Z3613⟩,⟨Z758,Z1773,Z2665,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3962,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z1001 92),Z2119,Z3052⟩,⟨⟨(R u7 Z342 7),(R Z4034 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1251 57),Z2258,Z3443⟩,⟨⟨Z540,Z4120,Z540,Z540⟩,(R u126 Z1546 126),Z2541,Z3665⟩,⟨(R u1 Z814 1),Z1844,Z2687,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3980,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1097,(R (R Z2166 u105 105) u122 122),(R u64 (R (R Z3286 u32 32) u62 62) 64)⟩,⟨⟨Z440,(R Z4053 u93 93),Z440,Z440⟩,Z1358,(R u37 Z2291 37),Z3506⟩,⟨⟨Z605,(R Z4139 u127 127),Z605,Z605⟩,(R (R u96 Z1656 96) u128 128),Z2594,Z3719⟩,⟨Z879,(R u101 Z1890 101),Z2765,Z3906⟩⟩,⟨⟨⟨Z182,(R Z3998 u127 127),Z182,Z182⟩,(R u7 Z1149 7),(R (R Z2219 u105 105) u123 123),Z3331⟩,⟨⟨Z460,Z4085,Z460,Z460⟩,(R u92 Z1430 92),(R u126 Z2369 126),Z3564⟩,⟨⟨Z703,Z4158,Z703,Z703⟩,Z1732,Z2648,Z3776⟩,⟨Z911,(R u101 Z1941 101),Z2806,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3949,(R u65 Z31 65),(R u65 Z31 65)⟩,Z964,Z2054,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z319 71),Z4021,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u96 Z1222 96),Z2240,Z3397⟩,⟨⟨Z500,Z4107,Z500,Z500⟩,Z1506,Z2450,Z3641⟩,⟨Z771,Z1799,Z2675,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3967,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1023,Z2128,(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨(R u71 Z366 71),Z4039,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1309 u28 28),Z2262,Z3452⟩,⟨⟨Z548,Z4124,Z548,Z548⟩,Z1566,(R Z2562 u58 58),Z3679⟩,⟨(R u65 Z843 65),Z1865,Z2691,Z3892⟩⟩,⟨⟨⟨Z152,Z3985,Z152,Z152⟩,Z1124,Z2170,Z3317⟩,⟨⟨Z446,(R Z4057 u93 93),Z446,Z446⟩,(R Z1364 u28 28),Z2330,Z3514⟩,⟨⟨(R Z620 u5 5),Z4143,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u37 (R u1 Z1677 1) 37),Z2616,Z3733⟩,⟨Z883,(R u37 Z1908 37),(R Z2774 u62 62),Z3913⟩⟩,⟨⟨⟨Z192,Z4003,Z192,Z192⟩,(R u71 Z1171 71),Z2224,Z3336⟩,⟨⟨Z476,Z4089,Z476,Z476⟩,(R u92 Z1434 92),(R u126 Z2374 126),Z3570⟩,⟨⟨(R u7 Z716 7),(R Z4164 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1750,Z2652,Z3783⟩,⟨Z915,(R u37 (R u7 Z1971 7) 37),Z2839,Z3930⟩⟩⟩,⟨⟨⟨⟨Z35,Z3953,Z35,Z35⟩,Z976,Z2061,(R u57 Z3001 57)⟩,⟨⟨(R u71 Z328 71),Z4025,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u96 Z1228 96),Z2250,Z3427⟩,⟨⟨Z512,Z4111,Z512,Z512⟩,(R u96 Z1537 96),(R Z2485 u128 128),Z3651⟩,⟨(R u96 Z794 96),Z1818,Z2679,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3971,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1046 u5 5),(R Z2140 u58 58),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨⟨Z386,Z4043,Z386,Z386⟩,(R Z1313 u58 58),Z2266,Z3463⟩,⟨⟨(R Z570 u28 28),(R Z4130 u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1572,(R Z2566 u58 58),Z3707⟩,⟨Z866,Z1869,Z2698,Z3898⟩⟩,⟨⟨⟨Z156,Z3989,Z156,Z156⟩,Z1129,Z2193,Z3321⟩,⟨⟨Z452,(R Z4061 u93 93),Z452,Z452⟩,(R (R Z1393 u89 89) u123 123),Z2342,Z3522⟩,⟨⟨Z652,Z4148,Z652,Z652⟩,Z1712,Z2639,Z3753⟩,⟨Z897,(R u101 Z1932 101),(R u126 Z2793 126),Z3917⟩⟩,⟨⟨⟨Z265,Z4007,Z265,Z265⟩,Z1182,Z2228,Z3341⟩,⟨⟨Z484,Z4093,Z484,Z484⟩,(R u96 (R u92 Z1439 92) 96),Z2385,Z3577⟩,⟨(R u7 Z725 7),Z1754,Z2657,Z3792⟩,⟨Z921,(R u101 (R u71 Z1997 71) 101),Z2863,Z3934⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
