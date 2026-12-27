import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2076740 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116560312827956) (lf 155653) (lf 155653)) (lf 132503030849709) (lf 136904298930391) (lf 140203706269886)) (node (lf 1812127763) (lf 104466222637210) (lf 139103053652125) (lf 3522841)) (node (lf 10404369013426501148690) (lf 141300197744829) (lf 136905372803273) (lf 3211601)) (node (lf 3154452519) (lf 14832771277) (lf 9445818464106941382832) (lf 3473789))) (node (node (node (lf 22541666230281) (lf 139650460008506) (lf 22541666230281) (lf 22541666230281)) (lf 3959840787) (lf 8265118743802991411352) (lf 141304224555201)) (node (lf 46732801187861) (lf 139101174472885) (lf 123710025195735) (lf 3424553)) (node (lf 103914654638235) (lf 46734143692805) (lf 62129722466349) (lf 3211615)) (node (lf 32438747504683) (lf 12396644407632368042000) (lf 206716307161192) (lf 123155503644696))) (node (node (node (lf 42333143965709) (lf 138551887888456) (lf 42333143965709) (lf 42333143965709)) (lf 1556664) (lf 53332555816989) (lf 3293443)) (node (lf 10671562903) (lf 69823350956079) (lf 193520556818524) (lf 3522869)) (node (lf 10671579287) (lf 12101532530700077023240) (lf 7584210991) (lf 3539303)) (node (lf 1062952877965025420) (lf 51132995624981) (lf 8389615675) (lf 131951865233436))) (node (node (node (lf 1140957193) (lf 131956428636256) (lf 1140957193) (lf 1140957193)) (lf 106115288703129) (lf 105181121517887267174711324) (lf 3244303)) (node (lf 119309428007063) (lf 12819325087) (lf 1612353545167503430) (lf 3195205)) (node (lf 123705863938193) (lf 181426532859980) (lf 13577312605488510992464) (lf 3473779)) (node (lf 35737416622125) (lf 52232641372183) (lf 1153060608667254972) (lf 139649252048936)))) (node (node (node (node (lf 2483101701) (lf 131953475846196) (lf 2483101701) (lf 2483101701)) (lf 106114751766697) (lf 136903762043033) (lf 141304359002305)) (node (lf 15944596496403) (lf 106115557187765) (lf 9298154428528259072156) (lf 3326235)) (node (lf 102265185861787) (lf 106115557105825) (lf 131957033337000) (lf 3424597)) (node (lf 26940786663433) (lf 13758931085) (lf 974899) (lf 3383707))) (node (node (node (lf 9740061028098951421956) (lf 123158187999296) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 169328347856916) (lf 6376104027) (lf 141303419248833)) (node (lf 117108525703317) (lf 103915996946589) (lf 123710025162911) (lf 3309867)) (node (lf 8117414157133615939732) (lf 13691846853) (lf 139104396091597) (lf 3342687)) (node (lf 1417261) (lf 132505178579089) (lf 25233924200) (lf 138548666662936))) (node (node (node (lf 9887797121270329483268) (lf 1736788) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1556630) (lf 53332555767885) (lf 3449251)) (node (lf 1253401) (lf 11732417495893935505438) (lf 123710025212121) (lf 3211583)) (node (lf 14966579351) (lf 110514274869385) (lf 8523735087) (lf 3309933)) (node (lf 3288719403) (lf 1531270608053633044) (lf 8255266875) (lf 94569274638376))) (node (node (node (lf 10035389090457605734408) (lf 1966192) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 136901614280857) (lf 139103053766869) (lf 3490065)) (node (lf 119309428072601) (lf 17114325167) (lf 1612353545167224870) (lf 3342663)) (node (lf 123708011454617) (lf 5436448837) (lf 13577312604388730732592) (lf 3408249)) (node (lf 35737416605737) (lf 12618104422856248573974) (lf 69826438225983) (lf 109962706092076)))) (node (node (node (node (lf 2483200005) (lf 109963645616186) (lf 2483200005) (lf 2483200005)) (lf 132504104607917) (lf 136903762026697) (lf 141304358904033)) (node (lf 46732801122323) (lf 103916399665325) (lf 69825498701915) (lf 3522845)) (node (lf 51129237069845) (lf 7121298999747529801888) (lf 7449960491) (lf 3408215)) (node (lf 10920940892388331929636) (lf 1712209) (lf 1666398940255895602) (lf 3506559))) (node (node (node (lf 110512261177481) (lf 138551351017536) (lf 110512261177481) (lf 110512261177481)) (lf 103916265447573) (lf 104576584825608357357961242) (lf 9482770504547611443392)) (node (lf 116558702772373) (lf 7084401006900703232156) (lf 1008928926708973726) (lf 3522861)) (node (lf 4228112411) (lf 5839069255) (lf 138554573168844) (lf 3473761)) (node (lf 26941055082509) (lf 132506252353681) (lf 140754200363192) (lf 98966515908636))) (node (node (node (lf 112711552966797) (lf 139652204838996) (lf 112711552966797) (lf 112711552966797)) (lf 16711622837) (lf 53332555702301) (lf 3383707)) (node (lf 1261021641035644936) (lf 106115691405471) (lf 123709622460577) (lf 3375425)) (node (lf 123705863954589) (lf 128106595147913) (lf 17047609518) (lf 3408241)) (node (lf 7449468971) (lf 120960776315076) (lf 208915598884972) (lf 109962437656616))) (node (node (node (lf 11879456905) (lf 136355548954736) (lf 11879456905) (lf 11879456905)) (lf 136901614182553) (lf 139103322218709) (lf 3211543)) (node (lf 7969822190145161576584) (lf 175926223028272) (lf 7584161833) (lf 3162443)) (node (lf 8265006124671624773776) (lf 6241755205) (lf 132507192074449) (lf 3506553)) (node (lf 62126769446957) (lf 122060287959190) (lf 14093884496544365527102) (lf 1409068)))) (node (node (node (node (lf 13745036271621) (lf 1523770) (lf 13745036271621) (lf 13745036271621)) (lf 132503030800529) (lf 123709622395033) (lf 141304224751841)) (node (lf 29138736029701) (lf 139100906021037) (lf 69825364451415) (lf 3211559)) (node (lf 10478164980977407000588) (lf 9445602264933327044768) (lf 62129722712109) (lf 3359067)) (node (lf 127555698294953) (lf 62128917192781) (lf 1040503) (lf 94568200896536))) (node (node (node (lf 109962438246537) (lf 123158724870216) (lf 109962438246537) (lf 109962438246537)) (lf 12349513876) (lf 122060556427418) (lf 3195139)) (node (lf 47830433718291) (lf 1564735) (lf 1843297) (lf 3391797)) (node (lf 6375858207) (lf 1646665) (lf 7584211051) (lf 3359079)) (node (lf 11068532859376786243596) (lf 5704933395) (lf 1153058409375531192) (lf 116558702215196))) (node (node (node (lf 1433745) (lf 136353804124246) (lf 1433745) (lf 1433745)) (lf 12416524441) (lf 68725718556701) (lf 3195149)) (node (lf 101715094462613) (lf 17114341567) (lf 9445746397716005126304) (lf 3506497)) (node (lf 88521223381137) (lf 7969930299079227113608) (lf 62129856913457) (lf 3539313)) (node (lf 12819243183) (lf 120960574849172) (lf 141304224522429) (lf 1376296))) (node (node (node (lf 7674638256168252833928) (lf 139654620758136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11585104751532957909034) (lf 139103322218653) (lf 3375385)) (node (lf 32437539397651) (lf 175926223028272) (lf 66528037642313) (lf 3293515)) (node (lf 29139809902597) (lf 6241755149) (lf 141303419314353) (lf 3375485)) (node (lf 62126769446929) (lf 119311441764553) (lf 140754603065566) (lf 139649520484396))))) (node (node (node (node (node (lf 17314234372) (lf 117659824472116) (lf 17314234372) (lf 17314234372)) (lf 106114751783081) (lf 123709622509721) (lf 141304359002361)) (node (lf 3422740499) (lf 104466222637210) (lf 9298167940976811344076) (lf 3195163)) (node (lf 102815008792731) (lf 106115691389105) (lf 136905372803241) (lf 3260753)) (node (lf 161631296618535) (lf 14027432077) (lf 9445818463007429755056) (lf 3506557))) (node (node (node (lf 40133852274697) (lf 109964048269376) (lf 40133852274697) (lf 40133852274697)) (lf 1378133375302656018) (lf 9150593986187843240088) (lf 141303956250849)) (node (lf 46732801122309) (lf 106115557073053) (lf 140202833862875) (lf 3457321)) (node (lf 121508719730843) (lf 1459208065542299652) (lf 68726792233005) (lf 3244383)) (node (lf 58827831877675) (lf 12396716465226405969936) (lf 206716307161192) (lf 1245208))) (node (node (node (lf 24740957888517) (lf 139651399532616) (lf 24740957888517) (lf 24740957888517)) (lf 12752191638) (lf 68725718605909) (lf 3326211)) (node (lf 14429659287) (lf 69823350956063) (lf 1585320401457348688) (lf 3359035)) (node (lf 12819095707) (lf 12101532530700077006856) (lf 69826572574767) (lf 3359083)) (node (lf 129754989961356) (lf 51132995510293) (lf 8523833451) (lf 136349911810076))) (node (node (node (lf 3288473609) (lf 136354475212896) (lf 3288473609) (lf 3288473609)) (lf 136902151184565) (lf 123709890978005) (lf 3260687)) (node (lf 101715631349909) (lf 17114325179) (lf 1612353545167503398) (lf 3227973)) (node (lf 123708011454621) (lf 1794253) (lf 13577312605488510992432) (lf 3506547)) (node (lf 35737416622121) (lf 12618104422856248672326) (lf 139104060407996) (lf 98967589650476)))) (node (node (node (node (lf 4630585349) (lf 136351522422836) (lf 4630585349) (lf 4630585349)) (lf 97318390276241) (lf 123709622493385) (lf 141304358969585)) (node (lf 29138736029715) (lf 106115557187757) (lf 9298167940976408625308) (lf 3391773)) (node (lf 119857371906203) (lf 141300197695665) (lf 136355079848104) (lf 3490133)) (node (lf 26940786647049) (lf 15906611405) (lf 1007699) (lf 3408255))) (node (node (node (lf 9740205152083120300036) (lf 1572928) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1387137825643986964) (lf 6241869851) (lf 9482770506747171700960)) (node (lf 117110136316053) (lf 139100905971885) (lf 140202833862815) (lf 3391789)) (node (lf 8117414157133615939724) (lf 14228717765) (lf 139104396091565) (lf 3375457)) (node (lf 26941055131685) (lf 132506252353737) (lf 141303956185305) (lf 139648178307096))) (node (node (node (lf 9887797121271134789636) (lf 131955623329876) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12953526453) (lf 68725987057749) (lf 3482023)) (node (lf 1261021641035644936) (lf 11732696719070832476190) (lf 141302345490653) (lf 3244351)) (node (lf 14966841503) (lf 128107132035271) (lf 13503584177088541573166) (lf 3244399)) (node (lf 4228259887) (lf 12544200348022960848916) (lf 8255135803) (lf 98967321215016))) (node (node (node (lf 9731940489) (lf 2031736) (lf 9731940489) (lf 9731940489)) (lf 106115288604825) (lf 121510733455517) (lf 3490067)) (node (lf 7969714099905612644488) (lf 17114325151) (lf 1908841) (lf 3424585)) (node (lf 123708011454609) (lf 6241787981) (lf 132507192107241) (lf 3424633)) (node (lf 26941055115281) (lf 122610110881943) (lf 14093884496544902529118) (lf 116559775957036)))) (node (node (node (node (lf 4630683653) (lf 116560715481146) (lf 4630683653) (lf 4630683653)) (lf 132503030833297) (lf 119311307448473) (lf 141304358904001)) (node (lf 15944596496389) (lf 103916399665309) (lf 69825498701911) (lf 3178789)) (node (lf 1279038238836817932) (lf 9445602264933595545776) (lf 13355992209000642732074) (lf 3424599)) (node (lf 10920940892388331929608) (lf 53331750395977) (lf 8523817079) (lf 3539327))) (node (node (node (lf 110512261243017) (lf 139650862661696) (lf 110512261243017) (lf 110512261243017)) (lf 103366442524820) (lf 14967087323) (lf 9482761497348356702400)) (node (lf 116560313385109) (lf 9298023808194401632412) (lf 1144037465621479582) (lf 3178801)) (node (lf 6375596059) (lf 179226167279687) (lf 131957301805228) (lf 3490145)) (node (lf 59926672416805) (lf 1080978823225868432) (lf 140754200232120) (lf 102265050841116))) (node (node (node (lf 253969) (lf 123159664394326) (lf 253969) (lf 253969)) (lf 12953526441) (lf 68725987057693) (lf 3178761)) (node (lf 153933305790472) (lf 140200686117051) (lf 9445746397716005191888) (lf 3408193)) (node (lf 106113677910169) (lf 114912455598217) (lf 1974385) (lf 3441009)) (node (lf 4228243495) (lf 990910679573102740) (lf 208915598884956) (lf 116559507521576))) (node (node (node (lf 11879587985) (lf 138554572243056) (lf 11879587985) (lf 11879587985)) (lf 9150449853405299277976) (lf 123709890928797) (lf 3227927)) (node (lf 7969822190145161560200) (lf 175926223028272) (lf 8121032777) (lf 3195211)) (node (lf 8265006124671490523280) (lf 7315497029) (lf 132507192074417) (lf 3539321)) (node (lf 35737416572945) (lf 118761685827734) (lf 14093884494345342271550) (lf 131952938975276)))) (node (node (node (node (lf 22541666164741) (lf 131953878499386) (lf 22541666164741) (lf 22541666164741)) (lf 132504104607889) (lf 136904298930329) (lf 141304224751809)) (node (lf 46730922074117) (lf 139100906021021) (lf 69825364418591) (lf 3227943)) (node (lf 1279072873654419468) (lf 9445602263833815416992) (lf 68726792478765) (lf 3440987)) (node (lf 127555161366664) (lf 62128917192777) (lf 8523800663) (lf 98966247473176))) (node (node (node (lf 109962438312073) (lf 1638472) (lf 109962438312073) (lf 109962438312073)) (lf 12617949332) (lf 1810525) (lf 3227907)) (node (lf 47830836387863) (lf 35738356244527) (lf 53332690051153) (lf 3424565)) (node (lf 10805829783) (lf 40136939708425) (lf 69826572574827) (lf 3424615)) (node (lf 130304812884109) (lf 6107619411) (lf 8523849851) (lf 117658213859356))) (node (node (node (lf 1433759) (lf 138552827412566) (lf 1433759) (lf 1433759)) (lf 16711622825) (lf 68725718491165) (lf 3244301)) (node (lf 119307280507029) (lf 140200686117039) (lf 9445746397715736690848) (lf 3522881)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 62129856716849) (lf 3359091)) (node (lf 16040468655) (lf 990910679573102740) (lf 140754468831452) (lf 131952670539816))) (node (node (node (lf 1543675923) (lf 139654889193596) (lf 1543675923) (lf 1543675923)) (lf 11585104751532957909018) (lf 139103053717709) (lf 3408153)) (node (lf 50031738724379) (lf 21475369008) (lf 66528037642281) (lf 3342667)) (node (lf 29140078338053) (lf 7315496973) (lf 132506789224625) (lf 3391869)) (node (lf 91882494582086001678942224) (lf 136903762043093) (lf 140754603065534) (lf 102266661453876))))) (node (node (node (node (node (lf 872488965) (lf 123157382692916) (lf 872488965) (lf 872488965)) (lf 132503030849705) (lf 136903762043081) (lf 141304359002353)) (node (lf 82814444134824463330082835) (lf 12617998490) (lf 8265136760400524181660) (lf 3244315)) (node (lf 120409073885339) (lf 141300197744817) (lf 132506789159081) (lf 3342673)) (node (lf 1384489) (lf 14832738501) (lf 1007735) (lf 3539325))) (node (node (node (lf 40134926016521) (lf 116561118134336) (lf 40134926016521) (lf 40134926016521)) (lf 1482805) (lf 9150562459341049888920) (lf 141303956250817)) (node (lf 83418980732527781374738436) (lf 139101174472877) (lf 123710025195679) (lf 3522857)) (node (lf 103914654638229) (lf 1459212463857246212) (lf 13429734148749316948012) (lf 3277151)) (node (lf 1342104577880981547) (lf 123709085556937) (lf 25233924214) (lf 131951596797976))) (node (node (node (lf 42334217805837) (lf 117661971955796) (lf 42334217805837) (lf 42334217805837)) (lf 1507478) (lf 51133398294557) (lf 3350935)) (node (lf 14429708439) (lf 69823216705583) (lf 193520556818512) (lf 3440955)) (node (lf 14966579355) (lf 114912455614661) (lf 8523735147) (lf 3457387)) (node (lf 1062952877965025420) (lf 1531274456545771588) (lf 8523833435) (lf 138548935098396))) (node (node (node (lf 5435957257) (lf 138553498501216) (lf 5435957257) (lf 5435957257)) (lf 101716973658265) (lf 139103322218715) (lf 3326223)) (node (lf 119309428007061) (lf 140200551866543) (lf 1612353544764571686) (lf 3342661)) (node (lf 106113677861009) (lf 1786060) (lf 13577312605488510795824) (lf 3252619)) (node (lf 62125695688745) (lf 12618104422856248672278) (lf 2089087) (lf 102266124582956)))) (node (node (node (node (lf 2483134469) (lf 138550545711156) (lf 2483134469) (lf 2483134469)) (lf 132503030833321) (lf 136904298930389) (lf 141304358969569)) (node (lf 46730922074131) (lf 106115557187741) (lf 1826911) (lf 3440925)) (node (lf 119859250970779) (lf 141300197695649) (lf 7449976939) (lf 3539285)) (node (lf 57727112224777) (lf 14832738445) (lf 1007667) (lf 3441023))) (node (node (node (lf 92919001391241) (lf 131954281152576) (lf 92919001391241) (lf 92919001391241)) (lf 1387137825643986964) (lf 6376087579) (lf 9482770506747171569856)) (node (lf 117110136348821) (lf 139100905971869) (lf 140202699612375) (lf 3440941)) (node (lf 8117414157133615890572) (lf 14228750533) (lf 132507057627309) (lf 3408225)) (node (lf 59926672416811) (lf 123709085524113) (lf 141303956054201) (lf 92369446043676))) (node (node (node (lf 95118293082253) (lf 136353669906516) (lf 95118293082253) (lf 95118293082253)) (lf 12416622761) (lf 53332555767837) (lf 3514795)) (node (lf 1261021641035644936) (lf 12953575611) (lf 123710025212065) (lf 3277119)) (node (lf 88521357631641) (lf 114912455614601) (lf 140203907735727) (lf 3285391)) (node (lf 7449485359) (lf 1531274456545656852) (lf 2072701) (lf 102265856147496))) (node (node (node (lf 14026940557) (lf 2064508) (lf 14026940557) (lf 14026940557)) (lf 136902151184553) (lf 139103053766813) (lf 3522835)) (node (lf 7969822190145161576596) (lf 9371810785588751483038) (lf 8121098345) (lf 3457353)) (node (lf 7084274890716363292816) (lf 7315529805) (lf 132507192107185) (lf 3449251)) (node (lf 62125695672361) (lf 122060287959238) (lf 14093884496544902529086) (lf 117659287601196)))) (node (node (node (node (lf 4630814725) (lf 117660227125306) (lf 4630814725) (lf 4630814725)) (lf 106114751733905) (lf 136903762026649) (lf 141304358772929)) (node (lf 29139004497941) (lf 139100906021045) (lf 53332690001951) (lf 3227941)) (node (lf 1279072873654468628) (lf 9445602264933595545760) (lf 1941613) (lf 3490135)) (node (lf 10920940892388331913224) (lf 62127843418185) (lf 991351) (lf 85772107743256))) (node (node (node (lf 92369178460297) (lf 116561655005256) (lf 92369178460297) (lf 92369178460297)) (lf 12617973941) (lf 14832853147) (lf 3162371)) (node (lf 1237015) (lf 9298010295745849426076) (lf 1144037465621446814) (lf 3195187)) (node (lf 4228112407) (lf 1638599) (lf 138554371571884) (lf 3514795)) (node (lf 11068532859376786292772) (lf 5839167571) (lf 136904768684216) (lf 105563585773596))) (node (node (node (lf 148437157003280) (lf 1753174) (lf 148437157003280) (lf 148437157003280)) (lf 12953526425) (lf 68725718556749) (lf 3227913)) (node (lf 153933305774088) (lf 12953575599) (lf 8302034753247350751392) (lf 3440961)) (node (lf 123705863954585) (lf 128107668906181) (lf 62129856946281) (lf 3457393)) (node (lf 7449468967) (lf 120960776315028) (lf 1711436586065690716) (lf 117659019165736))) (node (node (node (lf 14027071633) (lf 139654083887216) (lf 14027071633) (lf 14027071633)) (lf 1531963) (lf 139103322218701) (lf 3277079)) (node (lf 1269787) (lf 21475369022) (lf 8121032745) (lf 3244363)) (node (lf 29140078370853) (lf 5167947789) (lf 141303419363537) (lf 3187075)) (node (lf 62126769446953) (lf 122060220711062) (lf 141304358756543) (lf 136350985551916)))) (node (node (node (node (lf 40133852209157) (lf 136351925076026) (lf 40133852209157) (lf 40133852209157)) (lf 3959857203) (lf 136903761928345) (lf 141304224686305)) (node (lf 46732801155093) (lf 106115557138605) (lf 12913153249393756520478) (lf 3375401)) (node (lf 88521223397525) (lf 1613893) (lf 68727060930637) (lf 3178845)) (node (lf 1044936280432255112) (lf 53331750363153) (lf 974935) (lf 102264782405656))) (node (node (node (lf 1155085) (lf 131954818023496) (lf 1155085) (lf 1155085)) (lf 12819308695) (lf 53332555817045) (lf 3252619)) (node (lf 1252017190694215698) (lf 35738356244511) (lf 1585320401457348688) (lf 3473717)) (node (lf 12819112095) (lf 44535120437257) (lf 62129856929839) (lf 3457383)) (node (lf 103365905588364) (lf 5839151123) (lf 8389615723) (lf 123155772080156))) (node (node (node (lf 11678236816) (lf 139652339056726) (lf 11678236816) (lf 11678236816)) (lf 16711622809) (lf 105180088500219139439820828) (lf 3162383)) (node (lf 88520954929289) (lf 140200686117023) (lf 9445746396616225063072) (lf 3547567)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 62129722695729) (lf 3391859)) (node (lf 16040583343) (lf 1761367) (lf 140754468831420) (lf 136350717116456))) (node (node (lf 1812111379) (lf 11585104749883086422042) (lf 121510330736797) (lf 3424537)) (node (lf 50031738707987) (lf 106115691421873) (lf 62129453998121) (lf 3440973)) (node (lf 1315075283132653572) (lf 100344827939109294114897932) (lf 8892402629997261095088) (lf 3416479)) (node (lf 97318524526761) (lf 119311441764505) (lf 140754602934462) (lf 105565196386356))))) (node (node (node (node (node (lf 1409359877) (lf 1474612) (lf 1409359877) (lf 1409359877)) (lf 132504104607919) (lf 119311441666201) (lf 141304359002337)) (node (lf 1220629) (lf 12752216218) (lf 9298167940976811344028) (lf 3277083)) (node (lf 120409073901723) (lf 141300197744801) (lf 136904835670185) (lf 3391829)) (node (lf 26940786663461) (lf 15906480325) (lf 974931) (lf 3359103))) (node (node (node (lf 40134926082057) (lf 117660629778496) (lf 40134926082057) (lf 40134926082057)) (lf 169328347856932) (lf 1794139) (lf 141303956119745)) (node (lf 99516339658901) (lf 139101174472861) (lf 140202833862871) (lf 3195179)) (node (lf 8117288054694580748428) (lf 117111747322053) (lf 13429788191944845393964) (lf 3318163)) (node (lf 1342130966160048171) (lf 132506252353741) (lf 206716307161192) (lf 136349643374616))) (node (node (node (lf 9887797112474236461060) (lf 123159530176596) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12752191638) (lf 68725718605853) (lf 3416479)) (node (lf 117658348617879) (lf 69823216705567) (lf 193520556802128) (lf 3522875)) (node (lf 12819095703) (lf 128106595147973) (lf 69826438324271) (lf 3244397)) (node (lf 1433647) (lf 1531274456545771540) (lf 8523833403) (lf 139648446742556))) (node (node (node (lf 5436219409) (lf 139653010145376) (lf 5436219409) (lf 5436219409)) (lf 136901614280873) (lf 123709890977949) (lf 3457297)) (node (lf 101715631349897) (lf 140200551866527) (lf 13208400242012188098598) (lf 3211591)) (node (lf 123705863905425) (lf 1679437) (lf 13577312605488242360368) (lf 3375481)) (node (lf 62126769446959) (lf 12618104419007622332438) (lf 69826975096895) (lf 105564659515436)))) (node (node (node (node (lf 4630618117) (lf 139650057355316) (lf 4630618117) (lf 4630618117)) (lf 106114751766673) (lf 123709622493337) (lf 141304358969537)) (node (lf 29139004465171) (lf 139101174472891) (lf 53332690034775) (lf 3490077)) (node (lf 1286173) (lf 141300197630113) (lf 7315742763) (lf 3359063)) (node (lf 57727649128457) (lf 8707854109071898083468) (lf 679987) (lf 3473791))) (node (node (node (lf 110511187435657) (lf 136352327729216) (lf 110511187435657) (lf 110511187435657)) (lf 169328347742228) (lf 6107586587) (lf 9482770506746634698944)) (node (lf 98966516727957) (lf 139100905906333) (lf 140202699579551) (lf 3457325)) (node (lf 2080595991) (lf 1630279) (lf 139104127393965) (lf 3440993)) (node (lf 59926403964965) (lf 132505178546321) (lf 140754200363224) (lf 94568469331996))) (node (node (node (lf 112710479126669) (lf 138552693194836) (lf 112710479126669) (lf 112710479126669)) (lf 12416622745) (lf 68725987057741) (lf 3547567)) (node (lf 153933305790484) (lf 106115691405487) (lf 123710025179297) (lf 3350935)) (node (lf 106113677910173) (lf 119310502125705) (lf 16108085422) (lf 3375473)) (node (lf 4228243499) (lf 121510599237781) (lf 1711436586065690716) (lf 105564391079976))) (node (node (node (lf 10805715081) (lf 2080894) (lf 10805715081) (lf 10805715081)) (lf 136902151184537) (lf 123709890928845) (lf 3178773)) (node (lf 7969822186296669536392) (lf 1581121) (lf 7584161865) (lf 3490121)) (node (lf 8265006124671624773784) (lf 5436448781) (lf 141303419363561) (lf 3473785)) (node (lf 35737416605713) (lf 999917878962077846) (lf 14093884496544902398014) (lf 123156845821996)))) (node (node (node (node (lf 1122313) (lf 123157785346106) (lf 1122313) (lf 1122313)) (lf 132504104607913) (lf 136904298930377) (lf 141304224751857)) (node (lf 46731190542357) (lf 103916399599773) (lf 69825498701855) (lf 3309861)) (node (lf 1279072873654468620) (lf 9445602264933595480224) (lf 68727060930667) (lf 3539287)) (node (lf 101166882300040) (lf 44535388905489) (lf 8121147479) (lf 92369177608216))) (node (node (node (lf 109961364504713) (lf 117661166649416) (lf 109961364504713) (lf 109961364504713)) (lf 103366442524820) (lf 14967070875) (lf 3187075)) (node (lf 17044108140563) (lf 9298023808193998979228) (lf 1144036915530088606) (lf 3375413)) (node (lf 6375596055) (lf 1753287) (lf 1957999) (lf 3539297)) (node (lf 11068532859376786292748) (lf 6107603027) (lf 1153058409375531192) (lf 109961632350236))) (node (node (node (lf 1302673) (lf 131955757547606) (lf 1302673) (lf 1302673)) (lf 16711688377) (lf 51132995575837) (lf 3178765)) (node (lf 88520954929301) (lf 12953575583) (lf 9445746397716005191840) (lf 3473729)) (node (lf 123708011454623) (lf 128106595131529) (lf 62129856946225) (lf 3482023)) (node (lf 7449600047) (lf 118761551593620) (lf 208915598770268) (lf 123156577386536))) (node (node (node (lf 14027202705) (lf 138555109113976) (lf 14027202705) (lf 14027202705)) (lf 67624193450027) (lf 123709890863261) (lf 3326231)) (node (lf 32437673631771) (lf 175926223028272) (lf 7047028777) (lf 3260747)) (node (lf 24741763391493) (lf 7315628109) (lf 132507057660081) (lf 3219847)) (node (lf 62125695639569) (lf 123709622509781) (lf 140203773386943) (lf 138550008840236)))) (node (node (node (node (lf 40134925950981) (lf 138550948364346) (lf 40134925950981) (lf 40134925950981)) (lf 3557187603) (lf 9150593986187843240136) (lf 141304224686273)) (node (lf 29139004465157) (lf 106115557138589) (lf 12913288357382577635358) (lf 3408169)) (node (lf 88521223397517) (lf 46734412161093) (lf 68727060930605) (lf 3277149)) (node (lf 1044936280432255112) (lf 62128917192721) (lf 2039929) (lf 116558433779736))) (node (node (node (lf 24740957921293) (lf 136352864600136) (lf 24740957921293) (lf 24740957921293)) (lf 12752191638) (lf 68725987057755) (lf 3285391)) (node (lf 1252047977422446610) (lf 69823350956091) (lf 1585320401457348688) (lf 3506485)) (node (lf 14966595743) (lf 12101532530700077023300) (lf 8523751535) (lf 3506535)) (node (lf 129754989985965) (lf 1744981) (lf 8389615707) (lf 1277980))) (node (node (node (lf 1187857) (lf 1835104) (lf 1187857) (lf 1187857)) (lf 106115288703145) (lf 105181121531399715726917660) (lf 3211535)) (node (lf 119307280507017) (lf 12819325103) (lf 7449665575) (lf 3178821)) (node (lf 106113677893777) (lf 8560262142083443753096) (lf 62129722499121) (lf 3424627)) (node (lf 1450033) (lf 52232641470487) (lf 140754468700348) (lf 138549740404776))) (node (node (lf 3422724115) (lf 12752224443) (lf 139103053717661) (lf 3490073)) (node (lf 10404368998033204142098) (lf 106115691421857) (lf 66527500509225) (lf 3178833)) (node (lf 1315079681447600132) (lf 14027432133) (lf 9445818464107209818288) (lf 3441021)) (node (lf 106114751783085) (lf 123709622509769) (lf 1153061708313116862) (lf 109963242962996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21a243ec1f105e5 0x123c260487f89da 0x12041b248818882 0x15342fd488388da) (w 0xa8c0b18316910b 0x5840a8805c910f 0x222e195838e9113 0x1aca446c2970381)) (q (w 0x1ae2447c65d0eea 0x224e3b488918efa 0x1dec44ac77d0ed1 0x174444cc5a3112f) (w 0xec410c85809137 0x227e2e085d0913b 0x1bd2450c6490d75 0xc1b0863b0eca))) (q (q (w 0x2296043823a9147 0x229e232847506c9 0x1b4c454c77d0e0d 0x22b623d83649157) (w 0x193c36d48af88d2 0x22ce10e82269163 0xc31dc63d0c75 0x22d636982f08c7b)) (q (w 0x15431c87770cbd 0x3e407b88b78006 0x22e608d81150086 0x1dac45dc76d0da9) (w 0x169c45fc2f5117b 0x230e28185b09183 0x1ce2462c24f0471 0x99c2d848c78f12)))) (q (q (q (w 0x232e08484389193 0x65a466c2510b61 0x2ac11c48cf805a 0x1362469c24f11a3) (w 0x10542d948d58762 0x1dea46cc25d11af 0x237636988db8efa 0x1b4a46fc2f50ba6)) (q (w 0x237417a48e18efa 0x239610e822891c7 0x1c2a464c5031191 0x22843bf48e78c9a) (w 0x169c327877291d3 0xc5a476c6c111d7 0x5d411348ef8422 0x23ce22984c091e3))) (q (q (w 0x191602a86450cc9 0x1340e246658dd2 0x23de056823a91eb 0x194a47cc1030501) (w 0x154015865d0eea 0x23ee3ad85908ca7 0x174a47ec16700b9 0x239c35f48ff88b2)) (q (w 0x1d6c3c487789203 0x19ea3adc5910ba6 0x241635c89038efa 0xd92483c64f0d81) (w 0x242e23b890988ce 0x1c4a486c7890da1 0xf943c6890f8eda 0x244e23f85e29223))))) (q (q (q (q (w 0x1daa48ac73909c5 0x2d412149178eda 0x246e15c82409233 0x247639d876d0f19) (w 0x1e1a48fc0b50489 0x113426049218f12 0x1cee3b6873a9247 0x17b4486c90d0f0d)) (q (w 0x1d3e490874e924b 0x1d42493c5630bd6 0x1b4c17d492991b6 0x1dec3be872c9257) (w 0x16d2497c4c1125b 0x1cd43994931882a 0xbea499c6d90e67 0x11fc2ef493591ba))) (q (q (w 0x24e623983d4926f 0x9041228147018d 0x24f612882389277 0xd8432f87770de5) (w 0x150429c893f80aa 0x15061fd85b28a73 0x1caa4a0c1450215 0x25162f589439242)) (q (w 0x16ca4a3c90d05ed 0x2494179494984a2 0x10742038858924b 0x25360b4885e9297) (w 0x181c414494f9056 0x254e27685a292a3 0x255620e84131099 0x16e24abc61b0b71)))) (q (q (q (w 0xeac1ae49598c32 0x16e620e85b892b7 0x1da2470c8e10d15 0xa7411a495d9152) (w 0x25863bb86a692bf 0x1ab24b1c8910da5 0x1aaa356c6bb0eda 0x1ddc34146ab8efa)) (q (w 0x1b6e47586da8d07 0xf22475c8bd05f1 0x114c08d4965876a 0x1926324872e92cf) (w 0xdfc1964969898e 0x16d21adc35d06b6 0x14ac2ee496b883a 0x25be28385b492db))) (q (q (w 0x8d24b8c265083a 0x25742d249738542 0x25de101805c92eb 0x1e04357c7570d5d) (w 0x1a46327869092f3 0x1af24abc41d12ad 0xb5411f497b8c96 0x76409e805c92fb)) (q (w 0x260639a878292ff 0x17ea168c2d100b9 0x186c2d9498385b2 0x261e0fe8196930b) (w 0x9120cdc1fd0335 0x10442da498984b2 0x6e44bc85d09317 0x263616c824692f3)))))) (q (q (q (q (q (w 0x8fa4c7c58b0ba5 0x17042e94991827a 0x1b6e36d82fa9327 0x234245ec8bd05f5) (w 0x191c495426584ca 0x265e11789958d72 0x1724acc41b12b1 0x96c2da49998a9a)) (q (w 0x16d24cec4111337 0xaac11a499f84ce 0xe1c1c285da9343 0x67e106819e9347) (w 0x269628a843b0bb5 0x1a2a4d3c963045d 0xb8c121468b8efa 0x26ae30185ae9353))) (q (q (w 0x8fa4d6c9010791 0x186c2d849af859a 0x26ce22584c69363 0x26d616d82dd00b9) (w 0xbe44dbc2b9047d 0x26ee23f83d49373 0x11fc4dec2a70bbd 0x267e283899e937f)) (q (w 0x177a4e0c2670469 0x14042d749c3855a 0x271e450868c938b 0x17ba4e4c2df047d) (w 0x177a328c6510f0e 0x271c11749cb8536 0x7f60fe805c938f 0xb424e6c4930bdd)))) (q (q (q (w 0x2a44dd42cf859e 0x273e25385fc85a3 0xb9c02e49d18c0e 0x22f42d242e585ca) (w 0x191c38383c885cf 0xbec17386d30b0e 0x274e30185de8c8f 0x1a3a4eac1050509)) (q (w 0x12ac2fe464d8c9a 0x275e16f827e8d1f 0x2766142810300ba 0x9344edc2ad0469) (w 0x277e126823493bb 0x1582379c6f306c1 0x97c4b945618a7e 0xedc22183ca84bf))) (q (q (w 0x40c17082808797 0x278e2c685d293c3 0x25b24f2c5450bd5 0xab411d49e78c3a) (w 0x1c224f5c0a713d3 0x27b63bf87098eda 0x21ba4f7c4ff0b51 0x17ba4f8c5a50b26)) (q (w 0x9e24f9c5890b1a 0x16142f849f58b8e 0x163c1e445f18be6 0xf922f9c09d0452) (w 0x10dc25949f7876a 0x15c0b949f9828a 0x1db43bf416f82de 0x27ee2dd85d082e7))))) (q (q (q (q (w 0x17c24fec7770c71 0xd824ffc53f0926 0x1b7a31bc6370de2 0x1bc619186f10eea) (w 0x76e03981db00b9 0xd92500c5930b45 0x81c02e4a038a52 0x16542d14a058436)) (q (w 0x2826102805c940f 0x1692505c4a107d9 0xa842ef4a0d8b26 0x18d43ba866e941f) (w 0x1742052c003014a 0x1d34366466f912e 0x1541658a118cc6 0x285614482349427))) (q (q (w 0x1c3a50bc2cd0501 0x274117470f8f12 0x11c420683da9433 0x286e23483d887b7) (w 0x174250ec893044d 0x16244924a1f926a 0x224c11449258b1a 0x288e06182449443)) (q (w 0x23c247ec15511f9 0x22ec33e4a25843a 0x33c514c2f1144f 0x90405a82b91457) (w 0x1cd433f4a2d848a 0x33c518c771145f 0x5040864a338b52 0x28de02881c4946b)))) (q (q (q (w 0x18fe1b0863f0ded 0x5dc0ca46f78e3e 0x28ee51085a89473 0x169251ec0dd032d) (w 0x13cc2d34a219442 0xf22520c595147f 0x9641214a43813a 0x106c2d94a458186)) (q (w 0x352524c25d148f 0x10242d94a4b804e 0x90a527c26f149b 0x96c1214a518186) (w 0x295606183f294a7 0x1c1a52bc2ad0f8d 0x1bd41b049039206 0x296e1cd84c694b3))) (q (q (w 0x1a8252ec8bb0dd5 0x186443348bb9176 0x298630b88c894bf 0x27ba531c933098d) (w 0x1db43504a65917a 0x22ee45d81948d43 0xed42d3895d078d 0x22f42d44a678b2e)) (q (w 0x1bfc3ba865c94d3 0x29b61d18a6b80aa 0x432325c64b0d45 0x28742d34a6f828a) (w 0x29960f48a6494e3 0x352539c26f11ad 0x197c02a4a75920a 0x29e60f88a6894ef))))))) (q (q (q (q (q (q (w 0x19f2327c64f0d01 0x260433f467d8eda 0x1a0644780548cff 0x223e10781ff00b9) (w 0x29ee2e889290ad1 0xf1a53ec4010b65 0x2a062ea8a7f93da 0xfd2351c97b0d45)) (q (w 0x163c1e3497b891a 0x1ae4383822b1507 0x2a1e1548234950b 0xf1a544c44b10cd) (w 0x105c2db4a8b8b16 0x112c1e34a8d8a02 0x2a461ab8036951f 0x8ca549c09d01a9))) (q (q (w 0x25a43b54a95853e 0x2a5e1cd85a912d3 0x92254cc1e914d1 0x27b42e94a9b8572) (w 0xd3c1fa49ed951e 0x22fc2d2434f87e2 0x2a7e33785a8953b 0x22563bd88950b49)) (q (w 0x10e2550c39d0681 0x4ec4c84aa388d2 0x2a961fc83d49323 0x8a2553c13b047d) (w 0xbea554c0d5120a 0x90a555c0d3144e 0x14043174aad84a2 0x2ac62da8aaf8b66)))) (q (q (q (w 0xd82559c09d1551 0x25455446fb8df6 0x2ade22985d2956b 0x2a0c5104ab98b82) (w 0x1da43be87070142 0x24041e34abb8b4a 0x1a7255ec2291203 0x94c4be469d918e)) (q (w 0x1304324871292fb 0x1c4e4ae83c48c93 0x1d4a32ac7650ca9 0x1b8a55fc76b0eda) (w 0x18d400146e38eca 0x5640964ac18eea 0x165c2d04ac3809a 0x2b1e2dd85ee958b))) (q (q (w 0x123e1dd848f07c5 0x2d4564c48d07e1 0x162444a89e29597 0x1aec0b985d2959b) (w 0x2884114858502e7 0x25d41e34acf959a 0x10ec11485890b1e 0x163c2c38a2092eb)) (q (w 0x1cd438583c715a3 0x27421d89750d7e 0x2b4e44a85d292eb 0x8a256ac5bb0b26) (w 0x161c55e4ad782e6 0xb641204ad98b12 0x121a56ec26b15b7 0x168a243c48b06c6))))) (q (q (q (q (w 0x16142e9448b89f6 0x1da43bf85a515bf 0x1ae435d877d0eda 0x15a235ccacd11e2) (w 0x30412346bb8736 0x2b3628f8868848f 0xf1a570c3b507cd 0x1da42d44ae38b0e)) (q (w 0xf12572c77b0efa 0x1c1c573c5d30b16 0x1da43b6877d0efe 0x26042eb4ae98ed6) (w 0x2b7c2d0470b8e16 0x2b743ec498195ca 0x20ac3d1843b0d72 0xb403c497592ea))) (q (q (w 0x169444b899295bb 0x2bae44a85d695bf 0x172576c70f0ecd 0x17f4577c2e905d6) (w 0x25de10a897695e3 0x2bce27984f50fa1 0x1f6257ac4a707d9 0xb5402e4af782ea)) (q (w 0x5a42434af985ae 0xe2c1b2416982b6 0x5ca57ec58315f7 0x16ec43741738b76) (w 0x1dac3b6877f0ba6 0x2bfe2ca85a50876 0xf1a580c43b15a9 0x25d457f4b03876a)))) (q (q (q (w 0xed438985a492eb 0x1740ff83168e27 0x1e2448a4aff936a 0x2c1604e8794922b) (w 0x205c41084931029 0x2c2621a8280960f 0x264a1c6c38d0381 0x198a572c4fb15ca)) (q (w 0x284402a46638e9a 0x1bc637883609423 0x2392585c5bb0ba5 0x1b7436087bf0142) (w 0x1a3a586c9930f0a 0x14dc2b3468f8c2a 0x28456b4b0f8722 0x17416788f895af))) (q (q (w 0x23e610781ff0546 0x1854145868f15fd 0xedc451468f85a6 0x2a141e381790772) (w 0xb8c13f4a858e0e 0x2236026888c9623 0x2762589c04d0379 0x16544a94b15852e)) (q (w 0x120c1c58a3692a7 0xefc15182cd1612 0x83c4ec44838b9a 0x2be24ecc2a30906) (w 0x2b3a589c2a31626 0x2c663d58b17813a 0x184c58dcb170f49 0xc5c18882551632)))))) (q (q (q (q (q (w 0x2c6c3098884963b 0x57c0a78b1900ba 0xefc21d8b1d02d2 0x2b7c40c4b1b8b9a) (w 0x10ec5898b1b0b26 0x2c6e41589d90546 0x84440d859515bd 0x20ac21d89d91636)) (q (w 0x1e74572879693b3 0x13ec51d4ae5962e 0x9545724b1b813a 0x2c4c1208b1d84a6) (w 0x2764415843b0906 0x2c741238ae48907 0x2c4e12a824695cb 0x17457c88f915c9))) (q (q (w 0x83c0ff82090876 0x242c41589d90906 0x242e04e87a28907 0x13ec50049d991ca) (w 0x1e2439c84e095cb 0x2c7e12c82408e73 0x2b3a53fca7f0ba5 0x30c1244b218142)) (q (w 0x120c59087b49647 0x10ec5674b258876 0x1802594c0a1164f 0x2b544104b2b894e) (w 0x10ec16c82cd161a 0x2cbe59087c6965b 0x2c24244838b0719 0x2cb42e683bf0516)))) (q (q (q (w 0x2c3459087b2871b 0x2c36474822e8913 0xe342444b2d8ba6 0x2a0c114438d8876) (w 0x1df436087071507 0x1c1e3b987690dba 0x169a598c4330bf9 0x9541214b338e0e)) (q (w 0x2cde123805c966b 0x10ec2c98abb0f7d 0x2ce43478b2e9673 0x121c1c6820f0876) (w 0x90a347c5cd077e 0x55c02e4b2f818a 0x121c0ff820f0d1e 0x12241c685cd077e))) (q (q (w 0xe3621d8483164a 0x197c3bb86a7034d 0x14440e8813300aa 0x27d413d85ed158e) (w 0x1de43c486c30f0e 0x16ec2c9821d1326 0x2be43fc87e500be 0x120e15c82d9059a)) (q (w 0x121e10a8203166d 0x13d44c0448984aa 0x264c3bd877d0ed2 0x12243e4843b0cbf) (w 0xc6418a828d0fca 0xefc2e6816904aa 0x2c9a244c43b0906 0x12262448799013a))))) (q (q (q (q (w 0x1fe2347c14f00b9 0x1fca353c6131602 0x1df43b486a712a6 0xa343f289930ef6) (w 0xefc0b482550622 0x122421d84830b9a 0x1a9e24683ec82d3 0x10ec0b48b170f31)) (q (w 0x1224185824082d3 0x5a621d848302d2 0x1f9c0b48b290f5d 0x1d9a0b4c975071a) (w 0x18ec342430b9242 0x6fa1c6c0ff0006 0x4141414483852e 0x18ee14b827e8913))) (q (q (w 0x1723bdc0ff04f9 0x23ea100c2130402 0x13fc2d348fb8f12 0x260622c8b2092eb) (w 0x1d9a580c2df0481 0x12343284b1791f6 0x2c862ca8a208ca3 0x170410e8b170b49)) (q (w 0x2c5e10e8a210782 0x2394592c8fb0d6d 0x2ca630889ce964f 0x5f431a87750d25) (w 0x128c2fe46358006 0x2ce644a85ce966f 0x25fa59dc5bb0b26 0x1e24361407380e6)))) (q (q (q (w 0x1b1a4bfc6b70d87 0x22542e846c78dba 0x112c59c48958b82 0x2cf627d88689673) (w 0x225456785931511 0x145404382d91032 0xb340b48ac3038a 0x9541888af9009a)) (q (w 0x14c259fc82b0546 0xd8c0e28b3f0c52 0x2be4026812b021a 0xc6c18882cd05ae) (w 0xa8c0b485cd04aa 0x11541b041c59056 0x18e631c80028a63 0x20ac31dc2cd0c75))) (q (q (w 0x112c04e87a0967f 0x1b743608adf11ca 0x2b7e40c85a50ee6 0x2c72544ca891631) (w 0x2c663d087a50896 0x112c3eb84fb10c1 0x2c6404e8ad91476 0xc5c188861304a6)) (q (w 0x16242c98a8905b2 0x71441582a315be 0x10dc0864a89967e 0x2be402688d50256) (w 0xa8c314831705ae 0x134059812c95bf 0x2392059c2a315f2 0x20843d58b19813a)))))))) (q (q (q (q (q (q (q (w 0xb2650882c8963b 0x17ac2b1813903ee 0x14c622185309423 0x17b42b181e51421) (w 0x2d060bc863c9423 0x8bc37a8b43843e 0x1b7436085311442 0x2a12298c5a50ee6)) (q (w 0x284428b85310a3a 0x1f3404e84fb0a7e 0x1da43be879d1036 0x1d4c3b387890f0e) (w 0x16ec2d2876b0eda 0x1b743608b1d13b2 0x185456f85a50ee6 0xc441298a89062e))) (q (q (w 0x5a40e28b3f0166 0x20ac1518225077e 0x1f8458d88748a63 0x14c42c485930f56) (w 0x2a2418b861515be 0x2cfc059831104a6 0x8941df8169038a 0x2b5a059c82b0546)) (q (w 0x27f433841c588b2 0x198c02a45318006 0x260405987be8cc7 0x1b0654585d28167) (w 0x1bd616c86130631 0x12ac2ff8b0f09b1 0x2a323b5c9b50c2a 0x9bc4ab47878c46)))) (q (q (q (w 0x27662cb85a492af 0xa4fec4f9152d 0x190400146438c86 0x190633080548007) (w 0x1a202ac65d00a9 0x199c034465d8cd2 0x1986335808480d3 0x88a042c66d0109)) (q (w 0x1be41b042238d6a 0xdf637e837c86c3 0x10c2333c7190861 0x1d1428944318e36) (w 0x144e3a185128cd3 0x1642335c75d0b21 0x1d8c2c8466d8ebe 0x16463b085908d6b))) (q (q (w 0x144a333c7890ccd 0x1d5c37645138f12 0x1be63ab873c8ddb 0x1a237ec7570ea9) (w 0x1d5c33440698eae 0x1bbe39a86ee8cd3 0x197238ac7350e29 0x1cd4330465d8e6a)) (q (w 0x19ae3be866a8cc3 0x19b2375c76d0dd5 0x1b74358466d8eda 0x1a9636e86a48d63) (w 0x152042c6dd0109 0x1ddc32c40558eea 0x1b763bb86e08cb3 0x1bca31cc7770c71))))) (q (q (q (q (w 0x1ddc11146e18eee 0x19ce3b286728447 0x1a6a34ac7650d29 0x1d34381469b8eca) (w 0xe39380028de7 0x19da1b0c72706c1 0x1b3c34446778d9e 0x190e36786428d13)) (q (w 0x2962367c4350509 0x1744223845b0b7a 0xe1c1ec47038bae 0x87c31e47198716) (w 0xbc1d780788e37 0x1cd617182868e4f 0x1cf61088629062d 0x9541888247111d))) (q (q (w 0x1d16166828b0e87 0x1ca20fec20b03f9 0x22c417a474d8c8a 0x1d5e28b893e8eab) (w 0x184426e475d83ce 0x114c08a475f8762 0x1d8e51380d48ec3 0x1d4e2b486a10ea5)) (q (w 0xae43b2c48d0bf9 0x1dd60f482f28edb 0x131a3bbc1f505f1 0xe6c52583430786) (w 0x4aa1e1c02709fa 0x1aa40d3410d821a 0xe6449f477d8006 0x284620285ae8f13)))) (q (q (q (w 0x23c2542c09d0451 0xf1a544c6d31122 0x280c3f94a8d8772 0x7ac01f81b8952f) (w 0x9c27e819495af 0x2c3e01080d495bf 0x2c6e2488497127d 0xa9458ec52b0bc1)) (q (w 0x166429f85ec967f 0x27362cd89cc968b 0x1b445a3c9211689 0xe741c98b1a9693) (w 0x2d265a482f29697 0x171c15f8b4d83ea 0x171c15f8b48969f 0x10f422486fa9693))) (q (q (w 0x2d4e05188a296a3 0xf0a5aac2510469 0x1ccc36a86eb0cfa 0x2d2440743c38db2) (w 0x2d125abc1f50c06 0x295c11b4b598b8e 0x2d640678087012e 0x248433e8245016a)) (q (w 0x180c17c86d10daa 0x246c5ab825103ea 0x16d252bcb5704a2 0x171c4e64b5784a2) (w 0x295e52b87a296b7 0x2d7604b844d078d 0x2d7e06284b307d9 0x295c5b0c61b1055)))))) (q (q (q (q (q (w 0x2d8e387867894af 0x2d9636988a916b9 0x202252bca571031 0x25c5164b6796aa) (w 0x1fcc3e081e916d3 0x9445b382ab055a 0x185c52b882d1012 0xbca52bc7a30c36)) (q (w 0x2da43db4b679236 0x21c05a80d096d7 0x1efa5b6c239048a 0x7d4156825116d2) (w 0xafc4e64b698bbe 0x2da44034b6f8b8e 0xa844154b698f46 0x201c5b48b718bbe))) (q (q (w 0x9c5b54b6994ae 0xbec36a867d16da 0x7a43f84b6b84a2 0xab45b5cb6b16e7) (w 0x16cc20285df0556 0x2d9417d4b7584a2 0x215c3e081e9076a 0x108428088610fe6)) (q (w 0x2ddc20b8b6a96ef 0x2dd42ef82ab055a 0x1e8c12885b30b62 0x18dc37f4b6b96e2) (w 0x2dac4034b718746 0x239252bca5716d2 0xb0c3204b69932a 0x125c05f4b6b8582)))) (q (q (q (w 0x2dde0ba899696eb 0x7d45bccb691031 0x2d7c1f94b7b813a 0x2d865bd8b6096bf) (w 0xafc472896305e9 0x21d440d882d16fb 0x186c301861716c2 0x2e431e4b61813a)) (q (w 0x2e06200885e96ff 0x14225bcc09d16f1 0x29ac1d04b838aa6 0xabc29587c094d7) (w 0x2e1e0ba87f0970b 0x22da5c4c3b516b9 0x21a25c5c0bb0172 0x24145254b8d8a56))) (q (q (w 0x2e342ed49059432 0x2e462808868971f 0x2dec5c78b7316f1 0xa944154b7996c2) (w 0x16c25bdcb610bbe 0x2dc3304b8f84ae 0x18f432283b901f2 0x6840d18a590df6)) (q (w 0x9220d0c09d043a 0x2e3c4154661816a 0x1efc5c4885e9727 0x16cc20b840510aa) (w 0x177c1538b8304ae 0x1afc5c988e71056 0x2de45bd8b87045e 0x2dee3d1809d16c2))))) (q (q (q (q (w 0xc6c18a82d7111d 0x195a5c4c2571707 0x6d402381a30c6e 0x10c0d04b958372) (w 0x2b5c0dc81b5008a 0x286435e86af0d7e 0x9c41d404382ea 0x2d412b82448343)) (q (w 0x27441d802701a2 0x87454286bf145e 0x2e4c41588191722 0x295c5b08b7916f6) (w 0xafc17a4a578f46 0x2d864b1822695af 0x158a52bca571091 0x123421c4b798e9e))) (q (q (w 0x113408a84c101ea 0x14ac2f14b7b812e 0x13c429f89269723 0x2e4e1258234924f) (w 0xb1c2f74b978542 0xedc21e83c69733 0x2e7605a80ce9737 0x156e262855b0be1)) (q (w 0x2e7e29f85990bd5 0x1bf435e4ba1891a 0x2e9650283169747 0x2d6252bca5710d5) (w 0xa745aa4ba78572 0x28b61288a2c9753 0xbea5d5c2b90bd9 0x28121e1c1f50786)))) (q (q (q (w 0x243417a4bad85ae 0xafc5d7cb6f121b 0x295e52b886c9763 0x2d625d9c2a51705) (w 0x12b41b24bb5857e 0x2ee615f85ee976f 0x1e325ddc09d16f9 0x1be4270466d8cda)) (q (w 0x295c3ec46f98f1e 0x295e22483228f1f 0x2ef61dc83c70792 0x18e45dfc3b911f5) (w 0xb142a185ec9783 0x14843704bc38b8e 0x26c31c45218a32 0x125c5cc4bc5811a))) (q (q (w 0x2ef405f4bc78b8e 0x29dc33186dd0cea 0x33c06a8b0f0036 0x7dc1cf865c8dbb) (w 0x2f0453b465d8042 0xf241b88322977b 0x1b7c31c83b9078e 0x2e625e0c05514ee)) (q (w 0x2fa5ccc5c7026e 0x241c58c4bc98a62 0x2f2e2c985a50ee6 0xf431c865d14ed) (w 0x1e3c5e58806979b 0x2f3e24980be9797 0x2f461db8429078d 0x33a5e9c137019d))))))) (q (q (q (q (q (q (w 0x2ef43b34b999732 0x18244154bbd8b4a 0x18243fe4bd590de 0x187c43a4bd7901e) (w 0x18144164bd98c12 0xbca5eccbd91066 0x3425edc1e30576 0x400d8bdd817e)) (q (w 0x198c36f86750646 0xaf417a4bdf80aa 0xdc45ed8bdf17c3 0x28bc47386d30792) (w 0x224427f85870b2e 0x28ec5108ad90d7e 0x26e25efc21d11ca 0x16a405a87731162))) (q (q (w 0x202427d81f51466 0x3525f1c80f0c0a 0x2f7c35f8021145e 0xbbc1398be311ca) (w 0x29a25eac59f17aa 0x2f8e27d8bdf83ea 0x203c5eb86051012 0x1e3c5e58bd5013a)) (q (w 0x299c52b89649797 0x15436f84fb0dba 0x1b7606a801b1496 0x199a52bcbd10939) (w 0xedc07d844517a2 0x2e5e5cb882a8ccf 0x23ea5eac5490bd9 0x18e434c4bd7876a)))) (q (q (q (w 0x193c5874be5802a 0x2f9e2c985a50ee6 0x25941e3837108bd 0x1c74392849d076a) (w 0x1c765e880550cc6 0x117e31f871f08bd 0xdc61e383710791 0x1dcc4588ad7172d)) (q (w 0x2ef25cbc5930b4a 0x12f2000c0010442 0x3525dec3990892 0x431c8be98036) (w 0x16943b9864f14ee 0x2fae1b886e08003 0x29dc000858b0b92 0x88447d40019736))) (q (q (w 0x540ca4bed8ece 0xe6c1914bef8036 0x1b7c29e856717e3 0x2fbc31e8ac114b2) (w 0x2e6c1e4837117da 0x1dcc3b786fd0d4a 0x193c5ee4bed83ca 0x2fce5cd88a297bb)) (q (w 0x178c15082ab0fcd 0x14f42b185150a32 0x2ef400d8bf297eb 0xed41dc849f17ba) (w 0x1dc43998b9b17da 0x19c427d85a50ee6 0x2fbc1914bbd8e42 0x1a9427d81e50792))))) (q (q (q (q (w 0x18dc36f85a50ee6 0x159a5eecb9b06e2 0x9c1cd819303aa 0x1dbc37e87730d4a) (w 0x162c5ee4bed83ca 0x169427d8bed177a 0x15a41b983cc977b 0x2ef437083990892)) (q (w 0x13ec00081e517ea 0x1dbc37e8b9b17b2 0xc8c4b240018b4a 0x2ef60fa82e683cb) (w 0xe8c2628b7f093d 0x2fa5bfcb9b06e2 0x19d45bf83b50772 0x198c32086ff0e4a))) (q (q (w 0x292c0678bbd00aa 0x1dcc32780d50036 0x2f6c2d287710e66 0x16943b988b10002) (w 0x2b0436f83228003 0x9ea5ecc3c916ff 0x2f663618bd90b1e 0x1d9c5ec85c91145)) (q (w 0x6c26084490b4a 0x4d409b80b7025e 0x452580cf01aa 0x1dcc3b8864f0e66) (w 0x62ca8b9b0b4a 0x13ec0fa88eb0b51 0x28bc36c82f4816f 0x21bc302886897b3)))) (q (q (q (w 0x2f763b885a909f6 0x1eba000c00111ce 0xf325f6c2ab055a 0x21821b4c36b06d2) (w 0x219a5f9c6070c0a 0x2fd65f988750c3a 0x219a4a8c9511065 0x25425fbc6090c42)) (q (w 0x45fa8bf717c6 0x2c3c5178bdc8003 0x2f2c3c78b970002 0x21c4f487be8003) (w 0xab43da4951812e 0x10f426047b58542 0x2f7615f8774972f 0x25facbed0f6a))) (q (q (w 0x2962000cbcb12a2 0x18e431e8a770a7a 0x117e1b8845e8a7b 0x19ae11083b90cd5) (w 0x1e8a4a8c21d04f5 0x14fc2b140018002 0x18f45b54bcb83ea 0x87c5fcc17917ef)) (q (w 0x2ff638d8a5897f7 0x1f9a000c0011031 0x17e25ffc1ed03ea 0x11342608c01891a) (w 0x1ccc53488330f6a 0x300e15085a90ee2 0x17ec577805f0a79 0x2e405d8bef088a)))))) (q (q (q (q (q (w 0x165c4fb896514ce 0x136424684a7104e 0x2f8c41987b51052 0xe4429b8c0306d2) (w 0x14545ff85690ac6 0x177c2ed82a10556 0x1bf435287670e1e 0x1da445487730ede)) (q (w 0x17ea29ec4fb0b52 0x14bc1b24a678572 0x300e58c880697df 0x30162d48773120e) (w 0x1ed229ec53d09f6 0x1ff2603c5df17c6 0x1ec42ef82a717c6 0x14f404e8097180e))) (q (q (w 0x1da445486dc8a7b 0x1dcc3278b9917ce 0x1d9c49085931786 0xe8236ec4fb0b52) (w 0x1c142b483691496 0xed45f543a18c8a 0x17b45e8849d0a76 0x14841d04bd18bde)) (q (w 0x2ffc3f385218cce 0x177c15082ab17ea 0x22c436e8bd1057e 0x1da4454876f0dfa) (w 0x2f9c322872914ee 0x1dcc3278b991786 0x16a43b389210b8e 0xc5a3f3c59309f6)))) (q (q (q (w 0x20ac1d08beb83be 0x14821d0c5e10a2a 0xa9c3f187b103da 0xe8458c87fd054a) (w 0x1b745e882b9057e 0x29dc32287290fce 0x241c3278be71732 0x1bf43b488a90ee6)) (q (w 0x24842e38bc30ede 0x164c27d85a90ece 0x14865ee87e28743 0x177c15382af0ffa) (w 0x27404b8c070f62 0x1dcc458853d0742 0xd921d0c4fb0b52 0x2fb429ec52916f6))) (q (q (w 0xaac53481e90fe6 0x1dc439987730d22 0x14f43da46dd8b52 0x1a4415086dd105a) (w 0x16a43b887330ee6 0x1b7615687be8a7b 0x1fbc2fe84a3152d 0xbec15c81e90ff2)) (q (w 0x14f441582ab05ea 0xa842d487731162 0x18da29ec5db0bbe 0xc8c36f81b50346) (w 0xdc406a801b031a 0x1aac454867d0cce 0x1b4c36a85850b0e 0xbec17386470da2))))) (q (q (q (q (w 0x1fc427f851516e6 0x14f43df882b0bb6 0x177c15082ab055a 0x14f62cb89f6831b) (w 0x13d41d0818d1809 0x201c36e85de831b 0x6360c6809d012e 0x20aa1d0ca0310d1)) (q (w 0x16943b988b115ae 0x300c2ef82a10b26 0x164c2d28773120e 0xd94294882c8c8f) (w 0x7ae0f581948ccf 0x1e3c40c86470319 0x1dda000c7a30002 0x12342f7418d857e))) (q (q (w 0x21b400088488c8f 0x1aae1258ada8003 0x2e621c7c051071d 0x193c3b389210b26) (w 0xdc437d478f8ee6 0x172e2c585c90b96 0xc523b5c76b15fd 0x2a523dac2d90496)) (q (w 0x6c51c47e78496 0xc6c5d683149473 0x235256dc24b152b 0xae457c85ef091a) (w 0x2dce47a8af895ff 0x1f225bdc1f905cd 0x43ec4b9983e2 0x115428e85ce975b)))) (q (q (q (w 0x1e3c587893e97a3 0x185443785931786 0x1d9c490882b10be 0x2f9e2d487730c9e) (w 0x2fc09a812f04f5 0xf244b2858f0772 0x18dc33b86df0646 0x1eba5fac01b0df6)) (q (w 0x228a5ffc29f053a 0x2f9c602c08d0136 0x174c28b844b0886 0x1da446d8bd10ba2) (w 0x11725f3c5c10b52 0x2cbc447445d8dee 0x14ec2f646f78622 0x2f7c5f38848965f))) (q (q (w 0xafc2f64bdf975a 0x18444374be78b26 0x30264348c0790be 0x302e3de82a90fdd) (w 0x30363e082a90fe5 0x17042868be71811 0x303e0f982fa97cf 0x110c5f38be1127e)) (q (w 0x17442e9844b06ee 0x1d9c49085c117b6 0x1da446d87731162 0x151e2a385ec97cf) (w 0x2e44514c11858a 0x3542f7801b093a 0x248449f82c51466 0x164c3b9864f0ece))))))))) (q (q (q (q (q (q (q (q (w 0x1b8439085a90f1e 0x304e38083a28e43 0x3056046809b0c85 0x2f9e2d48be71055) (w 0x305e42f862910d1 0x16a43b488db113d 0x18a6314885e9833 0xd8629283610e91)) (q (w 0x2f9c2e9844b182d 0x17042d4876911b6 0x14965d68bdf1092 0x1dcc3278b0f0e41) (w 0x18e2390cc150b52 0x239453b808b0132 0x1d265ed8be1181e 0x16a25efc8b1120e))) (q (q (w 0x2f9e4128bdf0ee6 0x9f413d81cf034d 0x18f43548a590856 0x22c04c83770006) (w 0x289447289930ba2 0x1da4361890711b6 0x8742e087670ee6 0x1aa62258ad4834f)) (q (w 0x1e8a5b9cb730621 0x75c49f45258a4a 0x78c16082f2982b 0x306e0f482fa982f) (w 0x2ca292c5251031 0x227c5d64c1d8422 0x307e2d4876911b6 0x1dee2c783b90ef5)))) (q (q (q (w 0x18f2610c44b10bd 0x1dec47d822117d2 0x165432086630d0e 0x26c45b477b8d86) (w 0x143c3bd8c23811a 0x110c22c85c10ef7 0x1154221864f127e 0x22c46078bdb17c2)) (q (w 0x30962d487670ee6 0x20aa3bdc77b127d 0x307e5d68c1f184a 0x3540678a4b17e9) (w 0x170460f85d297eb 0x16a43b488db175a 0x77c125831a983f 0x1fe41088874984b))) (q (q (w 0x1ed612587b50636 0x30443da4c278b26 0x17042218bf49823 0x1dcc32787670d86) (w 0x1da4454851d0a2e 0x236c2e085d30b52 0x228a614c5a90ed2 0x23428e85170886)) (q (w 0x2b7a615cc290136 0x1b7c0bf8323184a 0x2ffc1128ac10d26 0x1a9460283b7078a) (w 0x2343b488a90ee6 0x30ac2d480970136 0x145c28f851d1852 0xf163c787b482ff))))) (q (q (q (q (w 0x6423c7c5c111fd 0xf120c8c1d5039a 0x304445b43c597fe 0x2c3c5f48bff1242) (w 0x193c3b383610cd6 0x309c1e287690ee6 0x2fd21e2c5a917fe 0x1dcc32787670d86)) (q (w 0x19ae2d487691152 0x110c22a83c50a36 0x236c3c78c190b82 0xc521e2c5a90ed2) (w 0x143412587b51756 0x17041e285d28f6b 0xf162d4876911b6 0x309c1b089210f69))) (q (q (w 0x146c45147b597fe 0x170422184550f6a 0x1da446d878f0ece 0x174c04d808d0b52) (w 0x307c60c817f078a 0x14942d4876911b6 0x5fe4248bad0b82 0x9e43f582b911dd)) (q (w 0xf162e0850f0a36 0x1dae0ef820f0ed5 0x17ba3dac1370981 0x5fc3d148ef8616) (w 0x2f6c5f0877a82ff 0x1ff42218455181e 0x2c643c785d30ba2 0x22c4327890711b6)))) (q (q (q (w 0x16a43b387730ed2 0x2f9c400477b8b82 0x1dac443477b8ef6 0x1c8437d476b85b2) (w 0xc6c10789b48e43 0x1dac4074887862a 0x147c3f182a30e42 0x17443b786fd0a2e)) (q (w 0x1154221878f0f62 0x17042e9844b100a 0x241c58c876911b6 0x2bfa390c5a90ee6) (w 0x1cf416c880f0b26 0x146c602866a8e7b 0x174c22a84430ba2 0x16a43b488db0b82))) (q (q (w 0x1f8c151873c8cd7 0x201439088090cd6 0x2c642e987b10896 0x248448388db0f1e) (w 0x16a43b387730ed2 0x14940bf877b0b82 0x145c2e8466b975a 0x17043b481a711b6)) (q (w 0xa8c3dc47218b52 0x17443f58095078a 0x241c46d8a2511ca 0x1dcc3b481a70d86) (w 0x1c8442585a90ece 0x1dec3358801043a 0x5fc5d685c10a4a 0x264c2ca8b16834f)))))) (q (q (q (q (q (w 0x1e6c503876911b6 0x2eb40bf81a70f3e 0x83c47a417f9032 0x5fe27a817e834f) (w 0x1bea1e2c44b15a5 0x1914291851b0886 0x19ae22c8ad48a4b 0x17040fa89350ba5)) (q (w 0x1cf622588de8e43 0x112c3b5c4930981 0x237e22587208ef7 0x158c1cf83990a71) (w 0x3dc08a45398ad2 0x23d61cf89b281ef 0x2d52503c1f505f5 0x251425e4aff8552))) (q (q (w 0x1d3e3a78566928b 0x29ea443c29d110d 0x292a58bc51f03da 0x1a2437d4bab812e) (w 0x9e413d850f01fe 0xeac20b84dc8d13 0x23a44c94be78c46 0x24fa5ffcb1917eb)) (q (w 0x30161e68b9b063e 0x3046128891f01a5 0x30662e888e9044d 0x307e2cd84930bd5) (w 0x158a612c67d0e5d 0x309e4fd89299252 0x175a443c263110d 0x93c1224c29926a)))) (q (q (q (w 0x30b604a82289857 0x24e00d809301a9 0xcca617c32907a1 0x95c2d946658cca) (w 0x33c56584c09863 0x1992619ca2f0e66 0x199627184e10302 0x4c4024865914ed)) (q (w 0x8aa61ac1150236 0x5e445b49ad935a 0x224445485f2986f 0x30e614882348be7) (w 0x188c2d785010669 0x282610c8a089877 0x26b6004800b1359 0x22a411580151485))) (q (q (w 0x26b406a867b1122 0x243b14c3d8132 0x1d8e04c899705f6 0x29f2373c6e70665) (w 0x99c61c4c3f8c1a 0x310e1fd83ec9883 0x311617a89631631 0x1b5a623c8dd0ba1)) (q (w 0x312617b85690dfa 0xca245dc8bb05f5 0xe141944c4b9346 0x1bb4398438587aa) (w 0x313630185b28e63 0x313e23886190bbd 0x17ea523c269148d 0x314e29b8c518c06))))) (q (q (q (q (w 0x24ea62ac7150e7d 0x2d8c0674c57849a 0x22bc2ef4b6387ca 0x316e20685b298b3) (w 0x31761e38903019d 0x2a1262fc6a315bd 0x7742a74c619122 0x31964b18a8498c7)) (q (w 0x1c42633c46d06c9 0xf1c1f18c699152 0x31b62268c6b876a 0x1e341f1858b183d) (w 0x138439f873b0e2a 0x31be30d8c308e7f 0x177a638c919019d 0x10446184c738876))) (q (q (w 0x31de45882fa98eb 0x2d9a63cc2ab16a9 0x22a41e34b679162 0x31f623485de98f7) (w 0x16ba63fc9630451 0x292a640c501083a 0x14045084c83812a 0x241604e89049423)) (q (w 0x321629582ab0bb9 0x17aa3c4c39f0f11 0x11a41ea4c878b8a 0x322e0ef81969913) (w 0x24fa646c1f5128d 0x10ec1e84c8f8b8a 0xb040f382f89923 0x32561da83e29927)))) (q (q (q (w 0x17c2647c5c3191d 0xb042a181e70e9e 0x325e0fc82fa8e9f 0x11a64cc53f183d) (w 0x17c264dc0550cae 0x91415c80b51222 0x24cc26249118482 0x327e36a82f8993b)) (q (w 0xbd263bcc770e6d 0xe6c2624c7f98fe 0x312e62583d09943 0x223c1894ca388e2) (w 0x329e30785b2994b 0x284a654c53f184d 0x912655c493092a 0x9a44b54cad84a2))) (q (q (w 0x32be6078b6a92d7 0x2952658c5f50481 0x19cc05e4cb3866a 0x173c49684bc996b) (w 0x13bc1988340897b 0x32e603d80bc996f 0x25ba496c92d0bad 0x31ec3964cbb880a)) (q (w 0x32f649085ea98f7 0x2fa65fc46b06c9 0x330606a80d3011a 0x15861cd84ef0ac1) (w 0x330e17a8a2701a5 0x174a662c921158d 0x2745474cc7925e 0x112c4f64cc9876a))))))) (q (q (q (q (q (q (w 0x2d0c11449ed876a 0x14ec49f4ccb845e 0x16f42e84ccd8a86 0x79c3ae893f199f) (w 0x333e28b8cce99a3 0x24fa669c5071315 0x90266ac2c10586 0xfac1214cd784a2)) (q (w 0x162c4804cd98bfa 0x2744f185d3150a 0x241c3848a829203 0x27448087850efe) (w 0x53c57c8ca49203 0x31c1214ca582be 0x15ce2b9898299b7 0x18e438d808b0451))) (q (q (w 0x271266eca770c82 0x26438d49c58822 0xf5266fc22f044e 0x338e0438ce18876) (w 0x8ba672c25b1185 0x339e04a8a7594ea 0x235a674c8db0e21 0x10fc52c4ceb8c1e)) (q (w 0x174c2e8837719db 0x33c62df85d299df 0x182c4644cf3887e 0x123c67485d29193) (w 0x182c2d84ce98b7e 0x2d1429f8b7899eb 0x2de65bc85ec99ef 0x17bc67cc9430981)))) (q (q (q (w 0x34c327879299f7 0x10cc57e4cfd939a 0x1bc0388be709b6 0x188c1d5835d006a) (w 0x112c2604035882e 0x329e1318ca697cf 0x338e1148ce30ba5 0x1b8267fc70f07d1)) (q (w 0x1d72680c43f089e 0x33d23aec1f90a3a 0x263c5474d038a06 0x263e46d88a90896) (w 0xcd2682c725093d 0x146c2e84d078a0e 0xfec1ea4d098b7a 0x34361fd85b49a17))) (q (q (w 0x60a687c7390ecd 0x168a34cc6390d32 0x344e2ca8d1189ea 0x76a68ac0650989) (w 0xb6418a8313154e 0x1a3e0af868e83b7 0x2a9e24085290bc5 0x8a268bc52b0561)) (q (w 0x346e38d8d19811e 0x190268ec3fd14a9 0x131c26080670272 0x3040784d1f8396) (w 0x18c5094d2184b2 0x8a42c485a49a47 0x1b4c36a8891122e 0x2aee2268aba9a4b))))) (q (q (q (q (w 0x27ea693c2b9163d 0x33c2694ca01112e 0x2545674cf1888e 0x18242fe4d2b88a6) (w 0x34be06d82449a5b 0x110622084910981 0x23da698ca1d0b51 0x2a2c2e74d338552)) (q (w 0x166c249873e9a6b 0x16ec55b473f8662 0x34e62298cc69a6f 0x174a69dc4591605) (w 0xe40784d3d8896 0x34fe4db85ee8073 0x7604c801d01a9 0x20ba0a0c141018d))) (q (q (w 0xa54150881d057e 0x33633f80cc903b 0x124c6a0c44d19f5 0x351604389ec9a87) (w 0x17ba63dcc7b0981 0xb6c4424d47892e 0x352e30185b09a93 0x27da6a6c2cd0625)) (q (w 0x31a62498cc918d2 0x3326415862510d1 0x353e41686171061 0x353c312861b10e5) (w 0x20ac0f887f09a9f 0x124c29f89109aa3 0x1fb2488c3b50b3a 0x212a6a9c82703e2)))) (q (q (q (w 0x21d26aac84f0c2e 0x24f26abc8730c06 0x9026a2c5bb1a8a 0xa541404d5985c6) (w 0x2dbc15f89469ab7 0x29fa6aec2951032 0xf1a6afc09708b2 0x1c2e04b84590e16)) (q (w 0x1faa6b0c293046d 0x170440c4d6395fe 0x31ee2268c7a9acb 0x2f562cc82c117a9) (w 0x27ea6b3c2cd0481 0x5041214d698a3e 0x35b60a087349ad7 0x24b6229892d098d))) (q (q (w 0x17421c2c38507ad 0x236c5734d6f9aca 0x31542704ae79152 0x318c2fc4c5587c6) (w 0x24b61cd892c98c7 0x13841f485371801 0x3122600c70f118e 0x25c5404c498736)) (q (w 0x1ad26b8c3b508b2 0xa4c6b746b58e2a 0x35ce17185fa9adf 0x17aa2a8c5510b01) (w 0x51c1204d758b76 0x162c1f14d77848a 0x13126bcc493139a 0xe742634d7b873a)))))) (q (q (q (q (q (w 0x35fe14a82349afb 0x13be277853f0e7d 0x2d7c1b18433185d 0x2d7e1fd83351886) (w 0x36061478d6b142d 0x24ea6c1c4931941 0xb346c04d858192 0x2dce1518b729b03)) (q (w 0x21526c3c44b1201 0x362e41d8d8989de 0x16da6c6c2950bbd 0x18e26c7c5030c46) (w 0x2926c8c229013e 0x140c2db4007800e 0x365635182269b27 0x25b26cbc433096d))) (q (q (w 0x116462e4d998c2e 0x2cfe30f8b3e98bb 0x33aa6cdcb8d0fe1 0x2fbc54b4ceb84de) (w 0x69e15181a6952f 0x30b26a4c6131a91 0x140401a4c2d843a 0x60c28000806b)) (q (w 0x359a443c60f110d 0x167439c4d9d84a6 0x249e2cc89269b3f 0x32924d6c0a31359) (w 0x166c6bc4ca58546 0x15ce2bc85729af3 0x24ba2bcc1f919a1 0x24be2dd85d30926)))) (q (q (q (w 0x165c3894cd18896 0x317604b8c5c8e27 0x10e26d0c4690bb5 0x9c46c74da3820a) (w 0xed455e4d8f8836 0xd926d2c44d0142 0x14044c54da78a5a 0x36a60538d609317)) (q (w 0x36ae22c83b514fd 0x22442f68589044d 0xbd436886d31242 0x36be01380d29b5b) (w 0x1b426d8c44f0bad 0x2fa662c2f5198a 0x6526d9c6630cea 0x840694db58d4a))) (q (q (w 0x17bc0eb85ea9b6f 0x36ee0bd871a9b73 0x9f411381af0ba1 0x1da4361890711b6) (w 0x6be10e87670ee6 0x342a6dec9170b4d 0x2345464dbf810e 0x370e04e83c69b83)) (q (w 0x1c6a4eac29713a9 0x7cc5b58dc5813e 0xbec17a822f044e 0x236c4f182289b8f) (w 0x13bc3f04dc99122 0x945504dcb8fb6 0x21bc30588689543 0x20cc30688289b9b))))) (q (q (q (q (w 0x37462c285d09b9f 0x374e3fa860d0ff1 0x37562ee838b0bbd 0x2544cb4dd78c06) (w 0xc9c23e83d09bb3 0x21a427e883a9bb7 0x377e23e83649bbb 0x37863ec84f110d1)) (q (w 0x1f5c3e88dcb0fa9 0x378e5f785e29b97 0x37964ea829708fe 0x20b441184ef1065) (w 0x50c02e4de79052 0x275402883649bd3 0xa5c6ef812a9bd7 0x37743ec4ddf93aa))) (q (q (w 0x16ec4e64ded8aa6 0x1f5c0fa88609bdf 0x37ac10081bc9be3 0xa5c13f82850286) (w 0x20240fa87ca9be7 0x21bc2dd8b449beb 0x37de3bb86d11242 0x16ec67b81f51055)) (q (w 0x33dc6fb883299ef 0x37843ec886d10d2 0x377a67bc2b905c6 0x82c03981d91bd2) (w 0x377e6f58297037a 0x37cc0e1851519ed 0xa5c6f58de511f2 0x37ac14b81bd1bbe)))) (q (q (q (w 0x33de0fe81bc91f3 0x23e614b88f904fd 0x37ac0e18bef10d9 0x32e20e1c29713aa) (w 0x14c605180910a62 0x288a5f7c0910c71 0xae413f4ddf84ba 0x37a612b8d669bcb)) (q (w 0x28ca6f9c59b1005 0x5a44124df9816a 0x27564ea836482d3 0x37ee11780a30e35) (w 0x1f644158df710d1 0x33dc58881c30c76 0x18ee14b8deb13c2 0x706100852d0381))) (q (q (w 0x20243d28d8710c1 0x379431d47a59096 0x37ac4ea89e10382 0x242c42441c1852e) (w 0x280455f85628c77 0x1f843ed87dd0a7e 0x275609a80ce9217 0x33de3ed8b3d10e1)) (q (w 0x217a6f5c25b0481 0x19bc6894d8b9b16 0x37de13182348cdf 0x6d26fec25b0331) (w 0x24fa6ffc1e902ea 0x95c1894e0183de 0x38163128b8e9c07 0xc52703c9170b49)))))))) (q (q (q (q (q (q (q (w 0x29c3f34e09859a 0x1f9e05687e69c17 0x2b52706c28f0bb9 0x93c1194e0f88a6) (w 0xbea708c0a70467 0x8da709cb6b03de 0xa5413f4e15852a 0x3866033893e9c2f)) (q (w 0x386e23c829b0bc1 0xbcc70ece070da9 0x38866f282f29c3f 0x8ba711c24f0469) (w 0x17a42704e2582ea 0x2d0e5a18a189c4f 0xbca714c0b507d1 0x2d02715c9251512))) (q (q (w 0x30c2716ccef0116 0x31dc2634e2f883a 0x2d0452c4e318736 0x38d614d827e9c67) (w 0x328271bc2af0bc5 0x8a263bc1f518ee 0x38e65a0871b0122 0x27da6e2cdc5045d)) (q (w 0xa3c13f4e3b8926 0x87451d4e3d859a 0x2f5e5eb87669c7f 0x174232ec03d0cb9) (w 0xb3413f4e418a3e 0x147422d85d69c87 0x391e28e85d69c8b 0x1d726d8c51d1b61)))) (q (q (q (w 0xae417a4e49887e 0x393619883e29c97 0x393e0f8851f184d 0x2f842e9842b0af1) (w 0x22c446d827b05e6 0x15741794e518d86 0x394e10480b28abb 0xfba72ac2530481)) (q (w 0xe7c26343ef973a 0x14ee29d86689caf 0x9fa334c0a907a9 0x9344d04e598532) (w 0x397630c85b29cb7 0x213a72fc61914f9 0x21c2730c85b1a16 0x2e4643b87f51722))) (q (q (w 0x213c3e2847d197d 0x398e33980be997f 0xdae260836b0989 0xbea732c2730485) (w 0x6525b0c58916c2 0x39826cac5891b2a 0xd92730c087013a 0x229c2ef4e6788ca)) (q (w 0x39a60458642914f 0x334a0b9c173044d 0x26545424e6b84b6 0x24da737c1f11cdb) (w 0x28bc5ce4e718536 0x39d604e80ce9ce7 0x24fa73bc59910dd 0x161455b4e79999e))))) (q (q (q (q (w 0x39ee68f82f4956f 0x217273ec17b19b9 0x236c6774e7f8b3a 0x287c17d85170da6) (w 0x12346634e8183ea 0x7d46e64e838876 0x166445086d505f6 0x21a431e8e809b9b)) (q (w 0x162411480990116 0x180c4368dcd0b0a 0x183442f8e770c16 0x70440c4dcd9cee) (w 0x20ac6e687d89d03 0x39b26e6ce770c1e 0x39b6439884f03ea 0x224446d8e2d0451))) (q (q (w 0xbec5b085170da6 0x39b43d281f5143e 0x32411285850b12 0x1f7c6c387d296c3) (w 0x10ec6854b6196c2 0x39b612d8dcc9c5b 0xbec0fa825b0fb1 0x1f22742c8a10daa)) (q (w 0x24da743caf7170e 0x3a1c4368e89855e 0x89c04a825b0f7e 0x39b42c48e850452) (w 0x3a2e206885e9d0b 0xbcc2b182b918a5 0x3a1c74487be98a7 0x176c6d088ac9d13)))) (q (q (q (w 0x21a42d7856b115b 0x1b5417a82b918a2 0x39dc7428c519142 0x2547444e8d9cda) (w 0x3a34744c229044e 0x1fb2746ce6d0b12 0x7a43ec4e8f8b3a 0x176c434852b1d1e)) (q (w 0x17f424684c10876 0x1b5417d82f50572 0x3a2435f88a10e66 0x39dc2c48e8d07f6) (w 0x3a22746ce851cda 0x39dc736858918a2 0x10342ce885298a3 0x21b47468c5107f6))) (q (q (w 0x327417a4c519d0a 0x314612d8c50993b 0x1f52742c59d10a9 0x167442b4e898b3a) (w 0x3a3e2348c4a9d1b 0x162444888db19c5 0x281c3ec4ce38b0a 0x3a466288ce30da6)) (q (w 0x3a44749c3fb1d09 0x167441b4e9184b6 0x19ec6d7883a9d2b 0x3a141f98ce3016a) (w 0x39b44e2833518a2 0x38b60438e2c9d2f 0x1cb43eb80cf0982 0x2d424684a70cf6)))))) (q (q (q (q (q (w 0x3a241f983ed19c6 0x21a44e283351d2e 0x39b47488c511cee 0x3a462ce87ba98a3) (w 0x3146749825b18a1 0x20aa74bc59d104d 0x2ad2628cc5104ae 0x12e45b04e998b12)) (q (w 0xd2c1f74b618aa6 0x314a1f7c4a709a6 0x1bf40fa85db0a2a 0x314e45086d50d7a) (w 0xfbc6298b6110c9 0x161c55e843b1d0a 0x14242758c511cee 0x27473685af0aa6))) (q (q (w 0x162454286bf145e 0x21221f7cc511092 0x318c4e74b6198a2 0x10ec6e14c53894e) (w 0x17e425683a098c7 0x318c74285db0ad6 0x1afc473886910da 0x16241f78b61150a)) (q (w 0x39b42d78e770b0e 0x18ec4ca822887df 0x2656064858903ea 0x14043d28c531d19) (w 0x2bd657a885e98c7 0x361c63183351d0a 0x8941f789951092 0x16bc6288e770192)))) (q (q (q (w 0x72c32943ef9cda 0xbd464b82fb026a 0x161c55980cf187a 0x1b5435f8a2f013a) (w 0x194e2c48a851142 0x95c41583ef0fb1 0x26562ce884487df 0x31460ba81e91b29)) (q (w 0x3a12631c1f105f5 0x292c41d8d95880a 0x2a1435f8a2f013a 0x3a125b0cb610b12) (w 0x2d841f74dc38802 0x213a1f7c25b0fb2 0x21925b0c8510c06 0x217a736c6030c1a))) (q (q (w 0x297c43d4e9b8c1a 0x3a0c6854a5f9cda 0x161419a8e8d1886 0x338c3968ca09cdb) (w 0x219a741cc43091a 0x39fa74ec6270c1e 0x334c52f84b916be 0x3a860e58cdc9d3f)) (q (w 0x334c19a8cb11885 0x180c2ce885b1963 0x16641f78dcd1d3e 0x127c0f3874c9d3f) (w 0x39d465082fb026e 0x10f451787330daa 0x2af401186bf1142 0x161c2c48ab30452))))) (q (q (q (q (w 0x32ec420809d0b32 0x355c418859d10b6 0x39dc68186030c1e 0x3a7c5b08dcd07de) (w 0x3a1209bc59914be 0x33a2c3c3ef1a1a 0x297e05a867b010e 0x4dc41d8e831d09)) (q (w 0x16ac1f78cd3066a 0x183442f8dcd0b0e 0x338c52f45879cee 0x3a341fd83f31cda) (w 0x334c19a858710c2 0x18346e683ef1a06 0x21222c3c1371cee 0x4dc2c385ab9b0e))) (q (q (w 0x4de73b860d10be 0x373a2c3ce9b10dd 0x36542d94a5f9d3a 0x16ca5b0c3ef026e) (w 0x338e1f781371d26 0x15ac54b84330bf1 0xabc2a985dd0bbe 0x314442787eb0f72)) (q (w 0x16240138ab31d32 0x142441d87d909d6 0x39dc5b08ce30b56 0x16ae1f781370b62) (w 0xbd25b0c2b90bf9 0x1ccc36a8ca10eda 0x20f23b6c6bf1142 0x2122329c8350ca6)))) (q (q (q (w 0x21a2628c589150a 0x194c73b8c510eda 0x230c2d8850719c6 0x16ac0c283ef026e) (w 0x211c23c87b88b57 0x219c2008e7e8ca7 0x16ac6e1885e8edb 0x16ae1f781370b66)) (q (w 0x208c284856b1305 0x16c473b8e85080a 0x17742d583ef0b66 0x32945c44c51826e) (w 0x76e0ed8982994b 0x209441180271565 0x1f3c74b8541080a 0x16ac1f785b30b12))) (q (q (w 0xfec74a4589826e 0xa9c7484ce38822 0x27456c8c51089a 0x16cc6718589132a) (w 0x1eda4cac3ef026e 0x2b6422681db054e 0x26542028835013a 0xfbc09b85b319c6)) (q (w 0x3a424cac5891cee 0x3a240138e99137e 0xfbc09b85b307f6 0x3362628c9950b12) (w 0x31442108cd985b2 0x16cc06489950672 0x39dc09b84b907de 0x16ac41545898b12))))))) (q (q (q (q (q (q (w 0xfac4be854e932b 0x3a1416c89830bfa 0x39dc2c488c3132a 0x16261f781370b66) (w 0x230e04e844b15b1 0x260e2cc887b10a2 0x336441888c31049 0x16cc74285411306)) (q (w 0x16242d583ef026e 0x29f466c88288b13 0x16ac2c4876d1d0a 0x16641f781370b66) (w 0x17ec2578998826f 0x21621f7caef0bfa 0x11a41b245898b3a 0x165409b886a8b57))) (q (q (w 0x1db650e89ee826f 0x21ca0c7c18f05f5 0x2ba461c6070c22 0x18244df4125824a) (w 0x26561fc8dda9307 0x92256cc46d0bbd 0x18142ef4c5185c6 0x16262ca858899c7)) (q (w 0x284a0edc60903b5 0x12042f14d958272 0x166473f4dc38a5e 0x373e5618b149b9b) (w 0xabc40c8bdd0fe9 0x2a6c1794ddb8536 0xfcc683899a9cdb 0x1e8a73bc41b0186)))) (q (q (q (w 0x24a42e84137826e 0x39fe0ac80f29253 0x39fa741c02f00b9 0x1640b84e7f805e) (w 0x3a146ef813682e3 0x3a164b182f0826f 0x373a744caef163d 0x3a043fa4dcf852e)) (q (w 0x4dc4354e8d8f86 0x34f62c28d3c826f 0x2182748c2990bb9 0xb42749c60b0c1a) (w 0x166c42d4e9587fa 0x166c4294e9790f6 0x166443d4e9990ce 0x21d42cd88569d3b))) (q (q (w 0x3a8e1c883429d3f 0x16ca66cccd91861 0x54c02e4ea584de 0xc7c52c4ea782ca) (w 0x28463d4ea99682 0x3ab612c8a229d57 0x203a09bc595026d 0x20da6f9c1371be6)) (q (w 0x2112757c8430b36 0x331a758c8510b36 0x1614225873d0bce 0x3ace44181288bcf) (w 0x3ad6459896317b9 0x1e1475bc8b115ad 0x3ae62dd844b0ba6 0x29dc5b58497158d))))) (q (q (q (q (w 0x1fc05186390c7a 0x1de44908227045e 0x112c2e98785120e 0xa5c40c4ebb8b76) (w 0x3aec0ba87f51d72 0x22c43998c171afa 0x16ec2e987850f06 0x5d475a4eb98896)) (q (w 0xa6c3fa88191d6b 0x3ae475ec877055e 0x7142c78a7e9d73 0x2dda75fc0a10b76) (w 0xa643fa8b7783d2 0x2df440c8ebf10ee 0x3ae43e180a1089a 0x7e00f871a9d73))) (q (q (w 0x174c3c288b11cd9 0x2fda760c1e90b76 0x8bc179807f0146 0x7a435b86d111e2) (w 0x368c501407f82ea 0x18c44f085e3096a 0x3aaa761c47f126e 0x202c4268ec5876a)) (q (w 0x3b262dd8d389d8f 0x27cc38d839d16d5 0x224439988f1098a 0x1b4c36c809f1242) (w 0x5d417d89970da2 0x22bc5c84ecb83d2 0x3b3643b82fb03ea 0x1304650843b1721)))) (q (q (q (w 0x2e4676686d90e66 0x202c4268cd11d79 0x3b3630b85b09d7b 0x3b3e0c689631165) (w 0x3b463ea8cd10fa5 0x1eb4762c4931d89 0x1efa769c7d50fa6 0x27dc4244ed59d8a)) (q (w 0x124c5b787910e2a 0x251c5b74ed790aa 0x1fd440c894783d2 0x3b6640e82ab052a) (w 0x1f9276dc5bb0789 0x2b5c532c81114ca 0x3b762d287731162 0x22cc13c81ab05e5))) (q (q (w 0x1f2410e85c7057e 0x1d9c3618edd0f9a 0x16943b989071162 0x1f2c29087fa8357) (w 0x16943b988b10356 0x1fe451288208357 0x6ac40787e10a43 0x1dcc48382af0536)) (q (w 0x7a473641ab8b4a 0x178c29586309cdb 0x38860f48e209dbb 0x3b7e2d287731162) (w 0x14a41b281051545 0x24dc25a85e30c62 0x12d63e983fd08fe 0x1f92551cad71025)))))) (q (q (q (q (q (w 0x2992770c7ed16de 0x2a8c1fe8ee1144a 0x2dbc40f45218a42 0x3b742ef4a6590b6) (w 0x1eca772c43b1dc7 0x3b9e55d87c715ae 0x3ba615f88bf0b51 0x1eb43d780c31cd9)) (q (w 0x167c1df8abb083e 0x3bae2d287731162 0x1f126e2cdc5044d 0x3bbe55d8eed9db6) (w 0x203c4068e0f0f61 0x5d46fd88f09de3 0x32526fdc7ed0c82 0x20c5104c958926))) (q (q (w 0xbd2041ccb9017a 0x7cc5364ef38586 0x29b65f1836b098a 0x13041b5843d0dc1) (w 0x8bc10f8b529deb 0x2d4e0ba88f11a12 0x3bde10f808f1441 0x2daa77ccb411b89)) (q (w 0xb9c17a8efb83e6 0x3bf63de8ef71df2 0x29277fc07b1681 0xef4510822702f2) (w 0x16943b989070b1e 0xf943388cb8814b 0x16342c58a211b22 0x1dcc48387670e1e)))) (q (q (q (w 0x19026c8cef70b4a 0x1d9c4908d911b72 0x1dcc4838ef71df2 0x2845814d918b4a) (w 0x17041e24f01889a 0x3c165ee88169e07 0x16ec6f783c51089 0x3c2676887de9e0f)) (q (w 0x38ee42d8e3b109d 0x3c2e1558c1b0ff1 0xaac14a8f050fdd 0x27e41fa4f0d8466) (w 0x1fec77388129e1f 0x3aca773c2f5057e 0x6ae0d583f513f2 0x3a40728407066a))) (q (q (w 0x3c3e78782849d67 0x306c3f58eeb0fc5 0x3acc7738f0f0532 0x16a43b988b107fa) (w 0x3ace203833515e6 0x1f4c55d81ab0f59 0xcd41fe8eb30f96 0x91407480e5080e)) (q (w 0x1dc4399876a81cb 0x1dae76f87ea8357 0x1fb2759c1f5193d 0x7cc5b84edf8eea) (w 0x3bae17c836b098a 0x20c3398e1305e9 0x28343b988b11de6 0x1dae14d876a9e1f))))) (q (q (q (q (w 0x198c1b886751971 0x3acc7754f11991e 0x273424985c30b8a 0x22c439989211dbe) (w 0x1d9c3b98771122e 0x2bb41f24f138b4a 0x124c1da8f0f141a 0x1f2c3e987d50f92)) (q (w 0x70412482b91e26 0x167c20f83390192 0x3c3c29e4f1581ca 0x1fec58388151026) (w 0x22c43b3870f17ba 0x205278bc5a50ee6 0x1dcc4588f1995ae 0x14fc7754f1b8b4a))) (q (q (w 0x27342f885c30b8a 0x1d9c4908f1b0926 0x1dc439987731162 0xce454d8f1d8b4a) (w 0x283278fc59f083e 0x1f343ea8b6f0616 0x39478a8f1f1e43 0x22c41988eea9e2b)) (q (w 0x3bae3b887330ee6 0x35e478fc5c30b8a 0x1c3c76f8493139a 0x1dcc45887671242) (w 0x18c42a9852b1bca 0x11fc14d85e30bbe 0x14845ee87fa9dbf 0xabc77145219dc2)))) (q (q (q (w 0x1482792c47f1e47 0x104c1df859f1dbe 0x241c45887671242 0x3c3c1f44f278ee6) (w 0x1f543e483310926 0x3c9479387cb0fa2 0x2bcc2d487670e1e 0x167c0648f150826)) (q (w 0x2aec4224f1581ca 0x1eba792c8030f76 0x2a62794cabb1e1e 0x3ca43f18f2b89ea) (w 0x16943b3870f0a7a 0x1faa794cf250926 0x1dcc4588f291836 0x3c7c4e64f298b4a))) (q (q (w 0x124c3b3892113fe 0x325414c8de51e3f 0x1dcc4588ee70e1e 0x3ca479285a50ece) (w 0x3cbe0f98d909e5b 0x20043dc82fb1de6 0x22c479284931e5a 0x1fb2798c5a50ee6)) (q (w 0x35ec6c84f339836 0x124c3d787e91e6b 0x65410f80069e6f 0x2a6479b4007845e) (w 0x3cde2d487710e66 0x3ccc79b8a990fc5 0x1dcc45882f50586 0x3be477d4f378b52)))))))))) (q (q (q (q (q (w 0x1eec77b8a6905ea 0x1dcc48388b11006 0xcc43db4f398b52 0x17147598eea9e77) (w 0x245c4e68d790b86 0x124c3b389210e1e 0xcc405283e29d67 0x124c06487b71dd7)) (q (w 0x2bcc2d487670e1e 0x3cf47978a689e7b 0x124c75982c30192 0x1bea797caf30b52) (w 0x1514247864506d6 0x1ffc39f83311af6 0x3acc16182c11e5e 0x1c3c3998f390926))) (q (q (w 0x2bcc2d487670ee2 0x32479883bf0826 0x3052798cf1501ca 0xbd4440836b0a8a) (w 0x1ccc6bd873f1de6 0x1dc457987d11162 0x124c50684130ee6 0x1f2c3d687d51da6)) (q (w 0x3960728f151e62 0x20541578ee50355 0x3c7449082bf1dc2 0x169478b83390ece) (w 0x24da60ac59f083e 0x241c29082af1dba 0x1d9c3b989211162 0x104c23f8af30b52)))) (q (q (q (w 0x167c0648c15077e 0x1dcc4588ee68a43 0x3944374c158b4a 0x1fbc73687d681cb) (w 0x22c456b88170382 0x3bf44338a0d0ee6 0x28343b988b1120e 0x39440288670fae)) (q (w 0xa6c6f28f1281cb 0x3b7478b8ee09dbb 0x324793841f0672 0x28343b389210b3e) (w 0x2c1c29e88129dbb 0x70478e82bf102a 0x1c3c2cf841f0672 0x3b7c2904ee58ece))) (q (q (w 0x3b9407280c30b3e 0x39406180b51dba 0x104c3ff4521941a 0xfa429e83311002) (w 0x124c2d487670e1e 0x14f276ec80309ea 0x283425a87670e1e 0x1f5479084930536)) (q (w 0x30c05a859f0a42 0x12d643780e50182 0x3ca42098af31e6d 0x3bcc6c845218192) (w 0x3c94249853d0f72 0x1dcc45887670e1e 0x3cbc79c4d91941a 0x3b961df841315e6))))) (q (q (q (q (w 0x275c02e805f1b21 0x3247728c150532 0x12d429080c1016a 0x2d476e80e50186) (w 0x33fa60ac0e50186 0x28343e887670662 0x1f5476984930826 0x30c05a8c150f96)) (q (w 0xfa260ac4b501ca 0x3be41988641092a 0x104c38789071086 0x1d9c3b981f303c6) (w 0x3bdc2d28a6910a2 0x21743e384f51576 0x12d460a880f0fc2 0x39607280c3016a))) (q (q (w 0x205c25ac1c10fdd 0x22c43eb8ad71836 0x241c77e8a0d0ee6 0x1f5c50687731162) (w 0x39460ac80510ce 0x171c10e88fa81cb 0x396072882a99ff 0x36460728edb10d9)) (q (w 0x2ba40488ea914e1 0x37242c685bd0b7e 0x21ec42183c50896 0x3942d287691b22) (w 0x1faa6c8c40715e6 0x2a8c60d8ea98382 0x22c41fe8d9110a2 0x1fda6c8c5a50ee6)))) (q (q (w 0x38ec7878edd8382 0x24840648edb14ca 0x16943b3870f077e 0x29c41b98e329c77) (w 0x16fc38985d70122 0x372427a858d0b7a 0x21ec42e83c50896 0x16943b488db1c76)) (q (w 0x1b843388082878b 0x113c21f83e50a8a 0x124c0528ef3183e 0x213c42285bb1616) (w 0x22c43b389210e1e 0x16943b488db0ee6 0xe27 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336049359281422377),(1,27179237380),(3,419277059592018817600697519178545453301784),(14,1261048031395127301),(15,14647043586438663053321),(26,75264524615074624495222936),(28,534850550051423522048869318800),(33,17946403570428333224464582416668008473),(42,213858098855952),(52,15680092777012728528904),(57,12819243169),(63,1020100978902165366639656509456),(65,84024809106736460454887447),(66,130869245464505973024653331),(73,1261030437598470149),(82,2454463742188359474492970235035672),(89,435807185773673309542933856309),(91,544997681681383465),(102,1715885203400065032),(114,42208120870463531747238054212651655286),(123,10478164997470417035284),(134,544759510679549847462653173900),(146,851279296425296021),(155,974901),(160,117658147291287),(180,66800973817955370804969525),(183,1008911880453062808),(184,8265006132368407511196),(185,4686035995256739479588),(191,544757697216952384430357291049),(198,11806488226453558616105),(199,1441209609481429001),(200,10920972448372451778596),(205,1044931332428603528),(207,8892375579808234807432),(208,109953914445833),(211,1062955626542637201),(213,1697926885017354327),(215,113945870734168820793319450),(224,12550774941),(225,102815948316796),(226,4612235504314728464413),(237,1148557006153941176),(242,841897152915563688474618003460),(245,89464347776934416151093256),(254,97318390276254),(256,132503030833310),(273,1769946542883889170),(281,103366240968852),(291,104465953972377),(303,139101174407337),(306,117110136447129),(356,2361467000100271407120),(359,106115691405456),(360,1139529467276009625),(370,140200551866512),(371,66528372858928),(389,3137913),(423,999917328266346633),(429,8560262144282467025032),(432,4132561623150479638572),(436,1531270607986597908),(437,193520556818509),(440,1531270608053706772),(446,126941195970631135958433804),(450,118761551626388),(454,3320549056651515281412),(455,71334740861516989100040349),(464,139104127500400),(481,34155733455309678701781017),(482,2832537680399279049346706595902235659150467113),(485,12544348970109400285204),(493,9335174021313602289812),(503,1153061708514386064),(536,126941712488478997090025498),(544,1585336894333083677),(558,32040076413534074370097180),(559,56494705102122083385215507311068676116),(577,1062952328209211549),(579,7121298997548036726937),(580,986392784616775837),(581,1693419988264558633),(583,12618104424505784590406),(602,1008909131405066284),(606,37783433354953239219109968),(631,572019281593294921),(649,15237560104519016996906),(656,19824002381068499597629786202303199155061374066729),(658,309517956481406796339882475536),(664,3136185199805159628821),(668,911158025053409143214804697118),(669,128453054356550356233445418),(670,12618117933655130808342),(672,1153058408234655928),(675,115457101795695841316945967),(680,77380624486820779138613422),(685,945892580172138572203046715441),(686,11806425173862436577342),(688,13577375657532561563721),(697,1148550411768570033),(700,940872212958121492495670321182),(707,141303955308640),(708,16644751479),(712,1909593320133902386),(725,139103053717708),(732,9445854489603344892057),(741,15054074455645969932308),(755,4686036010103099531329),(760,1720444884026638398),(761,1878047778421514265),(788,141303418986592),(794,198180376320032772),(795,213862125879372),(796,26373931012),(797,116558433525781),(798,26642366468),(799,220459195646028),(800,217706389553168),(801,27447672836),(802,224853215133712),(803,14094316844858177667134),(804,188572754493532),(805,3481897),(806,3514653),(807,3547417),(808,15238014977428169867326),(809,9335047913369357680668),(810,3252489),(812,3219725),(814,129662496644457852039274513),(815,563016480049291305),(816,1556503),(817,220455168622608),(818,7261394825205866711036779169038352),(819,9335119974268373172288),(820,990910679572783257),(821,572025880273657885),(822,1724945735411712050),(823,563017031751663657),(825,3252503),(827,3350807),(830,3449113),(831,3121433),(832,167678610489360),(833,3219739),(836,427414925790639929054041969334664504246290),(837,3416349),(839,106114550341789),(840,3547421),(842,3252517),(844,207187575708991492),(845,3252519),(846,2941225),(848,3449129),(849,2531625),(850,3547433),(851,118761685827679),(852,572025880273756245),(853,17114341557),(854,2531629),(855,3481901),(856,3547437),(858,1544801750316892210),(860,4612231004563391750185),(861,111225344855152483302449200),(864,14021056788618216644628),(865,3383611),(867,3547451),(871,121510733250747),(877,545000433077723184),(878,139100905971740),(880,216061149134924),(881,3252549),(883,215510050996295),(885,3449161),(886,3481929),(887,3514697),(888,3911115109379162546180),(889,3285329),(890,9408924951217289167008),(891,64986884103286065670234272),(892,1724943535851765830),(893,224307486343244),(894,3481969),(897,1783634368037486621),(899,1697907642758242324),(900,3449173),(901,4612172453921891262489),(903,3383639),(905,23021037256278514836236828204234588438233350373400),(906,3514711),(908,130306423758996),(909,218256615301124),(910,56494705077362980072706904352641679376),(912,4612194975767178207273),(915,72845197015620544632070284),(920,2892105),(921,3514721),(922,17114292378),(924,1860051524672880710),(925,3449191),(926,4612235510913945837630),(927,4685968447862351781961),(929,7121298999746791473305),(930,869297544030847129),(932,96725429056286153989496857),(934,192967377928208),(935,38387564205351178317865007),(937,10957874945921974403120),(938,29058670654),(939,309519165997544755818641211408),(941,4612235522459287830578),(942,37783101318059661837344798),(943,77077913344507014825640081),(944,10478313637148706947092),(945,292763116058648581),(946,140754602672223),(949,42041135700575502930511066541958111273),(950,4464440857750923452452),(954,1441187619047579689),(955,1441214007528112169),(957,12987079853770187399253),(958,3910916933401425625092),(963,1121528813467541688),(964,34156065550755547924774942),(967,1711436583582261277),(978,72543814273084859612110960),(986,1585320401322631191),(1011,117110941851805),(1038,76473708526965699136913471),(1086,1441214007528112173),(1087,16107118697),(1088,1585320401255981085),(1089,16980353181),(1090,1153061708514181295),(1091,9408960980014106779808),(1092,123706736386205),(1093,71334740879533037481164940),(1094,8707705472689861009553),(1095,106114751766686),(1096,3416373),(1097,3088693),(1098,563016481794523195),(1099,3121529),(1100,209465086230632),(1101,4612235524110300315752),(1102,77380144857964064948953233),(1103,208915598770235),(1104,3449141),(1105,477431043624943620),(1106,12617949205),(1107,140754468741308),(1108,3416405),(1109,2793793),(1110,140754468831445),(1111,16980353237),(1112,3547457),(1113,169328750534692),(1114,228702781161520),(1115,207182076741550084),(1116,703177749784870123635264880656),(1117,3837215527698396643336),(1118,25300574256),(1119,25300574270),(1120,545000433077723198),(1121,1157565307067269232),(1122,12147957908),(1123,3383655),(1124,1148554810351853737),(1125,8191345281054069211292),(1126,140754200363189),(1127,828759099802067089),(1128,117110337872025),(1129,14295670937),(1130,77380144799411771899379857),(1131,1153058408100200601),(1132,140754200207513),(1133,3416445),(1134,3121473),(1135,37783101264013717529911337),(1136,2629917),(1137,25569009726),(1138,169328750534676),(1139,3514709),(1140,3121461),(1141,207262304419888),(1142,169882667630696),(1143,13909417055807806881854),(1144,1387137825644060713),(1145,1585335794821480477),(1146,12987070839973862875153),(1147,117110606307485),(1148,117110539133085),(1149,1860053724232826930),(1150,123706736386201),(1151,1711436586065502237),(1152,563000536660877337),(1153,2793753),(1154,3136275284443231715353),(1155,3547445),(1156,123709890855069),(1157,628948502212983106156177522728),(1158,25703227454),(1159,3449175),(1160,6788973838406708289621),(1161,1139540462392541341),(1162,1860051524672880678),(1163,3449209),(1164,12752191511),(1165,1507391),(1166,3137895),(1167,1507351),(1168,3383679),(1169,1585320401457291293),(1170,4685968426419525935152),(1171,38387896287284599256907817),(1172,37783433377478385121165360),(1173,27917819952),(1174,4612194984565418827805),(1175,572025878663102551),(1176,1121523864859771033),(1177,2892097),(1178,25569009712),(1179,1153060607123488925),(1180,1013428677709635732),(1181,14362804376),(1182,16711590036),(1183,3911115109377417396240),(1184,122610177507483),(1185,3137889),(1186,314473646569911886701293961296),(1187,314466089639638481471925493801),(1188,140754200232117),(1189,977391630326628438),(1190,106113677860960),(1191,88520954478656),(1192,11585104751532957933594),(1193,25233924209),(1194,977391630326628436),(1195,9335174025161087656089),(1196,9335174025162698195097),(1197,72846340934460285912662152),(1198,3088725),(1199,106115221594285),(1200,3219755),(1201,2629941),(1202,1531271707766587412),(1203,10478313637148706897932),(1204,207264452149328),(1205,1121523864054440089),(1206,1153060609002537133),(1207,1121515067961442473),(1208,1121506820281933977),(1209,139101174431925),(1210,1693419988264230953),(1211,106114751733918),(1212,37783433354926297895436300),(1213,118210788769887),(1214,106114617516182),(1215,2580789),(1216,563016479579480093),(1217,1148557007496159389),(1218,1139547609419489464),(1219,828758550314819720),(1220,11342651542),(1221,1121528812662235320),(1222,140200686059670),(1223,1878069770600488980),(1224,12349350047),(1225,208915598639163),(1226,968391031631978653),(1227,292763116058738708),(1228,1148550412170936464),(1229,136904768684201),(1230,1121523864859910313),(1231,1121515067961417897),(1232,139100570427565),(1233,140754468577477),(1234,140754467790941),(1235,176475173322772),(1236,140200283406486),(1237,1148557009912398040),(1238,3136315816840481808389),(1239,106115422945430),(1240,1139547610493231288),(1241,1585335794821406800),(1242,140200686117008),(1243,12349259839),(1244,1441253045895176240),(1245,1139529467276009620),(1246,1153060607593291933),(1247,1153060607123529885),(1248,136901815607465),(1249,1153060607593193629),(1250,1153058409979486409),(1251,156683964022804),(1252,102816686661782),(1253,1153060607593242781),(1254,14093884496543493054526),(1255,1153061707440644286),(1256,1148557008301646014),(1257,1148557009912299708),(1258,1261042532360593428),(1259,12617998511),(1260,25233924183),(1261,139100570427549),(1262,139100369002653),(1263,12617949353),(1264,103366643671197),(1265,208915598639155),(1266,14093884496544902504542),(1267,1139543211976917165),(1268,139100368904340),(1269,139100368904345),(1270,4612235510914080219156),(1271,206716306792489),(1272,25235013753),(1273,1720444882952634419),(1274,11585127269531094761514),(1275,12618104422856248696854),(1276,139653010940059),(1277,208915733127276),(1278,544997683829112905),(1279,14093884491595690729534),(1280,206716709838952),(1281,139104396091610),(1282,132504104607902),(1283,175929444278313),(1284,132503030800542),(1285,1013430327178879174),(1286,25233973369),(1287,1153060607593291957),(1288,1153058409979502793),(1289,4648863265240255807504),(1290,106115422945461),(1291,106115490078874),(1292,1387155418031357977),(1293,1139531116543770772),(1294,207261499015204),(1295,563017030878896176),(1296,545000429655048212),(1297,14429913241),(1298,1387141124380270633),(1299,2629913),(1300,154485746286640),(1301,2398355979149095649300),(1302,9187293735977260097556),(1303,3514649),(1304,3088665),(1305,544992731194376212),(1306,119859250946199),(1307,8707786544080424902813),(1308,89464347790447414392070149),(1309,544992733073653780),(1310,6789194545579070529687),(1311,206716307161161),(1312,25233924169),(1313,12544168821175362166809),(1314,118210252054681),(1315,1153058408905482393),(1316,140754200305817),(1317,1261048030589820948),(1318,1153058408234418329),(1319,1153058408234492057),(1320,118210252177561),(1321,136901949726870),(1322,118761685827737),(1323,866660789736636187310775582740),(1324,217710416576588),(1325,1585329197751697481),(1326,2695489),(1327,1157562001888378944),(1328,1139547611097112745),(1329,176478126571600),(1330,945862360236710454566627057729),(1331,140754603065407),(1332,66527433334832),(1333,29017208385604198326321168),(1334,58488486226287120294637432916853202974),(1335,122610177753243),(1337,1153058408100274329),(1338,238710573137821704),(1339,215507366297616),(1340,544997684298653741),(1341,37783433377477285340905520),(1342,1153058408905760952),(1343,4612235508165166907412),(1344,37783433354950489835978772),(1345,12545173129390964776980),(1346,1387155418031472665),(1347,101167217877149),(1348,1445684620799877161),(1349,1531291499445788692),(1350,1531274456545263635),(1351,12544348973407935283220),(1352,1049447025274388617),(1353,1261054628464893960),(1354,9445818439364976771232),(1355,1139541012483276844),(1356,544992733878919209),(1357,1228863),(1358,66528372858942),(1359,563017031751663720),(1360,99135754568056224639950865),(1361,11806871072558220476481),(1362,990910129817329812),(1363,1139543210634739869),(1364,238718269719216136),(1365,292760365736050696),(1366,136901949825174),(1367,5152356036371553582015243039015096),(1368,628949711471096375071395545272),(1369,382835108740276232),(1370,238718269987692552),(1371,1711436585864273949),(1372,1711436584387567645),(1373,4464643543925759844381),(1374,3394583760614417907732),(1375,3088753),(1376,26105495556),(1377,66497856833785376866992273),(1378,206716307046487),(1379,14093884498194169839678),(1380,118761685434463),(1381,118761684983831),(1382,131949784834093),(1383,563016480049242132),(1384,66526023950356),(1385,563017031751745628),(1386,69827377963100),(1387,175930383802427),(1388,1153060607526142109),(1389,9445818439364976746656),(1390,62870636635070971071570060),(1391,89464679944432381115793433),(1392,12618104419007823659030),(1393,1531289300422533140),(1394,1693423287000768553),(1395,1878069770264944708),(1396,1697925785170124868),(1397,563016481794523228),(1398,3088727),(1399,17114325136),(1400,140754602934416),(1401,109962438058089),(1402,1148536666665304160),(1403,92362533871653),(1404,12953575568),(1405,15906611418),(1406,77380144830936419401334960),(1407,136901345779869),(1408,12550865071),(1409,1531274456680013844),(1410,5756068744873541599253),(1411,9371954913421210411066),(1412,995415926924345531),(1413,208915733127260),(1414,209460522156052),(1415,1261030437329993745),(1416,17114300603),(1417,106115624067225),(1418,102815948316816),(1419,37783433377475084706750505),(1420,1387155418434150425),(1421,38387305919409498479771664),(1422,9445872508950931800237),(1423,12752068761),(1424,66524010659860),(1425,14429962393),(1426,1391679362986295346),(1427,36876591299175193877299220),(1428,1148550411231879358),(1429,1148548761964437694),(1430,4612235508163019046932),(1431,115457101795695841719967806),(1432,1153061707172241598),(1433,36574359943368872475140116),(1434,106115624018070),(1435,1153061707440677054),(1436,37783433413511580186583125),(1437,572025880273846364),(1438,131949516365865),(1439,1139543211641413805),(1440,1787958191875989522),(1441,119997251173936459480899609),(1442,1720444884832100414),(1443,1860056473280585790),(1444,572019279445581872),(1445,38387305919409498815537198),(1446,4686022496003534864425),(1447,572019279445581865),(1448,1837526928593756245),(1449,7708078258234087215087476103553065),(1450,16711647413),(1451,136904768684213),(1452,1720444884227702843),(1453,14093884482798926413883),(1454,12544222866021097381913),(1455,9372067508911399936200),(1456,140754602934335),(1457,35666780058375667285409812),(1458,11843246591220134420505),(1459,238056615977008),(1460,292766414929264660),(1461,1783495275789672464),(1462,1261109062880403464),(1463,14093884482798926438459),(1464,33853834064321745101848592),(1465,71333744629234673265148061),(1466,84025030373112846296997906),(1467,292763115857453076),(1468,2576168112700828914875934930616368),(1469,545000433681702929),(1470,571992890763812884),(1471,342313158729416708),(1472,136903762042976),(1473,9445602263833815392416),(1474,9335119958324179501084),(1475,94561557094437),(1476,9445854468161995645088),(1477,3209940648153760006148),(1478,139104127131760),(1479,140754200363201),(1480,337595502494358780028394168613228658393129),(1481,12953551029),(1482,408356786708674301568382375699105685045252),(1483,1585320401457340501),(1484,6346436628220253446184),(1485,1531277205727518740),(1486,153941761531924),(1487,1720444884832100446),(1488,1720497661725851761),(1489,3023157),(1490,77380144655278989489995934),(1491,1720480069539733563),(1492,136902151151789),(1493,10330559527380601511961),(1494,66498742336053757865033852),(1495,4685909891719199440955),(1496,572010484829003835),(1497,9445872482560236691616),(1498,1720444884227727419),(1499,140202699579596),(1500,115457101795695840444555323),(1501,4685855836428640362521),(1502,545000433681702953),(1503,15237560108915519537171),(1504,841824919044263726492418179076),(1505,14093884494345543311407),(1506,216059739316245),(1507,14093884494344469569567),(1508,387326062171930628),(1509,111225861386506744799698985),(1510,71282711373523995596903145915006730244),(1511,84025030373112842538901522),(1512,14020088513050473832525),(1513,1261060124546637844),(1514,1720444884831707183),(1515,13909394535608566325298),(1516,18858123326),(1517,1441187618846269481),(1518,11806488200064876781609),(1519,15975173134247400906777),(1520,175926223003679),(1521,66528037314601),(1522,162182595911698),(1523,1585335794821480533),(1524,1261030437329993733),(1525,9445602264933595349041),(1526,1139514621720625180),(1527,1769961386357727236),(1528,97927160789839320686567428),(1529,1157565308946219104),(1530,169882935853115),(1531,4685765763333829558276),(1532,314456417347583794158592213008),(1533,314456417347583799656418942992),(1534,3911115109377887330308),(1535,4612100396326310027289),(1536,1022615853110550402862202535958),(1537,1387207646981349401),(1538,56494339996465087726966928866201993232),(1539,141303418437728),(1540,141295700803680),(1541,8264992624863697272860),(1542,8855288435223476666396),(1543,175926222856209),(1544,1261144797008306184),(1545,14462751801481875750928),(1546,628941246444456136683748589633),(1547,1441221704109383721),(1548,4612235516959112183844),(1549,175926222889001),(1550,4888538611627161948410177064009781),(1551,14093884496544365551703),(1552,123153691680853),(1553,3136153674607835127824),(1554,2892057),(1555,38388006967750141965828144),(1556,563009333223759920),(1557,12147957910),(1558,1387141124380139545),(1559,990910679573168328),(1560,140754200232129),(1561,129665264115436073886359572),(1562,47189460020233977692099515090383011844),(1563,16019964395016545544323088),(1564,102816686710957),(1565,1121528813467664583),(1566,3136315816840481939461),(1567,1148554809278390456),(1568,1121499123700572329),(1569,1121518367436087494),(1570,3136239260595223175193),(1571,176480005865580),(1572,279807093712985193746897813552),(1573,9445872497405791477960),(1574,1148557009912266936),(1575,1139547610023633084),(1576,17114292374),(1577,1153061708447359191),(1578,35667370430753820887367750),(1579,117659892261016),(1580,140754468643004),(1581,1153058408905744568),(1582,4612068869477637496854),(1583,93393688858179925933588505),(1584,1878047777414856729),(1585,175929444278317),(1586,1445702213187289113),(1587,139103053643933),(1588,2576175540340474227751786383613974),(1589,35666780080896418228256788),(1590,292183169190855145392598917140),(1591,139104932790465),(1592,1261112361616613396),(1593,140754468438109),(1594,1153058408100339905),(1595,4169401061504159588393),(1596,139104932503725),(1597,3579091735399373185044),(1598,1153060607526346940),(1599,292768064196722708),(1600,1153058409979388057),(1601,10330505473189956788249),(1602,1153060609002479789),(1603,14093884494345342271579),(1604,1139531116745236628),(1605,101166412267569),(1606,1724940784052453417),(1607,4686026979260921790480),(1608,118761551593565),(1609,1441221707330756655),(1610,103367843581523604846321734),(1611,175929444278289),(1612,14093884496544566878295),(1613,22971287808256118655918084),(1614,436900846270685246),(1615,230901804417072),(1616,1585329197751713865),(1617,9445872500154570547400),(1618,77380439803183069062865053),(1619,1148554808674230453),(1620,4686036006805303001136),(1621,29319956398876568391630864),(1622,16711590038),(1623,14611262528082074394665),(1624,77682892871232035357130921),(1625,118761685844121),(1626,1787945546351304722),(1627,12101573066945483841544),(1628,1252017190694215701),(1629,1121514518205628585),(1630,15237582629114894729310),(1631,1135028610454421532),(1632,84635064150085323951644680),(1633,292768062317445128),(1634,4686036009553142227006),(1635,563017030140936284),(1636,141303955193920),(1637,1788098380413870100),(1638,38387564236874176417480720),(1639,208915598811243),(1640,572025878663061589),(1641,1121513418694000809),(1642,38387305887873854989656080),(1643,16711663797),(1644,9445881520547897548984),(1645,963874786211250328),(1646,93089243672380336876158980),(1647,1788098380413829145),(1648,118761551200349),(1649,1148557009375428796),(1650,140754200436905),(1651,238710573406298120),(1652,37783285731458304661184582),(1653,1148554808472903833),(1654,14610384314612012785740),(1655,14611532742964030554209),(1656,208915598630941),(1657,208915598680155),(1658,1148554810352271544),(1659,1117024660258422889),(1660,210562987049052),(1661,38387896309796550080167998),(1662,314473645795045033567978700808),(1663,15237582626913455136821),(1664,1769983380147675229),(1665,1148554810351878313),(1666,14757962764753532796958),(1667,136904835653801),(1668,208915598762029),(1669,1121517267924459668),(1670,1121523864994226360),(1671,1697921938087542854),(1672,206716307161129),(1673,25233924137),(1674,1585320401456734217),(1675,626470506403655686489848053916),(1676,1387137825643929619),(1677,14648101932349618544644),(1678,118211795796121),(1679,14611406626779287773233),(1680,7969754636151153696904),(1681,38083487868849825916370953),(1682,176479736864788),(1683,11342651455),(1684,572025880273846376),(1685,4612231007312170688537),(1686,1148557008100139198),(1687,119309360898197),(1688,544992733073653796),(1689,117110136479901),(1690,114860497212369227316109332),(1691,1711437685778554909),(1692,563017030140936221),(1693,12544348967910376710164),(1694,1711436585864274005),(1695,115459204850625982581620830),(1696,314473646569853338256266477597),(1697,314473646569853334407975780381),(1698,75262310564391227646206037),(1699,115457101795695840645857311),(1700,140203907358895),(1701,1148557009912398008),(1702,9445602263834016809136),(1703,1157562001754292288),(1704,105564659916849),(1705,7896071249241727221809),(1706,9482747966750479745108),(1707,9482747982143776850032),(1708,17114292408),(1709,1139515171880214682),(1710,626454788301672575495148412976),(1711,4612235504316674449433),(1712,842274297536028820),(1713,9187433411344698343468),(1714,12483272827),(1715,12953542840),(1716,1711437685778685997),(1717,963874786211225752),(1718,1148535565274251415),(1719,14020376775865171681388),(1720,37783433354947741056475161),(1721,140754603065531),(1722,14093884498194169970782),(1723,1507487),(1724,115465033918153988346789950),(1725,1585320401457192977),(1726,1585320401322975249),(1727,139100771778741),(1728,9335016377732713349272),(1729,12987079847173117632585),(1730,14362804249),(1731,563003285439946777),(1732,963840146829746249),(1733,1008923977697976433),(1734,1153060607593242805),(1735,1121528813467279513),(1736,1557183106043538834461945226935472707758014000076692037673),(1737,9445854494552153850025),(1738,4649007383177916170256),(1739,1144036915731415198),(1740,1139547611097170093),(1741,139104126631980),(1742,12953542825),(1743,1860047126223577158),(1744,1153060608667246805),(1745,999920078253678749),(1746,3579060210200035606557),(1747,132507057733805),(1748,842274297536028825),(1749,4612235505416387403796),(1750,38387896273750158727356452),(1751,1261048030589820950),(1752,1711436585461620813),(1753,3173047162755119988752),(1754,15975348768584749056008),(1755,1261030437330010129),(1756,14093884496544902397999),(1757,1787958192547143717),(1758,231455318786152),(1759,1121517267924459541),(1760,1531274456545304595),(1761,1139523418284466333),(1762,1788098380413829149),(1763,792374717116519460219706966045),(1764,1878069770264682516),(1765,76775644991608310876930088),(1766,17047404663),(1767,8117409660680814141588),(1768,208915598860396),(1769,9482639858369324580908),(1770,140754468577468),(1771,1148557009912176828),(1772,2398315446753187569689),(1773,6490997545788787330584058949804073),(1774,131954817966121),(1775,16711868569),(1776,16107503721),(1777,1139531666635063469),(1778,12617998399),(1779,76775644991600613758001216),(1780,16711688379),(1781,16711663785),(1782,109962437992553),(1783,14093884498192760496190),(1784,8855446054062535483441),(1785,139652339499127),(1786,8855247895676850700337),(1787,136902151209141),(1788,680110071165952020),(1789,51179618699251811119745034227516948496),(1790,136904768356521),(1791,90673421260580225223573545),(1792,262470491963639807555798409246),(1793,9445854468162129985712),(1794,136905372795073),(1795,28253823094),(1796,9445602263834016809120),(1797,106115020071065),(1798,1153060608667033787),(1799,572025880273756189),(1800,103366241001625),(1801,14611262528082074394669),(1802,1139513522411446420),(1803,139100973129909),(1804,32039854998554295396581406),(1805,9445872506202488266909),(1806,21542936694),(1807,545000430460452912),(1808,11806762986712758329385),(1809,12617949337),(1810,1387137825308483604),(1811,108203546859985970372591679),(1812,12618253054838561235014),(1813,314470017836881974026100383785),(1814,1121514519010189333),(1815,1153058407294967961),(1816,4169401060404647960624),(1818,139100973129885),(1819,1139540462862180509),(1820,119997251173936458809778180),(1822,16980123835),(1823,544992733476331540),(1824,1711436586065731629),(1825,12953551035),(1826,1711436585461456925),(1827,1711436585461579853),(1828,309519165997576290363156865054),(1829,21476401217),(1830,12618104422856248672329),(1831,38388006967750141697073197),(1832,589438353893290395652807965889937373880370),(1833,3914933431841384533235083862605877),(1834,12953567401),(1835,1585329197751697425),(1836,139100973129901),(1837,139100369035433),(1838,1139547610023657656),(1839,1139547610023649464),(1840,623997043549228555283837689877),(1841,1787976333079535634),(1842,74960485221614209822032022),(1843,139103322218700),(1844,1842001386330562564),(1845,136903493492905),(1846,1441234348493086761),(1847,34155290643368921002254361),(1848,1153060607123480733),(1849,235855377801236),(1850,1261054628464893974),(1851,1121520016703168665),(1852,940872212958121492494395097104),(1853,119696644090881393067302961),(1854,762587084164207280281914384400),(1855,65289410679056260041703569),(1856,11611119674),(1857,905319193217540233),(1858,169878909075504),(1859,94569274712101),(1860,140199075192976),(1861,136903762026592),(1862,1116958682178224156),(1863,9445872496856035664072),(1864,1153060608666984621),(1865,1157565308677783648),(1866,1139528917520195737),(1867,1144052858179518583),(1868,1144037465016688736),(1869,141304358969440),(1870,139654889177207),(1871,1144046261109710960),(1872,762590106737028744436668039172),(1873,12102005421855090442248),(1874,1153058408301600921),(1875,106114550341785),(1876,954865935876522028),(1877,3579091735399373381661),(1878,14429790361),(1879,1144031966519025736),(1880,1144031967324332116),(1881,113945944408570518915498025),(1882,4685765761137155350569),(1883,238052790771771),(1884,337591513573134535333246327949355062304809),(1885,21104030026469164799865585768589459472),(1886,337595336361280376985632441838610443411497),(1887,4686035995258886987805),(1888,45339404271543851596226601),(1889,42208120929886770064926004236277735581),(1890,4685909891720541544477),(1891,614082339195356543519570976797),(1892,572025878663118877),(1893,2576106208443833785956294401007645),(1894,1139547611097530552),(1895,38387564029691549584793636),(1896,64685353525544478472675368),(1897,529902416081390973136862093352),(1898,5755956161482209271861),(1899,529902414568586805812016930838),(1900,42041865872275713524072823091372761129),(1901,4686036011204020543573),(1902,1135009920971669548),(1903,282128096204034697912008788060289187159834047082405929),(1904,945850874408343397065137070124),(1905,628950013665657792779689361581),(1908,572023680109387835),(1909,465526384914837157125992852980382702993432),(1910,623968932592814624241806385180),(1911,623968932592814624241806385205),(1912,76776087515275805162479668),(1913,175930383802399),(1914,14500726167285168586837),(1915,545000429654876179),(1916,14648101932350423932946),(1917,14610393299268997095465),(1919,14646953507848106205205),(1920,12544222867120810532893),(1921,4612231018859996028987),(1922,792349331851302600522772881449),(1923,7748410371009506720292057096396862),(1924,76170222797040674197479464),(1925,792358401267092686028898050089),(1926,53174251835678205927327755316157227049),(1927,314473344338254296868223909911),(1928,56494765991437530723899210023485759504),(1932,11806880079757475233857),(1933,64684394110201761849065537),(1935,933445176595009694254496202793),(1936,529894558063432870359497973800),(1937,628950013665657792779689238685),(1938,529902416524112827608766095446),(1941,66524815925289),(1942,190088477312717883209666808384964436526164122701996056),(1945,11806880072058142203945),(1946,32154452283316244565349088241694903335333902131224),(1948,35560500107250837017308107386672128041),(1949,900805693220118556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076740,get4 s2076740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa4538c4931dd5 0x1d9c3878c1b0fda 0x38ce2d287731162 0x38ee42d8a711081) (w 0x2e7c772c54506c1 0x2c1a5cfc5bb1aea 0x2b5c21f8b9f11f2 0x38ec4fd8b0b089e)) (q (w 0x22c4490810f0192 0x1c3c3b488db0ee6 0x38cc0d485a50ece 0x43c1e287130826) (w 0x2c1e0728d910192 0x60417981d709cd 0x20c33a866303c6 0xf8c1f38aa1092a))) (q (q (w 0x29420988430662 0x2c1c42e885109ea 0x43c0648d91078a 0x22c43b388c70e1e) (w 0x16943b886ef0ee6 0x19cc04143c581ca 0x15141f48cef0107 0x1f442498c1f0662)) (q (w 0x1f4c1fe84130faa 0x1f7c77985bb1db6 0x22c446d83c50fc2 0x1dcc3b4870f1242) (w 0x39406485a50ece 0xff476d8800878b 0x112c0d54843901a 0xef465a8b6a960f)))) (q (q (q (w 0xf8c55083e9196b 0x200420987ff0662 0x124c6f782c3160e 0x248437788431006) (w 0x28343b387710e1e 0x203c3e5880d09ea 0xf1607280c9078a 0x203e3dc8e0f109d)) (q (w 0x124c3e28f351081 0x113c21f8b9e9087 0x210c58589fb1b23 0x1ccc3b488db1242) (w 0x1dcc4588ef30ee2 0x6a42d287670926 0xff40648f390a42 0x3bbc407841315e6))) (q (q (w 0x1eb470787de8a43 0x3be473d45218a42 0x13d42298a691dee 0x14843f0887b0f8e) (w 0x1dc445889070e66 0xf1477885a50ee6 0x208a1e2cc1501ca 0xff4209882714e2)) (q (w 0x1d9c3878edb104a 0x20a44188e0f0b4a 0xf143fe88330f9e 0x1fc2072c0c901ca) (w 0x105475443c58382 0x18e424b8a768a43 0x8bc10f89f30146 0x17c490889111e2))))) (q (q (q (q (w 0x17436886d30a92 0xae416f87751c56 0x1fd40f481750492 0x213406189e10382) (w 0x6fa3e7c40907fa 0xbcc3bb81df171a 0x208e15f87931162 0x30c411897b0bdd)) (q (w 0xff44268eb9066a 0x171c2048407107e 0x1fd2414c819057e 0x1f3c40c88291d6a) (w 0x101c41f884d1d72 0x101e072840907fa 0x27cc4e684971bf5 0x248444888f10b1a))) (q (q (w 0x38ac36886d30a92 0xf140d481e905e6 0xb7c02e805f0572 0x1f3e14d89e104fe) (w 0x248444889f311e1 0x366442b48298da6 0x208e3f68823176a 0x171c5b783b50cd9)) (q (w 0xabc411466d843a 0x206475a866d0fda 0x19b61df841f0f9e 0x7a417988290da1) (w 0x21aa411cde50f9f 0x101c072866d083a 0x216420a88448cdb 0xa6c761841e9053)))) (q (q (q (w 0x107c4118520883f 0x20a424989550536 0x14865d88818883f 0x101c3368829083e) (w 0x36643e0440781ca 0x22444548a82883f 0x20fc75c827e8cdb 0x208c249894a9047)) (q (w 0x1cb417a84c10572 0x2df440c866d0da6 0x208e3e1844d0142 0x3ccc421c2b91cb1) (w 0x28433686d305ea 0x1efa4bdc7bb089a 0x2df440c4a719d56 0x1eec4bd80a11507))) (q (q (w 0x208e41184091daa 0x25ee3e184150f71 0x17343fa82991721 0x2e462498eca971b) (w 0x124c5c88b8d0a41 0x213441f83fd10b2 0x3a442904b8d92aa 0x35545c887eb0a56)) (q (w 0x20a441a84ef1096 0x25ec5c68409082a 0x394203882312aa 0x319a203c7d90b9a) (w 0x21ba411c5df1baa 0xee45474407880e 0x19040bc8b4117de 0x3bcc6be8ebb14ee)))))) (q (q (q (q (q (w 0x22c4384873317aa 0x1e143bf87831242 0x2c2c41f8b8d8ef2 0x16ec668844b1296) (w 0x2c2a4a5c7dd10ee 0x216c2dd844b171a 0x33444364b8d906e 0x10745c6cb8d1723)) (q (w 0x1024784894b0812 0x22ea4a5c3bf1296 0x113c21f893f004a 0x5d43e78ec10586) (w 0x3840e087f503d2 0x1cfc2a485450926 0xff442c87dd09ee 0x1fd448d87ce804b))) (q (q (w 0x124c3ee80250382 0x33ba012c3fd10b2 0x236c4788195003e 0x1c5c38889070d4a) (w 0x1dfc677401f82ea 0x2f411386731142 0xf8c1f4858f077a 0x5d43e782c3003e)) (q (w 0x7e24985bb03d2 0x23946778eff07d1 0x241c46d87151166 0x2dbc3c9878b0f22) (w 0x3b243e180251032 0x1cfc24983310a8a 0xff42dd84f710b2 0x1f744268877107e)))) (q (q (q (w 0x22c4551402592aa 0x20645b7879301c3 0x151400f87eb0382 0x13dc764873f0f72) (w 0x213c41a84930662 0x102420a88290fa6 0x252c4aa80c9004a 0x201c072840710de)) (q (w 0x39659288b2804b 0x217a203c4591d7d 0x35fa012c82b004a 0x30c61547cf849e) (w 0x22c43e78f191297 0x3b824aac5a50ee6 0x388c15582951836 0x2484458895507ba))) (q (q (w 0x25562d287670ee6 0x8d2551c94b10b1 0x93c4aa8aa31db2 0x252c42d4955804a) (w 0x9455180251db6 0x26dc78f4aa392aa 0x1c3c64a853d016a 0x124c1278a0d0ece)) (q (w 0x2fbc668887697df 0x255601289551546 0x252c40a84f51dd1 0xff44264aa38f9e) (w 0x2a8e5518bef90b2 0x268460acf2b0fd5 0x24847704c678156 0x35f6534876703d2))))) (q (q (q (q (w 0x30542098af30b52 0x319c11982ab052a 0x3b641194def849e 0xf746f7884d0156) (w 0x252c0124aa39546 0x1eec15487ec9bdf 0x8cc56a84531836 0x37bc42d88450156)) (q (w 0x2a8c50687731162 0x25545f7802512aa 0x24fc0f98a6897df 0x2b542a2844f087e) (w 0x37ee42784f51aea 0x38ae21f8aa1127d 0x17441988d090a46 0x204477085bb15aa))) (q (q (w 0xf7414982a9103e 0x113c715481196de 0x35d456a83310a8a 0x38ae24987c50f6e) (w 0x23cc3fb829114c9 0x8cc4088e2b1836 0x37ec20980ab15e6 0x1bbc3998c171de6)) (q (w 0x1dc449088b111b6 0x28343b387730ed2 0x251a408c49307ba 0x20643fa8947857e) (w 0x25ea6fdc2930552 0x2ac1198dfb1a72 0x204443b884d0b76 0x25545518bef0926)))) (q (q (q (w 0x15145a54811804a 0x25565ea85ed098e 0x1b4436c89210e66 0xaac3f681e905ee) (w 0x1eec2268cfb1c46 0x27ac20e8409106e 0x1f3c40c82bf0b8e 0x32546a08f3a92f7)) (q (w 0x124c5b787910e2a 0x20642e382bf12f6 0x25ee20e89eb0f9e 0x3252551c40910a9) (w 0x1e4442087150662 0x36a440c8b6f19a2 0x192464a4b4b849e 0x21043e28331089a))) (q (q (w 0x2a8c2498b4b19a2 0x3572324c41d12f6 0x25ee15587eb03d2 0x2bfc40c89470fd5) (w 0x1ee24a3c24f1b52 0x213c2dd89471a72 0x20a4711849312f6 0x167c20484150c92)) (q (w 0x1f32324c0251022 0x24841198b6f052a 0x130463d872b010e 0x37bc3ea8493076a) (w 0x944f587ad089a 0x37bc76848118c92 0x19241df88110fbe 0x20a66de878c9023))))))) (q (q (q (q (q (q (w 0xa4c3ef8ec90f59 0x20a45b787cd052a 0x1f5457982330926 0x1f4c1fe84130156) (w 0x8ce32480251022 0x2dbc40c87cf1e11 0xcc41f1890f0f1a 0x1f443e98493076a)) (q (w 0x102420e84150faa 0x9432482330fba 0x1fbc0f489b88467 0x93c78680db1342) (w 0x116470887bc8c93 0x3c12408c8db1616 0x1ef44088c0b0526 0x1da446d8b0b08b2))) (q (q (w 0x1dcc458864910ca 0x192643184f50b52 0x93c32488d1108d 0x8ce11987d7004a) (w 0x36e49e80db1855 0x8ce4158233004a 0xf1c0438f0b046d 0x93c4f587c7089a)) (q (w 0x17046b088208c93 0x1da446d824f0ba6 0x21ec3f084f50b52 0x72c0f98caa9023) (w 0x2ae447988c105f6 0x2a3c04388110f8e 0xed4324887b0896 0x22c40128def10ba)))) (q (q (q (w 0x1da446d88a90ee6 0x219c2d487710e66 0x1f8443c84f51066 0x234442846498466) (w 0x8cc012824f0c92 0x2ee2012c02501b6 0x23bc2d240db8b8e 0x2f542a28b1a8467)) (q (w 0x262401246498bda 0x20a6504819c9023 0x20ce2e185c519a9 0x246c12c8c8b193d) (w 0x169448b803304b2 0x14f457685a490cf 0x2aec668880c90f3 0x23be1df8f251dda))) (q (q (w 0x1dca4a3cedb10b5 0x279449f497b9d6e 0x26e61608067191e 0xbd24f2c97b0b49) (w 0x16943b988b11a4e 0x151460f4a8f804a 0xb0449f8c8f15db 0x3bcc2208d7b06d6)) (q (w 0x1c3c458872b05ea 0x1cda579c4930e2e 0x1041b581170d22 0x1b84331810108a2) (w 0x151433886750d06 0xb0c1608c1f017a 0xf8c6bc858b077a 0xcc457983e9091e))))) (q (q (q (q (w 0x35ec65a40418926 0xbd477983e907c6 0x1e4445887150e66 0x124c19880410f26) (w 0x123e0bd863c8083 0x1312547ca8f10d5 0x1ed42248ef51826 0x34fa3dac5c31e22)) (q (w 0x2bce38783e30b16 0x35fa547ca8f1055 0x33443e24b1b84b2 0x2d2e3b887331246) (w 0x2bca5dcc7330ee1 0x246c17a4af39242 0x304e56b881697df 0xbb2645cd8b10d1))) (q (q (w 0x31b209ec13d02e2 0x140c64541718142 0x6740ef82f698db 0x107420482b918da) (w 0x27dc38b88b101be 0x90412c80b50926 0x140c4144c6d84b2 0x20d4277884b1053)) (q (w 0x9412c8aa318da 0x3045478415083a 0x379a551c81101be 0x37c55188271052) (w 0x9412c88110182 0x96547841d0812 0x217a06fcd2f1279 0x7f40cb4025804a)))) (q (q (q (w 0xef403d83e69023 0x2a3e44c85d280f7 0x21ba551c5031d99 0x14fc39c4025804a) (w 0x21ac27588c098db 0x327e06182490572 0x15f2655c32f14a9 0x31b43f2881b0a56)) (q (w 0x1f3440f84f50eea 0x1dcc45889071166 0x32d62d28edb0ece 0x15f42c0852b0c59) (w 0x3ad476787f510e2 0xb7c65a87dd1032 0x92415c81d903ba 0x941f98e83069a))) (q (q (w 0x2b5c40c462d8186 0x131439b88b1196b 0xd8c196835f0722 0xb7c1f8848d0966) (w 0x5340ac805d0492 0x32cc06183bf01d6 0x24742f8432d804a 0x21a46f0853f09c2)) (q (w 0x49c09481bb0afa 0x12344fc84b30866 0x7640ee834f1d0e 0x18b41a682490572) (w 0x39c06183f31d06 0x39e0128cb3065a 0x39c124814b07e1 0x940618c9f1956)))))) (q (q (q (q (q (w 0x52e54d82f481cf 0x284226866d0da6 0x76655d87be8377 0x39c0ec81bb0f85) (w 0x12445cb40e78186 0x1dcc458814a8377 0x30c40585a503b3 0x2052073c0e7049e)) (q (w 0x306c56b87ed0382 0xcb615f881483bb 0x2daa073c0e710a9 0x20e16181f30106) (w 0xbe21a7ca9b1e3d 0x15243da84c500ce 0xae44e689ff0be2 0x22c41da80c90492))) (q (q (w 0x14f43b488a90ee6 0x1dc439989210926 0x1d9c3878c950662 0x7921afc0e70b4a) (w 0x296433b86e31972 0x137c2f585c316a2 0x124c0ca819302f2 0x10f422484f50662)) (q (w 0x3c44576893e83cb 0x112421e81e51a2a 0xb0c16081ab0106 0x1a9449083b51e3e) (w 0x1ccc3b488a90ee6 0x3254249853d0ee2 0x20e2d287670e1e 0x6f4387807f0fe9)))) (q (q (q (w 0x1c441f8331192a 0x564075802f00d6 0xb8416f805d00be 0x202c1df87dd1d7a) (w 0xd7c5d888190492 0x1ae073824f004a 0x1ccc4918f2d0f59 0xefc2d288ef0ee2)) (q (w 0x1f0a038c49307ba 0x32403580711d8e 0x39c249824f077e 0x20646ed827e80d7) (w 0x2dbc43b87dd0f86 0x1e344918cd10b4a 0x243c458872b0ece 0x8f41f287170e1e))) (q (q (w 0x124c1da806b016a 0x2b242f7406b81ce 0x2f5424b864080e3 0x342c689f30e36) (w 0x224408d8229045e 0x1b4c02f89210d16 0xb7c17a805d0da2 0x92403fc2b905c2)) (q (w 0x1ac41540e7889a 0x1ac06c814a80d7 0x52e2d287731162 0x39b20d5c8e51031) (w 0x5d411788a10daa 0x79604381c10fea 0x21c0f280e70f85 0x202c3ee806b01b2))))) (q (q (q (q (w 0x1c2073c24f0296 0x2ec43aa88590f26 0x39c40c85c7057e 0x1ac06c80250296) (w 0x2b245cf406b9056 0x2b543378377087e 0x1d9c49087f70b76 0x1dcc4588e6d1a26)) (q (w 0x124c6c840719a26 0x1fb42dd8ad50cde 0x344c3b389210fee 0x22c460d807101cf) (w 0x940e08d130ee6 0x52e15c8eb280e3 0x3be20ecc1d91a25 0x371c5b581791a36))) (q (q (w 0xb8617a82fb03e6 0x7a40ba800711e1 0x1c47c80e6800f 0x13d406480e78e26) (w 0x344c3b986a5120e 0x29621afce35021e 0x15140528ef906d6 0x162c1dd83bd183e)) (q (w 0x13d479c849307ca 0x241c3b389210e1e 0x344c3b887330ee6 0x2941f244df816a) (w 0x8f41af84de8afb 0x93c06481d90186 0x1c3f541d980d6 0x32408780a90382)))) (q (q (q (w 0x29a40f98bf8800f 0x8bc27a8a21043e 0x1dcc45882f5120e 0x19c262423d9a26) (w 0x151449f82fb06bf 0x1ccc5ea8d751de6 0x113c21f89211162 0x2b543b387730ee2)) (q (w 0x137e2dd849313b2 0x26e20ecc1d90fb1 0x18b6262836b1102 0x22c43998ef305ea) (w 0x1d9c3b987711242 0x19be24989d905ce 0x201a33bc4df1019 0x1dca0ecc24f03b2))) (q (q (w 0x4fc07540e181c2 0xf5c21983490966 0xfcc19a83f107aa 0x2b5c337881481d7) (w 0xb44075813f8f7e 0x344c3b988b101c2 0xd260ec806b004a 0xd243e980eb1e41)) (q (w 0xd260ec806b004a 0x38445882d1027d 0x4fe7908d130ee6 0x1ac01283490186) (w 0x137c40a434983b2 0x1d9c4908a6515ae 0x3aa3aac7731162 0x3843aa80eb8186)))))))) (q (q (q (q (q (q (q (w 0x1f523c6c0251a26 0x1f4c3ef84df01d6 0x1ac01283490f1a 0xc2c2d4406b83b2) (w 0x241c0d5434996de 0x1ed60438d130ee6 0x21c3da8b7d0f99 0x1b4432883f08f6b)) (q (w 0xafc1a4880305ea 0x1f2c3fd84f50b8e 0x76403580d90f6a 0x1ae435824f004a) (w 0x113c21f8c1b06c1 0x3662dd8b0b0ba2 0x38da035c06b1055 0x77479241d988fe))) (q (q (w 0x288c11280c90106 0x77650687731162 0x1f4407789c91d05 0x325429e8331016a) (w 0x1f5414d89e10926 0x1d9c38781dd0f5a 0x1720eeca23141a 0x3bc07689c900de)) (q (w 0x306c0e087f480df 0x2d44fb87171162 0x2784249806f01df 0x1f743e188590536) (w 0x940358a2303ba 0x1ee40e1876a83bb 0x17340ee884d0fa6 0x8943378f2483bb)))) (q (q (q (w 0x124c7634651821e 0x288c0ee865110b2 0x3c6a0eec22500d6 0x3245118f210106) (w 0x1f4c0708d128ed7 0x288c42c40e18ed6 0x77407088191762 0x53403740e180d6)) (q (w 0x248c05a87b101da 0x1dc4387873313ee 0x200c68984930ece 0x38544008a230f96) (w 0x200a037ce151016 0x1fec27a83491446 0x35f42d241dd8f96 0xafc6a1476b89ea))) (q (q (w 0x1f343d687d50b8e 0x1f4a440c76b0f6b 0x8dc1558881182a 0x7760ee89eb1446) (w 0x288c11b8ed910b1 0x1bc0ee87dd1016 0x1be035802501c2 0x3b6c4a380830fbd)) (q (w 0x38438987d281c3 0x334442c40e18ca2 0x1c4e426887703bb 0x2c1c2d240e181c2) (w 0x2d2a440c803101a 0x16944a384931b52 0x23be51188811446 0x23e642284df109d))))) (q (q (q (q (w 0x3843898a2311de 0x3c1a389c0c91446 0x24845328cd1065a 0xd22196c5a50ece) (w 0x1f4c422881309ea 0xcb6511832d11df 0x213443b8a2303b9 0x1ac0378713065a)) (q (w 0x70471287ec80df 0x32427a80831e72 0x28343b98907010e 0x1c4e0e087c883bb) (w 0x1f5424989f71e1e 0x1c3c06481dd1da6 0xd3a0eeca0d0ece 0x124c4fb8c95016a))) (q (q (w 0x1c3c0ee88030f96 0x288c0378a0d0ece 0x1ee20eec7cf00d6 0x1f4c27a8651000e) (w 0x1c6338800800f 0x16a43b989070d4a 0x1bc0ee87d309ea 0x792003c06b1446)) (q (w 0x202c76387c301de 0x3be42684930fba 0x27ac0eecc7b0f85 0x213424983b501de) (w 0x1ac511800710b2 0x2d2a003c06f010e 0x13d42d189470926 0x1f5466887de81df)))) (q (q (q (w 0x23e444080a701de 0x1ac0648a2301c2 0x772077c00700de 0x202c24983b5014e) (w 0x213451180e110b2 0x1ac064800701de 0x1fea003c06f010e 0x3c6c04180e18692)) (q (w 0x1daa041cf2109ea 0x27ac3da8e230556 0x288c47780c90106 0x21c5be880a8107) (w 0x20c40c80c31856 0x3be003806b00de 0x1f0c05388e51015 0x1e4448387331246))) (q (q (w 0x21642498b6f0f26 0x20c426881901de 0x1c037808700d6 0x24845648ac680df) (w 0x2c2c42c87790186 0x21dc15f844b19a2 0x1bc196884d1032 0x1e0358025000e)) (q (w 0x13d42d4814b047d 0x32405283e5016a 0x1c3c5118f390926 0x13d470a85a90ece) (w 0x38545118f390cde 0x29b4534406f89ea 0x3bcc03787b10082 0x1ccc79c8493182e)))))) (q (q (q (q (q (w 0x1dcc3b88edf1162 0x1c1df80c90b52 0x1ac70a8a2304ea 0x19bc3d6404189ea) (w 0x1044dd87d500df 0x940358a23000e 0x32407388028083 0x1a9448384f5077e)) (q (w 0x20e689810f0ee6 0x32403880b50af9 0x20c249810f077e 0x344c3b3870f1446) (w 0x1c651180830cee 0xb84041c4df0f89 0x344c3b989071162 0x29627a8f390cee))) (q (q (w 0x1eea038ca2300e2 0x1fda073c85b1a6e 0x124c04188f31836 0x22c446d873301ce) (w 0x16a43b987690ee2 0x22c460d408389ea 0x36a4148808281df 0x1c65118071046e)) (q (w 0x1f54041c4df0fbd 0x288c003804100e2 0xbd2020c86b00d6 0x22c414c80719bca) (w 0x168c5bb87730fda 0x52e3ea880309ea 0x306c17a88430fc5 0x16a43b988b1047a)))) (q (q (q (w 0x21c00380ab09ea 0x288c0a5806f0082 0x2ac054808700d6 0x344a037c0070082) (w 0x39e3ea80e7112e 0x288c07380a50105 0x2a4055806b00de 0x10643580070082)) (q (w 0x4fa037c1e90fc9 0x1c1df802501d6 0x27643ea40838082 0x20c07587550f1a) (w 0x10400383bf004a 0x20545be88028107 0x13d411e80e0814b 0x2ac51180a51e42))) (q (q (w 0x1c0358083010e 0x1e415886b0082 0xbd2020c4531b91 0x87c68c406b995e) (w 0x1c42f40839df2 0x241c45882e0800f 0x2943c28d36814b 0x39e14887f681c3)) (q (w 0x168a075c1f305cd 0x269c3ba413f8ee6 0x4d41f2414b82ea 0x1fa427787f283bb) (w 0xa6c71041e58fda 0x8f60f28bdd1032 0x7a40ba86a10329 0x8f40f280170daa))))) (q (q (q (q (w 0x185c0e08e7f01e6 0x5642da84eb0b66 0x278413f82df00ba 0x1faa0f2c25d0536) (w 0x7043f687f31222 0x185c0f280870296 0xa6c13f82b90b66 0x244440141e584ba)) (q (w 0x79411ec8011012 0x79612e85b30c2e 0x2d3c170cbb110ad 0x39643f6432d9032) (w 0x2842268b7700fe 0x1f0203fc7bb108a 0xed475583499222 0xdb4419434f8926))) (q (q (w 0x159c4ff8c1f073e 0x2943ac87930ac6 0x35543dc853f03ea 0x185c2e6807f069e) (w 0xcb40f2823d09d6 0x9742d986170b6a 0x1fe00380251bbe 0x1f4c6ef89110fa9)) (q (w 0x9742d986170fb6 0x1fe003802500fe 0x377c4038b8d1091 0x974557800700fe) (w 0x16d4012800700fe 0x3c24012800704ba 0x1fe03f80071bbe 0x97448d8c8d13fd)))) (q (q (q (w 0x22444f9822683cb 0xbd436886d31242 0x21540f28868847b 0x1f8a0f2c8d90c2e) (w 0x377c0f2432d8532 0x7963ec800700fe 0xd3e19a8d1d10a9 0x24bc3f8843b1b9d)) (q (w 0x1cfc1988545003e 0x2a4064886d1076 0x7e12e893109d6 0x137e43680e10f7d) (w 0x36200fc34f003e 0x9e443689fb0a1e 0x1e2c45886c711b6 0x87442a8b5b0f26))) (q (q (w 0x7c40c85c7057e 0x24ba00fc3351a3a 0x34e43d880a919c2 0x203440185bb0926) (w 0x7e19a8d1d003e 0x24bc3d6843b0cd1 0x1f7c3ea84931d92 0x262c19a8d1d003e)) (q (w 0x23640f2862f0aa6 0x1c12e802500fe 0x1fe4888826803f 0xcd46f38a55104d) (w 0x7e00f882a81b3 0x7963878e2915e5 0x2ed21a7c29516a9 0xafc42b857d991a))))))) (q (q (q (q (q (q (w 0x1ee479d8c948ca3 0x35541cd88348cdf 0x1ccc3378923098a 0x124c4e687910e2a) (w 0xcd452a8dcb0ca2 0x27ac2e682bf0b8e 0x206412e85b30c2e 0x1c012801f069e)) (q (w 0xd4409e80f08cdf 0x9740618a55155a 0x19443ea413d96ae 0xd261a487b886a3) (w 0x248c3e981f51aa9 0x22c4399834905ee 0x124c4e687930f22 0xafc337813d06a2))) (q (q (w 0x17341a788190b8e 0x7c2d9861713d6 0xd26003825d004a 0x1fa1a8c25d11a1) (w 0x353c41280d9027a 0x185c1a8834f0692 0x7c2d985cd13d6 0x1fe003825d004a)) (q (w 0x36a440c891f1dad 0x3b2443640d984ba 0x36442a84930f7e 0x20946a2882681b3) (w 0x9742d980d91a9e 0x140419a8a5511a2 0x16cc03f862f0aa6 0x974012801f16ae)))) (q (q (q (w 0x1a742734007800e 0x1e003885e803f 0x1d9a03fc21d01c9 0x27c419880d983ca) (w 0x2154435883b0926 0x964012833514aa 0x219c43540e5800e 0x1682072c00701ca)) (q (w 0xa6c41140d981b2 0x13cc19880d8827b 0x217c072882a81b3 0x14bc2d585de81cb) (w 0x322a0f2ce910532 0x262406082591052 0x25bc00380e51d5a 0x94003825901ca))) (q (q (w 0x140c1028dfc804b 0x2624060805d1916 0xcc0038ead01ca 0x1e0038025005a) (w 0x1dba012cd070b69 0x70441040e58dda 0xd265ed8c36840b 0xb9a003c00710dd)) (q (w 0x340453b435183e2 0x16d627b883e8b57 0x2c2a328ca890ee9 0x194263466f91c6) (w 0x1a761dc8abc8cef 0x241c3208e391d75 0x174c3c288b1182e 0x16ca350c5bb0896))))) (q (q (q (q (w 0x50c08546c784d2 0x1c561578b1c8ddb 0xbe23aac0911519 0x323c2f6476b8ab6) (w 0x14fc48a478d999a 0x9fc37682848f23 0x1bb645f8a0c850b 0x131a3dac9331245)) (q (w 0x208e17c87cf80ce 0x130234ec0910d39 0x1f407f4827892e 0x20a6281862e81ff) (w 0x122419c17b0c71 0x45c04f836f0362 0x1a1c32b8101022a 0x19c6e2866300aa))) (q (q (w 0x30ba08bc4c71a3e 0x524259836308d2 0x9465d8c4307e6 0x34344148540804b) (w 0x12ce14c8ee286df 0x70a414c90d1769 0x32545ba41c38b9a 0xc8c19e833b098a)) (q (w 0x18e456086710dbe 0x163c10f8a430016 0x210e38d82268017 0x2dac433c1ef05cd) (w 0x1e62440c5a5117e 0x18f444047998386 0x274051879d0f32 0x22a44bd87070eaa)))) (q (q (q (w 0x1e6600385a50ed2 0x70c3f58e7d19bd 0x131c1608d1f00ce 0x1e7c40982f505ce) (w 0x22c477989070f32 0x1dcc3b8873312f6 0x1c1a0e1c0070b4a 0x45a3cccabb160a)) (q (w 0x3bdc17384410582 0x70c3cc87b905ea 0x1ccc348890712f6 0x1dcc4588ef30ee2) (w 0x1e8a08bc0070b4a 0x2c73a41c3800e 0x1d9c3878a93150a 0x22a43b9864f120e))) (q (q (w 0x16943b887330ed2 0x110622481c30017 0xd7c3388bcf01a5 0x2dac3ccc63900c6) (w 0x8bc66f821f0132 0x2466e4881844e 0x212244bc0d500c6 0x45e42f81170882)) (q (w 0x2fc220c21f0d39 0x1b54397876a8d3b 0x1dae33c867d1242 0x27ca477c0b51535) (w 0x21aa47cc6d11242 0x9c5e04117822e 0x243e004809d0042 0x24463d38edb0f51)))))) (q (q (q (q (q (w 0x169400584490e0d 0x24446c3809d10ee 0x5f465785ec8017 0x29643498d090a1a) (w 0x27ec00a871b1582 0x22a446d822f1486 0x1dcc3b48921120e 0x87c22184550ece)) (q (w 0x16ec48085a50b1e 0x219404e8a211a4a 0x1c00587a110c6 0x120c3f5400b822e) (w 0x27ec44085150366 0x1ccc4098ef305ea 0x22c4483864f11b6 0x1da43b8897b03be))) (q (q (w 0x2834173880f0ee6 0x1e7c423884d109e 0x2e00381170016 0x1b4a08bc52f0bc5) (w 0x7c45a441b38cda 0x203e13f88188907 0x32ea409c2b9057e 0x19b4396484d84b6)) (q (w 0x245624b8ccc9103 0xbe43c684970ab5 0xe64263455b9926 0x1a040fd491d8892) (w 0x125c00a8bc88d03 0x17bc5218a19019e 0x2244454867d139a 0x16342c7821f1242)))) (q (q (q (w 0x31fc36886d30daa 0x70c48fc09d05ea 0xae45dd880e9267 0x1eb24a3c1c31266) (w 0x33c58780b514a6 0x107e20f87ae92df 0x1a76762844d0d39 0x1b5466e867d12dd)) (q (w 0x11343d78c6302f6 0x274448866d1432 0x2626339869c92df 0x318c0678b6b0f5e) (w 0x25bc369867b192e 0xb0416182b9013a 0x19b422687be92df 0x33943d6498b813a))) (q (q (w 0x1f043d7861716ee 0x18c5b586730d3a 0x19ec17d80cf01aa 0xa6c4b7898b0da6) (w 0x24cc16189470532 0x70c04e8bbb1032 0x141c4cd469d8016 0x251e0e087bc9267)) (q (w 0x25be5428dbb1431 0x206234ec69d10bd 0x1a74424498b9692 0x2c2c5a387788d3b) (w 0x1e843d485bb0896 0x26e448f885e9373 0x1a824dcc69d000e 0x325c350cebb02f2))))) (q (q (q (q (w 0x1e144588deb0f2e 0x1e843d4844b1616 0x2c3c66e49bb800e 0x1b4c36a88910cfa) (w 0x7d44e4c2fb0ec6 0x27c66f587de93c3 0x26ec04e8d8713c2 0x26e415c82c30582)) (q (w 0x265a4f0c00b0d3a 0x110c5fe4997813a 0x27ce4488dc90452 0x2284221877f1615) (w 0x1b4c6078cdd127e 0x27428e851713e6 0x241c6078cdc93ef 0x27dc4fd87851162))) (q (q (w 0x1f5c6f8899702f2 0x26ec4328deb0aa6 0xae416182c113c2 0x26e634e800b1372) (w 0x1e5c60b88230d41 0x1e0c39987851162 0x1de44908ac7092e 0x7ea4ddc44b1616)) (q (w 0x29dc02a86b31066 0x1d5441181cd1d76 0x125c4dd818505e6 0x24842dd8ac70bda) (w 0x1c243c288b10ef2 0x2c2c3c187330efe 0x303c35041fb8896 0x2c2c3c288b10f2e)))) (q (q (q (w 0xb0c1608deb0896 0x1e843d481fb0572 0x2eec74041fb800e 0x361c04e8b770fee) (w 0x1ac4c48e748d43 0x113433686d30cf6 0x361c04e86a10f8a 0x247c15c89f10586)) (q (w 0x1a744dc81fb1b0e 0x84c446400b8016 0x116433741fb962a 0x110c22a8ee48cdf) (w 0x236c6e485ed13f6 0x16ec36886d31242 0x1a8624483648d3b 0x1ace46d8d0913e5))) (q (q (w 0xd82005c00b10bd 0x2c424475582ea 0x17ac25d80688017 0x113c684850d0096) (w 0x248446d8b0b19de 0x1b4436986d7143e 0x26460781f30042 0x337c117865b16d6)) (q (w 0x3424700404b8b76 0x3360668d3680d3 0x12ee2f689150bdd 0x2862005c00b1055) (w 0xd923d0c773120e 0x356c2ef8dd5086a 0x94411b4823852a 0x223615c8cd69067))))))))) (q (q (q (q (q (q (q (q (w 0x178248ac24d1afd 0x33a48fc4810a52 0x2c4034989978a 0xbe40fc855a9373) (w 0x1542e185468ab7 0xe8c38086ff0dc2 0x245c506886a8a8f 0x177237fc2f50daa)) (q (w 0x12ec2a347018742 0x2fc4c4433d867a 0xb0c5b58a770ce6 0x37043b9864f0582) (w 0x130424987691152 0x151e2d287710e66 0x131c2a3806705cd 0x151e2d287710e66))) (q (q (w 0x354525801b1781 0xbec47081148037 0x203e15c880e91c3 0x326a37fc8130dfd) (w 0x93411b4989800a 0x2a2c1b4833c846f 0x22a433e80d5079a 0x1b4436986d51242)) (q (w 0x2a2a19ec4c70376 0x33ec39683699152 0xbe24ddc497104e 0x27860fc839f14c6) (w 0x19f4399867701a9 0x1bfa33bc6d50db2 0x1eb237fc9b916aa 0x26ec19e47138e26)))) (q (q (q (w 0xbd433b86d90e66 0x19de15f86ec867b 0x1bb24ddc7c30f66 0xcf24f8c7f50a8e) (w 0x246219ec44d012e 0x193c3e680cf049a 0x1694173877303d2 0xcf415c82bf103a)) (q (w 0x113404b82ab13e2 0x70c15682951376 0x24f240ec9b90dfe 0x1bfc156881d0162) (w 0x1c7237fc9b9000e 0x78c11d808717a6 0x1dcc32785cd03e6 0x396c3eb87691152))) (q (q (w 0x24842e385ef0fde 0xbe44318a0d0ece 0x70c50687731162 0x1fbc4a3881710c6) (w 0x205c15f86ff1372 0x207637f87ef128e 0x1f5a22fc45f1515 0x28343b988b10eea)) (q (w 0x9fc40b494790c6 0x1f5c4a38bdd0572 0x28343b988b113be 0x1bfc4dc881d10c6) (w 0x2f4c3a6849c903b 0x1d3617c85ef03c6 0x1d341618e6316d5 0x1f5a3a6c0cf161e))))) (q (q (q (q (w 0x2c0c1db874d1cb6 0x10ec6e083c71516 0x22a43b389211dc6 0x22c432780970ed2) (w 0xf1e4318a0d0ee6 0x1fbc60d89df0fad 0x22c44dc881d078e 0x218c0e18a0d0ee6)) (q (w 0xa5460943c78dfe 0x28343b988b1078e 0xf1e37f89b910c6 0x2d523a6cc790fdd) (w 0x26e41e387bd055a 0x3334430481d8dfe 0x3ec01f80450a02 0x238407b811b119a))) (q (q (w 0x2eb42f6843b0bb2 0x1a2c36889210b9a 0x1f5c0f482f10da6 0x2d5414a88170b8e) (w 0x1b5433e8a4b1072 0x25c3a681e905e2 0x385c40c474d8fae 0x26ee15c82bf128f)) (q (w 0x7c45a4834f1031 0x396c53087ef10c2 0x43c0b789bb0e9a 0x26e437f83c7103a) (w 0x202a1e3c0070386 0x12ea37fc80d1db6 0x248446d849117a2 0x1b443698cfb13c2)))) (q (q (q (w 0x21dc17c85bb0896 0x156a25dc0b703ea 0x124449088b10e66 0x1d9c3b987710a3a) (w 0x112c2d28b3919f6 0x12ec3ef87dd0b76 0x14341b683608977 0x112c2f685cf098e)) (q (w 0x28340dd88770b76 0x248446d89170e66 0x1b4436986d50db2 0x21da25dc4bb05ea) (w 0x16ec39e455b8dda 0x28340f488ea8e9b 0x12ec3a688770fbe 0x145c3c444bb878e))) (q (q (w 0x2fc6d783a28f13 0x2dac32286730e0a 0x36da382c2c10586 0xdb43c487050cc2) (w 0x1dec6e081bb098e 0x1dc432788a90e66 0x169459c87730ed2 0x16ec16082c30572)) (q (w 0x1ccc5f347058896 0x21b43828e8c8ef7 0x151c43b4705857e 0x24c5d58bc08a8f) (w 0x1b4c33d8709181e 0x151c69b898f0efe 0xb0c3828097089a 0x21da2a3c7d90582)))))) (q (q (q (q (q (w 0x2c2a382c1e905ce 0x7a4382844b126a 0x1f7c76d87dc8e0b 0x12ec48885470e0a) (w 0x156a25dc007078e 0x93412045478e9a 0x12ec2a382b90ab7 0x12ee00583c70dfe)) (q (w 0x151e1da866107c9 0x1efa37fc09b17d1 0x10145584705878a 0x207644688068f13) (w 0xefc25d874d0016 0x1fda3a6c5e505de 0xa4c11a488d950e 0x1b5433e8c1091d7))) (q (q (w 0x1f1448d833c9223 0x2c40387a911d6 0xefc1e3874d000e 0x17ba19ec5e505de) (w 0x248436c873312aa 0xafc2e382f50da2 0x8c33a8cc091d7 0x17bc2a286490c7e)) (q (w 0x210447584490bda 0x2dbc5e381bb0f12 0x248433e873314ca 0xbd436886d50db2) (w 0xcf440c85c7057e 0x1d3400384bb0f52 0x179417783bf078e 0x2c25d880704a2)))) (q (q (q (w 0x8e2f282ef077e 0x1f7a0ddc55b0fbd 0x250c650433d849a 0x1f7472d87f4878f) (w 0x25c22688e08977 0x1d3612d891a8c93 0x1a2011c02310bd 0xa54073406983c2)) (q (w 0x10bc1dc810081cf 0x1e2628f8ca8885f 0x17a42d08d9f0ecd 0x238606c84f30662) (w 0x662475c4430ba5 0xed472649439412 0x245c2d0886a92ab 0x256a4dcc5d10efe))) (q (q (w 0xc2c4a9495b8a0a 0x30474149e1968a 0x106447e80ed01e6 0x1be637c8b4491fb) (w 0xcdc4ad49f18a7e 0xd9423a85da92b7 0x14144a149f99406 0x16ec5a688689287)) (q (w 0x1f6412082b910da 0x2943c288fe9487 0x36d43c24a538b76 0x29560fa8d6902ea) (w 0x23fa530c2bf1051 0x5e44fb4a6391ba 0x333c4f94997932e 0x19fc06749f391b6))))) (q (q (q (q (w 0x17cc19089f28cff 0x27de4808455013a 0x5e45a0809113e5 0x335452c80651176) (w 0x1bf42e985670886 0x281c36986d711b6 0x145c2dd8b4d0f36 0x13c429f8c270a3a)) (q (w 0x265c4034a6583ea 0x2d3416082c303ea 0x13c429f8c270b76 0x29aa4cbca6503ea) (w 0x2b7c0ca85670042 0x265a532c69f0ea2 0x265e521825104ba 0x303c5428bfb1431))) (q (q (w 0x1e143698a6b920e 0x2742dd85d31b92 0xb0404e89c894db 0xee459249c98586) (w 0x2a1e5a0871b19ba 0x1bfc1914a8982f2 0x239c2f5849d12ca 0x1adc35f8921145e)) (q (w 0x2742dd822f120a 0x1b8c2a287291512 0x7cc5b58cd50c8a 0x29b422a84431392) (w 0x8c25c82c10586 0x1a7417a449d8b76 0x21a224ec49d0296 0x9743cb469d932e)))) (q (q (q (w 0x1ca600a871a8dc7 0x241c3848a850796 0x110c2e987850efe 0x1d8c4f943cb813a) (w 0x2744cbc2fb0da6 0x29b622a89009393 0xf2c59649c99392 0x144a1e5c09d0886)) (q (w 0x15e43708779034a 0x7e453b896103e2 0x2dac1e58a6d0eba 0xb0416189c903f2) (w 0x69629f85bb057e 0x694289c90d1689 0x1f6c12887cb0dc6 0x1a7652185bb0d3a))) (q (q (w 0x1b8e117889114c9 0x1b8c0bc8a8716d5 0x14fc04e82c10586 0x8c25c81f509e2) (w 0x19f433080ca8dc7 0x1d7660780210daa 0x1b8a4b0cb431509 0x158c2b3836d191e)) (q (w 0x2dac4b086bd0dfa 0xae416082c30eba 0x27429f84f103ea 0xbcc4928c648dc7) (w 0x1b8e29f81f50dc6 0x1ea23aec0270325 0x94412e880d0dc6 0x290c34e87df10e6))))))) (q (q (q (q (q (q (w 0x249657f87be8d3b 0x1f022abc55705e5 0x22c453549618382 0x299633e8b6c9487) (w 0x8c3118a470f45 0x29ae12e85b2948f 0x188c5238a490f35 0x23fa523c69d0046)) (q (w 0x1b5233fc0970cfe 0x1fc43ba8a6d94ca 0x94441d8925004e 0x291c40e88070cde) (w 0x2a1e28a89fa903b 0x2a2620b8c3b0069 0x324011869d103a 0x88c53b481d948e))) (q (q (w 0x88e4588c0f182e 0x1e8a40ec81d0fb1 0x8c3118a479492 0x27424e4a8d8d3a) (w 0x207434e8a8d0aa6 0xe9c028888a893b 0x12743ec469d8a5a 0x1864523449d90da)) (q (w 0x272a40ec023093a 0xabc2f0488b88f2 0xa544534a4788f2 0x11d429785e0951b) (w 0x2abe73385de9537 0x1fc45d581e91451 0x229c15682ab0f7e 0x2a3440c82bf0c32)))) (q (q (q (w 0x8c24e88070c32 0x25c0f48a2c9453 0xab415587b70fd2 0x127451487ff16aa) (w 0x3a1c67347e9903a 0x222c45387bf0532 0x206410e8aa89453 0x27401386191452)) (q (w 0x2074011849d0fd2 0xf965c583e48fd3 0x201a3f4c7e91075 0x229e30c88a7052a) (w 0x21a2514cb4f1011 0x94472e4a2d969e 0x8c20b8a291593 0x32454488a71032))) (q (q (w 0x127401187e9103a 0x229e6ec87be893b 0x32454486e310d1 0x8c24e881d0fd2) (w 0xa6454d8aae893b 0x1fa605a8cac8dc7 0x1f2474381f11bb1 0x207644586e30f5a)) (q (w 0x1e1224ec49d0fb1 0x1fc46a88d6916ce 0x99c1778c4110da 0x2d244928d509453) (w 0x21b415f866f05de 0x19be24e8a291032 0x21a2514c4171265 0x1a6c0c1466f8cde))))) (q (q (q (q (w 0x2bb664b8cdc955f 0x246a579c74d0939 0x144c24e8b0584e2 0x144a583c5bb0f46) (w 0x201c58381a50b76 0x20620d2c66f10da 0x694434451394c2 0x12743118ce4834b)) (q (w 0x28aa0d2c1a50046 0x35444c5466f812e 0x99c1778e5b1afe 0x27c24c5c1a5093a) (w 0x31b435b8a850b1a 0x13ac42a833115e6 0x16c453e883b0f46 0x127412d8a291492))) (q (q (w 0x6944c588070c32 0x3394434498b8046 0x8c0d286191316 0x9c44ac41a5893a) (w 0x256606189b6893b 0xae04d802b01a5 0x168a45ec8bd0915 0x248448b85ed0aaa)) (q (w 0xbd22aac6d10daa 0x162c22f498b9a4a 0x17bc2a1871c88bf 0x171422f45438bda) (w 0x155c44d445f8b86 0x17b42d187731162 0x16ec2d187671242 0x17b42ac82f28aaf)))) (q (q (q (w 0x1de43c289211162 0x15562aa855c8ab3 0xb9a2aec1a510d5 0x16943b488db0af2) (w 0x2f441618ad50886 0x16ec2d2876911b6 0x1c760e087e28b8b 0x17142ae49b78f62)) (q (w 0x27c60fc82f88b8b 0xf22515c24d0471 0x87c271818317ca 0x29261da8229045e) (w 0x155c2ac855513f5 0x21a42dd85c50aba 0x29a40fc8bf68aab 0xb0452480a30122))) (q (q (w 0x1d9c46384ed0a7e 0x1da44548773120e 0x1554436455793b2 0x156627688c08aab) (w 0x323a2e2c097019d 0x2457648c186e2 0x241c45880d11432 0x2742d287730c9e)) (q (w 0x2bb400a83c89493 0x22c45108a190b1e 0x1da44548773120e 0x2922510c09d0b4a) (w 0xae416082c30cc2 0x17bc5e985429493 0x162c460445f88be 0x4661ba81188a87)))))) (q (q (q (q (q (w 0x7c4460ce590fe9 0xedc222843094c3 0x115c08c83cc8863 0x295c2f58431199a) (w 0x46633187250a86 0x155415c8e17100d 0x306c4d087e48863 0x93c2d187731162)) (q (w 0x1f343ce87fb09f6 0x157415f85550862 0x1e6e48a879a8863 0xdc4089800f0091) (w 0x1ffa007c3b512ca 0x3c04388fd11c2 0xa644eb828101ea 0x8c17d81f10fc6))) (q (q (w 0x1dcc34888b10572 0x19644ec87691152 0x325c16182c114ee 0x200c4ec87731162) (w 0x1e6c12c8a451636 0x13b4534479b8572 0x396c3f288fd83e2 0x1554218879b0ff6)) (q (w 0x4fa218c55d057e 0x1e6e27d813f814a 0x168c3b381830f21 0xb045b584ed0d36) (w 0x1f620c1cb7b0f36 0x60c218469b814a 0x87c11441838aba 0x1eb23cdc0910863)))) (q (q (q (w 0x1dcc4588a071c6a 0xae40c184ed0b46 0x20624d0c55d0aaa 0x268440c4a57857e) (w 0x38d43ca49a1857e 0x60c2aa82b9163e 0x155c40a47959342 0x9640c282b914a2)) (q (w 0x27ac3fd82bf0f3a 0x1e5415f879d0f66 0x60c2ae85551342 0xcb614a832c8307) (w 0x37b21c4c3890651 0x4dc24545578672 0x1e5609b8aba8abb 0x25523cec291037d))) (q (q (w 0xabc6e149558b3a 0x5fe0c2817e9343 0x3bda4f5c59b18d1 0x1844c44abb826e) (w 0x961fd802480c3 0x2a323c8c5990f21 0x165c17349898c3a 0x1fe09b807e951b)) (q (w 0x33a2576c1371539 0x9941ad4af3887e 0x5c609b817084cb 0x9920d7c5c1035d) (w 0xa643d742658066 0x60c2ac435b8536 0x16640d2886b0aa6 0xd6674183588307))))) (q (q (q (q (w 0x154c2acc5990aa9 0x2c6e2cc81a4960f 0x206415c8e17160d 0x2c6c4354b25857e) (w 0x2c940fa8e1e965b 0x2062592c599165a 0x206248ac2bf122a 0x24841268b591afe)) (q (w 0x1fd40f882f90da2 0x2c943ee89151cb6 0x379248acb1b160e 0x2f4c2a14b39852a) (w 0xae44f889e10be2 0x1d9c490853f0492 0x22a404b88b11926 0x193c2e280b50ed2))) (q (q (w 0x24542c985a50ee6 0x93412145438306 0x245c0fc81189687 0x1d9c49080230972) (w 0x1dcc4588c930d22 0x16943b488a9012e 0x46616185930306 0x1c4c28a81f11215)) (q (w 0x1eb427684790bc6 0xa542cf85530bca 0x8c592854313be 0x2c1c14a89150b26) (w 0x2c1c2e6845e8e27 0x22a432780230972 0x27c43b389210ed2 0x164c2d287731162)))) (q (q (q (w 0xafc452845f8306 0x2c1c3d687cd055a 0x150c3898915164a 0xafc4ee87b29217) (w 0x8dc43e8bec93bb 0x242c4ee845f010e 0x1dcc45887130a86 0x2c1c48a85930b4a)) (q (w 0x2c1c15c8a60846f 0x150e2cc82fb034a 0xbd2389cb1b1015 0x111408045438a86) (w 0xfc089811b1217 0x25c4b7868516d6 0xae446082c30f36 0x4dc0d28b0704ea))) (q (q (w 0x150c36988910d16 0x2d1411b87130306 0x248444882290b1a 0x1c4c2a186d10da6) (w 0xfe0c18097046e 0xa0407a800f0231 0x7c453b832d0cb2 0x25c58382e703f2)) (q (w 0x324c3b488a90d22 0x164c2d287731162 0xb0c15c8183007e 0x22c464982c31442) (w 0xfc2c985a50ee6 0x2046d9400f8306 0x2bb44034119825e 0x3e11b803f001e)))))))) (q (q (q (q (q (q (w 0x3c3d8829b1bc9 0x164c5248237160e 0x201a01fc183165a 0x2cb401f845f013a) (w 0x3e11b8183001e 0x8dc389403f94ae 0x8dc3fd85c713c2 0x206201fc03f001e)) (q (w 0xfc00781831776 0x236c47f886c801f 0x21b201fcd130ed2 0x1efa01fc03f0b76) (w 0x206201fc03f1b52 0xfe689803f12f6 0x992097c94b10a9 0xbd20c1c4190a0a))) (q (q (w 0x21544aa83311c4e 0x1c3c46388b11076 0x164c2d187670ee6 0x996279883a846f) (w 0x252c19b8183046e 0x164c01185550fb2 0xfe59687a3007e 0x16ec28f891b16f1)) (q (w 0x316a0c1c53f0b32 0x13c40c142378c46 0xddc344445f83d2 0x1a162068ac88a87) (w 0x2cb43d188d11091 0x94412787a68e27 0x4ec06347138e26 0x2a8452e8c0e8277)))) (q (q (q (w 0x1cfc579854519aa 0xa5c35047a78662 0x1e9c227892e9183 0xe5403047a789ee) (w 0x5d458b8a5512f2 0x13f40fa85bb0a3e 0x106c6f98006922b 0x2cb4400492f8812)) (q (w 0x694424494b8e26 0x252c4eec13712f3 0x288630c88d89297 0x188c434891b1699) (w 0x1f642dd88d904ba 0x4dc2f282ef000e 0x1c4c3d1894b100e 0xcc458286f89493))) (q (q (w 0x266c41d885509d6 0x14fc2dd8a291cee 0xbbc0038d8f10d2 0x24bc52481370bca) (w 0x1e8c40385e505de 0x268c1b246f98e26 0x24be30c8c8907b6 0x1c37c8a2110d9)) (q (w 0x201c09b85e505de 0x1be638987a31296 0x14ac523471390d6 0x1c3c48c8ae09297) (w 0x20624d1c2b90662 0x29144ad4a21843a 0xd824adc4190066 0x228436a87770eea))))) (q (q (q (q (w 0xddc2868a590106 0x27ec2e98cf10bda 0x4dc05287850f26 0x35c11f4a478b76) (w 0x3c74f40d781c6 0x27ea071c5e51d62 0x16644bc4a4991b6 0x2124007886894ab)) (q (w 0x94453e8dcc94bb 0x3bec11e4a618c46 0x14b41c74a7d9176 0x2bc685438f874e) (w 0x124c6624af38876 0x1e9e2cc87a7160b 0x2bce3c28af30ba5 0x24ea583c4931a71))) (q (q (w 0x16ec5834b1784a2 0x33145658cc2960f 0x131439883409597 0x21a45368a068e63) (w 0x9c1288b25846e 0x2492596c83b0e26 0x7a439787f111e6 0x2d40698aab0cfa)) (q (w 0x124c66282b9155a 0x21542cd8b2d10be 0x166e41d8713004e 0xbbc3f88d510305) (w 0x1f640648c568307 0x166e3898a550b36 0x9c1288b2516bd 0x166c38985e51076)))) (q (q (q (w 0x164548492594aa 0x9044088c4105da 0x31426583d10306 0x341c43483f31886) (w 0x34342a0823709d6 0x24943ec826706de 0xbbc403859b07f6 0x295438980c90bca)) (q (w 0x269c17a418390da 0x188c2d742ed812a 0x7a445d886909d6 0x1efc0e087f1122a) (w 0x166e206802719ce 0x19f438d86d500d5 0x25406a8aa900d7 0x5e474381c10f7e))) (q (q (w 0xb0c16088190b36 0x1c4c0138185057e 0x224466f86408b37 0x1b4c24d854903e6) (w 0xbd411e8dad1176 0x20ec01384f70b76 0x12641cb8754847b 0x33744fd83410a8a)) (q (w 0x1bac2f685ef17aa 0x2ec490889111b6 0x330c36886d30daa 0x5e4013813705ea) (w 0x16ec5a6833109ee 0x20ec389859b047a 0x8f43d3885e847b 0x60c52a883b10aa)))))) (q (q (q (q (w 0xd0609b8b04847b 0x1c4a1cbc52d0b05 0x1f642cdc25b1b0a 0x4dc565423d847a) (w 0x28bc04a80ca8f4f 0x337c0e086bf0f7e 0x12340f48a7d0fe2 0xfcc62188bb016a)) (q (w 0x9c1fd833509ee 0x29457943f39076 0xfcc5c381c10f7e 0x89406482bf1032) (w 0x2a0a1f9c7130b76 0x21c0a587f10382 0xfcc52387bf1272 0x60c52a823d07f6))) (q (q (w 0x303c0458db287e7 0x28bc36a8a4b01a6 0x22ee01386bf1142 0x22ec02581c1170d) (w 0xafc16182c11032 0x217c26f80e10f4e 0xf7409b802707e6 0x1c4c11e83fb1076)) (q (w 0x6aa1f9c18314aa 0x21c05789070382 0x17ac68587f10f26 0x14fc24684cb1c9e) (w 0xcd427588691886 0x266c1b78541046e 0xfec1f987d904b6 0x179417785bb047a)))) (q (q (w 0x4dc1128a550192 0x3a020c1c7130306 0x369c51b41ab857e 0x21b211bc4890d42) (w 0x37cc0d241838306 0x5e4035423d9002 0x2546738aa901aa 0x2d040458cca80d7)) (w 0x303c5b5836f99be 0x1f9c8b1120e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742336049359281422377),(1,27179237380),(3,1144037463540572278),(5,76775054641742657115570229),(7,69826572361793),(13,6896712537354938709025739262558224),(14,1261048031395127301),(15,10957897465019622801446),(17,1008876143438897217),(18,628950013702551278179738648745),(21,5679728347055540577605591702347792),(26,75264524615074624495222936),(28,534850550051423522048869318800),(31,76169115852762120368693272),(32,15385147560757058314260),(33,17946403570428333224464582416668008473),(37,3434487644787692799188496409981411767282270233),(42,213858098855952),(48,2804112281281264459785),(52,940872212109508208661860032542),(53,38385793088207380723998728),(55,6862963450293881544745),(56,175934478442561),(57,12819243169),(61,12618104419006816624659),(63,549484238475796516),(65,1788098380413870109),(66,130869245464505973024653331),(73,1261030437598470149),(82,15975452360722832760861),(89,435807185773673309542933856309),(91,544997681681383465),(102,314474552489148515420305784840),(107,104464410419349),(108,55615273720268096669409353),(109,14093884494344268292155),(111,1121515616576381081),(112,38388006895667805224771613),(113,8855401042257598406721),(114,3088713),(115,851283146057941036),(117,545000430460280849),(119,238048629858345),(123,10478164997470417035284),(127,10404368998033204142101),(134,544759510679549847462653173900),(139,1139531665762648237),(140,387334858533429264),(146,851279296425296021),(151,12147957846),(155,974901),(157,117658549944471),(158,140754468429981),(159,314473344338429943851298136093),(160,117658147291287),(165,2398355981899217051668),(180,66800973817955370804969525),(183,1008911880453062808),(184,29319919505400516405796893),(185,4686035995256739479588),(191,66498742336049359281397801),(193,9298280519416515854401),(198,11806488226453558616105),(199,1441209609481429001),(200,10920972448372451778596),(205,1044931332428603528),(207,8892375579808234807432),(208,109953914445833),(210,1121466134123159617),(211,1062955626542637201),(213,779209055721234495),(215,13909408013969573388314),(217,1445706063625494548),(221,1135011571849723944),(224,12550774941),(225,1144037463540285464),(226,4612235504314728464413),(236,1139540462392418461),(237,1148557006153941176),(238,103367511432038389123637279),(242,1153060607123480749),(245,89464347776934416151093256),(253,1085497265119142045),(254,97318390276254),(256,132503030833310),(258,1144009423645032506),(273,8782597814798336405424479502843922),(281,4686022500405138407486),(283,72844791241308963501088925),(286,628948803485405515948141060148),(291,104465953972377),(303,139101174407337),(306,13422764137),(322,119859385426076),(356,2361467000100271407120),(359,106115691405456),(360,1139529467276009625),(368,72543444955360030007763003),(370,140200551866512),(371,66528372858928),(374,2398355981898612973593),(389,3137913),(406,1139514622123343916),(414,1135008823070654504),(416,38388006895679900658155573),(420,6490532023207253013954378537779216),(423,139104932552885),(424,545000433681702957),(428,534852968530387177594783252633),(429,1139514622123278364),(431,1585320401456996369),(432,4132561623150479638572),(436,1878068670753316884),(437,193520556818509),(439,1788098380413870105),(440,1531270608053706772),(446,126941195970631135958433804),(450,118761551626388),(452,13423386765),(454,3320549056651515281412),(455,72846082657519208192385181),(459,77380144830929271703077037),(464,139104127500400),(481,34155733455309678701781017),(482,12550643756),(483,1724940786200199241),(485,119990499832259561000443929),(493,9335174021313602289812),(498,6936876266711109498467907090382852),(503,1153061708514386064),(505,130870905739046944340516889),(515,572025877857476637),(527,76473745415936502026043420),(535,10404346509174138716187),(536,169328347611155),(544,50583239565331),(558,32040076413534074370097180),(559,55615273738279744453320745),(577,572019279445581869),(579,7121298997548036726937),(580,986392784616775837),(581,1693419988264558633),(583,1787958192144424978),(590,9335174025162698072217),(601,628950013665657792779689353389),(602,1008909131405066284),(605,9335169493518476738600),(606,37783433354953239219109968),(623,76168082591883118739103785),(631,572019281593294921),(649,102263105134657),(656,837739356189548609),(658,309517956481406796339882475536),(664,3136185199805159628821),(668,911158025053409143214804697118),(669,128453054356550356233445418),(670,12618117933655130808342),(672,1153058408234655928),(673,427414925790647360925518050267516010463250),(675,12618428695224028684373),(680,77380624486820779138613422),(682,9298239946887090839617),(683,92366560895049),(684,1135039056016220225),(685,12752167081),(686,1693419987928522793),(688,13577375657532561563721),(697,1148550411768570033),(700,940872212958121492495670321182),(702,4685981937218408112169),(707,141303955308640),(708,16644751479),(712,1909593320133902386),(717,9187442411944870346817),(725,37782843009601082367393808),(730,1117002666804584489),(732,9445854489603344892057),(738,1261054626854281238),(741,15054074455645969932308),(755,4686036010103099531329),(760,1720444884026638398),(761,1878047778421514265),(788,141303418986592),(790,4259921471595861698997429589132018390067822621),(794,198180376320032772),(795,213862125879372),(796,26373931012),(797,116558433525781),(798,26642366468),(799,220459195646028),(800,217706389553168),(801,27447672836),(802,224853215133712),(803,14094316844858177667134),(804,29319587364907654114918425),(805,3481897),(806,3514653),(807,3547417),(808,2398355981899552628777),(809,9335047913369357680668),(810,3252489),(812,3219725),(814,129662496644457852039274513),(815,563016480049291305),(816,1556503),(817,220455168622608),(818,7261394825205866711036779169038352),(819,9335119974268373172288),(820,990910679572783257),(821,572025880273657885),(822,1878051627853062164),(823,25692072022790019326615574),(825,3252503),(827,69827109068859),(830,3449113),(831,4612235504313117646870),(832,33851730937318615227285520),(833,3219739),(834,1139547610023633077),(836,427414925790639929054041969334664504246290),(837,3416349),(839,106114550341789),(840,3547421),(842,3252517),(844,207187575708991492),(845,15975637042393220816925),(846,596755109130428883659025391773),(848,918838790206218397),(849,2531625),(850,3547433),(851,118761685827679),(852,572025880273756245),(853,17114341557),(854,2531629),(855,3481901),(856,3547437),(857,1032479774832158901669961302020),(858,1544801750316892210),(860,4612231004563391750185),(861,111225344855152483302449200),(864,14021056788618216644628),(865,3383611),(867,1153058408301502617),(871,121510733250747),(877,545000433077723184),(878,139100905971740),(880,216061149134924),(881,1153060607928787117),(883,215510050996295),(885,3449161),(886,69827109068862),(887,3514697),(888,3911115109379162546180),(889,3285329),(890,9408924951217289167008),(891,64986884103286065670234272),(892,1121466134257213464),(893,224307486343244),(894,3481969),(895,1261054627659587589),(896,1153060607459033200),(897,1783634368037486621),(898,12549718044),(899,1697907642758242324),(900,3449173),(901,4612172453921891262489),(903,3383639),(905,69827041959960),(906,9445872508950931677341),(908,130306423758996),(909,218256615301124),(910,842272096901300268),(912,4612194975767178207273),(915,72845197015620544632070284),(916,1787966988774432805),(920,31435650401713008532832264),(921,3514721),(922,17114292378),(924,1860051524672880710),(925,3449191),(926,4612235510913945837630),(927,4685968447862351781961),(929,7121298999746791473305),(930,869297544030847129),(932,96725429056286153989496857),(934,16711491647),(935,38387564205351178317865007),(937,10957874945921974403120),(938,277331515939624789600301817893),(939,309519165997544755818641211408),(941,4612235522459287830578),(942,89464347903039054343880729),(943,77077913344507014825640081),(944,10478313637148706947092),(945,292763116058648581),(946,140754602672223),(949,84931724809882512264798270),(950,4464440857750923452452),(954,1441187619047579689),(955,1441214007528112169),(957,1932112966129008725),(958,3910916933401425625092),(963,1121528813467541688),(964,4686036006805034106925),(966,63473212956937401439810727507025707024),(967,1711436583582261277),(968,1860056472676532262),(970,544988886930464797),(972,58491711203691409113014501422020042756),(973,169330495365139),(974,1062952328544780461),(976,1697903792319922201),(978,72543814273084859612110960),(986,1445708813008805917),(999,1585320401322778641),(1011,117110941851805),(1012,16711589911),(1031,12616982586),(1032,828757450534666376),(1033,103362616369215),(1038,42540427871876572964642143464057012249),(1041,1153060605579976885),(1043,1585336894333091871),(1044,572019279445606459),(1049,136901815607444),(1057,1788098380413829124),(1062,136903627710633),(1075,545000430460313617),(1084,4464643542276626882582),(1086,1441214007528112173),(1087,16107118697),(1088,1589821251701350420),(1089,16980353181),(1090,1153061708514181295),(1091,9408960980014106779808),(1092,123706736386205),(1093,1153060607928787101),(1094,9297987774997389606956),(1095,106114751766686),(1096,3416373),(1097,3088693),(1098,563016481794523195),(1099,6247675420366789401528682844200980),(1100,209465086230632),(1101,4612235524110300315752),(1102,77380144857964064948953233),(1103,208915598770235),(1104,3449141),(1105,477431043624943620),(1106,12617949205),(1107,5755676914113438842905),(1108,3416405),(1109,2793793),(1110,140754468831445),(1111,16980353237),(1112,3547457),(1113,169328750534692),(1114,228702781161520),(1115,207182076741550084),(1116,703177749784870123635264880656),(1118,4464643552720510648361),(1119,25300574270),(1120,918838790138994845),(1121,1157565307067269232),(1122,12147957908),(1123,3383655),(1124,1148554810351853737),(1125,8191345281054069211292),(1126,140754200363189),(1127,828759099802067089),(1128,117110337872025),(1129,14295670937),(1130,77380144799411771899379857),(1131,1153058408100200601),(1132,140754200207513),(1133,3416445),(1134,3121473),(1135,37783101264013717529911337),(1136,55615273720268096199532607),(1137,25569009726),(1138,169328750534676),(1139,3514709),(1140,3121461),(1141,1711436586065551445),(1142,169882667630696),(1143,516119),(1144,1387137825644060713),(1145,1585335794821480477),(1146,12987070839973862875153),(1147,117110606307485),(1148,1445725305683034163),(1149,1860053724232826930),(1150,66528037314605),(1151,1711436586065502237),(1152,563000536660877337),(1153,2793753),(1154,3136275284443231715353),(1155,3547445),(1156,123709890855069),(1157,698226292818468232975050039314),(1158,25703227454),(1159,6896229731068210853805343832743945),(1160,1445792381730496520),(1161,1139540462392541341),(1163,3449209),(1164,12752191511),(1165,1507391),(1166,1585329197751640141),(1167,9445872508949925167261),(1168,3383679),(1169,1585320401457291293),(1171,38387896287284599256907817),(1172,37783433377478385121165360),(1173,27917819952),(1174,4612194984565418827805),(1175,9335174021313803755668),(1176,1121523864859771033),(1177,136903694819497),(1178,25569009712),(1179,1153060607123488925),(1181,14362804376),(1182,16711590036),(1183,3911115109377417396240),(1184,122610177507483),(1185,1085478023464296606),(1186,314473646569911886701293961296),(1187,139100973080634),(1188,140754200232117),(1189,9445872508951267221661),(1190,106113677860960),(1191,88520954478656),(1192,11585104751532957933594),(1193,25233924209),(1194,1540282755446382665),(1195,9335174025161087656089),(1196,118209849270335),(1197,8892344063957832900761),(1198,3088725),(1199,106115221594285),(1200,1080966726516867100),(1201,2629941),(1202,1531271707766587412),(1203,10478313637148706897932),(1204,207264452149328),(1205,1121523864054440089),(1206,1153060609002537133),(1207,14648101949943415414809),(1208,1121506820281933977),(1209,139101174431925),(1210,1693419988264230953),(1211,106114751733918),(1212,1121512863971590209),(1213,207266465194043),(1214,106114617516182),(1215,2580789),(1216,563016479579480093),(1217,1148557007496159389),(1218,1139547609419489464),(1219,828758550314819720),(1220,1139543211976908981),(1221,544971293200916500),(1222,140200686059670),(1223,1878069770600488980),(1224,12349350047),(1225,208915598639163),(1226,968391031631978653),(1227,2535581000597815163608723485827092),(1228,1148550412170936464),(1230,1121523864859910313),(1231,1121515067961417897),(1232,139101979648157),(1233,124828379808502177893785663),(1234,140754467790941),(1236,140200283406486),(1237,1148557009912398040),(1238,3136315816840481808389),(1239,106115422945430),(1240,1139547610493231288),(1241,1585335794821406800),(1242,140200686117008),(1243,842272089854803996),(1244,9150148077591487938664),(1245,1139510220050407487),(1246,1153060607593291933),(1247,1153060607123529885),(1248,136901815607465),(1249,1153060607593193629),(1250,1153058409979486409),(1251,156683964022804),(1252,37783101209959526079791129),(1253,1153060607593242781),(1254,14093884496543493054526),(1255,1153061707440644286),(1256,1148557008301646014),(1257,1148557009912299708),(1258,1261042532360593428),(1259,12617998511),(1260,25233924183),(1261,139100570427549),(1262,1121512863971156021),(1263,12617949353),(1264,572024231006445630),(1265,208915598639155),(1266,572023681048911931),(1267,1139543211976917165),(1268,139100368904340),(1269,314474552489409757186122522646),(1270,4612235510914080219156),(1271,206716306792489),(1272,1441214007528112145),(1273,1032479775865217114839263117316),(1274,11585127269531094761514),(1275,126035128889797010887450649),(1276,1153060609002840282),(1277,208915733127276),(1278,544997683829112905),(1279,14093884491595690729534),(1280,206716709838952),(1281,139104396091610),(1282,132504104607902),(1283,175929444278313),(1284,132503030800542),(1285,1013430327178879174),(1286,25233973369),(1287,1153060607593291957),(1288,1153058409979502793),(1289,4648863265240255807504),(1290,106115422945461),(1291,106115490078874),(1292,1387155418031357977),(1293,1139531116543770772),(1294,207261499015204),(1295,563017030878896176),(1296,12482682931),(1297,14429913241),(1298,1387141124380270633),(1299,2629913),(1300,136904298799273),(1301,12148088980),(1302,1080933733919842345),(1303,3514649),(1304,3088665),(1305,544992731194376212),(1306,119859250946199),(1308,89464347790447414392070149),(1309,544992733073653780),(1310,6789194545579070529687),(1311,206716307161161),(1312,25233924169),(1313,1072094460552151343683514736665),(1314,118210252054681),(1316,229256698241132),(1317,1261048030589820948),(1318,1153058408234418329),(1319,1153058408234492057),(1320,118210252177561),(1321,38388006841624609696325661),(1322,136903425777729),(1323,102263104741439),(1324,217710416576588),(1325,1585329197751697481),(1326,131955623452737),(1327,1157562001888378944),(1328,9372067518257919598711),(1329,1445724208050642973),(1330,1896116610339643400),(1331,140754603065407),(1332,66527433334832),(1333,140754200232089),(1334,1445756647602593800),(1335,122610177753243),(1336,5755821051843986473013),(1337,1153058408100274329),(1338,238710573137821704),(1339,215507366297616),(1340,544997684298653741),(1341,37783433377477285340905520),(1343,4612235508165166907412),(1344,37783433354950489835978772),(1346,1387155418031472665),(1347,208923115118717),(1348,9187564039926101377176),(1349,1531291499445788692),(1350,66526292484144),(1351,4612235524110300282972),(1353,1261054628464893960),(1354,9445818439364976771232),(1355,1139541012483276844),(1356,544992733878919209),(1357,9445872500153832145069),(1358,66528372858942),(1359,563017031751663720),(1360,99135754568056224639950865),(1361,1139547611097137321),(1362,990910129817329812),(1363,1139543210634739869),(1364,238718269719216136),(1366,136901949825174),(1367,218256145448999),(1368,628949711471096375071395545272),(1369,382835108740276232),(1370,238718269987692552),(1371,1711436585864273949),(1372,1711436584387567645),(1373,66524010487827),(1374,3394583760614417907732),(1375,3088753),(1376,26105495556),(1377,66497856833785376866992273),(1378,206716307046487),(1379,14093884498194169839678),(1380,1139547610023657653),(1382,131949784834093),(1383,563016480049242132),(1384,66526023950356),(1385,563017031751745628),(1386,69827377963100),(1387,175930383802427),(1388,1153060607526142109),(1389,9445818439364976746656),(1390,62870636635070971071570060),(1391,89464679944432381115793433),(1392,12618104419007823659030),(1393,1531289300422533140),(1394,1693423287000768553),(1395,1878069770264944708),(1396,1697925785170124868),(1397,563016481794523228),(1398,66524816064565),(1399,17114325136),(1400,140754602934416),(1402,1148536666665304160),(1403,92362533871653),(1404,12953575568),(1405,15906611418),(1406,77380144830936419401334960),(1407,136901345779869),(1408,12550865071),(1409,1531274456680013844),(1411,572025878663061533),(1412,995415926924345531),(1413,208915733127260),(1414,209460522156052),(1415,1261030437329993745),(1416,17114300603),(1417,106115624067225),(1418,102815948316816),(1419,136903560437912),(1420,1387155418434150425),(1421,136897721180225),(1422,9445872508950931800237),(1423,12752068761),(1424,66524010659860),(1425,14429962393),(1427,36876591299175193877299220),(1428,1148550411231879358),(1429,1148548761964437694),(1431,115457101795695841719967806),(1432,1153061707172241598),(1433,36574359943368872475140116),(1434,106115624018070),(1435,1153061707440677054),(1436,139100771754047),(1437,572025880273846364),(1438,131949516365865),(1439,1139543211641413805),(1440,1787958191875989522),(1441,104465752727702),(1442,1720444884832100414),(1444,572019279445581872),(1447,572019279445581865),(1448,1837526928593756245),(1449,7708078258234087215087476103553065),(1450,16711647413),(1451,136904768684213),(1453,14093884482798926413883),(1454,12544222866021097381913),(1455,9372067508911399936200),(1456,140754602934335),(1457,35666780058375667285409812),(1458,11843246591220134420505),(1460,292766414929264660),(1461,1783495275789672464),(1463,14093884482798926438459),(1464,33853834064321745101848592),(1465,71333744629234673265148061),(1467,292763115857453076),(1470,571992890763812884),(1471,342313158729416708),(1472,136903762042976),(1473,9445602263833815392416),(1474,9335119958324179501084),(1475,94561557094437),(1476,9445854468161995645088),(1477,3209940648153760006148),(1479,140754200363201),(1480,1134976931596001365),(1481,12953551029),(1482,408356786708674301568382375699105685045252),(1484,6346436628220253446184),(1485,1531277205727518740),(1486,153941761531924),(1488,1720497661725851761),(1489,3023157),(1490,77380144655278989489995934),(1491,1720480069539733563),(1492,136902151151789),(1493,10330559527380601511961),(1494,66498742336053757865033852),(1495,4685909891719199440955),(1496,572010484829003835),(1497,9445872482560236691616),(1499,140202699579596),(1500,3088737),(1502,545000433681702953),(1503,15237560108915519537171),(1505,14093884494345543311407),(1507,14093884494344469569567),(1508,387326062171930628),(1509,111225861386506744799698985),(1510,71282711373523995596903145915006730244),(1514,1720444884831707183),(1515,13909394535608566325298),(1516,18858123326),(1517,1441187618846269481),(1519,15975173134247400906777),(1520,175926223003679),(1521,66528037314601),(1523,1585335794821480533),(1525,9445602264933595349041),(1527,21476343873),(1528,97927160789839320686567428),(1529,1157565308946219104),(1530,169882935853115),(1535,4612100396326310027289),(1536,1022615853110550402862202535958),(1537,1387207646981349401),(1538,56494339996465087726966928866201993232),(1539,141303418437728),(1540,141295700803680),(1541,8264992624863697272860),(1542,8855288435223476666396),(1543,175926222856209),(1547,1441221704109383721),(1548,4612235516959112183844),(1549,175926222889001),(1550,4888538611627161948410177064009781),(1551,14093884496544365551703),(1552,123153691680853),(1553,3136153674607835127824),(1554,2892057),(1555,38388006967750141965828144),(1556,563009333223759920),(1558,1387141124380139545),(1559,990910679573168328),(1560,140754200232129),(1561,129665264115436073886359572),(1562,47189460020233977692099515090383011844),(1564,102816686710957),(1566,3136315816840481939461),(1567,1148554809278390456),(1569,1121518367436087494),(1570,3136239260595223175193),(1571,176480005865580),(1572,279807093712985193746897813552),(1573,9445872497405791477960),(1574,1148557009912266936),(1575,1139547610023633084),(1576,17114292374),(1577,1153061708447359191),(1578,35667370430753820887367750),(1579,117659892261016),(1580,140754468643004),(1582,4612068869477637496854),(1583,93393688858179925933588505),(1584,1878047777414856729),(1585,175929444278317),(1589,35666780080896418228256788),(1591,139104932790465),(1592,1261112361616613396),(1593,140754468438109),(1594,1153058408100339905),(1595,4169401061504159588393),(1598,1153060607526346940),(1599,292768064196722708),(1600,1153058409979388057),(1601,10330505473189956788249),(1602,1153060609002479789),(1603,14093884494345342271579),(1604,1139531116745236628),(1607,4686026979260921790480),(1608,118761551593565),(1611,175929444278289),(1612,14093884496544566878295),(1614,436900846270685246),(1616,1585329197751713865),(1617,9445872500154570547400),(1618,77380439803183069062865053),(1619,1148554808674230453),(1622,16711590038),(1624,77682892871232035357130921),(1626,175934343733313),(1627,12101573066945483841544),(1629,1121514518205628585),(1630,15237582629114894729310),(1631,1135028610454421532),(1635,563017030140936284),(1636,141303955193920),(1637,1788098380413870100),(1639,208915598811243),(1640,572025878663061589),(1641,1121513418694000809),(1643,16711663797),(1644,9445881520547897548984),(1645,963874786211250328),(1646,93089243672380336876158980),(1647,1788098380413829145),(1649,1148557009375428796),(1650,140754200436905),(1651,238710573406298120),(1653,1148554808472903833),(1654,14610384314612012785740),(1655,14611532742964030554209),(1656,208915598630941),(1657,208915598680155),(1658,1148554810352271544),(1659,1117024660258422889),(1660,210562987049052),(1662,314473645795045033567978700808),(1663,15237582626913455136821),(1665,1148554810351878313),(1666,14757962764753532796958),(1668,208915598762029),(1669,1121517267924459668),(1671,1697921938087542854),(1672,206716307161129),(1673,25233924137),(1674,1585320401456734217),(1675,626470506403655686489848053916),(1679,14611406626779287773233),(1680,7969754636151153696904),(1681,38083487868849825916370953),(1682,176479736864788),(1684,572025880273846376),(1685,4612231007312170688537),(1686,1148557008100139198),(1687,119309360898197),(1688,544992733073653796),(1689,117110136479901),(1690,114860497212369227316109332),(1691,1711437685778554909),(1693,12544348967910376710164),(1694,1711436585864274005),(1699,115457101795695840645857311),(1700,140203907358895),(1701,1148557009912398008),(1702,9445602263834016809136),(1704,105564659916849),(1705,7896071249241727221809),(1707,9482747982143776850032),(1708,17114292408),(1709,1139515171880214682),(1711,4612235504316674449433),(1713,9187433411344698343468),(1714,12483272827),(1715,12953542840),(1716,1711437685778685997),(1717,963874786211225752),(1718,1148535565274251415),(1719,14020376775865171681388),(1720,37783433354947741056475161),(1721,140754603065531),(1722,14093884498194169970782),(1723,1507487),(1728,9335016377732713349272),(1729,12987079847173117632585),(1731,563003285439946777),(1732,963840146829746249),(1734,1153060607593242805),(1737,9445854494552153850025),(1738,4649007383177916170256),(1739,1144036915731415198),(1740,1139547611097170093),(1741,139104126631980),(1742,12953542825),(1743,1860047126223577158),(1744,1153060608667246805),(1745,999920078253678749),(1746,3579060210200035606557),(1749,4612235505416387403796),(1752,1711436585461620813),(1753,3173047162755119988752),(1756,14093884496544902397999),(1759,1121517267924459541),(1760,1531274456545304595),(1762,1788098380413829149),(1764,1878069770264682516),(1766,17047404663),(1768,208915598860396),(1769,9482639858369324580908),(1770,140754468577468),(1771,1148557009912176828),(1772,2398315446753187569689),(1774,131954817966121),(1776,16107503721),(1777,1139531666635063469),(1780,16711688379),(1781,16711663785),(1784,8855446054062535483441),(1785,139652339499127),(1786,8855247895676850700337),(1787,136902151209141),(1788,680110071165952020),(1791,90673421260580225223573545),(1792,262470491963639807555798409246),(1793,9445854468162129985712),(1794,136905372795073),(1795,28253823094),(1796,9445602263834016809120),(1797,106115020071065),(1798,1153060608667033787),(1799,572025880273756189),(1801,14611262528082074394669),(1803,139100973129909),(1804,32039854998554295396581406),(1805,9445872506202488266909),(1806,21542936694),(1808,11806762986712758329385),(1809,12617949337),(1810,1387137825308483604),(1814,1121514519010189333),(1815,1153058407294967961),(1816,4169401060404647960624),(1818,139100973129885),(1822,16980123835),(1823,544992733476331540),(1824,1711436586065731629),(1825,12953551035),(1826,1711436585461456925),(1827,1711436585461579853),(1828,309519165997576290363156865054),(1829,21476401217),(1830,12618104422856248672329),(1832,589438353893290395652807965889937373880370),(1833,3914933431841384533235083862605877),(1834,12953567401),(1835,1585329197751697425),(1837,139100369035433),(1839,1139547610023649464),(1840,623997043549228555283837689877),(1842,74960485221614209822032022),(1843,139103322218700),(1844,1842001386330562564),(1845,136903493492905),(1847,34155290643368921002254361),(1848,1153060607123480733),(1849,235855377801236),(1850,1261054628464893974),(1852,940872212958121492494395097104),(1856,11611119674),(1858,169878909075504),(1859,94569274712101),(1860,140199075192976),(1861,136903762026592),(1863,9445872496856035664072),(1865,1157565308677783648),(1866,1139528917520195737),(1867,1144052858179518583),(1868,1144037465016688736),(1869,141304358969440),(1870,139654889177207),(1872,762590106737028744436668039172),(1873,12102005421855090442248),(1874,1153058408301600921),(1875,106114550341785),(1878,14429790361),(1879,1144031966519025736),(1894,1139547611097530552),(1902,1135009920971669548),(1913,175930383802399),(1920,12544222867120810532893),(1921,4612231018859996028987),(1937,628950013665657792779689238685),(1941,66524815925289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150a265c1370015 0x264c099842d0116 0x9ec56388e513f6 0x1b0c490889111b6) (w 0x4dc2dd86d10da6 0x2df22a1c21d057e 0x143427047a7812a 0xdbc2a28cee9177)) (q (w 0x248444888db0bda 0x150a48ac6d10da6 0x88c47d45438f4e 0x1e9e448836e8447) (w 0x29fa0c1c18310d5 0x1bea1dbc443076e 0x1172492c5230a36 0x27ec5858d0906ee))) (q (q (w 0x17cc19086b29273 0x18644454321813a 0x9c035800b0f72 0x179417787d31002) (w 0x103465147b9834a 0x1efa4d3c6191337 0x2bdc3ec802719ce 0xae44dd8e35100e)) (q (w 0x38d46ec87b6946f 0x1f443ff81e9170e 0x6a44dd82b9146e 0xa040a082488f6f) (w 0x291e064832d146f 0x1ee62f28df30f71 0x1aa53ec9a70f79 0x1864371406b804e)))) (q (q (q (w 0x29f2371c7d70f92 0x1eea371c6e300d6 0x107a53ec7d500d6 0x1f640358c7706b6) (w 0x38d43718a7d0926 0x1edc41d8a470f72 0x1f5a035c2b91376 0x2774403441f9336)) (q (w 0x1ede196827e8dc7 0x1b543df867d1905 0x186465147b985f6 0x1ee60fa87b89337) (w 0x266e1fd899b16bd 0x1ac4dd86e30bca 0x96c72f406b8e9a 0x9612d80248e9b))) (q (q (w 0x2062523c09516ed 0x60c38982bf00d6 0x29f66f9897880d7 0x1f6253fc5e5069e) (w 0x2a0e14d88070f72 0x1ee44018d831009 0x7d417c86d90e66 0x7d4624885e8f73)) (q (w 0x1ee423f85e30a2a 0x162c1f247b98aae 0x248445889cd13e2 0x7439587370e1e) (w 0xe6c3b58ca10e9e 0x1f2c3ea87d70926 0x37cc2ab8a830f72 0x269c41d88690bca))))) (q (q (q (q (w 0x1efa1f2ca7f069e 0x316414c8b8705da 0x31fa176c617027a 0x124c04a82f511f2) (w 0xbb43ea841f0f5a 0xf9430b813d100e 0x25e2176ca7f069e 0x29844bc434f81c6)) (q (w 0x212a1a7c5e5069e 0x20d2071c0e3034a 0xf962f28eaf034a 0x211c01387e919f9) (w 0x37340d287d3108a 0x211a2abc5c70bca 0x155a3a7ce99034a 0xeca1a7c3e5069e))) (q (q (w 0x134c1ed837f00ea 0x354246808709ae 0x1b54490867d0bde 0x103430c82f90da2) (w 0xe9c194437f88e2 0x123404384d307b6 0x248433e85ef01aa 0x103430c86d10daa)) (q (w 0xaac58e43db88e2 0x155e342834e87cb 0x37c23b5ca6d05f1 0xbe2170c1f505c2) (w 0x155c01382e11222 0x124c1e38b6e85c3 0xb843ea87db0fae 0xf3c41942e18aae)))) (q (q (q (w 0x9442d982ab07ca 0x2ec43f643c78c2e 0x1dac0f483c70fde 0xb843ec802704a2) (w 0x20e2170c34f0aae 0xb8441b86851762 0x179453e42e1869e 0x171c0fa837e869f)) (q (w 0x37cc013834f10d2 0x24ba1a7c5e505c2 0xdfe2068b7d010e 0x6941a787cb0fa6) (w 0xd3e2f282e11be6 0x24841e3cb6f10bd 0xf3e42a818d0da2 0x1f5c1cd84931939))) (q (q (w 0xd3c43483cf0faa 0x171c1ed82f4869f 0xb846f981a51092 0xf3e013834f0bca) (w 0xf6e2f2800b1001 0x1b4449083c710a9 0x107a1e3c3cf15ae 0x1f5a1e7c6170972)) (q (w 0x1f543e983cf175e 0x37cc0d2834f078e 0x206441d85e505c2 0x1ac0c1871305da) (w 0x215c5d8886080d7 0x17944cd8a5c85c3 0x2122176c06b0306 0x10042cc81a51946)))))) (q (q (q (q (q (w 0x60c176861700d6 0x29541288540869f 0x60c176861700d6 0x200409b83da85db) (w 0x2d7c17686e2878f 0x1ae03585e5069e 0x1d3401242ed8b36 0x17940358a5505da)) (q (w 0x178a012c86b0306 0x114452c406b870e 0x1eba0c1c38d0c7a 0x1f8a176c2930522) (w 0xbb617687b1052e 0xd3e3c382671511 0x21b43ec825108bd 0xd3c43480251452))) (q (q (w 0x1fc438980c9004a 0xaa43df43878522 0xe1c28943cf8fe2 0x324012834f10d2) (w 0x2d221a7c8070e26 0x2b221c3cb4f1732 0x201c012834f082e 0x22c41f98776869f)) (q (w 0x1b4c3d38a5887b7 0xf966678a0719e2 0x1fc41f282970f7d 0x1e144fd8d690a3a) (w 0x632200c7d907b6 0x100440c87d90a86 0x21a41a7886d0e26 0x9438980c91512)))) (q (q (q (w 0xd3a0c6c0251452 0x7d4453440193ba 0xa6c40e8e87081b 0xdfc40c441f8532) (w 0x1864389834f083e 0x945148401031a 0x3245448868831b 0x28a40c680250e26)) (q (w 0x179c74c418d804a 0x63442485e5034a 0x213c74b81a4869f 0x94202834f0bca) (w 0x20342f381a486ff 0x2d5a200c801100a 0xbbc317850106fe 0x63420080250bca))) (q (q (w 0x107c1bf8948883f 0xbbc265818d0802 0x2d5a1bfc18d0bca 0x18bc280837f0822) (w 0x942f2818d05de 0x10444a4441f900e 0x107c403837f004a 0x117e4b18c1a883f)) (q (w 0xa5c74387f10096 0x3845d883411032 0x217c09b885509be 0x2c32025c7d90e26) (w 0x2dda070cd37012a 0x2c2c3f8843b1b7e 0xfcc40c8785052e 0xbd21a0c713057e))))) (q (q (q (q (w 0x4dc26f8341122a 0x217c3ec87130b76 0x6341bf841f0096 0x2d5c200404b90da) (w 0x6921a0c1a5026e 0xdfe2f2884f1d3a 0x10144cf8341078d 0x141c0c682ef069e)) (q (w 0x141c4ce80250096 0xdfa1a0c0250096 0x12c2838341133a 0x2c6c3e9404b804a) (w 0xd3e2f2874e8683 0x22a40d2809715c5 0x1b4c42287bb0876 0x5bc17a8bb10002))) (q (q (w 0xa5415689bb1032 0x32402585cd05de 0x60c6834f0e26 0x37cc00585e50479) (w 0x4005c5e505de 0xb82000c18d0682 0x2d5c40c8501070e 0x12c0c682950556)) (q (w 0x8f601280010822 0x201a170c18d10bd 0x291c3e0423d847a 0xa6c743840d0fe6) (w 0x2ec442a43418532 0x1f6438983411032 0xb84025850106ff 0xdfa1c3c23d004a)))) (q (q (q (w 0x8f41c385af0c2e 0x4208804b05c2 0x14844224001804a 0xd3c005800f052a) (w 0x96c766841101c6 0x141c025818d1266 0x1f6a000c0250002 0x140451687c90906)) (q (w 0x94000840516ae 0x12c14a88190556 0x8f630b89c481c7 0x1c4c40383410fb1) (w 0xafc414886885c3 0xf1c11e82e11032 0x38c177818d1636 0x101449980250096))) (q (q (w 0x2d54000c0250002 0x38e1288ab08097 0x147424c83e508b9 0x309c2f58ccf1616) (w 0xf6c29f87850f26 0x215443485bb03ea 0x6944038de10fb2 0x12e42f2804b1be6)) (q (w 0x9438980c91512 0x10a40d58ac6831b 0x1fc41f2845d0f7e 0x333c5858d690a3a) (w 0xf6c3c2879313f6 0x21b20d2c4b90e26 0x2ddc3f8418d831a 0x10ec1ea80870382))))))) (q (q (q (q (q (q (w 0x2ec42498819198e 0x201c42f885509be 0x940c6800b0822 0x21b43ec804b0b76) (w 0x63602586e28017 0x1f6409b81a510d1 0x2a241df804b100e 0x9438980c9031a)) (q (w 0x179417780e2831b 0x634012800b080a 0x69658d83c681c7 0x137c40341ab85de) (w 0x1f640c680e310be 0xafc350881885c3 0x944ca80010572 0x33bc2a285ec8683))) (q (q (w 0x236c403836f026e 0x1b4436989211122 0x1c4c1a0885f05ea 0x6ac17087d90b76) (w 0x21b4071800b031a 0x38e19383648017 0x2c0008c4f14a9 0x6ae30b8a10831b)) (q (w 0x634177804b0349 0xafc51b8818834b 0xb8638980c90572 0x1b4449089ff10a9) (w 0x217c43481f505f2 0x1f6c48689fe864f 0xb8419387d70faa 0x2c0d2823d0002)))) (q (q (q (w 0xa120c6c18d004a 0x14ca11ec0af1912 0x11fc4ca85e30382 0x15f4434423d847a) (w 0x204c025823d1032 0x69420880010192 0x94005818d0356 0x20a440c404b8e26)) (q (w 0x1c4c0648813047a 0x12c3ed8b55004a 0x2c0d584110002 0x60d2818d004a) (w 0x94000884d0b36 0x544b2400190d6 0x2c241b2400b9432 0x7d40f884ba804b))) (q (q (w 0x6360578c888097 0x1eea0d2c24f14a1 0x23020d5c8150526 0x93c01f423d8d3a) (w 0x2152170c7a3007f 0x1f6412c8a4511c2 0x236c3d182b916a6 0x2b5422a84430ed2)) (q (w 0x164c2d28773120e 0xb84403823d0fe2 0x20642aa866b0f7e 0x164c41d886d1092) (w 0x8f600082bf0572 0x1b6a0cfc033033d 0x7a427a80010b26 0xf14170c7d90002))))) (q (q (q (q (w 0xfc4038a530f7e 0x20642aa895b0fb2 0x8f43d1886d1092 0x415f82b90b26) (w 0x1c011879e807f 0x42c985e505de 0xc9e56a886c847b 0x411e803f0876)) (q (w 0xd0656883c8807f 0x96452289a310a9 0x1d9c15c80a50fb2 0x42c985a50ee6) (w 0x12241d08e1a869f 0x344a1bfc61d0536 0x1f641c3c0a50ee6 0x1efc1a7883b12b6))) (q (q (w 0x3c434880706fe 0xfc3d189470002 0x206411e82b9057e 0x2c8201fc849057e) (w 0xd3e050823d843a 0x2a721e3cedd0f89 0xfe0008593007e 0xd6c54d8e670bc1)) (q (w 0x1f244a587ac8793 0x14140cf43db8c3a 0x28c0bd822e833f 0x2c9a1f9c63d07cb) (w 0x14ac1e44401843a 0x187438a43c98c3a 0x107e1268942881b 0x1e2241c9df0fbd)))) (q (q (q (w 0x47411d40318062 0x103623c840c823b 0x12223cc9e71035 0x1964089811506f2) (w 0xb0c6ad8a7701ea 0x25c17a86ff0572 0x1f6c3e08c0f182e 0x3c0d489e70382)) (q (w 0x1a4432788b10046 0x42c985a50ee6 0x38843ed44bb852a 0x12ec4c482950fe6) (w 0x1dcc4588023001e 0x12ee00085930b4a 0x279c007869b1011 0x164c2d287730046))) (q (q (w 0x137e14c84bb0002 0x137c3df840d10d1 0x42c98023001e 0x62c50c87e2881b) (w 0x22c417d890703d2 0x1dcc327809701aa 0x137e00085930b4a 0x1dcc26f869b0f95)) (q (w 0x12ec00085930b4a 0x5d450c44df881a 0x144e40487f30fb6 0x137c4458a430f61) (w 0x12ec20685130c3a 0x3c2d28773120e 0xbd400085930046 0x164c2d287731162)))))) (q (q (q (q (q (w 0x2bdc50c45218002 0x14843e583db0a87 0x12ec20684df0a26 0x1dcc4838023001e) (w 0xf6e00085930b4a 0x10361558ad708f1 0x2b5c17d806f0f99 0x1fec52187cc80df)) (q (w 0x1dcc4588ad705ea 0x103400085930b4a 0x8c00783db00de 0x164c2d287731162) (w 0x2ce417a406f8002 0x164c2d287731162 0x18c34043db8002 0xbec06a82c30582))) (q (q (w 0x22c4007809705ea 0x164c2d287730c9e 0xf244b0440d8002 0x8c00781a9081a) (w 0x1bc0c280010b26 0x6c450c88068793 0x2c0a0d8c0970226 0x29dc08c86831216)) (q (w 0xb0403181b10102 0xbd417d80d50586 0x22c404b85c5081a 0x1dcc348864f120e) (w 0x164c2d287691152 0x9d403781850002 0x25bc709406f87b6 0x22c400788090fe6)))) (q (q (q (w 0x164c2d28773120e 0xdfc3df41b18002 0x8c00782b90362 0xf241ed80010b26) (w 0x784320402380de 0x22c401182f480df 0x42c985a50ee6 0x16943b988b1196a)) (q (w 0x402011c0010b26 0x12422281130102 0x195c3318687186a 0x10bc08a404980aa) (w 0x122040c45706e2 0x2042e28c1b0dfe 0x35403186630d0e 0xb0c32782c105f6))) (q (q (w 0x22a404b88b105ea 0x16943b986910ed2 0x8fa024c0010b26 0x2d415c8049067a) (w 0x22c433585c505ea 0x164c2d287730c9e 0x1fda024c0230002 0x89417687c5046e)) (q (w 0x3c00d86808103 0x18c45482c10586 0x22c417d864f01aa 0x164c2d287690ee6) (w 0x164c111401b8002 0x89413a82c30002 0xb0c3b3800f0d02 0xf042dd808d0582))))) (q (q (q (q (w 0x77c00d808115aa 0xae43b988b105f6 0x8c2aa82750092 0x3e00085930b4a) (w 0x303c3d68b150f91 0x9d4024800f00be 0x164c2d287731162 0x14944fd400f8002)) (q (w 0x306c0f787df15aa 0x236c3b988b105f6 0x42c985a50ed2 0x3c16082c30046) (w 0x1fc4106879c801f 0x236c1e389fb0a2a 0x8c00785550ed2 0x12400085930b4a))) (q (q (w 0x380417d404984ea 0x2b5422184551a12 0x1da446d87731162 0x164c2d282c10586) (w 0x6140dd80490002 0x3e15c8023001e 0x3c00d809d136d 0x1263948a188037)) (q (w 0x1dcc458806905f5 0x164c2d2876911b6 0x456a84550886 0x2a4a00dc2c30036) (w 0x5466e82fb00c6 0x203404e8a190682 0x1dcc32789071162 0x169401187691152)))) (q (q (q (w 0x6c011c0010b26 0x19ac16182c1001e 0xb0c160800f0046 0x1dcc45882f50002) (w 0x295c00085930b4a 0x16943b988b105ea 0x23aa007c0010b26 0x1154723401b8b7e)) (q (w 0x16f41b9863e8047 0x6c2e985d715ce 0x18344e7408191b6 0x2c3c5138c0e8203) (w 0x263c3968be68227 0x35403186628363 0xb2c36680810cf6 0x31720ddc459012e))) (q (q (w 0x30d2106c67f0b16 0x46c031800506f6 0x1c34327869101aa 0x25c47f85d71516) (w 0xdd461a422388b2 0x46c1e68063000a 0x193c348870901aa 0x25c11187850efe)) (q (w 0x2a2c47f400588b2 0xbec36988a911b6 0x116404b80050447 0x1fb46e989ce800b) (w 0x165c43c42378fde 0xdee149827e86eb 0x175a1bfc2b90f7e 0x36545f343c78a46)))))))) (q (q (q (q (q (q (q (w 0x21621e4c7830e66 0x6ea1e6c8631656 0x3c0e5820d026a 0x25c111837f04ea) (w 0x11a0ddc37f08b2 0x11e0db81b5001a 0x16920dac455078d 0xa4c3df41b78b2a)) (q (w 0xdfe27f875c8447 0xa1e14384371281 0x37442d243c78bfa 0x4321edc8db122e) (w 0xd94086c477009e 0xc65048030881b 0x2522217c70f12a9 0x111655685fd07d6))) (q (q (w 0x11e615c8cd710d5 0xbea25dc0c9018d 0x266226fc0230af2 0x18442fe85fb0956) (w 0x144e0dd881889ff 0x1b4c39687cf05f5 0x284c16586cd0102 0x34f2290c44b001e)) (q (w 0xbec17386d311b6 0x34f4703872e8a4b 0x14c09c83c917ce 0x3c29281cb0a42) (w 0x5fc034868080a7 0x1efa1e4c05f0aa6 0x6c1df83c902c2 0x174c21d845505f6)))) (q (q (q (w 0x1da445888db0f1e 0x273c2c485a50ee6 0x167c064861109fe 0x7e43ab43c98b82) (w 0x174c2e8845510d2 0x16943b488db0036 0x14861e485c10b2a 0xf24290887f14d1)) (q (w 0x236c61085d28793 0xf242e081b70ed2 0xae428982bb057a 0x21ba0ddc4790376) (w 0x6ee0dd8479801e 0x144e444847711a9 0x160a290c251187d 0x265a292ca090a06))) (q (q (w 0x240422a809d03f2 0x155e09a8b628aab 0x15f64058d8710c5 0x153a2cdc1bb100d) (w 0x7c417685e793ae 0x72c0f880051012 0x3142002c1bb1012 0x4e41ba4617816a)) (q (w 0x18446724657826a 0x18444e788548cb3 0x10940188e648cff 0x22241d3804f0ebe) (w 0xd9425d87c309fe 0x2cdc1df82ef0192 0x15342fe84ab139e 0x1ada25dc6110bf6))))) (q (q (q (q (w 0xe3c7438a19085e 0x17f424683bf0656 0xcdc0648659006a 0x116425d8611139e) (w 0x6ec2cd89010876 0x196401a883b0572 0x18444e783370192 0x240421d84590976)) (q (w 0x1efc15c81bb0b36 0x19fc480845906ca 0x166c15c8611166e 0x2e741fa403590d2) (w 0xcd44fb867b013a 0xcae253859b0672 0xf2c450877f0af1 0x284c2e08b1916d2))) (q (q (w 0xe3e04e800f0c82 0x2c54365896f0fe9 0x1b4c40c82cb1122 0xe3c0fc82fb16d2) (w 0xf2e1b3809d001e 0x2064217c1f916d1 0xf2c0858735071e 0xd8c01a859b013a)) (q (w 0x48426a438f86ce 0x9fc39a810b0246 0x16c1c782bd1032 0xe942a781c700b2) (w 0xd42a982b906c6 0x1b543bf84de8217 0x13a455786ca8247 0x228439d8b190596)))) (q (q (q (w 0xe3e09b800f0246 0x13541a5834d0335 0x41421a816d056e 0xaf440c827f0e6a) (w 0x16402d832f071e 0x153c2138a0b038e 0xae417780c906ca 0x154c2cd81bb0b9a)) (q (w 0xffc08581850a6e 0x129c01a832b107e 0xae425c83cd10b2 0x324139891a8217) (w 0x42e08582ef0376 0xae4085810110a9 0x48c4508b188217 0x155a091c00f1426))) (q (q (w 0x1554091419b8272 0xed40cd89010886 0x153a091c137013a 0x17ec09181c70aa6) (w 0xd4085886b0c1a 0x5f201ac59b0572 0x74c0e5832106fe 0x1a5c36f82cb0646)) (q (w 0x18e40018ac10d92 0x28644ea8341002a 0x241c32786a51152 0x87c22a87730ed2) (w 0x2c8456785a5043a 0x27409b800f006a 0x170420040038b36 0xc0298804806b)))))) (q (q (q (q (q (w 0x165478140538376 0x6ec001880500a6 0x1dc4246877a8217 0x42c40541238bfa) (w 0x624271410b8376 0x4d43e584eb01a6 0x145450985250b06 0x34f42eb81df0396)) (q (w 0x112c0dd800f05f6 0x193c458872b118e 0x2f9c39688db0e6e 0x17f42468003100a) (w 0x182c2fd805f0a6e 0x6261d481bb0572 0xd940c485c1198d 0xfbc24684ad095e))) (q (q (w 0x112c15c860b0bfa 0x6260dd8003100a 0x22c43d88c630e39 0x2f9c0d88737012e) (w 0x20400d8d048363 0x1417d86d311b6 0x6c424681390c02 0x201422582b9001e)) (q (w 0x200c08581890f4a 0x6ec0648003077e 0xac06740059032 0x347c52d8db30caa) (w 0x1ccc17d8c971b82 0x1e0c458864f0e12 0x237c2e987850efe 0x142e082bb057a)))) (q (q (q (w 0x32408581890f4a 0x20142258803077e 0x1e92002c1bb0006 0x1acc4f987ef03f6) (w 0xd042e880150a2a 0x241c45488db1432 0x1dcc3b488170f7a 0x163410e845508b2)) (q (w 0x3245908acf0b4a 0x361c04e8137077e 0xea410983968057 0x6264ea8a128103) (w 0x140d8cd8710bd 0x7c44e440058006 0x11643de8819096a 0x71e0018d871202))) (q (q (w 0x151a0e9c09d16ed 0x2f9c395859d0e1e 0x202c30585fd091a 0x201400282b900a6) (w 0x2762029c1bb0006 0xbbc40586330246 0x30a2091c8050b9a 0xa0417681f10a3e)) (q (w 0x90c05a8141041a 0x1bc20fdc0c904b6 0x263c573801b0136 0x1b4c28e851711b6) (w 0x1f2c17d8c290786 0x202422581fb1bea 0xae43fd80530246 0xc402800507ba))))) (q (q (q (q (w 0x23d445b40538376 0x1ccc085860b1012 0x26c24687830bfa 0x27b466385d3011a) (w 0x14c2e082bb057a 0x6ec15c88050896 0x12c2029c0050006 0x2c5414b80570912)) (q (w 0x11643de81d30fde 0x37ac3eb85fd1202 0x6ec015857d102e 0x361c15c800507ba) (w 0x15f4749800300a6 0x14c6c381bb0056 0xd402981c70006 0xed40298137013a))) (q (q (w 0x2745904003800a 0x3c001886e800b 0x37547338ce28007 0x200c42b8815052a) (w 0xd646189cf10b6 0x14e2fe8dd5176d 0x23625688830909 0xa546718dd50049)) (q (w 0x216c40188150c0a 0x177c6ea808c804b 0x23630282950bfa 0x21b2085c91f06c9) (w 0xefc04681238006 0x193c0c4408d8572 0x169417387730396 0x18141f7805f0b2a)))) (q (q (q (w 0xc046880d1016 0xdec3e2408d801e 0x122408541899c2e 0x20343d886050536) (w 0xae404680970312 0x1114403408d8006 0x9440c808d0c16 0x2a62012c0030572)) (q (w 0x1f6c4d087f319ee 0x63c2d4408d90e2 0x19f448b86d301aa 0x452085c68d0d16) (w 0x385c40d4189889a 0xd401288731012 0x216a012c2b90006 0x23f407340359c2e))) (q (q (w 0x273c303887704fe 0xc15c80350202 0x192407a8734806b 0x39c14981f10f8a) (w 0xc15c886504fe 0x218c5f187d681cf 0xd459c80e6831f 0xd9201ac819004a)) (q (w 0x1ed463140e79bae 0x39c14d832d0f62 0x180c2fe848d095a 0xc40689d1100a) (w 0x318c3db40e78572 0x202c4a987731162 0x203440187fb01ce 0x9400182b9006a))))))) (q (q (q (q (q (q (w 0xae466b8876804b 0x111201ac003101a 0x1a2c45c40e78c06 0x92405a85c50cf6) (w 0x10ec3e187f5012e 0x17742ed82ad0556 0x17f402f84ad1406 0x39c438860507de)) (q (w 0x276c2e287c28377 0x71e5a1824d016a 0x92405a88a5019d 0xbec36a867d055a) (w 0x4620e9c0e70096 0x11342e28115161e 0x1f740e987c3012e 0x1b54345867d038e))) (q (q (w 0x12c43182fb0da6 0x39e4e881bb01ce 0xd92029cbf300a5 0x18145538ce31662) (w 0x167c04683648377 0x47608e8438811b 0x23423684ad175a 0x1212046c2ad0376)) (q (w 0x71e4e88dd51662 0x127c2e28c250981 0x45439280fb0232 0x25c089810b0cc6) (w 0x71c30287c10fb6 0x156c00783bf00a6 0x1dca029c43b01ce 0x6dc3f780fb81de)))) (q (q (q (w 0x44e48b81b68217 0x42c3eb41158e5e 0x17f424681150982 0x10ec02982ab0bb2) (w 0x324046816f175a 0x9d400183bf05de 0xaf4073855b13a2 0x622029c2b90576)) (q (w 0x7e43b981190d22 0x25c53485a91466 0xd94256811c811b 0x13b453c87c91342) (w 0x2f8c1df80c9175a 0x232085c883055a 0x63c08587ad09da 0x27440018be30ab6))) (q (q (w 0x39c02982b90b3e 0x201c15c82bb04ea 0x6ea012c123004a 0x2cdc4fc4053855a) (w 0x454491408d8c0a 0x14c3dd808d10a6 0x17f42468cd710b2 0x396c6a9408d8c0a)) (q (w 0x16545f182e70faa 0x23442b8cd710b2 0xbbc09180251006 0x198429e40258572) (w 0x13d42d387670e1e 0x1d7c21280310fbe 0x12341b28477009e 0x5841d885fd166e))))) (q (q (q (q (w 0xefc27f88c300ae 0x21cc2cb859f07ba 0x13e19888408063 0x18042b7857506ba) (w 0x123419780170bfa 0x23bc1ba8ae101a6 0x1d9c3b9870f0c9e 0x324018842313b2)) (q (w 0x167c1ee82b9077e 0xc600188730b2e 0x17f4246866116c5 0x25745ae408d9186) (w 0x25c046886513b2 0xed415c80310f8a 0x2232018c0030b2e 0x2f8c173833d03e2))) (q (q (w 0x193c33085c50f8a 0x165c01889d90ee6 0xc15c880d006a 0x25c5b14003804a) (w 0x17f42c487c3091a 0xf743028cd700a6 0x335c4384031876a 0xae412480b50062)) (q (w 0xd644189c28063 0x27a2029c0c70491 0x171406787c3010e 0xbec36a867d11de) (w 0xae40188cd70096 0x12e4d083648063 0x33c06980631845 0x195c17381cb0cc2)))) (q (q (q (w 0xae42d287730c9e 0xd92018c0310b2e 0x2362ef8b311baa 0x201a073c0b506e9) (w 0xe01280030062 0x352c62685070841 0x12042ed402584b6 0x1ed417d40318a52)) (q (w 0x348c549410b9bea 0x8740e5864f13aa 0x169459082e70ee6 0x47638d8c60822b) (w 0x27409b800f0229 0x48c4e8885e822b 0x474369418f8572 0xb2c64b80190d96))) (q (q (w 0x2efa00cc00f1426 0x239c3228db30b96 0x2da435b86bf00c6 0x4dc00c8b19043a) (w 0x27406a80cf13aa 0x22443cd8bc88033 0x4763b182fb0da6 0x1adc5a885c911f5)) (q (w 0x1e6c10f83b90882 0x18c3228db31426 0x33c06a811d0396 0x4dc04e800f13aa) (w 0xa6c588411d8006 0x2c6422688190f86 0x47433d88910cda 0x4540018123013a)))))) (q (q (q (q (q (w 0x33a08ec18f0006 0x454001418f8c2e 0x63a08ac11d10b2 0x63e001811d813a) (w 0x2da461e80631715 0x63c40c82bb043a 0x4541da80cf01aa 0xb2a0c7c003013a)) (q (w 0xbec02481cb0d96 0x1b545428b1912ca 0x19ec33e88911152 0xed40cd800f031e) (w 0xc08a809d026e 0x45630287148093 0x24120c7c9d110a9 0x63c42f419b82ea))) (q (q (w 0x71e15c81230377 0x10ec336867b0239 0x2741b285290bb6 0x74e30185fd095a) (w 0x1bcc3ed819b0745 0x1944d4867504b6 0x35425f80b5017e 0x19ec39689d51cea)) (q (w 0x1f0422684410cda 0xa6c2fe848d013a 0x71c0e98603011a 0xae400181230092) (w 0x39bc2c78a708337 0x17f424680030336 0x124301808d0536 0x66e0e381230572)))) (q (q (q (w 0x1134336872d0981 0xd9c1b241d386b6 0x12b40e381d30336 0x180c04685fd091a) (w 0xc04e81230092 0x198473a419b8572 0x1eec226866d0cf6 0xa6c0c7819b10a6)) (q (w 0xc04e82b9011a 0x63e09180490c06 0xac424083a10bb5 0x66e11282ef0352) (w 0x110425f80651b65 0xd940cd8a9680cb 0x6e20cdc603095a 0x1843ea8af703d2))) (q (q (w 0x2e140cd87ed004a 0x177c2ed85150032 0x19421d844d0892 0x6ec25c8ab31cea) (w 0x17f424683bf0192 0xaec15c81230c06 0x1ccc517821d057a 0x2c6435e86af0d7e)) (q (w 0xc024818f1032 0xdc419d8b7e8033 0x1c3c47383e312ca 0x1adc35f8c3d1552) (w 0x314440c8b19043a 0x4dc5b180b50172 0x17f424683b5013a 0x12415c81230c06))))) (q (q (q (q (w 0x3142001c0030032 0xc43740199ada 0x87455e4003801e 0xbd42c28e1c8093) (w 0xf6c36a40618e7a 0x7c428f82f30da6 0x2354289890880cb 0x58420641239112)) (q (w 0x2cdc2558b1109fe 0x13ac2c0418f8bfa 0x245c17985a903be 0x174c3c2877f1162) (w 0x315c3ea817f0876 0x2bbc44485c10762 0xba425385f7102a 0x48c577419b85c6))) (q (q (w 0x63c0cd81bb85d2 0x63e00183bf0192 0x315c42b80b70fa9 0x71e4ef87da8337) (w 0x5fc48483630219 0xba41758aef1112 0x314c0cd410d85c6 0x5fe00180c9031e)) (q (w 0xf220c7c9df0fb1 0x1dcc4588be117b6 0x2dc588881b1a26 0x63c0868003031e) (w 0xefc064817f0c22 0xc030410d8f7e 0x184086885e80c3 0x5fe2cb8a9c821b)))) (q (q (q (w 0x436001886b021a 0x66e36a89171a25 0x21dc241800305ea 0x238c2e8410d821a) (w 0x1f94032881a83a7 0x129c0dd85fc80cb 0x205c0d581f98c22 0x31a0d5c29300c2)) (q (w 0x9342fe82430956 0x18440648b290faa 0x162428a89b883f7 0x227450484eb0afe) (w 0x129c2fb83b10faa 0x7ec17581bb15de 0xc47141bb8c22 0x6ec030885e83f7))) (q (q (w 0x6ae43581ab0b82 0x17040fd8acd0ba1 0x6ac3f8800300ca 0x5fc154829310d6) (w 0x1dd2032c86b0006 0x6ae001819b8336 0x6ac60581f91819 0x6ae00180b700c2)) (q (w 0xaa40d5819b0fd9 0xc032817f0006 0x1b52032c7bf10d6 0x21dc17a81138226) (w 0x19608680650006 0x43617988dd1add 0x4320bfc8c90fb1 0x21a43f88acd03e2))))))))) (q (q (q (q (q (q (q (q (w 0x2d54001817f0552 0x311a086c7bf00ca 0x5fe2e08775159a 0x17f42a6812305c9) (w 0xa4c58841238bf2 0x1b540d08a648337 0x2bfc3f881e905e2 0xc4a4841704a2)) (q (w 0xb8c22241a18c1a 0x170439e885e8357 0x140421081ab1032 0x3243058cf51292) (w 0x6ae1288003077e 0x2bfc39e817f0fdd 0xc0cd88190b82 0x4343df81a10356))) (q (q (w 0x33d2032c86d00ca 0x22fc520410d8a02 0x5fe001880b0ffe 0x20620cdc00305e9) (w 0x22443e18b190246 0x27430886d31a4a 0x686253819b0247 0xc0d0898b10b1)) (q (w 0x12344aa41a1813a 0x245c2d28123107e 0x4dc36886d50e1e 0x48e0cd817f0342) (w 0x349400a89f310e1 0x11544488a190be6 0x66c04e86d31b92 0x2dfa091c12302fe)))) (q (q (q (w 0x22a450c8341002a 0xb8c25d417f920e 0x2c6421d85a51032 0x1b544488dc9122e) (w 0x27409b819b0da6 0x22fc4a941a1900e 0x6ae001880b1012 0xb8c0bd81c1046d)) (q (w 0x2c64011881913e6 0x1b4c44888db1432 0x27425c800f0336 0x22a400589f2801f) (w 0x11540cd86d31122 0x1f0c438800f1202 0x11540bf400b813a 0x2b3c10f87730ed2))) (q (q (w 0x27400580050b4a 0xce40d081ab026e 0xec03c40058246 0x33c37f8b8a8017) (w 0x3e0f181f3013a 0xb8c0808d6d0491 0x1b4c4488b191032 0xee40380c90336)) (q (w 0x2012002c065000a 0x1e92015c0610056 0x1b7c2fe860b17e2 0x2f9c2638637091a) (w 0xb8c2eb809b06e6 0x236c4c78ae70e66 0x170436986d91032 0x1cf417a85bd0b7e))))) (q (q (q (q (w 0xefc06488050896 0xae015857d0006 0x21b403280050362 0x186301886a800b) (w 0x12032c005006a 0x2cf42d44035806a 0x71c17a86d5122e 0x63a03cc605055a)) (q (w 0x19401a8079016e 0x1efc0028003055a 0x311440c4005900e 0x2c6440c40358006) (w 0xa6c171808c80cb 0x1b5433e811c80f3 0xc002803505ea 0x23653182f4800b))) (q (q (w 0x26e43581130335 0xbd404683690da5 0xbac063408d88b2 0x14840648cad19ae) (w 0x25c69d40c78136 0x19ec4488c028203 0x2c62089c7d91756 0xec04d411d9d0a)) (q (w 0x434210403b818e 0x3c0445582f4818f 0x48e52d87fe821b 0xfbc2fc85710015) (w 0x217c226811b007a 0x1a2c36a82f103be 0xfac2e2867b0cfa 0x25244668cad016a)))) (q (q (q (w 0x3240b780970006 0x33941778005021e 0xec04d860b1422 0xae6c3802a8017) (w 0xf633d8bab0fb1 0x46435f864d0311 0x1f440c581e31432 0x354031803d0ffe)) (q (w 0xf7404b867b0b8a 0x19b4403403d9422 0xf62268097007a 0x19f43ff8bab0f95) (w 0xbc436986d50cda 0x2c42f844d007a 0xc3058ce51422 0xec04d8005012e))) (q (q (w 0xf601d885e8017 0x32b405a8bd9019d 0x26c00280970006 0x1ccc09188088233) (w 0xbd436986d90cda 0x46e22680970006 0x25c0cd8c330db1 0xf408d8405089a)) (q (w 0x26c002800b0232 0x94406389488017 0x240c007403d8c16 0x10ec024400f8202) (w 0x14ac00c85db1032 0x19b445a40c78c16 0x31c4328459001e 0x1f5c1da814b0fde)))))) (q (q (q (q (q (w 0x25c001880510a6 0xf43058ce5000a 0xefc04d803b0016 0x44c3ff400f8192) (w 0x641da88190092 0x182c672809710aa 0x2c01e8005089a 0xec06483bf0136)) (q (w 0xd945778b30818f 0x176c2c18381075e 0x77c0f487e30a56 0x44c5b282f08227) (w 0x200c3e5880d076a 0x143058ce50006 0xefc005803d0056 0x31c280803b0192))) (q (q (w 0x3dc6d9402b8136 0x1afc3ea864d03c6 0x20640248b19076a 0x171406a80630032) (w 0x1104369867b05e2 0xc226802b0cda 0x182c6728005012e 0x3c064809b0016)) (q (w 0x2194086880c801f 0x472015c00310b6 0xf600188051be2 0x1b441f085370e71) (w 0x1234178866f0bf2 0x42c6fa859d09e2 0x180c40188090f96 0x9400c8819007a)))) (q (q (q (w 0xc04b808d0056 0x3241df800b0136 0x1401d800f0232 0x3240058019006a) (w 0x17417288848007 0x64c0c08b8a800b 0xe00184788017 0x1fe2007c60512d9)) (q (w 0x140c2d74019840a 0x8a4045863c804b 0x16fc677402b8e36 0xc424403594b2) (w 0x264c47488e48077 0x2364578c4a807b 0x127a04dc0990c69 0x131c33984290e46))) (q (q (w 0x2fe03380bf06be 0x23ea063c77d04f9 0x32c42a040f787be 0x32412d893b04b6) (w 0x1f64085c86b0076 0x44e3a084e0821b 0x264045843f1145 0x4e44ea836b0982)) (q (w 0xac04c88e48233 0x342408c86411426 0x193c46d873305ea 0x7bc0f088b1120e) (w 0xb9c3b987690ee2 0x337a08cc1370b4a 0x902015c02b02f6 0x6b4340411b8496))))) (q (q (q (q (w 0x2f8417985d10392 0x1b0c45888db04f2 0x17043b387730ed2 0x1dcc7288768823b) (w 0x48e2e085a30ece 0x1f7a0a5cd650ba5 0x3cac3f8416f9836 0x1f9c69987d91056)) (q (w 0x3cac3ec417f849a 0x5fc128886a8313 0xa020bfc0ad0472 0x18fc2e185ef0572) (w 0x13041b584610e3e 0x109c0828da3091a 0x1f9414d85e3152e 0x1dc44bd89210e66))) (q (q (w 0x17342c98a0d0ece 0x63e3f5847f021e 0x236c48b8ab70b49 0x38620c9c6d30daa) (w 0x131c1b685bd0272 0x33c42eb85d311e6 0x1da43b888db0e66 0xbec0e58453036e)) (q (w 0x28742d2419b8326 0x114c54741a1826e 0x6b66848cee8357 0x14ca0d8c3fb07a1) (w 0x7442f641b786c6 0x31320ddc2c504f2 0xc3d541c7882a 0x20e4c00110a2)))) (q (q (q (w 0x4cc2f741d18dda 0xd820fcc2c704f6 0x17442e983771176 0x8161288d5883f7) (w 0x83645488db0d81 0x2932109c51f0bad 0x30c4d4421f84ba 0x4466e423784ba)) (q (w 0x144403e877c8493 0x444fa827b0bda 0xa946cc42758376 0xaa657c83188527) (w 0xab606082d71669 0xc6c1898165059d 0xb2e2298212856f 0x6e2172c2d90349))) (q (q (w 0x5d40f6822d0d5a 0xbb609b8cfe8373 0x14ea178c43714dd 0x228a0d1c5c70346) (w 0x6c52c417782ee 0x168a0dacd09036a 0xc8e09b83218f42 0x89c195c58d1135)) (q (w 0x22c218432d8a3e 0x4dc0ba832c865f 0x9746ac432d89f6 0x193c44b822e8677) (w 0x1dcc16182c1120e 0x4dc5068aed05ce 0x182c2d742c1812a 0xf0447d433d8a02))))))) (q (q (q (q (q (q (w 0x236c2e98767026e 0x241c472821d0ed2 0x233c744434b8ee6 0x256417b434d84b2) (w 0x66c0c982f486b7 0xfe001803e8337 0xd8e1ec87190651 0x28521b4c24b0471)) (q (w 0xa7c11a436b8496 0x25da1bdc24b06eb 0xdfe18d831505ae 0xc4a1c0c44d098d) (w 0x10742844207840e 0xe5e20285b2871f 0x176a1d1c1ed1471 0x9a446b43a58c0a))) (q (q (w 0xee644985a48753 0x16921e0c1371c39 0x2475043c3826e 0xbd4173813500c6) (w 0x8bc09b80cf01aa 0x1e630280788793 0xf2e340836f0c81 0x339a1a4cc0f0691)) (q (w 0xac0d643cd804e 0xf6e10e827c835b 0x15421efc3fd07a9 0xebe1d780590a0a) (w 0xc5418d821b059d 0x1a3c16782068437 0x81e146821b02be 0x168a10dc13706a1)))) (q (q (q (w 0x8a4448876910fe 0x186c53943e1826e 0xede2df83b687df 0xb3a200c2571949) (w 0x101618d8315041e 0x8ba206c63d0369 0x560518341002a 0xaf415d85ab1325)) (q (w 0x26ac4ab80068683 0x112c4c94423826e 0x10c657c8240884f 0x9d2200c2a30801) (w 0x275c75342758b8e 0x30c221bc2a50e8a 0x153a1c7cb8f071e 0xb64696405b80b6))) (q (q (w 0x111614785de8887 0x2962224cdc90ed1 0x116433644618106 0x11e62e08e4088ef) (w 0x333c722889108c1 0x236c206446199e2 0x2c843b480a30122 0x17041a5440d8b4a)) (q (w 0x121612a8e088907 0xcb2241c4830ab9 0xc62196c55d1126 0xbf4123448992ee) (w 0x13b454f424792ee 0xe0e1c183b2893f 0x2a021d9c5930001 0x34d2257c58d0b1e))))) (q (q (q (q (w 0x1afc45088e70efe 0x116405084af045a 0x6b62dd81ac895f 0xbca25ac095019d) (w 0x2f8412482bb03c2 0x241c11388b11642 0x87409b85a50ee6 0x6bc215892483c3)) (q (w 0x236c2e085d11326 0x5d43b642498ed2 0x78226fc21d0977 0x2baa0f0c13710ce) (w 0x390c41644e388a6 0x70414244e99036 0xadc0a9888e850b 0x231c27242b7880a))) (q (q (w 0xf7e05583de89cb 0x172068c0b901a1 0xc1424344ff8182 0x95454a448784d6) (w 0xc4c16a8ea68a23 0x28f44be45138a22 0x2782135c26b1d4e 0xb3c140451d8b8e)) (q (w 0x144c0a98a048503 0x14861508df68a27 0xcda292c0c10071 0x4dc206453b87ba) (w 0x151e351822e881b 0x340a2a8caf9047d 0x94c188455584e2 0x2d0405188428aaf)))) (q (q (q (w 0x236c23040a39996 0xade14582b688c3 0x1efc6958d370f55 0x1c42f876911b6) (w 0x156e09b85a5026e 0x2b541618e4913f5 0x1da446d82e7153a 0x642b7c1370b4a)) (q (w 0x7c46678c970682 0x236c1738a9d0ab6 0x16943b988b10ed2 0x15c642f882b026e) (w 0x156c15e81190031 0x217c4158137153a 0x87407b80be8033 0x34c0e088210b82))) (q (q (w 0x1fe41e5835f00c6 0xb9c54e81cb0ab6 0x1ccc483832f0ece 0x16943b9864f0ee2) (w 0x15c442f882b026e 0x217c41581190032 0x6b43cc83ca8033 0x2642b880190586)) (q (w 0xb9c54e81cb0792 0xcbc3b488db1162 0x1ccc3b9864f120e 0x20ac09b85a50ee2) (w 0x3bcc034401990be 0x113c031c8b111b6 0x2b543b98769087e 0x643d140bf8b4a)))))) (q (q (q (q (q (w 0x70a003c137000e 0x26466e4019826e 0x193c48388b10792 0xb9c0f785a50ee6) (w 0x18c473840f7826e 0x167c0c787e50aa6 0x22c456b84cb0006 0x4dc00c85a50ee6)) (q (w 0x11fc2cf8f2310be 0x72c07b41198996 0x63e77982f505ce 0x16943b988b10232) (w 0x1a8208cc019026e 0x208415c829b154e 0x86c0f0887505ea 0x4dc2d287731162))) (q (q (w 0x1fe20e0c0190232 0x214423f81c11e46 0x64001859f0232 0x2b5c76e881e8233) (w 0x16943b988b110f6 0x63c0038119026e 0x22c4003811910f6 0x6409b85a50ee6)) (q (w 0x63e16087c48233 0xbd40e58ef301ed 0xb9c2d287731162 0x22bc25940f7826e) (w 0xb043d980f70f5e 0x4640c78ad70b3e 0x1dcc45884cb000e 0x1e09b80190b4a)))) (q (q (q (w 0x1c3e380950791 0x22c4483864f0232 0x4dc00c85a50ee6 0x664ea8d46800f) (w 0x273468a8db90591 0x2400c8bc90926 0x2c8406a822f0b1a 0x4dc25a8c2d012a)) (q (w 0x1ccc32787671242 0x1dcc483832f0ee2 0x1c4154009941a 0x66000886e800f) (w 0x1e00380d59056 0x3de68f844f19d9 0x108a08cc60b1389 0x63e283841d093a))) (q (q (w 0x26c42d88619000d 0x105c42f41c19a96 0x181430e80068387 0xb0e205885e800f) (w 0x217a164c62110bd 0x185442f416382c6 0x102e313885e86bf 0x217a20bc60710bd)) (q (w 0x106c42f44238c3a 0x11c6238885e8837 0x217a207c40f10bd 0x132442f449d8c46) (w 0x5860b0885e8967 0x217a0aec15d10bd 0x11d442f447388e6 0x11be237885e88eb))))) (q (q (q (q (w 0x217a1d3c3a710bd 0x128c42f44a7894e 0x1296252885e8947 0x217a255c4ab10bd) (w 0x133442f44a98952 0xeae1d5885e8993 0x217a1d6c3ad10bd 0x134442f43b18762)) (q (w 0x106620c885e8997 0x217a1ffc3ff10bd 0xfdc42f44038806 0x1336267885e87ef) (w 0x217a231c46310bd 0x119c42f446588ca 0x1286250885e88cf 0x217a0abc15710bd))) (q (q (w 0x54442f415582aa 0x5ae0b5885e82a3 0x217a0b3c16710bd 0x134c42f44cf89ba) (w 0x134e26b885e89a3 0x217a26bc4d910bd 0x136c42f44d589aa 0x12c625c84b089b3)) (q (w 0x108226dc4b90c61 0x12e431544218972 0x12e625c862e89bb 0x194a003c61f000d) (w 0x1814018455b88e2 0xdfe129837e8063 0x39322b8c59d147d 0x95428945758b3a)))) (q (q (q (w 0x44e2ce81128a27 0x394a2bcc415162d 0x171c0fc457d85de 0x6ee2e381ba83f3) (w 0x3622c0c2ef1839 0x11941b240d98b32 0x133a2c4c4750b0b 0x177a2cdc419129a)) (q (w 0xefc01f45ab88e2 0x172657c83128b8b 0x2b6c0ab816b140a 0x174674589488b97) (w 0x25222c1c3ab0b05 0x2e042d945d98836 0x13422f9c2630bdf 0xd9203ac4d300ea))) (q (q (w 0x1302303c46f08c6 0xc3d144c19772 0x184641580a70c1b 0xe02288c5130a21) (w 0x2841cd844d1102 0x27462f822c8703 0x18560b58af88a27 0x16ca1d3c3a7099d)) (q (w 0xee445946178836 0x3a2c61846198b2e 0xa7c0b18ada8c3b 0xbc57c8a508c43) (w 0x30c12a894d01e2 0x149602b85248c47 0xd822adc55b0bbd 0xb3a1bbc3770a1a)))))))) (q (q (q (q (q (q (q (w 0xa2c202831302d6 0x4c403e838c8c4f 0x1d5428783db04f2 0x129c2fe407d8022) (w 0xe36282858284f3 0xaa21edc8991571 0x2812265c3b10996 0xeac1ae45839626)) (q (w 0x156e20b855a8c57 0x172317c30b0bd5 0x1342318c15702d6 0x26d418943ff87fe) (w 0x18ce0ab816b111e 0x18de17584ab0bf9 0x18fe57c816b06fd 0x192628381c30b6d))) (q (q (w 0x37e13480df0d8d 0xeba06cc49301b1 0x264450242198432 0x92c1448adb1a9a) (w 0x248432384d6875f 0x6ac3b3843b0762 0x191e2dd85a1151e 0x2802326c16100b9)) (q (w 0xcc46874653922e 0x176a279c4f30ae2 0x10341b0465788e2 0x175c4f185bd06e6) (w 0x236c00d8ad315d2 0x103609b85a50ed2 0x132a1f9c79b07e5 0x143427944cb8c52)))) (q (q (q (w 0x4dc22c8b328cb3 0x18a431f4661812a 0x19bc31483128cdf 0xc4a337c253042e) (w 0x18fc0ab867392ee 0x19d612982c906fe 0x19fe314894d0631 0x1a0e019841301e5)) (q (w 0x133a101c2031d4d 0x2812342c2c30756 0xc5418d81290286 0x10920a1c261014e) (w 0x1a2e26b84d30756 0x1362037c1ef00dd 0xac21d6c167075a 0x1bc17d42b18352))) (q (q (w 0x1032346cbe10c7a 0xfcc0da440d8896 0x1da448381b591b6 0x1a6e2d286978ee6) (w 0x1a760b3815500b9 0x1a86684817b1145 0xcfe1b9836d067d 0x178a351c3f715e9)) (q (w 0x6a40db46ad88e2 0x9ac01682a8836f 0x832154c259032e 0x2be458f46b388b2) (w 0x9642438197005a 0x80e101826a890f 0xdfc12c82470551 0x2d6a101c4870406))))) (q (q (q (q (w 0x21a2123c5a10616 0x2392135c86f09de 0x1b6a154c8b304ea 0xafc4a8448783e2) (w 0x75434c46c18b8e 0x27c2ca84e51b3e 0xf9c2c783bd0452 0x1d9c3b9870f120e)) (q (w 0x7562ca83310ae2 0x139620d8e9b14d5 0x18aa2b8cead10a9 0x135a315c0330832) (w 0x3c0234cc4a308ca 0x18aa364c72d1152 0x85c0cc45058a0a 0xc4c0b182b48333))) (q (q (w 0x4ec18c462b8632 0xf52365c253047e 0xc0410c40af815e 0x18c418c421995f2) (w 0x106c53543018c52 0x1bd42b985b08d9b 0x1b8e1368d928dbf 0x15e2376c40b1861)) (q (w 0x1342379c9490a82 0x8c41b146f58756 0x105c2d586571276 0x2c1c207423188e2) (w 0x1bfe198807a86c7 0xbca282c3370a09 0xf420e6c1d7039a 0x7342a542f387ee)))) (q (q (q (w 0x4f6003813c839b 0x16aa386c47b0bb5 0xdb41a147138592 0x18a41c6471586e6) (w 0x87409b82a8871b 0x133a154c9210d86 0x2be403b83ad1b2e 0xc5418d82d905ae)) (q (w 0x1de4a684190c46 0x50e0ae86290285 0xd821d6cccf1145 0x114c569433f867e) (w 0x1c7e1fb83d48e3b 0x1c8e26785f509a9 0x16fe2df843f15a5 0x20aa392c453098d))) (q (q (w 0x8f443547298e26 0x3674410472f810e 0x15a40f685610fc2 0x13e42d38abf0736) (w 0x187c274886b026e 0x1cbc48989370a2a 0x20ac4c187290fe2 0x13a430d89be89d3)) (q (w 0x187c29944e99056 0x13a44898719137e 0x23dc40344e99056 0x1c663a98ade8a67) (w 0x20aa274c4e90a65 0x2802274c4e9054e 0x2122299c8910ed2 0xc2c60f44e989d2)))))) (q (q (q (q (q (w 0x14fc2e385a90617 0x103c1ea472989da 0x1cd609b89748e5f 0x1a6a326c1510c99) (w 0x2dac2a54737826e 0x1244643454b8e96 0x1cee1fb83ec8e73 0xfa41dd80bb127d)) (q (w 0x21ba1ddc3310aea 0x20621f4c25303b6 0x3a2c2d94575985a 0x1d065c089848e7b) (w 0x1cf2152c2a50fe1 0x2043f8474d8816 0x54c0a480388103 0xa2c3f8414980ae))) (q (q (w 0xa2e03a8af082a7 0x1fc23a7c4a308c6 0x78c00542118422 0x1cc2005c0bb0c82) (w 0x17c1ce8aef0eca 0x2e431e800a8177 0x34c60086788017 0x60400f46798b3a)) (q (w 0x13dc2ce8b8b0016 0x2ea005c0270662 0x112c2e7401f804e 0x100620087f08177) (w 0x8ca2cecbb30fe1 0x1342119c5930936 0x129c20b83ed068a 0x13621a2c47107a2)))) (q (q (q (w 0x12540ee43d18d3a 0x126e5d4882a83bb 0x1b3e14886cf0509 0x42c3d1826711a1) (w 0x42e3ec859f0936 0x1c82133c10d0f2d 0x2fba390c86d0876 0x1e14458875384a2)) (q (w 0x1c846ab85c10ba6 0x182c36788190216 0x167c24d80010876 0x126e0f687888217) (w 0x228a2e9c21d1b49 0x1b3e4f1843f089e 0x22ca085c10b0fe1 0x147c60c472197ea))) (q (q (w 0x166e1d5859a8eaf 0x50a3aec0011055 0x10ec22c87bf053e 0x124c24b86648287) (w 0x13c429f839b073e 0x1b840ee86e68ccb 0x162c2e18c8f09c2 0x1e442f885eb0302)) (q (w 0x231c49087390cca 0xe6c1cf83990e1e 0x16820c0c4f10a7e 0x11ec1d244e18c5e) (w 0xf461d583d08be3 0x16f41b980130de1 0x2b4c2eb8ae7041a 0x226a009c8db0036))))) (q (q (q (q (w 0x18be2dd80010766 0x2f52142c2850fe1 0x1b863b389210b76 0x22c41d980bf05f5) (w 0x2fe0008a0d0ee6 0x21d9ca0d0001 0x16241d246778cee 0x1bc6227807c8dcf)) (q (w 0x10e426981570211 0x16242ed41578942 0x1d7e64287f08e73 0x17c66d085f106c9) (w 0x2f8417d81e70c81 0x94c21841e7992e 0x1d9640887f08ec7 0x1082155c2ab0fe1))) (q (q (w 0x1ad41f145798af2 0x1ad6753831887c7 0x21544368e950f7d 0x170c597476b9092) (w 0x164c26085a08b87 0x6f43f844918922 0x1bb620d86ec837b 0xf9a257cacd095d)) (q (w 0x2241de80850e2e 0x1fc2042c22101f2 0x15f43f840f99d02 0x9240bd8e688443) (w 0x8742d281a1047a 0x2d44be43bd826e 0x170438e457d819e 0x1c7656689fa8e2f)))) (q (q (q (w 0x1fc23b6c79d0fe1 0x840f547759872 0x7ae4af87f08043 0x1c94066839d1b65) (w 0xa743f840cd804e 0xa5e14b87f0853b 0x1fc2151c2a30fe1 0x82c3f8420f841e)) (q (w 0xa4614887f08417 0x1fc214cc2990fe1 0x14b43f8452b8a56 0xad60d482b48a5b) (w 0x1fc2159c1a90565 0x14bc3f841bf837e 0x14602887f08a5f 0x1fc2104c2090fe1))) (q (q (w 0x6a429a42af855e 0x7fe0ff87f08a6b 0x1fc2026c04d0fe1 0x8043f847259586) (w 0x2ce05987f08403 0x1fc23a2c7450fe1 0x223c3f84777967e 0x69e0d387f08ef7)) (q (w 0x1fc237bc6f70fe1 0x2e243f84787910e 0x1e3e0d48d508f13 0x1fc23c8cb730fe1) (w 0x396c3f841d983b2 0x45608a87f08f27 0x1fc2025c04b0fe1 0xa4c3f8400f801e))))))) (q (q (q (q (w 0x1e666f187f08527 0x1fc23a1c7430fe1 0x16043f84405880a 0x10de21b87f08b03) (w 0x1fc23cecb830fe1 0xadc3f841fd83fa 0x7960f287f0856f 0x1fc2313c6270fe1)) (q (w 0x18cc3f84117822e 0x67e0cf87f08c67 0x13a23d0c9870fe1 0x6a431544e98352) (w 0x18ae12881ea8353 0x1e1a3d2c59f01aa 0x3a6c131829d0c66 0x183441546338f4a))) (q (q (w 0x183630688488f0f 0x20ac3d28e9b0bb2 0x1e9474d85d10c66 0xf542d682388ba3) (w 0x8e40558b168473 0xcd211cc6030216 0x2d5c2fa8c43068e 0xfec0d882510482)) (q (w 0x1bcc301810b0472 0x167c000886f04a2 0x296c6128a4a8217 0x2d5414e882a8473) (w 0x2122085c10b068f 0x167c00c45ad8f0e 0x2154458835a8033 0x109c4f681f50f0a)))) (w 0x20642e088490fb2 0x24f404385d10eea 0x6430588690216 0xd6e436862b1056)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523808833),(1,5704785945),(2,9445881516147971702928),(3,141304224686133),(4,38387859321714665792446489),(5,2231280480033813872159924930347012),(7,1148557009375166508),(9,126035128925843951123603528),(10,12545173145333883379717),(12,17047691329),(13,208915598630997),(14,1261048031395127301),(15,5192928239390513479602611534635025),(16,89464347776934416151158801),(17,1711436585461522509),(18,1153058409979510953),(21,1788098380413902873),(24,1148557009375305885),(26,14611532742962956738636),(28,534850550051423522048869318800),(29,14227611673),(30,563000534916046868),(31,116556756066369),(32,15385147560757058314260),(33,17946403570428333224464582416668008473),(35,6085386449600359341903236829511696),(36,3394583760614820585492),(37,139102851932204),(38,86321394720812),(39,1135017065582354503),(40,112710479093804),(41,117660496150680),(42,213858098855952),(45,16108085407),(48,141304359002232),(49,8783315838761944164867081628950573),(50,1387210945516183577),(52,940872212109508208661860032542),(53,1139531665762721980),(55,1783461189855322142),(56,175934478442561),(57,12819243169),(58,9445732885817342435424),(59,77378668915751992945746016),(60,1148557009375158429),(61,12618104419006816624659),(62,28683330130540693075386998679464959658582681550869),(63,549484238475796516),(64,9445818460806594043948),(65,1788098380413870109),(66,292180145990736261702691766291),(70,1153060607325020360),(73,1261030437598470149),(77,16019890603536650743226386),(81,14648101949943415382034),(82,15975452360722832760861),(87,8117540287061783969944),(89,435803255473469442647319289900),(91,544997681681383465),(93,14020088513050138386517),(95,572025878662881325),(99,52174673550990715344487679884416663556),(102,32154452288757272989436656738453817665688143298578),(104,10330568508190167818248),(106,17047224440),(107,104464410419349),(108,6788973842804754800713),(109,14093884494344268292155),(111,140754199945369),(112,38388006895661207014055961),(113,119861063262405),(114,3088713),(115,680110070495371349),(117,545000430460280849),(119,238048629858345),(123,119696643212684413867909169),(124,10536566828),(125,207262304280617),(127,10404368998033204142101),(128,12544348967910376710169),(133,136903493328940),(134,1148483880039546905),(137,1945615519143616582),(138,9408979020803512442924),(139,1139531665762648108),(140,1148554810352115913),(141,12953567413),(142,7646777939438822400091653495128080),(145,20771641897889357629262217726220787762),(146,851279296425296021),(151,12147957846),(155,974901),(157,117658549944471),(158,1139543209426526261),(159,314473344338429943851298136093),(160,117658147291287),(161,596745436284760172510822768725),(164,552186546895105717958692036761),(165,208919692550236),(168,88521357631584),(169,106115557187628),(170,88521357598816),(171,5192841618348771781572277025603680),(174,88521223381088),(176,88521223315552),(177,106113677893728),(179,88520954880096),(180,66800973817955370804969525),(181,106113677795424),(183,11807051206647509164077),(184,29319919505400516405796893),(185,4686035995256739479588),(187,32039854976019254292553746),(191,14295670941),(192,124826276879692069461434409),(193,262472608211126011207027408900),(196,92367097438253),(198,76472638737424209665032344),(199,9335174008116509614133),(200,10920972448372451778596),(201,1445724207983632413),(204,1085495066498629801),(205,563016480384884765),(207,8892235968219517755436),(208,66524010659876),(209,128453054316015210740539437),(210,118210252152985),(211,1062955625468796972),(212,42540407510239714157474698352403415085),(213,37783433413511579918147613),(214,940927521831035333375305293849),(215,13909408013969573388314),(216,1121517267924459716),(217,1445706063625494548),(218,15385971734884177584173),(219,131957301927981),(220,279807091831205613651263389708),(221,115464000900497403604779055),(222,103365905317932),(223,129754989985836),(224,1139547610493157429),(225,136903761928288),(226,4612235504314728464413),(227,9408979025201089413273),(228,1144030863786180673),(230,110628518978460876748439617),(232,8523358270),(233,563017030878896190),(234,299612924788434267622133178390),(236,1139540462392287276),(237,1148557006153941176),(238,103367511445549188005748767),(240,4464404832252640731161),(242,1153060607123480620),(243,1783601381882994747),(245,106115221594156),(252,115464000900497403604779039),(253,63145591211943497673721985128251047980),(254,97318121750572),(255,106114751782956),(256,132503030710316),(257,12953395353),(258,140204444180661),(259,9445818439364909662365),(260,106114751733804),(261,97318121644076),(262,1878069770264944660),(263,106114751537196),(264,132504104607788),(265,1711436585461579821),(268,76775681781502121390612649),(269,544997681681309741),(271,140754200223897),(272,477895938183556624260329283628),(273,103916399665180),(280,631425892489800405725482254432),(281,4686022500403057770527),(283,1148554808607072409),(284,34155733486834874482630676),(286,66524413337620),(291,314473344338429961445766053947),(292,15054241089929949388845),(303,139101174407337),(306,13422764137),(307,9408596165900206874664),(309,1144046253257711689),(314,63477005789817715133497132959064694805),(316,1153061706769350752),(320,869298094726135952),(322,119859385425964),(323,122608298713244),(325,9445881505704826306656),(328,103916399665196),(329,1139547611097210924),(331,103916399468588),(332,139100906020908),(334,106115557138476),(337,106115556941868),(338,139101174472748),(340,124832954641551108868579372),(341,139100905971756),(342,12953313433),(343,139100905775148),(344,7084401006900703100973),(345,9298023808194401501229),(346,9298010295745849294893),(347,9445602263284059414572),(352,4686017966014822850585),(353,119311307448416),(356,141304224292960),(357,14020088508101597437981),(359,106115691405456),(360,1139529467276009625),(368,92367500091437),(370,1148536115432956057),(371,66528372858928),(374,1860056470595788853),(376,14966800539),(377,990910129817288800),(384,72844901930778955745706080),(389,13909417055807270035543),(400,36574359943365022036819993),(401,4464580486931759267865),(403,138546988916828),(405,4612231018860734382131),(406,4612231016108263841833),(407,169328347652115),(413,140204444180633),(414,1148554810352140489),(415,6652907681513687586902391430627372),(416,940872212699898594613680103440),(418,77078356025829638228484192),(419,136901344886828),(420,792301272364166627679977848850),(421,13909408048606337261621),(422,140199545086105),(423,544982288115867677),(424,545000433681702957),(428,534852968530387177594783252633),(429,636377351706628493492027072556),(431,141304358510688),(432,4132561623150479638572),(433,65592084716189603362168861),(436,12953493652),(437,12953542837),(439,1788098380413870105),(440,1531270608053706772),(442,106115221594269),(443,4132570631999203262508),(445,12953493661),(446,126941195970631135958433804),(447,1153027620096778400),(448,4169401056556357165085),(449,1080978822956974221),(450,118761551626388),(451,4686017966014822948893),(452,13423386765),(454,72846488400313838470504544),(455,9445854494000854401177),(459,1153058408234557624),(464,139104127500400),(465,89464680084042320296747013),(466,1148557009375559900),(467,77380144776890474221011040),(468,1153058408100176025),(469,132505178546272),(470,114852565058364440001527812),(471,1153054008711536821),(472,132505178087520),(473,25233973313),(475,68725584338964),(476,20737630326),(477,56826890406610085759085122199260176400),(478,4612230986421449891865),(480,21542936629),(481,25233924149),(482,12550643756),(483,1153061705091604636),(484,792374722761475354951837491220),(485,6247259472513589513760165029158928),(486,2693463348084249698329),(487,103915995889692),(488,633898146086073738915277381728),(493,37783396506504936565465117),(495,990910129817165977),(496,1080930434579578900),(497,36876591353233784514854962),(498,1387155418031431685),(500,1139516821214666878),(503,1139547609218162841),(505,1788098382561452077),(507,119311441764448),(511,77379443800615123703898208),(512,1153058406757802028),(513,119311441272928),(514,77378373745328265700311084),(515,572025877857476637),(517,141303955857504),(518,4612231015561461145653),(519,119311307055200),(523,141304359002208),(524,119310501748832),(525,136903761535072),(527,1085478023262970014),(528,8006850814871858249825),(529,141304224686176),(531,1711436584387780667),(535,4169256927073287700497),(536,12953518224),(539,1139516821147426860),(544,50583239565331),(545,140204712902849),(546,1153060607593291963),(548,1697925785169862676),(558,32040076413534074370097180),(559,169878908936233),(560,15385147569553151434781),(561,121510733455456),(562,139103053766752),(563,121510732996704),(567,121510330736736),(568,139103053717600),(569,121510330343520),(570,139103053652064),(571,15385147554159988547604),(572,1711436585461309485),(577,37783396483976490517962793),(578,9445602263834016612505),(579,4464643552723128033325),(580,77378373754333814680977566),(581,1693419988264558633),(583,1787958192144424978),(584,4686017987458252898395),(589,4686036006805034082345),(590,141303956250720),(591,563017031751704684),(592,122610245099616),(593,140202699612256),(594,122610244640864),(595,140202699579488),(596,122609976205408),(597,140202699120736),(599,72540161245731286275096605),(600,1004422578033639521),(601,122610379333728),(602,1261037034668236822),(604,9482770506746634436705),(605,4464440857750923485225),(606,37783433354953239219109968),(608,207264452165724),(612,122610378874976),(613,72845787460067835063435360),(614,122610110439520),(615,9445723876418527690848),(616,9445732885817342951520),(617,9445732885817342558304),(618,8191345279406278180960),(619,9445732885816805687392),(620,9445732883617782431840),(621,9482770504547611181153),(622,9482770506747171700833),(623,4464440861049659695145),(624,38387896323318894908211294),(625,4612231018860734324765),(626,140204443902048),(628,9334759612622918123565),(631,572019281593294921),(633,545000433480556617),(639,95667780509840),(642,8892294524360522408032),(648,1153054008711544985),(649,2292122757084169060597940296646681),(654,572023680713343035),(656,139104932602037),(658,65289373785574160406405273),(661,139104396091436),(662,132507057627180),(663,139104127393836),(664,3136185199805159628821),(665,169883070308456),(666,138554371571757),(668,911158025053409143214804697118),(669,1630295),(670,12618117933655130808342),(672,1153058408234655928),(673,11363951000875283357721),(675,163281033789460),(677,980482365132624988999376027664),(680,106115221340304),(682,1148554810351755417),(683,7121298999746992873632),(684,1135039056016220225),(685,9408978991658132209692),(686,1693419987928522793),(688,13577375657532561563721),(695,38388007003780587513716789),(696,11342651478),(697,1148550411768570033),(698,1387210943368503321),(700,75263639121818939638874209),(702,10331045972224040443924),(704,596745435509870818425693446188),(705,1085473625820504217),(706,139103053643872),(707,141303955308640),(708,16980353120),(712,1909593320133902386),(717,77380144776882227078439008),(718,9445872482560236585004),(725,1153060607123488864),(726,14228652184),(730,1117002666804584489),(732,9445854489603344892057),(735,563016481794433115),(737,14093884494345543704638),(738,8523522113),(740,9445602263833815416976),(741,77380144655277889710104672),(745,3579060210200438284317),(748,1153058405952462944),(755,131957435891899),(759,1153058408234418272),(760,9445881522748665987285),(761,9445854480256959160416),(771,14832803936),(774,14228324417),(776,864790644794761301),(778,106115691192416),(779,1153058406153789536),(780,544983387627495460),(782,1153058408100274272),(784,9445818439364506787936),(785,7969961824276282810464),(787,77378373740823016268103724),(788,141303418986592),(789,136902151151660),(790,4259921471595861698997429589132018390067822621),(791,572025879401398337),(792,106114550341728),(794,198180376320032772),(795,140754602418272),(796,26373931012),(797,116558433525781),(798,26642366468),(799,9445602265483351236704),(800,217706389553168),(801,27447672836),(802,224853215133712),(803,348489189965958584760833857092439308222493),(804,9445854472559773687904),(805,3481897),(806,95668317429856),(807,3547417),(808,2398355981899552628777),(809,231455721463912),(810,3252489),(811,1153060608667197536),(812,4464643550524306284617),(814,129662496644457852039274513),(815,563016480049291305),(816,37783396443444093468778521),(817,220455168622608),(818,886403455877045602790106865705),(819,9335119974268373172288),(820,990910679572783257),(821,572025880273657885),(822,1878051627853062164),(823,1085473625686220896),(825,77378373754336014710939806),(826,1139516821214666848),(827,8523358267),(828,633902372972429752341991964680),(830,3449113),(831,72844901930778955745534048),(832,33851730937318615227285520),(833,64382716314351885700243604),(834,77380144776888824685133920),(836,427414925790639929054041969334664504246290),(837,42540326499453215983260148579295232096),(838,11806208973588505182212),(839,106114550341789),(840,3547421),(842,3252517),(843,1697925784700100653),(844,77380661434344975260450912),(845,4612231018859190460461),(846,95668317397088),(848,940872212109508202064521764882),(849,1148536116775272544),(850,3547433),(851,118761685827679),(852,572025880273756245),(853,17114341557),(854,1139540462392541280),(855,3481901),(856,3547437),(857,1878069769794723860),(858,77378373754333815150854297),(860,4612231004563391750185),(861,111225344855152483302449200),(864,11585127271180362227738),(865,3383611),(867,1153058408301502617),(868,13023838213037258874909),(869,77379148531099008368976024),(870,140754199715936),(871,114852565026843089222909956),(877,545000433077723184),(878,139100905971740),(879,77380661416342670372438176),(880,1697926886896181295),(881,9445854494552153923753),(883,1148557009375559776),(885,3449161),(886,136902150922336),(887,3514697),(888,1924907946577544558643332121594107381701745417816606212117),(890,77380144785899873237540960),(891,64986884103286065670127660),(892,1121466134257213464),(893,224307486343244),(894,3481969),(895,12618104419007017951251),(896,1153060607459033200),(897,1783634368037486621),(898,12549718044),(899,1697907642758242324),(900,3449173),(901,4612172453921891262489),(902,1153060608667197645),(903,3383639),(905,1139527816666644576),(906,12101555061892621869064),(907,4612231018859995815965),(908,2292179711696147517866733505642521),(909,218256615301124),(910,1711499808319971373),(911,990910129816895584),(912,563000534916046884),(913,77077138540716923630649440),(914,66497856761725583470239788),(915,72845197015620544632070284),(916,4686017992406055182395),(919,990909026278735968),(920,31435650401713008532832264),(921,3514721),(922,1693419985244168233),(923,563016479579480109),(924,140754468831328),(925,999917329072046176),(926,1153058408100200544),(927,4685968447862351781961),(928,9335174015814701875296),(929,7121298999745919000620),(930,869297543158374444),(932,96725429056286153989496857),(934,1121513418157129824),(935,9445881504055290404960),(937,175938572034113),(938,277331515939624789600301817893),(939,37783433377447045146976292),(941,4612235522459287830578),(942,12885942392),(943,1153060609002479660),(944,10478313637148706947092),(945,12953395344),(946,828755250773033004),(949,689118918480658460),(950,1062952328544780332),(955,1139543211641413676),(957,106114751643692),(958,3910916933401425625092),(964,9445854468161995538476),(966,63473212956937401439810727507025707024),(967,105560699969581),(968,71333744629234672392708140),(969,139100369002540),(970,544988886930464797),(972,1139531666635063340),(973,169330495365139),(974,9445602263833815285804),(976,828758550046113836),(1011,117110941851805),(1031,12616982586),(1041,1153060605579976885),(1043,1585336894333091871),(1049,136901815607444),(1086,1441214007528112173),(1087,16107118697),(1089,16980353181),(1096,3416373),(1098,563016481794523195),(1103,208915598770235),(1104,3449141),(1105,477431043624943620),(1108,3416405),(1110,140754468831445),(1111,16980353237),(1112,3547457),(1113,169328750534692),(1118,4464643552720510648361),(1122,12147957908),(1123,3383655),(1125,8191345281054069211292),(1126,140754200363189),(1129,14295670937),(1132,140754200207513),(1133,3416445),(1138,169328750534676),(1139,3514709),(1142,169882667630696),(1144,1387137825644060713),(1145,1585335794821480477),(1150,66528037314605),(1152,563000536660877337),(1155,3547445),(1159,6896229731068210853805343832743945),(1163,3449209),(1164,12752191511),(1166,1585329197751640141),(1168,3383679),(1169,1585320401457291293),(1171,38387896287284599256907817),(1172,37783433377478385121165360),(1173,27917819952),(1174,4612194984565418827805),(1176,1121523864859771033),(1178,25569009712),(1180,940872817863780186874907566108),(1182,16711590036),(1183,3911115109377417396240),(1186,314473646569911886701293961296),(1188,140754200232117),(1190,106113677860960),(1191,88520954478656),(1193,25233924209),(1194,1540282755446382665),(1203,10478313637148706897932),(1204,207264452149328),(1205,1121523864054440089),(1208,1121506820281933977),(1209,139101174431925),(1210,1693419988264230953),(1211,106114751733918),(1213,207266465194043),(1214,106114617516182),(1215,2580789),(1216,563016479579480093),(1218,1139547609419489464),(1222,140200686059670),(1225,208915598639163),(1234,140754467790941),(1236,140200283406486),(1238,3136315816840481808389),(1239,106115422945430),(1241,1585335794821406800),(1246,1153060607593291933),(1247,1153060607123529885),(1248,136901815607465),(1251,156683964022804),(1253,1153060607593242781),(1254,14093884496543493054526),(1257,1148557009912299708),(1258,1261042532360593428),(1260,25233924183),(1264,572024231006445630),(1266,572023681048911931),(1269,314474552489409757186122522646),(1271,206716306792489),(1277,208915733127276),(1278,544997683829112905),(1280,206716709838952),(1281,139104396091610),(1282,132504104607902),(1283,175929444278313),(1286,25233973369),(1287,1153060607593291957),(1289,4648863265240255807504),(1291,106115490078874),(1292,1387155418031357977),(1293,1139531116543770772),(1295,563017030878896176),(1296,12482682931),(1297,14429913241),(1298,1387141124380270633),(1301,12148088980),(1303,3514649),(1304,3088665),(1306,119859250946199),(1309,544992733073653780),(1312,25233924169),(1315,2398315445104255672345),(1316,229256698241132),(1317,1261048030589820948),(1318,1153058408234418329),(1319,1153058408234492057),(1320,118210252177561),(1323,102263104741439),(1324,217710416576588),(1325,1585329197751697481),(1327,1157562001888378944),(1331,140754603065407),(1333,140754200232089),(1337,1153058408100274329),(1338,238710573137821704),(1340,544997684298653741),(1341,37783433377477285340905520),(1346,1387155418031472665),(1347,208923115118717),(1350,66526292484144),(1351,4612235524110300282972),(1353,1261054628464893960),(1354,9445818439364976771232),(1358,66528372858942),(1360,99135754568056224639950865),(1361,1139547611097137321),(1362,990910129817329812),(1364,238718269719216136),(1369,382835108740276232),(1370,238718269987692552),(1372,1711436584387567645),(1373,66524010487827),(1378,206716307046487),(1382,131949784834093),(1383,563016480049242132),(1385,563017031751745628),(1386,69827377963100),(1387,175930383802427),(1388,1153060607526142109),(1390,62870636635070971071570060),(1391,89464679944432381115793433),(1392,12618104419007823659030),(1394,1693423287000768553),(1397,563016481794523228),(1398,66524816064565),(1399,17114325136),(1400,140754602934416),(1403,92362533871653),(1404,12953575568),(1405,15906611418),(1406,77380144830936419401334960),(1408,12550865071),(1413,208915733127260),(1414,209460522156052),(1415,1261030437329993745),(1421,136897721180225),(1423,12752068761),(1424,66524010659860),(1425,14429962393),(1427,36876591299175193877299220),(1437,572025880273846364),(1438,131949516365865),(1442,1720444884832100414),(1450,16711647413),(1456,140754602934335),(1460,292766414929264660),(1461,1783495275789672464),(1464,33853834064321745101848592),(1467,292763115857453076),(1472,136903762042976),(1477,3209940648153760006148),(1479,140754200363201),(1480,1134976931596001365),(1481,12953551029),(1482,408356786708674301568382375699105685045252),(1485,1531277205727518740),(1488,1720497661725851761),(1489,3023157),(1490,77380144655278989489995934),(1491,1720480069539733563),(1502,545000433681702953),(1505,14093884494345543311407),(1507,14093884494344469569567),(1509,111225861386506744799698985),(1510,71282711373523995596903145915006730244),(1515,13909394535608566325298),(1516,18858123326),(1517,1441187618846269481),(1519,15975173134247400906777),(1520,175926223003679),(1521,66528037314601),(1525,9445602264933595349041),(1527,21476343873),(1535,4612100396326310027289),(1538,56494339996465087726966928866201993232),(1539,141303418437728),(1540,141295700803680),(1543,175926222856209),(1549,175926222889001),(1559,990910679573168328),(1560,140754200232129),(1571,176480005865580),(1578,35667370430753820887367750),(1579,117659892261016),(1589,35666780080896418228256788),(1591,139104932790465),(1592,1261112361616613396),(1593,140754468438109),(1594,1153058408100339905),(1598,1153060607526346940),(1600,1153058409979388057),(1601,10330505473189956788249),(1604,1139531116745236628),(1608,118761551593565),(1611,175929444278289),(1612,14093884496544566878295),(1619,1148554808674230453),(1627,12101573066945483841544),(1629,1121514518205628585),(1630,15237582629114894729310),(1631,1135028610454421532),(1635,563017030140936284),(1636,141303955193920),(1639,208915598811243),(1640,572025878663061589),(1641,1121513418694000809),(1644,9445881520547897548984),(1645,963874786211250328),(1646,93089243672380336876158980),(1647,1788098380413829145),(1650,140754200436905),(1653,1148554808472903833),(1655,14611532742964030554209),(1656,208915598630941),(1657,208915598680155),(1660,210562987049052),(1668,208915598762029),(1669,1121517267924459668),(1672,206716307161129),(1673,25233924137),(1675,626470506403655686489848053916),(1680,7969754636151153696904),(1682,176479736864788),(1684,572025880273846376),(1685,4612231007312170688537),(1687,119309360898197),(1688,544992733073653796),(1691,1711437685778554909),(1700,140203907358895),(1711,4612235504316674449433),(1713,9187433411344698343468),(1714,12483272827),(1715,12953542840),(1716,1711437685778685997),(1717,963874786211225752),(1720,37783433354947741056475161),(1721,140754603065531),(1722,14093884498194169970782),(1723,1507487),(1728,9335016377732713349272),(1731,563003285439946777),(1732,963840146829746249),(1734,1153060607593242805),(1739,1144036915731415198),(1741,139104126631980),(1742,12953542825),(1744,1153060608667246805),(1746,3579060210200035606557),(1749,4612235505416387403796),(1752,1711436585461620813),(1753,3173047162755119988752),(1760,1531274456545304595),(1762,1788098380413829149),(1764,1878069770264682516),(1770,140754468577468),(1774,131954817966121),(1780,16711688379),(1788,680110071165952020),(1791,90673421260580225223573545),(1793,9445854468162129985712),(1794,136905372795073),(1797,106115020071065),(1798,1153060608667033787),(1799,572025880273756189),(1809,12617949337),(1810,1387137825308483604),(1814,1121514519010189333),(1815,1153058407294967961),(1816,4169401060404647960624),(1822,16980123835),(1823,544992733476331540),(1825,12953551035),(1829,21476401217),(1834,12953567401),(1835,1585329197751697425),(1840,623997043549228555283837689877),(1845,136903493492905),(1848,1153060607123480733),(1849,235855377801236),(1852,940872212958121492494395097104),(1860,140199075192976),(1861,136903762026592),(1863,9445872496856035664072),(1869,141304358969440),(1873,12102005421855090442248),(1874,1153058408301600921),(1875,106114550341785),(1878,14429790361),(1913,175930383802399),(1921,4612231018859996028987),(1941,66524815925289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180c2e8c0191055 0xd321adc35b0c36 0x44378e890416 0x167c1ad862b1056) (w 0xc6b180b08417 0x2c21a6c93d0216 0x20ac1a6879f0c22 0x82c49e810b0c1e)) (q (w 0x2c40e483468163 0x944105810b0b3e 0x42e085860c8163 0x42c1348d2f0d8d) (w 0x18ac41580b1127a 0x263409d86de8163 0x95c66c410b84ae 0x352413786b48277))) (q (q (w 0x15cc70241c98c16 0x4ee305813a8417 0x42e09d860b0215 0x42c16c820b0391) (w 0x4ee0e1833c8217 0x1764128873d0b59 0x16b20e4c10b0c16 0x182c39e810b0836)) (q (w 0x1f62105c60b0b66 0x82c08585ad04e2 0x3a2c0124269877e 0x974305879f0f2e) (w 0x20ac2cf810d04d2 0x82a012c20b0216 0x9e4029420b84ba 0x82c30585fd0956)))) (q (q (q (w 0x23c42c78c5480a7 0x4dc1988113120e 0x3a2c2d6411389ee 0x2892134c10b0416) (w 0x7a40ca869f1122 0x1934391427982ea 0x2ad43df434788e6 0x1e8c41d8027068e)) (q (w 0xec410e82690b5a 0xb8c57782e91032 0x201c012820b00a6 0x9609d810b0392) (w 0x107408c810b0b59 0xc4274053867a 0x25402041198f52 0x241c1a488b28083))) (q (q (w 0xf43c280911162 0x9e2048c44b084e 0x14ac41d84f7004e 0x17c4085882b00a6) (w 0x167c3d18267100e 0x182c672810b1056 0x182c1fd808c8277 0x15e44a4408d80a6)) (q (w 0x14c012808d0276 0x20ac3d1803b0c16 0xb8c1e3403b8216 0xec40c80790c16) (w 0x23c468486ce8077 0x264045889111b6 0x43460d8b770da6 0x32fc73040798b3e))))) (q (q (q (q (w 0x9c1e6811314ea 0x201c57b80791082 0xa1a03cc59f021a 0x1e8c1028079078a) (w 0x35cc2fe8537091a 0x20ac3058ce505c6 0xec02980250216 0x2c33c4079877e)) (q (w 0x13dc0138331003e 0x9c554809910aa 0x206441d8807043a 0x331c7168aa88017) (w 0x21b42e0883b004e 0x1d54459401f843a 0x74c369850d1122 0x10fc53385c105ea))) (q (q (w 0x99c2e08cc7089e 0x167c03c881919ca 0x942a9810b1056 0xeea046c5370c16) (w 0x23443641138e1e 0x2064029801f0016 0x33942cf826700f2 0x94085882b0c16)) (q (w 0x1a22005c03b100e 0x10b409986eb0e2a 0xbd40e9827b0daa 0x1f4459401f8b82) (w 0x25410e86d31122 0x23645083ca80fb 0x12343618b61003d 0x2aa4045809509ee)))) (q (q (q (w 0x7e41d821d004e 0x1b444598be10691 0x2aa4045801f0d6e 0x2c436883b004e) (w 0x206410e80530076 0x167c403826700f2 0x42c415860b19ca 0x5d422f82268017)) (q (w 0x2e00587a2803f 0x9440bf82b30469 0xec085800b0162 0x2e08585ad00f2) (w 0x2364424403b8676 0x1e6005860b00a7 0x4ce005860b14d5 0x4dc2e0844b0eb5))) (q (q (w 0xed440c821d004a 0x2c099840910aa 0x1554005413b80f2 0xabc57b807e82ff) (w 0x1efc018836515b2 0xed430588190142 0x2c099840910aa 0x5fc09d886d00f2)) (q (w 0xed410e8137164e 0x4cc204885500f2 0x194203fc8190016 0x1af43578dff04ee) (w 0xabc2ed88f10a2a 0xd9403f8ad908da 0x1f642e987bf0062 0x215409d886d02fe)))))) (q (q (q (q (q (w 0x206410e81330812 0x2c085882b0c16 0x9601d8079004a 0x9440380df0015) (w 0x2e44437400b8c16 0x20ac28882a1004b 0x212442a800b0032 0xc636383a90812)) (q (w 0x144201dcc811075 0x20ac0b887bf054e 0x941988b1b0926 0x217203cc00b10de) (w 0x215203fc00b043e 0x1fc58d882b149e 0x212201dc03b00f2 0x2364428407994e6))) (q (q (w 0x167c03c882b0002 0xc4403803b0016 0xc431280d48063 0x21ba018c00b0b3e) (w 0x37a440c403b8016 0x167c00580d480f3 0x37e10187d880ff 0x28142bd814909b1)) (q (w 0x51c01c410b929a 0x293c25b403980ae 0xec426c84cf0866 0x42c33f80390016) (w 0x9bc4a686e30b6e 0x106c24e8c8100fe 0x42c33f8af90062 0x1fc13786e30b6e)))) (q (q (q (w 0xc424e841b1902 0x745c580d28063 0x303c1b786bf145e 0xbd417d81cb004e) (w 0x6600580188073 0x16c203fc52110d9 0x20ac312810b8a02 0x5d41e641338032)) (q (w 0x177415088070277 0x1c020a3c6250526 0x1efa0a4c2a715b2 0x154c3128149028e) (w 0x201a0a3c0310f46 0x51c295813b00fe 0xc43d181331076 0x20ac31281490f7e))) (q (q (w 0x1fe43685530032 0x21b403f8aa30fb1 0x189467287d880ff 0x201a099c0191056) (w 0x2c410886271442 0x4ee00c882b0c4a 0x20ea0a3c73d1091 0x6441586250216)) (q (w 0x4ec55988068217 0x140c3ec80270162 0x2bdc53a413b8216 0x357c3df4149813a) (w 0x17cc42a8621076a 0x9c09d8149100e 0x20ac31285030fb2 0x1fc01d85bb0032))))) (q (q (q (q (w 0x20ac31285b10216 0x20ac31281470032 0x44c395413b8032 0xeea089c393073a) (w 0x44c39841479542 0x51a089c33111e6 0x1afc227870f0dde 0x87447881730d6e)) (q (w 0x124c2cc880702ea 0x1cfc2a285490662 0x3344424414789ee 0x100440c81470fce) (w 0x151408987bf040e 0x1894249873f0a92 0xec2cc807f0276 0x13dc01380191056))) (q (q (w 0x1efa089c10b0266 0x16ec6634147853e 0x1504424844b0076 0x20ac312811310aa) (w 0x52609d807f0032 0x357c066858f0375 0x248436185bb012e 0x37043c187330ef2)) (q (w 0x112c213877f0e12 0x3341bd87be819b 0xebc0a48819092e 0x15044248d87100e) (w 0x1664099811310aa 0x1fc00c882b0c4a 0x66085813b0076 0x6600c80310f45)))) (q (q (q (w 0x2c2cf825701a9 0x236c0d6400b8032 0x62c4e34019920e 0x4d409880cb0ec2) (w 0x264c37888b28063 0xee10e889f0b82 0x1fe684863d01ed 0x33605c8089019d)) (q (w 0x133c26b84a10849 0x133c18e8ea281ef 0x342085c3f705e6 0x3a6c30b40898112) (w 0x44e10e851281a3 0x3a9c16a81ff0625 0x4c612a82a50b3a 0x166a099c4a306c9))) (q (q (w 0x25343a2413b8c52 0x333c0518a588293 0x6e3cd801b0046 0xd0a011c5931785) (w 0x14540df40a38736 0xfdc1a2833482e3 0x234c62b41738d46 0x62e2dd8c9882ff)) (q (w 0x5ec22e80fd0c85 0x22cc4c98249035e 0x1da446d8773120e 0x6b620585f281fb) (w 0x17620dfc4fd0d75 0x382c3df41c98816 0x98c1ba87be83a7 0x81e23a8116840b))))))) (q (q (q (q (q (q (w 0x6fa0b1c1630f7d 0x1d0a0dfc1ed0a3e 0x56c054872515f2 0x87e37b8d6a8417) (w 0x92618683070481 0xd200dc8db0035 0x236c1b78ccf1b62 0x7d417d86d31122)) (q (w 0x8742e0875684cf 0x9de005886a84d3 0x3cc076802d09fd 0x11cc3df402d8d3a) (w 0xa1e73887be84f3 0x1efa149c2a30f7d 0x19942b340a98152 0x1de43c088c70dfa))) (q (q (w 0xa7e278853f0b32 0x10ec22986690f7d 0x1de4490818a8543 0xf1440c89930567) (w 0x21ba16ac51f0542 0xb543df42b38566 0xb5643782b31a6e 0x21bc2dd82b30b9d)) (q (w 0x215443482a105aa 0x2c43442a18016 0xb5610185088567 0x12e41378a230541) (w 0xa8642485cd0016 0x167c0008ea51049 0xa8446c82a110de 0x133c6cb84d88543)))) (q (q (q (w 0xa842058ea485e7 0xc3623986688543 0x2122150c2a10ba1 0x21b2150c2a1082a) (w 0x212415085d107de 0x27c04788a28543 0x21b463785d0811f 0xcee6688856863b)) (q (w 0x20dc2498cf90315 0x2c6c4844b107a 0x25120c5c00b0676 0x112c2dd839b0d4e) (w 0xacc41d853f0b32 0xc7443783350316 0xb542db418b8542 0x20ac005826f0816))) (q (q (w 0x21bc0c5859f0002 0x21541378a228317 0xa841378985004a 0x2ec14f8926804b) (w 0x2ee0f685bb0a3e 0x20643df821d0389 0x1dc24d82b70546 0x13ac2dd81c9100e)) (q (w 0x102c2dc86490fb2 0x177a03bc2b304de 0x71615282070b0a 0x62c012840b1c5d) (w 0x2152012c59f01aa 0x1074005883b04d6 0x9601284090836 0x16ec225851f0979))))) (q (q (q (q (w 0x2154436839b0926 0x5743df418b9076 0x72620087be82bb 0x195a103c50f0ef9) (w 0x9ae21185ab1a2e 0xa7e012841d194d 0x19fa068c0d10049 0x181c38f42a1940a)) (q (w 0xc76355886e85ab 0x20ba056c0ad0f7d 0x5a4418433b8002 0x3bc3c241698ffa) (w 0xcf628f844b0bae 0x7c17d858d188d 0x6d644881b48687 0x75c02383990ac9))) (q (q (w 0xac2023c641039e 0x16ac0b982c30462 0x1a6432682e31092 0x108c294852b06ca) (w 0x21220b9caef00b2 0x5ce21181730be2 0x59e0b3858909ad 0x5ce577842302e6)) (q (w 0x5cc00181670f45 0x199a0b3caef0846 0x15c2a985db1196 0x193417184230b12) (w 0x1640b3858909ae 0x108c2fe842315de 0x1641d88af080b3 0x12cc1d240598846)))) (q (q (q (w 0x1642518a0300b2 0x128c232828a80b3 0x16602c842306ca 0x11d41d241678a52) (w 0x4cc221816700b2 0xd9202cc6e70a52 0x13d43ec4133874e 0x5ce01f884882cf)) (q (w 0x108c39c41d79056 0xa2e1b285290463 0x1641a2c1d710dd 0xd362c982e6868f) (w 0x164c41589e51031 0x164437800b0676 0x108c14584651b1a 0x21bc1fb81d686b7))) (q (q (w 0x134c03a816c86df 0x14ac158810706de 0x16421185db0bbe 0x1194250843906b6) (w 0x177a083c0c90516 0x10e421184d30242 0xdbc14584650942 0xfc2083c059020e)) (q (w 0x41c3d180c30806 0x75a083c28b0942 0x13441d581219d1e 0x21bc211828b08ca) (w 0x484437416d80b2 0xf5416f80d68243 0xbcc34e834504d6 0x108c23281210756)))))) (q (q (q (q (q (w 0x1e8c083835b00b2 0x35e145816d094a 0x1e8c06b82d10689 0x11942ed40d780b2) (w 0xf540928684820f 0x3241a385ab1d1e 0xa2c232835b01ae 0xb0414340d78846)) (q (w 0x201a090c8071032 0x123421c80f50d82 0x1b0c490812101b6 0xd6c2c98a0d0ece) (w 0x108c00584650676 0x35c20787a30516 0x75c415805910de 0x2ba06bc05910de))) (q (q (w 0x119406b8a0f137e 0x169a057c4230516 0x15d4448876904ca 0x1c4c14789bf0f7e) (w 0x35c02c886f0b26 0x2bc16188070846 0x119406b8a0f0f46 0x2c43584230516)) (q (w 0x166c2078e8e815f 0x108c1458465015e 0x12ec06f40af81ae 0x111440c40db843a) (w 0x108c2cd883b01b6 0xa2c23280d70eee 0x119406b8a0f100e 0x2c435828b0846)))) (q (q (q (w 0x11944de80d681b7 0xc82090c4230516 0x2124403816715ee 0x119406b8a0f0eee) (w 0x1e8c057828b0846 0x164437859301b6 0x25c04a8800824b 0x19bc10c86ca812f)) (q (w 0x108c06b8059042e 0xffa092c12501b6 0x108c1d581250942 0x201a092c28b08ca) (w 0x38943e9416d8a86 0x1dcc483816d1002 0x9920b6c0970b4e 0x193c2be4219824a))) (q (q (w 0x283c04b85a70ee6 0x1e8c507877702da 0x1efc02c886f0b26 0x36c07b86310242) (w 0x4941458465015e 0x86406b800b0846 0x94c0b3816c812f 0x283c3bb81570996)) (q (w 0x4843df85930846 0x16443780db0f46 0x15dc1458465015e 0x38f404b80d70462) (w 0x1b2c0b6409781ae 0x35c507877704ca 0x2bc145842308ca 0x21bc2c980db0f46))))) (q (q (q (q (w 0x49409087bf00b2 0x129434540f7812e 0x108c0058a050612 0x2bc06b828b08ca) (w 0x2be407b412181b6 0x3de04b812101ae 0x15c1d8816b05e5 0x109406b80590846)) (q (w 0x49400580db012e 0x3dc2ef4057815e 0x15c145842308ca 0x133a02bc00b10d6) (w 0x122202cc3b102c2 0x1124500409784da 0x11ac3df40af812a 0x164c18585a481b7))) (q (q (w 0xc343df40f78b76 0x4961bb8a488243 0x28320abc46d0f7d 0xea0b0c5810d2e) (w 0x5b6361890711b6 0x16d210cc0a108ed 0x8c627a8ddd0016 0x172a135c77f150d)) (q (w 0x27ea145c24b0c52 0x1abc5ca42c1961a 0x10c0dc83790d7a 0x7b410e8049144a) (w 0x6e628f82c08087 0x4dc25a81bb1b65 0x4b43df42c1843a 0x201c0a18a8e825b)))) (q (q (q (w 0x21242c9894d02c2 0x15c43685bb03ae 0x21244a681608287 0x274c06a416183ae) (w 0x10f424840d590d6 0xb7e04a8e2485a3 0x25404e84e90f7d 0xc2e10187a285e7)) (q (w 0x206212fc25f100d 0xbbc179823d1b3a 0xdc3d0425f84be 0x94c3c881a70d1e) (w 0x14542b040378412 0x21bc3df825f006e 0x94c6ce81db0aea 0x1dbc37e8773120e))) (q (q (w 0x20ec3d181370b4e 0x21bc1728854806f 0x4dc2c98597100e 0x2124151820a834f) (w 0xf6c213843b0f7e 0x1da446d81a71326 0xcc29d835c83b7 0x1f6420e85070ae2)) (q (w 0x82e3ca8a0710d6 0x16b44b8895310d5 0x2b34275853884bf 0x21ac09c80b112d6) (w 0x1f640fa8be305ee 0xe44105880704be 0x1d443b489b31246 0x8341db86d30e5a)))))))) (q (q (q (q (q (q (q (w 0x16b4424845310d2 0x10bc02a41399056 0x18d40be808b0d26 0x21ba02ac2bb057a) (w 0xb8c437420b894e 0x7f66bb81fc841b 0x97e50384610da5 0x22f2151c1370db5)) (q (w 0xa5c3df42bb83d2 0x112c4fe840c852f 0x16943b488070026 0x4e2ca88490896) (w 0x1efc34682af001d 0x543cd88b10f2a 0x1dcc48387691152 0xf9a007c1370b4a))) (q (q (w 0x14c40cf83b5009e 0x1ea409b82590ae2 0x13e3ef870f0006 0x21a400783490d1a) (w 0x22c45f088b30ece 0x1da445480150f36 0x16943b9890711ca 0x212401f886f026e)) (q (w 0x22c431e81e6801f 0x1da445480150f36 0x4dc2d28773120e 0x21ba007c00f1092) (w 0x5431e419f8b8a 0x4c00780f8802b 0x212440387950f7e 0xb96403813706a2)))) (q (q (q (w 0x1c2fe82e31031 0x21240cf82e510d2 0x4c403800f091a 0x26a2007c01310da) (w 0x39e12c857101ce 0x1a3440f80ef0fbe 0x241c45883e50f36 0x1ea409b85a50ee6)) (q (w 0x1e6c00a42e38006 0xf1440f801583ce 0x241c45887950f7e 0x16943b488a90ee6) (w 0x156443782e3026e 0x4c403800f10d2 0x1e6c1a442e39092 0xb9640f88b317c2))) (q (q (w 0xbde42487950e09 0xb944728be1009d 0x22c43b382f7103e 0x4dc2d28773120e) (w 0xb8c0098849100e 0x207c073816e809f 0xfc3cd886f0d1a 0xc3d4804f07ca)) (q (w 0x1dcc48388b10026 0x212440381370b4a 0x1bc1734013801e 0xfe09b82270e36) (w 0x2f429e857115ed 0x1c3c01f86390ce2 0xf9400187a30ece 0x16943b989070f36))))) (q (q (q (q (w 0x15c43ec403f826e 0xbd409a853d009f 0x1d9c387803f1836 0x4dc2d287731162) (w 0xfe42480030f46 0x21243ca88830f7d 0x21a2037c8070026 0x1bc08a80f9002a)) (q (w 0x22a43b989071162 0x67c09b85a50ed2 0x1e543df800f007e 0x3e0098849100e) (w 0x164c0c882c50bd9 0x105c43740138b8e 0xfe23d8116802b 0x1dcc483864f0791))) (q (q (w 0x4dc04a85a51a4a 0x4030886e80df 0x1e8c2ed87bf00de 0x12c1b2852f08f6) (w 0x2f6745874e8097 0x320c41d84110319 0x1efc50386d50cfa 0x3546cd886b055e)) (q (w 0x12c234822505de 0x1e8c000886f021a 0x39c0308da081cf 0x12e025800110de) (w 0x1860ec806f0f7d 0xf1440c80551165 0xf2404c80950f7e 0xbd4327890717c6)))) (q (q (q (w 0x4dc2d287731162 0x12c030852b10d2 0xc42480c90f46 0x35a40f889348097) (w 0x1d2404d88b280ab 0xcbc1e2881911ca 0x16943b988b1120e 0x18603787bf026e)) (q (w 0x26e06284a907e1 0x1b6a062c1e100c1 0x21a40f8813710fe 0x16400240e780c2) (w 0x164378c090c6e 0xbea02cc3b90055 0x1645b540f98782 0x18407c81ef026e))) (q (q (w 0x39c2a9800515da 0x212423980c51032 0x1603787bf0006 0x20ec2a981cd09e5) (w 0x21241fb88550586 0x236c68488b10006 0x184015874b0ed2 0x142d28773120e)) (q (w 0x121a002c5e5026e 0x152a02cc86910fe 0xb9c17a85eb03de 0x16ec56a89390852) (w 0x154c002886f0dc2 0x1bc0158d0900b2 0x1d9c490800300c2 0x236c3b989071162)))))) (q (q (q (q (q (w 0x1609b85a50ed2 0x7c42b1853f10dd 0x21a443f855b0a2a 0x21b406b829b0bc6) (w 0x16943b786fd000a 0x212409b82ef08e6 0x18403787bf0006 0x21b2002c0c51032)) (q (w 0xf2404c807f027a 0x236c39982f5065e 0x21a445889070c9e 0xb9c3b987690ee2) (w 0x206400285a50436 0x1bc3df8137018a 0x128c437400580c2 0x1b4c6488dc88057))) (q (q (w 0x21c437810d140e 0x1400080031092 0x2064020870480b3 0xbec5bb8b690da6) (w 0xc42480591d16 0x21bc08681f5010e 0x1443580050002 0x186002886a80b3)) (q (w 0x184005805910d1 0x21bc018810c80b3 0xbec33d80050002 0x284c02086d305ea) (w 0xbec17a8c0f03c6 0x21bc08680410da6 0x206438280050002 0x4437810d16ee)))) (q (q (q (w 0x3a2c1eb4031800a 0x2124018804190d6 0xc600280590006 0x16400180411091) (w 0x1c6c6774041800a 0x1b4c2c6851b11b6 0x7a460d801f0686 0x14000886f021a)) (q (w 0x1efc04c8819078a 0xc60208031012a 0x21bc0868bdf0f09 0x33a037c0050002) (w 0x2d4517827d01fe 0x90c35f850f0d0e 0x9cc3a4893f0cc6 0x614064822505de))) (q (q (w 0x2f6c5f08c0f043a 0x14000886f021a 0x20f401c8640818b 0x2c0d8841110ae) (w 0xae404686c5018a 0xbd46078be117b6 0x7c2e08a0705f6 0x14000886f021a)) (q (w 0x113c44f8cf3043a 0x1bc4c9843b07a6 0xc42480590062 0x2394133807c8073) (w 0x1b4436986c31122 0x14000886f021a 0x113c44f8cf30b82 0xe202cc06f1326))))) (q (q (q (q (w 0xc403780591572 0x1413b40318082 0x2f407185088073 0x4340c280390062) (w 0x18474d8e8b0b5e 0x14000886f10da 0x21a2018c0031092 0x434435800b04ce)) (q (w 0xc4002800110de 0x291c3df403190da 0x21bc08680310096 0x206201cc0050002) (w 0x18430189cb1166 0xc424803908fe 0x306c369889102ea 0x21bc018804b021a))) (q (q (w 0x296a001c0050002 0x6a002c44d0d92 0x440be401b9122 0x79c11482270d2a) (w 0xc610e88b1120e 0x109c3c1873314b5 0x125429840398896 0x22444aa8ae111ca)) (q (w 0x4dc36886d30e1e 0xa2020c3310006 0x1afc3778cb7135a 0x325c0f3865507e6) (w 0xe6c10e80030082 0x33ac0124029876a 0x12e2cf86f88083 0x21aa02cc06d0705)))) (q (q (q (w 0x8dc01240618162 0x1be0e3802480db 0x1012012c4e50049 0x1064311407d82a6) (w 0x2f610b838c811b 0x68a062c3091c85 0x10641e840d78a32 0xb612c802c81cf)) (q (w 0x1962051c4f90145 0x2e404240f98b2e 0x2e62cb8246810b 0x71207fc4f10935) (w 0xd34000410d8592 0x260018008822b 0x208bc59309c1 0x10ac0c14135870e))) (q (q (w 0x5be2cc8180827b 0x21ba0bac5930c8d 0x180c437417d8c1e 0x60e304886e8303) (w 0x21ba0c6c60510dd 0x17dc43741918c26 0x68e2a6886e833f 0x21ba0d8c2d910dd)) (q (w 0x12b443741c585a6 0x736175886e838f 0x21ba0ecc2e910dd 0xb7443741e185b6) (w 0x8961af886e83cf 0x21ba113c4ab10dd 0x17ec43742378bfe 0x99e2fe886e848f))))))) (q (q (q (q (q (q (w 0x21ba139c5f910dd 0x179425b42d38c02 0xb6e2f284dc85b3 0x1efa16ec5e509b5) (w 0x40c3df411f823e 0x41608287be8207 0x1efa171c4810f7d 0x1443df42e588fa)) (q (w 0x29e05387be80a3 0x1efa153c2a70f7d 0xa6c3df428d851a 0x56e0ad87be8537) (w 0x1efa0acc1590f7d 0x1343df415f82be 0x53e0a787be809b 0x1efa0a6c14d0f7d))) (q (q (w 0x5443df42e988ce 0xabe15787be82a3 0x1efa094c1290f7d 0x4ac3df4127824e) (w 0x42608781088257 0xac215ac10f0569 0x54402e410f821e 0x17ba03ac4d300ea)) (q (w 0x414142415194be 0xa16106827e820b 0x91a158c1d90481 0x97403742eb8a6e) (w 0xb4e10682d285ef 0xa0a186c20d0481 0x9e41e943218206 0x834123433b8152)))) (q (q (q (w 0xd1606d83d48687 0x4dc245801b0ed1 0x48620781208037 0x4aa035c06b0651) (w 0x82c1f84329809a 0x1cc11f434787ee 0x1d940cb80c11a42 0x1782039c4130066)) (q (w 0x1782171c2a705c6 0xc2a1a4c2a702ae 0x25a42d2430b8012 0xd6e0d88246869b) (w 0x8da1aec1b104cd 0xc6418084c90346 0x17211bc6290362 0x2baa0f0c1e703c2))) (q (q (w 0x21b42ca835f8876 0x14d403080570a2a 0x99a030c0570716 0x14541af436f9c96) (w 0x118c57d435f8b2a 0xde6130867e86eb 0x9ca1bdc20b0e75 0x8643b442738866)) (q (w 0xd944038a4105d2 0x21b441d884900c2 0x9dc1c5805706ea 0x301c1398afa85d3) (w 0xeac6038afc84e7 0x9cc2b6856b05d2 0x1841ae816886eb 0x10cc231827700ae))))) (q (q (q (q (w 0x462030cc0706ea 0x118c073806106be 0x9cc0d183750866 0x9dc02b8c0705d2) (w 0x2cec02b886c80c3 0x18413b85150876 0x95415682a080c3 0x281416c823681cf)) (q (w 0x46626c82ad0866 0x15fc21982d9033d 0x4b20b4c06109b2 0x21c525419f8712) (w 0x40b385a8846f 0x9de17082aa84e7 0x2cf443485151795 0x5cc00080570d5a))) (q (q (w 0x1dbc37e87d904ee 0x208c40c42ab84e6 0x2dc16e82b9057e 0x42cf82ef0aa6) (w 0x7a46cd876c816f 0x206440782f903be 0xaac56b87d9016e 0x9dc13987731162)) (q (w 0x295c0e840b790da 0x93411a829503a3 0x1f6205bc86d016e 0x280c16e42738f26) (w 0x4d402742778bbe 0x5cc1df83dd0ed6 0xbea027c0b7100e 0x124c2c982f50c5a)))) (q (q (q (w 0x1dc439987671242 0xf0c3b988b11de6 0x9dc2f142958002 0x22bc05483450536) (w 0x13c14a885484ef 0x74413b80b7100e 0x5cc000859f0826 0xc403404f85de)) (q (w 0x13e05b804f0f46 0x21a440c82bf0a39 0x27820e8c00100ae 0x21c43f8a3b0b1a) (w 0x1e6413f8c890572 0x15c43f42778532 0x29e400042958002 0x7c414a86da8557))) (q (q (w 0x21a40e8880704ee 0x13c161805708e2 0x405b859302e6 0x20641558276809f) (w 0x1e8c207847112f6 0x21fc2d181730006 0x21a4000859300ae 0x3642b841d180ae)) (q (w 0xa1c05287d904b2 0xc3d18173000e 0x20642c985a50ee6 0x792052c0010cee) (w 0x29443482dd06a2 0x74441d86771032 0x164c2cf817305de 0x67c19d40a58002)))))) (q (q (q (q (q (w 0x13c0528806833f 0x3372027c86d016e 0x29609b81bb03f2 0x2de0d882250631) (w 0x9c05180e513dd 0x39643f886a8147 0x24e0498a310b51 0x7463bf84eb0ca5)) (q (w 0x874472803b0239 0x1dcc48387670d86 0x4763b488db19e6 0xd9213bc18d0ebd) (w 0x177c0abcdd502ae 0x29c05685ac852b 0x9cc5f1886a814f 0x13c13b88690162))) (q (q (w 0x388c2d640ad90da 0x392c0d2427385de 0x22c448b89d910aa 0x20644c987850efe) (w 0x9cc1e7829108b2 0x2b417788490b5a 0x234c139c0b110d6 0x24c066863c84ef)) (q (w 0x1dcc27a86410c9e 0x16940f181f3057a 0x1f642cb8a8d153a 0x21aa049c0b110d6) (w 0x2b43ec80b10cbe 0x302437a883a819b 0x2b5c11b88690416 0x1dcc458864f140e)))) (q (q (q (w 0xb54066843b1a26 0x24c42a83f70fb2 0x21ac056819b04e6 0x24e13b87a30162) (w 0x344c3b988b100e1 0xa44058886b0fb2 0x8ea038c0931032 0xbbc03883cf014e)) (q (w 0xae45ec80ca80e3 0x5c1228241016a 0x2ac3d181fd032e 0x9cc1268a2b010e) (w 0x29c462407180e2 0x29c515409385de 0x7a450f40ad85de 0x1c456680ad0fb2))) (q (q (w 0x32e2e0886b0016 0x32c40c82231065 0x29e43582ef014e 0x21b436e88af01a9) (w 0xbbc04985ad014e 0x1c405681888127 0xb941b240938126 0x21b2056c0db014f)) (q (w 0x83412140cb915e 0x24c0cd80ca819b 0x62403840cb8c0e 0x21a404d841e8313) (w 0x156038804f00aa 0x236c17a89d500d1 0x1dcc3b488b10c9e 0x4545068367088e))))) (q (q (q (q (w 0x21c02a8c2f15aa 0x32c03883f70e3e 0x24c027819b0312 0x1dcc031876880ab) (w 0x2b54506845b088e 0x24c02a8855151a 0xf5202ac04f00e2 0x2ac1ef885506c6)) (q (w 0x32c04980550f46 0x30241334055809e 0x21b40c6826680c7 0xae443480630336) (w 0x1b5417d82f503e2 0xfc405a80cf0cfa 0x9946fc83f480d3 0x21c03483f9066a))) (q (q (w 0x24c46987a300e2 0x6341b7406980aa 0x29e43b988691162 0x66c43682650b52) (w 0x1c40348aa50e3e 0x1a602a80930196 0x21a41d0818d0bb5 0x66c43688fd0137)) (q (w 0x1c4034820b038e 0x15602a80cb0126 0x15602a817f0311 0x1542d6824f17dd) (w 0x27643b988b105de 0x32e511885480d3 0x1542d6824f00d2 0x1d4c435405585de)))) (q (q (q (w 0x107441d406980aa 0x2124363844d14b6 0xb2c436806f0302 0x1b4c36c88db0e66) (w 0x24c03880d100d2 0x94400588690002 0x38c2034c05510d6 0x13ac41d86bb134a)) (q (w 0x6044a488cd0822 0x7c400082cb10da 0x154435800b10d2 0x1cf2037c09300e2) (w 0x236c37e806f0b0e 0x16b417d86d30dae 0x7c400082ef00d2 0x944038800b10d2))) (q (q (w 0x20aa02ac05510d6 0x1c62034c0550a42 0x13ac208883b0736 0xed465d885480df) (w 0x21a4496870b1076 0x4043d140718016 0x98c0d680d110aa 0x1a443680551056)) (q (w 0x29342b0817c8127 0x62c18e411584c6 0x1e8c14f883b022a 0x1c2437e809300e2) (w 0x11642ea877f0f02 0x2b3443482631092 0x17040a3800b0162 0x15441582891032))))))))) (q (q (q (q (q (q (q (q (w 0x20ea038c06910da 0x2b34434892d19a6 0x1c43a680938016 0x20ac13189c1028e) (w 0x2c4034886d00aa 0x14fc0be85b280e3 0x45620884f10ac6 0x21541cb80bb02f9)) (q (w 0x1e8c08a88490202 0x1bf40df883b053e 0xb2c3bf87810e12 0x2b3402a882b04c6) (w 0x2c403887d903da 0x1a4436800b10d2 0x1c602a882b040a 0x51c40c85c11ae1))) (q (q (w 0x21240d688550512 0x2b3406887a30e7a 0x1a4436800b0162 0x20ac13180710816) (w 0x1f62034cb5500aa 0x21ac31f81b115ca 0x20ac145886900d2 0x1dfc48b811b00aa)) (q (w 0x2b341b58819113e 0x1c602a882b0516 0xc4c18a81ff0c61 0x15430a882a8163) (w 0x20ac03880b10f3a 0x1dec2e4407180aa 0x2ee3ce814f02be 0x164c1b588190e2e)))) (q (q (q (w 0x21ac03880551056 0x154415831d00d2 0x53c5028acc81a3 0x20aa080c717112a) (w 0x20aa08ac055063a 0x206208dc05506d6 0xc4c18a811b0202 0x34403880551056)) (q (w 0x1a443581150b26 0x57c54a8acc8203 0x20ac57c8e0f112a 0x164c068807100aa) (w 0x404034886b022a 0x346166881880e3 0x154415810100e2 0x20ac707814680e3))) (q (q (w 0x406034886b00aa 0x114c663848d06ba 0xa2440c85c1028e 0x46e02a882b00e2) (w 0x85c18c816b0ec5 0x5ae02a882b0fb2 0xae417f817515f1 0x236c23c886902d6)) (q (w 0x51c14e85a10ed2 0x15441582891032 0x5ae034886b0b26 0x5ac275819910fd) (w 0x21ac02a882b0fb2 0x45408d807100d2 0x15fc29b811682d7 0x1a142688309091a))))) (q (q (q (q (w 0x34a08bc3ab0586 0x8ca0bac2ff1232 0x4c010893f058e 0x42c42a808902ee) (w 0x45c41d802702ea 0x193c35286ef09ea 0x145428d8acd1242 0x10ec22d84471092)) (q (w 0x22543b387730ee2 0x5ac5068ad50cd6 0x1a443581150b26 0x20642e08147053a) (w 0x15441580710512 0x2b3424f40138236 0x40c02e402190d2 0x4045c940718502))) (q (q (w 0x22602a882b022a 0x18a414e8acd1a51 0x894034886b046a 0x15441580130112) (w 0x18a4034886b10fe 0x15441580130112 0x22603480e48027 0x14617280510259)) (q (w 0x40608181631749 0x154415824b0025 0x40e0d8882a8027 0x1a443581671589) (w 0x1542c1882a8217 0x42a08bc0130f46 0x69442a84930982 0x56c085c4530406)))) (q (q (q (w 0xde408a82610622 0x1e8c02a882b022e 0x42c0a3411b8026 0x20ac08b83790236) (w 0x45400987a300aa 0x24844e6812e8217 0x74c3d141178ef2 0x46e02a882b0026)) (q (w 0x4c3d181171571 0x42c15c81150b76 0x15441580d10236 0x5a426740d18216) (w 0x10641188142822f 0x288c08b412f881e 0xb5c17e83b1025e 0x1a4435851115f2))) (q (q (w 0x18a4085811504c2 0x4c3d180d1129a 0x1e8c06f80551056 0x34602a882b0026) (w 0x42e02a83691055 0x98446d821303d5 0x34443480551056 0x42c055884908b2)) (q (w 0x2ae08d80130f46 0x2ac3b480890b41 0x20ac00987a3034e 0x1a443580d100aa) (w 0x4c4b9886c8027 0x20ac12580551056 0x1854058401380aa 0x2c8440340558f3a)))))) (q (q (q (q (q (w 0xe5c42a40698026 0x21a41c0883b1b4a 0x1a4435800b04ae 0x176c23488490142) (w 0x201c1478819043a 0x177408383490026 0x4c1a788068113 0x10841f5897c8157)) (q (w 0xe6c25f40b18a9e 0x215439683971076 0x95c4348da50cda 0x11d4055886b0016) (w 0xd742ed848d0876 0x383440c821d0142 0x201c044836505c6 0xb043d140ab8026))) (q (q (w 0x293c3618e57104e 0x1adc33d872d0f16 0x8a4220866d10aa 0x201c10e80a11b4a) (w 0x2c434844d0026 0x34423a85da81a3 0x41e706881905c6 0x2ac083806910d5)) (q (w 0x2847068819043a 0xd941718013100e 0x1c3442440ab8112 0x22604483650156) (w 0x285c1ae80d11031 0x43414a84350866 0x31f4424886b0bbe 0xa94044852f06ca)))) (q (q (q (w 0x168463987068157 0x4c431d80ab02ce 0x14bc1b28c7d1092 0x4c4038137054a) (w 0x2c1c741078112 0x14cc512410b90d6 0x121418a88190362 0x43612a8013100e)) (q (w 0x241c51280c51031 0x2be42d183130ee6 0x4dc12a810d02ca 0x59c0098807020e) (w 0x2892062c7d90216 0x314147881911da 0x1f6409b810b02ce 0x3160098807020e))) (q (q (w 0x212441d81131031 0x1d0474581c31b02 0x201c57b82571862 0x7b406287a30026) (w 0x41c435800b10d2 0xed4021410b8fb2 0xe5c6f488551032 0x2e6c56f83a31076)) (q (w 0x28bc473864b161e 0x27450c86bf0d7a 0x21a40f68013100e 0x2e3c27582570016) (w 0x2b7c17985468087 0x10c42484111076 0x21a40f6810b1862 0x1454177886b0016))))) (q (q (q (q (w 0x1e8c0838af70112 0x1f640098807018a 0x206416f82868087 0x34c43b9821d120e) (w 0x59c19188490b4e 0x2bdc06287a30086 0x201c09b87d9020e 0x31610180438026)) (q (w 0x6c42668227012d 0xbb435b409786ba 0xed41f14107876a 0xe54384837c8217) (w 0x115c022831f06e2 0x1bec06b8590808b 0x190c0858499008a 0x171c083822d02f6))) (q (q (w 0xa9c10e8085012e 0x367461886751032 0xcc439e8849076a 0x1d0441d885505e6) (w 0x4c40381370c92 0xacc044851505de 0x1e8c021886b04da 0x1582022c0ab018a)) (q (w 0x87441d8a851746 0x2e3c1f488190a0e 0x145400988071b3a 0x10c43582b30112) (w 0x21602280c50f46 0xd741ad85070161 0x20640688c31171e 0xefc04282a7051e)))) (q (q (q (w 0x314021886b0016 0x16c2584085808a 0x20ec277835d06b6 0x150442a8c310822) (w 0x6dc02280851092 0x2c13682b30156 0x116021808910d6 0xf8202dc6750085)) (q (w 0x87410187a3012a 0x16c153828f1032 0x10c009880700ae 0x254590405b808a) (w 0xfa440c82a7043a 0x201c06287a31b3a 0x21600980450086 0xbcc4578aa51075))) (q (q (w 0x53c57c86728113 0xa9c129837f02be 0x16c042830b0086 0x4c4038043008a) (w 0x21c044863a8087 0x1160648013100e 0x2be402f891d0f19 0x56c16887430572)) (q (w 0x4dc5e387710e66 0x1d9c4908023100e 0x1e8c10187d915ca 0xae43a1405b8026) (w 0x2cf402d876b0172 0x10dc0ad87d91032 0x60c2e687a30406 0x21ac30f88690592))))))) (q (q (q (q (q (q (w 0x16e15380430c36 0x2a4a042c2a71c85 0x21fc01b4089921e 0x21a41648013100e) (w 0x10c30d886b0c3e 0x2e9c6384037854e 0x8ac04487d904a6 0x1dcc3278907013a)) (q (w 0x2f1c10e87691152 0x21440c8023026e 0x1d9c490861f10d2 0xb240c1805b141a) (w 0x186c4358013100e 0x2f3409640898086 0x4dc5e38771054e 0x21a404288190046))) (q (q (w 0x60c50687671242 0x22442488af0592 0x10c30d886b0c3e 0x16c04c808b010e) (w 0x10c1248013100e 0xc941b98560812f 0x2c3c32286e50146 0x159c0c384e6813b)) (q (w 0x1ca429f816f0666 0x5e432286e9013a 0x2cf404b822b161e 0x1dcc3278907118e) (w 0x2f1c10e876f0dfa 0x21440c8023026e 0x1d9c490861f10d2 0xb240c1805b141a)))) (q (q (q (w 0x186c4358013100e 0x67204bc0890086 0x5c1ec83d506aa 0x2d406780d3010e) (w 0x94c01b8ba7047e 0x22bc04b87d90412 0x21440c80891092 0x1d9c3b989210c9e)) (q (w 0x60c02d80c9141a 0x186c435861f10d2 0x359c40c40178086 0x2b943b98907144a) (w 0x201c10182550fb2 0x206201bc01310d2 0xa9c3ec8a251c86 0x5c5068773120e))) (q (q (w 0x21ac00988070306 0x131202dc0430c36 0x21540528493073e 0x87411e8099008a) (w 0x1ccc02d8d9d1032 0x1dc43618921120e 0x1e8c50687670ee6 0xbbc4038017006e)) (q (w 0x187c43482c90306 0x4c021861b10d6 0x149c22884c2802f 0x159c2b4850d0bd2) (w 0x1d1c320839f03ee 0x22cc114808304ea 0x206410e8bc70046 0x241c39986fd086e))))) (q (q (q (q (w 0x1dc43b786c31242 0x2cf457287670ee6 0x60c2e68807026e 0x4c30f88690592) (w 0x10c30d886b002e 0x60a011c7a301be 0x21ac00988070012 0xb2400b80230c36)) (q (w 0xdc3d140238086 0x21ac00b80230012 0x187c30d81830592 0x2600988070086) (w 0x13c43581810529 0xabc2e680091056 0x13c00a8294802f 0xabc2e680091056))) (q (q (w 0x286c209806a8047 0x2a401f8365068a 0x5c011800f115e 0x201c00187a3055e) (w 0x5e004882b0026 0x1e8a011c02b06c9 0x4c4038003004a 0x21ac004882b004b)) (q (w 0x21a40d98a06806f 0x4c40380a10016 0x1442a403f889a 0x9c40c78a4d1076) (w 0xc3d1803f0fb2 0x13c0c08013100e 0x21a42e680091056 0xdc02980058016)))) (q (q (q (w 0xc3d1886b0302 0x20ac0278013100e 0xfe00b85cd0012 0x15c14c85e70685) (w 0x24415804f002a 0x13b471f40438b9a 0x201c05080431032 0x21a4009803f002e)) (q (w 0x554084404380ae 0xd94015843909a6 0x16ac32b82990a5e 0x10c4248471081e) (w 0x201c00187a3002a 0x24415804f0026 0x3a00ac0170b9a 0x4c01f801503ca))) (q (q (w 0x2ef2021c0091056 0x27c31a4045826e 0x15c430c8abb1642 0x1e8c02287d900a7) (w 0x24415803f0006 0x10c40c821d002e 0x22b2021c013100e 0x5400780431b36)) (q (w 0x244158013007e 0x13c14c8284802b 0x10e004882b0b9a 0x10c40c821d00a5) (w 0x1c43480450fb2 0x1e8c00b803f002a 0x201c004882b0006 0x2cf436d40158026)))))) (q (q (q (q (q (w 0x21a40f882a2802f 0x201c01b801500ae 0x13b4004882b0026 0xde02b8869006e) (w 0x60414d815701a9 0xbdc4248005009e 0x4c40380030f46 0x21ac01b80091056)) (q (w 0xbac2b340058b9a 0x3bc32887590572 0x206410e802903e2 0x20ec275839b000a) (w 0x10740e0884910aa 0x29ac12e82f70812 0x4c40380030f46 0x17340278181002a))) (q (q (w 0xdc435800b10d2 0x201a002c0091056 0x4c00280150436 0x1c02014c0091056) (w 0x1bfc41d403f98fa 0x22c4209817b0d1a 0x8f41a286190e1e 0x26c40c87670ee6)) (q (w 0x22bc14380a913b2 0xc3d181370ed6 0x542e6804f100e 0xdc002800f077e) (w 0xa4004882b0026 0x3cac58f87d88087 0xfc021810f041a 0x201c00187a30052)))) (q (q (q (w 0x3c00a85cd009e 0x20ac0098037000a 0x86c00240298012 0x201c014800710d2) (w 0x2441580150026 0xa4c0b18788800b 0xc36687a2800f 0x49a004c013100e)) (q (w 0x20aa00ac38905e2 0x1e43580070012 0x1c2c3840b0eb9 0xc0c059400790d6) (w 0x83c0ff80708013 0x201c0048029862e 0xa4c002886d0026 0xca2004c82b00fa))) (q (q (w 0xb3c0144037820a 0x244248279006e 0x20ac0b18293000e 0x9ec4bf82288013) (w 0xfe09680f5010e 0x88443484830fb1 0x21b400988070b02 0x1164158043800a)) (q (w 0x9e420780a9033d 0x21c27a8a3a809f 0x2be43ec804d025a 0x201c10e82930c7e) (w 0x11442482790026 0x20ac0b180091032 0xb0c02c4053800e 0x4b40a284d700ea))))) (q (q (q (q (w 0x13ec51d80870252 0x1dec0ff88690fb2 0x14c18b82110412 0x874022884904f2) (w 0xa4c0b180091032 0x1c00988071056 0xbbc0eb820c8013 0x2b4c22a8122808b)) (q (w 0x87409b855310fe 0x21b42e08013100e 0xd2c39a4053800a 0x2b7439387d91076) (w 0x14c43483b10402 0x7340ec805d009a 0xae402288190b82 0x574003800510da))) (q (q (w 0x4c40380030f46 0x11617781d71092 0x2762029c29704fd 0x4dc3ec857117ae) (w 0x4c40380030f46 0x204393850a80af 0x1741008365009a 0x99c0d182270056)) (q (w 0x6140ae859f048e 0x170402b848310d2 0x1140298819043a 0xc3d182ef03ae) (w 0x201c0048849000e 0x116002886d0026 0x112029c0a90e5d 0x2400187a30242)))) (q (q (q (w 0xc82004c013100e 0x2cc40c877b060a 0x21b400988070086 0xa4c0048007000a) (w 0xb3a021c82b02c6 0x135201bc293006e 0x3cc094835305e2 0x103c054833b009e)) (q (w 0xfc194404584f2 0x206410e8af9009a 0x4c40382b9006e 0x8942dd81630526) (w 0x1443680091056 0xfe021884904f2 0x20ac027c29304fd 0x9540224059807e))) (q (q (w 0x212441581630526 0x2782022c0590086 0x1443688690b76 0x26428b80c680b7) (w 0x28ec69486c30116 0x16ec2ae8b3d0ece 0x14436821d10d2 0x155a035c013100e)) (q (w 0x21c09440758412 0x2cf40358a3b01ea 0x16c16280750fb2 0x206410e80450f46) (w 0x212413c803f00b2 0x58c11286290086 0x4c403882b0526 0x15a01fc009000e)))))))) (q (q (q (q (q (w 0x21240eb8c090036 0xfc1778009000e 0x17040098807043a 0x1443687051032) (w 0xfc00187a30242 0x1dea003c013100e 0x9bc18d831503ce 0x260be829302b6)) (q (w 0x2401fcd870f45 0x1c4248013100e 0x13a004c00510da 0x3c0c40c4043838a) (w 0x4dc004886b0086 0x144368013100e 0x26424882b000e 0x11641582930f11))) (q (q (w 0x13e141811f0379 0x334442a8a4f007d 0x21244158013100e 0x1443680070012) (w 0x15e0ad8744807f 0x170c02f8c051075 0xae457c802f010e 0x30c12180f101da)) (q (w 0x1c2420481f91786 0x1dfc42a86c31242 0x8744c98cd10ef2 0x56c13780571032) (w 0x112c0098807026e 0x1443680071092 0x215202bc00b10d2 0x26bc37b80b513d6)))) (q (q (q (w 0x4c40382cd04ae 0xa4c003800510da 0x16602b87a31092 0x164183830f009d) (w 0x15c31d803d1032 0x4c403886b007e 0x2124225882b0526 0x1443680070012)) (q (w 0x14354886c807f 0x1c4248009007e 0xfe021882a8013 0xa4c08182550629) (w 0x73c10340439056 0x3d444f827b04fa 0x22c09486c311b6 0x10ec3b38769010e))) (q (q (w 0x2b4c2d28b210022 0x1e8c022886b0342 0x20ac14981370086 0xfc40c85c1043a) (w 0x144368013100e 0x7843bd8e028023 0x440af814f0526 0x5c444f40439056)) (q (w 0x21ac2d2876911b6 0x206414981370086 0x21b40098807007e 0x440a7877b000a) (w 0x76c2ae40119056 0x21a410187d9167a 0x144368013100e 0x1da446d83ac8087))))) (q (q (q (q (w 0x2b4c2d285bf089e 0x10c3d1808b0132 0x4dc01f88190b82 0x4c403800510da) (w 0x21a40be886b000e 0x15e41580110322 0x16640c821d07c1 0x4c4038057007e)) (q (w 0x440c8817d10d6 0xa4c01440119056 0x2b401b40299056 0xa6004882b0052) (w 0x10443585110085 0x244158293000e 0x3d4103827c806f 0x2640dd89fb0252))) (q (q (w 0x236c21d80870116 0x2b5459086c31242 0x21ac50687670ed2 0x87401b87a3008a) (w 0x201c09b80291032 0x16ec41582930026 0xa6002886d0022 0x1dec14982cf009d)) (q (w 0x20ac014815f029e 0xfe0e4882a806f 0x94c3ec83ad0075 0x241c46d844f0176) (w 0x16fc04580990d86 0x1d9c3b9876915aa 0xfc4358a0d1642 0x1e8c01b8819043a)))) (q (q (q (w 0x21b409b802902b6 0x1c0098807000a 0xa6008882b0526 0xde00480db06c9) (w 0x1340a082570aa1 0xdc09681291a16 0x20ac020829300a2 0x197409540378012)) (q (w 0x2be403a821f0fb2 0x333c49f825700be 0x24843bf81f91786 0x10ec227843f0d86) (w 0xf435b86bf1142 0x1e8c01b808711ca 0x1c09b80411992 0x44004882b0526))) (w 0x1c1440c821d0052 0x144368013100e 0x13 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8523808833),(1,4362510361),(2,253),(3,6442811420),(4,1121484272440803356),(5,2040049),(7,954862085170012225),(8,69273527877660),(9,181),(10,552187755820943348085350891548),(11,8854982155811045113897),(12,1072182109223870141159623204889),(13,4612231016110411391017),(14,1261048031395127301),(15,292763116193030185),(16,1080932638233927725),(17,122609237737568),(18,16710893633),(20,140741783683100),(21,122610244370528),(22,7969777159096690180192),(24,130870389230210681449840680),(26,14611532742962956738636),(28,4612194978517299568699),(30,563000534916046868),(32,136903493427353),(35,36176269269439748595363902599582010140628311310352),(36,3394583760614820585492),(37,136897721016344),(38,79724055724060),(41,990909026278309916),(42,9445602263833814761516),(44,1080966173270908948),(48,132507057758304),(49,999903579337523296),(50,1387210945516183577),(52,8120582164),(54,136903627595929),(55,338959955620442225889606824085082693992473),(56,7121289991997847896092),(57,7859218300091782864940),(58,7121298999746523037740),(59,616554895207687345038045216853),(60,16711688250),(61,12618104419006816624659),(63,7708187196957802483874663413989380),(65,1788098380413870109),(70,968384433756512352),(71,3911115109377887150101),(72,309514329408709982427820662814),(73,616558521653176852091444240413),(83,121510666346524),(84,117108257234972),(86,14832803868),(87,314474553374930037766137028633),(91,7121271971551084789856),(94,8892393603553935302752),(95,572025878662881325),(101,12349284438),(102,102816686456958),(108,6788973842804754800713),(112,38388006895661207014055961),(113,119861063262405),(114,16644964457),(115,1085473625820307552),(117,545000430460280849),(123,4686036011203483672663),(124,544995485476905033),(125,207262304280617),(126,62642404865036922616961580894964260892),(127,572025879736459305),(128,5192893603971444587756409701793820),(140,348489191203361384366363337382138460971104),(142,62642404879892504618801722655301140496),(146,1032480380770970396356957126700),(147,8117288053044910587932),(150,8117414157133011845148),(151,72845787207829967818457129),(153,77380144776891574470836320),(154,571992890361061405),(155,974901),(156,594275299341877984783520473108),(157,8892321545959897243744),(158,32040113306989232614686724),(159,314473344338429943851298136093),(164,869297542688145452),(165,208919692550236),(166,88521357598748),(167,106113677910044),(168,9187446923790767620160),(169,106115557187628),(172,88520954880028),(173,106113677860892),(174,88520954478620),(175,106113677795356),(176,596751177649268580283033845813),(177,106113677393948),(179,11275280489),(182,4828678995093834896424166884066110469239439381),(185,14228119617),(190,141303955857534),(200,141303418986622),(201,1445724207983632413),(209,132507191599230),(212,42540407510239714157474698352403415085),(213,37783433413511579918147613),(215,13909408013969573388314),(216,12953575550),(218,1878069769794920493),(220,38388006967718801656021012),(225,136903761928288),(226,106115691405438),(230,12819095678),(232,209472602497145),(234,299612924788434267622133178390),(235,14228652159),(236,12819226750),(238,103367511445549188005748767),(253,63145591211943497673721985128251047980),(256,132503030710316),(257,12953395353),(260,106114751733804),(262,12819325054),(264,132504104607788),(268,1878069769794920477),(274,141300197212256),(275,122606217838688),(280,13422633001),(284,34155733486834874482630676),(286,66524413337620),(292,17248559265),(303,4612194960922965778461),(306,13422764137),(307,140752388079742),(308,4612194957624430927908),(309,230913347674237),(316,121510329843740),(326,106115557187612),(329,106115556016156),(336,72844901930778954537574496),(340,124832954641551108868579372),(344,12349464702),(345,2039920),(346,9298010295745848385565),(347,9445602263284059414572),(349,4464643552720510623785),(353,119311307448416),(361,130856783405182),(365,9482761497348355907681),(367,11363433064927097757721),(371,66528372858928),(384,72844901930778955745706080),(390,12550865022),(401,4464580486931759267865),(403,138546988916828),(405,4612231018860734382131),(406,4612231016108263841833),(407,169328347652115),(413,7969952814325564178460),(414,37783101264013717529796649),(415,6652907681513687586902391430627372),(416,940872212699898594613680103440),(417,140753461796990),(418,986407079945338908),(419,968391027940376672),(422,545000432608182352),(428,534852968530387177594783252633),(430,140752388104318),(432,4132561623150479638572),(443,4132570631999203262508),(445,968391031161602144),(447,1153027620096778400),(450,118761551626388),(452,13423386765),(467,77380144776890474221011040),(469,132505178546272),(473,25233973313),(478,4612230986421449891865),(493,37783396506504936565465117),(498,1387155418031431685),(515,572025877857476637),(517,141303955857504),(519,119311307055200),(524,119310501748832),(531,1711436584387780667),(536,12953518224),(544,50583239565331),(560,15385147569553151434781),(561,121510733455456),(567,121510330736736),(578,9445602263834016612505),(583,1787958192144424978),(599,72540161245731286275096605),(600,1004422578033639521),(616,9445732885817342951520),(617,9445732885817342558304),(623,4464440861049659695145),(625,4612231018860734324765),(642,8892294524360522408032),(648,1153054008711544985),(658,65289373785574160406405273),(662,132507057627180),(672,1153058408234655928),(686,1693419987928522793),(688,13577375657532561563721),(695,38388007003780587513716789),(696,11342651478),(698,1387210943368503321),(705,1085473625820504217),(707,141303955308640),(726,14228652184),(735,563016481794433115),(782,1153058408100274272),(787,77378373740823016268103724),(788,141303418986592),(791,572025879401398337),(792,106114550341728),(794,198180376320032772),(797,116558433525781),(798,26642366468),(800,217706389553168),(804,9445854472559773687904),(805,3481897),(807,3547417),(816,37783396443444093468778521),(823,1085473625686220896),(831,72844901930778955745534048),(832,33851730937318615227285520),(833,64382716314351885700243604),(834,77380144776888824685133920),(840,3547421),(843,1697925784700100653),(845,4612231018859190460461),(848,940872212109508202064521764882),(850,3547433),(852,572025880273756245),(856,3547437),(857,1878069769794723860),(860,4612231004563391750185),(886,136902150922336),(887,3514697),(894,3481969),(897,1783634368037486621),(898,12549718044),(903,3383639),(910,1711499808319971373),(912,563000534916046884),(915,72845197015620544632070284),(921,3514721),(923,563016479579480109),(926,1153058408100200544),(967,105560699969581),(976,828758550046113836),(1086,1441214007528112173),(1096,3416373),(1098,563016481794523195),(1103,208915598770235),(1104,3449141),(1112,3547457),(1113,169328750534692),(1123,3383655),(1132,140754200207513),(1133,3416445),(1138,169328750534676),(1142,169882667630696),(1150,66528037314605),(1152,563000536660877337),(1155,3547445),(1163,3449209),(1168,3383679),(1172,37783433377478385121165360),(1173,27917819952),(1176,1121523864859771033),(1191,88520954478656),(1203,10478313637148706897932),(1210,1693419988264230953),(1211,106114751733918),(1214,106114617516182),(1216,563016479579480093),(1239,106115422945430),(1260,25233924183),(1271,206716306792489),(1277,208915733127276),(1280,206716709838952),(1286,25233973369),(1291,106115490078874),(1297,14429913241),(1298,1387141124380270633),(1306,119859250946199),(1317,1261048030589820948),(1320,118210252177561),(1324,217710416576588),(1325,1585329197751697481),(1341,37783433377477285340905520),(1373,66524010487827),(1382,131949784834093),(1383,563016480049242132),(1385,563017031751745628),(1386,69827377963100),(1391,89464679944432381115793433),(1403,92362533871653),(1404,12953575568),(1406,77380144830936419401334960),(1408,12550865071),(1413,208915733127260),(1423,12752068761),(1424,66524010659860),(1425,14429962393),(1442,1720444884832100414),(1464,33853834064321745101848592),(1472,136903762042976),(1488,1720497661725851761),(1517,1441187618846269481),(1520,175926223003679),(1525,9445602264933595349041),(1535,4612100396326310027289),(1540,141295700803680),(1543,175926222856209),(1560,140754200232129),(1589,35666780080896418228256788),(1594,1153058408100339905),(1611,175929444278289),(1630,15237582629114894729310),(1640,572025878663061589),(1641,1121513418694000809),(1645,963874786211250328),(1647,1788098380413829145),(1656,208915598630941),(1657,208915598680155),(1668,208915598762029),(1672,206716307161129),(1673,25233924137),(1684,572025880273846376),(1685,4612231007312170688537),(1691,1711437685778554909),(1714,12483272827),(1722,14093884498194169970782),(1731,563003285439946777),(1742,12953542825),(1749,4612235505416387403796),(1762,1788098380413829149),(1815,1153058407294967961),(1834,12953567401),(1845,136903493492905),(1849,235855377801236),(1852,940872212958121492494395097104),(1878,14429790361),(1941,66524815925289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076740 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2c8201bc005064d 0x1d9c3b9876902da 0x2be403a87d9141a 0x874149812d009a) (w 0xb6c2a98013100e 0xdc21f843b0052 0x1c1440c800910d6 0x21b4003882b0022)) (q (w 0x21c5904011800a 0x874004886b0022 0x4c40387051032 0x24124882a8013) (w 0x9743d140098052 0x4c40380118006 0xcc04887d88053 0x107445880f317c2))) (q (q (w 0xf441d8785010e 0x1c1440c8039084e 0x21b4424844b0052 0xc3d18007000a) (w 0x21a400988070012 0x4400440298016 0xe22008c013100e 0x29c1e9812706ae)) (q (w 0x24c407680f3146a 0x10541a287050022 0xc3d180290152 0xa600988070012) (w 0x53402e80110561 0xc3d1802902b2 0x4600988070012 0x4443580ad001d)))) (q (q (q (w 0xa60048013000e 0x9643ec81f5002d 0xc3d181370aa6 0x21ac00988070012) (w 0x27bc41d40178022 0x17c026811d0e4e 0x7340ec820100ba 0x21a4002886d0572)) (q (w 0x206400b82590fb2 0x4443580070e0a 0x201c00480030f46 0x16fc0b640338026) (w 0x1d9c3b987691642 0xde10e813713b2 0xcc01b8b2310a9 0x21b400b82590fb2))) (q (q (w 0x1c008886b000a 0x201c00480030f46 0xce38288190026 0x2f8464b8bdb1cf1) (w 0x22c401888db089e 0x1dcc3b48ad30b7e 0x32c2e0813713b2 0x21ac002886d0063)) (q (w 0xc3d180070022 0x206400988070012 0xd8201cc0330e0a 0x227c41d803b81f2) (w 0x1f6446d844f0d06 0xdc3b48ad30b7e 0x1e8c054813713b2 0x21b42e088070006))))) (q (q (q (q (w 0x206401c8033000a 0x4c003800f0e0a 0x32c004801110d6 0x2400187a30066) (w 0xc2019c013100e 0x21ac002886d002e 0xc3d180070022 0x206400988070012)) (q (w 0x3a41ea40178e0a 0x1c00780290152 0x1e8c019801110d6 0x4c40380090006) (w 0x8fc06e87a0801f 0x1443680370fb2 0x1c1440c801703b2 0x174008886b000e))) (q (q (w 0x1e8c0198159029a 0x4c40380090006 0x1e8c00780cb001e 0x4c40380090006) (w 0x4c2b78806801f 0x46002886d0002 0x1da456985bf0249 0x409b89d901ee)) (q (w 0x33cc1bb40178b76 0x248446d8d751616 0x168c31787670ed2 0xfc43ec84f5091a) (w 0x21542b883fd0186 0x40b98011002e 0x144368137001e 0x2400187a3000e)))) (q (q (q (w 0xe12003c013100e 0x20aa004c4151cd6 0xa3418a400f8dda 0x460b18225038a) (w 0x2254291851b01f9 0x21b200bc1370b4a 0x3442014c0050e3a 0x4dc012886b0d2e)) (q (w 0x1f64003800510da 0x2362018c013100e 0xe9c01140338b0e 0xaec4348c0909a6) (w 0x9e4207803310d6 0x1e8c0ae80311092 0x201c09b882b0006 0xc63ec80070026))) (q (q (w 0x2b7c41d81c31861 0x1af432586ed0f46 0x440f68819144a 0x1f64005825710d2) (w 0x1c009880715ee 0x1e8a008c031044a 0x13d4434832301ce 0x2124008886b0036)) (q (w 0x2bdc3ec800510da 0x6c40038013100e 0x40450b40118062 0x20ec26f8819051a) (w 0x21ac19688690d0a 0x6c400882790c3a 0x1f64018822502c6 0x144368013100e)))))) (q (q (q (q (q (w 0x6d44954011800e 0x21b400382b303e2 0x6e0098807000a 0x20ac00d869b10d5) (w 0x21b40098807026e 0x6e4248007000a 0xc644bb822704cd 0x8940b181b104a6)) (q (w 0xb40ec8b1e8063 0xc3d180a9081e 0x44018882b0036 0xc52008c013100e) (w 0x20ac0ad828d02fa 0x2c12e8869067a 0x169440c886b041a 0x361c34b87210f46))) (q (q (w 0x1443681370896 0x201c57b87d90022 0xb4a00dc0070026 0x24a406085370962) (w 0x20642c6806d019a 0xd142758269003e 0x9744988869159a 0x14436800b082a)) (q (w 0x1c0f48af70022 0xc3d180a90fb2 0x6c4248013100e 0x7c795886a803f) (w 0x1ba00fc0070fb2 0x1e8c2d885b303da 0x5f412b8869159a 0x14436800b0082)))) (q (q (q (w 0x201c57b87d90022 0x6c42480070026 0xc6200dc01f1056 0x6c40ad82550b06) (w 0x21ac19688690322 0x4c40387d90036 0x20ac003800510da 0x342401a401f803e)) (q (w 0x1da448388db19be 0x1ae42d2844f0ee6 0x6c435801f0f46 0x1c09b87d915ee) (w 0x4c403800510da 0x196c023401b8022 0x241c35883e50c7a 0x325c220878503ba))) (q (q (w 0x2b343c785d710fa 0x2c159882b076a 0x1e8c43582030ae2 0x169436987110ea2) (w 0x112c34b81b51b0e 0x144368007026e 0x6c0088013100e 0x2a4004801a803f)) (q (w 0x201c41580030f46 0x2600f88490026 0x7bc58083411031 0x53417d82f500ba) (w 0x1dcc458825902b2 0x27643b488db1a12 0x1e8c2b8800910d6 0x44415801b0006))))) (q (q (q (q (w 0x201c002886d000e 0x5ec09e402d8026 0x239445981af00f6 0xc3440c814b17c2) (w 0xb4341883b0662 0x22c448388db1a12 0x1d9c3b987690e1e 0x2a4004886b13b2)) (q (w 0xc3d1857104b2 0x21b400381371056 0x440098807000a 0x2600f88490036) (w 0x77c40c85c114f5 0x21b41bf8319051a 0x336a016c253000a 0x13ac1cd802d029e))) (q (q (w 0x150456685b11076 0x2c1598e6b02fa 0x6c4003800510da 0xc42016c2530406) (w 0xa34038815f042a 0x21ac1de88191602 0x80c12987a3005a 0x7c42480090362)) (q (w 0x4c40380110036 0x26003800510da 0x4609b80fb0b45 0x1c415800102ce) (w 0x1f640048013100e 0x206414684848037 0x18740dc82690c76 0x21b4005840b10d2)))) (q (q (q (w 0x1c0098807000a 0x5200fc1630012 0x2a419d84d3051a 0x4bc28882790d0a) (w 0x21a4314816302c2 0x4c40387d9065a 0x56003800510da 0xa341668beb0329)) (q (w 0x9c3b988190d4a 0x13d441d8a0109be 0x1cdc42482790d0a 0x21a431480150f46) (w 0x58c00f886b065a 0x24002886d0036 0x4c4038af70fb2 0x9a403c4015800e))) (q (q (w 0x14436800b10d2 0x1c009880715ee 0x36442a401f8036 0x6c12a883b1446) (w 0x2400a801f10d6 0x3cc0178430804f 0x95405480270826 0x1aa4424801b02b6)) (q (w 0x7c4358009002a 0x1da200dc00510da 0x1e8c50687730032 0x7c435801b0033) (w 0x201c002886d002a 0x5600480070026 0x241c424828d00c9 0x1e143d1861d06fe))))))) (q (q (q (q (q (q (w 0xa40b182030816 0x21ac000800b1056 0x240098807000e 0x14c3d1401b802a) (w 0x20ac0eb800304f2 0x7e0048013100e 0x242dd8021000d 0x9e00d800510da)) (q (w 0x19bc14680171031 0x6c00f8737004e 0x4c403800510da 0x20ea00bc015000e) (w 0x1bf44248cd30ac2 0xa43d187811b0e 0x96c4158acd0406 0x21ac000800b0566))) (q (q (w 0x201c002886d000e 0x5c00a80090026 0x1405f886c8037 0x7e00b8009000e) (w 0x7c41582030031 0x2400a80170036 0x4c403800510da 0xc3440c4007800e)) (q (w 0x11843b440098b82 0xcc419f40158aba 0xcd41bd885501f2 0x1c0c67882191092) (w 0x241c46d86ef0106 0x168c3b987690ee2 0x5409b883b09ea 0x201c002886d000e)))) (q (q (q (w 0x30c1a340178026 0xac07183588033 0xd0c13381a3044e 0x6e1d58419041a) (w 0x20645f08bdb0c81 0x212400c83370036 0x241c60780830432 0x1e8c3b987691162)) (q (w 0x5460488690006 0x201c002886d000e 0x9443580170026 0x9443581371a22) (w 0x4200bc013100e 0x94435801709ea 0x1f6400988071056 0x5e22c89008023))) (q (q (w 0x184296802309a1 0x6611282110afe 0x6e12b82ef02a1 0x1540a980491031) (w 0x14436845904ae 0x1c00988070142 0x212400d8855076a 0x7e00882250c3a)) (q (w 0x2c00f8af7095d 0x1874424800510da 0x1c0098807044a 0x95433f401f8022) (w 0x1dcc3278a4a8047 0x25409b883b12ea 0x960038013100e 0x18c41b2846f0265))))) (q (q (q (q (w 0x18c00c802b0346 0x212401282c30756 0x84401187a30cc2 0x440d8822509ea) (w 0x7c435801510d2 0x1443680070fb2 0x26ba00cc013100e 0x144415082b50182)) (q (w 0x23b416f402384aa 0x21a400c80230f46 0x7c435801509ea 0x1f6400882250362) (w 0x201c002886d026e 0x36aa008c0070026 0x21b42d685710012 0x201c42480a1000a))) (q (q (w 0xd72004c0070026 0x21541988c6b091a 0x116405080090036 0x1cf432488491076) (w 0x21b409b825b0b0e 0x1c0098807000a 0x2d40ea40098022 0x39417a82b90486)) (q (w 0x22c412c8185000e 0x1e8c2b885a50ee6 0x201c09b883b0006 0x7ea00cc86b0026) (w 0x994198830d1aca 0x33c43b388c704b2 0x1da446d80190aa6 0x15c409b883b0b4a)))) (q (q (q (w 0x201c00380030f46 0x21ac009800510da 0x6ba00dc0110012 0x20640a5823d0222) (w 0x1da446d801b061a 0xc3d182590b4a 0x4c4038007026e 0x21ac008800510da)) (q (w 0x39cc35f401b8012 0x189c318857512fa 0x8941298209016e 0x1c0098807012a) (w 0x6c41582030f46 0xcac034401f8022 0x201c09b80e5159a 0x21ac002886d0026))) (q (q (w 0xc0458081a88047 0x25400f8023042e 0x94c11281b10f46 0x201c00d882b0406) (w 0x4400380050026 0x1cc424401b8012 0x1443680071302 0x1e8c12c800910d6)) (q (w 0x4400988070006 0x1414434401f8036 0x15c41ee801f11fa 0x4c40380030f46) (w 0x6c004886b0022 0x6e0d88e548013 0x2600880091056 0x118c58581d115f9)))))) (q (q (q (q (q (w 0x1922008c3ab0876 0x200fc40b04da 0x3c011c137027e 0x1c00487d90462) (w 0xaa2007c013100e 0x84433f89070572 0x280443487670ee6 0x2064007886b002a)) (q (w 0x8c41582550292 0x1c00487d90462 0x4c403800510da 0x1cf400b8848804f) (w 0x4c40382570816 0x5e003800510da 0x1e8c00b802510d5 0x8c4011882b004e))) (q (q (w 0x201c00380090fb2 0xb3415040258026 0x144409782b50a4a 0x21ac00a88690c52) (w 0x20ac12a894f001e 0x243ec82310046 0x201c002886d000e 0x21aa007c0250026)) (q (w 0x224400b87691402 0x9400787a305be 0x1f6411880231056 0x240038013100e) (w 0xc0258018801f 0x4c4038009001e 0x662a9803a802f 0x342452c848f1b89)))) (q (q (q (w 0x236c4fd80170032 0x1da422d8447120e 0xecc56a8abb0ee6 0xc00087a30ae2) (w 0x21b40098807000e 0x3c41d8009000a 0xfb43c58ba0802f 0x36ac42a86b31702)) (q (w 0x102c39e8849066a 0x21b400485bb0566 0x1e8c04a8253000a 0x3c00b882b0406) (w 0x660038013100e 0x1a840c2801d0c69 0x241c32788db045e 0x116c22387730ed2))) (q (q (w 0x21ac56a8a0d1576 0x80c3d180950032 0x20ec00780171056 0x21b40098807000e) (w 0x20aa007c009000a 0x4c4038007026a 0x54c40c40178012 0x3fc3d1805517fe)) (q (w 0x1cf4424845900ee 0x2c12b840b10d2 0x21b40098807000e 0x5c0078009000a) (w 0x106408c813a8033 0xbbc12a894f011a 0x21a41d580170c52 0x1f6400c886b002a))))) (q (q (q (q (w 0x201c002886d000e 0x32f200ec00f0026 0x2bc3b3844706ee 0x13d42468a011a52) (w 0x4dc108801109a2 0xeac00b86290b76 0x2124161801510d2 0x21ac00e87a3080e)) (q (w 0x1c00487d90032 0x4c403800510da 0x13d45004011801e 0x4416f88910ed2) (w 0x64435801d0f46 0x4c40380070fb2 0x7c41540118012 0x3c004886b0002))) (q (q (w 0x1cc0eb40178022 0xc3d182590012 0x4400988071056 0x16ec0104019801e) (w 0x2400b800510da 0x1e8c75685050032 0x4c403882b0006 0x5a00cc011001e)) (q (w 0x80c3d1809500b2 0x4c40380110032 0x9ac05e4017800e 0x1c2ba80171142) (w 0x240078013100e 0x80c3d1800510da 0x646ce80110032 0xe4c04740098022)))) (q (q (q (w 0x16fc567834d0b7a 0x4dc41d82310356 0x21a4005886b08a6 0x21b4004800704be) (w 0x3e0098807000a 0xd342de836d16e1 0x138c07585bf15a6 0x21ac007833908a6)) (q (w 0x20ac12f88690016 0x21b400380090fb2 0x4c4038137000a 0x1acc39684c6801f) (w 0x3c02088490142 0x4c403883b0736 0x14436800708a6 0x46004800b10d2))) (q (q (w 0x443d180950471 0x114c00988071076 0x1443680070012 0x4600588690fb2) (w 0x212200bc17d1c5d 0x5c3d18d8718ea 0x4c403817d0022 0x3c004800510da)) (q (w 0x20640b383da8023 0x21a40c88137056e 0x1e8c12a87d9002a 0x1c008886b1a56) (w 0x21b40048013100e 0x21ac35c800f000a 0x114c00988070022 0x1443680070012)))))))) (q (q (q (q (w 0x294442a40118fb2 0x21245a28cd10572 0x16ec007826f0082 0x4469b87791242) (w 0x1c002886d0012 0x1e200ac00b10d2 0x543d18095007a 0x201c004800f08a6)) (q (w 0x1c002886d0026 0x3c689886a801f 0x4469b877f122e 0x21b400380090fb2) (w 0xc340a5400f800a 0x20ec52d872d11b6 0x24002886d08a6 0x3c13882b3000e))) (q (q (w 0x201c41580030f46 0x28409c40118026 0x9c40088cd31092 0x1443680070016) (w 0xc3d1800f0012 0x2e00988071056 0x1fc0e581dd0d01 0x162c04f80670abe)) (q (w 0x1c3c46d873305ea 0x2b4c567834d05ce 0x1da43b881931576 0x15c427189d90ece) (w 0xc3d1800b10d6 0x4c40381371056 0x21b4003800908a6 0x2e0078185000a)))) (q (q (w 0x2e005801b001d 0x44ec85710f45 0x245c007882b0006 0x240058d370efe) (w 0x144368013100e 0x80c0074001800e 0x24c31a40038002 0x259c424826d001a)) (q (w 0x2546c3832f10d6 0xc3d180e11a56 0x1a44483800f030a 0x240058d370f0a) (w 0x144368013100e 0x1000e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h44 h50 h58 h64 h81 h91 h105 h122 h123 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u51 := (R (R (R Z4153 u50 50) u114 114) u115 115)
  have good : Claims4 f s2076740 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4025,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1212,Z2255,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u1 Z398 1),(R (R Z1496 u89 89) u125 125),Z2375,Z3439⟩,⟨(R Z625 u5 5),Z1636,Z2690,Z3690⟩,⟨(R u51 Z924 51),(R u101 Z1933 101),Z2910,Z3877⟩⟩,⟨⟨⟨Z158,Z4064,Z158,Z158⟩,(R u57 Z1254 57),Z2271,Z3306⟩,⟨Z459,Z1539,Z2409,Z3510⟩,⟨Z681,Z1727,Z2769,Z3752⟩,⟨Z1025,(R Z2033 u39 39),(R (R (R Z3073 u44 44) u58 58) u64 64),Z3953⟩⟩,⟨⟨⟨Z262,Z4112,Z262,Z262⟩,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2333,Z3325⟩,⟨(R u91 Z525 91),Z1562,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3570⟩,⟨(R u71 Z742 71),(R Z1843 u44 44),(R u51 Z2813 51),Z3792⟩,⟨(R Z1126 u85 85),Z2124,(R u57 Z3112 57),Z3976⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4149,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1432,Z2354,Z3385⟩,⟨Z582,(R u91 Z1591 91),(R u51 (R Z2615 u49 49) 51),Z3633⟩,⟨Z799,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2880 u64 64),Z3839⟩,⟨Z1184,Z2188,(R Z3208 u125 125),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4030,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1219,Z2259,Z3294⟩,⟨Z441,Z1527,Z2380,Z3449⟩,⟨(R (R Z646 u69 69) u73 73),Z1646,(R (R Z2696 u114 114) u115 115),Z3710⟩,⟨Z976,(R u101 Z1938 101),(R u57 Z2922 57),Z3881⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4072,(R Z162 u3 3),(R Z162 u3 3)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u37 Z2278 37),Z3310⟩,⟨Z479,Z1543,Z2415,Z3524⟩,⟨Z701,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2793,Z3757⟩,⟨Z1076,Z2053,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3958⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4134 u50 50) u114 114),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2340,Z3333⟩,⟨Z546,(R Z1574 u27 27),Z2462,Z3608⟩,⟨(R u71 Z749 71),Z1848,(R u51 Z2824 51),Z3816⟩,⟨(R u7 Z1132 7),(R (R Z2141 u44 44) u58 58),(R u57 Z3123 57),Z3980⟩⟩,⟨⟨⟨(R Z360 u16 16),(R (R Z4154 u50 50) u114 114),(R Z360 u16 16),(R Z360 u16 16)⟩,Z1436,Z2361,Z3397⟩,⟨Z591,(R u91 Z1597 91),(R u51 (R Z2620 u49 49) 51),Z3651⟩,⟨Z803,(R u37 Z1906 37),(R Z2885 u64 64),Z3859⟩,⟨Z1193,(R Z2195 u44 44),Z3231,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4053,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1223,Z2263,Z3298⟩,⟨Z450,Z1531,Z2385,Z3458⟩,⟨Z659,Z1653,(R u37 Z2716 37),Z3718⟩,⟨(R Z992 u28 28),Z2011,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3885⟩⟩,⟨⟨⟨Z186,Z4077,Z186,Z186⟩,Z1326,Z2299,Z3315⟩,⟨(R (R Z488 u66 66) u73 73),Z1547,(R Z2430 u103 103),Z3534⟩,⟨(R u7 Z719 7),(R u51 Z1773 51),(R (R Z2800 u114 114) u117 117),Z3761⟩,⟨Z1088,Z2057,(R (R Z3100 u122 122) u123 123),Z3962⟩⟩,⟨⟨⟨Z293,Z4139,Z293,Z293⟩,(R u91 Z1424 91),Z2344,Z3341⟩,⟨(R (R Z570 u28 28) u44 44),Z1582,Z2479,Z3614⟩,⟨Z788,Z1854,(R (R (R Z2858 u103 103) u115 115) u117 117),Z3827⟩,⟨(R u7 Z1145 7),(R (R Z2164 u105 105) u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3987⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4162,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1440,Z2367,Z3424⟩,⟨Z597,(R (R (R Z1627 u16 16) u28 28) u30 30),(R u51 Z2654 51),Z3661⟩,⟨Z808,(R u37 Z1910 37),Z2891,Z3863⟩,⟨Z1197,(R (R Z2219 u105 105) u123 123),(R Z3235 u64 64),(R (R Z4011 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨Z152,(R (R Z4059 u50 50) u114 114),Z152,Z152⟩,Z1227,Z2267,Z3302⟩,⟨Z454,Z1535,Z2394,Z3500⟩,⟨(R Z677 u30 30),Z1657,Z2757,Z3733⟩,⟨(R (R Z1018 u82 82) u83 83),Z2025,(R u57 (R u51 Z3010 51) 57),Z3941⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4107,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R Z2325 u105 105) u125 125),Z3319⟩,⟨Z497,Z1553,Z2435,Z3564⟩,⟨(R u7 Z725 7),Z1818,(R u51 Z2807 51),Z3784⟩,⟨(R Z1102 u30 30),(R u57 Z2074 57),(R Z3104 u122 122),Z3971⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4144,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u91 Z1428 91),Z2348,Z3373⟩,⟨Z575,(R u91 Z1586 91),Z2485,Z3618⟩,⟨Z795,Z1866,Z2866,Z3832⟩,⟨(R u71 Z1163 71),(R (R Z2168 u105 105) u122 122),Z3200,(R (R Z3993 u50 50) u114 114)⟩⟩,⟨⟨⟨Z386,Z4166,Z386,Z386⟩,(R Z1469 u30 30),Z2371,Z3432⟩,⟨Z605,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2664,Z3668⟩,⟨Z878,(R u37 Z1914 37),Z2903,Z3873⟩,⟨Z1202,Z2251,(R (R Z3258 u123 123) u125 125),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z4026,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,Z1213,Z2256,Z3291⟩,⟨(R u1 Z401 1),(R (R Z1497 u85 85) u125 125),Z2376,Z3443⟩,⟨Z628,Z1637,Z2691,Z3692⟩,⟨(R (R (R Z938 u3 3) u17 17) u27 27),(R u101 Z1935 101),Z2911,Z3878⟩⟩,⟨⟨⟨Z159,Z4067,Z159,Z159⟩,(R (R Z1256 u17 17) u27 27),Z2272,Z3307⟩,⟨Z460,Z1540,Z2411,Z3512⟩,⟨Z688,(R (R Z1735 u33 33) u50 50),Z2773,Z3753⟩,⟨Z1032,(R Z2034 u39 39),(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R Z3954 u50 50) u114 114)⟩⟩,⟨⟨⟨Z264,Z4113,Z264,Z264⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2335,Z3327⟩,⟨(R u91 Z529 91),Z1563,(R (R Z2459 u16 16) u64 64),Z3589⟩,⟨(R u71 Z745 71),(R Z1844 u44 44),Z2815,Z3801⟩,⟨(R (R Z1127 u82 82) u85 85),Z2135,(R u57 Z3116 57),Z3977⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4150,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1433,Z2356,Z3386⟩,⟨Z584,(R u91 Z1592 91),(R u51 (R Z2616 u49 49) 51),Z3635⟩,⟨Z800,(R u101 Z1891 101),(R Z2881 u64 64),Z3840⟩,⟨Z1187,(R Z2191 u44 44),(R (R Z3209 u122 122) u125 125),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4031,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1220,Z2260,Z3295⟩,⟨Z443,Z1528,Z2381,Z3452⟩,⟨(R (R Z647 u69 69) u73 73),Z1650,(R (R Z2697 u114 114) u115 115),Z3713⟩,⟨Z982,(R u101 Z1939 101),(R u57 Z2924 57),Z3882⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z4073 u50 50) u114 114),(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2285 37),Z3311⟩,⟨Z482,Z1544,Z2418,Z3528⟩,⟨Z702,(R (R (R Z1762 u66 66) u97 97) u114 114),Z2794,Z3758⟩,⟨Z1077,Z2054,Z3095,Z3959⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4136,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u91 Z1421 91),Z2341,Z3335⟩,⟨(R (R Z567 u16 16) u28 28),(R Z1579 u27 27),Z2464,Z3609⟩,⟨(R u71 Z751 71),Z1850,(R Z2830 u39 39),Z3821⟩,⟨(R u7 Z1137 7),(R Z2142 u58 58),(R u57 Z3124 57),Z3981⟩⟩,⟨⟨⟨(R u71 Z361 71),(R (R Z4155 u50 50) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1437,Z2362,Z3408⟩,⟨Z594,(R u91 Z1598 91),Z2647,Z3654⟩,⟨Z804,(R u37 Z1907 37),Z2886,Z3860⟩,⟨Z1194,Z2203,(R Z3232 u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4056,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1224,Z2264,Z3299⟩,⟨Z451,Z1532,Z2388,Z3488⟩,⟨(R (R Z673 u16 16) u30 30),Z1654,(R Z2722 u49 49),Z3719⟩,⟨(R Z995 u28 28),Z2022,(R u57 Z3000 57),Z3886⟩⟩,⟨⟨⟨Z187,Z4078,Z187,Z187⟩,(R (R Z1335 u82 82) u89 89),(R u101 Z2304 101),Z3316⟩,⟨(R (R Z490 u66 66) u73 73),Z1550,(R Z2432 u103 103),Z3545⟩,⟨(R u7 Z720 7),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2802 u114 114) u117 117),Z3762⟩,⟨Z1089,(R Z2060 u103 103),(R (R Z3101 u122 122) u123 123),Z3964⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4140,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u91 Z1425 91),Z2345,Z3351⟩,⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z1583,Z2482,Z3615⟩,⟨Z790,Z1857,Z2859,Z3828⟩,⟨(R u7 Z1146 7),(R Z2165 u105 105),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3990⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4163,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1446,Z2368,Z3425⟩,⟨Z598,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u51 Z2655 51),Z3663⟩,⟨Z810,(R u37 Z1911 37),Z2892,Z3864⟩,⟨Z1199,(R (R Z2220 u105 105) u123 123),(R Z3236 u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨Z155,Z4061,Z155,Z155⟩,Z1228,Z2268,Z3303⟩,⟨Z455,Z1536,Z2401,Z3501⟩,⟨(R (R Z678 u16 16) u30 30),Z1658,Z2762,Z3737⟩,⟨(R (R Z1019 u82 82) u83 83),Z2028,(R u57 Z3011 57),Z3942⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z4108 u50 50) u114 114),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R (R Z1339 u82 82) u89 89) u122 122),Z2329,Z3321⟩,⟨Z500,Z1555,Z2437,Z3566⟩,⟨(R u71 Z736 71),Z1822,Z2808,Z3787⟩,⟨Z1122,(R u57 Z2076 57),(R u57 Z3106 57),Z3972⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4145,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u91 Z1429 91),Z2349,Z3375⟩,⟨Z576,Z1588,Z2486,Z3619⟩,⟨Z796,Z1868,Z2869,Z3833⟩,⟨(R u71 Z1165 71),(R Z2169 u122 122),(R (R Z3205 u122 122) u125 125),Z3995⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4167,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1470 u30 30),Z2372,Z3433⟩,⟨Z609,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2665,Z3670⟩,⟨Z881,(R u37 Z1915 37),Z2904,Z3874⟩,⟨Z1205,Z2252,(R (R Z3259 u123 123) u125 125),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4027,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1215,Z2257,Z3292⟩,⟨Z410,(R (R (R Z1498 u85 85) u89 89) u125 125),Z2377,Z3445⟩,⟨Z635,Z1641,Z2692,Z3696⟩,⟨Z970,(R u101 Z1936 101),(R u57 Z2919 57),Z3879⟩⟩,⟨⟨⟨Z160,Z4070,Z160,Z160⟩,Z1288,Z2273,Z3308⟩,⟨Z462,Z1541,Z2412,Z3515⟩,⟨Z690,(R (R Z1737 u33 33) u50 50),(R Z2776 u50 50),Z3754⟩,⟨(R (R Z1044 u5 5) u17 17),Z2048,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3956⟩⟩,⟨⟨⟨Z267,Z4132,Z267,Z267⟩,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2336,Z3328⟩,⟨(R u91 Z538 91),Z1568,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3593⟩,⟨(R u71 Z746 71),Z1845,(R u51 Z2817 51),Z3806⟩,⟨(R Z1128 u82 82),(R (R Z2138 u44 44) u58 58),(R u57 Z3117 57),Z3978⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4151,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1434,Z2358,Z3390⟩,⟨Z588,Z1594,(R u51 (R Z2618 u49 49) 51),Z3641⟩,⟨Z801,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R Z2883 u64 64),Z3854⟩,⟨Z1189,(R Z2193 u44 44),Z3211,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4032,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1221,Z2261,Z3296⟩,⟨Z444,Z1529,Z2382,Z3454⟩,⟨(R (R Z651 u69 69) u73 73),Z1651,(R u37 Z2703 37),Z3715⟩,⟨Z986,(R u101 Z1940 101),(R u57 Z2925 57),Z3883⟩⟩,⟨⟨⟨Z184,Z4075,Z184,Z184⟩,(R (R Z1313 u30 30) u58 58),(R u37 Z2291 37),Z3313⟩,⟨Z485,Z1545,Z2420,Z3530⟩,⟨Z704,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2795,Z3759⟩,⟨Z1080,Z2055,Z3097,Z3960⟩⟩,⟨⟨⟨Z287,Z4137,Z287,Z287⟩,(R u91 Z1422 91),Z2342,Z3337⟩,⟨(R (R Z568 u16 16) u44 44),(R u91 Z1580 91),Z2465,Z3610⟩,⟨Z785,Z1851,Z2841,Z3823⟩,⟨(R u7 Z1139 7),(R (R Z2143 u44 44) u58 58),Z3158,Z3983⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z4156 u50 50) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1438,Z2365,Z3410⟩,⟨Z595,Z1603,(R u51 Z2652 51),Z3656⟩,⟨Z805,(R u37 Z1908 37),Z2889,Z3861⟩,⟨Z1195,(R (R Z2217 u105 105) u123 123),(R Z3233 u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4057,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1225,Z2265,Z3300⟩,⟨Z452,Z1533,Z2389,Z3491⟩,⟨(R (R Z675 u16 16) u30 30),Z1655,Z2753,Z3722⟩,⟨(R Z996 u28 28),Z2023,(R u57 (R u51 Z3001 51) 57),Z3939⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4105,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R (R (R Z1336 u82 82) u89 89) u122 122),(R u101 Z2311 101),Z3317⟩,⟨Z493,Z1551,(R Z2433 u103 103),Z3555⟩,⟨(R u7 Z722 7),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R (R Z2804 u114 114) u117 117),Z3763⟩,⟨(R Z1098 u30 30),(R u57 Z2067 57),(R (R Z3102 u122 122) u123 123),Z3965⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z4141 u50 50) u114 114),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u91 Z1426 91),Z2346,Z3353⟩,⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R u91 Z1584 91),Z2483,Z3616⟩,⟨Z791,Z1858,Z2860,Z3829⟩,⟨(R u7 Z1148 7),(R (R Z2166 u105 105) u122 122),(R (R Z3183 u30 30) u58 58),Z3991⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4164,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1447,Z2369,Z3427⟩,⟨Z599,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u51 Z2656 51),Z3665⟩,⟨Z875,(R u37 Z1912 37),Z2893,Z3866⟩,⟨Z1200,(R (R Z2222 u105 105) u123 123),Z3247,Z4014⟩⟩⟩,⟨⟨⟨⟨Z156,Z4062,Z156,Z156⟩,(R u57 Z1242 57),Z2269,Z3304⟩,⟨Z456,Z1537,(R Z2404 u39 39),Z3508⟩,⟨Z679,Z1712,Z2767,Z3742⟩,⟨(R Z1021 u83 83),Z2029,(R u57 (R u51 Z3013 51) 57),Z3944⟩⟩,⟨⟨⟨Z247,Z4110,Z247,Z247⟩,(R u91 Z1373 91),Z2330,Z3322⟩,⟨(R (R Z514 u3 3) u27 27),Z1556,(R (R Z2456 u44 44) u64 64),Z3568⟩,⟨(R u71 Z739 71),Z1831,Z2810,Z3789⟩,⟨(R (R Z1123 u82 82) u85 85),(R u57 Z2080 57),(R u57 Z3110 57),Z3973⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4146,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u91 Z1430 91),Z2351,Z3382⟩,⟨Z577,Z1589,Z2487,Z3620⟩,⟨Z797,Z1869,Z2872,Z3835⟩,⟨(R u71 Z1175 71),Z2170,(R (R Z3206 u122 122) u125 125),Z3996⟩⟩,⟨⟨(R u1 Z392 1),(R Z1472 u30 30),Z2373,Z3434⟩,⟨Z618,Z1634,Z2666,Z3674⟩,⟨(R (R Z887 u17 17) u50 50),Z1931,Z2908,Z3875⟩,⟨Z1209,Z2253,(R (R Z3260 u123 123) u125 125),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4028 u50 50) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1217,Z2258,Z3293⟩,⟨Z440,(R (R (R Z1499 u85 85) u89 89) u125 125),Z2378,Z3446⟩,⟨Z641,Z1642,Z2693,Z3708⟩,⟨Z971,(R u101 Z1937 101),(R u57 Z2921 57),Z3880⟩⟩,⟨⟨⟨Z161,Z4071,Z161,Z161⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2276,Z3309⟩,⟨Z478,Z1542,Z2414,Z3519⟩,⟨Z700,Z1749,(R Z2778 u50 50),Z3756⟩,⟨(R (R Z1046 u5 5) u17 17),Z2051,(R (R (R Z3076 u28 28) u44 44) u58 58),Z3957⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4133,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2339,Z3331⟩,⟨(R (R Z541 u67 67) u73 73),Z1569,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3596⟩,⟨(R u71 Z748 71),Z1847,Z2821,Z3813⟩,⟨Z1129,(R (R Z2140 u44 44) u58 58),(R u57 Z3118 57),Z3979⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4152,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1435,Z2359,Z3395⟩,⟨Z589,Z1595,(R u51 Z2619 51),Z3644⟩,⟨Z802,Z1905,(R Z2884 u64 64),Z3858⟩,⟨Z1191,(R Z2194 u44 44),Z3230,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4033,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1222,Z2262,Z3297⟩,⟨Z446,Z1530,Z2383,Z3456⟩,⟨Z652,Z1652,(R u37 Z2710 37),Z3716⟩,⟨Z989,Z1957,(R u57 Z2928 57),Z3884⟩⟩,⟨⟨⟨Z185,Z4076,Z185,Z185⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u37 Z2294 37),Z3314⟩,⟨(R (R Z487 u66 66) u73 73),Z1546,Z2427,Z3531⟩,⟨(R u7 Z716 7),Z1765,Z2799,Z3760⟩,⟨Z1083,Z2056,(R (R Z3099 u122 122) u123 123),Z3961⟩⟩,⟨⟨⟨Z288,Z4138,Z288,Z288⟩,(R u91 Z1423 91),Z2343,Z3339⟩,⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z1581,Z2468,Z3613⟩,⟨Z787,Z1853,(R (R (R Z2855 u103 103) u115 115) u117 117),Z3826⟩,⟨(R u7 Z1143 7),Z2156,(R (R Z3179 u58 58) u64 64),Z3984⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z4157 u50 50) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1439,Z2366,Z3412⟩,⟨Z596,Z1606,(R u51 Z2653 51),Z3658⟩,⟨Z807,(R u37 Z1909 37),Z2890,Z3862⟩,⟨Z1196,(R Z2218 u105 105),(R Z3234 u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨Z141,Z4058,Z141,Z141⟩,Z1226,Z2266,Z3301⟩,⟨Z453,Z1534,Z2392,Z3495⟩,⟨(R (R Z676 u16 16) u30 30),Z1656,Z2755,Z3724⟩,⟨(R (R Z1017 u82 82) u83 83),Z2024,(R u57 Z3002 57),Z3940⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4106,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R Z1337 u89 89) u122 122),(R u101 Z2317 101),Z3318⟩,⟨Z494,Z1552,(R Z2434 u103 103),Z3563⟩,⟨(R u7 Z723 7),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z2806,Z3764⟩,⟨(R Z1100 u30 30),(R u57 Z2070 57),(R Z3103 u123 123),Z3968⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4143,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u91 Z1427 91),Z2347,Z3372⟩,⟨Z573,(R u91 Z1585 91),Z2484,Z3617⟩,⟨Z794,Z1860,Z2863,Z3830⟩,⟨(R u7 Z1149 7),(R (R Z2167 u105 105) u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3992⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4165,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1462,Z2370,Z3430⟩,⟨Z602,(R (R (R Z1630 u16 16) u30 30) u64 64),(R u51 Z2657 51),Z3666⟩,⟨Z876,(R u37 Z1913 37),Z2901,Z3868⟩,⟨Z1201,Z2250,Z3257,Z4015⟩⟩⟩,⟨⟨⟨⟨Z157,Z4063,Z157,Z157⟩,(R u57 Z1245 57),Z2270,Z3305⟩,⟨Z457,Z1538,(R Z2408 u39 39),Z3509⟩,⟨Z680,Z1723,Z2768,Z3746⟩,⟨(R Z1022 u82 82),Z2031,Z3052,Z3951⟩⟩,⟨⟨⟨Z261,Z4111,Z261,Z261⟩,(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2332,Z3324⟩,⟨(R (R Z519 u3 3) u27 27),Z1557,(R (R Z2457 u16 16) u44 44),Z3569⟩,⟨(R u71 Z740 71),(R Z1839 u44 44),(R u51 Z2811 51),Z3791⟩,⟨(R (R Z1124 u82 82) u85 85),Z2117,(R u57 Z3111 57),(R (R Z3974 u50 50) u114 114)⟩⟩,⟨⟨⟨Z334,(R (R Z4147 u50 50) u114 114),Z334,Z334⟩,Z1431,Z2353,Z3384⟩,⟨Z581,(R u91 Z1590 91),(R u51 Z2613 51),Z3632⟩,⟨Z798,Z1870,Z2875,Z3837⟩,⟨Z1182,Z2183,(R (R Z3207 u122 122) u125 125),Z3997⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z1495 u85 85) u89 89) u125 125),Z2374,Z3437⟩,⟨(R Z621 u5 5),Z1635,Z2667,Z3689⟩,⟨(R (R Z889 u17 17) u50 50),(R u101 Z1932 101),Z2909,Z3876⟩,⟨Z1210,Z2254,(R Z3262 u123 123),Z4022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
