import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116560312827956) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436579) (lf 6241787981) (lf 17248952513)) (node (node (lf 647199) (lf 16644595832) (lf 647199) (lf 647199)) (lf 130304007577765) (lf 136904298930391) (lf 3375413)) (node (lf 17044108140563) (lf 104465886920854) (lf 1876069) (lf 3506545)) (node (lf 12819095707) (lf 1153027620231053472) (lf 132507057823917) (lf 126454038577176))) (node (node (node (lf 10000343173) (lf 117659958689846) (lf 10000343173) (lf 10000343173)) (lf 30239321546787) (lf 647239) (lf 3449251)) (node (node (lf 10805715081) (lf 14362992726) (lf 10805715081) (lf 10805715081)) (lf 16040452263) (lf 9150593986187843240088) (lf 3522881)) (node (lf 10330320810210796666888) (lf 35738221977645) (lf 7449927719) (lf 10200743943)) (node (lf 53330676293649) (lf 112713432342661) (lf 1974385) (lf 123155772080156))) (node (node (node (lf 1630343) (lf 15301640250) (lf 1630343) (lf 1630343)) (lf 1333091880732508196) (lf 132505178579145) (lf 3211543)) (node (node (lf 29139004465171) (lf 131955623329876) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783085) (lf 15101304989) (lf 3178833)) (node (lf 972865490711117960) (lf 1564735) (lf 132506789404873) (lf 13422878792)) (node (lf 123708011454609) (lf 127008023060679) (lf 1040471) (lf 116559507521576))) (node (node (node (lf 110512261177481) (lf 136352327729216) (lf 110512261177481) (lf 110512261177481)) (lf 32438613270563) (lf 120960776315028) (lf 3178785)) (node (node (lf 117108525670547) (lf 136354743648356) (lf 117108525670547) (lf 117108525670547)) (lf 33538661720085) (lf 53332689952801) (lf 3514795)) (node (lf 8117288054694580748428) (lf 35738221944865) (lf 8855486620552901755048) (lf 85772107743256)) (node (lf 24741763391523) (lf 128107668971721) (lf 1941725) (lf 116559775957036)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 14027432133) (lf 141303956119745)) (node (node (lf 1433745) (lf 13893173320) (lf 1433745) (lf 1433745)) (lf 8707709976289488437388) (lf 136903762043033) (lf 3506485)) (node (lf 84023517546408279781031942) (lf 104465886920854) (lf 1603340847750348836) (lf 3424633)) (node (lf 14966841503) (lf 581699) (lf 15906676909) (lf 92369446043676))) (node (node (node (lf 11074117765) (lf 131953610063926) (lf 11074117765) (lf 11074117765)) (lf 88859811120685952352403462) (lf 1695943) (lf 3383707)) (node (node (lf 14027202705) (lf 15435874383) (lf 14027202705) (lf 14027202705)) (lf 35737416622121) (lf 6376087579) (lf 3211591)) (node (lf 1261025489527668744) (lf 11658617006051033448476) (lf 131407143297191) (lf 11275395112)) (node (lf 123705863954589) (lf 125908377247941) (lf 1657386792527724592) (lf 136349911810076))) (node (node (node (lf 22541666230281) (lf 1032250) (lf 22541666230281) (lf 22541666230281)) (lf 1333091880732491784) (lf 132505178546321) (lf 3408153)) (node (node (lf 29138736029701) (lf 125358687682646) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766697) (lf 14832738461) (lf 3391829)) (node (lf 50031738724379) (lf 69823350956091) (lf 128108608430249) (lf 14228185172)) (node (lf 8265006124671624773776) (lf 1646665) (lf 712759) (lf 126455112319016))) (node (node (node (lf 7379454313395251101828) (lf 1695939) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10994736881380318601250) (lf 52232641372183) (lf 3375401)) (node (node (lf 99516071190661) (lf 15436071014) (lf 99516071190661) (lf 99516071190661)) (lf 169328347742228) (lf 12986944728738600452128) (lf 3424613)) (node (lf 8117414157133615890572) (lf 11806208975238779502624) (lf 7449960491) (lf 100065759117336)) (node (lf 24741763391493) (lf 8560262138234951729288) (lf 17248919741) (lf 126455380754476)))) (node (node (node (node (lf 1597603) (lf 12214288438) (lf 1597603) (lf 1597603)) (lf 125906229502117) (lf 15906480325) (lf 3195139)) (node (node (lf 1695919) (lf 125357748158536) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 136903762026697) (lf 3195197)) (node (lf 118208171548823) (lf 1414163272302936090) (lf 128108474179749) (lf 3539321)) (node (lf 53330676293663) (lf 46734412161093) (lf 1957999) (lf 10469457948))) (node (node (node (lf 13221798021) (lf 548922) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 62128917192781) (lf 3162383)) (node (node (lf 10134659219) (lf 16643981391) (lf 10134659219) (lf 10134659219)) (lf 26941055115281) (lf 53332555767885) (lf 3424585)) (node (lf 88520954912905) (lf 106115557073053) (lf 127558852591782) (lf 12214255623)) (node (lf 106113677893785) (lf 8412670172896167502018) (lf 8892402629997261095088) (lf 100066832859176))) (node (node (node (lf 79791760533807327459983364) (lf 12885549120) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104984289445) (lf 186923151433796) (lf 3522841)) (node (node (lf 46731190509573) (lf 14362329174) (lf 46731190509573) (lf 46731190509573)) (lf 106114751733905) (lf 69825498701915) (lf 3539285)) (node (lf 18143888236565) (lf 69823216705591) (lf 136904835899593) (lf 15301640199)) (node (lf 2617548835) (lf 1477224663142154248) (lf 140754200363224) (lf 98967589650476))) (node (node (node (lf 42334217805837) (lf 14362894422) (lf 42334217805837) (lf 42334217805837)) (lf 1417261) (lf 122060287959190) (lf 3506473)) (node (lf 117108525670533) (lf 103366241058964) (lf 141302345490593) (lf 3359083)) (node (lf 4228112407) (lf 141300197744829) (lf 62129722712109) (lf 13087473688)) (node (lf 55528088969221) (lf 745551) (lf 8523735103) (lf 100067638165556)))) (node (node (node (node (lf 2483200005) (lf 109963377180726) (lf 2483200005) (lf 2483200005)) (lf 8412526040113757855906) (lf 15906480269) (lf 3326211)) (node (node (lf 82209907429036952849055752) (lf 13422805064) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040468655) (lf 123709622395033) (lf 3408193)) (node (lf 118209782210711) (lf 35738222026781) (lf 127558718357668) (lf 3359103)) (node (lf 53328528777233) (lf 55531042021381) (lf 110621361574202983892762670) (lf 109961632350236))) (node (node (node (lf 581639) (lf 1695802) (lf 581639) (lf 581639)) (lf 8486285992611741450374) (lf 62128917192721) (lf 3326223)) (node (node (lf 1220629) (lf 117661971955796) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 123709890928845) (lf 3162443)) (node (lf 7969714099905612644488) (lf 12685058221) (lf 136904835916005) (lf 12885426183)) (node (lf 123708011454621) (lf 8412670172895966150788) (lf 991335) (lf 13087604776))) (node (node (node (lf 92919001325701) (lf 123158187999296) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915957384) (lf 121510599237781) (lf 3440925)) (node (node (lf 86321931657363) (lf 136354475212896) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 123710025162911) (lf 3408225)) (node (lf 51131384569877) (lf 106115691372703) (lf 136905372803241) (lf 16643981319)) (node (lf 11208532131) (lf 128107668906183) (lf 140754200363224) (lf 13087637548))) (node (node (node (lf 112711552868493) (lf 15435874371) (lf 112711552868493) (lf 112711552868493)) (lf 90673421238059478307651620) (lf 119311441764553) (lf 3391789)) (node (lf 7822122132367603810436) (lf 103366241058964) (lf 9445746397716005191840) (lf 3408241)) (node (lf 10805829783) (lf 141300197630113) (lf 62129722466349) (lf 116558433779736)) (node (lf 99517145063587) (lf 1679555) (lf 17249018097) (lf 13087703092))))) (node (node (node (node (node (lf 1204357) (lf 117659824472116) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 6241755205) (lf 17248821441)) (node (node (lf 647215) (lf 1032259) (lf 647215) (lf 647215)) (lf 8707709976289488486564) (lf 123709622509721) (lf 3391797)) (node (lf 30238247673875) (lf 12752183462) (lf 59930162274341) (lf 3539313)) (node (lf 14966579355) (lf 1153027620096835744) (lf 16175177933) (lf 131951596797976))) (node (node (node (lf 11074084997) (lf 123157516910646) (lf 11074084997) (lf 11074084997)) (lf 56627600613411) (lf 778319) (lf 3482023)) (node (node (lf 11879456905) (lf 15034081376) (lf 11879456905) (lf 11879456905)) (lf 16040583343) (lf 9150593986187708924056) (lf 3547567)) (node (lf 1261025489527685140) (lf 35738221977629) (lf 61029808136231) (lf 10201653272)) (node (lf 87046200935750735069642768) (lf 125908377215173) (lf 1657386792662171728) (lf 125354795368476))) (node (node (node (lf 1122313) (lf 15435874362) (lf 1122313) (lf 1122313)) (lf 10920688686960707141640) (lf 132506252353741) (lf 3227927)) (node (node (lf 46732801122323) (lf 136353669906516) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783081) (lf 14832804045) (lf 3293521)) (node (lf 1269787) (lf 35738356244535) (lf 132506789404841) (lf 1695751)) (node (lf 7084274890716363292816) (lf 7896134315035445444742) (lf 1040439) (lf 117659019165736))) (node (node (node (lf 110512261243017) (lf 12885934144) (lf 110512261243017) (lf 110512261243017)) (lf 58827831877675) (lf 118761551593620) (lf 3359011)) (node (node (lf 117110136283283) (lf 15301853284) (lf 117110136283283) (lf 117110136283283)) (lf 1387141674136010772) (lf 53332555735073) (lf 3539297)) (node (lf 8117414157133615939732) (lf 11806208975238779502624) (lf 9150666052579047833768) (lf 92369177608216)) (node (lf 29139809902627) (lf 8560262142083443769540) (lf 1941693) (lf 117659287601196)))) (node (node (node (node (lf 1335431) (lf 131953475846196) (lf 1335431) (lf 1335431)) (lf 125906229469349) (lf 14832771277) (lf 1157561459784024256)) (node (node (lf 1695889) (lf 116561655005256) (lf 1695889) (lf 1695889)) (lf 1433647) (lf 123709622493385) (lf 3522869)) (node (lf 100615582834835) (lf 104465886920854) (lf 195719848296484) (lf 3449251)) (node (lf 1318945) (lf 1614019) (lf 130307497500845) (lf 94568469331996))) (node (node (node (lf 13221601413) (lf 136351656640566) (lf 13221601413) (lf 13221601413)) (lf 100616656707747) (lf 1827023) (lf 3178761)) (node (node (lf 1543675923) (lf 15436734566) (lf 1543675923) (lf 1543675923)) (lf 62125695688745) (lf 1810525) (lf 3227975)) (node (lf 88520954929301) (lf 106115557138605) (lf 130857454854342) (lf 11543830572)) (node (lf 106113677910169) (lf 117111747289221) (lf 141303419363505) (lf 10470015004))) (node (node (node (lf 40133852274697) (lf 12885450816) (lf 40133852274697) (lf 40133852274697)) (lf 92919941079177) (lf 8855446076609906933904) (lf 3424537)) (node (node (lf 46730922074117) (lf 126458199326806) (lf 46730922074117) (lf 46730922074117)) (lf 97318390276241) (lf 1008927826794610844) (lf 3424597)) (node (lf 10404368998033204142098) (lf 69823350956087) (lf 136905372803301) (lf 14362001415)) (node (lf 8265006124671624741008) (lf 44535120437257) (lf 2039929) (lf 131952670539816))) (node (node (node (lf 1155085) (lf 14227767363) (lf 1155085) (lf 1155085)) (lf 96218878664867) (lf 119311441649815) (lf 3408169)) (node (node (lf 117108257235077) (lf 136355548954736) (lf 117108257235077) (lf 117108257235077)) (lf 1387141674136010772) (lf 1585320401457250336) (lf 3457381)) (node (lf 2214846487) (lf 1441187619047604256) (lf 1630363545496281130) (lf 10201022488)) (node (lf 55528357437477) (lf 8560262142083443769480) (lf 17248788669) (lf 131952938975276)))) (node (node (node (node (lf 873787397950718084) (lf 105565330604086) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565637) (lf 13758931085) (lf 3227907)) (node (node (lf 927837191354318982) (lf 126457259802696) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 119311307448473) (lf 3277119)) (node (lf 118209782161559) (lf 1548349) (lf 129757943210180) (lf 3187075)) (node (lf 18143888220177) (lf 55530505183301) (lf 69826572574827) (lf 105563585773596))) (node (node (node (lf 73735) (lf 1597498) (lf 73735) (lf 73735)) (lf 127005875298467) (lf 62128917192777) (lf 3211535)) (node (node (lf 10403094675) (lf 16644694136) (lf 10403094675) (lf 10403094675)) (lf 62125695672361) (lf 53332555767837) (lf 3457353)) (node (lf 119307817394325) (lf 12953559213) (lf 1071984270166769830) (lf 12214919222)) (node (lf 123705863938201) (lf 7822338331541218279556) (lf 9445818464107209818288) (lf 11274764328))) (node (node (node (lf 79791760605864921497911300) (lf 13893107776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 792726454291169416) (lf 186923151433748) (lf 3195163)) (node (node (lf 46732801187861) (lf 125359358771296) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607913) (lf 69825498701911) (lf 3178845)) (node (lf 15944730714125) (lf 69823216705567) (lf 136904835899561) (lf 15301927012)) (node (lf 2885984291) (lf 1477224663142137864) (lf 17181909224) (lf 100067101294636))) (node (node (node (lf 9887797112474236461060) (lf 15033983072) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26941055131685) (lf 118761685827734) (lf 3522857)) (node (lf 117110136348821) (lf 12617949348) (lf 141302345441441) (lf 3162479)) (node (lf 6375596055) (lf 141300197744817) (lf 59930565189677) (lf 109961363914776)) (node (lf 55528894341157) (lf 876623) (lf 8523604031) (lf 12080070708)))) (node (node (node (node (lf 4630814725) (lf 12214460470) (lf 4630814725) (lf 4630814725)) (lf 8412490009117514285188) (lf 8707854109071898083468) (lf 3350935)) (node (node (lf 9731940489) (lf 14227767375) (lf 9731940489) (lf 9731940489)) (lf 12819226795) (lf 136904298930329) (lf 3440961)) (node (lf 6715326495144419672198) (lf 33539064504365) (lf 129757741613220) (lf 3383707)) (node (lf 53330676293661) (lf 97926090784102505085681668) (lf 132507192058031) (lf 13892812828))) (node (node (node (lf 1122439) (lf 14227767354) (lf 1122439) (lf 1122439)) (lf 1384489) (lf 101553310987325458780586000) (lf 3490065)) (node (node (lf 15944596496403) (lf 123159530176596) (lf 15944596496403) (lf 15944596496403)) (lf 62125695639569) (lf 15101305045) (lf 3195211)) (node (lf 972865490711134356) (lf 12685058205) (lf 128108608659657) (lf 12886007872)) (node (lf 106113677861009) (lf 1630279) (lf 991319) (lf 109962437656616))) (node (node (node (lf 110511187370117) (lf 125357211287616) (lf 110511187370117) (lf 110511187370117)) (lf 1044931881915941000) (lf 119311307415701) (lf 3490077)) (node (node (lf 99516071190675) (lf 15033417824) (lf 99516071190675) (lf 99516071190675)) (lf 8855234388183685070992) (lf 123160269275294) (lf 3440993)) (node (lf 85837127663781805736280084) (lf 105565935485086) (lf 132506789159081) (lf 16644104312)) (node (lf 11476967587) (lf 128106595147913) (lf 2105581) (lf 109962706092076))) (node (node (node (lf 112711552966797) (lf 15436636262) (lf 112711552966797) (lf 112711552966797)) (lf 90673421238057828838834188) (lf 136903762043093) (lf 3440941)) (node (lf 7822230218758660702340) (lf 1499191) (lf 9445746397716005126304) (lf 3441009)) (node (lf 12819112095) (lf 869299194305052832) (lf 59930162339885) (lf 117657945423896)) (node (lf 125905424130211) (lf 13826097346) (lf 17249018081) (lf 109963242962996))))) (node (node (node (node (node (lf 1335429) (lf 123157382692916) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 5167947789) (lf 141303956250849)) (node (node (lf 9961593105864873607174) (lf 1597566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486540) (lf 136903762043081) (lf 3424565)) (node (lf 30238650343447) (lf 12752183446) (lf 195720318328900) (lf 3252619)) (node (lf 12819095703) (lf 1597507) (lf 16175177901) (lf 136349643374616))) (node (node (node (lf 13221568645) (lf 125356540198966) (lf 13221568645) (lf 13221568645)) (lf 30239724216359) (lf 909391) (lf 3514795)) (node (node (lf 14026940553) (lf 15301640271) (lf 14026940553) (lf 14026940553)) (lf 1450033) (lf 6376104027) (lf 3178821)) (node (lf 1261021641035644936) (lf 35738221912093) (lf 131407277777063) (lf 10470088732)) (node (lf 88521357631641) (lf 117111478853765) (lf 1657386792662171696) (lf 126454307012636))) (node (node (node (lf 22541666164741) (lf 16107044922) (lf 22541666164741) (lf 22541666164741)) (lf 1333088032240467976) (lf 132505178579089) (lf 3277079)) (node (node (lf 29139004497941) (lf 14228111444) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849705) (lf 121510330736797) (lf 3342673)) (node (lf 32437673631771) (lf 35738356244527) (lf 136904835915977) (lf 1695879)) (node (lf 8264866511433774596240) (lf 8486430125394151096454) (lf 843863) (lf 123156577386536))) (node (node (node (lf 6198790635083801870468) (lf 13423370312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 58827831894059) (lf 120960574849172) (lf 3211559)) (node (node (lf 99516339658901) (lf 131956831289446) (lf 99516339658901) (lf 99516339658901)) (lf 169328817643556) (lf 1585320401457348688) (lf 3375461)) (node (lf 8117414157133615939724) (lf 1441187619047702576) (lf 9150666052578913616040) (lf 94568200896536)) (node (lf 55528088969251) (lf 7969930299079227113608) (lf 1810621) (lf 123156845821996)))) (node (node (node (node (lf 1335443) (lf 136351522422836) (lf 1335443) (lf 1335443)) (lf 125905424130181) (lf 15906513101) (lf 3162371)) (node (node (lf 1433759) (lf 117661166649416) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 136904298930389) (lf 3359035)) (node (lf 118207768879251) (lf 1414164371881812010) (lf 1603340847750348836) (lf 3473785)) (node (lf 18144022470681) (lf 1630403) (lf 15906480301) (lf 98966515908636))) (node (node (node (lf 11074183301) (lf 12214845494) (lf 11074183301) (lf 11074183301)) (lf 127004935774371) (lf 1958095) (lf 3227913)) (node (node (lf 1812127763) (lf 16107044943) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 53332555817045) (lf 3342663)) (node (lf 119307280507029) (lf 106115557138589) (lf 130857454854310) (lf 12080021511)) (node (lf 123708011454623) (lf 125907840311429) (lf 132507057856689) (lf 94569274638376))) (node (node (node (lf 40134926016521) (lf 13087801408) (lf 40134926016521) (lf 40134926016521)) (lf 128104447402149) (lf 1744981) (lf 3473689)) (node (node (lf 46732801155093) (lf 131955757547606) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766673) (lf 1826911) (lf 3473749)) (node (lf 10604470418) (lf 69823350956079) (lf 132506789388489) (lf 14362402902)) (node (lf 8265006124671490523280) (lf 1477224663142154308) (lf 3080313) (lf 136350717116456))) (node (node (node (lf 24740957921293) (lf 14228676692) (lf 24740957921293) (lf 24740957921293)) (lf 11678351531) (lf 122060287959238) (lf 3424553)) (node (node (lf 117110136316053) (lf 16107159664) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136010772) (lf 1585320401323032608) (lf 3506533)) (node (lf 4228128799) (lf 1441187618913386528) (lf 1941613) (lf 105563317338136)) (node (lf 29139809902597) (lf 8560262142083443753096) (lf 140753327849660) (lf 136350985551916)))) (node (node (node (node (lf 2483101701) (lf 12214362166) (lf 2483101701) (lf 2483101701)) (lf 125906229436549) (lf 15906611405) (lf 3252619)) (node (node (lf 1187857) (lf 131954818023496) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 136903762026649) (lf 3350935)) (node (lf 100615985488019) (lf 35738222026805) (lf 129757943210148) (lf 3219847)) (node (lf 35736342732825) (lf 55531042054213) (lf 69826572574823) (lf 10469531676))) (node (node (node (lf 188423) (lf 13422362682) (lf 188423) (lf 188423)) (lf 127005875364007) (lf 53331750363153) (lf 3244303)) (node (node (lf 10403111059) (lf 1032271) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 53332555702301) (lf 3490121)) (node (lf 119307280490633) (lf 12953559197) (lf 130857387475110) (lf 475143)) (node (lf 106113677893777) (lf 8412634141899923931268) (lf 9445818463007429755056) (lf 105564391079976))) (node (node (node (lf 84122371432581) (lf 116561118134336) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915957412) (lf 186922681532436) (lf 3277083)) (node (node (lf 46732801122309) (lf 126458870415456) (lf 46732801122309) (lf 46732801122309)) (lf 132503030800529) (lf 69825498701855) (lf 3318163)) (node (lf 33537319477269) (lf 96114251522628260181950494) (lf 128108474212521) (lf 15436144742)) (node (lf 2886000675) (lf 119310502125765) (lf 17181909208) (lf 11543199788))) (node (node (node (lf 86321394720901) (lf 15301640259) (lf 86321394720901) (lf 86321394720901)) (lf 59926672416811) (lf 122060220711062) (lf 3162411)) (node (lf 117110136283269) (lf 12617949332) (lf 141302345375905) (lf 3285391)) (node (lf 86441664369572614550798358) (lf 141300197744801) (lf 62129722662989) (lf 10201194520)) (node (lf 55528357404677) (lf 12175328519692063703106) (lf 69826438225983) (lf 105565196386356)))) (node (node (node (node (lf 78582687194285503361908741) (lf 13893025846) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8412526040113757855876) (lf 1695823) (lf 3391749)) (node (node (lf 10805715085) (lf 14228774996) (lf 10805715085) (lf 10805715085)) (lf 16040452267) (lf 136903761928345) (lf 3473729)) (node (lf 7895918115861830975622) (lf 33539064504349) (lf 1062977070777794724) (lf 3473791)) (node (lf 53328528744465) (lf 117111747322053) (lf 131957436039342) (lf 116558702215196))) (node (node (node (lf 1237127) (lf 14362001466) (lf 1237127) (lf 1237127)) (lf 26940786647049) (lf 101553901283135817486237712) (lf 3490067)) (node (node (lf 29138736029715) (lf 125358553464916) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446929) (lf 123709890928797) (lf 3244363)) (node (lf 972861642219094152) (lf 12684992669) (lf 128108608659625) (lf 1105987)) (node (lf 123705863905425) (lf 56630687899719) (lf 991287) (lf 11274936360))) (node (node (node (lf 110512261111941) (lf 126456722931776) (lf 110512261111941) (lf 110512261111941)) (lf 1400875) (lf 120960776315076) (lf 3522845)) (node (node (lf 117108257235091) (lf 126459138850916) (lf 117108257235091) (lf 117108257235091)) (lf 8855301943827497287824) (lf 122609909481630) (lf 3473761)) (node (lf 85837127663781805736230924) (lf 105015575691422) (lf 136904835670185) (lf 1032199)) (node (lf 93469629776035) (lf 119310502109321) (lf 2105565) (lf 11543371820))) (node (node (node (lf 774704907479523460) (lf 16107724912) (lf 774704907479523460) (lf 774704907479523460)) (lf 90673421238059478307602444) (lf 119311441764505) (lf 3457325)) (node (lf 7822230220957683957892) (lf 34638307581975) (lf 9445746397715736690848) (lf 3457393)) (node (lf 14966595743) (lf 1153027620231151792) (lf 16175177957) (lf 123155503644696)) (node (lf 99517413499043) (lf 1679437) (lf 17249018049) (lf 12080242740))))) (node (node (node (node (node (lf 1597573) (lf 125356405981236) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 7315496973) (lf 141303956250817)) (node (node (lf 1302673) (lf 13422420040) (lf 1302673) (lf 1302673)) (lf 8707709974640019669132) (lf 119311441666201) (lf 3473717)) (node (lf 47832447000599) (lf 12282282134) (lf 195720318328868) (lf 3408249)) (node (lf 14966579351) (lf 565315) (lf 15906676941) (lf 10201579544))) (node (node (node (lf 10000375941) (lf 126456051843126) (lf 10000375941) (lf 10000375941)) (lf 56628540153895) (lf 1712335) (lf 3547567)) (node (node (lf 11879587985) (lf 15302516836) (lf 11879587985) (lf 11879587985)) (lf 62125695688749) (lf 6241869851) (lf 3227973)) (node (lf 1261025489527685128) (lf 33538661785629) (lf 128108608413863) (lf 11274616839)) (node (lf 106113677910173) (lf 125907571875973) (lf 1657386792661942320) (lf 131951865233436))) (node (node (node (lf 40134925950981) (lf 16643981370) (lf 40134925950981) (lf 40134925950981)) (lf 1333091880732508168) (lf 132506252353737) (lf 3326231)) (node (node (lf 46731190542357) (lf 123159664394326) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607919) (lf 14832803997) (lf 3375445)) (node (lf 32437539397651) (lf 35738356244511) (lf 136904835915945) (lf 14227767303)) (node (lf 8265006124671624773784) (lf 8486466157489704943750) (lf 843831) (lf 125355600674856))) (node (node (node (lf 7379382255801213173892) (lf 1695811) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10994520702001000833058) (lf 1761367) (lf 3309863)) (node (node (lf 117108525703317) (lf 136354877866086) (lf 117108525703317) (lf 117108525703317)) (lf 169328817643540) (lf 1585320401457348640) (lf 3391845)) (node (lf 8117414155484147122316) (lf 1441187619047702560) (lf 7449976939) (lf 98966247473176)) (node (lf 29140078370853) (lf 8560226109437932765320) (lf 17248919773) (lf 125355869110316)))) (node (node (node (node (lf 1597587) (lf 12080627764) (lf 1597587) (lf 1597587)) (lf 99517413499013) (lf 14832738501) (lf 3187075)) (node (node (lf 1695903) (lf 123158724870216) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 123709622493337) (lf 3391803)) (node (lf 100615985504407) (lf 1414164371881811994) (lf 130307766132901) (lf 3506553)) (node (lf 53328528793625) (lf 1613893) (lf 1080994217999302828) (lf 100066027552796))) (node (node (node (lf 13221666949) (lf 12885426234) (lf 13221666949) (lf 13221666949)) (lf 100617059377319) (lf 1712209) (lf 3178765)) (node (node (lf 1234000593027235859) (lf 16107823216) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 35737416605737) (lf 53332555816989) (lf 3408201)) (node (lf 88520954929289) (lf 12953559221) (lf 1071984270166769830) (lf 12080701492)) (node (lf 88521223381137) (lf 125908377182341) (lf 9445818464107210014928) (lf 98967321215016))) (node (node (node (lf 40134926082057) (lf 109964048269376) (lf 40134926082057) (lf 40134926082057)) (lf 97318121824393) (lf 51132995510293) (lf 3490073)) (node (node (lf 29139004465157) (lf 136353804124246) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607917) (lf 53332690034775) (lf 3490133)) (node (lf 1286173) (lf 69823350956063) (lf 132506789388457) (lf 15033491552)) (node (lf 1335331) (lf 1477220814650114056) (lf 141303956185305) (lf 11275321384))) (node (node (node (lf 24740957888517) (lf 14362001475) (lf 24740957888517) (lf 24740957888517)) (lf 11678343330) (lf 999917878962077846) (lf 3457321)) (node (node (lf 99516339626117) (lf 16644030584) (lf 99516339626117) (lf 99516339626117)) (lf 103915996881045) (lf 141302345490653) (lf 3539301)) (node (lf 2080595991) (lf 106115691421873) (lf 62129722712165) (lf 10201096216)) (node (lf 55528894308389) (lf 647245) (lf 8523735135) (lf 11543756844)))) (node (node (node (node (lf 4630585349) (lf 13087719478) (lf 4630585349) (lf 4630585349)) (lf 6641602578041397330052) (lf 14832738445) (lf 3260675)) (node (node (lf 5436088337) (lf 136352864600136) (lf 5436088337) (lf 5436088337)) (lf 12819243183) (lf 136904298930377) (lf 3375425)) (node (lf 118209782145171) (lf 35738222026797) (lf 1062977070777794724) (lf 3416479)) (node (lf 53328528777241) (lf 46734143692805) (lf 69826572574767) (lf 13087506460))) (node (node (node (lf 319495) (lf 647226) (lf 319495) (lf 319495)) (lf 6715398561535624495238) (lf 62127843385361) (lf 3260687)) (node (node (lf 84672462880915) (lf 1695870) (lf 84672462880915) (lf 84672462880915)) (lf 35737416572945) (lf 12839352759550854397980) (lf 3539273)) (node (lf 720660063086346376) (lf 103915996946589) (lf 132506789404901) (lf 1105978)) (node (lf 123705863938193) (lf 8412670170696942895236) (lf 1040505) (lf 11274838056))) (node (node (node (lf 92918464454789) (lf 117660629778496) (lf 92918464454789) (lf 92918464454789)) (lf 1044928033423917192) (lf 1531274456545656852) (lf 3391773)) (node (node (lf 83418980840616371454885892) (lf 131956428636256) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132504104607889) (lf 69825364451359) (lf 3375457)) (node (lf 51129237020685) (lf 106115691372719) (lf 136905372803273) (lf 16107233392)) (node (lf 1306066984232058915) (lf 128106595147973) (lf 16712007896) (lf 105564659515436))) (node (node (node (lf 112710479126669) (lf 15302418532) (lf 112710479126669) (lf 112710479126669)) (lf 59926672416805) (lf 123709622509781) (lf 3195179)) (node (lf 6641530511650192507012) (lf 12148048020) (lf 9445746397716005191888) (lf 3375473)) (node (lf 10805829787) (lf 106115557105825) (lf 62129722662957) (lf 13892780056)) (node (lf 95119098552483) (lf 1695949) (lf 1720444884026638398) (lf 12080144436)))) (node (node (node (node (lf 9463472261) (lf 116560447045686) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 663631) (lf 3416479)) (node (node (lf 11879456909) (lf 14362001487) (lf 11879456909) (lf 11879456909)) (lf 12819226791) (lf 8265118743802991411352) (lf 3506497)) (node (lf 1253401) (lf 33539064438813) (lf 1892455) (lf 3539327)) (node (lf 53330676293657) (lf 125907840344261) (lf 131407076245678) (lf 117658213859356))) (node (node (node (lf 1368199) (lf 15033172026) (lf 1368199) (lf 1368199)) (lf 10920688686960707141640) (lf 123709085556937) (lf 3195157)) (node (node (lf 46730922074131) (lf 126458065109076) (lf 46730922074131) (lf 46730922074131)) (lf 97318524526761) (lf 15101305037) (lf 3342667)) (node (lf 972865490711134344) (lf 864795044384964764) (lf 136905372803303) (lf 1597575)) (node (lf 123708011454617) (lf 98531217821735768159698950) (lf 1040487) (lf 13892911144))) (node (node (node (lf 92919001391241) (lf 131954281152576) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 990910679573102740) (lf 3440927)) (node (node (lf 99516339626131) (lf 131956697071716) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 1843297) (lf 3490145)) (node (lf 103914654638229) (lf 1581121) (lf 9150666052579048063144) (lf 1106046)) (node (lf 1351717) (lf 128106595131529) (lf 2105533) (lf 13892943916))) (node (node (node (lf 647185) (lf 16643981379) (lf 647185) (lf 647185)) (lf 103915728511141) (lf 123709622509769) (lf 3522861)) (node (lf 1237015) (lf 105015642742935) (lf 9445746396616225063072) (lf 3482023)) (node (lf 10671579287) (lf 1153027620231151776) (lf 132507057823949) (lf 125354526933016)) (node (lf 125905692565667) (lf 5436448837) (lf 17248952545) (lf 13893009460))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x212444288b707f615b42ed85870b1a2a3447187ef072a07cc518850481530cd42de882d1132221445b88f50b7623442e583fb0bda180c2e687070c3e1a0c36480a911c615941ca823108aa0c0c18380b906ea045c53a81628153212445b853d0f9e299c3f7807b0152106c1c7851108aa0a2405c837902d102a622580890152076a552c80f154a1eaa553c23114bd2a96069884915470c744804aa181262a7e03b8164953b01ec0b38287028609741884a9b866a06c42f68a99883205a254bc2d30b6904be0978252952b24240df8a909527042c0094a91893210fa547c51311c52a3645b888506260c7418d87ab0fde23d42c685ec947f221445b8a3f07f52a2e2c3851495130e84013841a950f16e42de88e9147a20b2542c7ef15070c6c4804a8184560c0a480c9010b9929fe2de882c94fb0ea428d4a7b862e0d9253cc07b051129de1ce847908b929d60bf814c94e3013c2e68a71024929ce2e6812314e31c3c537c6e10c9d29b6183830301fe0d04091836314d7245c3254a6991fa095c12a82970146024a533c31b125d2996157836506820d0c185882c949f293c10682570a2a146420880250765298e21983d094c31e1c52fc113060d24f6197893d14bb24242f64a5b878214ec298490192020b9a52cc2270481295e11382448d27073420783fa8cc3152c307c6070ba5087606682ec84330864002821c834706ec1688380812f025c1208249051a0214318860f0cc21b040d1804f08750d5604283550c6e1bd43494a55841a095a529c17d014e024a528c21303fe004a4c9c53b132524fe49f845c949f08341d78518949b14ac2988a4b85421672524c10f0125291e3cd8a458f2e0fea162c2c50125290e1e08942947f243c51f4a418b6e1eaa51fc39d08b90b1e16b82c701251ae630786b907e928f608989ee94770c541724439857a10e42d44a39878e15241e141cd8bda160c1fd41c7838e021c0e64a378306136a0d2c1a5012528d606682e69467142c518c91305c928be40681ef11c11b2e38586ca945b27643da4a2b8b2a168a514c3c108e91aee35d83f4944f03cc503465b8c4a196a512c20b05ed288e072833b05e9288630f86c908a9287e42d857d10bd28760fb825294371a5c314868d061d186e32383f50c361afa50cc5950b4d285e06f82f4942b0cec17a82f301be23f221fc43f09fd284e18a876a94230c8418a87d4941f0c543c84a0d8aba277a505c93508a928260738a07898e1182502c1fb04ad280e2858a018dd6188c34382ec93ff0ccc4d549fd83fa262232bc7170cad27ee19c89f98b0a17b24fbc4f709fe05f40e149f585da27b64f6868293e7188c38649f186860d8a4f7c3c108e5246648c836c93db187c34c836c924b249428649eb896613b24f4c2031311279e2fc85d293cb15f428a49e38b2a1e1a4f0c4910bad277e2fe85d293bb165443149db8d160ba24ecc5fd0ba9275e1c5838d07d1275622989d38dd61bfc36649c9845e27224e8c297139f05ec04949cd8bf621624e5c22b060d27261ab8300938f0b0c1178258938b188c343465d8c4e197233ec6ff0cf9270e161809293831be44dfc7170dcd23de47b89bd83f20bca4ddc50d13731b9c30f86f90b5126de19782f2936b15742eb49b3893a175a4d8c3eb07d210241dc49af8966268a4d6c4ed0c421b6a4d5c90f0bd9266624e899893530bcc17a80db1289269e1e085308ca7190438a8652934b1c5c33c49a389da25864b086c89343036c17a4925924a1b9a4cfc2e9133b1a1c4cdc6230dd6142a4ccc5510bad265e47f8698932b124c06e813c93270e8c28c46778e2a19da4c8c5890a29263e1cf851a931b0cac179498b8fb6262619c82f290db21b400949878e922274049498590ca1d0447e49838e161ba2419c8330e6e004a4c0c32f12ff082c179497d8fea17f4406497b893a121c46749798a7217424bbc47b0ba925d604283f50c661c5435d497386060c1c0c2811c92e30e3c231496f897a11824b6c48d12d712ec23049698a72174a4b3c69f0dbf1b8436f49658b9e14442314963892a175a4b0c7170db1257e38c86f692bb038c17a495b8bbe0bca4acc0ed12af0cbc17a495583360d9a4a9c5eb05e925460a1830e8e331c6c38c494f85720daa4a6c2f305ea038c47e494b8b2a16924a4c4d309cd251e0ca836c928b080410a8012928708c429849418bb6144c49fc3a907f524f62c383fa9277067c1b5468b8c4e1a2a49cc683126f1c5c3244935924e1a22499c0dd08c118ae0ef851480a7021402986310e2618aa498c0f305f11ab63568639810a186c31c492f83ce0b92496c1f305c924364868452925702e417a4929833e0d9a493c6250d9d076e144828503b609ba492c7170d31248e24a85d492430cbc1be491f802608e40588306923b000c006821a923715642e949198e12245e385869a922b05740ad806f028e051430ac001010a184438a86328c27000430a861292271a1c488c6ff0dd51a8631386a0921f130c1fd490d8d32242e38b86c8921312fc1fd490781720be2482c00107ea184c38286bc9207188434249018e0e23fe38b8682836f080c17941a9836e06a404948fd83f2082400948fb8a8608c412c48f9906a210441d839508a123de17982f50412036c00948f589920fea479c431096a13b2267c4af099e139a478c3a308b9) (ReplayFast.packedGroup 6 0xafc3d54a7581fe203c42480a911de221445b83fb158e06bc4718ae310c624242fc88ed034a226434285fb11b619242eb849d0f0e0334367c19f02451a162a2855d11d21f3c0f782b905ca1a0c30f866b0d32090452c8365043e2b2441641a5815223bc48485fb11b617742ef8ae310c6212444288b707f6203c56381af11c6069457c40b5816a29d20d2c8b70ebe077c0f981ef0fde1f3c34282e70172034c06687ab0f0e01ec143828902d20a4c16581a48d0b1a1448b81f30fde077c34086890c52189434686cf15721eac57fc0d315c12be605488ef1092221445b83fb101e2b1c0d788e314670e5451949099092221445b83fb101e02a44778ac7035e238c48480d3019a1eac3c388f50bda0cf43f781f305ca1a1c31186eb15ca22641ca87ef03e6142a572c49d0ba9242657188631092221445b83fb101e02a44778ac7035e238c17386870c461bac48487ab11ea17b419e87ef03e62b942e88af911322bf62ab88ed15f715dc2834af98fde07cc57bc2e715eb1a1c579c6230dd62bc61ca850a95cb07cc17386890c4a1b3c34386230dd61a0c30f869915ca174a577c27506192b9657488db0a160e5444c8aed093a067c3c349099092221445b83fb101e02a44778ac705ce1a2431286cf0d0a188432c81af11c62b3c46d89090baa2b9424d878695db155c2ae88ed0f9e0ae41b64ae39092221445b83fb101e02a44778ac70bfa2b643d580d305ce1a2437086cf15c612ac2294aeb890a1752571c0a911de212444288b707f6203c56381af11c617f456c87ab01a60b9c34486e10d9e2b8c3c386850c421964572c5d50ba62b9446d8ae9892e2264573c39508a92b96259819708ae05741c7839500d6106c1f0889895c7175424d849d11b62264570c4b315b70e5422b4ad991ea0cd42f64ac7862a2a34225c5fd10c506be0d780a911de203c44288b707f60b94341861f0cd61a6456387ab11ea112c05c80cd0f0e2b6c56c886295b717f454d4ad9910a22dc1fd8adb0f9e154c28a85130ba6081c20985f90fde2b64476818b056a0db256dc84915b6152c56fc8ed05720d9412083410686087c56ec30310592b6e44288b707f6144c2098ad90316174c2fc836d057223b256cc885116e23d40b48ad38bbe174a225c885116e2b1c3d588f5101e21240d782e50d06187c34c866b015223bc1fd844b0bbe17f42fc886311da2b643e782b915a60d944fa851306820d0c0c58413105a05a40b280b314ea0c1256cc0a911de203c0d782e50d12189436785530a260e3c22a444b910a22dc56387ab11ea203c0d782e5015223bc1fd85ed066a0cf443187ef08961f3c56bc5530ba5112e341861f0d3219ac1578ad30a26112c1cf889888971a2431286cf08952b560cf8ac095a714e412088e9043e089c416836515930d041814ac7901e06bc17286890c4a1b3c341861f0cd602a447788b7110a034c56488630bfa2b4446d8909158a263c44c87ef0896152c2a988ed0f9e0acc5634ad18d1218943678acf8966114a566c4890ba92b2e0cb8ac09593203c06981af05ca1a0c30f8699015223bc56485f90bf62a1c47688db05720ad40cd87cf0fde2b2c10385149593034c34486250d9e2b2446d84b303362b2c289838f08ad2b2e2a5855311da1f3c15c89f495931a2431286cf0d06187c3358ac51132112c2a5855311da1f3c15c8ac78492013c55f87868897112c22a4ac5892e2b0e2a885d0835f02a4477880f1092221445b83fb03be145428d854b0aa6104c204840f11da1f3c0f387ef131e218c18a82b9035e0b9c34086830c52187c346869915721eac5438aa506d92b060278128957f126c2ea4aa5831606540cd878711b6126c27f4a878bf60db40cd88da835f02e406980cd0f561e1c19e8287051205a414981af05b9263e19985fd0bd902a64078885116e0fec4248aa511ea02a45438863066a1734383861f0d062a7455f81df157a263c4714abf85ca0ba418d80b9019a1fbc3c3807b036205a255ec1df03e607bc3f787cf00f62aee1648288953b212444288b7153a0fea543c0a9101e2aa45434a438b7216f44748a4310592ae619e807b050e0a2412e82a506220db40a1818b02c92a1e42483150b76234417380cd0f0e121c5434ab783be24bc0f987cf11c62ad62aa8514815302a4559c5b911d12ab6089830481532a94054880e953b176c2c3858d151a238c49687ee951f077c1744a4d916e112c1e683bb1499112e1c78395151d0afe19e8a9c8153226444288b711ea172c42483fb0ebe16f441680a910c60c54556844b1566238c1ca899d03be07cc0f787ef0f9e0cf403d85430bda0a2430582bf120206a405c816895670c5429b853d11da1f3c15c85cd12021c1c38480b90c3e1884341869b14ce0db43f7818b067a01ec0b44ab1822e0c1a557c0cd08a92ab644288b711ea0fec424844b155a238c1ca899d03be07cc0f787ef0f9e0cf403d82310bda0a2429685ab057e16724cec99d14752ab6424851503be2aae51d8aa98d06144630f87070b9902a62de882d1132221445b88f507f60cd4054851111da112c2f686030b9a236c383870d0866187c31186830dce1acc55488e30a2a144c0ef841305d202e4066816903621e1a554c395079a142c1dd81ef0a6208c43e745118c020732054c3351132221445b88f5089617b430080a88897)) (q (ReplayFast.packedGroup 6 0xdd455080f88abf221445b83fb01520cbc5a081df167223bc59388e315fa090410f8249008623dc44c82f5005a157c4bf841107ce0fb459b83c108d623a41838a59105925fe44288b707f602a41978b4111ee22642268ad90bda103c1f383ed0b76234424383c112fd2d06206840b0bd9157e054832f03be2ce44778b2711c62bf4120821f11ee22645a08b37047622dc2af854111d2296452f882c968302a419782f5005a23bc10f8b27047623dc44c844d110a22dc1fd8b370abe160c2a08ad912ff23a44bf80f88abf157c1e08b3f8a6a167414c82a306f92cf61a0837e96732c9c4718afd0482087c054832f11ee22643af85fd0ba617542a28485093a23a44bf8a5912e620b257ec8f7113219ac30f86e716721fbc59d88ef0bfa2bf42e94b398cd6187c3648b3911de2cee33786230e1a173259cc885116e0fec2c680a9065e263c17a84ab0172114a593c8f71132221445b83fb0b0e0e7c28985510a762acc477497f843e089c416830701620bd249ec8630bfa23ba47bc93d0bbe23dc47180a912fe23bc2fe85f90bf6218c47688db05e6082c3e781df164d245e48b8248966b1c2c3364b278ebe221417a89a901722c443c3497f927a177c44288f711c602a43af8b2710c6180447685cd0e1a188c337897f0f9e0bcc0ef82110fde0acc124804f13521e1a593c93d0bbe23dc47180a9164e25fc3e74b27927a177c47b88e30152173438686230cde2c9a599c21105f12cb615282af0fde08441448b2b8826146a593c75f110a0bcc4d481df04221e1c3f7804f13e30abc124493d910a22dc1fd88f711c6161c0548849127a23bc5938313065e0cec19c88630f561fbc59687cf055e2cd4310869b16561e1c0638195009e0d8c4f88129068220b432683030c46087c3378246965702a459383390fde0cbc4318885116e0fec47b88e30b0e24f447785e506761eac59687cf055e1d7c599818b1656077c4a282ef0b9a1c34311866f0492010c09b810b14fd2cae0cd88db0a3610245958b378b76234259ac7090b992cce0548b2706721fbc1978863110a22dc1fd88f711c6161c49e88ef06262cb43e78b31855e2462597c5370a29246648c85cc965b082c28a853d15652cae0c5819509fe120c3c34b27910a22dc1fd88f711c6161c05485ed14ba12ac47a840f11b61eac28d820b164e1f3a594c0c715952c9e3af888505ea26a405c878715961924592c61f0d92114a49ec8f711c60f24054844d110a22dc3af85d30aa614e42a583c50baa2c94431832f127a0bcc17a89a9093e251410880b108ea136c043808d03120b6c1be4b2591ee238c44280a90ba6152c47685530f9e0ae42ea875f164a1e1c24d88db086626a4189833b0f56066c259836d12ce13b2592c8f711c6221445b83fb0152174c2a588ed0aa61f3c15c853911d2161c02785c7105a2c94189833b0f5606540638a6d0252087c32782470c4a19c2592c8b7110a0bcc17a8a5d03be02e458888da963717e448d4ad38bf6236a53ac24914c30dac48bc9170cd9256e2e985df05e923de53088ef14ea02a447b81df12b6174a55bc433033e0f4c1b58a4d922e1ac247bca6111de29d45698395156e187c37c86d90d5e19ac53088ef14ea23dc3e785d314c223bc53a83950bb617f42fc85fb10c623b446d82b9086609042d38a4d079a148c47448f781521d7c44285d3142a23dc2fe85f90bf61eac3c3886311da236c0ca84b3162710cc2764a6983be0bca530ca690f9e0e540548b1303be2c3c58d832f0672218c3f78ab70c3e19ac5304b1b81722c6a589c395162602a405c82f69647256c0544b218e0e2c7630f8ab6962b0c6458e4a6994ea02a444288b70ebe16e42de85bb11d220b44688231060e0c0c08b811914d129d61ca8a7511de2c542888b2094c30abc12482410b7a16ec027821f105a29844684b2181522adc58fc1df05ed1af635e83f4963b06541b34b1b85ea02a258cc08906b52c5e17980a8962b02e44778b138b9a28843834b0f9336115255bc6e70a1529d60548ab710c629d42ef85f90bf6173c17a82f311da236c05c81df08662c3c3e78b110f0e03943d5819b134712cc4d18ada9623067c5854b0f879222dc3af888511fa151c05888e9078a11cc586c5c511a12c2e15c8b09809e0924583c12915d319bc37f864c926f24dc3644ae3937e19aa53ac0a915c6178c17a82f30172077c53a4ae38baa0e540548ae30dd6188c3668ae901720bd419d87ab018e1e1c24d88db09661142574c45715d212ac46d85ed09662be619d87aa95c70e540548af103be26243f781eb0f9e246c47685770a092ade1ca80a90bfa0cbc17a82f30172077c53a85ed09562a7656d899b93361b3253ac3950ada1434525c6eb0c461b3422a49098ba614ac29885f914951a1608984728153203c44288b707f602a42b685870b1a2a7447187ef0d0e07cc0d7c6230dd6141a0d2c3950a1902a64248885116e0fec40780a911de2b1c0d788e315c6218c48485df0bf217ec47688db034a22643428ab70c3e1a6453a8af905ce1a04314868d160a2c0c1b24b05854a0ad43f78b03061a0d9c12e819b050a01ec3d54b0386820d0c580c30510592be606689b30f0d2ae60218248956f069444c89090bba2b8c4318849110a22dc1fd880f015223bc56386830d1e28ec17381df156e02e406982bf8fde) (ReplayFast.packedGroup 6 0x7bc5554a938152231449188ef1092221445b83fb0d1e203c546855b015223144878a9301722402549c75f110a11941d585cd0e12188434d836706820d0c4168303060a08b4549468f8152231445b8885121e03b42308495152223ba2adc8b7110a02a4462890f07f6062c34787870ab6236c57687ab0336218c56f8959101d2c5e07682f48927124c51f4adf910a22dc1fd80a9118a243c0c5868f0f0e156c46d892311de2b7c05c8849151a2bb43d5819b10c62a4422e841113560ccc3f78b17127e238a58bc1f3160728041c7850a95bf02a4462868f0f0e248c4778885116e243c56f4aed910a22dc05488c5121e1a3c3c3892311de039c56fc461152311f459b4919867623f607982f48d1f221445b83fb01522314487868f11b6062c1f088f7891a157e2af88ee8d1f062c45b8885032e067c3d5886315b20cd41bf841902ca06040b480b3029919660cf88da857f1a0c34782e705ca03140ef81f3057d157e23b8b368ab7123c1f0c4ff08121172054c0a90cb20f841794183830605321f0c91911de156c3e7855f10c623dc44c80a906260cec2ef85e506721eac3f782af15ba236c0cd88fd07c215440f588e293e715142e849198ab61f3c2af886311ee22640548885116e0fec4f98adf06260cec2f283390f561fbc1578acf11b62a4448c4adf8cb22c5a4f9c659164526a64f9866e8cb302a432c833b03be156c3e7855f10c6221445b83fb10921d7c17a80b901be0394077894500261e1c47181cf03fa07643f78317055e2a945768adf11da160c52e88db033e26a2576c55f06ca218a56ec4970ba92a961a0834315b925fe4bf869893530abc18b88830eba22d4536882d06860d8c34b869b0c521884346864b061a0c3c367812904be02b40b780450092185232cc1df0ab61f3c2af886311ee226405488490f560c6432c85df06721fbc15789a911b6066c57688fc935317942ef855f10c623dc44c8885116e0fec54889a887c3175424b83e111b62a94576cacf11de15442ab8aed11c623b456fc69913ab15dc4bf49a981520ce42ad87cf0abe218c3f782af10920c6447b88991352125c48649a98bbe02a419c855b0f9e157c43187ef055e212418c85d5121923f62ad87cf0abe218c3f782af10920c642e9890c8dd3188c33746598abe218c2ad87cf0f5623f44ea88ef11ee22642428659142a236c0cd88490632077c054844d0ebe221417a85d50bae00b42fc854515da03e447688e911ea1a6c15c882d0c4219b452c46598abe218c50a88db033612cc424831903be156c3e780a90ebe220c3ae8885116a0bd44d485d5017200b406d88e30bf2004c47681cf03fa0ae43f785770a0e1b9c374861f0c421a6437c865906d20d1421c8914942b17ec2ea49d581520bd42ad87cf0abe218c424831903be221445b83fb13aa236c2e687090e1a1884311869b0cde2b7c2c18a5c93ab00b418c875f110a066c56785cd055e1c243f7862103fa1a6c009836701622c0a47ec0a905ea23443d581df11ee2264054844d110a1d7c05c802d11fa251407c801311c607f43f78b3711de12742ea85f90bf623b446d85770966275428348fd8abe218c42483190ab61f3c47b88990152221445b83fb01b61e1c0ca88fd11c6161c1cf8b2d0a261544486c91911dd23f605480db0f0e157c43181950ab6003401680b9110a22dc1fd85010436163447e85bb11dd23f62af886310920c642ad87cf11ee226447e85d30bda12ac4868aec91fb17e42fd88ed11b60ae4259890d06d9156e2af886311ee2264054888510921d7c2ad88ef0aba256c50a85d301721eac2ef85f90bf60c6417988ed11b6080c47e84b303361fbc0588453056a2c0c55ac6d10d420da22adc885116e0fec05488f711322ad42ad88e2956b161c1058ab4948722143af8a148ab72c9c3c3855b03be157c43180a9110a1d7c50a82f313121eac18987ef032a290c47682b512312c9e2ad81df0abe23dc44c80a90ebe221403182f701b603a40098b2704a608b6116822b167323a42e3882c964f29fc11583070606043c14b835a954308c4536455b91ee2264550855b11d9290e47b88990ab7156c5214afd84620c0a521c5bb14862342548c18b032a2a443c34acf8336246252ec5ff14b92a8605485cd0e0e187c37385070aee27a43f7455f91ee22642af87cf154220b450685bd11dd2a86054832f0abe1f3c17a88850ebe0bcc47e80b1060e08c412688e913be2a562dc88ee92ff187c3738506923f07644b948f5801a02c448f8307053e0c122afc0a9065e157c17946c9818e2b3a2afc0a90abe0cbc47b88990ebe221417a80b9005a2bf447788f50c02180c2e688ed11b61c1c159861f0fde1b244fe801301be2a8247ac8f7113202a41978b270abe2bf447782f5054a08ec2268885116e0fec1be838302f623d44bf8a95025604cc26d8471166d23d645b888511ea2b640e6858d11da0acc3f7497f805a03e4006821b0b1a17b452e897e95fb0a9444288b707f617f42e985d506fa0e0c2ab8497093a05ec47682b30fde16344c78ad912ff105c0e2808903b5157e0ef80a9065e2ce447782f50abe02e430185cd11b61c1c30f86c912fe0394550cacf0f5525fe59388e303be2ce447780a9065e221445b83fb15fa090417a855f0bba00b410f844d0ebe16f44168307060602d4058818506ae))) (q (q (ReplayFast.packedGroup 6 0x296616889c294ab044c09f4a51886616a251fc54d0a25017602e8a5493ff03fc266847093e30e54587406180c20962306c7130c1a0002353c7050d4d273e29d852a8c5b1c143164131814200840988064938b23442e4882c935b0284010813100cd26ae173893508a525b623088c48d7f0cbc17843f58d7e0fd24a6c0cd120125160f782489283049c535836c927f2964487cae30a0d24362fd81cc920304a449c82e691ef0c54173470d81522312384c491147d1a3e1838305053e273a1a1c34310911a0e26384648cf310cc2e689ad0e1119be36d84ec8cdb00941ef80668bb30e5422a89d30a0904162ab84970bb1040e08281030c2919461ca85048c9f10cc1e9464b843a18ce4e2866e8c531824313c4810ba91896303891a8c4308ac4b9461f859a0b04049459f832e13b2292c48d0c1217521d5c75f110a22dc13681cd01520fec1d588e31092176c2ee85df118a03cc07680e301ea1eac3c380130a4a23bc2fc85fb0bfa23b446d8863032e0c64179894d13fa077c0ec87cf0fde2a9415c857706ce1a6434d869d0e2e1c2c37f86790cda1bf413e82490b5201ac027842f11320e7420d455f8e16192a288c51111b51496442875f015223141d581cd0bbe03d4071801305e60764076878701e61eac05c88b7121e0fec292889914ee28fc24588d112e6236c4168197020e29ca292c0a9118a07342ef83ab01da1e1c442875f129a1f3c2e6870f0c4a193c38486210d36212407987ab01ea038c00989fd0fde0c7c17981d9017229c456580ff11b62994288c60310c50eae05488c5110a22dc1fd880f0abe167c47783ab04da238c42480b9039a177c2ed85110b9a1494480870701ee0c5430f88630d062af41744511815223142cf88ef109202e407385108b3f07342fc88ed0bf6236c2fe88631092221445b83fb158e157c20980a9118a0eac05c85df0bb61d7c17386810d0618a430f868d0c921a642cf878701ce03743d58013150e0a9415a82b90fde1f3c0fb82888b3f067c091836d01fe2c122afc1cd116e221405488c5121e1d7c22e855f11de173c248847b0786234448485c511d1157e45b888504da238c42480b9039a177c2ed83fb12020c7418a87ab10c62af455482e884db07342ed88b7110a02a4462890f07f621243af8941075224fc28d84650b9e02e4477826d101e14945288a848a4b02e4070851195461eaa136c0e3128907360e688db116e221405488c5121e09b4230896d0abd09b6313826d0baa23ba136c0b9116e22141fd826d101e27fc424426d916e221405488c5121e0fec424826d062626ac2c684110fde119418f80f30f5509b60e688db0d1e22dc44280a9118a243c1fd875f0a2223b42c1844314ba0cbc19d83390c4e117423083e113ee0eac07182ef0112029c009826d0b6a16cc0ee85250b3d189e05488c5039a236c15f855e8a23073446d88b7110a02a4462890f07f614444d5841111ee11722adc6270ca114460e688db0ab602a4462832f0672218c3f782b5121a0afe24685d4839b02a446281cd11de0afc3e785110a8e23a44bb8b0c8c4718cc04242bf839a23bc34787870ab622dc44280a9118a243c1fd88490ebe08ec15f85830bc6161c2c6841111da238c3f7845d08ca07ac248847b017222641e18b0b009e218c311880f151a1c32311c0a9118a22dc3af888501c603d400982f30ba6076459f8560857f1a3c3c3855b0152231444288b707f621244d5831315260e741d4889911c6013c54882bf101e0cbc19c88630fde0abc0f582490cda19bc31086230d3619341b1812706820d0c07f8b00857f02e444288b7015223144d583130d1e1e1c48783fb109207bc06282bf0f56187c56c833d0cd6218c4f887ee9527221445b80a9118a26ac18981cd11de1a3c3c3855b121e1174232849108f602e444c88d1009e174c54888e312d2146c2a588e903be0bbc47683bd101e298c17188ff0d5d2a4602783130e1a203c197833b0672218c3d587ef055e2b2c0f58ae904911c360f786eb85c624e40944511839a174c477422d881216d20e6c511101e1bac471868f0f0e156c45b88850152231448783fb0ebe2a4423280b9045a26ac0e6858d11da1fbc4a687cf03d60acc2e68a730e1a03fc311866f0b7a0904416821f060d08b63af888501522314288880f116e243c548846501ea038c00980f30f56156c4248313065e0ce443187ef159e173415787090f9e1884116869b154a0d9a548c511101e156c05488c5110a22dc1fd8849082210244d58313065e0cec19c88630f561fbc5678b310b9a0a9415a87cf0e1223b431085b50b661a6c2a183670b3e0a8455245118dd6238c3478787116e221405488c5121e0fec4248a8d1526104454880b90a220afa549c8b7110a02a4462890f08ca02e4548c849110a22dc1fd89ff951a2402375c8b7110a02a4462890f07f6161c1d489ab08ca146c18980b905de2404407468f916e221405488c5121e0fec49188ef0d1e238c1d48a908d1f221445b83fb01522314549886313fe1fbc49188ef121e2124347880f151a07cc3754a91952211724ffc58d13fd1bae17286870c461bac2dd850b11a20e3c23e845c952702a4462835f1556238c549892311dd2aae34788b7110a02a4462890f07f61d7c2c383a91356119428d80e701ba294419f4a938d1e203c54987cf1092) (ReplayFast.packedGroup 6 0x14e423585d6973729ec1b2876506260c644c481fd041e0bd43b080df0dfd2e6631d86fa9587121456149cd800e27325cbc5450a592e561998a4e972722cc2f68b918b0622024fcc33313f12e3e37482489103001c4404b2391662c8a5c6c56d0bd92e2e45987ed06662c8e5a58b229713134426a8974833b01240ce8128970f225c158c04f0491075e13081d680db0ac4036827c970b235c39f88d497072274199839796960e5a5c0c7df0fd6160c5964b7f819a28d453382e906261f7c0f785ed0fce161c596c00716592df64538b4b00222dee00786b496f3112c0e64b778ffe17b42c18b758022003c00386f096e7215c2ea8485109d2dc6008800f000e1bca5b7c7f512fa2db63ff8333131e2dae5a5858d0022003c3784281867217b45b48383050226225b4c5ed0b1a214c5a580110e252456344865b0d021a340ae806d0e9224520b1c3350bda0c3c0a1816302ca009c20c800f01f52c163bb833316092d9e4fe833905ea2d9607780df0df9293e41c8a4e96c70c543b28a7b0d3223fc4974b618bf62cfa5afc54516bb12142e84b5b809e0ae455b4b5983fa0bca5a7cb4f0251293e5a58a4e960b2d2c5824b57867a202c4fe8a1700252d5619e880513fa2d4e50b870496a3170c3864b4f8c9a18741e74b4d8a8a2232576c3bb009e2bb25a5c5ed0b1a001a5a4c63b0dbe2c9a5a3c1eb168b15dc0d24b438bf22cfe29f85d29663067c5934b2d801e00443554b27809e10cc560844f87a6113c276494f94f61f943f5819f129d286e157831714360d92483c1df120d29ee1578a7a90cb065c259886516512c8e2f6858d11012c3e4f78896960b17b42c68b018022003c37f4a9b8b862122527c5ed0b1a2736008800f106523d60ca80c7111a223c25986cf110b27fc2734715809e298a1cbc5ed0b1a03460088714808f0c7c06382af032a0db434d869f0abe1b7c094804f1032125c2428823104212cc44284e6803b03440378397008e07a400e4877844a21da442c4d301512206008800f0df921f62fe89cc90f727643eb461584be185243bc221020521ce0f5850690e307ac49f486d8ada15dc2f6885b065e201a434c0c70bfa17ec2fc884f10b2217c259819715962196219855f0cdd213615985a8902f2cd437d46ad88421ab41c447f98ba22b0c2ab882510521f660f58afa8f7315143d24797856a16a23a7c74f0f160c5c3c847718a721d4e28c851508220eca3a7c319064a1f523a4c26106191d16027836d14d604a239fc5f90a7e174239ec32f0bfa17b44ef837f070616b4397c29706ba1cae04382da886b01b421a80988e4b07ac124472384be0c3238dc4150822119238bc78903de1e8a38ac00f0dc11c4e00786f2812f05b404b470b801223d2009c75700251c163a787048dff1c8c37f46fd8eb61bf237ac7330de91bce39d86f28de31cbc37846e18e9221b236ac74d0dc11b0e3aa86d48d771c9436146b58ea61aea359c75f0d691ac639486b28d571cac35846958e821aaa114c42904510fee3a283fa871b01041c643858e7a0e121e3c429078d0f0e21483c2878b10a41e243bf8e8a1a521c4c42107120efa1fdc73f07f5004600883fa800f001c1fd400f801e0fea009c87d00251c1643980128dff1dc400946fd9102004a37ac81700251bce42680128de31fe400946e190e2004a36ac87b00251b0e3cb80128d7721dc00946b5910a004a359c7b900251ac63ec80128d572194009469590d2004a1c6c38d00250e161c2801287f30fe4009438b8716004a30cc6950c31191e34a86468d471b5436140018dea0002321c7050c851a4638286aa8cff1c5435d46118e2a184233ac7150d2118fe38a863e810b1c4c04246738e261bca331c7130ce9197e35186728c7b1a8c33f463b8e161ac200ec717003902be37080ae81331b8404c46358dc21ad2318c6ff0df9187637f86b28ad71c6c2b541d78e36075a2b5c6f10ad5075e33181d682eb197c0ba40af8c7a02ba04cc63b0131021631880848c2f18d4042401d8c3a0072000c6170001186630c8000812f107c04b4915863e245247ac00f11e9040e01a810293af001c527469387161a4a4d8c9d71361014e019805287c312e41f04a3989922a6a336c48513dd08a61c68a38806f00dc114443d883e10f22ccc4250b310e6e1c3839a80a300cc02843bf80720efa21dc41f0875042601a8108807700ec33641058c0a0412529c42b14a50ece1c583b280d300ec034406580760192033c03b00cd047601e811c823700f408d4239807e08e211bc03f046d136e21584da87630e2c1d843b587160ed21dbc38b076d1676216859c89bb10ac26e43c7871a0f1a1e1c38d07850f161c683c4935b00ec4d64131807604c251bc42b146d18de31b80848c231844000405780ae094a576c395079d1a3638d868c93a3029c4e84adf82ca02cc0b44ad9822e0c12567c4ff09f6120c26e4ac78186185255ec11906092ace20a841705092aae089846e955302e41708ab902812a963b181ef0efd102e20584150b652a8e0f788de8dcf1c5c373850c95270224043835c9523165442144fd8856109c27e4a8d8d721a9231bc6f50c6d29fe2db8a7e950f07bc3f34a85907e2124269883c87730e2c1dc4a7385d218cc1204517840e145a299c42d085214ca538c5b7156529961ac8357012529760f981e70f8d)) (q (ReplayFast.packedGroup 6 0x2ee4189833906da1f545e8c69913ab07ac4ea4bb985e60bd40ef80b9005a2ee45e7c305060e0a7c5ddc1d904712ee607f81170d9e20cc32489fd137e2bec3ea4b498866169c38186fb0e02156c5a445e9905e20fc0cf82b9174220d4598836b06da0d04189830506060bcc17a8117046600b441943d58bfa2d440b183d51026112c4be85e9176f16fc42e4bad9382169208cc11909b611b25d5cbbb0b4d2be636f87008bd3112c2fe85e913c7170442b48f581be1bca2f4c5e90bfa2e8447a804f109d17a62fe81df05e626242f487d70e9a07ac42d48f590fa17f45d0884f086623d442d839507a6256e58e86ae91eb21f42fe8ba1109e10cc4298539175a175c2358bab060e1adc10f85df0cbe0bcc121821105661f5a1eac16313c623d45e183d5176e256c57c81df05e626242f48bb90aa214525e5c305060e2ed614f823895f30ae45e185fb176a2be21eac8f517860f540ef82f3131217a43a68bb99772170447181eb0fdd2ee646481eb0fc51d3629c851487ab0ae447a8bc30bf60f543a68bb586820d24182830311b603fc10f819f048219c43748a6f0d3a1b3c1b680b906260bd23a6c2b917862ed434d8b350e9a17043af8bb88e9b1d345dcc241043e25cc1838003001a02c417b82f50672086a1eac5fb0a722ee45e48bc3176a1a6c2af85df0bf614e42eb8bcb11460f525e5c5fd0a72175c17a80b90d9e03fc1828307053e0d6c04783d58bb624241ea85129787203c5dfc5c110052ee624f85d691eb0ae42fd88f517862edc4ad8bc71796077c5dc82f305ee067c189833b01722efc536869b0abe1b3c07f8305053e08e45e6c00d000a03e25e5caf917930d240544af997860ae42fd8bb50d36157c59a8241043e0c1c07f8bc90b7e236c36780b9018e2be417a4bc991aa1b3c05c80c705ea0cec3d24bb7978617ec5db81df05e60cec5e4834911b621943d54bc9857217ec5da8b3111b616fc46a4bc78aa22f1624285d69787203c5e0c5bf1011256e44985bf113123d615c85fb12b623d40ef8bb9033e2efc5988ba113152efe5da836d06920c4c179880e9773077c40288d303d62e964c487e496631a7c36f869b0c76157c598498b83be1fec44881eb131523d623382b90bf617f45db8ba50b9e15143fd888f1132067c1a4836b0d361a7c2af8b350dbe090447a821f0f320c1c19d80ff05ea02e43674ba597422e925dbc2b90bf6013c12486710dd229bc31a86df0d3a2ed41a48b3111b52ed62fc85fb129e0d941b58b150626067c40287a116aa03bc17a4ba58572223c44c819f0692175c1b5869b166a090410f830706060464235835b054614ba4adc2b90bf614e45d0895b174a077c28c8515071e17a41798805101e0d245ad495b8a7217ec44487fb111e22645d6819f0692175c235836b060e1a6411985db12b6242c28980b9005e0e3c22b86950966037c3cc4ba58a720ae42fc85fb009e092433886e9166a18d434e86fb174a10cc40288db0692253c5d9c2111311278e15c85fb104620b40cf834906d61a6c34f855f0c761b7c2df8b27104e20644f18b058b8220824f1c5450bf20f041a2c52b068a14c21a3c3c114b614ac1a2c2a10b39058e3b589e3176e058c3bd83450efe2a941a387831766174a1a3c3470eda2c143b285d306360acc5dc87730a8a2ed25dcc577034a0e5437786ed0c7a1a2c493827d05d61144035815701721d8459ec33502d10d1e18a82b9068d2b1e2a585d2868b2f043bd4163976e0b7c3bb83450eda2c143b285d50636079c2428773177e1dfc1ca850b0dca1bbc346868b05d6034c3b08335167a058a4ddc2b30aee10cc4dd4345976e0d143c18ac70efe2a9451d868712222f0c2e8855717712f0e2428bb995e21dca5b1c619095a12c41fa4ac78afa152c56185ed039a1454289834900622d8c1d9827f04590d1618a8bb705720d145528347947623fc34c836506921e1a1a2cbbd05720c543ba87210ede25e429c8481090a1df43b98433174e1a74343836506da28ec47b8345068e06840f181ed158d2ede2fe85f90eda1e1c3c1831506920ae41b28b630d3223fc2df8a3b0f02077c5528b9b8a7226424f1c76717362ee44f1491f805a143c10d800d123d278e3bd85d313c61e0c5d9c53f1769278e2ea89e30efa125c3b9877b176e2ecc3bf8bc192d22ed62e2878097670e545d98bb5034a1bbc376863d124e115422880b905ea0c4c19c833b0eca1d840ab827c93c7174c2ea84df093e155c2a285510f061e043bf8bb717662ed428389bf0df2278c2d24bb98ece174c5dc87830a7e2ef25dccbb70baa12143b984810efa10cc5dc877f177f25a45decbb10f012eee38086df09d92ee65d98bb50b5227040d24bb785660ae41408764976b077c0f589890ec92ece2b685770bda0ce43b24b9b8ed22e6c3b54bb18b7e1e1a5d7c5930cfd2eb629c890897570eec1e6838f1753176c2894ba78c3a18c45d2c5a90b4e15b42c885130a562e761c783bb07992e6e2fe876d0bf21e0c15c878706922e6c34c869b0d3a1a7c4df8b350c621b7c2df8781173a2e8e2e0877a973b17e43c185fb0efa17f43b68ba10ee610cc5ce81df05e60cec3b084b3033613b25cecba1173a1dca5d0c485173f15142eb4b9d8bfa1db42fc878305721e1c2fd877d086609042d3821f0b2216541838781173a2bc43bf4b9d8a6a) (ReplayFast.packedGroup 6 0x19b61a6834f0c2d196606682b9033e101c02181ef162220d424282e90d121a1c53789110c621b3c28580ff071e19b41f68843085e2862203cb0712890f5641c85890a2614544e681df073e2c4441a428191ee0c5447f869906ca0db41a48658808f2d440b183d5080e011c3f9880b16ee0a043fa8b6f0cc20cd43e885d50ba6201c3c681eb0aae14fc06387fb1012013c1ca850b0dda18d449383cf08ae0ef4259880309022012140c80b05022f0a396cb1d0cd50a065bb83130502155c2a587fb100e013c39687d1067a1e3416c8b75100a110c5f2428196ee0c4c2e88481090a20143fd819f009e0a0440382d90f1a0cf43e8872d855e07ac48b8be885b3031c2598a4b16510a061af8b7706261ff43fb872d0afa0734289851516ea0d241fe840906ce16bc2da86970b2209fc14c868d0e3217dc3e882d9061a1354268809504be098c4ba404782c6011c39e82810baa174c2f4832f0676217c3eb87930a9614fc063885b10ba07ac3fc855710ae213c1de804f072a256c1e747f98902121442c884f09661cde56d8395133517a62e982810bda0bcc17a891f0b5a160c287802d0706086c4298010808f058c02385d50ba61fe42f4831306720cec39b84971316152c29f894f055e1f9c3ed87e30f161fa41ca804f032a031c1de8b4e929f262c2a5894f032a1e2c3cc87a3009e0e54536c1eb16621bbc285498b8fd61e9c1578195129d1cde24f8be70aae235c3f587a7055e2f4c1b645e98ff2174c2ea85ed05e61cdc17a81cd03be143c016834914da125c2f4898b055e2e042c28b570b1a22bc00780f893170d9434d8b3504920904027821f13161d0406f89728bd30c5c18c8b810b0a17a2536c49f0aae15145ed47f98baa174c24084850ff20c4c19c833b17ce253c15787e50fd61f6c3c5854b1652031c25987e7149719244858ada929f0db434d855f166a2f6402788950a96262a3fcc5d50902174c2f682f305ea143c05c802d0ff220e4422886d8b0627323fcc35f17ae16142c18b8104360abc18b81d9002229b40cf88a2808f2044414861b06260ce419d87d30f1e0abc023461b8bda159e2c18be0880f0f545a881630ff2159c3fa87f316de1f442ea85d30566253c18983350f1a031c20388030c36125c3fd85c5101214e44368a4b100d186e402849f0aa221b430d8806880f031c3fe87f708ce12042428805080e1fea4a7c5d50fa217b40e68bf3100e2efc0f58481090a20143fd83951375159e3fc873d0b42058c14085d5123e0c4c197833b0fae1e4c159894f0ace20ba4a7c32f06761e4c06382810fae17542e9894f092e213c5fc886d10b6292e0f58395149606925fcc32f10ae25a45fbc5c510b92cc632f855b17b1253e24f88590aa221b442d861b83d61b244e985068acf031c428884b08ce12042428859109e101e0cb84b3009e10cc27686e30dba19742ad863102b6057409085a90b4e02b40a28149080e04242b3861a923f174c2f682f305ea143c016858f0436106400681d901f20c1c05a81648e7b1fc440982810e791fe60b182b90ff220443f985d5123e1a6434d890b0abe2cd45ec804f106a125c242883f0e6e0cec3648790923f0ae44a7873706260cec1b681950f211cde2e98737149e17b4179891f05e9253e2e985d505721204242883f106a067c5ef836d06820c4c1818a4f0bda0bcc17a850f03b200b410d47f982c61fe4598894f17c6200a5f9c58716eb1ffc5ba494f9662253c18982b906762fb434d855f166a2f640278bf301512fd63c588730f452fce2e985d5057216fc5f88497112625a44c54bd98492091c0ef821f05ee0c1c05c80ff0249262e3cc898b032a031c5ec4bf1893e15145f7c5c111952fb65e48364929f07345df85ed05720bcc2ea85d305ea077c287802d129e1a6c59a8241043e2d561818307030a0476058811c929f0bd40e683490bda15b415c85a1129e29ec58a849716aa013c124866b137e06943f3858d16f92d563ed879913fa037c34a4b3185722d541898b3117d21a6c31d880f069216fc4048b5f0ff6013c5ef8805090213fc4bc842f100e0e541e94be986ca0d244074b3186260ae419d85d5090212145f3836d0d36157c5988be897d716fc0544be9911e1e840638ac096631a644858b310d921e625f3c19f032a1e825aac2b90b4217b42b681cd06922d545b587d114f616fc34e88090c622d7c3fd8bdf0b5220142178be5890213fa5b5c7ff16d617b25aac2f30baa0bd40ef8481090a02e4016894f0d36157c59a82490482013c10f888f060e03fc367494f86d62c544a7819f16aa1e823fcc7f10ff220845f1c5c103991fe615c8be306260ce419d87d30f1e011e0238195018e0db434c869b137e157c3fc8ac110312f8e2f6856d039a0d245f0858d0b0e1f4c4128a7b03d616fc34c8827137e2d7c0d2881897c320740088007001e1bd25efc2b9033e2cc41b543d596a2058c2fe85fb0bf20f5442288ed17ae2f762e088cc97af217c476834917ae22545d08bdb8b7e23925ecc241043e29b25ebc8d7033e202c5eb831306760d9c3d3869b0abe2ca25ebc8d7033e202c17982f5017200b45608a6f0d3e2c544a785e996ae1e9a1eacb5102c60f5440887f3109217a45eac5c110792f4e34c8bb992161b222f4c5fd105e17ec41f819f057221242f488430b2a2d2441a8bc71082)))) (q (q (q (ReplayFast.packedGroup 6 0x266e066854b0aa220a444a804f0eaf0914092873d843e18be07f8306843b20bc3eb885f14ce079c2ab854b0d0e213c579885a815f079c10e86870cfa1a24036827d04f201c403780ae80e709f413c807304c61ae4317473b819a1cf439d875710b6217c0f7855705d22bd4427475793f20ccc4148757115e25361c1837f0e830d6430f473b8a9616244c7885e8a43058c1168281019a1cec4cd89f505d21a2434389271222148415282b30fae1f9c57885d507061f6c24b8335169d14860b180cd050208b439d899b13ea0ba4343863112221ba434485d313ea090410f82b1124e25343a08335162215142ea8497169e14842bb87a30d92234a290c92717ea148436488d4969f1e2c36487e4963b1f4c57d88249623224457d87da8e8316842f6894b0ada07342d285910e82175424b848517e11d062b088190e8214d41e185d5148b11ac183494d929a216a4cdc2810e76174c29c899b056629124cdc5d30a72266c0f38a458fd216fc3f7499b8ba614e42a880cd133620d442182b10cd62cd447f86fb05da0c4c4a5499b96fe1a1c37482b10f371e6c44945218a4216924a5c5ed0ada252c0e640af819a098412f82630d7a0fd43098639028e0404057474590a62dc239dc281019a1cf439d874506260cf4199885310b61e4c0f78a350d121a1c49389110d922164578884f092e10fc5b8494d928a013c427854510ba1e6e2df81cc8e8b16842f68b690b1a07345be8be107f607bc1c1837f054a0b041668a730b3a29942df821f085214d4455473b819a154429c85890bda263c189833d0e761e4c427885d078a013c4328a3510b21a2453785c5024a215c07f848108e51cf639e874506260cf4199885b0f2607bc2e88a350d121a1c493891115e2213c24b86c910b11d164ef8b688e7b16242f683130a260e3c1b0c9ed146908b614080cd0e8a08b41b08a110e7a27d410e868712221e6c15787eb0fce155c57887da8f372844066873d13ea087447f86990d0e1ba41248365009e02a41a488450aae20d239ec54b0aa221143f5889511ee0abc0f38a8686c3033439e879b06c2291419181cd07aa2114420855703de20d410e893915810f5647b834907a90d860ca8361129a17b419e87a70f461c5c2ab821d15ea1e623cdc0cd0a9615442c48845112a17b418a804f067a1e6c480473d819a266c39e8195129a17b4189833d039a1c5c3c88349043a265c1b2499b8a96162442285ed10d20cf43cdc1950f4d08b614080cd045a266c15282af0f361f544fa87e711ee1a1c2e8891115e21f6c24287e3160f1704054479b845a03343cd8a4506462c1c41c8845108216140f785b5043a1a244e68a6f08822b0441a4b078646033447b88ff0d322f241b34a45929a17b4189833d039a1c5c3c8834907aa08723cdc195129a17b419e8be70f4e1e6c2da8443148925364a685850b1a22bc5a5800f0022004a4cdc281045a033439e819f032a266c4208791107e07bc50c85d11422125c10e8835150f1a1c0278b8e93eb079c543494d867a16143d3422d929a0a941578b070b1217b418985150a26077c10e88ff0d3227d441c8845045a2732583c7eb0fbe15f42da851308122cb24fac5890bda0cf40e685150692084c0ff8367162a1aec5f387a70f36003c22185b4929b03344a68195133621143c8857d143228443ea851303ce0e3c10e89ed8d12249c55747458502033415c89f50e8a1cf40cf819513da1cd4420879103de286450887d5043a15dc34388ff0dd219f448886310d3209f428285a906ca101404b4adf806a00cc0924745857203342a889ed106a013c56f8a4f14320c4c3c881950e8927d615c8281019a2c1c39e819f032a27b441f88410f2207bc50c85d114221f5424b821d0aee20d4343891103491cf6434873d1082293c0f7831313e92c1e15c8281019a25340cf819513da20fc3c885d1092e20d40278a1915bf28443ea81e7043a292e319824894330cf452749ed8572266e06688f7062a23fc34c8bec929b21a439e8a4f0b120c4c31589f490d323dc18a89ec850303342fe85fb0bf20a04476884510be235c1f6c34911ee0c540cf83d5932e0d9a140c5fd019a0a04225882f07aa0fb442d81ef05d21a1c488850b072a25321f6c5fd10d2112a08cc11908e50f562fe83ed05661f5c22580cd07aa216c0f782e90d0e2444285839513c617f45e2884e87db112c2fe80cd07da21a442d81ef05d21a1c3748945009e25364278545176d21a629c8bb687db112c2fe80cd10d2216c0f782e90d0e1ba44888631128a142c021804f071e213c4f1848507d20fb41e0842f14322172434c44b0bfa21a44f143d590fa17f41ea894d06261e4c51a898b926a1b224a6c33d07a921a622585fd019a262c43487d706362534027884f17422eda434c87d0bfa03341ea8313067a28d43c9868910d212cc442ca6f0dbe1214389c88502450f562c485fd10a60f543c988690a261454018839f03fe1c4a4c5c44b10fa17f40cb879313160b9c533831307aa1f5a4c5c6870b7e21745d0884f0cb310cc5d343d590a616242898515006207fc379800f00f62b7a140c5fb019a0ae4140883f10922f540cf82b9019a0f5432c884103de2c444adc835129f15143fbc5bf108519662a88539106a210c2ca8b4887ab033415c819f0e7a19641ea88408e7b28443ea81e713e9) (ReplayFast.packedGroup 6 0x1fb427087a9063a065c259828289c329e403d821303fe05a40b280b30df903ee4618785101a05fc06680fb09c105fe3ad88b303be079c28d87ed073e104c44b828910ca0dcc30f87a9060a05fc0b244e185d229cc344821f14de133a07dc7851186203406681970f5213840ef851b08260eb40b48165016603ea270c2e90d0e16fc37488e70562058c44b433f87fa203406688b10eb221fc4708a2f05d21a243438a6f124e1b7c488819d0a160e5c22b838f07ea0cfc15982ab0d921fb45c486390f5201ec0c7841b085e13aa19fc2e90d1229bc0ce86870c621a0438c8a73043e0cfc267c62f0245115e2b78506872f12b4229433f831e18e4146859705bb169c27085f68527164c2b785a482870ba434386310b4a29cc1478036816b22cc2c3888080e30c5415c88f711fe1a640a1836480d722cc3c288c300e201ac4758b9306260cbc19c833b10c21fb43d482af032a031c1b6869b0abe2cd45608897039a178c440809711c207ac120821f04c6150419f4097873e28fa035c071108e22cc3c288c3039a220404b8313065e0ce419d85e310c21fb43d482b9069216fc0ca80c7162a239c34c869b0d3a26944df855f0c622b0444b816311c215dc0f585a904fa01ac2864097908e01c44598881039a20ac2f68b230ada161c3f688e1012e218417a82f3005a086c05a800d01f1025e0f5834912fe29ea038c82b11661e14461807110c20cbc301860105ea0bcc46c88eb03be00b404b87ed0566176c44080b50f5203e40cb84b3001a02c4385821b060e087c0b18897009e10cc12184ed0dbe19c20b1c39f0a76144a05ac75b11662d940ec8303060e299405a8a9e812f0cbc17a82f3005a1d6c45989fd0dfa02c42ed870b060e0c14440823506e6299403cc07903b501c6415884711661e14461809711d617fc46c88ef06920a4c3f682af02c61a6434d869f0cae157c59a863b0dbe170446780710f520cec2ed888105ba23840f5839704c608cc22b8541170d115e19f853115da225a1cbcb6505f205a4014821a85bb1d6c16e85370a9a0f14251811885bb1454289820108262d940b44071862e067c06384b316521b3c0ce815b02ba13b40a2814700e210f408486470d890a4e0cf8847116616144408b670f520c6406384b3162a1a6434f865712161b7c141c15d08ae13b4035c06b071e10bc20d40979056211c04b88e105061fb45e8816285070ae42d0878506be211c461833916ce1ea418c8195018e0db434b869b0e32157c59a8ac1112e02a42ed860b0692098c14182930a6a16442fb85c1099a233c23f846c8507087c11a8233048209bc0ef8283050e027c16e433f8a620a4e1e081af8b82233a04bc5a10f0a0d7c42388c3012e1fb40b1869b0abe06bc0ef8293067e0cec3d48195018e2b0444b853b04390cfe3c282b90d3618ec59a855f0b4222cc46182f90172176c054851b110216fc1c7839f11ce225c02783cf048e04941dd821f01fe0c2c29a82e385461672149c8c30f0a06bc0ef8292843b087447342938bb614520d7c2b902c61a6c59a82b1112e06bc29d8beb11cd098e2df88e6843b16fc47741af8572058c34d8b350562225c45985db0a260e7c440416394f6050e1a488ee812f22cc19c82110b120be428d8881005e104c1438289052609bc16e800d010e05340b280f8808f2d44023883b0ef2207c0b18801043a025c42a85d317061f840f3831b028623043308557117a222c172804f0d021a1c34686e91222092428382a504ea0e041a0830c828720045c187e103ce050c45e857705ca06bc343414397061f8415981e70a72154445f888b056219ac59a88ff0df60b8c4a580c5066a1e7204bc83b10021de418a80971182050c45e8263050307bc13fc99705c9098e13f87e104c629ea068c00701a109fe44e8397067a1e740e6816186922c520a1c35f107622742a5857d0bda073428a8513069200c413f87e1067e085c50d800d0022050c07d841302c109fe018889d04fe07fc2da86e10812003a04bc801062a1d1c15c84cf0fc2079c14088bd0aee24bc34388ff0dd219f448886310d3209f428685a906da0d94202819f032a025a140c2b9099e1f840f382810562222c5618be311710a0618a8280899f22741cb833d0f3a03140ca8868845b16fc45f421d8bfa17ec2fc88551176231446083150572067c2df836d117e1a6447f821d03be079c0f787e1173622f210eca3b10a9058e3bc883b02c6174c10e87e1045a23042ab854b111622f402781eb099e2154284c32f0bd1133e10e87e1055e0c5c12482818dd21a741b2826386920732116c83b0ef2058c10e87e10baa174c44d886b0b42247c189832f06760acc42a879d032a0db434c869b0d3e26944df855f166a1b7c5ec8045009e222c2a88485092e22f445c88bb0aee07ac26788f304f214241318a8d0735087644e8339072d058e2fe85fb0bf2215445d88c51182067c1a482b906d61a6c2af8b350b8216fc45c88bf1742222c0278bd8808f2d440b18047050208b4290873b0ba6087439e81e713ea152c3f5473d819a1cf442285570a9620d44208395133d1cf639e85570baa12145f188cc8e7b2dfc340868d0d1229bc34386e913362444066879b15de013c5788245024a1cf44124aef854a1f6c448831b07020d0457785068f372dfc34386e90492013c44a853f0f35)) (q (ReplayFast.packedGroup 6 0x18a44654b4f8f16285c3554aed8f4a03bc5764b338f1e03bc37a4b2981de1a52588c11713dd199e20f84210cce2e641e84b078c3a1b3247ac33711e9251e15c8946960305140c6815a95ef0f0408c48f585e60bd401681fd11e92bd6532837e95e71fec2a288088bb30bcc17a820f03fa1762577c88f0782231a576c7a501be1b0a56fc38907a105ce05c8b3282d705ac0b984e695a303bc06f86e0956b090410f830285fb0bf41234a9f846614b2452c211131921d608481268ea31e8406f80ef0e09186629d851488772b7c21d897487eb229443a875112e9050e1c1814306fd07c602281f10491074612481d1048d00de01b824687ab15d42b7850307ea186405f8454808f011c1ea8a8d8b6e231253dc34905720c541b24a798b1a034644e80d091e71ddc00388f2947f16dc0e64a1b947e286a0c9c7450b06217a024c049032604a2539c5850b1a1cea51fc57d0b0e1cee4578011000e1cea50dc8df114e160c008800716f5191e2c2864693db1fac2be87e6939f17b40b4841916e9266e5b487d6931703fc182497f85660ae43eb495583de141a4a5c1e50a0d247e06f80ef106524562db884891e71ddc58048698b12146a3dbc1d906051e6e2db87868e830c644aa473d81be03bc37f473b801e004a394c34914f51c9e25684e6806700d401981268d8b0cbc19d87928d4716dc0544667883e10942d3465b86720cec3c546478b12237a31cc2ab0b4e16a41478503048118be20f842309d5100e229840308a917a6301860111ad176606f80128af3076418345218782273a21dc38708a90d1e29d834687ab02a42db804682c70acc0b185710af219fa0b1c5a90b4a10c45d74047808e058c3e642638f7e098a0b1c1630f62170c3e7433f841e0bc2141c0cd04ef0c541ea41638f821d8c3d981630f5e17a414187cb0bf2174c21d85570a9614843dd87c7072a0cfc22a8bc904ed14262fc85d30a9617b417982f50b0a160c0168011043509de36886cd0d4224441b485050a1609dc31c433f832a1e2419d85ed0ada1762141c7b302c61ebc3e08763050610ec0b187af0a4217542e9862f067e1f1424085088c731eb40ef8988867f1eec3e0876309be127c23380a9033e17a4393833e8c5f175424285098f8617043e7443b8a121ed2141c7b30f9e170414187bb0bfa1ed42fd87c50f9e067c2e085210bd21c9c21d85d7067f18bc19f87c68c5f14e413945e98172031c17a833b0f1110ee2fe87b50a4217ec3e2819f0875148618983170632138617982f50f5a1e2401680df13fa1ac221dc5fb0f8a17f43da87cf0b820d24393833f0f8e173c2fe87b50bbe176c179851304220e3c3d68455056a2ad219fc43306920e5422a86d10d9a242c350861d0db216fc1b483cd09d60af415684d50d590a0e3e187cf174209ce2df87c882c71f040b1876284c7001c008800f0d61058e0b187b5019a09cc47b8689124e175414187bb04c61f1424087c308aa0e5421d87c684c7033418a82628507121458387c284e70c542fd87c504c70a0c3e74163819a1efc39485fd0ba6098c0bf87ad02c61f2c33085570f8e297457b87ba82c71ca43df85fd02fe1eb413185d50ba6058c3dd82730f8a12043e1833f087725a42e287c8867f03343e38a5d054f0e544f682ea84e717f42e985d504c61ca43df817f0f5a058c3dd80cd0f6e1c9c3de8433067e0a94153838307020cd41a087890966065c27689150dae0bac346827306190cfe2fe85d30baa098c39487bf02fe1eb40b187bb0866033419f87030d160bac52e89690f9216fc3e7433f8b52169c2bb87c7039a25a42ca87c882c717f406685510a8a125c52e87c90f8a058c175417f866625320b1c68902fe249c15286c902c60e0a131c7bf0e520c4c18d837f07061d043d6417f8d121a1c49386310d92252c0b1c3350f11050e1ac82c681f72b8c12140af832e12cc2198baa80e32be42d3406b892e2e7a023cb51008e211c03588ef00e223ac07d880d0f0a230c0668163054a2e4c18982e711fe1a64057886106920abc58a87ed067a1ea2057c0cd06260b9c47588b313f21fb40f380af11b2050c470857d1102110c2da853704c5058e03888eb01f620343c288c3019a2e4c18982e711fe1a640b1886106920d920b1c7851186033418982e70d0e1ba447588b313f21fb40f380af11b2050c470857d1102025c5c341438d0e24444758af1112e111c27f847f035d02be19a87a9019a0c4c4c582e680e31e14461880d019a02bc0388860815f23bc07d8785118602bc0bf880d019a050c189833305ce1fb434381e70dd20ac444b833f11c202d4459888102c6098a19fc2e70d0e24440f38afa828720342f6856d019a22cc59187ed16fe22040f3831b0d0e0ff42c386e90cfa18c44708945056209e40248261129616a40a1843b0d46199a057c0fb015e05fe1598b8a815f230c3c2880d019a05fc07d85ed0ada230c3c285a1101a0334458875910fe2c8c05a87ed16fe28bc2c7831b0d121a1c1fe8a6f124e1ba433e8249033a0e5c02280af00e503ee3c288c3101a033407d88eb0c0217fc43088d907da23ba141c19f07a903ee40687851186033403888610c06236407d817f86260cd41738ad10f5103ee461878510562034066807110c2180c46c88ef1166176c440833f02fe0ba4344865b124e1b7c07d82a50566) (ReplayFast.packedGroup 6 0x27ca148c8390b1a27320b1c5230ed6248c41d85d5091220f4610883f093a20d421985d310e615b417d8509105e0ae449a85a702c617b444284ab01521b642ca890b108614e447c4163984220fc284882f0572169c41e8735106e0c4c0b186e30d420db41b2819103420a442e0835482c7308441f883d02c628ac54284ea94571a6447f83130a1220bc610883f03361e4419e833b0faa24bc3f941638626308441f8509105e0ae42d38735106220dc1b683650322066c0d082910f220d54311833d09a61f5427284ad02c524d6284882f184220fc38187010d42197c36f888506260db41b2819b06821e4419e833b0faa1fcc0f38ab4910b17b425580a909a61392291c8730ada142441782b9184220fc0cf85230e061bec38086a10ab618ec36f836d062630342f68af5107612ac3c88b2709ce031c41a88851509148e284882f184220fc0cf8873057224d4189836d0d321a6c47f8b350c7628ac42085d30aa214e441a88430866013c2d382470a46298a515c3130aee1f5419c833d0fe61e440f780c505d924d6610883f10e615b46068af5107602a43c88865106a253c2e948738ba6142441782b9184220fc43987d5126a1dac2ea8923093a20ec41a8af908661e442d4833d14321be462284ab187124d6284882f0572308441f819f126a20d42a885451082210c5ca87030df21a844df836d0a0e0c4c0ef81ef05e61fca49ac19f057210cc02785a90e061a842ad865f06da04a45f88b7f05c21fca439c509105e0ae4610883f10e620d42198a2b0b521c0c37c86a10cbe26fc49a88410a72210c602876b033e2ffc41d836d06263032602c5d517af122461648738a1220bc15c85510a8a2104421887313061bec5cacbfd0b4928ae284882f0572308441f84330b521c0c37c865f137e303c49ac1eb034a20ec5f889230ed51426610883f0bfa277c49a876b172a306c422850917ae30343ea856d180a210451588430a8e15143d98835056607ac2198c1f8b523094381490f921e0922608c4910ba9142649a8509107a277c2fe8c21182220d42a28c1e98531b344888a690a1530461e48c1098372e542848c21126a277c2fe855710da304624f85d490db20e44368c0c972b24d43b589df184220fc189832f066a0ccc3f987910faa03145ca88450ab2152c2ab87b314ba20d45cfc2ed12722b2a5cac9350ed6308441f83350f22065c19787f3018a0ccc3ea89df172a28ac4214b958a72151c2a288410f6620d4159804f080d24d6284883d0bfa24d44208969183d24d649a87b313b2127441a850913be17f4610883f1456210c29f884508662e7c36686cb12221b6c60885070aee1f545ca84ab150a1392608c1df03de07ac3f987d5065e27f460882f0973f277c51588430a7e276424a883b093a20d41ca85010bfa308441f8c1b08aa12ac25980b90f220cd451c8c290bd928ae2848c2c926b142441e8c3513bd14262fe8509159a1daa284c9df0bfa308441f85090f66154c2ac855d0a8e21044228835108625dc219883b072a24d44e1879115ea15b428289830df628ac4244af5907230fc2f649c38866268e06389a2926b0cbc19a83330fe61e443ea80cd096607cc174893515b5268e0cb89a2923f247c57a8a65034e270c1be491f836a0b441c145098bfa1754242847b106a20ec28480cd187a1fca284c5fd0476308441f883918861e4419a8c4510820e545cf87f305e6247c0ef8c410faa14244dd8844988b31044f285ec9887277c610883f05b221042a588651089310641c8c3f8992273261ec32f125530ee23d8a069873242c60d4c378bfa25a261ac547183d30ce1ca8c2298630abc4384c2f93a61142616c5c5107930ae2fd82be9853293c2c74c278dde309632f82b0984317ec61082bf1075308e0668b9e984302a42fd862717a9307e2e28842983b031c22a4c1b889a23e260cc54b0bf6174a60bc5fb157d30560c58046982715442894c1181d2036c4194af9896610cc0cd8af8981f27944204c05981a143c6024bd797ae293a606cbd70bd9302e10082f298131c442ad8aca8c9b067c15c804f086604a4326855f0c621a6c36d85a706d617d42754c078bf62dba602c83913ca29f44e64bd790722f5a601c197024530062be86930a252ffe15c819f16922ff62ca8848976b2ed418243638d360d8a574c04f04922ba40934bfb849219c459a8a6f0d36049c1b180ff020e0d04182881095f313b457c85a897f30bd42f585d497eb187436e4bf185720ac25f6c47b08da11cc5f4c18709b52f9641c89cc93cb20e44f24917922e0db25ebc4c3139927962c389cc8a9f153c4f24bd386d216a45e8c6310d392f2647a87d6975711ec23642d58882106a00dc39515b6274c286401781920054094864911fe242c174801b155d005600a801717550b1616a82c4978b18142e8853f0aae0f125dbc8ff14692ebe01680f89757282c1744ac9843e2b225cfc1ef133d1c4e174868914de1b7c3894b9b82f2046a5c7c45d08c200bc1da44b98972110c27f4a4994ca0c0c1828235149115ce2b98872927f07ac1598577127d2e2e2af86da923f0bcc17a81fd123d2e1e3038b7c96ff049c09480ff017208fe18382f7043e077c11f4b7d859e0cac1c14b71865a0bd2150c5310a560a8411b4b6f890217425b4c45516cf24dc0924b57818e06545604b5191aa))) (q (q (ReplayFast.packedGroup 6 0x153e105854e9087069c04940538866014a420c47b0bad20f61528258906f11ec23048358c1206e41c1483388120eca418c38f08b91fde0ef85188c230eec23940bf817e032c30847d58b522e641e942fd8ab6197c17e81268f2303cc4b7476b8aa6175a39ac5390bad11be0da81a714ca11ba38fc1ef04811c761c784648def15744f045978b2e164c4ba46dd86ce29ac09346d785460d6a348cb0707a519de59286d88ceb12144da464b8c962fc2311c29f06b515ae17380b908c1145e10788328a1307fc109883288df187c1be445f886613aa227c47308da061c058811a872321cc49442678dc61b6c350826706d90d362fb895f11090b862398be91755099e59a855f02520b84124416392ce13aa038c231060d01365fc845e8097058c02685cf1842142441785f91092211441f804b00e2067c3b5848917a9081e4b0845080e301c42198835090a2f52038c4eb0dc61b74350865f0c6201c42c88595108614b410f82070f660ae4120836d0b52077c189856d05e61d343f981ef1081081e11885c3102101c627586e30dba18c436d863b0ab61b5c38c85f70b4e0d041a582a5057220443d98207008601c441a849d0ed6262c093407187a601c441d847b17a9081e12c82310fed01c62d382b90f660e3c1ca80711081012e0b1804d0b9e3084542848508f620d441d804b071e0e5442089e50a2501c62d385a3056a15b428b87d48097308441f81630bf22114424804d150a121441a847b1076142441784890ed6067c2e7804b0b7e20dc418873500e210cc26a84d31086099c34e86dd09da12c419486ad17120f3431d86fb0b4e168c15c82b50ada15bc3d987d51082081c3a64329869a0ab41b542678c3a18c41e685a7055a1ab2038c43309aa134c2ca85970b261ab45c484b1072213b45fa83cc809710cc0cf82bd009601c42d385950bea210c1b58ab70d3a0e545d3884080e31c0c37d87010ab618ec36f844f0251013642485d712b61424417816310920ca4610883f0bf221142eb846f108614e442085470f6601342f882b908661cd441b888500e21bec380866d0c761b7c34884eb0316067c0cd876b15521e42026c2b9069a0d3c39a8831106e17d444286f70e061be437d86a10cbe26fc31d8267034201341b6894504920c4c53487f284cf10cc311871f0cee15cc2b7856b1296099a237c5bf109101c60d082bd00e213aa194c5d710920ca43d985470fed0ca62eb88490652210429c87f68653142441781630bf2211415c8a9b102230842eb8849107e1cd441888370e3a11bc2ca85970b26210c2a2883508660ca41b5869b0d3a1a7c31d86310dbe16a427684eb0aea129426984d5126a1c7a194c1630bf22114610883f0a1220bc2eb88491536204438e846f0b2a210c2a288350866165c15c8735106e062c0c8819f033606843b587910c2e1a441948365156a1a6a194c8370a1220bc610883f0322058c42485f9108a175c54d88110e3a11bc2cb87350342188c33a819b0f22067c3b5818b0b2a210c2a2883508660ae457a85a90aee0ca40f785c1107a1ab40898a910276276e35b80b913b52bd6284882f184220fc0c88735106e068430b869103361e440cf876b0316058c2fc88450866212437d8ab58c762aa654885c107112a461e683d1072a010c41d894f81ce050238fc4d317121ab41c983cc88df0ae4424883f0bee1334542894f106a10cc44287030df61a8431d893b06d61dac0c5811308de04fc1dd804307a11c7615c871f0e3a1a84345865f0c6224ec1b583650ed6062c0c8819b03422a44442895a95231cd441b85950b2e210c31185450cea20d421985a90aee0ca40f78aa905d124d635e804d0d220e24531486d88c6118426183b482c7308441f89350ed621b441d8509105e058c42285d312362a442a585570f661e444208835072a013c61187f306762ad457a82f30faa15b40ef82af121d2a462e9891b0a962a4255ac163108a1614436883b126a1dac610883f06722bd43c882f31236174c1088a918f66155c42082d9106921b6284882f02c6211449a876b184221b454883130fe60ce43ea883f12ee20f40cf85d51236174c24887b30a9620d402782af108207ac5fd4a9182c6211443685d5092220d4284882f126a1dac1898c21107e067c0b188450ba6246c2a587b31082013c0f78917055e1f5419e8791018a2e7a515c55716b928660628aca926b058c4228c05167e210a148c53103b20a820b1c1630f66293c2ea884305222f5c3b5429182c61ecc284882f14560ad43ea829113d21fca148c5d502c61ecc5278843052220ec23d8c2c852314244178291184220fc0cf8935106a10cc51582b50faa2edc36c84ed095612cc50c8790945724d441a81630f6628ac3f98c21107e10cc284882f0ba6154c4208ab50ed6067c54885a70df21c044df86df09d62a144bb883b015e19443c8856d06762bd255ac163156a1eca515c1630f6628ac3b58ab5949e30144214a9182c61ecc5278bfd1085293e2a385d29457308441f8935106a10cc0b187b30a1220bc0cf8a2b039a174c2a38a910b4d0a46284882f06260c8c508879105222bd2515c509105e308441f87030e021a8436f836d09da0c4c50884ab149d27364b3836a926b058c3d988f98aba174a442c4330b4d21ce4cb82e68a4715dc2d2416382c62a6c40843558922) (ReplayFast.packedGroup 6 0xefc0ec8c0b12e614d42428560995b22dc3138ca2995722842e288aa99530cbc1c14ca7959a32924c6c32b131a0bd454d89a101c6127a4cac4d31329324e214842b194a11b4214842b194a2eac44e8acd0eee22dc24288891866229c64f8c92994b22dc651c5c111412f465e885a699430d244234c9f8a723242140c34b0b8e22ac6488539114e0a0464ec315108d326e214842b08d922be45585bf116d16b664b85ad115e109c21685f90b5e22dc29f8c938b7e22aa316c1e705d90146028862d0c2d322e0138288975f03cc5b84a9b83fa083c1df4a73862617b2490c32f05e62ebc17a483981ca2dc22d6cc971436324c2b688af14e61f7c2fc89e70b5a155c44488391242178c2ea8501047610a4048808f08560bcc17a802d04360764181830706b604b41c18777023a062c0278bab0242227432489bf0ca124862e587ff12aa1bbc3458a67108d20e629f88ab0fbe2a6c41c89210ffe0c6c64549218bf21f7c64d82af1242214a64dc81d10e21f7a649cc930f7d326607682f69927324c64bc8b3192b16dc45b4c93963622ba648c429085a14aa647c35b0605323618380b1077d04d609a802100c9322e0f78a3112a9322626084fa937310cc4dc4c879082278462b4c85892e120462b4c83834a260c37d84330b45308e2db88e697132e242834bc5917a03343bf4bad91ba07bc4044b8185321672599c0cd0f092a8e3e58aa3101529f640582b90f5d162e0ff858b14f92c763e282b911ad2b7e2c6801093cb07f44f244c5873a131422e49a98912127462b428185020d9209cc0dd08fa043423884db010e05f4034813885770334229411585760aac08a472f8b9a26a4158461b8c3623f440f461b829e285c17a8b331816209461187b10c3620a417980ef15be1f4c2bb82b301ca077c39781a70372046c411882d1656136c40c8b81104e2c745c4c59517592e065148b048e5f186c0a782f305ea308c0778adf17020e0c397837e97032e042fe882a970316dc4164b2b872a11ba30dc60114c2186a56fc0df03fa1bd2530c4c917c101d60da807502d119161a58349102118de31b86450211089e625830303ba0a6c1ad42258aae2782110c1ed03c6184a081c2b9009e0dac530869b044e0894110855f0c7604a409380cb017e041c08186a9086e2b7a1b1cb3506c52986530824693af11b4227818710da000c08d49078da21bbc22a89070a1526ee25980d31355257e0f987ee8b2f017c09b446f83d626ea198c33108dd03562128596802b035400a411588462e22004c00902290e1e1c3895e8ea700143a9470b8476011a21ac19908691a3e622868e80bb01744eb46ad890e28f2310c53d1655002e0058620808301045e245d9866e17622bfc0030e15015e1658056812f15fc04b403980721ab2568ca73170124562be891493db03cc568473d81ca1cf2323c64713d927e630089f8965b1f7c596488191662202114c04104510f1e02083c6878b01041e248478096211a63ac8b7000e31d2640c32f180131fe31982e498fb03a463dc20905ed25c605c897098f3041c6014c7794d6048a12dc2a504b531d645b8011001e1aca639c5c1119131c618a804a98df1a6c1b54121865e0bd418380b90241319e1188c66938f08c40ac89c698db08c4540835718d7167429a4057840a015a1ecc47507b211c22aacc4304aa07dc37e41598462056202ec55500b931a607880e10de1271e29e89c70b3a14b2633c53d0a6131962618262973b11ec6308b9d08b9318e2fe897698c311ec08c4c5f807a0104239412181fe048262ec18909b5316e2a989de98ab2e0c3f049c7938e08bc1618c550046095262cc68b0dc525ce622897287870f0c1a24c5780820f0a62ac08900ce271a55eca65157a024a12bcb9900ce095a348c69108a1314e19a84c90bd92bee0f98afa98a3210423d8547078a0462627c0c715c118860068620830306041ad4c4d822e11d2625c307030a0c0a61ec7a301de30f2624c39508661a4456d4c47833e10cc5e94c45807a00fc1834b1f81722c7a621c25500460962620c1850dad19de0cd84b30ced30fe0fc82090d6530b60778c2c987b1ad406f87a298730d240254c358f1e0cec6114c2d84120bc2611c78f142e0bcc17a81f91665096e021825a984319d4410452f8b2214ba60dc5f91181303e2fc88d6981b17f42fc885e980b1814304885e97ff17f442a4bfd88c21174071838a8cef19dc273411594ca04525fdc33705e10456049811506092fa61978847069221825ebc57d0d26146a132c6bd04ca185a4b5c47712d52f561ac84da976f08cc1834b9f80d204fa1dcc13b004204fa012c02507712bbe577877d11761f1461988d2973309540518256972b151c118852d0462293c2fc82e3060529165228530972308c42a3852c965708340fd838d0a612c9e2a385d704622914592c231160f151c2984b038bda173c4844207840e139257ac5470bad2ade15c8364956b11dc25d8b8e955322cc5c84a9b811e02441ae4a9188322caa542c31f061d279619b8930932b10cc272471d81721c72168c2d1058629940498309821e0c224c5c10b132925be089847d08e505662a489a682ab05540ac84ec92c31344272495f8c1a1a941cd495b91fe0b9a4a5c4bb08c2117405c8b02926b12ac23249158a6e144a422c04b122a211a421c1b51085)) (q (ReplayFast.packedGroup 6 0x1ea2315c4ab047a17042df864711aa231c23d84851176223c06682bb135630cc368832111a61a2c31587e48c8f12ac2468481098222e43a6879e8c5f18bc25584bf097613042df85b7110217ec2e886470f7e16b43dc87988f7f17ec2e887bf1126041447247bf8e7e151444a4647809e1efc39f89790c8e0ae446f87df98662302323c73f12f2191c3218323148d1efe45f87a50e9b033419189aa8c8f08ec16f87170b5a2a8a321cc7f049118be11e823b0b82170c2df85b7023e235446c8823170a16b43d084c70c5d18ae29c82e90b1218aa317c8c702322bbc2ee89788b5b03141918873128d16060668b6705750aa647388cf10562bdc44b426785ca0b9c0f786c0847b08f432185ad0552079c0f781df033e16fc2db88e7118623842c08993112e099c21985f30bde070a11ec5ad047a067c2e085bf0b6e191c3ca80b90c5d191e11e82a903de067c2e085b7023e191c360862e8c8f079c0ef85390e9a146420885891659190e2d6823d0552079c0f781df0b8216fc2db811f0572190c05c85810d821e54323874c8b03239c3f688eb11c216045974795919620dc45f46c181722f1441b88c88c87067c2db862f84ee211a2d6c19f0b6e0afa254c19f05761b4436586a10db6190a11ec2a9033e12ac25485ad019a0aec36886cb0d42156c36d812909ce08f431744a98552067c0628323095116b625582a903c607b42db8033108d12a648082e7047a1b02019c19f0b8216dc13b8349062a0fdc05c80bd0d2e1a6c34f85ad0d1a157c36f830f0066139c254800109aa19540a542a9833e16dc1548c9d04fd1dde23d873e8e87207c263878e8d831a2448186df0d36190e273862f8be60daa13fc27f06d917d647388cf112e296c470443d91ce233c41588c3112e11e457b434f92720ba2154c5b7055232741a744019186131c3d4434f833e0b9434489030dbe1a6c49485f3056f139c20084ea85530adc15c82a9033e17042e185f505ca1a244818a6f0dbe1a6c019862f12520d3c2f9866d010a13ac32186c1087a2b0402780bd10e917d62db8c9c8b5b21fc4378795187621aa2acc4c70986291a1fbc34907ed14ce2ad86a1060e0c0c07f8341024e0dac021883c89fb23dc423442d955e0ba41c787f68857239c4658ad70aba25dc46e8893117e10a61ca8aae884f151c2a1860a883b239c2ac88e48117325445988b70b7e170c455808b10390fde18a836687cb19444e085a2850317ec31341c397a20daa098c1a1057a0db2092c0310769040e10481028117022c3df82310a8e14ca045c08b192d046e09883e4811f062c385408b8b5a172c045808f0ffe046c40e85fd10a622dc15c82808237022c0e1808b024a329408d8777085210ac5d5889d011e1ffc45b85cb077f067c15fc283108d099e0cf82b9009e099c22f41c38bf6228a092c5fd10a5046e214842b09122aaa047c08f115d0246076896312ca0bda047c08f01220ce43ef4091993e229c2d6808b085210ac2fd88a3057e22da047c23b0122023c64f811b05e6302c17a82150249046e0478c9f1156171c40e408f811622dc2fd88a303861f7c2d6811b10a60ae411d84290856229c2bb808f103a21c445582bf992215144448b2b113a2eac651408f8122023c17982f5005a086c0ec8c8e8387046c429808b085210ac1fb85fb114622dc0e182f305ea2a6c05c80e3189a037c44e88a1148e134c33b41c3903a263411d8429012210b44fe82370a69049611c8c8c823717f4045410381d20bc2045c8b7011617d4451408b8236214c15f881d116e0d2c2d683f7024a291c4338743083a023c0458abf0eee070c0ca84fd092e1234444810311390afe09285ad0236214c15c808f0116109c215883503860efc451862709f6179415f43bf8236214c1fb8125148e324c3ff85ad057220d43bb81950baa0efc15f831306da1a6434d890b0abe2cd45ec804f11121244364889c857f046c42983f7024a291c64987ff0b5a0ae441a8777032a174c11d8091011e0bcc17a82bf023a22241838a738a8a2eea41ac5d507ee291c2d68abf12461274451889d099622240cd84b308662be4276856d0dc61a84539836c824b04942ea45f5877e328a092cc930ffe288c2e98cab024a228c08d88530eee067c64987ff077e16b415c8889093e013c15f80f306260bdc0ef8916877f16b408d88530572324c3ff842908562eac44e8c9b090a12244448777009e2f7c0cf8b49116e0d2c2fa881d1662117a092c11b10a6324c3ff812503661ddc1df8add11110efe0c585ad06760afe17982f503be02e45854125884e10ac644411b99261ffc11d85ad0b42024404583f702360494523832d106a285c16d8a9b05e5049665387770236189c45082bf113a0efc40e8107018e32b402785c7024a22ac3248c9f12162b9c4534cad82360efc40e888900d626362e388aa857f0afc08dc8a3116e328c2d6898d1112329c3bb83bf19261ffc214808f08560fdc5d5889d10ca291c1968a17023611d24c6c5d5090a32921dfc3bf194e1dda1dfcc930ffe17542e9823b07ee047c65688a3077e291c6558197131932ae2428545195526361fb823b19261ffc2e985d5023e0efc52388b70b5a32b44518429085622240278865113a2eac450898d09a61f7c22f82b316632cc437143bf8b5a1684214842d065a285c5b882f301de) (ReplayFast.packedGroup 6 0x30cc314888e855717041cc839700e618a4469419d811603341cb836100e608ec2e085c3023e0f8417481ef13ea23244128ba11122219438b85fd007212ac0238c45066100e6219804f019a17042df82bb0b021b1c36886cd0d961c642ad861d0c621b6c0ce8ac114c613940b580390be617bc15582dc87c30e5c03986890d0e29bc49389110d920aec2558213019a08ec08f85fd07c2305456043e191221e640f78507066a2e321cbc36100e6023c2e085bf10ba215c42a839710b630cc5d0884e872f14e41cb885910fa2dba1cbc53910aa03342d08ba1109e0d1402783bb14c61adc357868b121610b21b0c08b00e6023c2e085bf072e217442b885510be14fc1f08485109e30cc42d8c0d122a30041c7831306c10f8639f885e872f16fc2e0839700e50ec617486890d0e29bc37487568733223445c8c3311910e5e1cb85fd119622fc47285d50cc2121446e8c3311250e5e10985fd0ba625a429f829b91be1f7c44a42138bfa15142e94073811e17042df85b710c2239c46788c3019a0a6c46c80730fda079c17486890d0e249c37489110d920aec55787a909560e3c19a821311c21f6447586011725084e48a88eb05660ac41a38896831f14ec1a2407380e616dc2df88e7011e218416f8333031e077c51785890a361864144802b15220eca0c7c08b0b6e023c43088c30536236406685c310561704467811f05d21a2449386c905762abc3d484ab071e27e4475818f11c2162428d821303fe1bf43858117036a1a3a0c7c5b711860a6c46c80cd05d21a2449382bb09561b243d48403155e1a1c31889110dd229bc2e088cf0b7e239c04788611162047c619889708ae063c09180ff1452136c0d3870a831f0e5c0ce818f09c618e421d429b8b6e023c430860305360de61bc87ec853716dc04788610c0603342e088cf0b7e239c0f382e90d121a1c1d8892712220acc14d88eb11c21fdc48a40738b6e230c066808f10c20a9403988d907321fb40f382e90763079c2db808f10c2180c2e1882b0b82233c2df88e70d0e1ba4488829b05620e9e47088cf11ce225c2fa847f0a7608cc58886fd016a0e9c289429b8476047c619889705361f6447543998c060de6199830b96460afe25f888080e716dc46180cd0b7e239c04788610476047c16f884700e61fb416788eb057e0aec368868b05d2077c51785890a3618641c78897009e10cc34842bf866612ac0238379164501ce15285b7019a170446785bf11ce023c43081e70636299c4d586890d0e12ac25884b3095a29bc49386e90cfa0674557838f00e6238448a8b810562148444b40738f520cd443f88b1073201cc2b685770bda180447540ad815a052c329810885370f0423f8541088e1ee444083eb0742103c21f80a100c908f62a28c06811f18ac11e85c10b7e023c14d88cb11aa17ec5b782bf06162374562854b112623941f085ad03ce1e943f4833d0b1217b2185c5bf0b820a6c15f823d11aa232c24085b703de0ba4343890312221a6c285838f08ba22fc619884714f61efa15fc0b9019a1e5214dc23d047617042df811f05360afc39f83b108ba0c2c45d8b85163a033426c88d315de07bc61982e9111e1a1c2a283e90dd22ae226ccba10a72146444781df07c10c2e045829b0b8208f415f83b108ba1cfc08f85fb16be25e418586c11122237c2d687a307c227d419e8b4b0bda2b7c2c68b7a87c30ba43198bf0861716fc2db81ef06161efc44580cd05d20ede481869b0c5d0c2e0f785b7009e30cc46082b906150ec639f823d0b8216dc46388cd0bf60ae44bc85d1119215140f7888d009e0c2e64e8642857f0afc4638c85091a125c45c888d1866232429c891506890afe240847b090a22ec4478c3311a614e448a85190a26235c0ef85890c960c843f2429b847a0e3c14d82bf090211ec24288bb111e03345578c330da2234c3458539146a0ba419081df13221f9215fc08b0b82231c642848d092e17ec45c888d019a2abc61986d111921a2c29c8a3505d20d1418981df17ad0a6e1c7823d0b821cfc14d88c7119a17ec4bc85d1119215140f7850b111a2b8c5f8429b847a170c14d828110450a6e39f838f047a0a6c15f8ba1111e013c61988d3155e14e436683450c3a0eec1e742bf889a16dc2fd8b5f12f20ec420484ff03160afa14dc73f071e08f408f82df05360c2c2fd8b5f12f2057c460888b117a0ae402781ef0e5a25120afc96b156a00bc20883e101ee057c2f6430b8b7e2e1445d8837017220fc47b899714f50a6e11e835f0b7e047c10c8b85117620dc2d680e10f41086608b8473162211c400185fb09b22dbc4bc8527076e0ed4185896b0812038458c89f6811f18ac11e835f047617042e185bf0b6e047c16f88d911ce233c415808f0c8e230c4b5845d0432045c5588471060a08d426c835a843300bc37e80f704660c0c625835b1102089c14d829708220ea42098219067a0a123ffc39d1101191e04785b7193a28d434489270c8e1fde1c78aae8c8f28d4481869b0d0e1ba42e185b71056170446785bf11ce08f446c864711c230cc44b83c10f721d3447547b98a82111c1f1474d85721c7c5648ab68c8f16dc2df88e7122a23ac317ca7b108d023e2db85c1119e08f446c862b023e11dc23f88c3112e03340278c9d011e2402315c23d0b6e12ac317862b11b212ec26088c30e9a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c51a83cd0a0a0c4c1c4856d0aea15bc35482dd0bd905ae2df8119002e1704465848111aa11ec45f85b713be0efc42e4119802e00e42e081190902321459287c2823316dc08c85470462174c0b5819d1836303c1df8c0c833b047c00b81190a8e08c40b589df0b8216dc0ce80cd047a12145c88ab10b220174423825710b2216c4278395086610a436886cd0d16187431882e907a6169c0ef825a84af03341a4831511ee0e44344888f11a6249c214423d8b6e170400b81190a8e277c118816b033a231c1df8856833b151c118811f1172226c3a3886b10aa22ec2428b911562067c44585910866017445e85330dc61c0c22f85a70b46134426a82ad057a15d42b7897480bb188402e825682d7321c2984119802e00e42e087c30f8a11ec3e0816b0f9614fc30781190f6905ae01c80170b821f0c24287bb08f61f04219816b0f6a17f44ef839908520e544d186cd0f122444282856d18a6098a0b5c0390233067c14187b280e70efc4094017942a16fc00b88d5023222fc06680390f9206742e088cb0baa19d444983c5085211cc36880ff0ab61b3c029c5fd10b9005e00b8039069d005e2df85c1007201cc00b823d02322bd431487c10f6a033402984ab098226ac191878880a71eec2fd89790f8e10a41ca86d10d9a1a2c4888a350a0a0c4c5c640178072046457a87bd0f821f141b084ab145a0aec36586db0da2156c35080cd0072067c19486cf0952005c09484ed02d60af4029436180722bd43e281190f8203342eb808f0a720e6421483950da21b34345891105d2141452e856d0f5a263c1b087b48233046401c85bf0b6e0e5c3e4841d0bad0e5e01c8119069f2bd439f87ca823304642e180390f6216fc2e083b100e504661cb85bf0b8200e4039834f07920f0c1e28bab12ee13bc08c43c395ea0e5c01c8c64872f16fc2e0803900e60e5c2e180390f6216fc1d8c8270a8e21021cbc5bf0b8200e403983970bf625da1cbc5bf00721704039834f07920e5c3e483c508e600f462843978b7e170401c8073106e1174017834f07920ec428083b502320eec208838f0172099c0f983970a8e1f143d68433079a1adc345898f0f6a23dc3d943b180720e5c1ccc5470a721f1a1cbc5bf0b8200e4420807286c3067c13b87b2869f0d3c3e486f711250d3e0478840833b1f243b588dc811f151c2a287ba80e71f0c57a88ca807301cc2db839711d6067447082df145e170401c844d119e023c43085c30b7e0aa41b08401097603141a788d886c318044fc821917261fb423b8313066a24bc46c87a90d1203141b0439785be06742db8073145e17044678039089a170c2df82a9072e11dc46c8399080203141a7c34f15950e662db85bf0b86170401c80730552233c1cb847711b210cc11d819d0b420f242b2804f11c20b7c51788e70732142c1c7846501720ba41a28689077618d438a43998dde1bb4345863505d21c741e943978b6e170401c8073033a238416f8a2f089a233c10c84ab080212ec062839911b1086622e821908c10aa6467889708f20aa425d82ab8ffe1172133c47b106e117410cc0b9071e267a039c039011e17042df80730432303413389df0a7e25dc466426790ae1ddc42f42198b7e170c2e0808f007201cc0ce811f05be0aac1e4826704320e5c29288c6872f11ec43e85d48433204c42b885908f617ec25d845d0432057a133c039023e170c2e0808f0b7e01cc155804f072e0674219826718c600e42e085b7098e1e7c42380c5032e0c7448042678792099c23d883708ba02e4017838f076a0f4c20886b70d160ba44c789f484cf17042e185b7104223242fe81ef108e0ec413386430d0e0acc48887e30a0e15b44c743b181160c4c18e831b0bda1e7c3f1858d07f60cc40bf43978b86170404780390b7e01cc155843309be0674409885710b611ec0f783970956131c3c980c50733065c3894397973a276c41b42ab872e0aac2fd835480e701cc42e42ab872e0d542fe82aa872f213c631888c8557204c42b884f08f62bda109c47911e106762db88470b8206744678039089a170c2df82130976100446c80c5063a0b9c3448a6f1596225c23c82a8842716dc0ce85c1119e16fc4738039072e23ac15588d908ee084c22e439784262452155c4df0b6e211c2df819d11ce00e4155853b112e013c1cc87ed03ce0c6c1cb43998b1222041d4858b08ca146c05c802d03be1bf417480e10d121ea41b0ca6f15950aae2db88470b7e067401c844d0b82170c21e804f06c20aac3f681e7072f0acc321436186361fb4155c5890a26084e1d48880833b00e404785c10b7e067442e88570a7221020cec0390b8216fc0ce403f8a72210464389e1078600fc298419d986e01ce63188ca807317042e185bf00e60d841cb819d1196209c45f80cd042623745e38b511126013c43280390f4a12ac19a85fd0bda16241d881e70fd1084e6198893090a27620cec39700e617040ce88b9042618a445d4213872e01cc2e1819d103e21ac44d85c111720d8404785bf1742222c0278433042622f40f78bff05561adc37186ef14c60f4c3ec845707120e4c3f086a917060b7633f84ab12c10aae0f7868b0cbe0ba41728945018a0c4c152879d07060df40da81a706ae261a0cec19d042701cc29c83970bfa174c039419d872e01cc0ce8213072e01cc2e083990556) (ReplayFast.packedGroup 6 0x45de8397091201442df82ba80a331c442e4015807e17e41c484a9085a17e401f83890952000425684b70eba22d443187cf11b6231447688e3057207bc172827f0c861a1c48181910342005437489110d361c7c2858ab7072a0a3402844b78b8222e43e188c710ae1d2c44f886f119a23240f7813105ca1ba4481869b0e9912b624a84ad0b82218c3e788db11da238c15c81ef04fe190c0c5819b0086253c3d544ad8f86231c42b88cd11920ae40f7827f0c86062c0cd8043129e1e7a254c0010ec61df43c3876d0f062a942e082b905ca1dec3438903174218c434d8773094f22142f88ab687130e24253842b085b122408985d7085a11ca253c389094e170438644a7892a175c15d85c1085610fe4b7842d8a4e297a215cc7110ad00fe2fc8001087e1cd429c803f085a10ac110c53900021d8c3ba876f0e421df43c3876d0f061de42e0813104421dea21fcbbd072e12240898bc7078a11ca1cbc397087b16fc5f7443b8b7e1e02216c7350a720e24215c9a906890e26000838884431db43c182b90efa2e8432c877282631a743438ab702620b9c172866d018608821c4ca130ed908a656c86fc819314d4114852c80030e24064800111de16ec46880a9075625ac462442994fe23ba0b7c16f0646283a0b7c82f063a1e4a056c16f0159109e264888087f7130c1e143898712000406488ef14fe0fec2dd88d114e208c40e68303060e0aec300835708d631aa1fdc00107f61c3220ec47909890fee00080c911de0fec4718863071229c453f8231039a176c2ee85df0756182c213884918ea11942968413071e16ac2cd81db12be26721c4c00107121f3a10cc4bb08ee0862201c007001e004436a43fb800209b21e1c00f000e0044382438987120f0a1d7c007042d0ea61d783a907db0fec1f0c00f00220e2a1e1c3c30002231413681cd0bba0eac471846503de0e3c59085cc8787032400088ee812f025c44043bf846625ca1d8c583088216ba15ec2050351032606482bc87230e44431417182e2049a1cbcb0d11d10e4630488da858f077c16340c980020e2446280c90b9e0aea064c001190e210446885c5019223a21c4c00101510de60ec82368663121424b833086c3130c3a2434f97ee215a198c8d50b8a231a0b1c19f02c60d9a194c7e30b8a1fa216ec9d708e50b4652e89f50f590b1e2b68514858b0ae40f7827e857b00040e642bb81520eac2ee896c8117022c52c42b781163202156c08b15bd0aa604582d08013022c00442a781162af212dc08b1605095e045891e840b022c19841d38116210a0d4c08b129906760458c0082ff022c524415f81160b120a1c08b02850566045817e800f022c003400f8116003a0a5c08b16950466045861e8023022c00840f781162992078c08b13a103360458ace8193022c48440bd81161a3a049c08b058d01d6045869280cf022c049405d811606a201cc8130b92215a019ca3708e1005e2fe81cc8003170c2db8017105616fc47380390f9a08c42e088cf023e0004066803302b2225c558805d11c210a4368868b00ce2184301884700ea0bac0f9837880eb0c4c18d830b0fd9019e00080170b6e00e43e685bf11ce170446785c31056056444b811f04622ac402e88e108521b4434580cd09f9017629e805c80770e841f14033800203342e185b7002e20ac2df88e700721f3411885c1119e047c46c8ab1006623ac2a1884707da218416981590aaa095444b805d0fda077c470831b054d00ce2e085b7002e233c2e1882b0b7e239c01c87cd0002047c2d0803310c2271c470808b019a170c2db8017105616fc47380390f9a08c42e088cf188a0c1c625815901fe296444b839508522da436880430d162a3c1294033802e16dc46c83bf0003170c2db8017105616fc47380390f9a08c42e088cf023e0b7c46182a90792000423b84bb08ba05ac55886fd1102211c1d488e102be180c4308227062a077c4a540018b6e16fc2e185c1002e230c41588e700721f3446788d900ce211c0008861007623ac01980c500e900ee1188543148900ce2db801711b21704423800110c2233c2e1882b0b7e239c01c87cd00ce230c08f85a100660b9c3448a6f0076065c03ac7a908020cd4045823115623114183830308d6299463686fd01e201d201dc8e70462133a019c23115620c6c18e87ed0f520c1c164846b0aaa31b437e8057040a03c4129803b0d0500062db80170eb221fc0cf8349062a0fb41fb80c9018a02f434b86990d3e1a3447f86df061a0c3c51d81d30066183400084a70da6195425b814b09aa0ada033c0170b6e236442385c10b6e005c46785c3105616fc47380390f9a08c4461811915620aa41e4811f05be0fb4430819d11d6150c30082d300ba23ec621806710da028407b823d866a0e0a0cec5b7002e170446788c302320fb443080390f9a170c41585bf05520f24473811f0b42271c0ce8197063a0b9c3448a6f0dbe048c4ff845e833b238446187a908020cd422e821902d60ed40ef81f30822104c55d87ec82d711740178460823302e40628a070f5101ce2618880802f04642e180170b822084240882308f6207c2df882700721ec42a385b713be01ca08cc5bf0232005c2e088cb090a224c24088d508f622fc43c88a900721f242db816b0b9e10742a9842b0866237436886cd0d960e54345861d1222)) (q (ReplayFast.packedGroup 6 0x225c3ad81590fda0acc0f3837106b2120c46c8433108e0c6c175868706ea2e9a052c1130eb60c1409f835901ee028c052838308e2179406684da850b233c08988c308fa0c14238813917a9085e1c482170439096611882a904b1085e00a8603071200043c288ef0b82233c21f8487112e11f446188d90b8620ac00a82df050a085c1b8835906eb044c183852706e7136c23a4371871200043c2844311dd0a161c480150c0223ac21980010f0a170c41585c1119e044c16f88e1072a09bc1ba82850dda142c51780710f990a1631a892707a6115402180b9026d09be1c4800108861e1210bc5c310561704467811308860d5c1b983710bb60c1c44085130a2a08cc11883ad0826085c13782848887170c41585c1155a233a21fc389002a00043c288ef0b8620ac2e088cf02260c141ac84db08e10e9e0dd81ab00cd0e2600a800107120e9c5de8acd072d0e9e0008969074e1754244877f12ee1de42428773072a12043be89df149e14fc3b18aa50f062bc423786ed0eca249c1998451095617b4215c58d11e50ede5ee88ec874f0004028892312d2277c2ea8a4f0a8a126c17381cd0b8222e4464888d0f860e540f7850b0dda249c57f84550f3e02e451c8402871317f400a42e791b6170446342cb884e1ea2106c20d03f61bf2163c0b50c310b16003800f00221ad2132c30f061a051c0a481450c26099214cc0570596287437e428d846614c213fc22b140909de04481c88263259c1b6405580aa050200ac0150262086647781ed8b8620aa098c26703c6000403a848915ea099c1108131121a099c110813103c6170c3d88c070b8614e429f8545104a20a440c81ef043207b440f4267967216fc2e188268443218c2e188128263078c000807502621f3c11088db091214e429f854511c623b444c81ef057209dc3d58a09118a2bc4377868b04cd0886098822084cf28ec4244221800201d40f1848905761742098c5c30f6204c42e1882303c614e429f8545104a20a440c81ef057209dc13381ed95e21bbc3508a7b009504c60f685c30f62000403a81e3091217442fc81e30b86208c41482b9044220940f789a7103210cc13b8267072a2bc437689830c6a1bec1e681311109099e40f874304cd09de191819b04fd08862e1882903c6208c52d881908660a320f6c5c30f62087c11085390a7e209441481ef057207b41204221800201d40f184890ba217e410f85c30f6220a415c82210b86208c414821f04ee206421987b1051b0b1402542778f6220a415c81e3068e088641281ef0e3e07b633588ff1476012a0f1c9c50b862c1203ac7870b861da200ac001002a01d447787850b7e17044738aa7119d06ce1e2868480f72e541cb4075800201d403d8489022611cc0d0c5d702a3151c2ae83c480f700045ca8bbc80eb0e5c2a3823100a22bd44d48530802b005443087cd00ea00043c288ef0b82233c24181130b7e239c16f8c9d00f6238451782e50d0e24440a888c315e22c3a0a8c8ef0b820864467407b80021e142e088cf090616fc473875b0a0201ec1d3813911d60f242ff857d122a14dc5978031076612fc22185b509fe13dc2d7829914a501ee00087850b82233c2418c9d0272230c0a881e70fda18bc34c88ff05ce02e406987a90366130419e816900f622020a8c3b705c904e625d80c38752117203ac01511b223bc2e088cf10c21f34000878505be01d400a88ef0b82233c43087cd00021e1416f860b193a04e44bd847d112e230c06188e1145e28ca061c8ef0b82233c2df88e70afa245429b80c30a2a14c401882330dfa08a462e8c4c827300043c28c9d11de170446781130b7e239c3e682df147a11cc06188e1145e28c411040c380021e1464e88ef0b82233c08985bf11ce15f448a85370a2a077c01882e512060c14183869b068208cc29483650dfa0a9409c88330b6101d60618c9d00ea238451782e50d0e244414680010f0a170446781130b7e239c4f788970a160e3c1ca88c308ba118c20080b9108e066c13b40758b7e239c2be89150a6e145403a81df05ca240c34d81a10f52066c1fb88468187030c3e64131877614ba061c8eb057223bc46c85c1119e00043c2875910fe22c464e813112f611f444b88c30866030a098cc9d11d60ae447788d90b82233c2df88e700021e143ac887f116228f444b843302a2230c061c1310c6222142f785f10b262adc34c869f11fe1b7c17282e709ca07b40f180c316c5054644b8433193a00043c285c1119e044c2268471108e13341a48a7b0d2e1a6434f868d11fe1b7c187856b05ce12ac200815109d10b1615c8a7b0d321a7447f863114760b1c2d4428d92f611f444b8af1118508864678a3d112e142c1c783951186177422e41a1867a211c39487ec832310fc4204015802a00042fd8627142a126c028cba30f0d00fe4f18862802b014400a85d30baa00fc24483970a7e25a424e8923096e1f3c47188c5113207bc5194051802a175401f848917c610aa01fc0150ba600043b68bbd142614fc0008bbd002a1e1c2e0877b16be1dcc3b6877d0ec61e0c15c803f154a0b9434389030c621a6c253403f80021e1c2e0877b177a00544bc847b0441005600085f9007e00545de83970912044c2eb84730ac20f6c09f818b00a206442df88630f9e23b416288e283230b7c3e4885d11ca2eb415c827e80a3) (ReplayFast.packedGroup 6 0x189c3a582750d3630e41b58365032a0c4c1ad404b8bf60c541228829077e0c4c0258319062e1e3c3e984c10bda16345f043bf8572013c08f85fb089a0efc3c784c10676011c2f6818b17c2245c2c681eb0fa50c562fd880b14fa1764189804b062a13122ecc04f023e11341df878d0982011c0c5891703d61f442f98b6a848b013c08f85fb0c4e30e42ec831305ea0bcc05c8b5503be087c122866b12162b9a2ecc04f06ca1d5c3f585d90f4e031c5ab893715cd1d5e1ca804f055e29b21b2c2b903a20d923a1c74312f10c5618a84c116d51d362e3882483a31d2c34d403783a200da3a5c55f166a2f623a1cc85088911c63d68337142e11c417943bf96ae29ac4a3435b987a0bd2010c303060e312c05883bf01460cec1ad80f9052e00841294229950208a215fc2bf17251cb64d084708e4f28843574721841e07f437e406b919e01ac4464655867227f432a471f8a8e2bd464289428d6307ac2bb8b888c6f0efc3e644cb8f12082435d42bb84160aea238c471040607e410486aa88e31eb410781fd0d61105e179830505ea0c0c01680b103b21c12065cb650f5100d601a8636808b032c0224117822e11c2205c4cb053b2acc20b840b053a076a38ec9bd185a2d4a389cc7706d51b4e3d087e5067618ae4fe862a8d9f08240fc801283030bdc10481f9077e08a408b8ab1016e0a7c0c044e18da613822b3c8290ace1b3a374c0df0dd11bd62af8c6e8dd303bc00946d385ea26f417989e9005a2d3a367c78f105229842fc85ec8d83285c05187cc8d53109c59146a3942e028a299c2af0e490b5e0588bb5156105de179877d0e7a037c0bb8c0b03b207f43c1877f12e61d944bf82d70aee1dcc5c4853283972ac407c41778bf223cc26481678b0617b2014c02906e2059c0b4844902ee072a299cba10f0112c6299885e808b01140944431896210c427642e991fe0ba221fc3370d46268421f46a381ca2fea2c5c4950b151a4e2f584608d230854178468f81da2892344c0db01d21aca343c26d11c51a0e06d82f6820726f4081868193421c1233ec17d09b50eb617b820b075913960a784e485c3125450441a183420b82337c57708661e5a336c8030cea1fea32cc9bd0cab12b417a4653856a0da6589896706d1149629282f08c970bcc5f945f7884a108c2fb46478aee0ad44dc8b448c870544239463383360c941b3462f8f1e0cec179462b8f421d4450b84e389c60bc2310c22b05e1187e208858e8c3b03b430cc5d512a620da2e8c9fd0ba2262219fc0e9067d168e2f9880b0bf2168c5bb460f8a8a26ca306c8090e7e202a2f9c33b067a1f42150cc57054117c64d8803107d117be10082150df9174610786c289d3083c34a4347878214ec1a3829109d116c615c89cd08bd16b6157832506c916ae10786f48b4f0ea4232402b80560ed2150c5390541168e2648b7485430a84298800503b21dc2231c7e7072a1f6a1edc317108d0aee10a82010d6108ae436803108c507fe15d81cc827b0f6c1e2405983fe21a201ec0590b4600f202cc06300b203b417b820b10d900f6076813d05ee31f401e81f90716118a113c22b044d168e06d810b0279164e2e288568b1703b45fc8460894f23340f784a68b0317043f14575822602842398bb701b603a41c6456f822602845db84ac8ad716442fb44e586321392050c113027a04ec05080bc88ab134439343f788aa0fda2aac4a7108d14ce606891a8a5f256c36c427782f609dc1ad431586320c543c6452d83f20824382452783f20824379452583f2082436a452181d20bda27fcc0d158d13f61ca8c2f0a1513be26483c284d717e456341dd84d60772274c57d0a9a1452272c16f0fe5138e10787048047008c17b44d98966034c22944cf83de142a262ca110fe60c5c3e844b7872a242c22843b3922a15f41d98031165d01a61838305046a08cc25682f706b6008e043817b026e008c03444ad81b603a437e44a9846226a458344a794f611564cb8a3a888b14e41a24443822e02dc51b8c4c887f07f410786b2877f07e410486fc875b0bdc104886c8067045c01980b687131b2c217866e86eb08c40fc8226814726f417a80a305e50dc6011803107cd0b5e60589fd0efe2cac3b242a9833e00043d7880b14fa2f7c2f88b48850b23142e088b884eb00341df426f8b82223212cc7ab0b821e7a10ec0150676285c17a80ef0d66085e2e086d4819b06bc47740159786000600a85b70b7623440008787019a11f446286a3002903360668a3f0029033600a85b7057500561c480150439029611882a8814700b437e4015842e00041c487850eb6005447785c30b8220ac4678113108e03340ac80a50fda238418d81f304b211f424388c3112e0e5413780f70146282c175425983e6005400083890f0a170c41585c1119e211c18d8113019a1d6c182813f02760d0407b804300be02e43e6830705d6087c34086870d1a1ba44888507061a09d412140cd8eb606ec07b8304814b00541c480010f0a23bc2e085c310560a1422688cf042e02942438259019a23aa12cc75b0afa245429b8b2f00620ecc0bf8445047b0b5c2da40cd802a0e240008785042e23bc2e1882b0b82233c14281130eb60dc407b80a3019a1f3429e805f04b1028e05c80d3026e1ea4051823c819b0e24000878511de17044678015042e170c41580a5090e))) (q (q (ReplayFast.packedGroup 6 0x5de000880c806300c41c5404b807a05dc0258001032103ae0f7855480ab03ac02a41918b7e170c00a880903221fc2025c001007a012c400418f891200520bbc03d027b00043b3411b86721c8417c40ad83d615dc49285ac80d3160c479403d807a07b403480ad092a00f430e81e2817f15dc0f586990d361a744df8b350c62143412483cb0b5102b616f804b007a01ae2e1881e80d300f416f804b0ef21e1405f8769069601ac3c08b430f060ae405687350bae28543bf85450efa1dcc2198a270ec2066c1b5869d0c6216a42bb8765067227f40348620815b01ac3c08b430f061da41a5848d08f612443be877b0ee6134c2d8819b12321d82035c51f087500f616f804b00d604f405688c30f9a046c01e40ad815a04f603582df00961de43c280bf8ec630ac0d08ba280d70b7c025806b017e230c2df88e7023615bc066411b88fa033205fc06b015b0b7c02585bf0b1622fc216828480d70b7c02587790f0a30e4615877d0b7e1e045a1878305722e8c23d8a2717421cd43b087730efe066c219806b00d21862035c9fd0eca1d3c2bb8bd280d303d407186fe80bb03a410a82f680970d7c2df85c3009620343c280cd11ce20ac089856f090e01c4034404b8b8617042df8027009601745a18bbd072e12242eb8557036501763c188cd085a2392025c0751056099c0f1882909121cfa013c0010b6e0174013813d101a16fc2e085c3002a20243f8804b0e3e08c433685471722201455884330b22067c0e182a5056a095462187d103ee1bc2025c027101a16fc4048015027a1684025880505522e843fd404b804e1ebc40685bf101200542e1813d0b4217ec603874300962bca02ec027069200043f940278b6e009a022c58d110100de3d4833b0d81009e01b81ed004e04f42e085c304ce078c3d88547186a30846038195103201ac4114037806e009c3e6805d008a1ea2010c0210301017619d86a2808b04f401b80270f9a27a43f682b5032a031c19285bf1542239a01bc027027a16fc2e08c39006e011402e814f0676285c27082f305ea0aec0ef80ad17422c9c3e287c70c8e1eea056c7c9137a2bb202ecbe700ba2e845ca87bb0f8a1e24035c433135e1b2202ecbe70f9223543d289e90cea12cc3f48893064a194a022c07b0f8500de2fd82810ba61f0c2a38396804f16dc013813d057208ec02e85bf0b86099c0f188150e62206c4158823033e01ac5ef893b10321a6434d869d0d3e15141a384850782242c4df855f166a18c436f8825008a10c422a82930cfe199401b85050a1607941ea4037871e0fa41f18043085e18e401b406b804e191202ec027027a08ec16f85a10b7e170c13381e31056301c2a2853900962062013c2b9027a16841af806b0b7e16dc06688e7017e009c46c860b17be24ec44b86990782242c4df86c90f520cf43f687d9031e2382013c0bf00d616dc43f875b0eb216fc47380cd0b820bec09e82b9023e1134423802709821c2c0c5805d06d60a2c11a86970d321a6c34689bf0abe2cd408d87ed062e1f6418685f504c2013c0568ac082371d6c02e823506760c2c27984f1022e1c8417c81dd16c9009e2db813d00d603342df88e7017e211c11d811f089a1ea458a8319048a1a5c34c88970d1a26fc1e0847f16220c3412e817711c21f643f6833906161c8417c80f9005e009c08d82870bce011a08dc4f5023505de2f782c6817f16dc65040ad817e199401b406b85f604f415c85cb0b7e17044238349044e01ac1408ba102ee223c0cf893b0d2e1a6434f868d12161b7c36484550f32087419d831705ea0c3c05c80ad0e2508763cc865b0fb6285c17989fd09d105de03582810b9604f4423834902ee09145ef83170da501ae09e85bf0b9617044238349044e047c13a821d04b22c541228699177201aa113c2b9072e0a0446a8bdf1276224c34c8bc7121626fc46e86c90fb21e943f4865b142e17420bbc13d009e0d9209ec0010b7e170c2db8177027a20343f88809085a005209ec1770b6e170c09e826703c620ac2448a1515ea1cd45d088230f62209440c82b90c8a211c59587570fa61e3c317865b13fa285c2d5413d82ee16dc2e085bf000204f406688e70ade145c3a58aad090625ec0c282b5068223641b48896827b05dc2db85c10b7e211c1a48227057204f20bbc5b70b861da45de87850ede170c3b480010ece16dc3c2805105021df435881770cb1089e09e82b5044e1fa425487ac827b211c60b835f14461cb4354811309122ab42eb84730aea09dc09e46a99196231c3ab8b4d0d511dbe5ca876282ef0d7c15c88470eae1d8419d82f305ea077c0bb475786320da6259819b06d112a62548af4827b04f409f472d84b210b43d2406b80d60b9a358cc390f091aa646789b3111919665de80510f0a2e843b9462b8f9a1e1432c880c8a2f1ea4511880c830b053c18983190e9e145c0c2422786721cb44c441fb83f6089a272c2b30d610ade30082b6830b0d7c2724023830a008a270c65b09c1068623d81a0857f17fc15f433d867a1aa230dc3390c55165e196861a837706ec2cb43fb89760fea209c32f1379010664280408057104c015474b8fda1954406451793fa26244d085168be716fc46e45d98b7e1fa21dfc49714290d6e2df87a4862b2b442f6424596ae29ac0b0404b809e047c2fd804b11be201c41288dd0572) (ReplayFast.packedGroup 6 0x1f02019c3bf004300640bb8019006602fc05180330272006401e811f06be0082019c019017e026446c803d033e04e4233889711621f3401980b7108e0d2406a8b1506321a6c01a855f0fda05cc56040d5889a035205bc0330032238405b89190f5102de01e8019013202fc46c819f0f9a225c02781170fda211c1a4831902c21b7434b869b01fe1a342af8ac101720be43908951016d045e1ed825c8067006405f80990272225c01e811f1186128c01388eb0b7e170c473882b006623842be891507662cbc20785ef022e19f402340338f9a013c46c819f072a241c2ad865f158202e417c803303be1c8412482af0fd902fe01e8019112e026446c819f0272119c458835f06262fa419c833b108e1fb43d481230c661a6c2af8035017e1f3201ac6330d2e1a340c0869b0abe1a7c0cf804f055e2b0421a89410176170c01a4181828a2a1201ac7230069048e00c833b0f52211c09c8897007a047c1af88c3004209143e640bf83da060405c80f501c6048c37e80ff1395026609c801903860afc4758027118612ec23b80c30032070c15f88eb004e230c09c847709761d6c12c809913fa1fb204cc0190272070c15f88eb004e230c23b87910f52211c1a4803d162a225c47082b5017e0262010c5bf0b86239c41582310041070e00c8139038607d40e1801906761ea44238897007a009c12288eb0a9e1f320fac8c3097611dc06141c380320cec3d4884717d204e43ad803d023e0d7c4708b150d2e1c640e184bb08ee2ad412c845d07fa10241c7841103ea23ac2ff84b913ee13dc05384cd0ad616ca0fac1cf00320cec3d4884717d200f458a869d0c621a644df86970d1a0ce43f68313112e22c43ac887f0aee0ad42d4850d086e07d413241c3807a2c5434c890b0032238444b88c303430e5460e41398032033206ac7a9080203cc2d3409981461f3200cc0190132035414081a081ab03540008bbe81ab026400c8c2b0342006404c82bb00322c6c5ee80190132328401e884704de30ac0f18c5713d22c946398581062e15dc15a85bf188e235204cc01906be2c6c06a85bf117e026403540d586be009c14585bf11ca02665c88afd188201c200cc01901aa02640e881390f81026606a8019013204e609c847b069504e623d81388133035400c803d013209ac0c881c30506009c15488d6838717ec2408743045a058e013827681330354135803d003203541408ca10132211c0b188c111760ae42198227033e070c1dd8595088a22fa0b1c027048a1e9c19d82f518161ba206ac0d502c6091e00087ae82c7035401e8ca100320a040e887c1108e058c2fc897682c711ec513878906321eec3e2819f0f9610cc58a81630d361a7c266863b0dbe11b458983bb095620c41e641d1804e1f2c2df8b430f91035600c80d50bf225dc0e8830b01aa168401e81910526067c4238247050700044004247848a0a0c123429391a622ec619880483a30c2c06a801903a211ec39f834683a30c2c06a8ca1007a211c14d804f0bf2074445e88bb033e0a4c19187e113f60344264879d0e821a6c2af892b15a90c8e18b836285270c4c19c825d0fc1074602785a1048a16fc2e18293033e07442b3833b0f1d07465a187a503a20cec4fe8aed05e90a6e2df8b43112507465a183d103a10a4e5a188d484ef00042df860c832300043fd40d5807a0064650830b108e03540d9829b04ee1fec448888f03de064213bc47b0572013c1498a0701721934402836511a5035606a8277112a11ec51387991122317c4bb85dd08ba09641c789fd015a1f6a13bc47b144e2f9c027832311ae1e9c18c87410dba1a6c07f861104ed0c8e23d8a270646089c1dd8bec86470ae40278be706d629d40ef88d3017e2e9206ac09901aa230412287a706760e4a149cbe705720dac34f86df0646089c22f83bb05250c8e40287a106460cf214dc09901aa0a6a1c9c09901aa237c46b88c1033e0e5417a89070172156c56040d5809e009c15c88bd0e8e21ac45d893b033e10cc5ad869d14ea16c40e183930a0618c426a84d108720352185c28100310a6e14d880a8133222c01388948033328401e809902520054135826f06160064025430b983230ac0254099994200f442380990029091e123831706150d960f78a4b04c307bc51d42478b461e320d9c80b11ae2a8c0c8c19f07ed055e46484a710050266137819106ca02640948919009e2f9c2e085f90f3e0c641e589fb0986100a04cc099025317043e1409986ca064400cc919009e2f9c1ea8a7506d6098434b869b0d3e1c642af8b350dbe17dc0948b7f048e00640d98287160a21dc08384370132231c3cf815709d90f5615c8bdc83a307441b543d1855e1fa21e5c8c906c61f8a1b2cc2b0323047c0c8849f00961cfc1cb4363855e0d8c39241918322012a1a5c735068f0f145f6433d8572013c5f3836d122e1a6c0f787170abe234c0628ad486171ebc403804f04b90b1e07a80e30df9028e4ae80a284bb07ac12e402b8056119215dc5530bae082c17b845b0a310a4e2668baa8517009c143c5c3105107960f2846084ef013c2af863b15aa25c41e742618dea049a12ec2af122d09660b58bfc844f0ae438a8a4d127508762758bf507a1079622e816b01c20e2a0eec0f501c6004a0d9c5c110dd06463028b610c4e0e5a025c285004e0eda01ec03d0096)) (q (ReplayFast.packedGroup 6 0x174c2ea824104ae053c07c80b1060e09345e74257848a175412085d305ea0bcc3aa87a515da095c50b87b71816076407b8973036a12140a1856080a7091417982f5005a172c4ae80ed0d8607644b9897711d2008402942458b960cbc113c22710b9090617982f5134200b409686c3137a2f3a116c0e71679089e01088e8844707e449841e9800a21820f0c1e103d22412086c10d08e508860398b9283eb0c3c1868145028e18520f6c607167e22fc2df88c483af0ee45cf419d81c60eb2095c12b01622e6a0b9c3a5073a0f820b5c0010b76200a082c57b04fa1014286402f8bda119438d80070769001660684b1005e1754427885f02e6152c42d810502d625dc2408859109e21541ca803f0eda001417b82f503be142c37686c5124e313a0b5c16b069d041642f81730a96216c0b5885d020a164a0b9c9e710bd05ae59f885e820b25dc42a87b50fea30cc566876c81d715340ce40d5937e2bc2020c6db12910016002884f005f217c2ab802e800b0014020885a800b041405c81d710aa0e540028ae70d9a244406a87f50962133c3da40d5981a217c01f80ea800b075c42a839502d614040828859000a02e4606885f159a1db40b885d3123614fc3da80d505b203e447a81390a161bb4362892702e5075e606897710ae303442f85d30a7e2fda0b9cadb095605ca0b5c813181a217c2e38b3f10b90416606885f0c4e215c5b08bf6808313fc42f402f981a174a002c1ed10b200bc01681d7000a1fd4606885f157e246c082876d0f6a213c619816b10a90016016802f03ae07b442c8005181a217c01f80f510aa0104313891b168602b2020c85f007e04144278041017230340fa88570902113a0fac03f0eda204c1ca810716d2013c3da85c7149e21720f6c02f005a02e426f81d702e203d4077879310aa00fc2808c0d10be0bcc075891b0baa0ce409c87f883af217c42d8a1f0a96147201fc1d7007e088424480a083af036c07486f310c616fc01f822110ba08cc52f41d183e60c6c17241c783360c941b641c38e8a0d842c384650202146a056c0ad16a9064e010809711890636244876a82eb0ab42f64101820205c600087f4820320bc0ef80ed02e203cc3c9802d01c61bcc0e7820103fa0bbc0ec87d703261ed44bf885b0aee1db4226810110c2141c37789830cbe1bec15885a5109e16445cb89dd10b9040618f85770f6a1db439c8851109616e439781c30df619ec2d4806d04f209f412f806f0b9a16942b487070dce0ffc1c3839b028e1a9433986b9010a166426b8353031a04040ba41c393061f620d9c47b08b9064e1b0817310c630340c0c5b710c105ce0c985ec82e3038c293416d93a62b9a03dc2b300f505ae24684bb08b9058e01087ed0bfa1f5a08bc19b0966045c5894157892a1bdc436413990b61f5c0f587b481330abc04c412382da05c208ec47b136a21043b5815105b9046e1ca8b68822f12dc36c40eb8ba617542ab849e819b11d41ec83c4806f00dc40640b783e60692056c0b70471025e01380a880f707ac120406983c2088c0eb404b882e208a01ec71d0f8900a603485ec804f16dc010402583b22d52010c033004a008401380730555009e0128033004211e40d74025804200cc461802711d6025c01981ed006605dc02580331186009c4758021007a047c1af80250f520cec15f85bf019a239c2a08b1107820a342138b650051009602580331186009c4758021007a0654063807b11b212cc012838908a501ee01080331186009c475804b088e00962df80cd004a239a025c0331186009c4758021007a047c1af807b062632744068ca1057e12842df88e70a820f04146804b015a1ea2025c313057e23640cf83250d92012c3f686d1099a16143508c4d06d61bf408d8721054a322a03dc03302ee00cc461802711d6008401e811f06be328403d87a906760afc25085bf11ce15041e0828d015b109c5b2844300530be401486fc80f700cc010803d032a0d9c34c890b00f61b2446c407b88fe0332025c0c70ced00961e08b110a820a341f183eb0dfa0e8401240338066012c33a80208097078c03d8032806b285c4b94033823a00845d08273009604740108033158617741094033807a00cc010811d022e328401a80eb108e06cc15c893b0d3223fc2df8bc104c2237201ac0350096047465080210922045c2ea82f512ba03d409181dd015a1ad2091c5dd14ee0042056ca270b7e1e9436189fd0fd202b42ee8830823b04a40258021087a0d542a2811d07462ea208ec5c10042012c112811d02ae211a075c8d7100a03ac469411d8042012c2488035007a047c0f182f305ea175c5aa80b714e5045e2fc8a2a8097008402584850baa17e45d0822d004e2f6a06ac00d05ad012e01e8035002a078c08f82f305ea2d5405b81d904722d0c02540bf82d611741ce83ec816f2d54046829f023a0c1201ac021006a02dc2ae85df16b902de0108035090a00cc05b816305062fb44bb88410bd60f5c22e40b7908e0d241af8033007a047c19d81c70672008401a84850bae17542a885570a8a17ac023845d071e09cc2ec85f306b602b45ed4035804200d42ae89b513ce12440254035804200d424885d70a8a10f204cc2b50f9500d601a801500660b9c01e811f06260d7c19d8c39038e24a42e0870b0d3222e43cf84ab1216031c229403583a2) (ReplayFast.packedGroup 6 0x1752041c4dd02fa089a03fc07f1169020615c872e80ff16dc03f80010ffa00844db885080ff01fc198888700021ff42118421083e077c2db88b10042214419785fd06d6175402987bd115a0204041889b12461dd40278667043a0a940c5838281071094210841f16560e5464187dd079a15b44c786af095612da040c4050b82227a03fc3f300fe020c1f783f101020fd4013885108b616dc458445b8bfa09f2198c8b50662009c4284331866222c422ac2e713bd07d618f81f4845b06c411640b78aee02da228c5bf1529113e26f84a0838b137c0e241c989be0722223c4df093d111626f860a8887137c26d403d89f600f221ec4f9007906f60de803c8383070401e41ad835a00f20dfc1bf007910ee23b803c8873126401e4437897e00f221ac4bd007910c6260803c885f123c01e4427893600f220bc5ff0079102e304803c880b120401e4401891a00f20dcc1b900790f462fd803c8787180c01e40bf807a122c05f43b986960ac21bcc49700790d9e2df88b4866316dc45a430f8e1222620e1c3a90385029e0a68067014e059214dc32b05e90a561df89a906cd04be1d3822f025e27220ebc401053506ee14a837882eb06ec07b830482cf03dc1d64103821e075a066c10b07a100f6202803d10b2008446d403d880a236400088050bfa0cbc0b384ab019a040c4d084270f8a234c01e83b907f2248c46b888f11760e5422886cd12222d1c217403d880a23642fe8001100a033421388d3065e040c3e28167095600f42ea892304ae127445d840b111e1f940f584fc819b101446c85fd0baa101446c80cd02ea0cc41734175880a277c46c40cd8002201419782f30efa05d4447840511b20004402849f082e00f43d088bb018e059c25581df005a03e405880cd0e6e234a066c5fd0ba60cbc13e80cd0cfa136c113c18906fd05d61fd8167807a0004402840511b20cbc2fe85ed13be255c17985d502ea0f0c28787e502ce234c113877d061e2574248852d111e1f14126c04f05660934392430f805a17f42ea80f9123a02c4187855d04a2127c654867d0199089e0008805065e101446c85fd0bda0bcc4ef850f11a60f0c0b381750fca077c4ab80b90baa125424e88bb04ba223a025c32f05e6255c01685fd123a086c49081d912ee25ca01ec001100a101446c832f0bfa053c01e8a1705e6186c0ef87e509de17b44ef88390ada255c47e83c30a1e1df43a888bb02ce106446981d90862208c0258c4b06ae05341134431856624fc173888f0807309c0d241ab86c62482049c4030356024a205c32f0b0a0b3c205442f8fca27f421744278002201419789a118161c142138690885f109c271416791ae17a40b3442d82e61192050c47d0141109e000880501d21a0220bc00112ae201205fc3fb017d0e0628881cc83eb1d240fa437b86f617ac1c04409863a0b92202c5b711b5100e0a1837d06ae0e9a200c3ad00be03da1ffc0f707010816102815887f312741e342eb863a0baa1fbc39f182505d619981750296263c382858d001d0fb63fa862910090b7616e884102a225dc2e588ed18c2008460242dd88f6172c420897707d21dac0a882dd175604444768021180a136a1f4c47b0c8621021f0c37f052a05e4053806687b703a44d08012844f074c0b241838306089a130c18304c10af60c182bc82e7060c0b94031830600c20f2c18303c902960c180a4874f060c1d3408b8306022a153c183054d08160c1820483a7060c0e941a9830606a20bfc18302fd057e0c1815e8287060c0a141598306056208cc18302310e2e0c1838a87b3060c1fc40f7830603da078c18301e1024e0c1809280cf060c03341f5863e07d21ebc3270c590f560628c0284cb060c1fc8265110216dc35942658b9609921b9c6850226120c1b942578a3e095a006c51f0019014e59f805287a3147c5e743cb8c1e014a056c51f0159033628f80cc878f27cc02943c595ea014a1e0cc6700a50a46148805285430a8402943bf888a014a1dccb4300a50ed65db8052876715bc029437586ea014a052c0a500a509d613a80528663147c19843ad95fa014a194c51f0651099e28f8266872f147c1cb428d851a014a038c07100a503260648052811f023c02943998732014a1d2ca2900a50e8e356805284b7096c0294393972a014a1a2c34500a50e265d0805286d7293c02943678e6a014a0bfc17f00a50d9654f805286c7147c2bf435b93de014a1aac97900a508d611a8052869f14a402942338466014a1a5c3c100a50d262cd8052846308c402943478a3e158219ec53900a50c8e2a18052863314f4029430f8a8e014a185c54900a50b9e2a2805285af14ec02942bf8a82014a11cc51f04710aee29a8052856314c402942ad8a56014a155c51f078d0aa628f83c4853723ec02942938a6e014a145c53f00a50a0628f856284fb25a402941838ebe170c0c14277925a244c57d4273809e295a132c0210d65060e6228732816702cc0c1426180c6044c13089c9074d04c60988b1284c3121c52a405380a6000440440918122248a12ec16d168909661ca8c29189d095e2ea85d3093a158200dc56d003509364ea866a848b03d417842418966167a099c1330ba9014e0298266844f0e0c1bf835901150106365804080a723a40298c22801b00340858bca80a7172c11385fd00a6091417982f5005a)))) (q (q (q (ReplayFast.packedGroup 6 0x2b34142426d918a2a3446182498b7e0daa120c32f14d1070607b81c10305051e0a38149049108561be837f035a022a109c8550403009c46241e783da05e642a8021118901ae51f88c50042215419581e7023205e40d4806a82f303c40bc830500d5079e51f88c5004221541958a7901a201ac03cc37d06ae01e407b41d3866e0af20e5c1ad0382019a0c2c019117905f630385bf00a5040e1ab80f705e60bd42ea81d3038200b40a181cb088d03361bc840518ad026621b841e8123021c0814073818a079a006c07311320624006809100ba080410580cd0d6502465d987ef14461eac0c2805d03120244462889906be1a0c17b86b3025a1d4c0fd83050a9602641a0836911d9003602e85d70ed6152c006817d0d6607d64fe87ee8313109c56985d482fb23b415a8091118a288c3d5832506d20d040be8343105905f6556839682c317e4471889907a205f43d58161118a2c5c07684950d2505f647682e11486231459587ce82c317e447682b50aee2be4569407384fa17e414a4033865a285a00ec39b0d4e090200cc26d00e600742e580330032082c00080dc803300742e5826d006605840398019056e0854100821103ea06243da82630bfa255c19785d504fa19842f682a902f9062603982b7040207d4108801d0b9609b4019816103be0624002803f109e16844bf876d009e084c19e83bf0a260eec1c783cf184a1ada0c4c01d052609b20bec32f07b201244d080b1088e11d4221818900b205f41bd41f5803a0584039855103ea144c0078030856f00742e5826d006600043fa829393be16fc19e42738b861f4a0fac01d02c20fda0d8c0270301007600e81b1075e218203fc07f03e9078603f81e0849301fc482424780fe25d2042c07f0109090603f86bc838701fc30b41b1804e09b20a6cb33118501de0bf81b100ee05a404381b5008e059406c814c835716dc440418f8b6e20320b7c35906e5050e0ec8238812b0f041188ab118ad00761d7817704da16dc00e404987860cc200ec18f028605bc19780730422080410581df04da211c2f787cd0fda26843c2804f012a20ac00e827304920a4c15988ea803b0cbc4d08785108e0d4417a807f0ce229bc334868d0cd61d6443f80b90196012400e409580fe1f344d08785009e1d6443f82f501620d8c0658305060e0a4c1a080f7043e23ac04a82b3048619a4335868d003b00740fa418f82de0cbc039820b075e17bc44b82d70b8e063c415414382de0cbc0398201042a082c00c88c30dc2050c44582d70b8e207c0c7c36305e9050e039820b00321f04197821504021b844d0877904221f84068816103be09b414088c10c020a4c629814300d505be197807304220804105816103be00641368513056e00c400789a1081e0e7c023818b05ea02e40b785b70f9a1fb4475878505662c220b7c5b7112d058613680730a1e15f42c3800f000e00441c685bf068904062ea82df031d01ce000807281c3034c219852f048101ce13683af004201cc06e898110c21d142a98a8a81bb25f456b880c81872b345df40b58b861fc2039c26d075e008403989b710c20bcc10985df04f901ce13683af004200644be880117e62dd43fa880d0f5e314c28d85150a96154419e85d50f1a0e3c207880b0ff6263c2ca87d1056601cc5df80af09121d9a039c42707da1d9c401804f018e0ef439383ce80b3023439540198752006428d85e30002192a00cc3f50752109403984c308ca00640808177048e02d428780730986070c2f683a9084a119408080b90842038400083c300b20f6463480dd0f1a1d9c60485cc80b30ea421280730986119408083f501c2000405a850f038617b4300880b089a06ac3f983c30186077c21083c904da01640ec87d105661cbc3b3847d025a315c40183b50576134c3f8859106a20d32080c20101c60f62070c07309860ea423281010b9a1c4434586a10172077c0b082ed147613140b780e10a11058603984c307521194212826d0fe61ca43e8805907b231a406e878d02c21d9a0e1c019075201cc261846504da0bbc2db8176803301cc26180c3016a143c21083c9075209b42e580190b9e06cc0e185ed00020cbc5df40738752109405a850f03be10841fa826d001e004413180270de600045ba8211065e256459688f3084617b42ac83fb08c201cc4ab84590ba911862e687110ab624ac56544238bfa1804440873b05030acc39740b588420fd41d485010a2614641408587143616242f085db03be098c59682b308ca03b42e988f30e5e02d2210c3f50752108428985190502161c2be84250402003c1c68213068910861d484210a36109421184610d2a003c261846501c60642230c42108460ea428d820103211096016800709861192211c21305ad108613685870bc2003c008800701861a5423c8216883f009c3a243f587520fd42898519041600045f943f58632154c22843d780022dd20f3c2b303ce2a1c1eb43af8b6e09b2140c5130a32161c2c48011075d084e2df826c835709b45ba88010986030c2f685cf0c020a041098bbe828706ac17a40938126050a06ac7e708c61f6c027843301aa1abc1e943f181be03bc1f8809713fa1bca1f9c0270f0d0fc604b87d687df082c341422b81da125411582f6879b0b9c2eb4367880a1752198c4370bd901fe1b3807e844f109c2ea421d8786) (ReplayFast.packedGroup 6 0x20e3f687eb01ae08ec02f80010fa21fb400c8077023e012c133405f80021f4419780190fce018402b807701061eb402f87db012a02e407987e105e6077c06a8af10dda249c56d84ab0629025600089570fa1020e0a7832f082630b45a7405f80c21fb457587e30b821fba02bc7ed012a10043f0840500be0114205809b009a1f6c02b87ad00ee047c00c85e30bc21f9c5968c33081a1f4417a82f3010600b448e803d037203e202fc7ed008a025420087e106f2102c03b80a900321f9c2318b2d0092314c189832f0f161f44062805f05a2280a04dc7ed012a10045f587e0812b011410e87ec811b08ec23383c90b8e0d5420082a0811710042ea407780c202343f080a904e602543f6808d0fc21d9404585d50ba62b344d4849d0fc61f6c04d828b04fa1fac23184330fde008426987d7040e12ac259878b066a096c03b858e81372b3419440958fde1d943f68427004221ea046c76500c2248c3f6408b8fde16fc02b806182c61fba02fc62513be17543f5855d0fb61604202897701c21f8202bc36b0fd901361bc83c6808b1fbc01087d6806f114402687cd008a00dc44b404584620c2c1d6835901ee022c03040378f9a0f2402288e1006e05dc19780a2808b08c41d68319012a03dc1068b98806f017c3c288c30f9a023402287ed108e015c04d80c7006d026e406816d04822d1202bc8c303e60c6c0a68a01016d01160b382c90462015c0508ab10dfa0a640fb809b008a0ccc14440a1846202242d080c8811b1f344758323046205dc0388c4b02be095431b80b112ae013202fc7cd00be013606c886080470034477802306be16ec05088d0801b1f3c011800d11c60134462808d113202ac2e985d5159a109c46880ed03be03ec17a810f11da0e5c145410f8c8e045c32d40fb825a15e434440ed8d06148417b86b3025a04da055c00d11c6047444c408d80460d7c04680a1955a188c52f408d872e0f2a026c00d12c603b424a822b011a05041ef804c811b003449180ed01422344471835f011a2b4c51181c8811b06f42e283cb01562262011c12f004223bc00688e31896021c08780bd060a023407d80910046122434488d1026f17141da40fb843e1f3c24e83cb136604fc11c8557008623b415c81f50fb207ac07d400d93320032097c027021e0c1408785b90b760ed446886890746008a089c021101d042e0a48145048d036601088ee814b006442d40638b7e203a02fc0d900c6017c0c880d900c6017c09781751309018e09780a500c609842ae86f71332127415585f081b308ec09780d90c6e05da06cc05f112e018c09781df02ea262c085880d118627241d381a3026e02e406c87a909b21b4434582eb108d017e09780a507920aa40c181131392017c1d3813f026e1224016816f045106362e088e283070e5c052405f825e092c02f80f7060104be052819d038206340978183027e029424484508307060c09781ad00be093c1ff41a380c610e409f419d8b8a02920c6c183045e06b40c64183835a04bc0c1819d01160dbc184418d821e0bfc0d18066825f063409741ad835a0d7c49e85bf014907062df88d0835b16e4052c23114be05fc04480a503ae03262ce80c8833b094c097805f07fd066e21783fb1265063616183a683130064403415781c603d41ec41558786060c0e081ad01160df2093c5970f1d047608e8ad2824710040ff411d81561f3c00581098002203a055c5f911da112c2e580010212064c407811d0fde055c15c8433089a2c5c3c3804f015616a409186b70dc61c541e98b1309d60e3c28184ab03662ba423488d08247156c32f8ad5163e2fc2055c04f057210cc38186fb0e021a842ad865f0c761b7c49d836d15aa049c0f8871509d6048c17e815508d202aa08ecb2b0cde07ac4628703162e197c5f887868213000440785f911da112c1e48501067217ac3f78b2b118a04740b0878681af181c02940ab81560424320863f01ad055e2e5818d03121e1c0c981950f5610d40ab4189831206360cf819b0f0e10fc3d54157880227940f2411d80161f3c157804f033e055c3d580f3106e234408e83171091047600587cf06da250434d80ff020e2cd408e4157833e002c3e782af009e0c940e389410d3603fc2af8b3515aa02e441b88d1020e047611f882c80bb000440780a912322312005c11d031a0d7c04b88c50016238c51280f501c607ec132400b841611440c68097118a002c17b8c3f04161bdc0ce847b072d002e08e89e90fde01743c3818d012e23140ab831301ea038c132824d16361bdc0058a8111da22644bb8341056a15dc6238ad2849b1144105c18d023a0d7c1c98375046223bc1d5818d023a31ec1328ab1166d0636431818d0e19047602e80a9118a20b42e488d1023a10a20c6c32f02af25744de8c3f048a1aca02ec70d00ba03b464c8209031a055c477418d993230fc0768a7f0142042c46885c500e1017602e855311de16e418c405d87de082c347818d00ba1acc3a9806304fd06360f1818d085105d606d810b02e9080614181e7803200d601a806b951a230a01ac0350b96079a01ac8bd11822a34461826d0f82174c1428779006a0b9c445806b049a1f8201ac26d00d6080442a832f151a230c179891d12ae00b414280f90ba6086c0ec87e111821f0415988bd0aee0d1c575803510e2207a142ca8d1186)) (q (ReplayFast.packedGroup 6 0x105422e401b91da05bc4758027181a006a022c38315260a5c0ce401b82de23ac0a0801b0f4e0a1c1978a1702b22dc417986e90f6e03dc1ab8359036a0e0c04f85e1014d006e226816f11d605041978095029e12cc00c88df0b8620a42e982f305ea077c05c804512422f3402580b103520c1c18280f1017a0a7c04e823905ce225400d8190808b0bd42ea8095025a0f6c12b83b48027004c022407980f2011204dc271013500ae138802a840b2ecc02241d383a6011202cc27100b1080e14d8044809709c402541ff96b201120fec271123904e61388138836f06dc02241fb8e4201120fbc655008907d64f48044835306a402241ed96fa01120f2cb870089078e452804483b709c44bf414b8296011208cc1190089075e4fc804483a32c8c02241c9931201120e0c98f008906f61608044835b09c42c741a5859201120d1c271043501f6138807c833b09c416d419183b601120c7c58d008906360fe80448313083c0224187840601120c1c337008905de195804480270cac4d0833f16b2004a0bac2350395025604a88eb02df16dc47640958b96050404a87830002202c197841313420f6c0c1409582ee172c0b7809515ae237a04ac0011016172c0bb81750f4e05bc0c3809511f222520c3c00110160cbc2e5817702de0dac0aa85c7105105de0a28177076d06162e488cc83071b3c35f41778cea0b720bac32d142e26f4616801282df23ac04b8c0c82cf109c4ec415998a61cea0a4c4170399034e0f3880080f316341998601059e0a744fc407580ea0146014879b0f0a059c3b1816f1762034c4ec85d301ae116c17387830efe05243b988f300a21de42238b2b02b201142b6833300f20b0416682a680a305bc4bb805082b300a4219816f034a2cac37680450dbe08140ac8761031627aa0b7c5fd01a505b601280ac82d70ce402241678f0e1e6c3c28b1b0f0600a4013876d0bfa27642e98c5b06d615743bf85950ee610cc2e0877b08f61de41f2856d0aee01144798333059201e20b1c2b30a4505260ef8aa5136e1d9a09ec577109900a601483c301a500a60148a3f0f0900a601480d387e61db205bc0b712260742014c14902c600a4022842b131d00a60b1813d08021de41bc877307a200a43c188f301a61d9c197895705e602e40ef825c81a700a43c181f304ba02e4069876118a606e419a8a98827b0f442ea4029882e1e1c013876d02c604f4197802882c710dc479415f842201120a6c9fd0089052600c877e828b07b4460414191da0084002413f91c6008442d4137886e2202098c011000e003c1c6412f85f6078a07dc1eb056610cc07d4117863a26ea089c1511081030e0cf80c281bb00fc3b640c3857204c2031c95d04ca1bca017c4370862291a00ac5cb101e00843fa80151016018c06b40158b96203c01087f5002a102c031827d0226005401788068157056402240158b96203c01080150ece25f40614015901e172c01080150f5e25f412440158b96203c010897d0312044c40780ab0f1a005440085cb00421fd45958045040a02d2055c0151002203c08984330b96008443289a30f5e03744034015802a11ec055411381561fec242801481cf0b3c022402f8b96039c08980ab080220042028803084e1d9c017811715ce1714366836b12221ebc5a38b6d0089045e05c80c70f1a0cd40dc89ce822710dc5ba402f8b9600bc4be40ab8b9602ac073c1130fe902ae1af80aa81070cbc0df808281c3290407387a90f460d7c11d85fd08261b141b580e103ce045c2f687ab13be291c2ca89e905e6157421b804503be1e642bb8c82822f17f41b5811706ce04962e2879e822f15b42fe836b06be1b143d187ab13be1654179855d03be320c3cc410f86660112076c40513b1039e000878c81c3257426582450d7503662168898806313b425284ea805f008408e402b805e00ac01885b7113100c607080d9005e00c4263842d008a02e45ba8a8317c903860188baf0e8a036601780d90061028e26380a281b30e7420e84c708ca03cc0b5402f800200c4015802f0062131c015880d112e03cc3ff8464805f0364248884f066a00ba06cca27015727643fa406b85ce174a015c02b00630114035885517fe07b40f388c1100220ec18d8277030900ae0158335067605c2015c3c901560004017803100320f2407384c7005608b2017c0e1098e17f400c85ed039a00bc079858f082206cc5df403181560004022801901b200c45d780ec81f715dc60f40ed8ece203440387af03d60a02018c4c70062063c40740d98792038406c40318062028a070c4c70c022ddc079802e81b32ebc405402f898e006401740d5831a2322064c037105502ae47e8170814703cc232403181e6088c178803300610286232871b024a0be204dc5ed0c3e1172041c3c306fd01de1f0837c80c311e40304045808a16dc3f7406186960d6c02b846c80bf12441e64057830e110a022c0450fda015c03b80190fce00043e8832f00be1e2c03087ad08260bd404187e1012a28343ed4095865e0962041c95d01ea1aaa030c07700ae017c3c580010fa20cbc00c87e7012a01843ed804f0106026c3f080f505e9026e25980c71891018604a800300ee017c3f680010fa2018408f8c111241025611d805f00021f4419787ed0032018403b811f0baa073417a82f3123a170407c847b0fc5) (ReplayFast.packedGroup 6 0x802018c01512b20372015c1131755008e1908327005601e200bc3d1044d0036059803c8017042400c80a90046218c19788c500162c5c3c3400b80ba23b400587cf002e2264027800d0046218c0e683c30b9a1c44387855b0c6a193c1c78031014601e2018cacb032e02e449a86788047005c44c800d00161f3c47180230f0e017404b88ed118a02042e681df03d61c440b5855b05f202e40798ac1032a01e2011c00d0016008c53f4017802e218c1d58956803b06e403c40178e1a0034249878700ba0d7c2e581cd088a02fa006c00b0f9e23bc029801311da00743c38017007e003401888e30aee021461883ca810b002c3e788ef002600c447181eb003a1e1c00b803f00a623b444c816101e2248c32388c4806323bc00e8787002e00fc005800d00a6171c14a401d8d0e0074477801300161f3c02988ed056607ac01883910baa022c1bc88c51132309c5a3403191de029c00ec8ef017a218c0c9801d00f203cc00c88e3039a131c08e80d8803b02f4431819f00161f3c0c988ef00a623b400982b311061d7419281c70d361a7434f855f166a18c436f801d027e021444c8433018629445658bf1006212d42b8808c810b15444f0401d8566071c34e86310d362cd434c89bf134a195c192809703d615dc33781f1020a143403d816304f201b41cd828f03aa15a43528387003a198c04280bb095e2c0413440bd802e23ba04fc84503de1022038c0b100e101e603c8a410f51027608780ab074e0d5c0de837c80f3014c04e8079013e174c00c834715d6049204fc7ab00f209f43d180bd0f3a174c1738799013a1e2402987a7013e005400982b303d615dc59582270ec2013c487409f8b9600843c980790ba60b9c3cc827d0f4602f43ce83950baa02743c480530f4e30cc3b08acd084e1e7c21984d308de081c255809e817b01e413e87a3013a1e2402987a70b96017c3cc808b12461d843d5802101f61e4c2ac809e80f3172c2fe8078813f07040c78a46813b172c03c809d00a603843d3409d98b6172c03cc79300421eaa01ac019013a00d404b81cd00a6060403c81aa813b05ac0e6808780a616dc110405d810e01743d58195032e0e02043c0870002203c0b580a9118a0bd40ff895d01ea1aca046c0bb03c1021e343805311de021c537870f0b99021e02988ef0002203c0468b3b010d023602988ef0292226405488c50b7216ec03088d0810f002c3e7804f158214cc05c895710c5018e000801480a7018c2d0805302fa001203bc0770609018e2d08053000a181c0e640538b9600840c9822511320d7c135813f023a0732019c0950f95004e07b808d020e05dc0ff808701d2036c0098ae50d29004e04680f7010e04cc031808d03ce03dc05c8053010e036c083817703fe00cc39e80e90d7612cc56686d508a61b2c36d81e50d122654009408780ea00ce0978033010e16fc173408793be041a019c12f011a041c0bb8033010e06a40664087820e05dc0ff8033010e1a540c4809e810f04bc07b80330162027404380bd019b170c40c409d811a041c07b805300c605dc0ff80330236047c0668119038a022404e85e1032100ce083809f01ae018c04681e7072a03dc05c81df0312061c54e8053023e018c04681070baa111c0bb81ff01ee12ac066804703a600cc0d3812b071a110c23a40d780c6023408f810702ee05040a1891b01ae039c0f6837d02061d320a1c063011a079c0a0889100a603dc083817703fe30f425980b911be065c09785d30b7e02641cc414183c6041a097c08d0399046e0198b28820f014c08380dd00c602340f380f707e21e4c0cb84b3000a02e400c885b039a270c0208b72811b03dc05c806300a6172c046812f0326046c2fe814110c605e40028bc902d60bcc5e68793036e057c0c484b3032e04fc37989c30162213c1828307053e050c0a5c38910ae010602084528283204c04b881e825f07d408f808d0bfa0374006c5cb00420034416408d811a046e2fe810701b90236046811b03120722046c063011a04b6096835f17fd04b62e58178811b04b42fe8205011904b60968053012e03dc06f80b90bfa1e4c259844b015a215c2df8388825b025c07b80df00a630340918433134617f43c941238bfa213a08dc11f01ee018c07c818303fe27b42fe83f0820f172c031819281ef05ac17a409996262e2c5604063813205ac0a6806301ea062417840998bfa02642ea84590405026604c816b16f217f40a6895d12ee052c10b40ad832e25245c58c78813f05dc17940998b9600841af8019039a04fc08e830e811b025c42d405387a2014c1b3812e80a70f442ea808d08020de421380991032014c4ab4099811a05dc1e8836705ea06dc056408d87a203c404f405387a20234078809907a2014c07b8177030e08540d28383039626b414f825281ef0f4423880cd086e098a066c1770296070407c818f001d014e202823b015a05dc17981df03c60f440f380b900a6171c4f8882480a70f440bb82f30476033402980f7070606ec5c082ba81ef0f440bb80cd039606f41be829f05460aea056c17703fe0f44056408d87a203c400588630f9e226404585d506ce05dc462842711a207fc3c382f501720234056c1a9015a05d45aa408d809e20b404681070236238a078c5cb0116064a053c1230325027e431809982d602644cd404b8822))) (q (q (ReplayFast.packedGroup 6 0x14c414400d805e036c006807880a31f3447580b300e6225a01ec049005e011c01e8b410359012e00980f70f0900d632d8034800b00144304017802e00044034047805e012a022c1bf008a020a00bc017016a238201dc1a3005a255a00bc05311be009c42d8013065e17f4023801700a20a94159837d07061f1c0bd82f3007625744ab80b113be276447c844302a211d42234051804e216c197805b082601444ae803b0d6a03d435f4051804e216c2fe805b06d6005c3bf8051008e014c46f81e7001623e42ca80af1121016e00b8051004e216c1978013009a009c42d85fd12ee0352028c05102120b12028c05311be004c013885b065e0bcc4ab80df00761f1c15985fd014603943bf81df0172277c385818b023604640338051104a0d5c03b40518b8e0b9c5848890808f009c42d85fd065e004c018804300a2002400e802f13be011c12882f280a3009c42d85fd00260cbc0218031009a0dac0aa874c8087014c1fd8401013500ee10481f90d6900e621d8038806b028c17a401f92060b92004c01d02160e0a001c00b0c0200d415f8003065e00241d883d6801300d4001832f001211041eb40098006178c001832f07ae180401a82bf0006043c089805701b201ac02d85b506ee0d24033832f0092014c0288009003e01f416a803b07d6121c023403b87ba0194086811101fa04ea00fc3a10836007c1f34009808605fc004828d089e00ec1ec4051869e014202dc42d02e6117409a83e70262106c544807c80af179400140519896010a026c2f312ae07f401680f88087010c2de881f1022045c3f840439186211c08b80b2800700d415f860100a2010c001804d001e11042c183b101b217b40358349081e0f9c0328093046e0ac2028c0350c020afc00884410b060364083806b009a0a341f183e7052204d417c80a6809b00d4029834b0099010e029805d008601362db81ae808700d430080eb00a6013415f80490696001c220858300ae0e842d783e706e201ac2da83490086016c07383b9046e26dc2db803700a202f40598a2f032e0c9c375405d80a616dc37e404d8c02021a01ac035000216dc01fc60101660cbc080403580a600fc0d5860103ce0cbc0298019009216841fe85831682013402b805f0b6e2384423806b0f9a00d416c80e2806b014c470804912ae017436386d10d9a1a3432e8911006901ae1918a96806b02e43008035063e014c470875910fe0cbc16f8049023e024c256862b1056073c2b9835100de066405b405f8b4216dc074403f800200fa02bc113021217b2026c4ab0966012e08985ec807f16dc059403980962e3a015c04f03de03140cb8a19080e0264324855f096a26fc36d8457022a117a002c1710032002c01c821300a600fc1e8804d079200142e0885708f600ac1a385d6800b002c4f180dd007e0f4402680050866216c00985770072084c029847b078a1ed4054804f0faa0e3c1b081b2809b00e4109884f010a017a01fc00b0072084c4bb89e2805700e410985c110ae00ac02b83e8807305c400c808501ba004c002805310b615dc01c836b0f6a04e40548125010a01ac01cc0390d8a216c042803f109e013406e80c7010a12cc0cb814b089500fe03d80dc8073021406e8013007e001417a803905e6006442d8071137a1edc0ec82750f6a312c1c4884f009e2d1c1ca86ed0c6a0f3c1dd86d7057501c601681a300e21bca01cc0a505e6077c06e808500260014029857700720dac2e987b505ce02a4092403985ea0bcc0ef8813017200e44de80ef07a2021406e8005138612cc4278389089602b442b407b800a270c1e84039810a001406e87b50026014c05485770806213c173803905620ab410f859100f6205c0b14039800a03740098053015215dc201884f010a0d2c01c40ef81de037c379412985ea05b417941258806213a08ec14f038903e60a780f881fb053c07e407d829e01f203cc16500f1046e0d3807881df03bc03c4119836a01e2089c33500f1042e196807881bf037c03c40e581ca01e2084c4c900f1041e2f6840f001e001c008838a816f0c7c05b409b8032026a082c0531725040e62a82128203014c11040fb802607ea07bc01303ed03ce0a2821281e3055c38d40e9912e014c44a40e38f0a014c3c1406f82b60574037814680ef01dc18140e18b86002a06dc16900f10366224823c81af0f543c240cd8092217a02ac05502fd030e07180f50da902f606380c51001012600580530362014c05a8aa91102012419780bb800202ca05bc30d150a097c08540b58b6e002a059c015101902a615781db10bd029e00080b480671f340298032814703cc03c408f8b96028c00580a90f82029c0598c0b0f8e0bd405c82f303be004c02980330b7e277c12e808e816702cc00c8013014e068c01682f48167029c17940a98b96002c01087b50bfa25dc09440a381461ed2053c0a7004f009c00540a7865e1ed2051c0210015017605c80e515c201e2026c3d1009900c603180178016172c0108053002e217c018801b02cd005e00585cb0042005c00085fd007e005200bc00b00620174042801707f2040400a836b00262b341378b2b0251025e34582ea811b02dc42340858b7e002a040c59507c9017602e800b09120064639405d8b96276400c813e8063002c2e58021023e0174000803080bb002c2e5802117fe) (ReplayFast.packedGroup 5 0x27644db895700ee00b401e81a304660ed415d846b18ad00760058021000a002400f840b0116005c00180090176007c01880290aee00cc00e86510dda249c0d0800c803f002c010800501760024032801f18c61704197841312ba030c292401f81760024019801d0016000c05d8065001200840028433005e005c00185770102002a00ec0bb00ca002400580210036048c042836a801b00240058021000a102c00185a1003a044c023800d0359002601b801b0016008400280030b42007c1e183fb00120cbc2f6809b035a00e4050842f01e2170c4158025136d00260058021000a00dc00f803f07f60f0c004823b0eb221fc00d8017000615dc2d080b300a200a40df842f033610f4423805d01c220ac048805509ba1bf41198a5e803f000c00482b3006e006c44b800b0042001400b8577086616a4381855b003e02cc070882b136e255c4ac80a3058e1e140ec804f032e048200fc017000615dc00d88970866002415985a90df607ac01b844d0046007a01fc3c3022600740238881001b2d0400640379186006c44b800b0042001400185a1002e0214004823b165615941e1803f01660cbc01b882b05e60bd403b81fd005a00f41b286fc806f000c15980170036225c0058b2b03d608ec01080050aee168417d803708061e1201fc8c3002e006c44b808d000500ce09681e68037006c0058021000a021422a401b810a002c00d80bf0b8200ca01ec0030b420b8a01bc3c3065e011200dc017001207ac001857700160acc5c4801b0042001405d832f04760384415804d00b606ba019c061119d003620c800c8037002c0108005000602ec00d803300ca005c272845480671574005802113be001200dc0170006002c01080050176006c272806701c2049c4ab80cb04ea08cc1a582bb0b22058c4ea86f8805f17f41b5401b821601944de80cb12ad002600585c30191000e004816f00060122004c003004e0334034832f00920f0c4758095006203b4021804d0006012404a806907860cbc00e800900b2137401e4003816a000c019800b004207a403488eb012a0b7c00d8c0d065e034c4bb8185005e255c094827503b900ce001800b004207a403482df065e00fc300805f006608ec0264033804207a4197860100be014c019803705a632a41be817b06ba022408e405f820a014c165400380be002c01081e90b7e000a034c0b50175017600b81f312aa017404b86ee80bb0304067800b064e005c0f989550dca1bbc34680690c7a0174309806d04be01fc1a981c280df03cc461406b83ea0192033c10b01ca0bd2032c08f0f99017e01888ea80bb09ec0a9831080b7121c1d9402f9056)) (q (ReplayFast.packedGroup 4 0x2d400d8003031e130c0e0400d8016029c05a800300260862000c005001a084c0018027000200d43fa400f801e0e12006c003016a003400ec01d017500360028003118604b40068102800b002c2db8003000a004c03140058016009c0028003004223ac0eb85bf00ad008610c8021003e008c0cb80c70966002c00b8041119e000c0138005001208ec4e18897004a02cc4db895701f606340588ab115b20a7c11c835908860e92012c01f002e008401189c3112e00240cb80c70966002c02088cf023e07bc17486490db2035c27380ff099a16fc1d240238006009c00280bb136e255c0c680ca8043000c02580ba803f02d4013800500060004059801302ee0f0c09b81d0803b05dc009820303fe0b1a00dc0210009003608480d08013000c000806b0165000e00585b70016008400280090006102c00e823b017600c42ea8401001a0cbc026400381c202ec00f8023002e0074001800b086604f4381865f001200840028031056607ac11d801b0bfa0cbc4bb8c57004a01d40278243043e0aec01e8077160900960948b04804700240058021000a007c01880bb01c2000c00e82b3002e07ac11d801b0aee048c40c8b8912ee26dc13a803a803f002405d800b004200140708003003a0acc00b81eb0476006c2bb803317122cac0918819065e) (q (ReplayFast.packedGroup 2 0x3a000c00b016a006c0008005003e000c00b800d003a230c00480530026005411d8023025a277c4ec810301560d1c24284ab031622e44a48c59013d008e0068005016a0074461800b0036000c0098015003e002403787470002005c09689df013a0b9c3bc802b1115007600580b50006007400d40218016) (ReplayFast.packedGroup 0 0x32001405a800110d621fc0108011000e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  intro h28 h44 h52 h58 h59 h64 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4025,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z899,(R u37 Z1907 37),(R u126 Z3305 126)⟩,⟨⟨(R u7 Z315 7),Z4098,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1115,Z2255,Z3563⟩,⟨Z494,(R (R Z1388 u89 89) u92 92),Z2541,Z3831⟩,⟨(R u71 Z745 71),(R Z1657 u92 92),Z2792,Z3955⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4042,(R u65 Z63 65),(R u65 Z63 65)⟩,Z919,(R u37 (R u7 Z1971 7) 37),Z3333⟩,⟨⟨(R u71 Z365 71),Z4117,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1174 71),Z2272,Z3619⟩,⟨(R Z568 u44 44),Z1511,(R u59 Z2612 59),Z3895⟩,⟨Z778,Z1751,Z2859,Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4059 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z992 u28 28) u52 52),Z2049,Z3424⟩,⟨⟨Z446,Z4136,Z446,Z446⟩,Z1210,(R u126 Z2371 126),Z3689⟩,⟨(R Z598 u92 92),Z1553,Z2679,Z3916⟩,⟨Z804,Z1799,(R u59 (R u57 Z3011 57) 59),Z3990⟩⟩,⟨⟨⟨Z186,Z4076,Z186,Z186⟩,Z1028,(R (R Z2166 u105 105) u122 122),Z3469⟩,⟨⟨Z473,Z4155,Z473,Z473⟩,Z1305,Z2444,Z3763⟩,⟨Z700,Z1620,Z2696,Z3939⟩,⟨Z865,Z1861,(R u126 (R u125 Z3192 125) 126),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,Z904,(R u101 Z1932 101),Z3309⟩,⟨⟨(R u71 Z321 71),Z4104,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1128,Z2259,Z3569⟩,⟨Z519,(R (R Z1392 u92 92) u123 123),(R (R Z2564 u49 49) u52 52),Z3860⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1672 1) 37),(R u126 Z2797 126),Z3960⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4046,(R u65 Z67 65),(R u65 Z67 65)⟩,Z943,(R u101 (R u71 Z1997 71) 101),Z3341⟩,⟨⟨(R u71 Z370 71),Z4122,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1187,(R u37 Z2291 37),Z3644⟩,⟨(R (R Z572 u28 28) u44 44),(R Z1525 u62 62),Z2639,Z3900⟩,⟨Z788,Z1755,(R (R Z2885 u52 52) u64 64),Z3977⟩⟩,⟨⟨⟨Z158,(R (R Z4064 u93 93) u127 127),Z158,Z158⟩,(R (R Z996 u28 28) u52 52),Z2056,Z3433⟩,⟨⟨Z454,Z4141,Z454,Z454⟩,Z1219,(R u126 Z2375 126),Z3708⟩,⟨Z609,Z1557,Z2683,Z3922⟩,⟨Z808,Z1818,(R u59 (R u57 Z3015 57) 59),Z3994⟩⟩,⟨⟨⟨Z190,Z4084,Z190,Z190⟩,(R Z1049 u5 5),Z2188,Z3508⟩,⟨⟨Z480,(R Z4161 u127 127),Z480,Z480⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z2459 u64 64),Z3778⟩,⟨Z704,(R Z1630 u64 64),(R u37 Z2716 37),Z3943⟩,⟨Z876,Z1868,(R u126 Z3199 126),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4034 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,Z908,(R u101 Z1937 101),Z3319⟩,⟨⟨(R u71 Z332 71),Z4108,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1149 7),Z2263,Z3599⟩,⟨Z526,(R (R Z1472 u25 25) u61 61),Z2583,Z3864⟩,⟨Z768,Z1723,Z2806,(R Z3964 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4051 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,Z952,Z2025,Z3382⟩,⟨⟨(R u65 Z415 65),Z4126,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1194,Z2340,Z3654⟩,⟨Z583,Z1540,(R (R Z2644 u113 113) u123 123),Z3905⟩,⟨Z796,Z1759,Z2908,Z3982⟩⟩,⟨⟨⟨Z163,Z4068,Z163,Z163⟩,Z1009,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3439⟩,⟨⟨Z458,(R Z4146 u127 127),Z458,Z458⟩,Z1225,Z2385,Z3715⟩,⟨Z653,Z1566,Z2687,Z3927⟩,⟨(R u1 Z814 1),(R (R Z1843 u44 44) u52 52),(R (R Z3099 u122 122) u123 123),Z3999⟩⟩,⟨⟨⟨Z267,Z4088,Z267,Z267⟩,Z1076,(R (R Z2219 u105 105) u123 123),Z3514⟩,⟨Z484,(R (R Z1335 u89 89) u92 92),Z2471,Z3801⟩,⟨(R u7 Z722 7),Z1636,Z2757,Z3947⟩,⟨Z880,(R u37 Z1879 37),(R u59 Z3229 59),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4038,(R u1 Z43 1),(R u1 Z43 1)⟩,Z912,(R u101 Z1941 101),Z3327⟩,⟨⟨Z360,(R Z4113 u127 127),Z360,Z360⟩,(R u71 Z1165 71),Z2267,Z3615⟩,⟨Z538,Z1503,(R (R Z2591 u113 113) u122 122),Z3880⟩,⟨Z773,Z1732,Z2832,Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4055 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z966,Z2031,Z3390⟩,⟨⟨Z440,Z4132,Z440,Z440⟩,Z1200,Z2366,Z3661⟩,⟨Z594,(R u126 Z1544 126),Z2675,Z3909⟩,⟨Z800,Z1763,(R u59 (R u57 Z3001 57) 59),Z3986⟩⟩,⟨⟨⟨Z181,Z4072,Z181,Z181⟩,(R Z1021 u92 92),Z2156,Z3454⟩,⟨⟨Z467,Z4150,Z467,Z467⟩,Z1229,Z2415,Z3759⟩,⟨Z671,Z1585,Z2691,Z3933⟩,⟨(R u65 Z840 65),Z1852,(R (R Z3103 u92 92) u123 123),Z4004⟩⟩,⟨⟨⟨Z289,Z4093,Z289,Z289⟩,Z1098,Z2251,Z3528⟩,⟨Z488,(R (R Z1339 u89 89) u122 122),Z2484,Z3827⟩,⟨(R u71 Z736 71),Z1652,Z2769,Z3951⟩,⟨Z892,(R u101 Z1890 101),(R u126 Z3301 126),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,(R u37 Z1910 37),(R u126 Z3306 126)⟩,⟨⟨(R u7 Z316 7),(R Z4101 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1124,Z2256,Z3564⟩,⟨Z496,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2560,Z3832⟩,⟨(R u71 Z746 71),(R Z1658 u92 92),(R u126 Z2793 126),Z3956⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4043,(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,(R u37 (R u7 Z1973 7) 37),Z3335⟩,⟨⟨(R u71 Z366 71),Z4119,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1175 71),Z2275,Z3620⟩,⟨(R (R Z569 u28 28) u44 44),Z1512,Z2613,Z3896⟩,⟨Z780,Z1752,(R (R Z2880 u52 52) u64 64),Z3974⟩⟩,⟨⟨⟨Z141,(R Z4060 u93 93),Z141,Z141⟩,(R Z993 u52 52),Z2051,Z3425⟩,⟨⟨Z450,Z4137,Z450,Z450⟩,Z1213,(R u126 Z2372 126),Z3694⟩,⟨Z599,Z1554,Z2680,Z3918⟩,⟨Z805,Z1813,(R u59 (R u57 Z3012 57) 59),Z3991⟩⟩,⟨⟨⟨Z187,(R Z4078 u127 127),Z187,Z187⟩,Z1032,(R (R Z2167 u105 105) u122 122),Z3477⟩,⟨⟨Z476,(R Z4157 u127 127),Z476,Z476⟩,(R (R Z1309 u25 25) u28 28),Z2450,Z3764⟩,⟨Z701,(R Z1627 u28 28),Z2698,Z3940⟩,⟨Z866,Z1865,(R u126 (R u125 Z3193 125) 126),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,Z905,(R u101 Z1933 101),(R Z3315 u127 127)⟩,⟨⟨(R u71 Z322 71),Z4105,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1129,Z2260,Z3570⟩,⟨Z522,(R (R Z1393 u89 89) u123 123),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3861⟩,⟨Z758,(R u101 (R u65 Z1692 65) 101),Z2798,Z3961⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4047,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,(R u101 (R u71 Z1999 71) 101),Z3351⟩,⟨⟨(R u1 Z389 1),Z4123,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1189,Z2329,Z3645⟩,⟨Z573,Z1537,(R (R Z2641 u113 113) u123 123),Z3902⟩,⟨Z790,Z1756,Z2894,(R Z3979 u127 127)⟩⟩,⟨⟨⟨Z159,Z4065,Z159,Z159⟩,Z999,Z2062,Z3434⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,Z1220,(R Z2377 u109 109),Z3710⟩,⟨(R Z621 u5 5),Z1560,Z2684,Z3923⟩,⟨Z809,Z1831,Z3052,Z3995⟩⟩,⟨⟨⟨Z247,Z4085,Z247,Z247⟩,Z1050,Z2205,Z3509⟩,⟨⟨Z481,Z4162,Z481,Z481⟩,(R (R Z1313 u25 25) u58 58),(R (R Z2460 u44 44) u64 64),Z3780⟩,⟨(R u7 Z710 7),(R (R Z1631 u28 28) u64 64),(R (R Z2722 u49 49) u61 61),(R Z3944 u93 93)⟩,⟨Z877,Z1869,(R u126 Z3200 126),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4035,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z909,(R u101 Z1938 101),Z3321⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4109,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1158 71),Z2264,Z3610⟩,⟨Z529,Z1500,(R (R Z2588 u113 113) u122 122),Z3866⟩,⟨Z769,Z1724,Z2808,Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4052 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z958,Z2028,Z3384⟩,⟨⟨(R u65 Z418 65),Z4127,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1195,Z2342,Z3656⟩,⟨Z585,(R u126 Z1541 126),(R Z2645 u123 123),Z3906⟩,⟨Z797,Z1760,Z2909,(R Z3983 u93 93)⟩⟩,⟨⟨⟨Z164,Z4069,Z164,Z164⟩,(R Z1017 u92 92),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3443⟩,⟨⟨Z459,Z4147,Z459,Z459⟩,Z1226,Z2388,Z3742⟩,⟨Z657,Z1569,Z2688,Z3928⟩,⟨(R u1 Z817 1),(R (R Z1844 u44 44) u52 52),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4000⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4090,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1077,(R (R Z2220 u105 105) u123 123),Z3515⟩,⟨Z485,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2480,Z3818⟩,⟨(R u7 Z723 7),Z1641,Z2760,Z3948⟩,⟨Z882,(R u37 Z1880 37),(R u59 Z3230 59),(R Z4018 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4039,(R u1 Z45 1),(R u1 Z45 1)⟩,Z913,Z1957,Z3328⟩,⟨⟨(R u71 Z361 71),Z4114,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1169 71),Z2268,Z3616⟩,⟨Z540,Z1505,(R (R Z2592 u113 113) u122 122),Z3881⟩,⟨Z774,Z1734,Z2839,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4056 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z970,Z2033,Z3397⟩,⟨⟨Z441,Z4133,Z441,Z441⟩,Z1201,(R u126 Z2367 126),Z3663⟩,⟨(R Z595 u92 92),(R u126 Z1545 126),Z2676,Z3910⟩,⟨Z801,Z1765,(R u59 (R u57 Z3002 57) 59),Z3987⟩⟩,⟨⟨⟨Z182,Z4073,Z182,Z182⟩,(R Z1022 u92 92),Z2158,Z3456⟩,⟨⟨Z469,(R Z4152 u127 127),Z469,Z469⟩,Z1231,(R (R Z2432 u109 109) u127 127),Z3760⟩,⟨Z675,(R (R Z1603 u93 93) u127 127),Z2692,Z3934⟩,⟨(R u65 Z843 65),Z1854,(R u126 (R u125 Z3186 125) 126),Z4005⟩⟩,⟨⟨⟨Z293,Z4094,Z293,Z293⟩,Z1101,Z2252,Z3530⟩,⟨Z490,Z1341,Z2485,Z3828⟩,⟨(R u71 Z739 71),(R Z1653 u92 92),Z2772,Z3952⟩,⟨Z894,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u126 Z3302 126),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4027,(R u65 Z22 65),(R u65 Z22 65)⟩,Z902,(R u37 Z1912 37),Z3307⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4102 u127 127),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1126,Z2257,Z3566⟩,⟨Z499,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3854⟩,⟨(R u71 Z748 71),Z1659,(R u126 Z2794 126),Z3957⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4044,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,(R u37 (R u7 Z1974 7) 37),Z3337⟩,⟨⟨(R u71 Z367 71),Z4120,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1182,(R u37 Z2278 37),Z3632⟩,⟨(R (R Z570 u28 28) u44 44),Z1514,Z2627,Z3898⟩,⟨Z785,Z1753,(R (R Z2881 u52 52) u64 64),Z3975⟩⟩,⟨⟨⟨Z155,(R Z4061 u93 93),Z155,Z155⟩,(R (R Z994 u28 28) u52 52),Z2053,Z3427⟩,⟨⟨Z452,(R Z4139 u127 127),Z452,Z452⟩,Z1215,Z2373,Z3696⟩,⟨Z602,Z1555,Z2681,Z3920⟩,⟨Z806,Z1814,(R u59 (R u57 Z3013 57) 59),Z3992⟩⟩,⟨⟨⟨Z188,Z4080,Z188,Z188⟩,Z1038,(R (R Z2168 u105 105) u122 122),Z3500⟩,⟨⟨Z478,Z4158,Z478,Z478⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R Z2456 u44 44) u64 64),Z3775⟩,⟨Z702,(R (R Z1628 u28 28) u64 64),Z2699,Z3941⟩,⟨Z868,Z1866,(R u126 (R u125 Z3194 125) 126),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4031,(R u65 Z31 65),(R u65 Z31 65)⟩,Z906,(R u101 Z1934 101),Z3317⟩,⟨⟨(R u71 Z330 71),Z4106,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1146 7),Z2261,Z3589⟩,⟨Z523,(R (R Z1469 u25 25) u61 61),(R (R Z2567 u52 52) u58 58),Z3862⟩,⟨Z759,(R u101 (R u65 Z1698 65) 101),(R u126 Z2799 126),Z3962⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4049 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,Z947,(R u101 (R u71 Z2000 71) 101),Z3353⟩,⟨⟨(R u1 Z398 1),Z4124,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1191,Z2330,Z3651⟩,⟨Z576,Z1538,(R (R Z2642 u113 113) u123 123),Z3903⟩,⟨Z794,Z1757,Z2898,Z3980⟩⟩,⟨⟨⟨Z160,Z4066,Z160,Z160⟩,Z1000,Z2117,Z3436⟩,⟨⟨Z456,Z4143,Z456,Z456⟩,Z1222,Z2382,Z3712⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1562,Z2685,Z3924⟩,⟨Z810,(R (R Z1839 u44 44) u52 52),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3996⟩⟩,⟨⟨⟨Z261,Z4086,Z261,Z261⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z2217 u105 105) u123 123),Z3510⟩,⟨⟨Z482,(R Z4164 u127 127),Z482,Z482⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2461 u44 44) u64 64),Z3782⟩,⟨(R u7 Z713 7),(R (R Z1632 u28 28) u64 64),Z2753,Z3945⟩,⟨Z878,Z1870,(R u126 (R Z3210 u122 122) 126),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4036,(R u1 Z38 1),(R u1 Z38 1)⟩,Z910,(R u101 Z1939 101),Z3322⟩,⟨⟨Z334,Z4110,Z334,Z334⟩,(R u71 Z1161 71),Z2265,Z3613⟩,⟨Z531,Z1501,(R (R Z2589 u113 113) u122 122),Z3868⟩,⟨Z770,Z1726,Z2811,Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4053 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z961,Z2029,Z3385⟩,⟨⟨(R u65 Z424 65),(R Z4130 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1197,Z2344,Z3658⟩,⟨Z587,(R u126 Z1542 126),(R (R Z2646 u113 113) u123 123),(R Z3907 u93 93)⟩,⟨Z798,Z1761,Z2911,Z3984⟩⟩,⟨⟨⟨Z178,Z4070,Z178,Z178⟩,(R Z1018 u92 92),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3446⟩,⟨⟨Z460,Z4148,Z460,Z460⟩,Z1227,Z2392,Z3756⟩,⟨Z664,Z1579,Z2689,Z3930⟩,⟨(R u1 Z823 1),Z1846,(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4001 u93 93)⟩⟩,⟨⟨⟨Z284,Z4091,Z284,Z284⟩,Z1080,(R (R Z2222 u105 105) u123 123),Z3517⟩,⟨Z486,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2481,Z3823⟩,⟨Z728,Z1642,Z2765,Z3949⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),Z3231,Z4019⟩⟩⟩,⟨⟨⟨⟨Z61,Z4040,Z61,Z61⟩,Z916,Z1958,Z3330⟩,⟨⟨(R u71 Z362 71),Z4115,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1171 71),Z2269,Z3617⟩,⟨Z541,Z1506,(R Z2593 u122 122),Z3884⟩,⟨Z776,Z1749,(R (R Z2856 u117 117) u127 127),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4057 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z982,Z2034,Z3408⟩,⟨⟨Z443,Z4134,Z443,Z443⟩,Z1202,Z2368,Z3665⟩,⟨(R Z596 u92 92),(R u126 Z1546 126),Z2677,Z3913⟩,⟨Z802,Z1773,(R u59 (R u57 Z3003 57) 59),Z3988⟩⟩,⟨⟨⟨Z183,Z4074,Z183,Z183⟩,Z1023,(R (R Z2164 u105 105) u122 122),Z3458⟩,⟨⟨Z470,Z4153,Z470,Z470⟩,Z1233,(R (R Z2434 u109 109) u127 127),Z3761⟩,⟨Z678,(R (R Z1605 u93 93) u127 127),Z2693,(R Z3937 u127 127)⟩,⟨(R (R Z859 u89 89) u113 113),Z1859,(R u126 (R u125 Z3187 125) 126),Z4006⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4096,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1102,Z2253,Z3531⟩,⟨Z491,Z1358,Z2486,Z3829⟩,⟨(R u71 Z740 71),(R Z1654 u92 92),(R u126 Z2790 126),Z3953⟩,⟨Z895,Z1905,(R u126 Z3303 126),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,Z903,(R u37 Z1915 37),Z3308⟩,⟨⟨(R u71 Z320 71),Z4103,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1127,Z2258,Z3568⟩,⟨Z503,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3859⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1666 1) 37),(R u126 Z2796 126),(R Z3959 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4045,(R u65 Z66 65),(R u65 Z66 65)⟩,Z926,(R u101 (R u71 Z1988 71) 101),Z3339⟩,⟨⟨(R u71 Z368 71),Z4121,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1186,(R u37 Z2285 37),Z3635⟩,⟨(R (R Z571 u28 28) u44 44),Z1517,Z2630,Z3899⟩,⟨Z787,Z1754,(R (R Z2884 u52 52) u64 64),Z3976⟩⟩,⟨⟨⟨Z157,(R Z4062 u93 93),Z157,Z157⟩,(R (R Z995 u28 28) u52 52),Z2054,Z3430⟩,⟨⟨Z453,Z4140,Z453,Z453⟩,Z1217,(R u126 Z2374 126),Z3707⟩,⟨Z605,Z1556,Z2682,Z3921⟩,⟨Z807,Z1817,(R u59 (R u57 Z3014 57) 59),Z3993⟩⟩,⟨⟨⟨Z189,Z4082,Z189,Z189⟩,(R Z1044 u5 5),Z2170,Z3505⟩,⟨⟨Z479,Z4159,Z479,Z479⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R Z2458 u44 44) u64 64),Z3776⟩,⟨Z703,(R (R Z1629 u28 28) u64 64),(R u37 Z2703 37),Z3942⟩,⟨Z875,Z1867,(R u126 Z3198 126),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4033 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z907,(R u101 Z1936 101),Z3318⟩,⟨⟨(R u71 Z331 71),Z4107,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),Z2262,Z3591⟩,⟨Z525,(R (R Z1470 u25 25) u61 61),Z2580,Z3863⟩,⟨Z765,Z1712,(R Z2802 u117 117),Z3963⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4050 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,Z948,Z2011,Z3372⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4125,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1193,Z2333,Z3653⟩,⟨Z577,(R u126 Z1539 126),(R Z2643 u113 113),Z3904⟩,⟨Z795,Z1758,Z2906,Z3981⟩⟩,⟨⟨⟨Z161,Z4067,Z161,Z161⟩,Z1002,Z2135,Z3437⟩,⟨⟨Z457,Z4144,Z457,Z457⟩,Z1223,Z2383,Z3713⟩,⟨Z652,Z1563,Z2686,Z3926⟩,⟨Z811,(R (R Z1842 u44 44) u52 52),Z3095,(R Z3998 u127 127)⟩⟩,⟨⟨⟨Z264,Z4087,Z264,Z264⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z2218 u105 105),Z3512⟩,⟨⟨Z483,(R Z4166 u127 127),Z483,Z483⟩,Z1331,Z2464,Z3783⟩,⟨(R u7 Z716 7),Z1634,Z2754,Z3946⟩,⟨Z879,(R u37 Z1873 37),(R u59 Z3228 59),(R Z4016 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4037,(R u1 Z39 1),(R u1 Z39 1)⟩,Z911,(R u101 Z1940 101),Z3323⟩,⟨⟨(R u7 Z343 7),Z4111,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1163 71),Z2266,Z3614⟩,⟨Z535,Z1502,(R Z2590 u113 113),Z3875⟩,⟨Z771,Z1727,Z2815,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4054 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z964,Z2030,Z3386⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4131 u127 127),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1199,(R Z2354 u62 62),Z3660⟩,⟨(R Z593 u92 92),Z1543,Z2674,(R Z3908 u93 93)⟩,⟨Z799,Z1762,(R u59 (R u57 Z3000 57) 59),Z3985⟩⟩,⟨⟨⟨Z179,Z4071,Z179,Z179⟩,(R Z1020 u92 92),(R (R Z2143 u44 44) u58 58),Z3452⟩,⟨⟨Z465,Z4149,Z465,Z465⟩,Z1228,Z2398,Z3758⟩,⟨Z670,Z1584,Z2690,Z3932⟩,⟨(R (R Z833 u25 25) u49 49),Z1847,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4002⟩⟩,⟨⟨⟨Z288,Z4092,Z288,Z288⟩,Z1089,Z2250,Z3519⟩,⟨Z487,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2482,Z3826⟩,⟨(R u71 Z733 71),Z1646,Z2766,Z3950⟩,⟨Z891,(R u101 Z1889 101),(R (R Z3235 u61 61) u64 64),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4041,(R u65 Z62 65),(R u65 Z62 65)⟩,Z917,(R u37 (R u7 Z1962 7) 37),Z3331⟩,⟨⟨(R u71 Z363 71),Z4116,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1172 71),Z2271,Z3618⟩,⟨Z546,Z1508,Z2594,Z3886⟩,⟨Z777,Z1750,(R (R Z2858 u117 117) u127 127),Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4058 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z991 u28 28),Z2048,Z3413⟩,⟨⟨Z444,Z4135,Z444,Z444⟩,Z1209,(R u126 Z2369 126),Z3670⟩,⟨(R Z597 u92 92),(R Z1547 u93 93),Z2678,Z3914⟩,⟨Z803,Z1791,(R u59 (R u57 Z3010 57) 59),Z3989⟩⟩,⟨⟨⟨Z184,Z4075,Z184,Z184⟩,Z1025,(R Z2165 u105 105),Z3463⟩,⟨⟨Z472,Z4154,Z472,Z472⟩,Z1288,Z2435,Z3762⟩,⟨Z690,Z1606,Z2695,(R Z3938 u127 127)⟩,⟨Z864,Z1860,(R u126 (R u125 Z3188 125) 126),Z4007⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4097,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1113,Z2254,Z3534⟩,⟨Z493,Z1384,Z2487,Z3830⟩,⟨(R u71 Z742 71),(R Z1655 u92 92),Z2791,Z3954⟩,⟨Z897,(R u37 Z1906 37),(R u126 Z3304 126),Z4024⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
