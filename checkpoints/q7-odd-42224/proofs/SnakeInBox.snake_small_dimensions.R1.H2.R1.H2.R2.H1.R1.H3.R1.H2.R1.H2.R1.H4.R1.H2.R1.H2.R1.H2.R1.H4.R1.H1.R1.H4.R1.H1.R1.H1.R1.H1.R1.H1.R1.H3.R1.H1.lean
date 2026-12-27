import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478454 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139649252048936) (lf 155653) (lf 155653)) (lf 8412526040113757855876) (lf 44535120453701) (lf 128108474212521)) (node (node (lf 5435957257) (lf 123159530176596) (lf 5435957257) (lf 5435957257)) (lf 3288719399) (lf 14698586323) (lf 2056403)) (node (lf 118209782210711) (lf 34638307680279) (lf 9224371956933029675162) (lf 572024230805094462)) (node (lf 53330676293657) (lf 34638576148511) (lf 6778806307) (lf 3260721))) (node (node (node (lf 9463472261) (lf 105565196386356) (lf 9463472261) (lf 9463472261)) (lf 127005875298467) (lf 128107668971721) (lf 9224444023324234498218)) (node (node (lf 1812127763) (lf 139653010145376) (lf 1812127763) (lf 1812127763)) (lf 26941189365801) (lf 121510599237829) (lf 974935)) (node (lf 119307817394327) (lf 9076626847213796245654) (lf 123709890928845) (lf 141304224555201)) (node (lf 123708011454609) (lf 140200551866527) (lf 486445941139456068) (lf 3260747))) (node (node (node (lf 40134926082057) (lf 125356540198966) (lf 40134926082057) (lf 40134926082057)) (lf 97318121824393) (lf 6241755205) (lf 130307497500845)) (node (lf 117108257235091) (lf 864788446912544912) (lf 122610110881943) (lf 8389615723)) (node (lf 981886983952621714) (lf 549473243359494170) (lf 12913288357932669026334) (lf 3227913)) (node (lf 29139809902627) (lf 1613893) (lf 61029942616135) (lf 3211631))) (node (node (node (lf 9731940485) (lf 117660629778496) (lf 9731940485) (lf 9731940485)) (lf 10994736881380318601250) (lf 1513254010118275088) (lf 1007699)) (node (lf 47830433718291) (lf 12282388643) (lf 119311307448473) (lf 16846119099)) (node (lf 6375596055) (lf 16980123821) (lf 53332622934096) (lf 3195163)) (node (lf 125905424130211) (lf 125908377247941) (lf 9076870068535266164902) (lf 125354526933016)))) (node (node (node (node (lf 1335429) (lf 105564659515436) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 468418346611163204) (lf 128108407095464)) (node (node (lf 9731940489) (lf 138552693194836) (lf 9731940489) (lf 9731940489)) (lf 4228243495) (lf 14698569875) (lf 1728691)) (node (lf 1253401) (lf 531458844581576742) (lf 68725718605909) (lf 141304358985951)) (node (lf 10805829785) (lf 69823216672799) (lf 13060772241828668530722) (lf 3309887))) (node (node (node (lf 11074117765) (lf 123157382692916) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 8560262138234951729288) (lf 68726792478765)) (node (node (lf 10403111059) (lf 139653278580836) (lf 10403111059) (lf 10403111059)) (lf 26941055115281) (lf 8117540287063797563540) (lf 8523800631)) (node (lf 119309428072601) (lf 101717107974313) (lf 139103053717709) (lf 3162371)) (node (lf 2885984291) (lf 9371810785588751483038) (lf 486445941139210276) (lf 3211601))) (node (node (node (lf 84122371432581) (lf 105565599039546) (lf 84122371432581) (lf 84122371432581)) (lf 97318121808009) (lf 14027432133) (lf 69826438324327)) (node (lf 10268876933) (lf 3557187619) (lf 9076798002144061571222) (lf 8523833435)) (node (lf 1810587) (lf 1581243) (lf 140202833862871) (lf 3244303)) (node (lf 24741763391493) (lf 55530236715013) (lf 4353927054535982596134) (lf 3342703))) (node (node (node (lf 253969) (lf 1572928) (lf 253969) (lf 253969)) (lf 129205167022243) (lf 123709085556881) (lf 679987)) (node (lf 47832446984211) (lf 6863008549520194945170) (lf 1008925627771322520) (lf 8389607516)) (node (lf 14966595743) (lf 2072757) (lf 141302345490649) (lf 3277089)) (node (lf 99517413531813) (lf 1026932878649892996) (lf 57731273498697) (lf 98967321215016)))) (node (node (node (node (lf 1409359877) (lf 123156845821996) (lf 1409359877) (lf 1409359877)) (lf 10846928735012546469922) (lf 128106595147973) (lf 7315742763)) (node (node (lf 11879456905) (lf 126458199326806) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 51132995510293) (lf 16980549813)) (node (lf 17593863946260) (lf 105015777091751) (lf 68725718556749) (lf 9445881521099734106302)) (node (lf 123708011454623) (lf 106115691372703) (lf 15772475619) (lf 3342661))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (lf 216195324652584968) (lf 1794253) (lf 13429788191944845590604)) (node (node (lf 46732801122323) (lf 2064508) (lf 46732801122323) (lf 46732801122323)) (lf 11215908654132681342992) (lf 9003002018649834291348) (lf 17114783975)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 1826911) (lf 3252619)) (node (lf 11476967587) (lf 4362584096) (lf 128108474179749) (lf 3211615))) (node (node (node (lf 110512261111941) (lf 123157785346106) (lf 110512261111941) (lf 110512261111941)) (lf 6789194545579406164104) (lf 15906480325) (lf 140203773485287)) (node (lf 117108257235077) (lf 3691405331) (lf 123709622509781) (lf 17114833147)) (node (lf 1810581) (lf 16980074677) (lf 122610245099679) (lf 3178773)) (node (lf 55528088969221) (lf 11953940561512800755716) (lf 131407277777095) (lf 92369177608216))) (node (node (node (lf 1302673) (lf 117661166649416) (lf 1302673) (lf 1302673)) (lf 59926672416811) (lf 123159329734800) (lf 2007267)) (node (lf 10256777044239291965458) (lf 29140413874196) (lf 6241869851) (lf 17249050861)) (node (lf 12819095703) (lf 35738356244527) (lf 8302034753247350751392) (lf 3211559)) (node (lf 125905424130181) (lf 179226167279687) (lf 57731273269289) (lf 109962437656616)))) (node (node (node (node (lf 2483134469) (lf 138550008840236) (lf 2483134469) (lf 2483134469)) (lf 100616656707747) (lf 119311039013061) (lf 15906726059)) (node (node (lf 7674638256168252833928) (lf 125359358771296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 50583239688212) (lf 1135041811574325428)) (node (lf 88520954929301) (lf 135801968320663) (lf 123709890978005) (lf 9408965512754617893054)) (node (lf 15100813457) (lf 105015911309487) (lf 1876069) (lf 3342663))) (node (node (node (lf 40133852209157) (lf 109963377180726) (lf 40133852209157) (lf 40133852209157)) (lf 468400752277356552) (lf 1679437) (lf 130307900350637)) (node (lf 10182836929063844724740) (lf 106114751766697) (lf 531476438915366982) (lf 16577781943)) (node (lf 1270064574955216914) (lf 864792845361676440) (lf 53332690001951) (lf 3326211)) (node (lf 15235080355) (lf 17248559295) (lf 9003056068993060733092) (lf 3195235))) (node (node (node (lf 900812294115631236) (lf 138550948364346) (lf 900812294115631236) (lf 900812294115631236)) (lf 8560118009301034123400) (lf 1712209) (lf 1007735)) (node (lf 14295670933) (lf 12550840499) (lf 123709622509721) (lf 17114816747)) (node (lf 4228128799) (lf 12953493677) (lf 1843297) (lf 3211543)) (node (lf 88255274378863047984037892) (lf 112713432342661) (lf 9076870068535266394310) (lf 105563317338136))) (node (node (node (lf 1187857) (lf 1638472) (lf 1187857) (lf 1187857)) (lf 486415151055323172) (lf 5704933395) (lf 2023651)) (node (lf 118208171548823) (lf 12416622757) (lf 16846151899) (lf 69827243663455)) (node (lf 35736342749209) (lf 35738356211743) (lf 9445746396616225063072) (lf 3326247)) (node (lf 125906229436549) (lf 14362935495) (lf 7047028777) (lf 125355600674856))))) (node (node (node (node (node (lf 286725) (lf 98967589650476) (lf 286725) (lf 286725)) (lf 1368103) (lf 40136939708425) (lf 128108541542600)) (node (node (lf 3288604689) (lf 125358553464916) (lf 3288604689) (lf 3288604689)) (lf 4228259887) (lf 14295916691) (lf 2056371)) (node (lf 819742003801809042) (lf 30239992635415) (lf 1810525) (lf 572024230804963390)) (node (lf 53330676293649) (lf 69823216705591) (lf 7181492323) (lf 3309873))) (node (node (node (lf 10000343173) (lf 109963242962996) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 128107668906121) (lf 1941613)) (node (node (lf 3422740499) (lf 126459138850916) (lf 3422740499) (lf 3422740499)) (lf 35737416622125) (lf 119311307415701) (lf 974903)) (node (lf 119307280507017) (lf 9076653869361651826838) (lf 139103322218709) (lf 141304291885280)) (node (lf 8265006124671624741008) (lf 140200551833775) (lf 486445941139456036) (lf 3293515))) (node (node (node (lf 9740061028098951421956) (lf 126456051843126) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 128104984289447) (lf 7315497029) (lf 139104127393965)) (node (lf 12147925139) (lf 1466419) (lf 119311441649815) (lf 8389615707)) (node (lf 1319067) (lf 549471593488007194) (lf 12913288357382577635358) (lf 3178765)) (node (lf 29140078338083) (lf 46734412161093) (lf 61029808365639) (lf 3244399))) (node (node (node (lf 13758505101) (lf 123158187999296) (lf 13758505101) (lf 13758505101)) (lf 96218878664867) (lf 1513262256791060496) (lf 1007667)) (node (lf 30238650343447) (lf 12282388627) (lf 123709622395033) (lf 2072701)) (node (lf 6375858207) (lf 2072769) (lf 53332622934048) (lf 3244315)) (node (lf 99517413499043) (lf 117111747289221) (lf 9076870067985174806694) (lf 1245208)))) (node (node (node (node (lf 1335443) (lf 109962706092076) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 468414498119122952) (lf 1925227)) (node (node (lf 11879456909) (lf 139652204838996) (lf 11879456909) (lf 11879456909)) (lf 7449468967) (lf 1744981) (lf 9224480056518695862450)) (node (lf 18143619768341) (lf 531458844581576726) (lf 53332555767885) (lf 140204578824383)) (node (lf 15100813471) (lf 96114251522628260181950494) (lf 15504023779) (lf 3350935))) (node (node (node (lf 13221601413) (lf 125356405981236) (lf 13221601413) (lf 13221601413)) (lf 26940786663461) (lf 8560262142083443753096) (lf 68726792429645)) (node (node (lf 7748434236364146507923) (lf 1884262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605713) (lf 9003002018649834406036) (lf 7986798679)) (node (lf 6789122479188201341064) (lf 101717107974297) (lf 14832804045) (lf 3187075)) (node (lf 2886000675) (lf 1581121) (lf 130307766132963) (lf 3342673))) (node (node (node (lf 92918464454789) (lf 109963645616186) (lf 92918464454789) (lf 92918464454789)) (lf 128104984289445) (lf 14832771277) (lf 69826438291503)) (node (lf 12147957909) (lf 3557187603) (lf 9076770979996205891734) (lf 8523833403)) (node (lf 1319061) (lf 16980123835) (lf 123710025162911) (lf 3260687)) (node (lf 55528357437477) (lf 55531042086981) (lf 4353900032388126785574) (lf 3252619))) (node (node (node (lf 385041) (lf 138551351017536) (lf 385041) (lf 385041)) (lf 1053944579064430763) (lf 123709085524113) (lf 549504032302579762)) (node (lf 47832447049751) (lf 1482805) (lf 1794139) (lf 68727664902236)) (node (lf 10671579287) (lf 2072749) (lf 141302345474257) (lf 3178789)) (node (lf 95119098552453) (lf 1026937276964839556) (lf 57731273498665) (lf 100066832859176)))) (node (node (node (node (lf 2483101701) (lf 125355869110316) (lf 2483101701) (lf 2483101701)) (lf 10847144907794660253730) (lf 110514274869385) (lf 7449960547)) (node (node (lf 14026940553) (lf 1753174) (lf 14026940553) (lf 14026940553)) (lf 12819226795) (lf 50583239802948) (lf 16443547861)) (node (lf 13745371906056) (lf 105015777091735) (lf 12839366271999406669900) (lf 9445881521099733975230)) (node (lf 10805780625) (lf 140200686117047) (lf 15504007331) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 139650057355316) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 468400752277372964) (lf 1925325) (lf 13429720636300764741676)) (node (node (lf 29138736029701) (lf 2080894) (lf 29138736029701) (lf 29138736029701)) (lf 97318524526761) (lf 1761367) (lf 17114783959)) (node (lf 7969822190145161576584) (lf 106115288703129) (lf 53332690034775) (lf 3260675)) (node (lf 12013838499) (lf 35738289045536) (lf 9003074085041039229124) (lf 3277151))) (node (node (node (lf 92919001391241) (lf 125356808634426) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123428) (lf 13758931085) (lf 140203773452463)) (node (lf 117110136316053) (lf 3959840803) (lf 119311441764553) (lf 16980599019)) (node (lf 990879889287708812) (lf 1532077) (lf 140202699579551) (lf 3195157)) (node (lf 29140078338053) (lf 11953940565911115702276) (lf 131407277777063) (lf 94568200896536))) (node (node (node (lf 1433745) (lf 123158724870216) (lf 1433745) (lf 1433745)) (lf 59926403964965) (lf 1728595) (lf 2007251)) (node (lf 100615582834835) (lf 29140413874196) (lf 14967087323) (lf 17249050845)) (node (lf 14966579351) (lf 35738356244511) (lf 9445746397716005191840) (lf 3227943)) (node (lf 99517413499013) (lf 179227241021511) (lf 7047258185) (lf 116559507521576)))) (node (node (node (node (lf 2483200005) (lf 139649520484396) (lf 2483200005) (lf 2483200005)) (lf 100617059377319) (lf 128107668906181) (lf 16040943843)) (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 121510599237843) (lf 2023543)) (node (lf 84122774184073) (lf 7010591510958326464662) (lf 139103322218715) (lf 141304359002337)) (node (lf 106113677861009) (lf 105015911309471) (lf 59930162520101) (lf 3162443))) (node (node (node (lf 40134925950981) (lf 116560447045686) (lf 40134925950981) (lf 40134925950981)) (lf 97318121824421) (lf 5436448837) (lf 139104127639725)) (node (lf 10182981044251920580612) (lf 97318390276241) (lf 531476438915366934) (lf 16577650871)) (node (lf 10671579283) (lf 1531963) (lf 69825498701855) (lf 3350935)) (node (lf 8338730055520019054755) (lf 141300197744817) (lf 9003074083391570215076) (lf 3178861))) (node (node (node (lf 900812294652502148) (lf 139650460008506) (lf 900812294652502148) (lf 900812294652502148)) (lf 8560118009301034107016) (lf 53331750395977) (lf 974947)) (node (lf 117110136283269) (lf 12148170915) (lf 119311441666201) (lf 17114816731)) (node (lf 6375612447) (lf 1581237) (lf 53332690051105) (lf 3227927)) (node (lf 88255274414894044026257412) (lf 125908377215173) (lf 9076870068535266394278) (lf 116558433779736))) (node (node (node (lf 2214731789) (lf 138551887888456) (lf 2214731789) (lf 2214731789)) (lf 486415151055323148) (lf 6107619411) (lf 2023635)) (node (lf 118209782161559) (lf 9002839869819446395028) (lf 14967070875) (lf 69827243663423)) (node (lf 53330676293663) (lf 69823350956087) (lf 1859683) (lf 3195179)) (node (lf 8412526040113757855906) (lf 15436677319) (lf 128108608659657) (lf 126455112319016))))) (node (node (node (node (node (lf 141839281831940) (lf 100067101294636) (lf 141839281831940) (lf 141839281831940)) (lf 30239321546787) (lf 44535120453641) (lf 128108541542568)) (node (node (lf 5436088337) (lf 126458065109076) (lf 5436088337) (lf 5436088337)) (lf 7449485359) (lf 14698602707) (lf 1859795)) (node (lf 963857191877664914) (lf 34638307581975) (lf 53332555817045) (lf 572024230268092478)) (node (lf 10625612834976808763408) (lf 69823216705567) (lf 6913024035) (lf 3211583))) (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (lf 1035923583082487970) (lf 7969930299079227113608) (lf 68726792478821)) (node (node (lf 10134659219) (lf 1867876) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 121510330671253) (lf 8523800679)) (node (lf 119309428007063) (lf 9076653868811560468630) (lf 15101305045) (lf 141304291885248)) (node (lf 1335331) (lf 140200551833759) (lf 468429893160960036) (lf 3342667))) (node (node (node (lf 9740205143287027277828) (lf 1490998) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 101716168335497) (lf 7315628109) (lf 1135037413930401964)) (node (lf 14295408787) (lf 3691421747) (lf 9076798002144061571270) (lf 8389615675)) (node (lf 1269909) (lf 12819325099) (lf 123710025195735) (lf 3162383)) (node (lf 55528894275619) (lf 55531042054213) (lf 61029808136231) (lf 3285391))) (node (node (node (lf 11610988677) (lf 125357211287616) (lf 11610988677) (lf 11610988677)) (lf 129204227498147) (lf 123709085556937) (lf 811091)) (node (lf 47830836387863) (lf 12550824099) (lf 1008925627905638600) (lf 68727664902236)) (node (lf 10805829783) (lf 1482925) (lf 53332622835744) (lf 3326235)) (node (lf 125905692565667) (lf 125908377182341) (lf 1908841) (lf 138548666662936)))) (node (node (node (node (lf 10872832132) (lf 116559775957036) (lf 10872832132) (lf 10872832132)) (lf 56628540153895) (lf 468418346611163144) (lf 7449976939)) (node (node (lf 14026940557) (lf 123159664394326) (lf 14026940557) (lf 14026940557)) (lf 7449600047) (lf 51132995624981) (lf 16980549861)) (node (lf 13745439023113) (lf 531454995955236886) (lf 68725987057749) (lf 140204578693311)) (node (lf 106113677910169) (lf 106115691405495) (lf 15772459235) (lf 3178821))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (lf 22542605918217) (lf 745549) (lf 68726792429613)) (node (node (lf 1220629) (lf 138553901154406) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 9002984002601856041108) (lf 7986798647)) (node (lf 7969714099905612644488) (lf 106115288719529) (lf 16980353237) (lf 3195139)) (node (lf 3615787041520735256611) (lf 35738356162593) (lf 125909316706469) (lf 3195229))) (node (node (node (lf 92919001325701) (lf 116560715481146) (lf 92919001325701) (lf 92919001325701)) (lf 128104447385737) (lf 15906513101) (lf 1648378493627318318)) (node (lf 14295441557) (lf 3959873587) (lf 9076798002144061472918) (lf 8255266875)) (node (lf 1319053) (lf 12550840493) (lf 140202833862815) (lf 3293455)) (node (lf 29139809902597) (lf 55531042021381) (lf 4353927054535982366758) (lf 3187075))) (node (node (node (lf 385055) (lf 139650862661696) (lf 385055) (lf 385055)) (lf 1417261) (lf 123159329734856) (lf 2023669)) (node (lf 10256632915856673923090) (lf 3557179428) (lf 6376104027) (lf 8389492828)) (node (lf 12819095707) (lf 1564735) (lf 141302345441489) (lf 3195173)) (node (lf 99517145063557) (lf 1630279) (lf 7047274569) (lf 102265856147496)))) (node (node (node (node (lf 4630585349) (lf 126455380754476) (lf 4630585349) (lf 4630585349)) (lf 10847144912193109418018) (lf 119310502125705) (lf 16040960235)) (node (node (lf 11879587985) (lf 138552827412566) (lf 11879587985) (lf 11879587985)) (lf 16040452267) (lf 50583239802900) (lf 16443547829)) (node (lf 17593863946248) (lf 100617327796375) (lf 12839492374438441861196) (lf 9445881521099197104318)) (node (lf 12953329817) (lf 140200686117039) (lf 15772442787) (lf 3227975))) (node (node (node (lf 1122313) (lf 102266795671606) (lf 1122313) (lf 1122313)) (lf 468396903785332744) (lf 1925339) (lf 13429788191944845393964)) (node (node (lf 46732801155093) (lf 139654889193596) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783085) (lf 47834326425623) (lf 17114783927)) (node (lf 7969822190145161560200) (lf 101716973658265) (lf 69825498701915) (lf 3285391)) (node (lf 15235063971) (lf 4362469408) (lf 9003074085041039229092) (lf 3318163))) (node (node (node (lf 110511187435657) (lf 126456320278586) (lf 110511187435657) (lf 110511187435657)) (lf 8560081976655523119240) (lf 15906611405) (lf 139654017663206)) (node (lf 12147925125) (lf 3959840787) (lf 119311441764505) (lf 16980599003)) (node (lf 2214846491) (lf 16980074669) (lf 1008928926708973726) (lf 3227925)) (node (lf 55528894341157) (lf 117111747322053) (lf 131407143526567) (lf 100065759117336))) (node (node (node (lf 1433759) (lf 125357748158536) (lf 1433759) (lf 1433759)) (lf 59926672416805) (lf 5839167571) (lf 2007219)) (node (lf 118207768879251) (lf 3557064724) (lf 16846135515) (lf 9445872513900345131228)) (node (lf 14966841503) (lf 69823350956091) (lf 9445746397716005126304) (lf 3260711)) (node (lf 125906229502117) (lf 179227241136199) (lf 7047258153) (lf 117659019165736)))) (node (node (node (node (lf 4630683653) (lf 100067638165556) (lf 4630683653) (lf 4630683653)) (lf 127005875314855) (lf 119310502109321) (lf 16846282987)) (node (node (lf 1812111379) (lf 1835104) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 119311307530437) (lf 1040503)) (node (lf 119307280507029) (lf 9076653869361651925158) (lf 139103053766869) (lf 141304359002305)) (node (lf 123705863905425) (lf 140200551866551) (lf 59930430971941) (lf 3195211))) (node (node (node (lf 22541666230281) (lf 117659958689846) (lf 22541666230281) (lf 22541666230281)) (lf 92919941079177) (lf 6241787981) (lf 139104127590605)) (node (lf 10268876947) (lf 106114751766673) (lf 531472590289027094) (lf 2056315)) (node (lf 12550627475) (lf 279255615845777434) (lf 69825364418591) (lf 3178761)) (node (lf 1351717) (lf 17248559281) (lf 9003074085041038983332) (lf 3244397))) (node (node (node (lf 900812294652559497) (lf 109964048269376) (lf 900812294652559497) (lf 900812294652559497)) (lf 32438613270563) (lf 53331750395921) (lf 974899)) (node (lf 1237015) (lf 12148170899) (lf 123709622493385) (lf 17114816699)) (node (lf 4228112411) (lf 16980123829) (lf 53332689952801) (lf 3277079)) (node (lf 95119098552483) (lf 117111478853765) (lf 8781695141208057757862) (lf 117657945423896))) (node (node (node (lf 2214731785) (lf 139651399532616) (lf 2214731785) (lf 2214731785)) (lf 1433647) (lf 5839151123) (lf 2023603)) (node (lf 100615985488019) (lf 1499191) (lf 14698569883) (lf 69826438225983)) (node (lf 35736342700049) (lf 69823350956079) (lf 6913040483) (lf 3309867)) (node (lf 8412490009117514285188) (lf 15436792007) (lf 128108608659625) (lf 1376296))))) (node (node (node (node (node (lf 1204357) (lf 102266124582956) (lf 1204357) (lf 1204357)) (lf 56627600613411) (lf 44535120437257) (lf 128108541313192)) (node (node (lf 5436219409) (lf 1736788) (lf 5436219409) (lf 5436219409)) (lf 4228243499) (lf 14430134419) (lf 1859763)) (node (lf 963870386419851410) (lf 279253416822489110) (lf 68725987057755) (lf 572022031244836926)) (node (lf 10625756950164884619280) (lf 69823216672815) (lf 7181459491) (lf 3277119))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (lf 1035927981531660455) (lf 8560226109437932765320) (lf 59930565189677)) (node (node (lf 12013707411) (lf 138553766936676) (lf 12013707411) (lf 12013707411)) (lf 35737416605737) (lf 9003002018649834406084) (lf 8523800663)) (node (lf 101715631349897) (lf 106115288719541) (lf 16980386013) (lf 141304157438144)) (node (lf 2617548835) (lf 7084410014100092207262) (lf 486444291670442020) (lf 3178833))) (node (node (node (lf 9740205152083120300036) (lf 138550679928886) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 128104447402121) (lf 6241755149) (lf 1957999)) (node (lf 117110136283283) (lf 3959857203) (lf 8191327264458147414166) (lf 8523833451)) (node (lf 1269901) (lf 9224227823600260169882) (lf 140202833862875) (lf 3211535)) (node (lf 29140078370853) (lf 46734143692805) (lf 4353927054535982596166) (lf 3309935))) (node (node (node (lf 918828891648401540) (lf 126456722931776) (lf 918828891648401540) (lf 918828891648401540)) (lf 102816082649251) (lf 114912724066449) (lf 811059)) (node (lf 47832447000599) (lf 12550824083) (lf 1008925627905540248) (lf 8389607532)) (node (lf 12819112095) (lf 16980025517) (lf 53332488618016) (lf 3178785)) (node (lf 125906229436579) (lf 954875284611965060) (lf 7047274597) (lf 94569274638376)))) (node (node (node (node (lf 1089541) (lf 117659287601196) (lf 1089541) (lf 1089541)) (lf 30239724199971) (lf 468418346611146760) (lf 7315742819)) (node (node (lf 10805715081) (lf 125358687682646) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 46734814781461) (lf 16980549845)) (node (lf 18143619751945) (lf 531458844581478422) (lf 68725987057741) (lf 9445881521099734106334)) (node (lf 123705863954585) (lf 106115691372719) (lf 15369789603) (lf 3227973))) (node (node (node (lf 13221666949) (lf 1474612) (lf 13221666949) (lf 13221666949)) (lf 26940786647049) (lf 181426532859980) (lf 68726792233005)) (node (node (lf 29138736029715) (lf 139653412798566) (lf 29138736029715) (lf 29138736029715)) (lf 11215841098488869093392) (lf 9003002017000365523092) (lf 7986667575)) (node (lf 7969822190145161576596) (lf 106115288719513) (lf 9298167940976811344076) (lf 3227907)) (node (lf 11208532131) (lf 4362584112) (lf 134706081112293) (lf 3277149))) (node (node (node (lf 110511187370117) (lf 117660227125306) (lf 110511187370117) (lf 110511187370117)) (lf 128104984289417) (lf 14832738501) (lf 1648386740300103726)) (node (lf 99516071190661) (lf 3691405347) (lf 9076798001593970114710) (lf 8255135803)) (node (lf 1810593) (lf 1532085) (lf 140202699612375) (lf 3326223)) (node (lf 55528894308389) (lf 11953868503918762827780) (lf 4353927053985891008550) (lf 3219847))) (node (node (node (lf 148437157003280) (lf 116561655005256) (lf 148437157003280) (lf 148437157003280)) (lf 26941055131685) (lf 114912656949392) (lf 2056437)) (node (lf 10256777031044749778962) (lf 3557179412) (lf 6241869907) (lf 139105067180253)) (node (lf 14966579355) (lf 35738356244535) (lf 9445746397716005191888) (lf 3309861)) (node (lf 125906229469349) (lf 56630687899719) (lf 7047274537) (lf 105564391079976)))) (node (node (node (node (lf 1409392645) (lf 1409068) (lf 1409392645) (lf 1409392645)) (lf 96218610196643) (lf 128106595147913) (lf 16846266603)) (node (node (lf 14027071633) (lf 139652339056726) (lf 14027071633) (lf 14027071633)) (lf 12819226791) (lf 46734747664404) (lf 16443416757)) (node (lf 17593863929864) (lf 105015642742935) (lf 12839492372788973043788) (lf 9445881518900173848766)) (node (lf 15100813465) (lf 140200686117023) (lf 1053968771944571042) (lf 3260743))) (node (node (node (lf 22541666164741) (lf 105565330604086) (lf 22541666164741) (lf 22541666164741)) (lf 468400752277372936) (lf 15705260236) (lf 139104127639781)) (node (lf 46732801122309) (lf 106114751783081) (lf 52232641372183) (lf 16577781975)) (node (lf 1269787) (lf 106115288604825) (lf 69825498701911) (lf 3293443)) (node (lf 11476983971) (lf 12953575601) (lf 8707908163813707907236) (lf 3342687))) (node (node (node (lf 110512261243017) (lf 1523770) (lf 110512261243017) (lf 110512261243017)) (lf 8560118005452542083208) (lf 15906480269) (lf 131407344877742)) (node (lf 14295408773) (lf 12282405043) (lf 123709622509769) (lf 16980598971)) (node (lf 2214846487) (lf 2072763) (lf 1144037465621479582) (lf 3326229)) (node (lf 55528894275589) (lf 125907840344261) (lf 131407143297191) (lf 102264782405656))) (node (node (node (lf 11678236816) (lf 126457259802696) (lf 11678236816) (lf 11678236816)) (lf 216197523944275980) (lf 6107603027) (lf 2056439)) (node (lf 100615985504407) (lf 99517816152213) (lf 14967070931) (lf 2089087)) (node (lf 1318945) (lf 35738356211759) (lf 9445746397715736690848) (lf 3309863)) (node (lf 125905692565637) (lf 127008023060679) (lf 57731139051561) (lf 123156577386536)))) (node (node (node (node (lf 4630814725) (lf 102266661453876) (lf 4630814725) (lf 4630814725)) (lf 100617059360931) (lf 128106595131529) (lf 16040943787)) (node (node (lf 5570207763) (lf 138553498501216) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 121510330785989) (lf 974951)) (node (lf 88520954929289) (lf 9076653869361651925142) (lf 14832853205) (lf 141304358772929)) (node (lf 123708011454617) (lf 140200551866543) (lf 59930162274341) (lf 3244363))) (node (node (node (lf 40134926016521) (lf 123157516910646) (lf 40134926016521) (lf 40134926016521)) (lf 128104447402149) (lf 7315529805) (lf 139104127590573)) (node (lf 99516071190675) (lf 106114751733905) (lf 531476438915268630) (lf 8523849851)) (node (lf 14698111123) (lf 549473243359494186) (lf 12913153249393756520478) (lf 3211529)) (node (lf 24741763391523) (lf 9445602264933327044768) (lf 1892455) (lf 3309933))) (node (node (node (lf 1207006482650996740) (lf 116561118134336) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 10994736874783114616866) (lf 53331750363153) (lf 1007715)) (node (lf 30238247673875) (lf 12550856883) (lf 123709622493337) (lf 16846250171)) (node (lf 4228112407) (lf 1581229) (lf 53332555735073) (lf 3326231)) (node (lf 99517145063587) (lf 125907571875973) (lf 9076843046387410583718) (lf 123155503644696))) (node (node (node (lf 3288473609) (lf 117661971955796) (lf 3288473609) (lf 3288473609)) (lf 3288719403) (lf 14430150867) (lf 2056419)) (node (lf 118209782145171) (lf 34638307680295) (lf 16846119067) (lf 572024230805094494)) (node (lf 53328528744465) (lf 69823350956063) (lf 7181475939) (lf 3178801)) (node (lf 8412526040113556504708) (lf 1646665) (lf 128108608430249) (lf 138549740404776))))))
set_option maxRecDepth 524288 in
private def p2478454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d2e3e2874a951312dc2e54a87839e204a542c2c513b12a0e35086a310792a06428885b0a6e213a53fc2c511c129f61fb84c494f711d4249448f8cca123c2d24a79863e0c7407b897094ef086c18e4a7581ba12ea539c391071e01da538c1d5038e1fe2537c2c511d129b653685f90bda1fea536c7f10bde21da49ac2bf1269187635a86770e261a0c30e831d043a195a535c3a3074a01da530c0fb02651c5e4bb87128e2b014c04c46778e2e19dc38a4a358a0629840e181d30dd21bb452c862f016228d2534c6a31089299e37485bd8cc2124a2dbc5bd0ce216da530c50314c1299623a84bc94c718b44524a61933e0bb252fc99f11d1274602889d094bb19741774a5b8d7e1ba252cc99f05dd295e06e8a558a621322529c68d03e216d2299c47b0a6612e2528c6bf0e05293e3e6872900091e3e3e5878e949b037425e47418f961d024a1c32d1285292e26584cd090a155a510ca2105dd2926347852d148f12bc254847f09cd1e963d2842e948b080c1924a43858a0c32520c67b094d28fe29684aa947b14742804a3b8a4a13742544a3988be103249ec321063e0a5c49e44158cda19cc2648415099d28de18d831f047a19b417d4a358d861b044654a338d2e0bec34484ac896302d408b44a9895219cc2584a31819228be05e800c945b160c2c288ca9457143424a4a298cc21252513c2c505d9289607180df11a9288e1018320944319a424a4a1f81ce1abc1854a1d857a0ad403b47478e8e01ba50dc0ad05dd286615383b4942f1a0433785790892129a0b7c16f0281285610e831c942711d424a4a1188a616ea507c0ff06411e7e3cf842e941b1a0433b8a0b81f6132a504c181022127ae05489ea940f16943328496940b0f144954499878a1262501c0fb063d28061b6831c93ff010408b49fd81f60cc418f49fb8bfa16d24fcc0b5092d27de08f825093eb1b4445949f381e600324f8c219063927be1f085ba93db072411c47a18f5e1cd621787350f4127ae0b5814093d3010408949e787be16e24f2c6eb0cbe168a4f1c2c711d127162c585fd138927864e481f104ae16d42dc8451004e0f9a4efc12f0266008c4c549dd81f60c824edc58b0d6e0fdc2fd85de93b31ab4106830893af17f412949d58b46197c37349cf8a3a273a100c0b505e907ee0fd80090401274e0cd82bf066e0efa3c3c06f07161d2c3e2878693a307c412b4751800a02ec39487cd0ea1273e24084ae939b162c1ed85fb0b71272e1f0843693931a4c0f883e50b71271e07b8076938b07842da49c38b1a16ca4e0c0d1095926fe02783dd08511cae395879b085d26f607d83f7099526ee16382ec937315f42d149b787fa17fc1fc49b58d7e1b9a4d9c2c705e526c60b784fb0aad26be23a84ba935b102c04084089357064c4d4c18900ed269e05a870785de19a424b47058e0e196438249a58cba198c38149a38cbe16924d0c6a907060c2a4cfc6630dd1154e2a98076933b140c257499b87b616ca4ccc13d1239265e2c785b4932b1e742174993873601da4c8c1ef05f50e8635a831e873f0e7c1d08076931f1c6c4c6c5490d661c4a4c5c2e111f926260ee8250930f03344c2c52d0d1e11fc255473b8ebe10bc39d87a4930714dc3814981856601da4bfc21b07320c6a4bec685095525ee36986d5086d25e6173800c92ef0e541cb807692eb09640d7825a92e708641904971843601da4b7c4e3032e04ca4b6c2e705ca00324b5c1e104ad25a62c585b292cf07d431f85b492cb1ad41d2831e92c7114422786f492c3087412b495f8da21bd24aec6d10d1a1bd24adc75d0f2f1f143cb495987ee1adc26549578d7e255631686e692a7120c25649518d8a1ba22ebc5d70e31253e34983db0b71253610c82e10641252e10c825092930b14178494787261ad43884945858a0c224a1c21b127724ec1c789418cfa0c8a49fc21905c20c6a147c28f127b059c03b493b871e0c6a49cc4e1110d24de15b821b04b124d615b80769267078400641ff84b609640d781fe9263138c44e492f890212aa496c6930d0a163c49084ac925711d424b49298d6613223b0c7cf0ec10ae640b82b910d1249e27080c102611dee3e7877a924b15f42f385a492471a4c1ed85b30d0a129a490c0c10019247e0cf889c923b120c055477584221d743e28774923718dc47d491980de10bc3a389178f9e1e7248ac31d064205c408249138d0a12742dc49118a4a12aa487c5230955243623f84ca9217031c006490989060032483c58b0bfa176a482c2dd12070b6c006490182d602a408148ff83ce07e400640db818e036c00648fd85c6003247dc63d086d23e610685c891ef11fc26248f58c461b9a479c0c1090612aa478c5b90b6a11441f348ef8d5a1724333830c91db1e643a7c06f0e761d3a475c18d033601da474c1c705d9239e0ea82ec91cb06440d0807691c70cfc3738271075d23860e782ec91bf0b1c17748dd8a4210da46dc181076123662be88d78396168a003c007001607f246ac00500de1cb43e7874691a70b1c162884b073a20e2398c0050e5f1cc439748d1858a0bba467c51d119b14a421b48cb800a10bc39787cb0f3d232629186f4918f1b1437348c58db21b6c21b48c38332062c03b48c183be07b400648bf81d614e41bc88bd897619a418548bb87b6129a45cc8a50bce22aa45bc1df0019) (ReplayFast.packedGroup 6 0x2e9a5d9c1cf10a52ec623a84b8975f26941844bad879211525d5c0a301d92ea623f84a6974f1b2448c4ba581ba131a5d1c6650b8d2e862c8868a973f0344256802702612e761ee89c09737039c50f8b998cd212ea572c5050a162b92551c0b515452e5e068892097270bec51982dd05b62e4a5cac58b0bbd2e4e1f2800c97230de45c7c17b07612e36396879307e12e2e0eb82f097131b2c42c4b83858a0dec1854aa3839e2a8c5c14b87840628025c2c7950f3d2e0e0e785a494af044452b85629703069c2e44b7f805e0fa25bec5190a8e15ca5adc32f14e60c7418f8223138d189e3138b5a96f70b5c195832096f311ec23e88ca96ef1aec07d890c96eb09a40dd40e181ca038446a4b7394e60efa167c2cf05a21cb25b8c69307b616e4338868509592dbe106823696db1a9c29b86fe8bb31a9c25c85d90dfd235e31688d696d70cfc1a0861102721d943d24b698a121ba25b3c35f10212d9607f848712b12d86309866a96571c7c5954afd95fa215a244c48905ba1a2a57ecb61110e2bf43f14b638ce616ca5b0c8870fc60d6c59086c510d22d8440b82a7076a05e40be8b070dce1ba43a7862f0c5214243d24b6184da2ce25afc50d0dd12d762c588aa96b715fc46b416182ae05842b1415586e605541d847cb85a61f2a5acc1db046905560aa834096af0a143c04b5590f2224c4ed88aa96470b340718b2296a719942e54b518f3e16043984b338a922cca5a7c50d14b52d36182823696970a941be83ae96931dec3a34b47820201da5a2c2ed0e8e2d0e0e0872c96830b344ec4b3f86ea2942158c06f0f060ac259ec083022d2cee156817d07692ce61b288168f430d9440845138f42144a1d0c39307412cde2c585fb0b692cd61c9898c9667135c2b94b31890a1a2a4f6c03713d92cbe0df820504652cb60be8736965715242ba46cf8b1e16ea366c6610d9a1b3c24b87a4965305e41d84b278472069c11b4b21964222c2592c2a710312c8e1c0830a9643221c3f18b1f963e215a47dc8fb11492c7e1b48afc963b1a844d74b1b876a0a9c40b4b19961a200a58bc4bb01ba0c7a58ac389070e1d1a589c4550f3d2c4616482cb039a2c42522c36d14892c463988af296032c0424a8515892e1452587c233002608da061c0c301aa0032586c375159d24ae459871b113918fe40b863f11491ebe1e8892a892f125422084968a2b1cd43d785148e431c8444e4b0b88ee19aa584c17906e60ec2583c2a506e20eba582c86916071c744594b0188ee13b424a4aff8a6e03c257ecab5105d2bee0ac815b0e050e16365853b07092be61ba8702870b0e143814af787ae17ec2d94a87838e2a1a2ecc3ed0c8e176257ac53b01e12bce1be837f0e6d2bc6230872b0f4d2bbe365837513052bb630a865695d70a5c1124ae98d96260a573c98310792b9605880b711952b8e282850b0f492b860c181c1039a2a8256fc45f08b609724c1c6a713052b7639b879507e52b6e2be85ca95b317dc1e28a0695af06d4345425d8a6a14ec48c403d807a05fc08b41ad84ba16140d6464388f2125231dc6430c7610da56ac0b505dd2b4e03787c70c992b462988572959f0a9c1d74acd8a621c4a560c205037e08d2476c8ed07e928f63548308932b1ac432885d88f6f19bc34084aa848b080c18680dd025a0914097453f8d7e29441d883af0dd2056c276853f01061d3c3db497d8ce225f24c0c2bb130122ee26384c90d6e0fea3e7c6930b1a1a2a3e6c6931175115616482cb0e61114622a8451095d012e02580988f97160433547c58d2616ea3dcc66f0d0212b23dac6750d1212ba2f0c2c5061517762ee86790bc11eb652787310ed61e7c31581d88f471abc560478b8daa28f239cc78b0e711de63c587788ecb1e2c3b2475f8f161d7a3abc78b0ead10be3da842e80df1ed403740058f6a0012399c7c50e651dce3e587728eb71f2c3ad47558f961d523cac7cb0f2916263e785888ea71f3c4ca472d8f9e1cb23a6c7cf0f591d263e787528e8b1f343a245898f721622217c7a3085d01be3a6806e8e8b1d1403747378e9201ba002c73700091cce39980048e731ce40024a79866229e245fc6af117d23662f588d8942f148450b4a3d890228f24dfc4e1137d26e62f389b892ff0b7c4bf49a1859a268249bc32d126d273634989cc939f1a3c4e74acb8afa1722564c8550bda212a563c6590dd12b1638f8ac38a9215ca560c47501ce12ea3a5c74b00dd2afe38f889c957b1a744594abb85960b240e68730957302d452e4ab78cf219b42dd4ab5816a237a48bc42f122e1ec2396c72d00092ace025825095630f142054aaf841a08d2556c7fd155717d44524aa98a1a1b92391c5590e450a3e04a828e954f163c0dd4aa58cce168a3cdc6bf0dc91ca600281d90e521f343b54633885e1e6c3e687bb0c65175e2eb83249547199c1784aa181622352132c26503751e7628689508ec7190431c84368e5f04e4002872f0ec51e06217864d0f3a1f3c3e047698f021f143b44a9f83ba003254ec6bb02020c7a27ac4f509e61c4a54dc0fb098d2a6602b8134952f073c4524a95816a2962247c48f09252a3e547806e9527162c35b85e2952307ac006418580de0614547c7450f9a1d9a51aca35151b21a42a5c35f102d1336328871081f303e42a584c7898e19ec266476d8f9e1db2545c0350259)) (q (ReplayFast.packedGroup 6 0x330c2fd8529132a10da66cc6a11125335e3ff887b114e283c4444cd58a06054a667cccf115d334e1418bc699a3080c1b6831a999f1aac44b4bcb86da2632543c6590cba2f2a538ca71150e1f9a666c56709da150a614c2eb0cba2a5c17643d988fe330a028c05107b230a2665c9b10991275e49989d6999330643d6c1c50f59282605a8a08804707ac12a8027004612a2663c3c114912dfe253802f0955258e25384ab12c62dfa178c65d095602b41784cc5815e1ce2661c4d30f9933064528879141e221a65fc4ab005e262a31fc63f116132f61ed84a89977158c21e8564889f113c4444cb986ea0ec265bc2df064132d61e289f899670dbc1d749fd8d760b7c4fe4cb18406037418d4caf815e02cc39c4cad87de12e2655c1a711a932a6074872c994f14dc4d74c05980a0852652cc3f0f3d328e2818a5a9943037425f4abb9576080264fc2d706560bea64ec1c705e9326e105823694071aec5014bcd95e60aac5e64c998076115439b4c97807608e264ac01d08a9324e1538be69923060c3a745b1895e12ac2d8803108360fa2647c50d078a299a183c20d060d12d625a85ca991b31543a84c8b878a16a2644c09b0619321e1558be8990b0aac48c4c838ea60a8c155874699030b4406f830c947b0b3451e4c7f987a2b6c03b4c7d82be0442451c29f040608ca187c8a3039e20b2183c30f0cba0c1a63dc47501ce12f263cc6670cb60c2263bc0b10e5931d6220878098e7073c17a4a978ffa2a5c41745718a4a15c24f7c1e50c8227ba638c6bf130531be1628a1e95cf2b9c41f45f7914a17dc43c4c6d8cb21b9a51cc03f147128f61c18a3c98d70b1c1a182ed04e61b9a634c1d308a9319e381828d0dfd319603787c698c719fc3894c618a1e1bb262fc6bf183226d4374862b0a0e246262ecc3d063a06ec14983a8987f07340e08730951f0cbc18f41f3951e061a0f1c1e303e52e0e4d289d88d531aa45c14b638d0a2d8a618c33700a604aa4dec6bb1379243e23f890e96eb16545ba4bef8d4e30fa45ec6af11792e6e3578b9a97471ab45f74b938d562e8a0b5c1f102d527863498b9293a327444f049bd89b626f25b4c69318610b4e3618b68835b0b4c0d64ab385762aca487c68f121d30d635a8c3494171aec5054b7585ca2dd257bc58b15ed18ee31d881692831aec4a04c458d7631124cac5911329316e1d783b506e2060c39b41b7836e089262cc0cf03da0bea62bc0110ea131561e481d70b49314e00d80ba98a3112423744f782ea13dc2ab4ba3974612f2627c6790cda16d20b5c60107be05ac61585b6989b087435c8b9498970e3416f831c956707ac55949d18c0227424e1c60113853126062800c988f035c5244b958bfa2e5254eca73153a01da56dc2df04360e6418e45e98bd22b6a622c48701fe133a22fc45f0ac9310e60c8bd69883117c2074c3f8a6e260c33084b8987b0c840b8831c98771afc37f4c3986d6202261bc48311821a2417d4c3193920f94618858d089f14ac28f8436858312b4255844f07d1095e1298257058130d610d83a3063930ce129802504b127c617089f09863272406b8c2f8d0a12ba5a9cb53097905ae02883df084d02a6054816a985b1a941be864b0e0130ae226847088c31e9c2304c2987ee10a258ac6a9162a1d1c29d87028353060c1d6833f035209fc46a4c27830227fa0b5c16b0209309606684e1095100e60598039022d243e268890e9847151c36d8712973f2e7c0064c2185c208841904c1f825e008c0994c1d80120892551c2e10019283e2fb8aa284af094c048825692830b8c507493383e224ca18dc9410635306e1f786a70a6e171c32f86fe96631a741bd8702852f0a4c14b81ba94231b6c3598b3088af115c5084c198d8218943734c178c5a07543724c15858a239a5a8c57f16a10c8e34084ae857f0cdc15f82b714e601dc07b8322982703cc4934c1181f61aec26a890c98171ac46054c0f83aa18b4606c2ed0cc61b9a5adc6b916b5302e32983950e212586198896098130cc407b813282cb04d40b28130980f0a0c2b38563010e058c39b4c058ee61cda464c68f1191300e14282810b9130061708bff809a00325fec21d0d720cc418e4bfb86421a2449448e18cce23825fcc2ed0cce16925fbc1c50e612fd62c5868d0b652dde1fb8b7693371a4c4cd4bf3810201f42b24bf196a612e25f7c9d9041a199c2e44be986ee0de43a787450efe2fa4283850f0f4a2fb61578beb8d8218a43734be98e8a1dfc37486ed0d821b0c48c862f055d2f9e0c083b497cb0b1456a4be387de12fa5f0c209040a23525e5c2ef17961ba25efc0d912212d365a6811497bb0dec354894484570b1411583ae97b703342544bd98a0e1b0c3744bd78dd21b9c22285070f3d08ae184822b05d92f562ad86e8934717dc0e783c513462d7a5e9c3af076a2e441bb8bd1830624625e7c2ad179b060c1da4bcb815a140c2554bc985ea0bb40598454978f1d1c39b872d08aa02bc17746e5954a0bb22d0c6e50b412a8e1e28aa2978b0df41bf891897870bd455d82ee9783008c0168256977f026c0764bbd8eb603b2372c65f0dc907ce0f9800c977714dc29c878682e71a1433c8a0a82070b8435c82210649029626584c502e602940814bb9819e00325dbc4c70996292c344817515392ed606984aa94470b0c5114ba78d8e) (q (ReplayFast.packedGroup 6 0x345b282bb12c515c656a888a8577156449542558a92134447b847f00a2087445d80ff0202008c38c83a314d60c4c46182bb156615c400680931311008e29286530ba201dc46182bb0ae2008c049800d03ba0952226cab9110e11344ac454f8c6e16ea234c69f0d422242226c6a319b2113455e8469108a0bc432c865d0d3608741c9832d06360c74080893505de0bb437480ad037a140c12887b5004e262a234c6a3108a1a6c1788abd089a3364351870b11620cb410e839306360c74341867500a211fc38e84690e26153c26088cd12c51ee610e8c3313151c2e2fe858b13921c2c1b188468e1708741c9832d13160c72226c8690d3e113445544c38db21f3a226c6a3108a113417882290cb21974261869305de02cc05782ed0dce1ba444e8a630e15130e55e8cd9089a227417882290cb219740c084c305de0ed405980af05da1b9c37482750e17141c66488a489870bc410e847f0d3617f42c58b951192176c34186d90db61c2c52e89cb064a02b426187b880a3087423f84d316ca0fdc2ff84c50bbe26542a78593001a014421b48c98bfa162c4e488c8889b1a7c66c844d115523264c5868a889b1a8c422865d089a0bb445888a503aa210e1b588168ba722942f98878889b0bc410e8abd02121a6c2fe858b13b61a4c4e485db1316194452e8a11015a272c2268a46894f1104204444d8916233c22742f18ffa0bc41d5869b130a129c55e871f089a1a7c3518a350ba60e4c54188431076152428c883991ba1b64328870e8ba70eac51a871f0d36308c66c898d0db2257a226c2f1157a11341c98a68889b0bc44c28abd0d3e174c41c80b5089a221241cc2f1130a2af434f871f19b2263436e89ef089b26141788abd0e3e11342e98cd90a9219dc3298cc111ca2cca2e9c71f0d36308c66c8549131a19dc36c84370d02152438f84d11072174c32988e488d31b644a3444d894e261417883ab157a1c7c35188c90db21b6c226870d07260e5c1ca8a83086e01dc472883908d220ec51a8574889b2af446486db0db2129c4c282f10756113451a895f91ba221a226c2f1130a2af466c88c90db61b6436e866f0d061a8c34f869b12be02d44f7844d108927be46f8854889b1c7c2a486770ca62394595844d086d257e4af871f0a9219dc442883b086e194c22688e50ae9257e26889cb1751232635182f1157a23241c9884491930bc44c28abd0e3e263466c45d3898a15bc23283fa894f2614178869b094e2af438f869f0d421a8c2e98847115a22541c98549131a308c33b86810db2194c21b88e5107229f466b483989a2285a2e9c6a30e3e1b4466c8549121e26341c98397072a210441d8a0f11ca01dc41c846b09ae15da253c65d157a2b54253444d88d21134224807712d204042e98324894f1a84464866f0d021b4436c86db1112225421b89cb09a2148425348c98e3e1a8c35088c9108e2cd444a48c98e3e1a8c464890f131a0e4c41d48c98e3e1a8434d887f1506257c46483930c6e308c21b499d8a4611fc268868b197e2ea24c2cab902122af44c286dd15fa30a455e89850db21b6c36e86d10d0219bc33f89ef0db21b6c4e586dd10ae1a0433788df12a202b44ce49ef9396216421b844f095e035c062800d13de278c40c4985910e30a4661869f11561a4c35186a10212196434d858b130a224c23f868b108a0b8c170800d07ca035c5a286e89987311c178495f8d2614a431e895e928f19444a3451d9156162c2fd899b1126246c23f851d1985311e1b188b0968b140c5234a8787c219042db490f8e36243a53ec4d714f90bc655c82f1168a1a84175865d1126221c23f84d1150e0bb43498a96968b0bc455e8b4511623364443890f8a921344291890f029615ca5a2c71b11612b1e110891485e30bc452bc65d14932b5444342f18ffa0bc461448ed87ba12a2178c6a30d421a7c1788abd0cb2197434d869311da218c44d883f111a162c23f8a4910a20bbc05980af02aa2cec5838b4491db2af4476886894931b7452b48ed8d261a8434f81811492311c456887711222b1c23f850311d9311e0c08a490d261a8c350848b0d36162c449847f198e140c5638c470d161b642274cc788fe060434986a30d3623b4663868b14221b6452e80ad139612ba476c6a10d3e19742fc8041076a0bbc15682a5015a12bc1d881150782057c476840a998f1a4c41c82e105c600341f280d7095d311e2cc884705c20b8c50c800d10320f940fb863f0f89295e16f868a94931a4c350869f07b62924456889108fe134c66184ad0a0602b452c4a498b3217ec2c5899b130a0ed4153863e930b19642fd858b11ea266a178c7fd05e2256634f88aa85e3227455e82f112b221a408482eb0cb62aac43c8c27015a229454b8cc70b49256608486a30d421a3c368869b0b16256441f888d08fe1a2c17082e3001a0f94623495990d2162c350868f0da21a6c449847f0d1604243518879108a309c17082e3015a00341f28a48861f17e443c42f18ffa1a3c1758cd908fe134c34f895910ce226c4c2830f05e126160c084d308fe1a3c34d83db198612b428180ad14ad25663518abd19b2134c23f868f0d360fdc4ac88f701ba153c66d8cdd130a22640e782f18a5a0bc266ec68f0da21a6c4328837039e0bc429484370ca216442f183150d1526160c08111015a261266dc3f708fe) (ReplayFast.packedGroup 6 0xec465c82ad06fe213c56e89ee820305ec0c18add13de213c39b89bb0202237a4f7c537176126b629b898317de29ec2b086c70d920fcc21d8b8493470b2c07649738a0e143c30687808fab0a9c119471b934625cc4f783530e3620cc3f4883110061afc52d86e71432141c287855b0c5205ec0c18c6712311c6e1a987d5100221f445a881b0bf2297c5f582a7038e23a411c85070a1e1c6c3cf47d586a616fc50b84d5135a1ffc3fa87e70d7e296c5f585370a0e143c3ea49ad86a61ae42df8b4b148e0a9c47483b50cd205ec0c189ad14b62fac50ec5070a1e24624d6cb4b10f622544d6853714e9285e3f98889101a1afc52d8a1917d6141c2878a1693df28744f78832943b16fc45989d109aa292435f8a5b136a141c2878a571502287461d4a5786ea32e42ad8a5094932254577885893a327443f94a45948a26d2523c819101e1afc52d89b50a6e2db4522c5070a1e287630687d4942f156c3ea497393460dac1ab89db12e620ca4edc99913b620024ccc999131b274426a8a0f13c60a9c0e3884b131a17e464b4a0f901e2bbc40349ef903e209426a89df95de209a4edc7f30fda135457787f493a3213416386cb06ea32e44dd88df06820ebc0e6810293471ae424584e501f625644de883310020f0e43e88b51346143453386ed07861ba24decb4f10621ffc43d8b4b135a21640d4c2c70d960dd465c89bb11be0ebc0e681a8935b0b7c1a98819054e071c50c88e905e205ec0c18c9892b30dac1ab8959106620044ccc81b13c6216a4acc95912e71fa458c881e92b325643f687e7058e1b2c1ba89bb067e09bc1d7495992e62d2c4c68cb913760e144ac88de931b1c7c40343c38d821b0c52f83c30c6525ce0e680b705e912661e281cf0931160635c8c20893316942478ad90afe1604572448f878a123c24c495f82f6158a4acc18303822a8249dc91b1149249e4b082fb0bfe1a5c27248bb81960d3c17d83a9004a01c402c4839969e1fca3eacc670f021bfa3d4c1210e191c7e0e382a716960ebc1da837f03061cdc22a82ec8e3b0b7c07989988e3700ec22a41a9816206a2094c1290e1b064c49e4709890e03fc05589b118891b46171848701fe332c055469b8652087416b859303be317232ec00b158d067e493813101a2262c048c9730019008e34f88ab0d4621140118abd0d36024410e8cd90a921c6c07d833109b22fea09ec13d0155008e351884519b22af40118091043a067c1c9832d063603ec3f1465b881626b4021419f8e361a6c66c80fb0cba0244198821d12820c8433a868905c226f42e886d10ba621a41988abd073a0db432d8887033e215a32dc21d157a2204439800d11320f14535865b1566075440846d181f613545cf45d18cea1a1c10e85d11315024604887fc8cbb1c6c66c80fb012227043fe419f8cb2197417780b701620ebc1d881a905d9040e04e81a881232af435080230d36040c368871f01220e4c3f1832f0e12224a048c09102062af4368871f07561a8c011869b15061f54423854909b2067c5628a3510762df441c470981f6263426c89588da31a8c422871b0122040c55e869b07260cbc66c80fb151e24ec36888870cb219744748b6716be0d7c40c46d181f613544ef44f5943a205a048c6a319b21c6c4228abd02061c743688c0b0cba1a6c1c980fb065e23ac0488a1b0255040e011810319b213d426c87e289eb1c2466c81030d421a7c32c865d0e36135426d888709ea227c43985f905de22ec37386e90f261ea4222849107ea10244d6846289eb040c384871b19b213543868886820721a44af871b09ea040c534492987ae10da081c69b157a33642a480fb020624a426386890d02175c1ce8a6b00f2221c4e8885689eb13d44afc229185124864748c3889eb13d444e87090e1b257c45847098cba23a44214049819201240c9812c89eb3364443871b0d461a6c55e8845020711fc4db86930b1603ec264898b0d161b64384870d09ea040c49049b78d2626da4e8c6590cba055458388bb0e8d24ee19788eb044624ea338c331043a19c44c5832093830cc410e831a936f0f944e04553843a0afa27ac693095a12ac27a89ca899b1b642664091877e1c4c0488552933b087415f825893130f940fb87c48117022c0a94027804e0b024c2c4d5130d25ae243800c92c702743a8495f8cb22d7a4acc6830d020c7c38684c8928f14b45ed49118db6272a487c0c9001923de5358a7891cb08644b548dd83e2018401948cd8f9e272a45dc65d05de0bb400d80b11685196e32d85a48f6b01543da41a982f606a23dcc05500ed1ed60c981348e37008c3f14671809a0cc410e831b06421ee45e0828f025517462fe89d0889b013460f8131051e00b412842f1875e291411842bb8c1a2d5a12acccf0d4a1a9c4484101816230fa011c02312b10146368871b0e1d008e5348a570ba21a4c339866f157a0aec178821d089a1a6c66c854909a2014449488f701fe040433885d31162095422682f118da008c53188128ce31a6c1788abd043a0aec2e886710d263364226866f0bb6179445888a504ab305c12a88168e17178c4db85da8ba33364226865d05de11fc26880ad12210aee32e82bb14921a84226890f112515c632885910bc50aee34e89f50d3a19742b8869d0d42225c22682f10d36148c34784d108fe26745bf88c90b26)))) (q (q (ReplayFast.packedGroup 6 0x2bae5a1848b15d620e641c87fe968704045a18aef16af0d3c42b4b43804204045a1836916ae225444886bf185a296c50b850f0a0e26f41b2880e96af040419582d70d7603ec26a831f11120db452d8a511693156c1d84b4382022bac5a184b3169e0d3c5244b4395d6040419582d7169e225435d80fb063e0db41d7836516492bae1b48100957b0b7c65b8aeb063d0f0e5a788ac8203008408481010786208443687ef10c6219c4358b4f10be13542708861168621724b9c08503090f0e1e1889c90670ebc1d882ad03e50f0e080802105fa04241e18833105a1fa441885ef12e6209c29b8c7106fe291c41284e110460fbc25c8a39097e11f45de8af2948f14344934973906213545a788248787040401082fd02120f0c40087fb0ffe285c35f8b4f0fe6135427087f50fe214dc5b683ef0c9212fc3adcbd70e3f1d6c05143c38202008417e81090786291c38f88af112e222c2f7871b09c221f41f784b9097a28e429c80a30eba1d2c152820b075e0a342e6471f804204041e18a4705fa042459a84e114da042417e8021148e2cd4270871f157a22444b988ac957b09b40848abd136a296c5a58a170a1e295c2838b4506a62a025a2cc3b0c9218cc48c81cf055a2fcc11c4abd912a2d0c43d471f957a21dc40a82a7038e325c38f4abd942e2d2c55e8a5b0a0e143c4de880f10162d0e29b871b19592af644a88190a6e1c6c55e4b35910a222443f86bf14b614dc38d8a1716da143c28384bb0c922cce3a987590145291e59988b5112e2d7c2868a590cc61b043618a7b148e1bb2599c48b05fa04245a788ad112a292429a853714262cae1a988188787040426a83c31116222452d89d11696285c2878507137a2bf61a9880c937b2fac5e88a188787136c08083c30202136c07d86bb137903b63a5875d01d904060808afc96332db42e1866a95fb30e43f7882113c60d5c4244af1963a221a080c10111392b961538acf038e28645a5837f04722b8603e81f2820304044594ad995de207a569c2f504720b241658c56933311d429b89830e0a1b1c364864b15a62632080c10100420bf40848ad909c20dac4cc87fb0fd21fc43fa87e707de14dc50984be933313842458357141e2664586881e931b0ecc65d898d054a0fbc3c04ad982020d5c1d48021158e2bbc42b4ad382f6060c55c4ac7904e21fc448884f0d9626ec1c28cb911be30b45704ac5909a284c58e4abd942612ea55ccba70e96125c3ae8bbe9427285c051875d0eb62f345094a8f85560ed2509ca170e0a0ec432581830e9526361d98cbb0aca0ab4578492786fe14dc5098b1d0ac62efc0c1875b15e5040626a810112b21fca080c35709b613544ac836b131a2092010c6b90202008410e8b7b01e6230435c821d16f6048c08e80fb06560b5c4934a6986da0ec252ec537163914d644a8ca711110ea63fa8aef0fd90086434810114d214d4111820302020da4065832b05ae008440088b507521f542708a5c8fab139443e86970bf20bec1b281bd0faa206a1d4c369116a1ae419582d70f5203ec26a84db0752222c43e8695191e22a2010c10100422a3c270836906560b5c35c834f14922a841b68375063e2a04427884d1567037458e4aa18d7e31c45af887e951f008429a8221044604041b486b906560b5c3d480cb09ca1a5c17d834f06ca0ea4079800d03f222ee5248a0f12ae223c57788528753032c19582d7063e22ec09540218a6a088c08083690d720cac16b87a9019603ec26d831f02560d3c1d4836500e205b402c802102a6140c53aca5b0ffe216458688188a6b040429a8a6991421fdc1a787a1161a214229ac10105ae0cac35c831d06da14d42c0880094bb222c1a7879d10b516061b28acf103514d635c810105ae0cac18e8b7b01f630f41b485bf06da0d3c1b28a490752283c35f89b514a2296c13e8beb0e02111429a8780820321a444e8101105e160445949638a6e2c7457780dd196e207a2bfc66b06820d0c2bf83711692097a2c0c95b0662087435c81090b0213941fc848b172a29744b1853715de214c42585f314be198c32f866105de0bb462a84bb038a026c3a84a5f8a6e087435c89830dfe0db4323831d0d0e1c2a4b1c84f111e0b1c36583751376237c1a081c50036258a52ec6b9043a256c1fc8b950662042416f8cb7063a048c1b685d3075e0a7c12881bd05da0bd4331866705920b2c4c18871191a223a4adc331043a1ae402b85ff12c209640de829f05da0ebc1618a008b030cc410e86b901f625044e083210b020db416183b105de05dc056874d97fe04aa28bc0a30eb21d743a6874b18ce1afc36485168e3719a423e82ef05da07340e0875082530484094410190d2040444e46138d8e2b4a080c5bf05fa042438d83ff09b6138408088330fd2209c412853708ea27bc58e83f30f261e643af861312b605ec0c18b4b15b9256e2b18cbb0a0a1d4a309c6c716da260c309837f175619aa080c71b09c2136c1ff85bf05fa0424080895b100222d4445850d16be2964533899f0dda1b043618a478162110c65282ec92b7285c4ad887f0fe622244b9c5371696296c4da89731875256e5a7895b1129040638d88b309c2221c50b84db07fe16fc17e810902021fd44adc53713de2c741f9895b0145285e1bf8b8e81472efc07680a305dd040626d83ff0b7e2d2c1ab8101076a) (q (ReplayFast.packedGroup 6 0x1044081857d0bce172a081c10310a50a5e2db85b90ec6154420a417582ea0a5c5388410852f1a342dc417590321ffc4f1885880cf16fc02c80fb1416131c3398473090a26c4033841114e20dac3ff81cf114d05b65a786bb02ea05b426484150d0a11cc2428067052e0dac3ff8347914e073c0fd429794e207ea0fbc2df07360c94101835306ae20643ff82a7038e08c20a6c0210b7e0164007804f036e1aec36880fb06561ee41a3898b001a087c19282970b1e2a5a007c1b7004216fc02c86bb0da203ec245812d02ee06240c98077001e00344c5821f064a0a5c342858f099214c42ab843107d610ac22c8564801f05dc5a78cb9001e1fb442c8a1912e1003e0bb814d06a62d3c0078a7103ee0e661ab87fe83ef17bc50c81f7102505361ef814d006506de01085bf00b21aec36880fb037a06dc0278347131600340d78325073606f40fd4347809e03ec35d87b91316003410f8325073207ee4dd8856836f16fc02c86bb0da203ec195812d02ee06240c9807719721aec5a781b71316003410f83250732215a0dbc6bb006210ac22c85650a6213243428673036e07ec1a9836b10b106de61585b282e716fc02c80fb0d760fb45058173141a292c26386890ce611cc242807500e206244d884f7025a0c9401a804f040608940db81af068e019c31a8411937618143f685eb10a5019e2dc85b507820f5c3b1849300ce3352032c0210b7e016435d86d101f6019401a804f083e105c5058173141a292c26386890ce612140068075136213dc1928203036e06bc1a385e5169e1044302863582062ecc3f641038206237a302c9bb046a1fb2208c5bb123622c2032c0210b7e016435d86d101f604b40bb8189032601dc032898b001a087c534832480cb05dc03241f78afa2d3c4dc85c7124a19241e586350f7a1eec22a872b0d922c2a032c6bb149610440fb803300ca208a0fbc5bf0c0a07dc411cb1b0ff9016607d86bb07f6282c52584c70d1201d4038818909ee04b41928c1d00b112f623e809b0979008601088b2900307744c082508ee30fbc43c4021804222720b5c3b1075e020c15181f281db0f7c46e816a81231cb43b88210804321a404880ed004203ec079811d02011f5652d889482030b5c1988369020107a6577884c8203230417d8695069e0d9445d40218122040407680211002015c1a7833101960da43d4812b14920624528836d0fa90406048802105ae03b419884e50d2e034c17d81e903de0da41a788ba804303b401084db07f60b5c06581008eab12e433086650e0633442e54091812221a21c2c04d01921ea44d4812a84bb19245b64091812203b41148021021221b449c838501ba03ec5c2845f0a6e225444886bf0dce296c222855b076a30b412e82ab0e9b0d4c407425d8a7601bc12e878317d9117e22f882d10462f8c413445f88be22b438ec6bf14b6291461d445f88be12ec25f86690cc211f41f786ff10f619245eb82ed05de1d54629445f912a21c435f8a5b187630b450b850f0a0e192448c818308bd0e16436809101da00841fd838509ca264c29b8895019a296c2ad8cb90762213c1b6871d0e99264e17e810913261cee57c8581115e292450b89b514b630ec05184450a0e192439d4993866203343d4897f0e3a264c3a6c3310f5224fc3ea81890e990e165598531070921b6048802110da037407d893906ae2e1657c8a810a6e2b244134af98b022be4381837510962f8c4274af98cc21b2c25d884e90db024449c886d0a6e14c401083fb01da2acc413835715022b2616382ef05da040e00d82c706ea1b2c1a08cb902060eba559c3310d76133c4a6868914620402436c021115600841fd809101da0cc41c284e50d1e033429687a906ae21b4171891d02761f541b687030d96212c559884e90db0cc406687a910da04ac0bb818919721f54425884f06da2ace1f78bee90db0cc401a804d001a24fc4a6836d0cf61c0c25786cb0782212c4278ac908170fbc20547a980a6064c095438586621aec26a894d1462040416f8385109902463d4809109b6228429b8ab310d922865a7889490db03b402b84db06622be443688a1025521b61988a3110da24fa57cc057066225fc57c8a31135604aa57cc93f06da29444584aeb94ba22424efc80113bd2a8e1f885cc93bf2c7444947a98122136c01082fd02121ea41ba835710aa207c4278a8108ea12ec509897186d6201a3d4c09109b60d5c3d448af93be207a450c19303121f54436c36d0f531ea4400c53711251f564b8831a8f531c0c36588568123008404880ec8e1305dc1d840918916139407d83310e1202f40648aa30d760242384c48b09ca03ec1fd810105c60b840068331009a04ac0bb8193031201dc10d8a690635160642a83858d962be2080c0fb0d760cc419087a90e1208643a640ed80420e14457880110da040419582d705fa2bac4458369116a135444b84e110fa0fbc06985ef114204242c0834f0faa0d9442d820b10361b141b980ed17aa2862575c385114204041b488b50a1a22d437486c5069e216a1c2c02115d6219c43187ef02022e1442f84d509c2218442e8385069e21221c2c5ef1836192c29b83ef05fa04241c280ed897212fc51c847d01d92e16575886302022df61b48b67969e21aa5a1c1e700192bae44e8b4302022bac3f984d516cb1fd4577834f0fd9) (ReplayFast.packedGroup 6 0x6a429b8aef06ae213458e80dd07872534487813083530d5c0d443a9801e00840db80ed073320ac564835710a5097619880fb00b2253448740ed8662015c1a3860111ca003412e80c907fa03b21a3c0f3017a04c2178c53715de2b14403425d946201620f4c5ed07de05d20dbc36b0042003c19883fb029a042417e8357115e06a429b8581035214dc577880714262e120d4cac9109d05d66508754829b03ec5db400f913a003c4344067809201da007c00f0196019c007814d0ffe2d3c06687f2829b019c3f48ac906ae1fb2033c00f0196019a051c3c31109019e00780ad036e20ba007c02100ce003c16b832b02e62d92007c067001e028c3fa8537029a1c743ff414d80ce028c081c3570751028e03387e900422b243f683570ffe2d3c52d87f30a0611fc255869306a61fe460787e680cb07e40f3806480cf019c01080a305ae0cac0b9836914920b5c5a78a5b0a06040c34b84a905f612ac1b2803109062d0c45d410395420dd442640a380ce0bf40848175115e028c5248a1703d2296c2878a571502213c38d8bcf0a2e12ea051c06702ea22bc010810901460974347852d13c623a42558a81109e0b0c33d814c8147040c17e8a1716962f3c0d48a81109e1d2c4d7875d014505d6033800f00421aec07d817503d2040c23f84c90a620bc440f8b3f10610bc635d80fb08fe1324298890d07da2d2c50b858116ee0bc428184ab0d260d1c52b884b10a6317c2fb8a3885e3296c10fcac910b107a65a78859035220c20bac021130e019c4ac810393a22092033c34f020614dc007802106ae05d441886bf18e2319c1bf83531062200c4da806714b505d608482fd03d21ae416f83530a6e0bf40848a1702ea05360a688e901ba2e620bac53710321afc5a789b502ea30ea0f4c537105a0f0c45681b98d7e26d461d8a1702eb1c6c306875b097505b606e8af08207040c1ab8831142e2d2c4da8a5b0a0e11144de83531005040e0078357020622544da8a5b142e2d2c2838445137a1d32081c2df00421aec07d8103029a2cac5a78a5b0a062bf4254890d08fe0f041fb84ab0d260d4c4098a710bee049e47085a4820722b41a989b514b6285c5a5881500cf141c22289bc801f2274007886880cb254c00640598d7603ec5db817302620bc41fd400f80b203340328059001e16fc01080670732049c33a817280cf019402c848b0b7e0084347812706d205d4457406580b20334010800f05be05cc02c835700ca1fd40fb87fe80cb0d3c01082df02e6019403381f71061019e01082df02e6019429b848b0212019c06e81b880cb17bc245810902da209a02cc05900ca032c081406586ae0164007802105fa04240f48065083e0424065841483d30b7c2df86bb01f62edc65b831f157a0fec10f836d07361ee4384813280b3003c0108413082e1044010805905ae05cc22c81e910fd11665a78a488823008400784130822105e17e810905be05cc03282df02e6105c20fc87f03ee222220bc2df02e60bf4084834f082b209c4188a4718e101962df8065166a1fca032cb4f114201943ff4413801e104c1ab836900b316fc010881f15de01644134413801e0d5c208c9d105d616fc01082fd021201641d48065158d016607d805902e604c4178c04f131505ce35d80fb02d304c4097808f1279003e0078868824f03ec0b4400f801e0cac0b9812705e2033441242f1819a2742093c173001e0cac2df8021024e209440f837515de209c35d80fb08fe05a4264868f0a622944418412782e6003c010812705e21fb43f987ff03ee0dd43fa86bb01f611fc264853114a10bc601089d1073203ec17843999492296c52b81f7109d0bc62df81690d260d1c52d8a5710ad0a5e0e789ba824f05cc0078021024e03ec0bac3a90bde2744084817504b9049e0b9800f0b7e008409387f30d1e05a41d4412782e6003c01085ef024e09744e841698d76243423f83fb099212ac25684f30826155c0b4812c84bb261c1b58a0e82e70cac0b9882e844b1b5c347868a82e705cc3fe41f78d7e14dc52d850f0a0e30b461d8a170c9224640c183b5039b021c2b2417382e602b40dbcb4b142e0bbc17a82c9059607343968bcf0e8d05ce007817301f606da0dcc71b097506de1ab85ef021205b60ba835302d905d615381c715a623a20b9c00f06ae019e16f802106a617bc093806702d9049e15381c71432049c11c416d942e2d2c2f78819101e1afc52d86e70a6e11142838b4480cf1aec033814d854e071c50c82f1024f05dc5454067942e2d2c2f78819101a1afc52d86e708fe11142838a551689003e007832b00ce040e41780ad11be215a033c067169e0e62033c06706560d5c5a7883080cf2d3c0078357015a0d4c64e8818801f21a4007832b15de2d3c0818b4f0a6e2c7417e81091426019c032c9ef0a6e2c7423a899906fe0df449380650a1614140938bf31572097448c41278a0a142c2f783ef0a6e08e411b81cf039a171437f86c715c61e7c3af878f177e1eba081c81f06ae20c2033c7e706d61ffa032c37f055a1c7c579400f9126003c195882e801f00840328173020600842df8059001e013c4c5814d00aa049c0db80fb02da019a081c0210b7e0164007804f1316053409381b70736019e2df86bb01f600d45a781f700ea008402c8055009e0c9410182250372019c2098175052e))) (q (ReplayFast.packedGroup 6 0x3b61bd81ff01d9121656483571069116600782f1027a107c22c87eb0ffe117e35f837b14b62d24598445988fe08ac226c8470d7e033422688410bea073c47086e70c4a2f5c17682f5192a1692226c6930853328c255441f85e204f44c3422b86f608aa20bc47508f203ba20ac0b10c85104610685ef0b9a23bc1f68ba485e30bc443443dd841a2b2a1e1c49116a216921d4c20d14790d160378783055d0bc617882cf068a0dec1a7836514ea0ec42ad839b86f629441cccb8916610d161b482f1868a20e41a282cf06f60acc17843458ffa0b3c1bd836b04560ebc1538802859f003c42240a3817a028a0c4c28b031107de34885fb0b16259a0d4c17b192105b62de8700827b003c09e883f0fee06a4431413d90d205b426a800f03ee04f40dcc7eb0fea1ffc29b82ce827b06e409e83450a6e0dec0ff8347917e260c5f789a50e0a1b1c364834706110d1626a8892827b135441e8aef027906e626a848b03720d1429b8399059e20c21ccc34506f614dc59886610d8e1b240ff8bdd117e12e43828347841206240c1898c868b0dec26a822b104d06e6084883d103a211c29b81b885cf296c28784bb142e145a0fbc36902da1384245835706d607dc4ed8ad883ef138426a848b13b6209a015c02b07d105b60b68863001e20fc3fb81a986f607dc115882882db1ff40b681a9001e20dc1c182e710910c1e2b189730ac10b9e42f835716cd028e17380a2835305b442f8b7d035105b60b6800f029a0dec41d8b4f06ae211a0b6c16d0351028e07a80a2859f1afc59841a9801e042416788371042217c542830707fe136c43089ef07e61e543e181a8860f25141048203150a219c2f0885f09ca21742fc849910ca0c1c43586bf0a1a2aa4528870102c218343238adf1526159c1f68a3903090c1e1628920859f003c167883b05e308ac41242cf92b20ace5a788b0851f0b9c051425d888a16a20ffc20d0bde2e0c1838c79151107de56787a0839b020c0e641a98a6e260c4d287050d8e0c24104864c832727bc4c183f30d8e1b244d687930a161d4a0c4cb310c261c120b6c36906ca0ebc153880d169e20620b2c66b0df61722076c5ef06f603b20a6c37b06ea20d20a5c37b06ea04f61a7883482630f1449240ed841a27641838ba305a22694325853b01de1d643ae82cf0e960ab458740a3890e04f202cc2c1006212b201ac01b034e1d42007c00f1165008616b8331020203b4098400f90d2028c16b800f0662008402c804d00a6040401a86b9043a2dec63f80f30d360032080c057009a034c34b82fb03be07bc48482c0806b003c05182d70662008401a867b020202fc07980ab028604ba080c66d06620b5c46080cb05f500d6007805900a6028c16b8331004200d405f80f3127a04ba01ac021001e0cc402c805707f6053401a80a30296040444d888110e6223444c85e707de2ac2080c04d066200344a6811b0201052e02682d7066207bc0a5405981460b5c0078331004203b4098805906620b5c35c821d063a03b44608251051e032c09a413181a61a5c17d8c59116d0166010800f0146016435d889d1126221c29b8331163a0374065813080b300840078331014603b402c889d1126221c5778b4f10ae0d444584059866203ec02c894d1771052e006821913e2163c62e8345037503b605f80f30261028e44e886902ca003c01080a302da03b435c8331019a0f0c06e82f1043a1ae444a882714b60974281855b12fa30ec323870a81db0cc41cc80ed01ba0bc2076c21d0d720cc40d440a382ca07fc007802101da19b433d80a3019a12ac25685030a3e052c02680570582272c0c480dd01e60c645c2800d03c22dd20c4c9930a6e1f520a5c67b0cda03342558331029e04d2051c16503fe003c198802105fa04241cc85370146014c02b873b032603744bf807703120e6c097893f1461028e0b281ff0732052c06e81f70145064e1cc853708be2bac0f483a88297003c1988021029503b60b281ff001e0cc401083470786037407b80ed00a6015c03b8adb170903b61e180f701e603740668331026a064c03b821b15b62e1407688bb10020acc5488250878703341988131025e1ea4026898b12790d1e1cc85370662028c0f483a900ae0d1c06e81f783ee14d21d4c87b169e21ba1ccc8a110fd07fe00780210d7607fa0b2c16510d10d1e198834707850bc629b84bb0cc2297a149c5fd1266258212ecac9109e0ec416f8a0082cb0084007816502da087435c8331112614dc52f8661097603740d4c9c1129a0c8422688fc82db087435c833101f625044e0894d089a00320b2c1650cda003c01081ff035214dc347833104ba015c0b6866d0cea1c34099425d95de097429b829306ae1602149c3310bce0a4a12ec68d073106a60d4882683ff0cc402c80bd04b906de02b83db0c0210a20b2c1650cf600840ff86bb036e0d5c45741b7836e0bf408483a906ae0dac17843a98d76224a149c17507de0d5c42541ff819a28fa0dbcac906ae21520a5c131029604ca0b2c00f036e015c1d48599066200841a3825d08220334296894706d61ed40b2813509561edc4be83dd07aa01dc3448481001a086c56d8a79086e31741478293053606f40ff86210bca188c4a383c10b5110461988057068e104441388250a6e258c58e821904360374209c385001910461988057068e) (q (ReplayFast.packedGroup 6 0x14fe2fe867087bb17ac1ee453d8d4e27ba29dc6b90aa514d6170865c899b008c52140ab85c602aa24cc4e11739117e19a8c5888bb1a4c4894453833630c220fc0230bc1101e34a841e806b1a3401a437f8d621332115c6b10ae107ce2cc863e8057114c015413b816203f616582ee80cf019c45840f98d520ec4468813b144d019e033822901fa20bc4da8a5b0a2203e405a82ef0cd20b2416582f513f2167c00f82dd0e5103e6033822901f21afc00a87e3032e03f44178a5b0a12144428189b500ce1bdc1d5872506da0dd41bd837f03e6215c422889305be0cc422688ab04561bfc298857309c621e422f8cb108b908ae37e860d166626ba0f9c36d06ea0dec42b89fd108903f603382290a7603e635f8701002a156407c83af050a14fa07cca5b0a12144435f8a510e020ebc1d8853d050a0ecc041834480cf019c45840a38d8e1b24330840680cf14d43fe806703e6019c3fe86bf002a156407e40678a6a1ff41ba885709321bdc1d587250a6a1ff411588450d7e00542ac87e3032e15442f28aad0bde0c3c2fc88ab09c6162c35c806708ea296c2818ad10bb1019e27188ab11262d5405183f701f60884111800d01f2019a2a8cae50a9f0d4c40b40fd81fa1c0a29dc37516ad14d63fe882f069e0d9442b8b0d102d13de35d89dc89270fbc5268492885305e421441f387622d2c27b851682b7056c0f9451782f22cb228ac041046d13de55d8ad48963007c22a449996762b5458882008277055c07640fd96960ec40ad8832815703f409d80aa8923014c09a44798afa0fbc23a82fd0cd612442f48c2d05921dd20bac65f08f205d2249c57d0bd2288c335449188ea0bf40ba866b14ca14f44d14487989a22aa242c35110ad11e637c85c688ef00b4006445f83d217b41f786fd172511760f485ed07de1bf42e6445993e20032226c6b9142910a60be8746802b005444e441f83ce265a159c84706521ffa00ac6f70756122c00a82b2882f17d43134415808217e411c44078a2a28a200ac369002a20ba1e6c2890b91005600a886887672fac642439b97e604521ccc1cf038e18ca16ecbeb14b20bbc2848b12859f11dc23c813884bb2b546348200845f16342da4015801e08bc00a87db110222240c083b51592213450b88db136a097413a8afc802b08bc00780150fbe227c05a82ef0d7e2a5433482c90596142428882f513f226d400f859f08aa293c3cf876b17d618340ec870116762bca00ac2cf016a00542858a20859f2d3c3f240478cd20b241658cb50e5a1cfc023422f913a0b741178ac9073109761bd818105da0bd45e482c9059602cc579872d00fe07343ac8aff022908be28582cf002b060425888db15aa080450483b506f608bc12e8014859f003c16742dd95920b741ccc35710990b760078a21016a0b3e56483570fad005633482c9059627e400a872d149e1d643c683d1080e100c2b289ef15e9097633482c9059632d44fc83cd0e5a1cfc3ac804700d22bfc5f9421f888209720dccb9119062f4a0a6cb9117d632145e940ed8036178404d80ec80cb0f6c03289cc8203034449640f5807e2f82007c00f116503b61d783b1128a0a040418caa801f003c44e40b985ba02fc17d40358b1a153a007c869017203b40078101006a03d40dc814c841f062425541b988be225429b834f0731053642386bf069e053457341898d2e30da07ac69701a6135423f84ab029e03d2080c369006903d619a80d3026a04bc026810101ea240a01ac035105d05862288436806b0b3c05c848b02120b141778bdd0d52289c04d80348173003c0b080b91076217c22f8888817305840078869021206245a780b88327027409c40b9908e20c41bd83b1069e21641cd82cd0ab602e20c4cb4f108e06241a98b4f043d06261bd8b4f037220620b0c88702c221a20b6c1a7042505861b4816081730dec0b68189032602e20b0c2cf06f604240b083b102da05ec0c18357103e1b2c1668b310ab602e20b0c2cf02120584285837b076205ec0c1855b16622f74382828b174d05860b682c505de02dc0b0416d86f614dc0b68bae81730c2405c830a831314ec4af416d86f614dc20f816d117e27bc382818307de06220b0c37b17ba1aa420a816101de10a43ae820f0e96064e0c183b3010e159a0b6c37b0a6e064c4f78705134a171418440b98172125433084170e021d74145874a8173026c07787590eba1d243a580b9051600740b644298e721ccc396875d01de01b40348161162a1b1c57142f18bfa22aa173c1eb153d06e650b83af07620a8c15587370e8e06e4285855b174e1c0a0dcca21016e31dc0a5c45503860bb2076c0ed113904f62f883ef17e103b607688688207164c172822481db003c081813d05ce06e40a5810901da10a41bd82f08853117c44a414b908e20f440e814b18e10b9e08182e706d21fa220fc53706f62cc433186610d8e1b2418488bf09721c142b2828b0b8a0d1e32687810f9211743a742e785ce04f4081810901da0da41bd882705e314dc1a342e7827a040c007881d001e20f45778351106907fe018800c827b107c1788103027a003c0ff82e701a611fc34b84ab0a060d3c1b28a7485cf117c41841ff88fe211c40e80d30d2e10a2081c2f1027a003c22c8103037208ac2458109108e113441e8bcf08e614dc173410388b2040c007822b0909) (ReplayFast.packedGroup 6 0x1ecc12e86e90dce18fc23d84ed0975097633086c30a8212ea117c37702e70a8c1d7417182e208bc0b9884482e305dc2928170845f215c11783b081e306041da82ab0546236c5f580f10e6e1e1c06a80b311bd03c60c081630e1a32ec2b180f1016602bc2838268845f1b745e54201800a221a0ecc181076a0aac5f488da83af18e4117417386de0ec20b8c4d1158503e63cf86c317ad035622a80d481e30bb45e486630f3e141c37440d585de02bc14240c3990e2f9a03cca270386289c0e98bc680cf075c5fb40518a1614141e140058df2001438180f902e622c2023c35310ad0016061800500a2011c140806704ba0f9c0bc82d3183201e408582df163901e623a8497140a1e7c3a987950f620fcc2a086d080a320bc34a88a4808f22c4348882e800b224c140889d01860e9c002882f11621a34452866f0cda15244c78051053601e424a804680f32b543348cb511a5011e0ec80dd02e201dc03c80b518e62b54100811303ae011a002c3a70966030c07c848b0dc61a6406a859905fa20bc05a8ad5075e2a541f382c9059614440bc817d0d520804383801f0e721ccc00287910eba1dbc07883d083b319cc33681d8874f030c34888b1074e030c34a84b30a92229412e88ab092a21e414080f9078a17cc1698a670a220ec460c817d0f3e1cac3ca87a707ea118c204425d81f21a7c2be85e707ce05e40be83af1806097224ac6730cda29f20ecc4cf0b6613220adc3a50aa9030e061835702b607621f3c0f9076107660ec882e874f03e4167c8db1139059e0b383a683b30da4061c8b1018603e44178173816a2b541d7866305920b2c1d8817902fa080438386e70d52007c0b9859f149e1dac0ec82a50a2d03c607889e903b1037e169865f0afa160c374864b0dcd035637e88448187037c45880c3167203e456740c386ca0d3c59c88570d8a0b5c24587fd065230d4373862314c607bc17d80d501860864203858f0c0216ec0dd83e7086609aa06fc34f01be215a140c0f911b504e632988aa81bf211416686a301f20c2c1848b2307620ebc06f810b050205f4214874f0ec21b341a08139059e13c424a46a985a6017c5f582a3123103e635480f90e0702d417782c709c51b8617782c51089165e278834286770b5c42242dd8b2e1a2a13cc36f108d081e1b4882e81f30b7419d8279091603e20d6c1bf040e06b2354c27911610b7613c86a9116109e637080b50e060bf403382ef14b2198c16382c905961444100870d0e0e1b9c00f859f0e5a001452787850ede1e341c583d105120a0c16e827903b11c360ac8c7c8e130b4c46546e18dc220ba381c8450dc21bf65f2882e8df71f9c4aa87f88df3019c45946e196ae0dc41b986e102fa1b143a782d30dce18fc59c46e1876a1b14374851105a60ecc59c46d18d422ec234dc7270e2516a621c843684f317e428a405f8a220df200cc27b04f2006402f44b18d6a27c21e5c9170a810b7e2a087b10f661d4c28882de86fb18bc37643558dba22ca12ec2d31832097448c42df85a61ba43768a670d82110c39a425d8a220f2c533417389620802033c69d00ce2c7c1a8835502e60ebc1d8808302f220bc40b825d02eb0a8c39b417386aa0d441be882f102e09745798517151d056e55a885681f3042459040a3842e06ea00ac0150bb2210c58684e2802b028c2ec80150ab216a407c86cb102e0d5442b40a38d3a17643f180150ab216a41d783b102ea0a8c3fe884502b605ac198870302ae1b2c0518b1d10ae02b444982df02e516a61ba84e386ae215a230c285052f02dc0e982f4850b052c39840f98d3a0a12036c88700da1a6c14b869d102e0d9407c882e852f01b434d80150ab205d634e83b10b5205aa036c845114a1a6c00a85d90fc61b8c2ac8369105e0a5c3fe8175115604ec4ad85d310f20f141d783b117f2020c0e281d703aa293c3b3877f030e01b41574175802a065c3fe83310ab21a740ba84e300ae25bc09a80dd01f602b44498475163a028c2308b0082eb179c2df87fd0662005443c83fb02ea224c35d84d901f6282c4a68c1f12d50a5e14b8acf0d5b153c42b436786ce205a142c701075e0ec4142808315f60abc3b481868d370dd442b83570d351aa6242882e8d4f0f1438340158d3a1bdc1d5800f002a1f6a34dc5d9110d049e0e781268ce3073c3d6465d8bce17d42f9887717fa1fc2325c5110c65192629b8b9a88c319243804225997611842b2410382060892321c2cd143d08964bc8224857726d452d844509da0aea1e3c5070c7d0b7605a89a7078e0b7231fc62f0c521e9231ac1991279189e37089ca8c432f2461f80af1785184e2558b7f1891181623d84ba8bfb13b423d84b882030f6c300894f02022dc22f5c0d111d911e65ba89ca85330f9406884a884d3070c465417587de008c0ba847881eb00ec07a422784d22dd43108299044d17a627689188583015c02682c08bc311145b540cf819e07e417d417389b205ca2ecc69d00cd175e2f685e710e916f644a80fb0fc916ce26b83fa851f03fc14745a982ae2bec331830a82b70ec41d7808302b50ece15183b288231ab420845538d72154a2c9c5f3191516063628c6a8aa31a4c2a8453f8d7214fa1eec6ad07b915c635a88f68a6b1ae429a40a38d7e028a09ec6ab0279155e35a85d68aa70cb44ce40658d2601922a8c6b91191))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec13586d90f9e186423f84070d9e0f6c1fc822b0c0d05c63ff87e5112a21ec020840a827f20544338acf0ff503fe02d800f0d6a0b5c06c869702e212bc25584c307b60f9400689cb04e204fc48e82df01fe151c0f14171869e0cac194800f06b6036434b86850d0211fc2418481001a0f940fc84a9064a28ec0e8817114d601840cc432587ca16e4273815b084610dc22b803283a31a141f2869703f216e400780d909521204340834f06560ca435a8a3b02e2066422b843703a2181a0ccc1530066066402e41d18ca20dfc2b4871882e3073c0a3807100ba00ca02dc34f06ca016c0b8855906560ca41ad80d909160c9440787d31012206440987e7100e1a842fa86c5092a1b9c312862b0a262c1c5848b3b08f613b427887cb097615fc070866703a216941e083c91476202a192c8b10652068c42987ed063b17d40e583138c5a27520d1c6c514c61b9a02dc32b0652003c35a835b05ae036434b81a308fe12bc25584d300560d3c02d800906ca0fa421882b3874e0c7418983a7063a12641b682a705660ed41018177064a0a7e4f5815280b7068c23f834f001e036434b84af0956134c195832906b60b5c02d83e306ca0e9c14f831d90321f9c0ec841b06390a7e14f83138ff20d143f6429f874e12641b686b5054e0acc10183250982231434d405b834611fc1a7800f01b21a5c25784ab09a600ac19583290d6a0d6c16b83e900b611241b2849706da0c4c24c800d080629ac48e8143053e026224cc499159e1f4446d87f689331f4c46d8810892f036434b847f0956134c195832906b60b5c00680ff064a080c15983a7102e117e15387fc85670acc201c80910ca1fbc3ec885d03961052159c2b305f10d161a287fe856717dc11982b30396100a159c7d317ce20420d1c34f06b61ad422f800f01b21a5c2578365056619941e0832903460be222fc6b508e6117a159c32b06520b5c159445f86560ca41ad82d7069e0d94159c3a702920be40ec821f0836227c1598818883730645f5881285f31fb43ff86c50df5087e17c831d043e100e3f08c9311310c763e988111032201c5848b3b0639087e2fa82a71432072c11c83af00fa087c119836d02b2080c144832501ba17a425d42f9911a203c64987dc82931964350888f112a2554407400f86b6140c29685250a3e14ac1a78365001e1a14340847f093e10dc0a4832906560be4201815b8d6a1f1430a87270e22056c38741498d2e0b5c007849b0906053c1b2834f0a4a14b4281835b01b20bec0c488ff02920034012813508070e9c0ecc495113e206424b87fe82931ad4068836d092a21ac40c8acf0ffd003e295851f0d6a0b5c00784c3086d003e34b82d70d6a147c295800f03da10da007c52d0d2e0364281834f06ca003c25684950782229c456881903b22492007c52d0a4a1a5c06c82d706b61ad4281851f0a560d3c1b2845f0942125444f843710321b64345859505660bec0a4800d11821ffc50c8acf03020db4007831e8293052429286b506b60b5c06c86970156247420d80ff059e100a159c2fd06560acc24bcc930fc9076616b82fd037a072c0ec44958dd21b1440388530c5a1bb222fc86b12a22122201c5250805111e4628ad688370e9416b80d90d2e120c25784ad0836111c07f81491239111e16b852501b2052448e80f309cd106e06c8697090612bc295851f086e1ad416b86d90d16186c292852d095a0d6c26985550e4e1c3a201c7130a5a1c9a1f3c4810a3e0b7a1e1c8ff13990e9e4358809109221941a2c62d118d0c765838a1c83db1b645d041a3902e22944588a630396169a04ac0d906b61ad416b8697065230d417d83690286053c4d588c3031207b40ef84ab095e003448e80ab01fe068c2738095011e106c12c8317043a0b3c16e42df8db6140216ec7270c390b3e2aa84f9086a0b7213fc6b505ae054c4f5836505f20c7c1908a6b035e07f411d823d013109c621886db07d216b434541e385ae0bec19584e6839f120c2408140824b1b14373833f02aa0ebc13f8271068903460d781b30639003e2de87e5093221ec34580d10d4203cc06e886b024a137c18e800f0406073c418845f05f61ffc0de81e30bf22c9411941cf863a080c43d857b0d420974456858b089a175445387ff0e3219740e78531046a169420184be84bb1a841f785ed0b95080616b83270639076615982fa82e311fc268817080f301e442240c3888e09ea03cc81700f21a8c37b81d90ab2097203cc8170402030c1d580790e4d09a6632864e80f3134423f8281045e0b3c0b88079105d05c634b8bde818722c442281710dee030c0ec880f1022039c0c082de83b31a8c167822f0502076413442cf86f22ca2134c26911190a060be8a8e818705c435982cf05020f9c1bb80c307860e9a140c28110210f9e11788db07620f0e41480d50a2d0b3e0b88817059e0dbc1d3834f030221421d3c3b5190e2272140c8db17ce0db41b78be9100e073436e8acc82e322c4100817115060a041d388051006203c16280e705de02cc637830d144e0ddc1bc81a7178e05f416f43a79506156437b884504bb0e9c0bc817d04ba224a06ac0d503a62f2212ec0e7045e0972140c817108a0a045ab43a7845e0ed41d882ab06f209a444942df822a0ed41d8807f06ee0de41a242818d8a0b341b788e284d3039c12ec74b0e9e) (ReplayFast.packedGroup 6 0x138449641d9880e1c4a0e2c8eb043627dc4a140ed858a008c51382ef01da0c2a0cfc1c5033e26ea03cc1d91375002e371800b00f10ca616b832905f512761fd8c4a841f1a5c107449183361242229c2d70656250c22988eb14e628dc09543fd87fa015c24e4539851208c229ac28d0c9d04061ed8693020206dc0f081f106fe003423f80c10959117650889ca87871a4c1ed8b7108ba12ba063cb5d0d1501961e180c700c9033e19582d7019d125e10e849f0906125a299c6f3077d024e19b821913e20afc1c78a7312ea23ac04480930e2914564758132891f062c1a18c1087370e6c203868f0c6e0bc40cc848f0836294c0ff848302050eee19b83bb126a0fde07b831a82af0cc4226413d876a071c09e40ed82ae03b2172c35d1161099e1f683f718f6224a051c2e504ce028a285c5751139141623f84030d1513ee28686ec89f321a4278c34910ad0cee0e585928503008c351833b105d04a6140812889b722cc1b8c547113900d64528887078200d41e941738d8a1b9c4a8858109e218fa094c2c705da070c1778b0902520dc40b942f9983202bc607899f0dd21bb417682f90d8619c20ccc199115507b60f688aa87870f0c45544d38b7e2bb2081c1031155089e2df8226889b1134455406580ca22aa149c293115507de0fb88aa899f14ec45544c78a6a22aa261c907115513062e888aa84ab16fc12a44a58aae22aa250c9691155127e2a888aa893b154c455449b8a7e22aa24cc70b1155125e4eb88aa89272e54455448f97ea22aa246c961115511a65ad88aa88932bdc4554447966e22aa211c995115510762df8a6c883727144554419939a22aa111c2231155088611088aa87ef0fdc45544178ca222aa10ec21d1155101e35888aa88071adc45543fd8bfe22aa1fdc6b911550fa62fd88aa87c716fc32b43d58bc622aa1e4c5dd11550f1e2ed88aa874f177c45543a58b7e19521d1c5bf11710e6e2c888aa86ff16fc1fe43458b7e180a1a1c5bf07f50d062df860682af055c1d8432580822aba0bfc17f07350be60598b8a85bf026c25d41c58d8a0b1c35386e7016e0bb40e281e2850b0bbc05b80b105090a5602b80fb052a250c47542dd8942129409a42cf87a6007400f82f2857707844a5412191d604844a141b789c206da142c28502e10ace02b833704b50a7e033879e852b136c530427f89c2040208bc47f09aa12aa088c2c70685014606a805080270bbc16482f50302044408b83b1076a057c03f801319a500d601a89cf0b5109c648084c683fb19e46314155866203cc17187a90ae10286362836f059a1a8c185834102aa1b9c37480a109e2178200ac0050029078e46f82c70dd2111401181e3091a07f2116c3db0a5a3092115c7630d9d087e37483c70dcd04f61d78233047205641448ae0807717e4350820d07de04f412e85330b9a14e433385850b0631e4186828d01d200ea0f6c6b103d907f6307866a81fb1d8c3e240af815e03f20f1c13b0e1107661638ad5033f1b14163802312a2306437384450a26166c277866a8333162c4fd418b80ae135419886bb01f6067a0b8cbeb00be0b4c3cf416f837e0724465416d89f605ba0adc023058e1b2c335403b947224643a3845b0e5a00ec20640ef861a0c240af80ee829319b4520414787b616ec0de82f4827f08b40b6412980362f1a082c68908e6293419040ff81ae0f9425440d18be21452054c6df0c4d02661ba86bf0d3a294438082bb075d025616388e6811730bc3e2407585ae0ca44c84063897612e40758adc80b72d8c257405197d62f5a015c3c50be6281c05880b700a2123a007c36f1681002e06c869705ae0d6c35a800f00b60bec1a7836906ca002c25784a908e611fc2418481031223fc01580d1035e0db45358321122a048c612807507f2018c21b822b08d20e9c17c83af027e0a9c40c8813100e203c40586c5092500ae06c82d70d2e016c17d86b5001e002c257848311fe12a40c4848108fe11cc1b28369069e0d6c0fe8025005201d40158a3b074e052417c81d9043e106c40c8417114d00ae06c82d70d6a003c02d8697069e002c25484af09020bec24188ff03120d940fe8025005200ac03ac129053e04aa015c48308fe1ad4273802b039e041431a81528057062c4b280a902a5002e35a82d700b6036434b82fb001e002c0f385ad03fe120c0e8400b81b20b5c34b805b05f600c41b283690d6a003c1ad802b07aa002c0fe81ff186a02540c480ab095616c403b84d309c2107426e841900ea087411d82cf0132051c48e831705b901d619082590152022a005c3d50d6a0b5c02d80d90d2e0bec00580d1035e111c1d28a6b064211fc24e87b5020900ae06c82d70d2e016c17d803106ca0da41a786b5001e0d6c01583e90862112413f809503fa03441d188c313560aca02dc36906560ca400786b506b60b5c06c869700b60d941a780ff0b1e079c0cc81d10d0211fc24081e300ea056c53682710782181c2da86230c3206ec101829502e222b214ac6e70cbe1b14427884b04ba2152138c6070b71056e1ed8a3b02b501d634b80d905ae1ad400781d1090211fc340832906b6272c3e285b90c0e28ec39387110e262bb403a855483c7163c35a89cd04420fe40dd822b0bc60a5413541d1895e130c488868a8333016c07f81e70b1e0d941a783290d6a0b5c34b83a30622)) (q (ReplayFast.packedGroup 6 0x23438986770cda1ad420386f5108a04fc269817f182a01cc0a188a4811b0db41d883af02ee142c0758845073a29ac42b808d058e237c4dd80ad06d6054c40b813704de0cf2075c00501d605fa0b3c6b309b2044438780970a8a29ac1cf829b02cd051623585268287146c1b884310286221c00287e3032e142c2a2893108dd050e28d837107ce05140a189cf0a160f6c6284175855605d20c2c5e50d1a246c1a385b50b6e17b42c6892910f105fe2a7816b86f2215a0b2c4171165040608083a281d7107c075816a827f24ec60a863a822b0abc0e688f2822724c454c409f8d8e2d82001c6a30a6e0a2c162811302120454245855f1876000c1bd8389070e0c1c2878507013d02ee23e80e90975027e17682ef136a006c30687a50eae02ec04f82de822b081c45881150a7a221a08ac6a30a6e30ec001838306f60614286885f06922132089c28b0d46000c1c383890a6e044c61d8647027e0c043ed80e702fe059426684bb097e01bc08a82030cca0fb42e287770f8e08a418483c88603044c1038537096a100429e413f8fc604fc351828b0a6e044c61d8647000612cc0738165099a12ec25f83ff030a0fbc101847307da139c2818300827f0a2c05688d082270a2c351820700060e1c1c4853709661f9407387a302fe133425d84bf111201bc10184730cc20fb43bb87c716da191c0b285c507fe139c2278301015a252409f8112889f113c305864c860312ac4be866d07a9059629b80e702fe059425f428b88b620ba0b2c53706020e1c1c48add051617042e281648abf081c45844018da229ec2008560896b1e8c28687e4822b1a8c29b80030602081c1c488890fe61f6c0c285f90082039c089811502fe12ec186855f08fa103c00e8be088b7000c1bd8383069e0d6c424418580060e1c1c4837b0a6e1a8c3cd8563096a1584306818508b6039c3028918856f0adc475453d8d7e000c1c383890a6e1a8c23a850d060214f458c86d1096a2b7225cc34b10ad12d62bf8562868f2d742da43098426069c2f2864d0c1a168c45282f10ff90c063348301097505960b2830c851714dc332828b0971059625a81648517197c2e18b6c840f000c1c1837b10ae0d2c43440f580ae138409a4063840e22c2001c6490a6e1a8c45e89830e0a269407580e90cc21b243638647061212e4101828b07da17141e483470bca15842b9874500de018c5d3873d0eee110420780f50086000c10945738a6e1a8c4c186c90e0a1b1c45e80eb134a0c241458661097217141a385610406191c1f683c90bca15cc5f985788aff02142b045738a6e260c38286610d8e12e41f987950ae515e663a840e8aef0ab45b7449d981a18941768bf9175a03e2196c32d043a1272044c08d0112109a24bc8eb02690a46300894e84af0fec10e849f09860bc424b84c1187a120c14889811266095a1ccc6c10dce183c30683988aeb1aec5398a771539114e58288b48553032c15440bf817e03cc22940ab81e602f43d480ab00ed007e00f801d05e9117634a833508b9118609d8460853f04ec16986e914ce1bb44cf86c108860bb4142829e898b2e445e78737054a0ddc1d74293893603cc14943998bda0fbc2e3437986de03b21b9c63f18c10cfe15385ef041a0ed4567822f046e2c3c5978beb06f201f41348747195223ba154c19702690a8629b81e883930dcc5c741a189ba13120c8c191034201da0aec20d00820c940688ac103920a841548a2482231acc26e8712813b006c0e083990c22044419f815d013a1cba033c02300ce166c165866b013e0bba261c3fb098515ce3e1864c8adf111430686328adb034c199812e804f034c34b833300b204d40138a328ad7120428c87cc8ad30b5c1fd868a8ab31e5c3d944c3843a130a27fc36310d213fc2ac89f48acf0d744348559802a221a294c341044113fe36a86d30cfe1a342cc89cb09fe23ec2dd44ff92f614a434686d30daa272c2ac8681095e13fc0f3890a8ab31b543698681005a10dc29484ae89ff20bc36b8857058e1b4c36a89cb0d0219fc34688df05da02b40de84af0dde16ea27ec4fd09fe1a2a24ac50d0929155e23581a10a8d11760f780b883db11fc0f68b5d08b9019606a80648a830fa45ae899a812f151404b85408aab24c448f852683d31a940f4400b8452002a031c6af00c50c962f88324838b0cdc0e2410189c204022a9c6ab1959124619b8490852b0cbc14a455189c217aa272c55909c913a62ac84e88a5f156429744e78ab2139a2a6c5590e4d11c62ac847088db156423645498ab215522a3c577113915162b9889c8a8315bc44e45278af222720cec19d113906860d0889c831f063c44e419183222272292c5451139146e28d889c8a33146444e44d189a2227226cc4d91139135e26b889c8a4715ac44e45218ada2272235c46b1139137e2a6889c89bb152444e44658a422272224c465113910fe292889c832f065c44e42f98a4e2272157c4df11390736291889c81ab137444e407f8d1a18f4224406983020ed446d80690dda1ba42b38c0705f21b0c21f80d50c6501a60c08023002602cc05783b511b60a0c287850701f21cd421788cb145a03545e487b30f061f1c0d382af0c9e01a403f81cd0b9e045425b85428a7f26ec14f88c68a77116c2878566829706041da82ab002602cc0a58bc6853f0a7c319430b87b6) (q (ReplayFast.packedGroup 6 0x1e401c88a5008e21e400b87fd002a221c6078c430dd21b9c40b817f0f1e143c422801f00a216740248bc90fc501460338bf8803f007c1e740478dd217cc28786e70c4a12740338bd68073005c3fe8015110e1a4c02380690cc60b24165808d10f21ba428182f50dce02b4311808b015217b401c87e30ea2045c00e801101ad00e60468879002a221c00b87fd004601e403486630dd2140c3738623008e0bd4056808b015217b428382cb05920b14333859911b6060401c8be700a20a0c2b780910b91023603482c5108a198c00a88870d26005c3fe80790c020f6c04687e30dd2140c00986e7015a188c02d406985da011e03486c5008e215a034c1bd002e1ff400a888700d221e430083db11ea16da034c1bd002a221c3498599002e1ff403c80230dd2140c283850f0dce188c0cc85ed00d21f8c066811711260e641f78bd70c661e3c3a081d307a6196a034c0230dce01e4374850f0a0e005c0288013015e02cc2b78729145a2e02023c1bd00d2011c43c40698d821afc00b87fd00f20054443827f083201a43f140478046198c177801b015a1afc45986c30cc21af41d586e300f2153400a8887008e06040bd87e306a6205c0e1809d0ea20ebc04d836d0162224c25d84bd0a620fbc0ec40b18d26135423f81170d6626dc256851f12da233204ec27518c20eca023c0230d7e1b0c33080170ffa01e41da83b10a760db41418353102e0ecc0a680f102be058c42287e3097627f44494017802e205c04e86c5008d027605e82ef016201e400b88170dce1ba42228507013a011a05ec017102e0b1c02340b1802e049c40b4017838e0bb416582c905ea0414114845f00f200546498bcf14322b3c3a8817b002e004413b823904620a1c2f78c0480f3005444383ab05d602c421f80eb0d2603141148339020a211403c887901aa0f641ed856b0f9a03fc05e8149197a1a242418915015a06bc64e822b102d01e603c80c50bde08a40758015110e02c43f183ff00820d040898817021e06f4093c9bb008d044e1148112821f1a4c21f81d7150e10dc08780ad11be011a087c481125e12bc26883c101af102c44940c581d601e400a8887087e1ff406280d70dce26d433186c30d8222cc17782ed0dda02b40de8513087a11040878879068610241f7889309a211fc35981a0821f18041e140d78d2610fc2f285ed16d221e406a87cd017a1a140f08290818b03ac03c8015110e10fc31180c50bca17b443c80d51245031631187fd002a221c07586930b3201e421f80b10fc6008c05780c505de0bb405680b30116043c394862f01ad043e21f81a50b0a069c05e85cb01aa134443c83ef1125035e05887e3002a01e407587fd004602bc06282ef01660bb42cc8caf0e521cc43cc87910f5618fc13a82cf0d860ed41d786e902fa145c085810f09de13b4231828d051212ec2078aa2818b188c4438693087e008c16282c70592267c4228857088a03141a988170c52144c275808b01ae078410c84790d9d035e21f800d017a0a3c06a88930ee217f2045c69303e20f9404540c58c461a4c05680d7018a0bd400681bd04320d4c3678b75102e0f8421b81d30c5213ac46540eb816203ac3f1407980f204b442b40bd9212184a03cc8c7075602c417580bd06720054443843f0c4604b442b80a1108a0fec03c8b5d026e04ec09e800d1312049c40b413d8d260b8426384d103da2ea209dc693018a120c17181d0826f0264459407981621f8c03c88a4825b02f42a781278ffa02c43f1811388be071c1da8acf193a188408785390a2d02f600a80b10fc602f4075c8a500f2303c35640bd8dc6221c34982f116ba2da40548623136a1bb437388c71166198c35e86c30d82215c176851312da06f421c850508320d4c32283f9084502a6178869308360664250800d037a120c4dd8a2710ae2114054849e816300544438109016202f407587fd061e04144228113102e1a4c157843f019a0a6447984a912fa24bc00689cb13160794132852903ad044e3fe845f02790416537817e81d700544438105019a03aa082c015087e221a075c015110e02f434980b110f20abc1d58023053223cc25487b7095624bc08b800d1396224c0648845058a03ac10b8245020306740c7807681d707845ba80df8142215a064c67b0662095c10c83ef020902f60588879114a303c40b819f008d02c600a8887055e10fc0cb80cd184a32f41e088a50162044c1988845182a05fa058c8a50ffa2ab4093408d80ae062c0db837f052501262f2810100ae0cc42468c1305cd005600a88b10092013e230817080931ab400a85d9116605fc42286b5116200143f1879d011a224c26c84dd01f6132434080050fc605fc422808d112603ec00a85d911661ad4458879d09b213742648689153602f40cb80df001a03240968049009e29ac1a184a4811b005445886c5058e008c23a82ef053e023405885110a1219ac2c3853e817b005445885d9116600143f180bd02aa1ff404681c11375037e00a88b1034a023205bc0df0cd5023636282c705de02dc0f188c6802b04dc046801501d624aa09bc005091627d427f806c811b005404680eb90860a5c09d835710ae26ec0e481c30e6205d462d401589160052046c8b305f202341b880eb06d60d5c40b809510ad03ae452893b12b9023617c88b3000a1f8c1d581671126) (ReplayFast.packedGroup 6 0xfda055c09d0019028e00b848f06fe027449b88eb066213844df8c09001a24d44ba4031802e007c19880a3052a0dfc018888709c2304c0558425016202bc059800d092202b401080bd071a030600f81bd105e26cc42b40bd8662274c4f887230de60522059ca7308e20034225814913e102c600b829506fe138421283311826247c2358a7300d2148c0a48458811b0cc404640af86620e4c35a845881570cc46098601003e08fc12583c103fe06c405580af072612c2057c295002e007c0de80af033623ac539829d0c8e0d2449288a9111e214c3658b6c815f0cc406680f481570cc406680a880630dfc018802d110e13842a880a90922109422584708147221c055809d01460032055c017003e07c41a240a9923e0abc09a40a3803e0784048409d81e603040244091868a005a046c9430a290126198894311d604aa017c01f066208f40298a730635007e0468331003e0244017812b0432086c024402f803e0234017833100a609045b94091803e086c0178090803f00bc198801f012b24d41db83f6812303dc18b89d300ed023615b81c480d30cc41df8c091269011e10c8a30806b0fbc2f6869f16a500be01a8069043601e4017821901e6243a017c03500d2086c47583310266015c43c8069043623ac19880350266014c5398079043200bc0238b97110d022e198805700a615d4438407991d60cc424889c7025d01a617e8017005e0cc427b83bb04a617941288057009a014c2b88a7314f219e418d80dd01e6046c33680f700ee042401a806900f219ec43c86bf0dd2140c02384ab110d01e613e82550452225c43e800d07de069405181bb10b6098c362881b16a61ba425f8211118e13b43bc863e80d30eac229806706c616f2033c87911620a843904049870a28ba021cae910ad00d6090802f06620ef401a805712620acc21082510432010c2b883a10e2a03cc030800c806b00bc1dc803510f2011e1988a031126005c34f833107de299406e8943063e24fc1c2867b0156003201ac331077a005c023803502460d1412d4035805e0cc41dc8a0300921394390803480930cc41dc893f172e0ee4198802f063e19ec49f8943024204ac026800d066202aa023c3b9077a00bc198804704b6014c0918a79189e1bc401a4047805e0cc41dc8a030242011c024831f063600d455b82470e4204ac25184e48093011c01783310772280c1de8121002e03cc07b8123023a094415d821b0632221c157869300920b742dd805b0a6619fc2c6872307c61c6202dc4f30a910126045800c808f00bc19883b914060ef400b86f10b5e16ac01a80f702460474128821b0632134c44382af0e46011c34086d90db60582023c68b0e3212042a4403587421c8c1578886805f0cc401a802f04a2071418a812b05c228c2021c3630e4500e64988344805f24d40c68035066203dc09580ad0cfa0afc12186750d0e262c01785b905ae20bc16183ab057222940ea82f2806b0b8c6004023905626cc429401787fa005a00fc33104a207140298b72802f007c19883fb043a0cb426788570046224c00b815708d20c841b6839300a603cc45982510d962ba44608701105e191c16384990af606d4335800d08ea00b444382af0921005e43c801700460fe424388a5099e087419882e305c200340268251037a07ac40b8313188d008e10e833109ee03ec4a082e11286104a00fc3310d3e1a84140821d09ee224a00bc3310ba617b424382930986126c260844d07f2014c14d8b46802b008c1d58015110e005c458868f0026073400f8035058e00e442280430fc60abc08a80471126012443c82ef11d202b43fe84ab0f6e239c452829901920032024c0171162004c00a888700861f8c01a801f0092014604a88a4809307342a882af0d1e166465e856b061624ec0568146808f004c00a888700861f8c01a82c7002e22c40e6868f1436045a021c0350252007a01cc379006b215c00b83571161004e01a80130fc500d600b88b103020ec41da828300920dac40b814b02e9004e0098017116200e400a88870212261411680cd06d6224c1fc8879102e011c02182a3009205d401a89bb09c500d63b987410f1e08a42cc81bd0386074c3988455006a0bbc32d809b07de121c10984cd108901260e484e28087004c00b88b100720054443836b102e011c1148985112608b443c83f9019a04242cc83b502f6060c024804318b6138a024c3af0072289c1768049108a199c144825d090d010e3a0878f004606f40e181d30e62115401a804308fa0bbc207809b0aba12ea024c3b502f6060c0378789075e00e451389bb108a0e2c5dd833103d2121a023c7fd08be2f3c50c88e9159e071c64e8239046605ec16482cb00220a2446a40138072005c4588015110e011c43c8013045a1f8a009c039002a221c023887907b617942cc801711621a3c00980ad139e24ec296805a808f011c25985e500720054443801711621a3c1ff85f90bda0fe43fe8b5d090e272442286e1040e289c0568379116606f442b8407073606144b688cf09020742023c5e5002e22c401c84ff002a221c347889308fe011c43c830f0bda1ff45ae8403093e1a2c4e4884512da05aa023c8930d1e0f6c28e83d90bde233c3fe8637138500e645280171162007c04a84e2803f205c00b836b1161005e01c88a5002e303c36286ac802f)))) (q (q (ReplayFast.packedGroup 6 0x663188018810733342b2403d8086160c32f8667041a1a8c01e88d105da012461f8bd711d2205c03cc8b106c221a201ec869006f0d6c41740298dce2f643748bcf088a2462008c7e3006e00a4057820d0bde1a8c64088ef008617345d180dd01c615ec2c283ed014e0a0c01e83f107fe0104192815d037a00440f9807918820f0455b87c50b7613a4339868d0996225203cc28301c6027c61382b0802308342f788ef0fc61a8c01b85cd1902010c2c28ba30cbe02bc2cc8010806f08342f780e711dd00a63f18079015e166410685ef0d46320447780430b9a2e8c32f8585002317bc10680a70506038c01483f10f261e64396874f006e004459e40298506038c10685ef064a0574014809f05620eb44ff40298082020c04389ff081e004439c8a4f0f221dac0ed80b507a6110c0144079815e16643f1822905fa01e434980b107fe0c941a181bd11620734449834108fe134403680a5189e24ec29282710f1501e645880af0d1a01e405787e3041a17bc114887906820c9402181bd0af623bc2da815d03e501e605784ff0fc6221c449800510d21c8403c88b3075212e2058c8b1039a224c1ec8878807b1e4c3cc872d0e9e004401e40af87ba2292053c0d1161e2e3204fc10d021600445a68283144902560fa8816811307e41f489e680ff0dd45678cb3059a0aac092403589da144a016c47f090624241fc89330069009e26c891f08fe009a00ecaab01621a8c2f2820d04062d7401686e3061e01fc443801d0bb20054459882f0142101c42b83a707da29941828acf00630d3440b401d8162080c10685e5005a0c3c03f888708ea2d742fa85f90d4608141048031080e0e9c1e383ed0112143453d8a65145603a400e87390f220f4422184fa811304e420b840710d22afc13387e3015e24c404a8436806311d4351820311661afc0188a6507da0fcc1e487930c8e1c0417f866b0b12183c373407f96ba253c03f8b5d133613e431188c680ff005441781f500ca028c40b40318d7e1a8c18283030e0219ac04f864d0b121f02016c30f041a02c42f288b1005a00c42b3882f002a0222018c20d00fe13fc3468b5d0bca080c4598407078e105c09c8437006220bc0fb848911fe16e41ef800d05b62a9c1a8826a806300544348361102e278c27c402d89fe2d7417e899b129e0f6c48d89cf090201a401682071166101c018810303660bdc05382e881670d7441740b19556080c10685f916a902be498810107ae1124215854709be1ee204acabf0db60dc404a40ad97d6087c361837317a502ae48f8abf077d02a627d862f0c522f640dc40a397b208bc0a6809d8a1e0df204ac5570e2d024e1b0881681230fbc2a984bf08f6039448c408d82f6060c3a3408b851a0f32025c2d70d0a19ec23f8483090223fc2da85bb13960f6c1f2800d07f20d04110804b154d0146028882e81130d8c434407989ae1374088855712ed015619980d300aa125a036c47f09a212aa034c0d50ad5019e1d680ec80b7034c2544059800a01b2025c61f07a9006e5ae86450b750046008801b046901261688c8880871a8c2f788f8807313fc01840358b1e0a42018c68d018d00be0cb82af087e1512014c4410dd5009627e850080470fe41ea401f86560b5c0b440178d2e0ca2004c017003e002402b802303c2175c19880170012015c01780dd01f6046c00f8249023e014c53983bf004606cc0ee81e1047a02bc03b8c35049a024c33d81230cda016401281b1053a191c0de8029011604c4447402997260fbc058402590fe220c44580671019008e00f8009005e03cc012800c8013007c1988035001203ec35d89410092253423b4009803e00a404680f3001211dc0148331032a04d2004c0230052005c1bf8035066202bc49a80310916007c00481b103660784021803900f212441c78c35053a0e9421983eb08e2109201cc035066202bc49a8259003e07840ee8031004600a404680dd0bca06f408c80390726277c4594043803e078401a8331015e24d40488258804700d419880af126a096400f8017008607841a280290086012c011889280970cc448f813500d229cc0a88144804700c423a8331003e247c09a81df069207840568017037a2afc011857d116620bc0ad88568087007c0148331123e04d401689f3011900a601a8331008600a4079831b071a012405680bf0181010e00f81e103ba048401a8331015e24d412c85e50062005c0de8345126200e41b68393071a224c02188b280730c6c1df80dd009500a60908035066202bc49a82590bca00c400b801f037a00340f8802d03d6012406e802914e600e41df804b902e224c452831314ba2c0c458402983e200a42108344806b012c00f821b006a0864079847700f1012e19880310916007c11d803501f60c5c10c80f303fe086c07b8077002e0dfc08e88eb077e0c6411f834906c6012c55f84e5084e02242338095086a1b6c1f1871902da016c0a94095828214bc0a9404b86620efc00f87230a420034014c0290095011e1c988b2806b011c02440318062221c04a893711d6007c00b8331091e027405181ff015607c4016802903d6012405480dd01ee24d403b82590096080c18b831913a600d423684310866112c2a483e30e3219bc1914035912600d4058c80b10ea21f4033c95700cd025600f8331035e02544ba40af8722) (q (ReplayFast.packedGroup 6 0x5e0238844800f22c40218017004e1f8c4528055182a0abc010891f05fa006441780bd000e15b40518073020d01560028054804f005c3f188a50bea008404f8c1705fa01644178007004d016604f862d0032221c19d887908d601642aa40178042005c05d40bd814a151432384650a3200040b284368177010c02ac8a514fe20ba013c91f055e15b40388055004e041a010c043114a02ec18e8021001102ee59c800880ab138402a40b98d46039c18640b784f2216205aca190085017e05a805f05b20b5c01588b0816b0da402f40b1808e00641df40a180be22c41b3835100862c3442b409f8142027c03b40af8d2a2d742b440ad801e011c05340ab819a045a026c503009902a638c88b2814f1c4c45940a58cee22ca051c4df116502861cb88b2813f0e54459409b827222ca046c4071165022636d88b2810f1b64459403d807a097a025c673009502162ca822680cb1a5c032408396ba0222040c68f022901fe34a80ce80eb1a5403a406581b61142011cb5d00ca008a02dc2af00b501ee33d866d176901e625d80358ab600d2039c4dd116501be24082af0a3212aa035c58f03ce253a003c6970666001a034c69709021b542b440678756018e002800880b30014417801500b1017e00a882e80b320bc4588a35110d00b624382f116ba127c4e4802c80af0fbc02b4049943208bc153804880ab01cc02a40578bfa144c21e84a680a70a9464d404d839618b44f24049835202b2021c0030ff9001e00380b8803709b400d400784da001a005c00b102d00fe15a8816807709b4322402f84da09aa014c641102d007615e8816800b221c0028029005e22c43f180030ffa0d6c43485d900761a541b2881708be2b3c0b8805f14322fac16987950ee60564395842f07961d9c3be87c70a6a061c065806b00fa01ec042801d037a06fc0b7803d04f6188c64f88450d46000405d8347088e0fd42f2840d10f100f613988c704c1007611c823104ee17bc00e81ab042900ee00187fd114a0c7459c402f91621e745ab402b81be2112014c6e300430bac031401786b2205a002c887000a005a00ccabf1165004e50f8892801f1ad4459400b8b2a0992001c0030fc6003c4348015000a20bc4438697069e03640318b390016215c42280750345003e27883631162152c1ad80030fc620bc16382ed11be05cc0e181d31989002e00a882f00061f8c002888700c60d9459c834f0016215c03f88b28007000c19a8337001320bc00a88688007000c06580cd105e221c00a8869001221141628019188d000e0098869188e004c434854b002621a40048845005220bc16286a3001e042401082850dc2221c27084d511ce0bb443c83f9112622940e981c300061d444598049097a080c1f7840709250086014882f002621a40048845058a003c15780208053004c00bc35b10d1004e00a882f06ca205c0318013002e028c4224017802a018c4178365102e005c0f788c1114a05544ab88b2802f004c00a882f06ca018c00b8329110e1a541a784948027005403186e3105e0d9440b800f055e221c00985d9108a22cc0aa88c106521a541a78a63118e215a009c015105e02845ab400f801e2294009882f08ba07bc1a7869513c20bec42b888705b6018c362800d16be01341544013801e229400a8869032a00240978135108a0b14009868d0d2622c4010c88700330a142a54013802a21a406e836306be0d24458881710ae015c00a886900122114026841f13420db41c088b300262afc0558935049e092426f802f03fa23c2009c6e117b205cc2c087650325003e007801510d20d8c1af88b1181e205a007c00f032e04d4029804d0b3220bc0318013110e0d3c42b835b10d2016405088b3108a24142b84013887e083a007c599001e221c009882f0d2e062425684ab0582053c16e4013801e221c0098845002a21a41af8c15102d004e004802110d20046009882e801f1664007813500ae174c43c83c500220054434802b03aa152a008c82f06ca205c031850d0c5a1682007c48b0b3206544d588690026016441788b306ca205c00788450152018a007c2d7186900060088001001e136435180430822197c29884dd0dfe22ca007c029112600ec007882f10d2028400c885706f60cfc0184029912600ec0088001123e1a8c2f7820d005221e441789310666010c333830d01ba032c097403b801e224c35182c50076221c23a804314de197c05b403b8bde1a8c106802907ba2294000887907b601a40218a6f144e15ec40b81bd01f9003e458803b105e02cc434800f090900ee00a88690696215c00a807913c6205a014c3ef0b9900662f78ba2800308342f786a311de010c2e68ba302be161401e8377000200ec07484b700320ab41d687450449006658782370e622fcc39b40018bde2e8c01e837706de0dec02185830b0a197c333820d11de057c35185cd07ba0044084803f000200a400c403f86ee0dec0af820d0bde1a8c033803f0e961d74077809b11a1019e3518067161e131417780490e6100061bb837b041a00041d6808d04662c3c3b681da8003083401f874b00de1d3c3d9875d0ede1e6404180ef07e200042028b58807f00fc2bb4019854e2c3c11b8019030600fe040803f010615641f840198e9601bc3a287b30efa1efc39e874304c201142028019085a150c2b084450185) (ReplayFast.packedGroup 5 0x152c004401194de010a005c03f105e00dc458804700ca006c00580d300fe327c0398909000e01ac04380168017019400987e307f6088416b80bb00e606ec00d800b0022011c06c843f00da0d3c011809b02ca00ba005c00b0051006e05d8047011212042b4401380ca1f8c59c801101760b5c1fd802501b210fc1a7806b09062424052805501760b5c1fd802501b210fc03586810076011c03683f900ea0bec009809f00c2006c0b283d504460c4403b80a30151004e02a8047006601740478071002501ae0238007095e021c0504029814210dc014809280cb0d3c434809910ad00ee02380bf016202e40358083012a242400380650c2e00ea008c0110085001e05780068047008c003406b80d6001a016c02d000d025604a80068107020c003401b8036001a01cc039000d02fe2a080068097012c00340bd89fe001a03fc07f000d02ee5ae800681730fa400340b18832001a056ccbd000d01d603a8006814f0a6400340a591fe001a050c9cb000d027e22b8006812f246c00340938f8a001a046c637000d01ce0f38006804300841e940298052001a02cc63d000d01561f2800680a316d4003404d8d2a001a023c693000d00fe01f88b0804b001c349808909b614642408024807f00dc417834f005621a2010c599000f00842a5803f000e028443488b106ba20bc4528c0f000e028443488a503aa22c41a581fa802f14ac21b4007800e152c00b803f914a0c740214017802e0b940034017905e00fc00b88a4807f001c021834b004f278c42b40178086005c458401d869e02da003c003000d00466498868800f00741b488690022001a00ec7fd116221a400388a5063a2ce4008401984662e1c1d74013895e073c0a940078042001c1ae834b10ae01440494007800622c402188a5007e001c010801d004e006400980a50c5a003c0e585f500322364372809b105e0644193820111460efa013c007007e007400788a50042004c2988073039617d431688930d422a9417688d7105e199416b8327162d007601088a50032004c02380a5003a0644316884511b2009a023c8a50a6201cc54185f5108a224c07384bb0cca235a009c01906da011c04f8013039617d43168aa5108a305c50f882f11260014268804d012d004e023807306da072c2fa862d154a004c422403f8a960082013c08d014e19fc1aa8857059a29fc4178005017a0354268860907f2224c1d3820301710076323809b00022112003c8b10086001c0108037114a005e0e585f50c5a1b92003c0070fc6008400b891f0032009c0528845065e02b40588683010e007401f83e308d1009e48f8019014613d41df832f1089))) (q (ReplayFast.packedGroup 4 0xfbc2f6801d160e145c3c789ed0816103421d8020802b216442380b70c85000e00280110012006c00f843f069e005c009804d01b201b4245869f17d6000c20e8015054e286456789ed167605e40128041082a03440298b27041a145c214874f0e621e1c011877b05aa231c374803d0b2e18fa012c0050d3e2cec50c8beb109621c436288c7160e06b4374862f16f2038403c4015800a107434f801512a21fb200fc01f0fc5008e002865f0d8a022c3c3401d801200441d88a190ffe01d400e401f8022060405a801a802f00243f1801b0006004403383691162010c50c81810026005a008c01110d1006e59c80098022002200bc0050fc610744da862f17d6296c35f8c2d1946122c02686a501b201b41a7801514322cec5868035109602444274015800a1fc402b87f48027035421f80d9015900461ad854b06920042003cc9f003e03cc0524005802a0d8c00280131162001c033882f009e2a3200ac00700c5001600380048027001c4434011905e009c021400b808e034c04a8c9e800f001c00a886906c6002a003c011000e002e005801510d2004c005804313c613c2003c3fb0176001c02c808d016610dc24080690072017c4104007905e02f4016804b000d00460088369108621140218a6f105d004642280130022002a009c00b05d6) (q (ReplayFast.packedGroup 3 0x8dc03e8268801722c400180090062002c0158010800f010c008801b1162000c0028b0d054e08a400a80470012034c03782af19460ebc02d807b11e6029c3db800d06f626d40508007014a20d43118084802b00541b48008802b005445840178006138405640158012010c00880050bde1a7c59c82a7143205ec5ec8beb179e027456780f900921d0400a80050006034c0238919178a014c105828d004608cc58785cd0dd206f40228503193e0fbc055883c802b0424001401380ce0042001c01100ce1f8c008800906d2122c06c801b003e004c21f834f000621ec42c804d00da225400a80750ffe00140208011054e) (ReplayFast.packedGroup 2 0x4c0018005002a011c00480d300de0abc0218229000202040e68097014a005c4be834100a100060088007001622c4002800300860a9c2f7800901a6011c50c8beb0002211419582d7193e003c0de80188003001415385ef075e0564000820d045e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478454 : (runProg 6 (evenMask 217) (s2478454,get4 s2478454 0) p2478454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  intro h14 h28 h44 h56 h58 h60 h64 h94 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u78 := (R (R (R Z3976 u14 14) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478454 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R u1 Z5 1),(R u1 Z5 1)⟩,Z916,Z1819,Z2689⟩,⟨⟨(R u7 Z341 7),Z4133,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1135 7),(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨Z538,Z1353,Z2325,(R (R Z3233 u64 64) u191 191)⟩,⟨Z777,Z1565,(R u57 Z2497 57),Z3548⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4019,(R u65 Z62 65),(R u65 Z62 65)⟩,Z958,Z1861,Z2748⟩,⟨⟨(R u1 Z398 1),Z4152,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1183,Z2154,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z579,Z1391,Z2366,Z3306⟩,⟨Z804,Z1595,(R (R Z2562 u58 58) u178 178),Z3666⟩⟩,⟨⟨⟨Z161,Z4044,Z161,Z161⟩,Z1002,(R u37 Z1910 37),Z2798⟩,⟨Z470,(R Z1232 u120 120),Z2203,(R u57 Z3110 57)⟩,⟨(R Z651 u69 69),(R (R Z1470 u30 30) u157 157),(R Z2406 u39 39),Z3353⟩,⟨Z866,Z1712,Z2600,Z3820⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4071,(R u78 Z284 78),(R u78 Z284 78)⟩,(R Z1049 u5 5),(R (R Z2034 u39 39) u56 56),(R u57 Z2924 57)⟩,⟨Z497,(R u121 Z1276 121),Z2264,(R u121 Z3150 121)⟩,⟨(R u7 Z723 7),(R u94 Z1541 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3443⟩,⟨Z894,Z1755,Z2645,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,Z922,(R (R Z1839 u44 44) u164 164),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u71 Z361 71),Z4138,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1146 7),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨Z546,(R (R Z1363 u28 28) u155 155),Z2335,Z3240⟩,⟨(R u78 Z785 78),Z1572,(R Z2511 u33 33),Z3611⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4027,(R u65 Z67 65),(R u65 Z67 65)⟩,Z970,Z1868,Z2762⟩,⟨⟨(R u65 Z424 65),Z4157,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1194,Z2165,(R u57 Z3012 57)⟩,⟨Z591,Z1422,Z2372,Z3317⟩,⟨(R u1 Z817 1),Z1603,(R (R Z2567 u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨Z178,Z4050,Z178,Z178⟩,Z1008,(R u101 Z1932 101),Z2817⟩,⟨(R u78 Z477 78),(R u57 Z1244 57),Z2219,(R u57 Z3117 57)⟩,⟨(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z1529 78) 94),Z2414,Z3385⟩,⟨Z876,Z1728,(R Z2616 u179 179),Z3825⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4075 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1067,Z2052,(R u57 Z2928 57)⟩,⟨Z509,Z1282,(R Z2275 u124 124),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z740 71),(R u94 (R u78 Z1545 78) 94),Z2467,Z3472⟩,⟨Z901,(R Z1761 u97 97),Z2650,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4010,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z938 u3 3),Z1847,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z366 71),Z4142,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),Z2135,(R u121 Z2979 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1372,Z2346,Z3259⟩,⟨Z794,Z1585,(R u121 Z2525 121),Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4032,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1891 101),(R Z2774 u56 56)⟩,⟨⟨Z450,(R (R Z4163 u56 56) u120 120),Z450,Z450⟩,(R Z1206 u56 56),Z2169,(R u121 Z3036 121)⟩,⟨Z596,Z1428,Z2382,Z3322⟩,⟨(R u65 Z843 65),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2583,Z3752⟩⟩,⟨⟨⟨Z183,Z4058,Z183,Z183⟩,Z1017,(R u101 Z1937 101),Z2843⟩,⟨Z481,(R u57 Z1251 57),Z2250,(R u121 Z3132 121)⟩,⟨(R u94 (R u78 Z697 78) 94),(R u94 Z1533 94),Z2421,Z3412⟩,⟨Z880,(R Z1735 u33 33),Z2626,Z3940⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4106,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1080,(R (R Z2061 u103 103) u120 120),(R u121 Z2932 121)⟩,⟨(R Z519 u3 3),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2285 37),(R u94 Z3199 94)⟩,⟨(R u71 Z748 71),Z1555,Z2483,Z3500⟩,⟨Z906,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2657,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4015,(R u1 Z41 1),(R u1 Z41 1)⟩,Z945,Z1855,(R u101 Z2736 101)⟩,⟨⟨Z386,Z4147,Z386,Z386⟩,(R u71 Z1174 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2998 u124 124)⟩,⟨Z573,Z1387,Z2356,Z3263⟩,⟨(R u78 Z799 78),Z1590,Z2541,Z3651⟩⟩,⟨⟨⟨Z156,Z4038,Z156,Z156⟩,(R (R Z996 u28 28) u148 148),Z1905,Z2786⟩,⟨(R Z461 u14 14),Z1219,(R (R Z2191 u44 44) u171 171),(R u121 Z3040 121)⟩,⟨(R (R Z621 u5 5) u14 14),(R Z1446 u124 124),Z2389,Z3327⟩,⟨(R u65 Z853 65),(R u94 Z1636 94),Z2591,Z3767⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4063,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1021,Z2011,(R u57 Z2919 57)⟩,⟨(R u78 Z485 78),(R u121 Z1268 121),Z2256,(R u121 Z3142 121)⟩,⟨(R u7 Z713 7),(R u94 Z1537 94),Z2435,Z3424⟩,⟨Z887,Z1751,Z2641,Z3945⟩⟩,⟨⟨⟨Z334,(R (R Z4110 u56 56) u120 120),Z334,Z334⟩,(R (R Z1098 u30 30) u150 150),(R u57 Z2074 57),(R u121 Z2936 121)⟩,⟨Z526,(R u94 Z1325 94),(R u101 Z2316 101),Z3225⟩,⟨Z764,Z1559,Z2487,Z3506⟩,⟨Z910,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u60 Z2667 60),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3999,(R u1 Z6 1),(R u1 Z6 1)⟩,Z917,Z1822,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u7 Z342 7),Z4134,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1137 7),(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨(R Z540 u67 67),Z1355,Z2329,(R (R Z3234 u64 64) u191 191)⟩,⟨Z778,Z1566,(R u57 Z2499 57),Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4022,(R u65 Z63 65),(R u65 Z63 65)⟩,Z961,Z1864,Z2753⟩,⟨⟨(R u1 Z401 1),Z4153,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1184,Z2158,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z581,Z1392,Z2367,(R (R Z3311 u120 120) u124 124)⟩,⟨Z809,Z1597,(R (R Z2563 u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4045,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1003,(R u37 Z1911 37),Z2799⟩,⟨(R u78 Z472 78),Z1235,Z2205,(R u57 Z3111 57)⟩,⟨(R u94 (R u78 Z681 78) 94),(R (R Z1472 u30 30) u157 157),(R Z2408 u39 39),Z3372⟩,⟨Z869,Z1723,Z2606,Z3821⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4072,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1050,(R (R Z2035 u39 39) u56 56),(R u57 Z2925 57)⟩,⟨Z499,(R u121 Z1277 121),Z2267,Z3158⟩,⟨(R u7 Z725 7),(R u94 (R u78 Z1542 78) 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3445⟩,⟨Z895,Z1756,Z2646,(R (R Z3956 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4005,(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,(R (R Z1842 u44 44) u164 164),Z2700⟩,⟨⟨(R u71 Z363 71),Z4139,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1148 7),Z2117,(R u121 Z2945 121)⟩,⟨Z547,(R (R Z1364 u28 28) u155 155),Z2340,Z3252⟩,⟨(R u78 Z788 78),Z1579,(R u121 Z2516 121),Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4028,(R u65 Z68 65),(R u65 Z68 65)⟩,Z971,Z1870,Z2770⟩,⟨⟨Z436,(R (R Z4158 u56 56) u120 120),Z436,Z436⟩,Z1196,Z2166,(R u57 Z3013 57)⟩,⟨Z593,Z1423,(R u78 Z2373 78),Z3318⟩,⟨(R u1 Z823 1),Z1606,Z2568,Z3696⟩⟩,⟨⟨⟨Z179,Z4053,Z179,Z179⟩,Z1009,(R u101 Z1933 101),Z2824⟩,⟨(R u78 Z478 78),(R u57 Z1245 57),Z2220,(R u57 Z3118 57)⟩,⟨(R u94 (R u78 Z690 78) 94),(R u94 Z1530 94),Z2415,Z3386⟩,⟨Z877,Z1729,(R Z2618 u179 179),Z3854⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4077,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1073 u69 69),Z2055,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z512,Z1288,Z2276,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z742 71),(R u94 (R u78 Z1546 78) 94),Z2475,Z3488⟩,⟨Z902,(R Z1763 u97 97),Z2651,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4011,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z940 u3 3),Z1848,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z367 71),(R (R Z4143 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1169 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2980 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1373,(R Z2351 u14 14),Z3260⟩,⟨(R u78 Z795 78),Z1586,(R u121 Z2529 121),Z3644⟩⟩,⟨⟨⟨Z87,Z4033,Z87,Z87⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1892 101),(R Z2776 u56 56)⟩,⟨⟨Z454,(R (R Z4164 u56 56) u120 120),Z454,Z454⟩,Z1209,Z2170,(R u121 Z3037 121)⟩,⟨Z597,Z1432,Z2383,Z3323⟩,⟨(R u65 Z845 65),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2588,Z3754⟩⟩,⟨⟨⟨Z184,Z4059,Z184,Z184⟩,Z1018,(R u101 Z1938 101),Z2850⟩,⟨Z482,(R u57 Z1253 57),Z2251,(R u121 Z3136 121)⟩,⟨(R u78 Z700 78),(R u94 (R u78 Z1534 78) 94),Z2427,Z3413⟩,⟨Z881,(R Z1737 u33 33),Z2627,Z3941⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4107,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1083,Z2064,(R u121 Z2933 121)⟩,⟨Z522,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u101 Z2304 101),(R u94 Z3200 94)⟩,⟨(R u71 Z749 71),Z1556,Z2484,Z3501⟩,⟨Z907,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u60 Z2661 60),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4016,(R u1 Z43 1),(R u1 Z43 1)⟩,Z948,Z1858,(R u101 Z2738 101)⟩,⟨⟨(R u1 Z389 1),Z4148,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1175 71),Z2144,Z2999⟩,⟨Z574,Z1388,Z2358,Z3293⟩,⟨Z801,Z1591,Z2548,Z3661⟩⟩,⟨⟨⟨Z157,Z4041,Z157,Z157⟩,Z997,(R u37 Z1906 37),Z2788⟩,⟨(R Z462 u14 14),Z1220,(R (R Z2193 u44 44) u171 171),(R u121 Z3041 121)⟩,⟨(R u78 Z626 78),Z1447,Z2392,Z3328⟩,⟨Z859,Z1641,Z2592,Z3810⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4064,(R Z191 u67 67),(R Z191 u67 67)⟩,Z1022,Z2022,(R u57 Z2920 57)⟩,⟨Z486,(R u121 Z1270 121),Z2258,(R u121 Z3143 121)⟩,⟨(R u7 Z714 7),(R u94 (R u78 Z1538 78) 94),Z2439,Z3425⟩,⟨Z889,Z1752,Z2642,Z3951⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4112,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1100 u30 30) u150 150),(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨Z529,Z1338,(R u101 Z2317 101),Z3226⟩,⟨Z768,Z1560,Z2488,Z3519⟩,⟨Z912,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2676,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4000,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z919,Z1825,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u7 Z343 7),Z4135,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1139 7),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨(R Z541 u67 67),Z1358,Z2330,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z779 u14 14),Z1569,(R u57 Z2503 57),Z3608⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4025,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z966 u67 67),Z1866,Z2758⟩,⟨⟨(R u65 Z415 65),(R (R Z4154 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1187,Z2161,(R u57 Z3010 57)⟩,⟨Z582,Z1393,(R u78 Z2368 78),(R (R Z3312 u120 120) u124 124)⟩,⟨Z811,Z1598,(R (R Z2565 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z4046 u56 56) u120 120),(R Z163 u3 3),(R Z163 u3 3)⟩,Z1004,(R u37 Z1913 37),(R Z2803 u120 120)⟩,⟨(R u78 Z473 78),(R u57 Z1239 57),Z2217,(R u57 Z3112 57)⟩,⟨(R u94 (R u78 Z684 78) 94),(R u94 Z1475 94),Z2409,Z3382⟩,⟨Z873,Z1726,Z2613,Z3823⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4073,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1056,Z2048,(R u57 Z2926 57)⟩,⟨Z500,(R u121 Z1279 121),(R Z2270 u124 124),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z736 71),(R u94 (R u78 Z1543 78) 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3449⟩,⟨Z897,Z1758,Z2647,Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4008,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z926,(R (R Z1843 u44 44) u164 164),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z364 71),Z4140,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1149 7),Z2124,(R u121 Z2977 121)⟩,⟨Z548,(R (R Z1365 u28 28) u155 155),Z2341,Z3253⟩,⟨Z790,Z1580,(R u121 Z2519 121),Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4029,(R u65 Z69 65),(R u65 Z69 65)⟩,Z973,(R u37 Z1875 37),Z2771⟩,⟨⟨Z440,Z4160,Z440,Z440⟩,Z1199,Z2167,(R u57 Z3014 57)⟩,⟨Z594,Z1425,(R u78 Z2374 78),Z3319⟩,⟨(R Z833 u145 145),Z1614,Z2577,Z3743⟩⟩,⟨⟨⟨Z181,Z4056,Z181,Z181⟩,Z1012,(R u101 Z1934 101),(R (R Z2829 u39 39) u56 56)⟩,⟨(R u78 Z479 78),(R u57 Z1248 57),Z2221,(R u57 Z3123 57)⟩,⟨(R u94 (R u78 Z692 78) 94),(R u94 Z1531 94),Z2418,Z3388⟩,⟨Z878,Z1732,(R Z2619 u179 179),Z3866⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4078,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1076,(R (R Z2058 u103 103) u120 120),(R u121 Z2930 121)⟩,⟨(R Z514 u3 3),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2278 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z745 71),Z1553,Z2478,Z3489⟩,⟨Z904,Z1765,(R u60 Z2655 60),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z943 u3 3),Z1853,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z368 71),Z4145,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1171 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2981 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1381,(R Z2353 u14 14),Z3261⟩,⟨(R u78 Z796 78),Z1588,(R u121 Z2532 121),Z3645⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1901 101),(R Z2777 u56 56)⟩,⟨⟨Z456,Z4167,Z456,Z456⟩,Z1210,Z2185,(R u121 Z3038 121)⟩,⟨Z598,Z1434,Z2385,Z3324⟩,⟨(R u65 Z847 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2589,Z3756⟩⟩,⟨⟨⟨Z185,Z4060,Z185,Z185⟩,Z1019,(R u101 Z1939 101),(R (R Z2853 u103 103) u120 120)⟩,⟨(R u78 Z483 78),(R u57 Z1254 57),Z2253,(R u121 Z3137 121)⟩,⟨(R u7 Z707 7),(R u94 Z1535 94),(R Z2430 u103 103),Z3415⟩,⟨Z882,Z1749,Z2633,Z3943⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4108,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1089,(R u57 Z2067 57),(R u121 Z2934 121)⟩,⟨Z523,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u101 Z2310 101),Z3205⟩,⟨(R u71 Z751 71),Z1557,Z2485,Z3503⟩,⟨Z908,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u60 Z2662 60),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4017,(R u1 Z44 1),(R u1 Z44 1)⟩,Z952,Z1859,(R u101 Z2740 101)⟩,⟨⟨(R u1 Z392 1),(R (R Z4149 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1177,Z2145,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z576,Z1389,Z2361,Z3294⟩,⟨Z802,Z1592,Z2554,Z3663⟩⟩,⟨⟨⟨Z158,Z4042,Z158,Z158⟩,Z999,(R u37 Z1907 37),Z2796⟩,⟨(R u78 Z467 78),Z1222,(R (R Z2194 u44 44) u171 171),Z3105⟩,⟨(R u78 Z631 78),(R (R Z1468 u30 30) u157 157),Z2401,Z3351⟩,⟨Z864,(R u94 Z1647 94),Z2593,Z3813⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4067,(R Z192 u67 67),(R Z192 u67 67)⟩,Z1028,Z2026,(R u57 Z2922 57)⟩,⟨Z493,(R u121 Z1271 121),Z2260,(R u121 Z3144 121)⟩,⟨(R u7 Z719 7),(R u94 Z1539 94),Z2444,Z3427⟩,⟨Z891,Z1753,Z2643,Z3952⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4113,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1129,(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨Z531,Z1341,(R u101 Z2320 101),Z3231⟩,⟨Z775,Z1562,(R u57 Z2490 57),Z3524⟩,⟨Z913,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2677,(R (R Z3995 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4001,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,Z1831,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u7 Z344 7),(R (R Z4136 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1143 7),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨(R Z545 u67 67),(R (R Z1362 u28 28) u155 155),Z2332,(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z780 u14 14),Z1571,(R u57 Z2506 57),Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4026,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z968 u67 67),Z1867,Z2760⟩,⟨⟨(R u65 Z421 65),Z4156,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1193,Z2164,(R u57 Z3011 57)⟩,⟨Z589,Z1421,(R u78 Z2371 78),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u1 Z814 1),Z1600,(R (R Z2566 u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4048,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1006,(R u37 Z1914 37),Z2806⟩,⟨Z476,(R u57 Z1242 57),Z2218,(R u57 Z3116 57)⟩,⟨(R u94 (R u78 Z686 78) 94),Z1499,Z2411,Z3384⟩,⟨Z875,Z1727,(R Z2615 u179 179),Z3824⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4074,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1060,Z2050,(R u57 Z2927 57)⟩,⟨Z503,(R u121 Z1280 121),(R Z2274 u124 124),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z739 71),(R u94 Z1544 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3469⟩,⟨Z899,(R Z1760 u97 97),(R u60 Z2649 60),Z3980⟩⟩⟩,⟨⟨⟨⟨Z35,Z4009,Z35,Z35⟩,Z928,(R (R Z1844 u44 44) u164 164),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z365 71),Z4141,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),Z2126,(R u121 Z2978 121)⟩,⟨Z557,(R (R Z1366 u28 28) u155 155),Z2343,Z3258⟩,⟨Z791,Z1584,(R u121 Z2523 121),Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4030 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2773⟩,⟨⟨Z443,Z4161,Z443,Z443⟩,(R Z1205 u56 56),Z2168,(R u57 Z3015 57)⟩,⟨Z595,Z1426,Z2376,Z3321⟩,⟨(R u65 Z840 65),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2578,Z3746⟩⟩,⟨⟨⟨Z182,Z4057,Z182,Z182⟩,Z1015,(R u101 Z1936 101),(R (R Z2830 u39 39) u56 56)⟩,⟨Z480,(R u57 Z1250 57),Z2222,(R u57 Z3124 57)⟩,⟨(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z1532 78) 94),Z2420,Z3390⟩,⟨Z879,(R Z1734 u33 33),(R Z2620 u179 179),Z3868⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4105,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1077,(R (R Z2060 u103 103) u120 120),(R u121 Z2931 121)⟩,⟨(R Z515 u3 3),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u37 Z2281 37),Z3192⟩,⟨(R u71 Z746 71),Z1554,Z2482,Z3495⟩,⟨Z905,Z1773,(R u60 Z2656 60),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4013 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,Z944,Z1854,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z369 71),Z4146,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1172 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1384,(R Z2354 u14 14),Z3262⟩,⟨(R u78 Z797 78),Z1589,(R Z2537 u97 97),Z3647⟩⟩,⟨⟨⟨Z155,Z4035,Z155,Z155⟩,(R (R Z995 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2784⟩,⟨Z460,Z1213,Z2188,(R u121 Z3039 121)⟩,⟨Z599,Z1437,Z2388,Z3325⟩,⟨(R u65 Z849 65),(R u94 Z1634 94),Z2590,Z3757⟩⟩,⟨⟨⟨Z187,(R (R Z4061 u56 56) u120 120),Z187,Z187⟩,Z1020,(R u101 Z1941 101),(R (R Z2855 u103 103) u120 120)⟩,⟨(R u78 Z484 78),(R u121 Z1265 121),Z2254,(R u121 Z3138 121)⟩,⟨(R u7 Z710 7),(R u94 (R u78 Z1536 78) 94),(R Z2432 u103 103),Z3420⟩,⟨Z884,Z1750,Z2639,Z3944⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4109,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R (R Z1097 u30 30) u150 150),(R u57 Z2070 57),(R u121 Z2935 121)⟩,⟨Z525,Z1322,(R u101 Z2313 101),Z3211⟩,⟨Z758,Z1558,Z2486,Z3505⟩,⟨Z909,Z1799,Z2663,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4018,(R u1 Z45 1),(R u1 Z45 1)⟩,Z954,Z1860,(R u101 Z2742 101)⟩,⟨⟨(R u1 Z396 1),Z4151,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1182,Z2148,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z577,Z1390,(R u78 Z2362 78),Z3300⟩,⟨Z803,Z1594,Z2560,Z3665⟩⟩,⟨⟨⟨Z160,Z4043,Z160,Z160⟩,Z1000,(R u37 Z1908 37),Z2797⟩,⟨Z469,Z1225,(R (R Z2195 u44 44) u171 171),(R u57 Z3106 57)⟩,⟨(R u78 Z632 78),(R (R Z1469 u30 30) u157 157),(R Z2404 u39 39),Z3352⟩,⟨Z865,Z1657,Z2594,Z3816⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4070,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R Z1046 u5 5),Z2029,(R u57 Z2923 57)⟩,⟨Z496,(R u121 Z1274 121),Z2262,(R u121 Z3149 121)⟩,⟨(R u7 Z722 7),(R u94 (R u78 Z1540 78) 94),Z2450,Z3430⟩,⟨Z892,Z1754,Z2644,Z3953⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4132,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1132 7),(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨Z535,Z1352,(R u101 Z2322 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z776,Z1563,(R u57 Z2493 57),Z3545⟩,⟨Z915,Z1818,Z2683,Z3997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478454 ok2478454)
