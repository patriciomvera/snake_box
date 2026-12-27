import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1723561 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 1859763) (lf 141839281831940) (lf 141839281831940)) (node (lf 7084274890716363292816) (lf 3187075) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12416639145) (lf 53332287332377)) (node (node (lf 11678236816) (lf 70927023841377) (lf 11678236816) (lf 11678236816)) (node (lf 30239724199971) (lf 123156845821996) (lf 30239724199971) (lf 30239724199971)) (lf 103915996946589) (lf 9298154428528259072156)) (node (node (lf 7822230220957885309060) (lf 3424547) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 59926672416805) (lf 139653010145376) (lf 59926672416805) (lf 59926672416805)) (lf 869299194305052832) (lf 1062977070778040484)) (node (node (lf 121506572230805) (lf 3162443) (lf 121506572230805) (lf 121506572230805)) (lf 7084346957107568115856) (lf 14027432133) (lf 59930162339885))) (node (node (node (lf 11074084997) (lf 8389615707) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 85772107743256) (lf 11476983971) (lf 11476983971)) (lf 94905178115550791936065562) (lf 6107586587)) (node (node (lf 14027071633) (lf 3449251) (lf 14027071633) (lf 14027071633)) (node (lf 22542605918217) (lf 102266795671606) (lf 22542605918217) (lf 22542605918217)) (lf 69823350956063) (lf 106389051217826615441096736)) (node (node (lf 48929945346069) (lf 3375405) (lf 48929945346069) (lf 48929945346069)) (lf 6936768500368374268044) (lf 125908377247941) (lf 1071984270166999238)) (node (node (lf 6375596059) (lf 3473749) (lf 6375596059) (lf 6375596059)) (lf 12282388643) (lf 1513262256791060496) (lf 139104127590573))) (node (node (node (lf 9740205143287027277828) (lf 2072701) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 55528894308389) (lf 98966515908636) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504349) (lf 68725718605853)) (node (node (lf 1220629) (lf 3260687) (lf 1220629) (lf 1220629)) (node (lf 92919941079177) (lf 126456320278586) (lf 92919941079177) (lf 92919941079177)) (lf 140200686117039) (lf 1013430876934635680)) (node (node (lf 6789122479188201341064) (lf 3473719) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 91277957943850287122169894) (lf 44535120437257) (lf 15638257865)) (node (node (lf 18144022470681) (lf 3514795) (lf 18144022470681) (lf 18144022470681)) (lf 846777897163571364) (lf 14698586323) (lf 140203773452463))) (node (node (node (lf 42334217805837) (lf 69826975096895) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905424130181) (lf 105564391079976) (lf 125905424130181) (lf 125905424130181)) (lf 106115557187765) (lf 139103053766869)) (node (node (lf 99516071190675) (lf 3490073) (lf 99516071190675) (lf 99516071190675)) (node (lf 10994736874783114616866) (lf 138551887888456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 70922862583869) (lf 1876069)) (node (node (lf 120409073885339) (lf 3506497) (lf 120409073885339) (lf 120409073885339)) (lf 35737416605713) (lf 181426532859980) (lf 7449960547)) (node (node (lf 88521357631641) (lf 3162479) (lf 88521357631641) (lf 88521357631641)) (lf 101717107957927) (lf 12544182333624451366932) (lf 129757943038128)))) (node (node (node (node (lf 10872832132) (lf 8523800631) (lf 10872832132) (lf 10872832132)) (node (lf 8265006124671490523280) (lf 3416479) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12416622761) (lf 14564368585)) (node (node (lf 2214731785) (lf 1729453183866765376) (lf 2214731785) (lf 2214731785)) (node (lf 10847144912193109426215) (lf 139649520484396) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 7084401006900703232156) (lf 1576312652513886238)) (node (node (lf 30238650343447) (lf 3227943) (lf 30238650343447) (lf 30238650343447)) (node (lf 90673421238059478307651596) (lf 138553901154406) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 55530505183301) (lf 1892455)) (node (node (lf 6936696433977169445004) (lf 3293515) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 3557187619) (lf 15906480325) (lf 15906726117))) (node (node (node (lf 13221601413) (lf 8523833403) (lf 13221601413) (lf 13221601413)) (node (lf 8338730055520019054755) (lf 100065759117336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7010609527555859234970) (lf 14832853203)) (node (node (lf 1543675923) (lf 3522821) (lf 1543675923) (lf 1543675923)) (node (lf 57727112241161) (lf 1490998) (lf 57727112241161) (lf 57727112241161)) (lf 69823216705583) (lf 123710025212121)) (node (node (lf 10330320810210796666888) (lf 3457327) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8707709974640019669132) (lf 1026932878649892996) (lf 1908841)) (node (node (lf 86441664369572614550798358) (lf 3391835) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1482805) (lf 15101206733) (lf 1957999))) (node (node (node (lf 110511187435657) (lf 14020102025499227422780) (lf 110511187435657) (lf 110511187435657)) (node (lf 55528894275589) (lf 109961632350236) (lf 55528894275589) (lf 55528894275589)) (lf 68723570860061) (lf 68725987057741)) (node (node (lf 46732801122323) (lf 3358995) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716168319113) (lf 116561118134336) (lf 101716168319113) (lf 101716168319113)) (lf 140200551866551) (lf 6778806307)) (node (node (lf 7969822190145161576584) (lf 3391803) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11745452199) (lf 99135754527527676485877768) (lf 15638241449)) (node (node (lf 53330676293663) (lf 3391845) (lf 53330676293663) (lf 53330676293663)) (lf 846777897163456660) (lf 1744981) (lf 16040960177))) (node (node (node (lf 95117487743109) (lf 115457138711704186634616894) (lf 95117487743109) (lf 95117487743109)) (node (lf 125906229436549) (lf 123156577386536) (lf 125906229436549) (lf 125906229436549)) (lf 103916399665325) (lf 139103322218709)) (node (node (lf 86321931657349) (lf 3277083) (lf 86321931657349) (lf 86321931657349)) (node (lf 102815948431523) (lf 125358553464916) (lf 102815948431523) (lf 102815948431523)) (lf 35738221944865) (lf 59930162274341)) (node (node (lf 981871590655615122) (lf 3227973) (lf 981871590655615122) (lf 981871590655615122)) (lf 106114751783085) (lf 15705260236) (lf 15906726115)) (node (node (lf 123705863954585) (lf 3285391) (lf 123705863954585) (lf 123705863954585)) (lf 855785096552530086) (lf 119311307530437) (lf 974899)))) (node (node (node (node (lf 2483101701) (lf 1900760) (lf 2483101701) (lf 2483101701)) (node (lf 6644080675) (lf 3539325) (lf 6644080675) (lf 6644080675)) (lf 12416524441) (lf 15101272217)) (node (node (lf 5436219409) (lf 3227907) (lf 5436219409) (lf 5436219409)) (node (lf 127005338443943) (lf 109963242962996) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244535) (lf 140202833862815)) (node (node (lf 100615985504407) (lf 3424553) (lf 100615985504407) (lf 100615985504407)) (lf 103915728511147) (lf 55531042086981) (lf 61029808136231)) (node (node (lf 8117414155484147122316) (lf 3211601) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 3691405331) (lf 15906480269) (lf 139104127639725))) (node (node (node (lf 7231862348606289805445) (lf 16980599019) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528088969251) (lf 116558433779736) (lf 55528088969251) (lf 55528088969251)) (lf 9224218816401005428890) (lf 14967070875)) (node (node (lf 3422773267) (lf 3326217) (lf 3422773267) (lf 3422773267)) (node (lf 57727649128457) (lf 138550679928886) (lf 57727649128457) (lf 57727649128457)) (lf 96114251522628260181950494) (lf 123710025113761)) (node (node (lf 10330573015638421438472) (lf 3391797) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3288719399) (lf 1638599) (lf 57731139051561)) (node (node (lf 14966595743) (lf 3244383) (lf 14966595743) (lf 14966595743)) (lf 1387141674136125460) (lf 123709085524113) (lf 1648378493627318318))) (node (node (node (lf 900803498022609028) (lf 139105000063164) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 99517413499043) (lf 125354795368476) (lf 99517413499043) (lf 99517413499043)) (lf 35738221912093) (lf 68725718556701)) (node (node (lf 46730922074117) (lf 3211543) (lf 46730922074117) (lf 46730922074117)) (node (lf 8560118009301034123400) (lf 126456722931776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833759) (lf 13060772241828668530722)) (node (node (lf 32437539397651) (lf 3211583) (lf 32437539397651) (lf 32437539397651)) (lf 16040452263) (lf 119311039013061) (lf 1908937)) (node (node (lf 35736342732817) (lf 3539301) (lf 35736342732817) (lf 35736342732817)) (lf 34638307581975) (lf 51132995625029) (lf 15906709713))) (node (node (node (lf 95118293049477) (lf 140204578824383) (lf 95118293049477) (lf 95118293049477)) (node (lf 8412526037914533249156) (lf 139649252048936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021037) (lf 139103322218653)) (node (node (lf 117110136316053) (lf 3440925) (lf 117110136316053) (lf 117110136316053)) (node (lf 1053937981860438178) (lf 1835104) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11806492703664705601568) (lf 13134568224772871192612)) (node (node (lf 51129237069845) (lf 3227975) (lf 51129237069845) (lf 51129237069845)) (lf 97318390276241) (lf 7315529805) (lf 15772442795)) (node (node (lf 123705863938201) (lf 3359091) (lf 123705863938201) (lf 123705863938201)) (lf 855784546461073558) (lf 119311307415701) (lf 811091)))) (node (node (node (node (lf 2483200005) (lf 15571026104) (lf 2483200005) (lf 2483200005)) (node (lf 11208532131) (lf 3441023) (lf 11208532131) (lf 11208532131)) (lf 94902964506261946789871642) (lf 6376104027)) (node (node (lf 10805715081) (lf 3293443) (lf 10805715081) (lf 10805715081)) (node (lf 1035923583082487970) (lf 125356405981236) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 35738356211759) (lf 139652943790238)) (node (node (lf 100066162565266) (lf 3195179) (lf 100066162565266) (lf 100066162565266)) (lf 103915728511141) (lf 11953940561512800755716) (lf 108203214755541699262988326)) (node (node (lf 2214846487) (lf 3227987) (lf 2214846487) (lf 2214846487)) (lf 12550840499) (lf 53331750395921) (lf 16980484301))) (node (node (node (lf 22541666230281) (lf 17114816731) (lf 22541666230281) (lf 22541666230281)) (node (lf 29140078370853) (lf 138548666662936) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026797) (lf 53332555817045)) (node (node (lf 14161191059) (lf 3326221) (lf 14161191059) (lf 14161191059)) (node (lf 10920940892388331929608) (lf 116560715481146) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 140200686117051) (lf 1013431976714764496)) (node (node (lf 101715631349909) (lf 3522869) (lf 101715631349909) (lf 101715631349909)) (lf 4228243499) (lf 44535120453701) (lf 128108608659625)) (node (node (lf 12819095703) (lf 3375457) (lf 12819095703) (lf 12819095703)) (lf 103916265447589) (lf 1728595) (lf 17114718443))) (node (node (node (lf 24740152582149) (lf 2089087) (lf 24740152582149) (lf 24740152582149)) (node (lf 95119098552453) (lf 94569274638376) (lf 95119098552453) (lf 95119098552453)) (lf 68723570810925) (lf 105181121517887267174711324)) (node (node (lf 46732801187861) (lf 3375385) (lf 46732801187861) (lf 46732801187861)) (node (lf 58827026571307) (lf 1638472) (lf 58827026571307) (lf 58827026571307)) (lf 9371806279240076607646) (lf 15772475619)) (node (node (lf 10404369013426501148690) (lf 3375425) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35737416622125) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 53330676293657) (lf 3539303) (lf 53330676293657) (lf 53330676293657)) (lf 11437512784544503578662) (lf 48933972254741) (lf 130857723297968))) (node (node (node (lf 148437157003280) (lf 140204511707326) (lf 148437157003280) (lf 148437157003280)) (node (lf 56627600613411) (lf 105564659515436) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472885) (lf 139103053652125)) (node (node (lf 117110136283269) (lf 3178785) (lf 117110136283269) (lf 117110136283269)) (node (lf 26941055131661) (lf 2080894) (lf 26941055131661) (lf 26941055131661)) (lf 106115691421881) (lf 125909316706469)) (node (node (lf 88521223397517) (lf 3424585) (lf 88521223397517) (lf 88521223397517)) (lf 11879686289) (lf 5167947789) (lf 59930565189677)) (node (node (lf 106113677861009) (lf 3539315) (lf 106113677861009) (lf 106113677861009)) (lf 12416639157) (lf 990909030104334484) (lf 2056419))))) (node (node (node (node (node (lf 1204357) (lf 1728691) (lf 1204357) (lf 1204357)) (node (lf 8264866511433774596240) (lf 3219847) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12416639129) (lf 48933972287513)) (node (node (lf 1187857) (lf 70927023841345) (lf 1187857) (lf 1187857)) (node (lf 56628540137507) (lf 125355869110316) (lf 56628540137507) (lf 56628540137507)) (lf 139100905971885) (lf 1826911)) (node (node (lf 1237015) (lf 3506467) (lf 1237015) (lf 1237015)) (node (lf 59926672416781) (lf 126459138850916) (lf 59926672416781) (lf 59926672416781)) (lf 869299194036617376) (lf 1044961022799544484)) (node (node (lf 121508719730843) (lf 3195211) (lf 121508719730843) (lf 121508719730843)) (lf 1466419) (lf 14832771277) (lf 68726792233005))) (node (node (node (lf 13221568645) (lf 8389615675) (lf 13221568645) (lf 13221568645)) (node (lf 12013854883) (lf 92369177608216) (lf 12013854883) (lf 12013854883)) (lf 94905178124557991190806554) (lf 8255135771)) (node (node (lf 14027202705) (lf 3457285) (lf 14027202705) (lf 14027202705)) (node (lf 57727112241189) (lf 105565330604086) (lf 57727112241189) (lf 57727112241189)) (lf 34638576148527) (lf 106390194929471084095537184)) (node (node (lf 18143619768329) (lf 3391789) (lf 18143619768329) (lf 18143619768329)) (lf 8707709976289488486564) (lf 117111747289221) (lf 1071984270166999206)) (node (node (lf 4228112407) (lf 3490133) (lf 4228112407) (lf 4228112407)) (lf 12282388627) (lf 1513262256791027728) (lf 130307497500845))) (node (node (node (lf 9740205152083120300036) (lf 70926889492573) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 55528088969221) (lf 100066027552796) (lf 55528088969221) (lf 55528088969221)) (lf 68723570860085) (lf 53332555767885)) (node (node (lf 29138736029715) (lf 3293455) (lf 29138736029715) (lf 29138736029715)) (node (lf 128104447402149) (lf 138550948364346) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117023) (lf 1859683)) (node (node (lf 7969714099905612644488) (lf 3506487) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11879702695) (lf 57729259970569) (lf 15638257833)) (node (node (lf 35736342749213) (lf 3539297) (lf 35736342749213) (lf 35736342749213)) (lf 846777897163571348) (lf 14295916691) (lf 1144045712696983726))) (node (node (node (lf 9887797112474236461060) (lf 69826438225983) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 99517413499013) (lf 109962437656616) (lf 99517413499013) (lf 99517413499013)) (lf 106115557187757) (lf 121510733455517)) (node (node (lf 99516339626131) (lf 3522841) (lf 99516339626131) (lf 99516339626131)) (node (lf 10994736881380318609451) (lf 139651399532616) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 35738356162593) (lf 59930162520101)) (node (node (lf 102815008776339) (lf 3522881) (lf 102815008776339) (lf 102815008776339)) (lf 35737416572945) (lf 1794253) (lf 7449960491)) (node (node (lf 106113677910173) (lf 3211631) (lf 106113677910173) (lf 106113677910173)) (lf 105015777091751) (lf 12544200348022960848916) (lf 1007735)))) (node (node (node (node (lf 1089541) (lf 7986798647) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 3441021) (lf 1335331) (lf 1335331)) (lf 12416622745) (lf 119311307448473)) (node (node (lf 3288473609) (lf 3162371) (lf 3288473609) (lf 3288473609)) (node (lf 10847144912193109418018) (lf 100067638165556) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 9298023808194401632412) (lf 1576329145255452702)) (node (node (lf 1252017190694215698) (lf 3326247) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 90673421238057828838834188) (lf 139653412798566) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 55531042054213) (lf 61029942616103)) (node (node (lf 8117288054694580748428) (lf 3342667) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 3557187603) (lf 13758931085) (lf 16980484331))) (node (node (node (lf 11074183301) (lf 8255266875) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 102264782405656) (lf 1351717) (lf 1351717)) (lf 9224227824150620029098) (lf 16846135515)) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (node (lf 26940786647049) (lf 123157516910646) (lf 26940786647049) (lf 26940786647049)) (lf 69823216705567) (lf 123710025212065)) (node (node (lf 10330573015638421454868) (lf 3178801) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 8707709976289488437388) (lf 1026937276964839556) (lf 57731273498697)) (node (node (lf 10805829787) (lf 3490139) (lf 10805829787) (lf 10805829787)) (lf 33538661720085) (lf 123709085556881) (lf 69826438324327))) (node (node (node (lf 110512261177481) (lf 14020088513050138345532) (lf 110512261177481) (lf 110512261177481)) (node (lf 88255274378863047984037892) (lf 116558702215196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738221977645) (lf 68725987057693)) (node (node (lf 29139004497941) (lf 3490067) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716705222793) (lf 1572928) (lf 101716705222793) (lf 101716705222793)) (lf 140200551866543) (lf 7181492323)) (node (node (lf 7969822190145161560200) (lf 3440955) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819226795) (lf 99135754527527676485861384) (lf 15638241481)) (node (node (lf 18143888220177) (lf 3424613) (lf 18143888220177) (lf 18143888220177)) (lf 1499191) (lf 51133264076883) (lf 16040927441))) (node (node (node (lf 95118293082253) (lf 115457138711704186097745982) (lf 95118293082253) (lf 95118293082253)) (node (lf 6641602578041397330052) (lf 125355600674856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665309) (lf 123709890928797)) (node (node (lf 99516339658901) (lf 3326235) (lf 99516339658901) (lf 99516339658901)) (node (lf 129205167038635) (lf 126458065109076) (lf 129205167038635) (lf 129205167038635)) (lf 70922862469153) (lf 13134568226422340206660)) (node (node (lf 981886983952621714) (lf 3342661) (lf 981886983952621714) (lf 981886983952621714)) (lf 11879702701) (lf 1679437) (lf 15906726059)) (node (node (lf 123708011454623) (lf 3309935) (lf 123708011454623) (lf 123708011454623)) (lf 855785096552530070) (lf 119311307530389) (lf 1007715)))) (node (node (node (node (lf 4630585349) (lf 1900728) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 3359103) (lf 2886000675) (lf 2886000675)) (lf 7084382990303170461848) (lf 14564270233)) (node (node (lf 82209907429036952849055752) (lf 3252619) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 127005875314855) (lf 116560312827956) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244527) (lf 140202699612319)) (node (node (lf 100615985488019) (lf 3457321) (lf 100615985488019) (lf 100615985488019)) (lf 103915460059301) (lf 46734412128261) (lf 65427854647335)) (node (node (lf 8117414157133615890572) (lf 3244369) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 3959840803) (lf 8707854109071898083468) (lf 16980484325))) (node (node (node (lf 1122313) (lf 16980599003) (lf 1122313) (lf 1122313)) (node (lf 29140078338083) (lf 1245208) (lf 29140078338083) (lf 29140078338083)) (lf 9224227823600260169882) (lf 14698569883)) (node (node (lf 82814444134824463330082835) (lf 3178765) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 10920688686960707141640) (lf 139650191573046) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691405495) (lf 123709890961617)) (node (node (lf 119307280507029) (lf 3424565) (lf 119307280507029) (lf 119307280507029)) (lf 4228259887) (lf 15436677319) (lf 1621353597059760200)) (node (node (lf 10671579287) (lf 3277151) (lf 10671579287) (lf 10671579287)) (lf 1387137825643986964) (lf 14027399313) (lf 1648386740300103726))) (node (node (node (lf 900812294115631236) (lf 139104999932092) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 125905692565667) (lf 126454307012636) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311917) (lf 68725718491165)) (node (node (lf 46732801155093) (lf 3227927) (lf 46732801155093) (lf 46732801155093)) (node (lf 8560118009301034107016) (lf 138551351017536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7084410014100092207262) (lf 15504023779)) (node (node (lf 50031738724379) (lf 3244351) (lf 50031738724379) (lf 50031738724379)) (lf 16040583343) (lf 128107668906181) (lf 1908905)) (node (node (lf 53330676293661) (lf 3359079) (lf 53330676293661) (lf 53330676293661)) (lf 65425170161687) (lf 51132995624981) (lf 15906709681))) (node (node (node (lf 112711552966797) (lf 140204578693311) (lf 112711552966797) (lf 112711552966797)) (node (lf 8412526040113757855876) (lf 98967589650476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021021) (lf 139103053717709)) (node (node (lf 99516339626117) (lf 3490077) (lf 99516339626117) (lf 99516339626117)) (node (lf 1053944579064422562) (lf 1867876) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 96718788228421268288176160) (lf 13134568226422339960868)) (node (node (lf 85837127663781805736280084) (lf 3342663) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11879686313) (lf 5436448781) (lf 9224444023324234498218)) (node (node (lf 106113677893777) (lf 3391859) (lf 106113677893777) (lf 106113677893777)) (lf 106115288719541) (lf 990910679573217476) (lf 811059)))) (node (node (node (node (lf 4630814725) (lf 2056315) (lf 4630814725) (lf 4630814725)) (node (lf 11476967587) (lf 3473791) (lf 11476967587) (lf 11476967587)) (lf 94905178124558541550665770) (lf 6241869907)) (node (node (lf 11879456905) (lf 3326211) (lf 11879456905) (lf 11879456905)) (node (lf 1035927981531652258) (lf 126455917625396) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 35738356211743) (lf 1843297)) (node (node (lf 1253401) (lf 3244331) (lf 1253401) (lf 1253401)) (lf 103915728511117) (lf 117111747322053) (lf 108203214782563297027211302)) (node (node (lf 6375612447) (lf 3375445) (lf 6375612447) (lf 6375612447)) (lf 12148170915) (lf 53331750363153) (lf 16980484269))) (node (node (node (lf 40133852274697) (lf 17114816699) (lf 40133852274697) (lf 40133852274697)) (node (lf 24741763391493) (lf 139648178307096) (lf 24741763391493) (lf 24741763391493)) (lf 35738222026781) (lf 68725987057755)) (node (node (lf 10403111059) (lf 3162383) (lf 10403111059) (lf 10403111059)) (node (lf 10920940892388331913224) (lf 1523770) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 106115691372719) (lf 1013431976714764448)) (node (node (lf 119307817394325) (lf 3359031) (lf 119307817394325) (lf 119307817394325)) (lf 7449468971) (lf 40136939708425) (lf 1908967)) (node (node (lf 14966579351) (lf 3408225) (lf 14966579351) (lf 14966579351)) (lf 103916265447573) (lf 6107603027) (lf 17114718439))) (node (node (node (lf 24740957921293) (lf 70927023792191) (lf 24740957921293) (lf 24740957921293)) (node (lf 125905692598437) (lf 98967321215016) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810909) (lf 123709890978005)) (node (node (lf 46732801122309) (lf 3408153) (lf 46732801122309) (lf 46732801122309)) (node (lf 32438613270563) (lf 123158724870216) (lf 32438613270563) (lf 32438613270563)) (lf 1581121) (lf 15504007331)) (node (node (lf 87421711769747) (lf 3408193) (lf 87421711769747) (lf 87421711769747)) (lf 35737416622121) (lf 745549) (lf 7449976939)) (node (node (lf 53330676293649) (lf 3211625) (lf 53330676293649) (lf 53330676293649)) (lf 11437512784544503578646) (lf 51132995510293) (lf 1071986469257216176))) (node (node (node (lf 1302673) (lf 140204511576254) (lf 1302673) (lf 1302673)) (node (lf 30239724216359) (lf 109962706092076) (lf 30239724216359) (lf 30239724216359)) (lf 106115557073053) (lf 9298167940976811344076)) (node (node (lf 7822122132367603810436) (lf 3293473) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 59926672416811) (lf 125359358771296) (lf 59926672416811) (lf 59926672416811)) (lf 106115557171377) (lf 130307766132901)) (node (node (lf 103914654638235) (lf 3457353) (lf 103914654638235) (lf 103914654638235)) (lf 12953460905) (lf 7315628109) (lf 68726792478765)) (node (node (lf 123705863905425) (lf 3162487) (lf 123705863905425) (lf 123705863905425)) (lf 106115288719513) (lf 990910679573102740) (lf 2056403))))) (node (node (node (node (node (lf 1335429) (lf 137454121795762) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773784) (lf 3375485) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115288703129) (lf 53332287234073)) (node (node (lf 1140957193) (lf 70927023611969) (lf 1140957193) (lf 1140957193)) (node (lf 56628540203047) (lf 126455380754476) (lf 56628540203047) (lf 56628540203047)) (lf 139100905971869) (lf 69825498701915)) (node (node (lf 17044108140563) (lf 3522851) (lf 17044108140563) (lf 17044108140563)) (node (lf 90671650296583557193433100) (lf 138553766936676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 869298094524989600) (lf 1062975421309026468)) (node (node (lf 103914654638229) (lf 3244363) (lf 103914654638229) (lf 103914654638229)) (lf 3691421747) (lf 15906513101) (lf 13429720636300764741676))) (node (node (node (lf 10000375941) (lf 8523833451) (lf 10000375941) (lf 10000375941)) (node (lf 15235080355) (lf 94568200896536) (lf 15235080355) (lf 15235080355)) (lf 105015911211163) (lf 104576584825608357357961242)) (node (node (lf 7674638256168252833928) (lf 3482023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26940786663433) (lf 109963377180726) (lf 26940786663433) (lf 26940786663433)) (lf 34638576148511) (lf 106390194929471083827036192)) (node (node (lf 48930482233367) (lf 3457325) (lf 48930482233367) (lf 48930482233367)) (lf 8707655931444491223180) (lf 125908377182341) (lf 1044962122311188646)) (node (node (lf 6375596055) (lf 3539285) (lf 6375596055) (lf 6375596055)) (lf 12550824099) (lf 14027432137) (lf 139104127393965))) (node (node (node (lf 92919001325701) (lf 14020102025499227553884) (lf 92919001325701) (lf 92919001325701)) (node (lf 29140078338053) (lf 102265050841116) (lf 29140078338053) (lf 29140078338053)) (lf 33539064438813) (lf 68725987057749)) (node (node (lf 46730922074131) (lf 3326223) (lf 46730922074131) (lf 46730922074131)) (node (lf 101716705222823) (lf 139650460008506) (lf 101716705222823) (lf 101716705222823)) (lf 105015911309487) (lf 6913040483)) (node (node (lf 7969822190145161576596) (lf 3522871) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819243183) (lf 99135164195684672269221896) (lf 1908965)) (node (node (lf 35736342749209) (lf 3228003) (lf 35736342749209) (lf 35736342749209)) (lf 828761849185206420) (lf 14698569875) (lf 16040960233))) (node (node (node (lf 9887797121270329483268) (lf 115457138711704186634747998) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 125906229502117) (lf 116559507521576) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187741) (lf 139103053766813)) (node (node (lf 117108525670547) (lf 3195163) (lf 117108525670547) (lf 117108525670547)) (node (lf 10994736881380184383522) (lf 1736788) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 70922862583857) (lf 59930430971973)) (node (node (lf 120409073868947) (lf 3547567) (lf 120409073868947) (lf 120409073868947)) (lf 11215841098488869093392) (lf 1925325) (lf 109412288176133265261609002)) (node (node (lf 123705863954589) (lf 3244399) (lf 123705863954589) (lf 123705863954589)) (lf 105015777091735) (lf 12544200349672429617172) (lf 974947)))) (node (node (node (node (lf 872488965) (lf 1684415537855905846) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 3473789) (lf 2617548835) (lf 2617548835)) (lf 12953526441) (lf 14564368537)) (node (node (lf 5435957257) (lf 3187075) (lf 5435957257) (lf 5435957257)) (node (lf 100616656707747) (lf 102266661453876) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808193998979228) (lf 1576329145188302878)) (node (node (lf 1252030385236402194) (lf 3375401) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 90673421238059478307602444) (lf 139654889193596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 46734143692805) (lf 57731273252903)) (node (node (lf 8117414157133615939732) (lf 3490125) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3959873587) (lf 15906611405) (lf 15906726061))) (node (node (node (lf 13221666949) (lf 8255135803) (lf 13221666949) (lf 13221666949)) (node (lf 24741763391523) (lf 105563317338136) (lf 24741763391523) (lf 24741763391523)) (lf 9224227824150620029082) (lf 14832853147)) (node (node (lf 3422724115) (lf 3178761) (lf 3422724115) (lf 3422724115)) (node (lf 57727649128485) (lf 125356540198966) (lf 57727649128485) (lf 57727649128485)) (lf 69823216672815) (lf 123710025179345)) (node (node (lf 10330573011789929414664) (lf 3309873) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1433647) (lf 21878079559) (lf 57731273498665)) (node (node (lf 10805829783) (lf 3277149) (lf 10805829783) (lf 10805829783)) (lf 11363464594523139899412) (lf 14027432081) (lf 69826438324271))) (node (node (node (lf 110512261243017) (lf 14020102025498287898684) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119098552483) (lf 1277980) (lf 95119098552483) (lf 95119098552483)) (lf 35738221977629) (lf 68725718556749)) (node (node (lf 46731190542357) (lf 3178773) (lf 46731190542357) (lf 46731190542357)) (node (lf 8560118009301034123428) (lf 123158187999296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866527) (lf 6913024035)) (node (node (lf 1269787) (lf 3522875) (lf 1269787) (lf 1269787)) (lf 16040452267) (lf 119310502125765) (lf 15638241449)) (node (node (lf 35736342732825) (lf 3457381) (lf 35736342732825) (lf 35736342732825)) (lf 34638307680279) (lf 48933972369477) (lf 16040927409))) (node (node (node (lf 112710479126669) (lf 115457138711701987074490430) (lf 112710479126669) (lf 112710479126669)) (node (lf 8412526040113757855906) (lf 126455112319016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 139100906021045) (lf 139103322218701)) (node (node (lf 117108525703317) (lf 3375389) (lf 117108525703317) (lf 117108525703317)) (node (lf 102816082649251) (lf 138552693194836) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779502624) (lf 13134568226422340206628)) (node (node (lf 1286173) (lf 3162439) (lf 1286173) (lf 1286173)) (lf 11879702697) (lf 5436448837) (lf 16040943843)) (node (node (lf 88521223381137) (lf 3342703) (lf 88521223381137) (lf 88521223381137)) (lf 828762948696850582) (lf 121510599237829) (lf 1007699)))) (node (node (node (node (lf 2483134469) (lf 1769656) (lf 2483134469) (lf 2483134469)) (node (lf 6644129827) (lf 3383707) (lf 6644129827) (lf 6644129827)) (lf 1531963) (lf 1008925627771322520)) (node (node (lf 10805715085) (lf 3260675) (lf 10805715085) (lf 10805715085)) (node (lf 127005875298467) (lf 1474612) (lf 127005875298467) (lf 127005875298467)) (lf 35738356244511) (lf 123160269373598)) (node (node (lf 86871620378770) (lf 3506473) (lf 86871620378770) (lf 86871620378770)) (lf 95119232770189) (lf 55531042021381) (lf 108203214782563847118798918)) (node (node (lf 1302559) (lf 3260753) (lf 1302559) (lf 1302559)) (lf 3959840787) (lf 1712209) (lf 15906676941))) (node (node (node (lf 22541666164741) (lf 16980598971) (lf 22541666164741) (lf 22541666164741)) (node (lf 55528357404707) (lf 125354526933016) (lf 55528357404707) (lf 55528357404707)) (lf 1548349) (lf 9224371956933029675162)) (node (node (lf 10134659219) (lf 3195149) (lf 10134659219) (lf 10134659219)) (node (lf 10920940892388331929636) (lf 105565599039546) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 106115691405487) (lf 123709890961569)) (node (node (lf 119307817394327) (lf 3473717) (lf 119307817394327) (lf 119307817394327)) (lf 7449485359) (lf 1884359) (lf 15638257893)) (node (node (lf 12819095707) (lf 3318163) (lf 12819095707) (lf 12819095707)) (lf 11363464594523139899412) (lf 15101206673) (lf 1648386740300070958))) (node (node (node (lf 900812294652502148) (lf 1139548160517701820) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 125906229436579) (lf 138548935098396) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311901) (lf 105180088500219139439820828)) (node (node (lf 29139004465157) (lf 3277079) (lf 29139004465157) (lf 29139004465157)) (node (lf 1400875) (lf 139650862661696) (lf 1400875) (lf 1400875)) (lf 9371810785588751483038) (lf 15772459235)) (node (node (lf 10404224882845128286226) (lf 3277119) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1450033) (lf 8560262142083443769540) (lf 15638012073)) (node (node (lf 35736342700049) (lf 3408231) (lf 35736342700049) (lf 35736342700049)) (lf 65424633159703) (lf 46734814781461) (lf 15638077617))) (node (node (node (lf 253969) (lf 140203773386943) (lf 253969) (lf 253969)) (node (lf 1368103) (lf 100067101294636) (lf 1368103) (lf 1368103)) (lf 106115557138605) (lf 121510330736797)) (node (node (lf 117108525670533) (lf 3522845) (lf 117108525670533) (lf 117108525670533)) (node (lf 1417261) (lf 1884262) (lf 1417261) (lf 1417261)) (lf 11806492703664705503264) (lf 128108474425509)) (node (node (lf 85837127663781805736230924) (lf 3375433) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106114751766673) (lf 6241755205) (lf 1941613)) (node (node (lf 123705863938193) (lf 3424627) (lf 123705863938193) (lf 123705863938193)) (lf 101717107974313) (lf 990910679573217428) (lf 679987)))) (node (node (node (node (lf 78582687194285503361908741) (lf 8523849851) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 12013838499) (lf 3539327) (lf 12013838499) (lf 12013838499)) (lf 94905178124558541550665754) (lf 6241869851)) (node (node (lf 14026940553) (lf 3350935) (lf 14026940553) (lf 14026940553)) (node (lf 1384489) (lf 138550545711156) (lf 1384489) (lf 1384489)) (lf 69823350956087) (lf 53332690051153)) (node (node (lf 18143619768341) (lf 3260715) (lf 18143619768341) (lf 18143619768341)) (lf 103915460010125) (lf 125907840344261) (lf 131407277777063)) (node (node (lf 2080595991) (lf 3391829) (lf 2080595991) (lf 2080595991)) (lf 12148170899) (lf 1513262256791060552) (lf 15906480301))) (node (node (node (lf 40134926016521) (lf 16846250171) (lf 40134926016521) (lf 40134926016521)) (node (lf 55528357437477) (lf 92369446043676) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311931) (lf 68725718605909)) (node (node (lf 14161240211) (lf 3211535) (lf 14161240211) (lf 14161240211)) (node (lf 97318121824421) (lf 123157785346106) (lf 97318121824421) (lf 97318121824421)) (lf 106115691372703) (lf 1013431976714698912)) (node (node (lf 119309428007061) (lf 3408183) (lf 119309428007061) (lf 119309428007061)) (lf 4228243495) (lf 57729259986953) (lf 15638257865)) (node (node (lf 14966841503) (lf 3440993) (lf 14966841503) (lf 14966841503)) (lf 101716973625493) (lf 5704933395) (lf 17114718383))) (node (node (node (lf 24740957888517) (lf 69827243663455) (lf 24740957888517) (lf 24740957888517)) (node (lf 99517145063557) (lf 100066832859176) (lf 99517145063557) (lf 99517145063557)) (lf 68723570745373) (lf 139103322218715)) (node (node (lf 83418980732527781374738436) (lf 3424537) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 58826892337187) (lf 125357748158536) (lf 58826892337187) (lf 58826892337187)) (lf 35738356260913) (lf 15772442787)) (node (node (lf 102815008792731) (lf 3440961) (lf 102815008792731) (lf 102815008792731)) (lf 35737416605737) (lf 876621) (lf 7315742819)) (node (node (lf 87046200935750735069642768) (lf 3457387) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11437512780695877238806) (lf 12544200349672429731908) (lf 130857723101360))) (node (node (node (lf 1433745) (lf 140203706269886) (lf 1433745) (lf 1433745)) (node (lf 56628003282983) (lf 116559775957036) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472877) (lf 8265136760400524181660)) (node (node (lf 7822230220957885309074) (lf 3359011) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33538393350181) (lf 126458870415456) (lf 33538393350181) (lf 33538393350181)) (lf 869299194305118384) (lf 128108474179749)) (node (node (lf 121506840682651) (lf 3490121) (lf 121506840682651) (lf 121506840682651)) (lf 11879653521) (lf 7315496973) (lf 68726792429645)) (node (node (lf 123708011454617) (lf 3252619) (lf 123708011454617) (lf 123708011454617)) (lf 12953526455) (lf 1777753) (lf 2056371))))) (node (node (node (node (node (lf 1335443) (lf 8523800679) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624741008) (lf 3391869) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12953526453) (lf 15101272277)) (node (node (lf 3288473613) (lf 70926889394241) (lf 3288473613) (lf 3288473613)) (node (lf 10847144907794660253730) (lf 138550008840236) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 139100905906333) (lf 69825498701855)) (node (node (lf 30238247673875) (lf 3178789) (lf 30238247673875) (lf 30238247673875)) (node (lf 90673421238059478307651620) (lf 139653278580836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1613893) (lf 1062977070777794724)) (node (node (lf 121508719763613) (lf 3260747) (lf 121508719763613) (lf 121508719763613)) (lf 3959857203) (lf 14832738501) (lf 13429788191944845393964))) (node (node (node (lf 11074117765) (lf 8523833435) (lf 11074117765) (lf 11074117765)) (node (lf 15235113123) (lf 98966247473176) (lf 15235113123) (lf 15235113123)) (lf 138001528610971) (lf 14967087323)) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 57727649128487) (lf 116560447045686) (lf 57727649128487) (lf 57727649128487)) (lf 69823216705591) (lf 106390194929469984315408416)) (node (node (lf 48929945346057) (lf 3522861) (lf 48929945346057) (lf 48929945346057)) (lf 8707709976289488486540) (lf 954875284611965060) (lf 1071984270166769830)) (node (node (lf 6375858207) (lf 3359067) (lf 6375858207) (lf 6375858207)) (lf 12550824083) (lf 114912724066449) (lf 9298226494919463764140))) (node (node (node (lf 110512261111941) (lf 14020102025499227553852) (lf 110512261111941) (lf 110512261111941)) (node (lf 55528894341157) (lf 105563585773596) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860077) (lf 53332555767837)) (node (node (lf 29139004465171) (lf 3457297) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716705222821) (lf 109964048269376) (lf 101716705222821) (lf 101716705222821)) (lf 105015911309471) (lf 7181475939)) (node (node (lf 7969822186296669536392) (lf 3359035) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16040468655) (lf 99135754527523827993837576) (lf 15638241481)) (node (node (lf 53328528793625) (lf 3375461) (lf 53328528793625) (lf 53328528793625)) (lf 846776247694688404) (lf 119860996235410) (lf 16040960209))) (node (node (node (lf 9887797121271134789636) (lf 115457138711704186634747966) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 125905692565637) (lf 1376296) (lf 125905692565637) (lf 125905692565637)) (lf 139101174472891) (lf 123709890928845)) (node (node (lf 117110136283283) (lf 3244315) (lf 117110136283283) (lf 117110136283283)) (node (lf 102816082665643) (lf 123159530176596) (lf 102816082665643) (lf 102816082665643)) (lf 70922862583841) (lf 59930430971941)) (node (node (lf 837756402579759250) (lf 3178821) (lf 837756402579759250) (lf 837756402579759250)) (lf 97318524526761) (lf 1925339) (lf 16040960235)) (node (node (lf 106113677910169) (lf 3260783) (lf 106113677910169) (lf 106113677910169)) (lf 105015642742935) (lf 121510599237843) (lf 974931)))) (node (node (node (node (lf 1409359877) (lf 15638143161) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 3506557) (lf 2885984291) (lf 2885984291)) (lf 12953526425) (lf 15101272265)) (node (node (lf 3288604689) (lf 3195139) (lf 3288604689) (lf 3288604689)) (node (lf 100617059377319) (lf 105565196386356) (lf 100617059377319) (lf 100617059377319)) (lf 1564735) (lf 140202833862875)) (node (node (lf 100615582834835) (lf 3408169) (lf 100615582834835) (lf 100615582834835)) (lf 97318390292645) (lf 55530236715013) (lf 61029808365607)) (node (node (lf 8117414157133615939724) (lf 3178833) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 3691405347) (lf 14832738445) (lf 130307900350637))) (node (node (node (lf 13221798021) (lf 17114833147) (lf 13221798021) (lf 13221798021)) (node (lf 29139809902627) (lf 109961363914776) (lf 29139809902627) (lf 29139809902627)) (lf 9224227824150619963546) (lf 14967070931)) (node (node (lf 1812127763) (lf 3227913) (lf 1812127763) (lf 1812127763)) (node (lf 57727112224777) (lf 126456051843126) (lf 57727112224777) (lf 57727112224777)) (lf 69823216672799) (lf 123710025179297)) (node (node (lf 10330573015638421454856) (lf 3375413) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3288719403) (lf 21878325319) (lf 57731273269289)) (node (node (lf 12819112095) (lf 3211615) (lf 12819112095) (lf 12819112095)) (lf 1387141674136125476) (lf 15101206729) (lf 69826438291503))) (node (node (node (lf 756688309946753156) (lf 139105000063196) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 99517145063587) (lf 123155772080156) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311925) (lf 51132995575837)) (node (node (lf 29138736029701) (lf 3162391) (lf 29138736029701) (lf 29138736029701)) (node (lf 8560118005452542083208) (lf 125357211287616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833775) (lf 7181459491)) (node (node (lf 32437673631771) (lf 3277117) (lf 32437673631771) (lf 32437673631771)) (lf 12819226791) (lf 119311039013063) (lf 128108474212521)) (node (node (lf 53328528777241) (lf 3506533) (lf 53328528777241) (lf 53328528777241)) (lf 30239992635415) (lf 48933972369429) (lf 16040730801))) (node (node (node (lf 112711552868493) (lf 140204578824415) (lf 112711552868493) (lf 112711552868493)) (node (lf 8412490009117514285188) (lf 138549740404776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399599773) (lf 123709890863261)) (node (node (lf 99516071190661) (lf 3391773) (lf 99516071190661) (lf 99516071190661)) (node (lf 129205167022243) (lf 139652204838996) (lf 129205167022243) (lf 129205167022243)) (lf 11806492703664705601584) (lf 13134550210374361710628)) (node (node (lf 18143888236565) (lf 3211591) (lf 18143888236565) (lf 18143888236565)) (lf 12953460911) (lf 6241787981) (lf 16040943787)) (node (node (lf 106113677893785) (lf 3482023) (lf 106113677893785) (lf 106113677893785)) (lf 855785096552431766) (lf 121510599237781) (lf 1007667)))) (node (node (node (node (lf 4630618117) (lf 15571026104) (lf 4630618117) (lf 4630618117)) (node (lf 87650737709102135901454371) (lf 3408255) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 34638576050203) (lf 1794139)) (node (node (lf 14026940557) (lf 3285391) (lf 14026940557) (lf 14026940557)) (node (lf 819750800968704162) (lf 123157382692916) (lf 819750800968704162) (lf 819750800968704162)) (lf 69823350956091) (lf 139653010940062)) (node (node (lf 100066162573463) (lf 3522857) (lf 100066162573463) (lf 100066162573463)) (lf 130303739125925) (lf 11953868503918762827780) (lf 108203214782563847118798886)) (node (node (lf 2214846491) (lf 3342673) (lf 2214846491) (lf 2214846491)) (lf 12282405043) (lf 53331750395977) (lf 15906676909))) (node (node (node (lf 40133852209157) (lf 17114816747) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528894275619) (lf 126454038577176) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026805) (lf 1810525)) (node (node (lf 10403094675) (lf 3244301) (lf 10403094675) (lf 10403094675)) (node (lf 10920940888539839889416) (lf 109963645616186) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 106115691405471) (lf 123709622460577)) (node (node (lf 119309428007063) (lf 3506485) (lf 119309428007063) (lf 119309428007063)) (lf 3154468903) (lf 1646665) (lf 15638257893)) (node (node (lf 14966579355) (lf 3342687) (lf 14966579355) (lf 14966579355)) (lf 1387141674136010772) (lf 1008921229187940496) (lf 16040943847))) (node (node (node (lf 1155085) (lf 139104060407996) (lf 1155085) (lf 1155085)) (node (lf 99517413531813) (lf 139648446742556) (lf 99517413531813) (lf 99517413531813)) (lf 33538661785629) (lf 105181121531399715726917660)) (node (node (lf 46731190509573) (lf 3326231) (lf 46731190509573) (lf 46731190509573)) (node (lf 32438747504683) (lf 116561655005256) (lf 32438747504683) (lf 32438747504683)) (lf 9371810785588483047582) (lf 15369789603)) (node (node (lf 10404368998033204142098) (lf 3350935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 26941189365801) (lf 8560226109437932765320) (lf 15638012073)) (node (node (lf 53328528744465) (lf 3457383) (lf 53328528744465) (lf 53328528744465)) (lf 11437260579116744491030) (lf 51133264076821) (lf 130857723298000))) (node (node (node (lf 385041) (lf 140204511707358) (lf 385041) (lf 385041)) (node (lf 30239321546787) (lf 102266124582956) (lf 30239321546787) (lf 30239321546787)) (lf 106115557138589) (lf 139103053717661)) (node (node (lf 117110136348821) (lf 3522847) (lf 117110136348821) (lf 117110136348821)) (node (lf 26941055131685) (lf 2064508) (lf 26941055131685) (lf 26941055131685)) (lf 11806492703664571285536) (lf 130307497681061)) (node (node (lf 88521223397525) (lf 3408201) (lf 88521223397525) (lf 88521223397525)) (lf 12953460909) (lf 7315497029) (lf 68726792478821)) (node (node (lf 123708011454621) (lf 3506547) (lf 123708011454621) (lf 123708011454621)) (lf 101717107974297) (lf 972894631594852500) (lf 13651140118577370775602)))) (node (node (node (node (lf 10000343173) (lf 8389615723) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 3309953) (lf 15235063971) (lf 15235063971)) (lf 94905178124558541550600218) (lf 6376087579)) (node (node (lf 11879587985) (lf 3391749) (lf 11879587985) (lf 11879587985)) (node (lf 26940786663461) (lf 139650057355316) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956079) (lf 53332690051105)) (node (node (lf 13745439023113) (lf 3309867) (lf 13745439023113) (lf 13745439023113)) (lf 130303739076749) (lf 125908377215173) (lf 131407143526567)) (node (node (lf 4228112411) (lf 3424597) (lf 4228112411) (lf 4228112411)) (lf 12550856883) (lf 1513254010118275088) (lf 139104127590605))) (node (node (node (lf 40134926082057) (lf 16846119099) (lf 40134926082057) (lf 40134926082057)) (node (lf 29139809902597) (lf 94568469331996) (lf 29139809902597) (lf 29139809902597)) (lf 33539064504365) (lf 51133398294557)) (node (node (lf 7748434236364146507923) (lf 3244303) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716168335525) (lf 125356808634426) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117047) (lf 1013431976446263456)) (node (node (lf 101715631349897) (lf 3424567) (lf 101715631349897) (lf 101715631349897)) (lf 7449468967) (lf 57729796874309) (lf 15638257833)) (node (node (lf 1318945) (lf 3490145) (lf 1318945) (lf 1318945)) (lf 103915996881045) (lf 1522266157712302098) (lf 140203773485287))) (node (node (node (lf 42334217674757) (lf 69826975227999) (lf 42334217674757) (lf 42334217674757)) (node (lf 125906229469349) (lf 102265856147496) (lf 125906229469349) (lf 125906229469349)) (lf 95509714816837451367415836) (lf 123709890977949)) (node (node (lf 86321931657363) (lf 3473689) (lf 86321931657363) (lf 86321931657363)) (node (lf 58827831877675) (lf 126457259802696) (lf 58827831877675) (lf 58827831877675)) (lf 35738356260897) (lf 1053968771944571042)) (node (node (lf 102814874558611) (lf 3473729) (lf 102814874558611) (lf 102814874558611)) (lf 26941055115281) (lf 876635) (lf 7315742763)) (node (node (lf 87046201075363972919820304) (lf 3309933) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 11437512784544503480342) (lf 12544200349672429731860) (lf 130857454665904))) (node (node (node (lf 1433759) (lf 1148555359906676926) (lf 1433759) (lf 1433759)) (node (lf 56628540153895) (lf 1409068) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472861) (lf 9298167940976811278492)) (node (node (lf 7822230218758660702340) (lf 3391779) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 26941055082509) (lf 138553498501216) (lf 26941055082509) (lf 26941055082509)) (lf 869299194305118368) (lf 1062977070778040516)) (node (node (lf 86322065875085) (lf 3539273) (lf 86322065875085) (lf 86322065875085)) (lf 12953460881) (lf 100344827939109294114897932) (lf 68726792429613)) (node (node (lf 123708011454609) (lf 3449251) (lf 123708011454609) (lf 123708011454609)) (lf 101717107875993) (lf 53332287332425) (lf 1859795))))))
set_option maxRecDepth 524288 in
private def p1723561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73c6824d0f905e2be2686c5070bc9342e3078d098e962042683c6031a0b00fc0984d0388063406308881499ff11f442b4cfd84560eca67dc7390e0133e606985e099ef1e9442b4cf584760aea679c43909dd261e4d688978ac2225c4c34cf180e60caa677c27b09460f62676c1b302d533ae4e088e0965f1fe436a8b2f109d33a61f683e90206123c0958ce789da33965a388dc99c310fc6704ce388e20bac1944ce1870e2e4266fccbb04c20b3c38087030b12008c2934cdd90622cba66dc80b04fe0f6266cc6ed19af1fac4234cd58e5a09fc15a4a138fde1fa45094cd384fe1cbc15b4cd1994221442c38c68999f221c0ec8bbb108d09ce06983b684db09b40028272999b11641d74ccb816e18b40b44cc988c2331e1cc83c0998b01e425888c113d22552661c74d1983098416748cd813e020206ec00101ba222c50088cc997f11e45e04cbd88f2214a65dc2610a4a1c0a65cc7b70db21c8265bc49d09dd32d65a88a0486db0db4040470b8e16219a659c7f910f132c64178c26995f0dfc1b78080995b16cc0404cab813e0d1c04049818a3226045008966911b22344c0856099530e1c21b83ae994f280c4474ca5903a211a651c9ff1415328642b885304131e2c3cc8c66840b081403d8208993f022c04484f490db034c30183b10fea1782435c86d0fc621aa64ec8290835326e3f487ef10d132663f587ef192f1bbc64acb3d075d324e505899f93fe267a648c809094e0f6a647c7ef10913236479808119170574263842c91e70b9c4794c898a3e1bfa643c9830ac13216234842c91e7131421548a7914e23ca641c4391585320612f83c498ff2a8421f8a7498fb132c266808098f71e4c5674c7985d210c263bc83510762c3244ec8d70ac222744c54c17896a305a63ac42d086231360d78c4c86cf0d9c0404c7388e6214a638c4c907d531be0f7814098db1d444084c6b905e214a634c83118cf20cc2b44c658cee318e23f885298c3112c21b8a7698bf2edc5024c5d8982130c0404c5b85a208641694c5989660faa62bcba30bc13156174832298a7112c2278a8698a30dcc12d82d2989f0e9c1d28008989b0d2c0404c4b97ee13da624c6d30dfd311e2418c4584a20f1a621c251185931065b5817491df28244774c3f89ee30f65fb83b698771e4c3804c398eea18dc4274c3786e61e6c3f04c358d721b040d8820098670dcc1694c3189a20faa617c5890b0e213a616c483078130ae3088818985320bc4274c278f7621e2612c83b0865308e40e877f108d30864118848983f1fb44244c1d93de283260dc4bf10f1306659e86ee982f12dc0404c15939a27bc4d04c139382283a608c345181f06bc0404c0d914a24d2605c613103130264d2817511eb22ac47a492593de24924e4ca091391301e12783c0980b0e6c1e04c038f362142600c831166d2ffe22d865110952ff646888e594062392491ca0912452fee1ce80e107852fe63d0885097eb11345fa83ad17ef2c6c4ad4bf5889a13b248cca0312312dae5b588ee97e718243ab881897e316bc2ac4bef8b5e1b025f6c5c3017d272e4ff89ca923b23a44f4891c9427284c2774beb87f220525f4c74510312f9e39b881097cb10245f1c74d1031233e50088ce97c312445aa4bdf976e26e25eecb5112192f6e0db8168927724ec50a88d897b301e42b088bd17af280c4c14bd587d20fb40dc811497a72b7c5e8c73b10212f3e3ff85e90e052f3636b8804979719ac2fa4bc98c0e2f1e3a28810978b20d45e1c67710a52f064178850977f1cdc4094bbd8e8a204a5ddcb6709ed2ee64b089bf938226fa503c6a3140e28244dd4bab873a039c1e14a1390ce2eac5094945915625125dbca1514252ed61cb83ea976720d44024bb1943224fe4ff893e975f17044024bad84fe1c5a5d5ca1512b12ea63cb83790656025c3f04939915624e25d3c7c70d7924c64988ba59412236a4f8c7f7109227c450a8a0497472ddc49b4ba18ca221225cfc40f10252e764f887f6973701e402188bb140222b25ccc0f7078d2e5e035832a972b25cc462c079113a23125c9c64b0d452e4611c83ae971f116412383ae971b298c5c5c40d16912e263a28b80970f1e5c1328700970b0d543f04b83910e2df25c0c7970e012dfe12083ae96fb07642784b7b870e212c1d88b799142282a5bbc8a713452dd63a98b5896e70e1c1d84b71806602925b7c32b064e086c1794b6d96ce13c25b5ca0912b52da60ec84f110922d9e4ad8b659412281a5b1cb1716b92d862018b5f8c1a20525aec5b50d792d6e1fc881296b310244094b5790161b1411e827f0dda1c5c4e389d3942a274a5aac80b06ba09fc27683d916a725645a8ca1512752d3e0048299016a0fb25a6c003000e09ba5a5c21f0dbd2d263a98812968f27fc4ae4b4582ea05cc5a1c05d02a2053c5a0c00100f2223c50188bc91270004448c89311212cfe3768b3d926a2cee4f789cc96730e141d849639156258a59bc661166b19cc2b44b33897e13242444b3194122672597c65d0cda15a2596c07b00fa134a595c0c1078d2ca60008561112227f44c24b278cd2213a592c5670d01228645089329647208c4234b218b6a0df43ef4b1f92760f6a58ec65d0ad12c6e5048930963311bc2128326962f07d40f28080962b102440b4b1384fe1c5c3f983d896231994587c6790ad1) (ReplayFast.packedGroup 6 0x27724f0c3a717d9277660b808102ba10a24d4c62d107e26a44ebc3a50861271640185f8938328f41208a50936b0e141ed49ab870a0f624d4c83f0012241c1d38430920f0594004424b9116224c48389850efa092a4d3c32713331e342b4499585d615a24c6c46f1919255e1c68be09137255c44d490b92ae242a475c95711d5235e4ab88d69173255c45c48b192ae22c22b0c9b50ac101e64da8078800326d400048fb936a23ea44ac9e9112926264f489e692fb27a44ca46d193fa1b422dfc9fd0b7d24264fe890891a727f4469497193fa25c24bdca03190d223e501888e916b280c45a480d94022032454ca01115125b650089e092cb28044b6421792ca085a0d4c965035100764b2801c922f259448b492792ca249a47fc9ff11fd230e4ff88c292f327fc4bc48fd941223f2465ca09119522fe50488be9133282444c49499412252247bc9c111ed15fe4e0857e9177270445d4929938225f23b2c9ef0ec90d064f78340812727bc049489f93de227a482c9ef13ad240e4f7897a8c4b285431248c7942a231a059ca15016520364fd880c8fef27dc3fb490193f21fda47fc9f50fed23f64f987f68ecb27743b246d1938a1b42312c9a70c4923de4d58624919726a431245bf933216fa2bfc98d0afd15864c48560868324a41a04217920a085a464c903042d231e47e82169187240410b48bf91fe085a0d4c8f7035102ce46480b29177232c0594093918e024a03cc8c300f122a645d8078914722fc03c401d9152007244fc8a30039226644f801c800322640004895912a000244dc89b00012d162228b449bc738846f14c8d873e3232698c5ff1a612f8621c8be096af1cb45ab4e2186ee3792671c79119c523ce1cf88f2988f0e6c6234c91871a3242628c74918a1310e1cd8c429b770d346dd4ccb8302332a70fc4bf0a05387636287169c3735bc42448c1918201e270cc10b194f000465388d09b7f19446df4bd787160e2411f8892935f1a242b08bd7135d223e44780009c2f09fc15b494d92ca25324a3ca15128d304604f8c10973b28545ce436b86f20dac0404e1585d210aa709c83d085538460ab88918002224447349838ac21ec44c18a0313c5383e21283209c1b282c4244e0b8ffa21ea315c62b0c4e21ea704cc0d0761381e2c6858f064d324e64988489c0b0e7c2378e009c070e7c700c83d05d610aa6ffc7b910f137f62c1858d0fb937ee04d80309beb20f43b388789bc711946fa8de29bf3116c2218a449bef37642ee4df5907612e4232836f195e0574214842d074a36ec43c4df38f761f6247cc0791176280447c44d980fa01ec26c4b1f942a2c7a6dfc45b01b236fa659c81d109126064c08560918327a4460442f8f7632cc6d84429885e1ff42144df184822a0a6f7c38519b537b6315862d085937ae03581889bd31e743ee4de7903a21a26f2c4631bc712e42804de18e7a1eec3ef4ddf98ba02041b485009bbb0ecc48982b49bb7335448983b29bb31fc42ea86ee926720744994dd78fbe1f842c68dd58ece15a26e9c48f1ba31ea44334dcf8b0e160c2aa4dcd897a12ec0404dcb848e08e45354dc9995e1f726e3c3851721304e26784d101012c962b28b249347268c609884c9b8b21243f685dc9b871f9c2ef4cc1808e33026e0c7e90fce369a6dfc9330761328e3698db0926724cc65188489b7b1b4c36a87c29b771dbc1784db9849a0ba41904db7941621126dac81d110221a26d9c06b03da064a445ca01111600024b4c9fd12d122be4fe88ae9b631eec3904daf8e76205a6d6cb0b10162aca6d5c409079136a63a188129b4f0ec46d2cba30bbd368e3a988189b43208c6cfc64b109136762278ad49b37032c6c1498b931615826ccc3b1126204a26cbcb5309e1365630080d31b05364e1cc8469078d36463cb87069b1f1d4430788109b1b09d41f84bb587f22ed26c5c12f19ca13da6c4c6c50e5a335469386ec9b0f1d4440b4c0b8ea2302a6c2c63710a5360e0988931076136061c38437076135fe2068818981f0fb41f5834f181d35f62218c209af7123c1f84d79937a1a9a6bbc9cd0dd935d636586cd165135ce32285de9ae31d4430788189adf1fb42ef4d6d870a33326b5c1091ad3041c5a04d67848235961c283b296e7110c5b94d238a16348a6b1c481078135861d98c0d8fea177a489cc0d1225357e4258c939926177a146c28d17a935761ba83690101307642289cd983a27326adc6071029356623a83c09a0b181468248e19826238246ec9ff11b9238e0d88698915722ac47148bd917a01e26abcb1b12ed35561c38241075a354e49881309aa3103c5af4d4f88222d7a6a6c0f70785352e0db816a9a931d0440848a5914a244a6a3c40b102935162d287e09a870a4c1f44d4184322f525a7c7fd000e02d45a783ed069e0faa69fc407078134f62038d3b8ea2204a69cc51d0e961bfa69bcb47057524464ff89109a6b09941e34d338e6a1c02698c0cd1a0934be1c6849104fe336c5ee82b89a5b0aec27a8b47968e2442695c6370bc934a621d8d28930b26142b04d29839a13c25d2c91313de237a4cecba51339349e4e4890e9a4b2dd45384d238d8a1baa690c60103b204aa676c0bb19d9347e06c8d1d8c8e345a68dc6ef0fe2178268bc5ff1a2d34662d486c09a2f142c2f24d1588fe215a689c5810fc1344624783e89a0b)) (q (ReplayFast.packedGroup 6 0x397e2de85de9cbb1e9472dc7910ad139665d88866968b24dc453892f128e05cc0ba814f02a6016c03088c5168a262c16d882b0835395e39d87bb102613e443c4e5588fe215c429881b106220cc20e814d031e16442b44e4d88fa0b620e5c1cb15ee393455d4e539a1e1e6c4274e4d870a10dc2488e4d1ca639547288b9114f939562488b1b12b633cc53f4e53886e28946798e4f92b62c6c5c84e4d886e0f2c26d83a908260e147268e3f1c9e394452580cb0761394606983b09c9f124458d895b1a52293248ec157123a0b82726c491086e0e145188e3f144203641d8892f16a2336c725ce2b146d072e0e58af69c9320a4433842306761d8c723c07913d61ec2722c39b04a20f02721c39b0011390607981929c7f121c16c4e3d801238ee1ce80e3078538e63b18b958002247c17041cb972a072a716c7d10d81072e0e58e2d151a12146504e2d89220e3426d83cb19421214539841319e625645a88cdb153638ae39d88128413082442b4e298f3215a2713c73b0e45370e0ab8bfd021535e61ae843909de10744a4895a965708ac5954cf386ba33ca0e5c3cb03952f4e2538809071a324432783d8972b2bdc16c8483152928b60668131025600d401c8a2d0c8e193c6e183d8945b2c043278e2091cf120c16c48bf97a22baa16cc85310ae20c441987a50ad1072e5338a7f1552072c5198ae505b20d5a327c27b0c9d1d0648b8a1c86af0d5c57b44198d0621ea1abcacb1c4e2a5216cc6230bfa29341ae80cd039a13dc4ac895b12ba251c59888dd026204ac01a803915760e342488c8d0e8209dc11682db117d0a06473815683972b94140841906ae28b40e58a8b1c4a2a8a0e5c1cb0c06205463682d8945b296c7128a6086af29cc7128a7883970d5c0e54419944e3894516435786ae111420c41cb98da072a515c2d716811d0601c8035071a2d444a383d91c02193e13b8d6a83970d5c0e58419948238945234357956a389454641cb83962b4c7128a9c847723746bc41cb819a204440a82d9007e193c0e781c103961d04360823b025a23645a88b948477165439483570476129c5154357807e24344ba8bd30a9614346b5827b06ae0ae211dc03f071a03345a889471c02336c154854912fe25dc48b8b3117a6106402e850d04760072327c81505b200fc4088729019a04c446c88db11be23745a8894711de2cc445289bd0c9e1d0432386a70d4617940b9859b034214340a8815317a63234648868d112626c2646cd6b094610625e9c277045a0ada327c0cd007e04c446f890311b2251c5a887290d8216542a5850d0c9e2e566488a2b9a1e230e3e8884e8c9f00fc45281090c9e128c1e882b9056e0d7c1168d6a8c9f0e347008cdb0c9d1d0654b84071599193e481854905520d7c02d809285b32b1c2038a9085532e54297428195ca188c1408a7514ba28a452182d90c060aa216cc35d039a13dc4ae88dd019a04c401f82a998da2a92140c62305020aa451f8a45144228f41ae838d0922180c27782d914910aa61548a230c0631b453142a9855229dc512838d092234a4301895914f62d4466d88110e822a12154c35d055238a451542a986ba073430184f712ba24441548ab7102234243a08abf158208f466a42a986ba073427b895d122223744ad89c912b22d44301849112ae2f4c1548d4916110aa61c680cd0c9e32441ed83d70252343c3f282a905422044684884f0e822c0c3ba86ec8c9f049c40887290e821d2c15d823d1605188e7168a3f08722912140c623050228fc5228a3d06ba0e3424884ef05b325645a88cdb1a92294a140c53705b2296452f8a23071a124469480cd039a25644ad895d16a2251c4778b311392237409581310212193c461841917360b6c1408c8c9187004400988111a121ca468d8a6a8c9f016c0ba864717de29a216cce2b05b229dc1c684911a5225645a88cdb17a22a1216cc0cd039a0d7427b895d11ba04ac0988039006a244416c849907a235ac11688110e520ad216cc0cd039a0d7427b895d11ba04ac0988039006a256c598892311860b641c78e3885b3041c1ae80cd0a6e35ac449888b12ce38e43fa85df0bc2193c31f8519130a08f416c8779060d38e60e68b551a922b02461c1cd019a0d7427b895d11ba04c401c8035025625644a38b51071a38046b58277045a0b6c1ec87e51185188e3118a3f148a28f41ae838d08721244277895916a2336c71bcbd114a538d639b86d31c671c0c3808e318b12149a311c6231c5b10ec2288a768c4738b45334419820e03341c6889b1ad60b5c20c841b0c461fb441585df0c9e262a716ce2b019a0734716849114ee2adc1ae803f09ee38be67281309c5b13c44ac895b12ba2d444a388dd025604c401a803f007229ec55b8e01071a35ac13b822d05b60f6445fc7e5117d38ae5128a2b06ba38a61c6849109de25645a88cdb17a228da713c479080e215c40987d30a09389620388149c4708f415d4e2190120f62700c38d04f60b5c646c3d90fc6106a643c479080e0f0a612c1b3017604625f0c7fb0be928562da86c0941316d43f04a0388de2e5a500c2e91c2615a24ffc3a71c0215a24fec385136a0ec44fdcb1b127927e641f863493ef1b5440249f5873e132461249f387120e2c44949ef907e241c21649e982ba131c21449e7873e13244eec83b08550da6231836906ea) (ReplayFast.packedGroup 6 0x9d453d8add154a1cec21f83fd15be1b1437786ed0a221dd442b884f08fe1ff440d8d0f14920fa4403848f1202106c2dd810497df20a4005841d02a2223a563c0d3156a29e467082390ea21d1449b8935158e3a7c56748bb957a034c1d48e9d117608e4139892f126e24d44a38b77124a2cec6898acb18c22a845568ca11d3611fc7498a4317de35143ba805b1d42355437686f30fd61b1c3648511130a14541c38893020a05442104d558e5a0ac45578bd10bfa183c6aa81cf15553516650884f1062204c63384fb1a893a8611c8273126a249449b805b061a0c1c030805d02092fbe2dd863f1cd6177c55585fd17dd2236186830700c60b7c44688b29a273a846508793109e1fe441888130dfe319c27d8d129d431e4c42b884f09121fe441888330e021bfc633802f0b16160413587d70fc2001c1a3838101fe01ec0b5818a9d3f180c5bb8b3b113d31fe1fe850509fe12f46ae48bb9d3a10fc63f8c6115690416069838705b60b5c16f89851316224c46285bd02a2041445d4e9d94f2318453a4e93958e2a94630c3fd10252af616c847d159527060698abd138231843a28df104e624dc49a8b7716763a4c1ae8a830ea229ec74dc603113d3a4e63087451be209cc49a88a50e520aec01f8c4b8ea22b624e0c0d318961d144e08e9b089a1e6c4278d0f1ca62afc3a88241156e3a3e13989311a0d394e6c084971d09270639480d3039a13a43cd8857090e29444e0875104e6292449b89350c06142c5bb8b3b1a35312e0698745189607343cd8857109e10d42438d0f1382291424b827317ee13ba55ecabd06aa0d7453f8e8f01a63a4c74d844d1ca62afc3cd8241109e1f841398831106624dc2b48ceb0b4a341c55b4e53889a034c6c08b1b12b613c424b8e529d371e6c42b884f086a121c68789c1148a125c74282729d271e6c42b884f090e20c44198e929d2b16a42b44abd9d1e034c62581d9039a3a5455f8a45157a090471f881118c2183c1398ab7126a00fc39888a505753a560698d81086e24d458d88a512b613bc24784971a1e213c3cd88111d2a3a663078af09d2b37c456c803f1d2a0aea6f8c2391be13a5639787311606309c5834e8f9d1e0d5474a4e979a2615a274ac7930fc2213c3fc883110661bfc2c085689d2739cc2b48e918b521f82747cabb01a6360421b8b1b12b613bc24b8e8d9a1e3a063c9884e9897312c7408abf05b2090421a8c3e9d1709cc744c91305753a1e3018ad89897360421b8c4a9d0b2fdc2784e83920a24d2740cc6114ee39fe11c8c3e9cf3127c25088a28df7072c37d8a949cc31b1439686ec9a6303343238e791a611bee37d8ca108f22b2a37dca3315520fe440a88130bfa1bec21a8483090a2d0c3078e6106ba29fa730c73b0e8a1ca41fc8e61039a28fc5248a5114a600fc28586c5047a39f44e886ee9cf3236c5988d169cc31ca41cb83f909ee257446e89111cf200fc3a28e609cfb245c4558e788df70fe4409839705b2215c72b86fb078539ee11e86ec9cf30e5c15d82b9045609d41e283ed018239c6081812c9cc3292473081cd019a39c273bc3e907da06e473ac0b5022939ce0ec81cd149d39c615a8ce984ea33a2737c34f04320a62736c0e3001139ae30080cd0c8e177a734c34f0531399e579823d14fd34ce3698d328a9b153437f4e6587f2205a730c22b15222b741fc8397047a30b453d4e5787f20e5c1e04e558192036c5944e2d87fa2ef2700c50b0ddd35a631c864313151bee01586fb1a8309bc646c0071a812d5e40988150d362d0e3a88614945b166c2cb835e8397072c57b489f8e62142c68d44a3843e20120e5c1cb1575105e4fd83b2875b055c211435f8d0a1a1c5ec43578072075c09841cb839628cc1ab835f091e129c687884f0eea0eb45648aef1c9a29f443c87a90f261eec5748b5715d50eb62538d0f109e214c21a84a3094a123c1d4838d01a639444978935075a11f453f8239145a105c6878853109e28b46878853086a213c3ba892500b62d441c68b43101609fc1ee889f168b0b6c36688c6913f229444f88111ad21ca401a82b69687343c57c8c2715e9105e11c838d1ca224dc5bb88a719d624bc4a380d30c02073c3238d95025605cc2ef803500720f4464684170fe2231a516c47f0eea343c52b879310f2294451687a916ad26262de810701650eb61e5841315aa21e43e2881286bf0e3473089891a1e214c23e835f15de29f411c83ad127a336c72b8aea86bf343c427877510a611fc23e8435071a034c728892f126a2d444a3892519b629fc11c8e01145a2d147168b430fc627f44d58277113e016e1af805b0619227e0848107113e01745a04b43924a107420d814f02a20b6c5a1835f05f2227e578860f15b2228c01f88930a1a227a716cd0f109e20447168bd115f92d0e3ba830d00b62d0a5a2ce5101a6073c3238b44945b295c72b8a529313262457243ad9c9a29f421f8b1b12920eb472a80cb149526264148809071a3934731892f126e2d444a38bb719d62ddc434886714fe20244d5827b19220424083838d19b620a442c843f193a107416f87b11312187c4d988e90d12055c300869b039e28b2731c0d31ca233841d984350482215c4298a83106220cc3cf85689cc30ea41e58ac908260e347318a791cc23382731c38d05b210d47288e61925e2d4466d8e2b15a1))) (q (q (ReplayFast.packedGroup 6 0x315c09888db16362cc41d9801b19f13dc612483b298af00440098c569c2b0e9470a4f6f874e057c216437d84420bc21b6c37d06d914ce408873b0ea214ca5bec88516f93db61fe88149ed70e1424e83da9ed3095c1cc846907813d9e58d8b3110d93d9601580fa98b30e7c62c4ef5847e3bd25f7c24117de1fcc3f88c5798ae0eca7b1c1bf0d7522d60b98175033e019445a88bc9a2309d46884f618a5a25c44c24bef84822fba789c02d0a5134663338d188ef31de47894f5f872e0fdc1f64f5d871e0e444474f5b847a36226f4c3790b5a37a27acc7ff0bed2eee5dd884c9e23101c7884f5791ba26f271ec435089e114c22a8a8d14ee291477d826304a238f27aac7a90e293d4e5c88239126a22946694f5186ee3d3e23d85009e9b101c7a24f4b9cf61dfc7a4cb3b141a211a2a6c6d30a9a328a7a3c39707f204bc098810301820fb479182751e7708ac1594ea18bfe19144248a0b1396267c502850b0e62345c79d8f170bba1df43bb87f50fce16f46ec898b1d42090c44d4f4586ee11d42824e7b8efe39ea7a1c47707853d06392872106a20a5a79fc5e11e7b26740964f3b8a161cc479cc6eb0fe2177279bc5af0c1e1b0279ac41d015e3cce20d841d0ebe055c475898a9e6303340e68d069e2f16ec31e8f17109138c639b8e309e2311d47884e318da61c9439087c1052e001410c8d331c621c0a797c26504d209547944f2d87860f241ce839b1e5709a40044f299c7a28fa736ca5301e639b2793cec114853c9624080e3078d3c6630086451e322112791c3f9072e0f1278fc4811e3d3c863b08b9c8383053c0e081729e3f0fe41cb8e57158f2b1c1e14f1d87fa12fc27f4f1b8c0235ca5b4c64516d13c66505899f0bc93c5e505899f0bb939b67368a52970f1b4c5c34b9786ea2e5a78ac5bd0bc13c067778f009e271b1c73d4f1189fe14141ba8c5c9e1f06640d286a29e1b084415b4f0b872a16f447e4f09904611245d04f07866a260a1d6c763075933be1c68cee894b0e3408484a49e0b1ee441b88769e07261436488929e033bfc5ec81c5094213c277fc35b093e13ba77ec91911793bee1e083c9073a0e6c7604d5984ca356277cc9c9166214541218d1a9def0d8c5ec4ef5917a08bc4474ef3821a04ba778c43d08862a3a4efc38d19b51e163c285618ac2277a3d6c7ad10cd3bbe1b181d509ed3bb652784811501261e0e38109025d19564c386549dd712fc1f54423833a107210acb9d042a108a774c39d00113b3e3648ece87e70fcc25ec505097a13fa67acee9112600d467a4ee9845a09dc15a4ee787b2193c1ed4ee583aa228a771c03504860aea770c7ed105620b42ba898a894b12941ed4edf8b521af276ec79315053b6e3c98a509db3040c1f54ed7870e394276ac48f10f13b4e25784ad11793b464f989849d9f08c43764ecd87120e2c11f8ecc9b1b123c6c64ecd912639e2765c03903aa04c2764c43b1d8f074c2784eb58aea3ad2762c2b500220ae2761c0e31d8303cc0044ebf892e33ca75ec6390d453aee1cb83f307853ae62cf86a69d6f15bc2b685e49327264c37689690a3115d62ef85750bc13ad644b89ad0cad3ab666d8e4882a716ec0a9863f1d5a1892759cceb02613ac61ad849309dd3abe0e281a502553ab62dd86190bbd3aae0698d809d5316ec31c86850c493a9e2de8ca7994e0432752c8a9117a259c44785bd0bbe17842ba85189d470e4c75044ab90521a1c2554ea184621b246ec8b9c820b04145334e9f82ea179402b850700613a76648893b1a413a5e13183c89cc7034c729c4371ca535e61cb83f9086a10e421d8e570786296451e802b01c6310c0044d558d361852082c10515ed12f625e8cae9a8b1d446304d13872e0fe421a84390876395c1e18a8714aa2b1e13182511cd92afe2478bb49213256c277428b92120a2a55bc5bb0c72177a255c4ab10d122ee2838592839700cc09841058396041455c8a31154e22ec5498387156e2b246308e4d07fa1ca453e8239087e2ef43a8873b15d22b5c57583af007e1b144978935128e229459d82bb0dda0d543ba82fb0a06213c247881b08352ade55c8a93070e28c421b8ab715d22afc1208ac197ee0eba55fcabf14fa0d7467984f7091e125c0ec8d0f15de2b9c427887b0f161e643478568957f0b643cd8487109e292c6878abd892e34a255bc4db15722a4c1c387450f26215c42787f9103620c44198d0f0e021bfc24b802f156e29f4244826b1af2001c2b4814d01fe162c0c54ab786323a5a4e0c7a910f122ee5188ab907f2204c39488e714fa1d443a28ad715d200fc11e88bb159211e465048bb91ce29f41ae8439057622944af84f709de073424b8a4b1a1e1bee2428852820b072c51986fb13822af445d8ac7020a1d146f841058e52034c0828aa107fa1d443a2873b102a2adc55f8ac10bfa142c3628bef8dde27444e7893916ee0ecc3fa8cf8820b1d441c38e63125e251c49b8ceb126a22943a28b3b16ee1ca4069810506aa344c01f86031a0e3a6c15b812d011e2ab454182750662040c0cc83fd0e7610fc1f683ef117a141470f8b0307460e84247847f160e09e40048bef14a1344e1aa83870e5229ec56e8aa50e7610fc1fe8adf0a06387c362848f15c61bb417d8c9c820b0e1c7318935167622944978947127224dc39480d30576377401a803f0072) (ReplayFast.packedGroup 6 0x44c618452b8a5616243f050c183a62882663c435198e38f285fce3b216e0024603c39b180d42de07990b6a17b11ac1e149a3819a19444d185dea17700240718a50a17320d41cc846d085942d652184851c7642d41cd80091e4e42de12e8daaa16b290c71d83c10786093c79350b388a6308a75dc4771d7542c63bb877d131542be2fa80e7001142b63b890ab86960bc2854c4c1214f1ef443c50a590123b4c45e868710d1428e4228a0b13961bc42ea89f0a1431d9c3e1509f94662b9484ec60115e10cbe0ed84e30836083c1978b4099a323044748bd902ae20ac20e47058f26334442887f90e09426e0ec907c836706cc08a5099819e00dc09850978d1e20e443d5095871a10f466d8cb5109105160298148803f051400f8148a12719144245091804614aa847c93711422ddc5058e1a97df180c3988beea11b000c0038270a1170b3404d82cea11303640658a30a10f192c503508588b611345695083903a367a642c3991909420658d8b65075e1fbc425507f9f363a0421a86371b4d23360d588cca0fb00fc3028130a0f720fc2b4422986960d3c1144c0584aa301283ccd6f108941de2408b98a0eb207c3bb8846a0e717843f886ea9e071b1c78150719aee308a80fc641203d1f063e084c110f141be37786ed0aee145a836c5f50be603042838c19076d41ae19986a70d4602440d388a2a0d30cd419887169af7040c6bd40c7818e0ec2833c3af0fe61bba832c2371125418e3cd848898931cd4624506184821bca5c3c735170d417e33c879910a9382e0f98e0aa0bb0dcc6784e0b83c60202656cde120b632b2655c4bf09fe13f47058caa99471cd4651505b8f7621dc0de88789d0b047c0918e85076141661aa82d0a0ab149c2b28fc89257221c24c849b118a22a449590550c7619244c5836520af207c3bd8846a0ab22a44958849109a207c4108bd90f060d92829c1d9110e13da65bc883196d4146303904aa09f26cc346504d9c7a10245464c1f96ca2cc43228887183e3c6a6bfc7531afd412e3a98810a09318ec324897aa08f09ec13b8b40a08b0ddc3cb86ff0e021f8413385810a4d410e28385f2a0831cec81a4f3b9e760f1a81fc1d9207b180432286a2a0771eec39350399eba22f281bc60f0b5e15542ac8023009e026404d8f370d7e189c6eb50358f7610bc6d887270db60d3c14b4bdf90d22f7c35150338eee08c4594503181ee2f2a817c0c501a2223a816c49b0932251448b82b70572090c11883631ad622f47ae83dca057406c5088848a05309fc24e8883101220741c2844f1356406c49e8a11143a2c6c423884910ce379c5bf8b910af61eac30c8784a04f260c450895d1dfd406e1c289631272251480d84ee9cb32024392872104ea1ea472c89aaa04b10446d150238c22368a810c7431031407e4108848a03b2124423857b0c76261280dc3d9053e0eba34fc809103a0e1480d83d9053e0ebc49788a1176e282c34f501b903a24f449f8b6514321a7e424869f1bcd40663ba8d32a02f202c13f8cd30a761c6280ac7310482142c64c8ea0a0270d8c0ed84f6a02308ac791500f819607346a9cd53076d40362008b48a0170edc1d79009819e27ca803c60918d9401645e88a3111e27cc06183b0a00712fc65787cd2003306c43e87fd037630c27ffc6c51e953ff643e88390d29382e0d681b11c1508ee11d81309ff710047cb4ff9880236a26d2c0d31b4a28445058939133e38226d2c0d3191e212472887ed1b493fde1fe8c7f86ee31fc27e81f31b992fbe2858bee9e9309043798c991e913fd624f84a117b13fce304881697af0edc5eb83b0940f281c4244ff1976e36d27f7c4f119ca04ba7f6c01f00560b3a7f5c32b06421dac1794fe98e861c9a7f3ce7909e13f9658d83b69fc727344264fe1994a12745b64fdf951a0fe471e4e0b9c160faa7eec45309dd3f6e11583c69fb30ff478e84bf03c6357427e4fd78ff21c026e8cbb71ba13efe7df8b7c97732ee43524fd584ae30b27dccfb90dfd3f4e45488b300c53f4628789f29f9f1b644024fcd8cc217d27e5c7f10de13a3e0698e8e9f931d1437f85810fc21f5c1a387c29f8f1d147cd4fc581963412730c2411cc13f0e3fa87e71dcd3eee3a88fba9cab18e43218e549f831c9410c8f409f7300bc2934f9f9f3e1e447dc4fbf97ee0ec25bfc38516fd3ef63048d489f77184c4084fb985b21e947d74fb785b229da7dac1d909e93ece20788149f3f215c42881018cca19e47cf40fd81fa000c0804fb184821bba7d7c6650ad13eb63cc88569f57181c40849fd81a627f27d4cc150bb93e9e32e8f8c9f4b17047c64bef81a62fba4cec1cd0bbe26740954fa3973a24ba66eccdd10ad3e8630888109f3f20c42b44f9d905e20127cdc79310a233443fc86fe9f33336c5a984f497d3102c3088be89f2f1d344094f958e9a2d627c9c40b1a013e464ae84ec9f1f15a433688569f1b1e2c2b44f8b85762e940974f8984ba3e1e12780089f0b20cc7404f83880e2ef27c0c6d30e4934de69b84f698771d2461d46f58dea204a7bfcaa110462ac27bec49b1ef707242784a8d889e10f45464e3d887a38f258ac75716293de65d183b09eef07646ca4d139a2610dc54e4f1f956a11247788447148e3c7c53c4f7588123da27b9c34f06a221e2717c0cf187e13dc0088e2e86fb0d241be4c57819e)) (q (ReplayFast.packedGroup 6 0xd9e6dc837106cd1e3e129878f06513096612908115322a2c52d8d891535420622784ef2102256a612ca6f15622c146c48b08828706d460883450102026c0a1814b07ca30928b9c3a505d211bc2158431036a08a40028c4f22dd0c7e1748005189e11bc18f8a01085201cc0ae916f86d6451218fc229063e30448b781b506d545be1748005189e11bc0c789d70cea15a23c7c78f22dd1dce57f8afb14d22a5c5558acd089e458218fc22905d20014627846f228908a61748005189e11bc1d2807300d615a460b8c7d0dba275c41e81b5131a135c1148353063e1dca8b8c25120ed45be3d18568a2db113c565516b95322ab45819029159d45a61b58326a2cf3bfc89251658196073461f51638c2614c28b0c4ef17ee2dfa8afc4091b514576417915b90a2163442951598fc6211a8abc4a71c41455658d8b65191e0ec263cc3990785035606a89f2989f11bc0b0883f189e31e26efc47b031e01ac6ef515381a6177a77cc0d11df145460628e5e93bb12e44ee514f896a10a28a6c3c907820e6c7934ffd8f7a3ff4854514b8e8a1c1c3f088110b0215442db514981ea00222c2c7df0b0a1f628a3c83b215145168868326a28709144f9514180e20caa89fcaad1d422a920ebc1d7007204ba4f5c07913d544f628284ff06fe317289dc7f910f544e63bf850b1e7137fe41b8dfea0f32cc45b29078a26f2cc46b049d7907a275a89ac83f02c210b2709c76b1c2544ce41a8851106a44c63cc878b0ad21994429505f90a2417c897c6651f1944b63c588508dcb1b9415d512b918223540865129893a2aa2893cb07093a2ab27f8cb7d1fe22562805c44f20152ae6227888704822ae4804912912b6127c2508eef11464494508893920152ae612086e1089e221c14e81d902361fbc40d8823103e20841d78ab9126e2284453895d1416414c777835506b60d7453e912717b21df4324884ca24f113c1d4848f032a126c0cf8aa7073e44ac525846f1c0a10ac21681610ad2449c3ce8cf0a24f0ba48469127001144ae325908902e5449e173808105d6449c2b4512995de09042278887091e40244ad90531dde0d541ad835d14fa44a44508a0b20ea211c42487750efa192c31d8a4b17b2065424a849b15722a9c1cf883b08de10b44c68f6f0856058450182e9132a449c004512995de0904247811b16fe0edc65483af154e422455c8cc50706292c41d819508de10b44c68f6f08560584174899500121e7467891278b5a0c4a892c81d20ea3294424877d224718ec5ec5009889e2c6c5b283b7075e402487248f981d642f23e0c23f045e224a14bc7270e421fe436d8c1b0f820a5a0eec8f903b93e464888f90a243094488fc26300114476247849110f6446e41d8abaa233326c66d4e238e62388a88bc12f12760f7a88ac27f101600fc8169110a01f09043628385101609fc1ee893d128227244528905201e1bba889c72d22253dae4048f6aa2271b14405827f1ace3a0c38c511184fe202c01f8945122e336c1ef8cd305720e3c887c24306c60d6c6b54b2b934a27442f08b2b0ddd44363ce8998a21705840c84f5985d61e343db87729913204440a8753082527e60b089f88c171ffc37f451f9912147c3058f58a213343c330884e933b03344ce4f49889e3d227e4c7951f9126260628988a0bb20dc81fc8390ad1405e4c7859e92571374495500f8e5e405a7a9c3851ea53f8e3958fe29fc3220c7f04b1390162c4a5b4c88716d1054e41681529fb311348074d7988f63f622a6c7350a99041614e810499bf35e46894a01874a28023a7c74f19bd36862248da0a06f221c81f4fdf8f3a4172792c751206d3c5e4108f16968b0e4c5a24989872226225a7c003169d059641f81649a471cac6914f1f9fbe3c7a754c39d1e49209e4138ea89a731e5469c4b9788f62e5a689c43d1a2531263c98c489dbb1e6c76e507b907a41ea883c46f220b064c0c6807102be0022881c1db114544061108298a07300e401a9038882f0e14069841707b943fe58690fd8906300a4cec6511339244e48983aea04710448115055922e0ad2661c26920aa1bfa1a1c04519860b4c1a1829aa1f703bc12e83c4a1f30bac218508b88d6422a87bc79110a1365e6cb89aaa12b208c2489094a1eb273442550f388da214a878cb79109943be28782490ddd43b630088870c8a113c6d250ab92ba13d2845c409217d27be362872b0dd90c4e0348003005e0084189830f062e10b4052859302fa05a20b2c165074e001c001856713de42ac2184f6185261ce2660c6851ec11d3e3a78cc09f0301cc5b747398e723e02167c2f3064901468458051059d0a3e1cf828f098a0fa2875c47f0cf2215a874c0cd1a390a36003828c8b37166c0ed86a6a1cf11bc0af8190a1cb41d480e50a18fc242843ef50e394a203cc85d50e19076132443c50df8a0a13f42608e0aa1bb171c4024f399096282c4cf89cb1e71436e22c82470769436623d8a7ea1af06f434a4fe38c8a3f8c69150c98b863e2440183c49b8b2cc45b28dc493c3057c4f045259976149486486d521ab19d43318568a1a717dc2fa85870a5143461ce80e30789433e05d89f4a19b1cac362850b133e272c68b86ef018208ac1e250cb8eda2012146c3a10519432665d80f50ffe17e2863c7750dfd06ce0198556817702ec0d950c5900e127c3d78866a187) (q (ReplayFast.packedGroup 6 0x256c4ae895f12c22c6c46e89bf0d4e1a8c4458001112a218442f8687131e247c46a810d03ae04bc802803f05420aac2cf83410aba0b922afc1d9110a1f8c3f48e53092e10dc8cd80c312b225844a389bf083a1a8c30f88950d0e23a40ab44dda36220f44658ac0854f0764442880709ba0a9c2af80d30196196421b8abb089e112c21a91ad236220f456091af0cee2932560c83d16122a1c4c9c6d91eb125f65588aa70cee290a4b4c885126e22844df895d0d4624c643084f48cb31fa456084f68abf076426e82a7110a1fa41d98937114233ac4df895d21360d5c27a849f09422184454856f202e1a9226ec7e9006a033c098893107650a9e1b1835b06ba076444287e50abe15ac32c8435089e113421b84dd157641ec153868712d215c42b6899301a6030c4be86f113a2273c4df91a6932715ac83d87e50fd20ecc49a8b3b0de225f24b4c88503b20d741ad83630abe196421a844f086e1374153868715761fa44b483b3126e26fc3538637235925a655d8809018646b431b86a7138622ac4518079117a234c48f810d234a0a9409742a78ad62aec83d855d100e1fa42b789b9138626ec4de8bb7127227244bc886b07661ec406980c313ca278c4b48971123214bc8d282a5054e264c2cb8548932741bc4becaf711973b74428465983b222143f483af126e22844df895d16fa21842b7c6a30ade1a922afc36306b6076444288090fd2157c1d78937114233ac4df895d16fa12844308e7911521a94469898f0b3e41f401f80c31de5157e1b1835b06ba076444288070fce1f943f48435089e113421b84dd1576232c1d9892f126e24d45db8ceb16ee26fc59d909b025604c415891a30abe196467c91530c6e25f434388a312d21464376877515ee20d442a497d8fca1a94435859f0eb6264a32cceb90d0e3c3c35286590b3e25f44d64eb9918222a44d6898f0cb23ae28d1c35f234546ce469810ca3471a94435859f0f6225b44c748cb9576201c3f287e901a6030c8d6863723621d641af86a31372270c5db88ab10d6232c3d882a513ca278c44989192345232e40387e70fc604bc1af86a3137226ec5db886b1e0e1ec446589e3033a23940aa51b1a362435657690d514a946c641a8b37235f300c53e51ad95ee46ae41a8852a35320d476e8854a34f22ac40488a3118222a403c88bd11a626b44c7891f021a04bc01f82a5234a167c35386a50d0a19628d2c7e50fd2157444791a385c6085a837c7e520dd468649c89630fd22df41d78eef1dfe128411f822f2009466e24b919aa0b322ac4b183ed07d2040c247812f09ea00cc82c519f873e0fb28cec50b19f1466e21b84f0a333100440b519788ce21428c7c485231d46563228da4a32703cc0388190a3230d5419540d581aa0eda8c7c0eb230146362e18008a3171b24463518981861f02509c44b1426393c2775187839e366a7a5c4531e95013e3a287d68047008c0275185872e0fdc1e2518384720eda8c0c39707ee0f0a8bfc4911d913b1e2268ec6a2fb11b41e14041808222bc451517b84ca364a8bcc35d20a51bf60ed88c48aa717e42fa86fd005e154c2945175862a06228b9c27f07ad450612c9140a2af00941954ff3871a455a75dc0f71d7532561ae84531929388612082b6983b30746914d61889e35826edc36117b133061c2849d1c4132564418c4e859b10041664c4f996e2d9c6524a8f873234fa4f4c2411cc22cf465449d78482325473049098ce2214a3c7c385075d1dce7f98530884f183c298437188a63f745b38c22849b1024603421f8452275c3ce821e845311bc174822913ae09344f4878e86cf0edc06d89f2849b275c23782e904520934194c3690ee509364eb846f05d208a44848a8f18220dc41268367065205748ba4371921211bc11482e906e2275c2138a8f18220d542478a6114ba0de41b5879d18fa05741948a710312094444180c114b6113c2778c2597ee2ce2547c2e90ee524264eb846f05d208a4214815d0f1f0dac3b9442785d211bc3c7842722d210a23c7c9d708de0ba411487738f3a0c9a213c9d708de0ba411484270f3a0ca2213cc1106aa123c14e89d70ad60dc418f846f000a313c17482290f1e08ac1289173103620ec213818f031218dc33780c10ee624245478acf15a22a8c1c28dda92130a744208887184a242454d8a8b15262a6454f87771981242622791551211330640386c50e5a09fc66a890d121e274c5db8b310e3221a468b8cc08ee721045668b0111061dca8b4c15d06d537466c48a2893af11bc0028c4f05d208a42b489d702ba37448b4517797ba33526e8c005189e26626b0c88319490f7e581824115350f5e1ef87e907ad2e9601f860305722e940964cd9926a228459d8a0b19b1087e11482e908de0ca410c821e9403034c3228601108a28445058939133e358210fc46f05d208a419382e906d20934128821f08de1cec1b5872513d2204c408916308250dc611482e9000a313c237910d06e20ca4193822b0432087c128824d06aa0da41b5917302ba27a440d883520f631dc2148ab1153a29bc569848f18222804404818f03122c2433780c10e762bfc6b38723110a374449751758b1a063a840c7f30fca0f62500c49d140136e6064888e940333545ee8dee86e311bc0028c4f05d208a43c78b05106a45ca114c005189e11bc03982291401) (ReplayFast.packedGroup 6 0x45b64079084a2a717b437f86d50ad12cd680c800109b6046c1d4841315ee20bc4089153166a21e42678af10cd22c9c42987d10f361b0458b8b32a2a7000480c84db02360ea42098af70d362f1c4179007166a21e443b84d10d2a19842e08c2e977307645dc84f0a18f202c55450859d1a41ee3c9906f8bda1bfc36a8b3687c710bc3dd83e30e4d2cd6408882f0f721f14427910916693c7e72d8dfb9552202c6fd4e5b8c0e2bc26fdc8110e862bd26efc82f090e2f0a6cfcdcb1be229625c0c25b0da62e0259fc7e313ff221c6cf476b967e0eba016c02d081a1dac61389ff14fe112c5654c27875220bc41d8ad1957610dc7788ad293ff00b420689e713fd294e584844f15a127fe8b68af693cf10d4601476b805a103421a800115aa3674225844d086e2a2452b8abb106a214c034d15b10a2199472d402d8002046c1d4876b00d2104c01687bf13ce110c22c8abb14ea20ec25c880b10f21eec54249e780021efc5588a87101610fc5848abb107612e461347bf95121164586402d8ed600b4194cabb08862bda016c001005a060641d8af8805b046c1d48069082600040c0802d00d21dac21a87bf10f22bdc22d83291486202c3dd8a528653046c1d4841306520b9c4c9ce0b1bc51efe21a802d02360ea403484130ed60004586845b14ae0ca41738e0b1ea10ca60398328805b046c1d4806908261dac000802d030312e457c402d886a00b443d81810c6218ac349842905ce2bdc22d8a4d1c16377a0c0c879086a060422d8993148615a440587bf14a5264e4ff8e15001215a403882eb1bea0da41934181956215a440587bf161100b621a8e1500021f9c5388b0d1566116c4058a5716163dbc0048071132615a40b08429085a0b9c4008e0b031e0624331865f018200ac0168aef16023c6c4d289391ace2c1c39b870280d31dac1fe818100d20c4e6298ad308b229e20c0cabb1e3e10dc56940698ed60ff452380011b3a10d41cf883b0992279c10f842d1ede26340b0815d001201a4701906f0302161c2c68583062637ec501506f886a1dac1fe8a47043e00041cf8d9d099220ec21681611c063dbc004898d02ba23cc43d8069086a443434a8b170b56064c0168592a02f03d429185fa948f421452a844f148d36766ce8b0c8ed7405c3b58abb087e29fa3b5c4350002046c1d4876b0826343c428915b10a6406425c8df519c540660008af8a02f10d40008d0f1805338e31585688ed7210421a800107fa1dac225844d086e338c55d8c771f57214c8ad8851121219742b48791147d1dae21a8ad5105e457442988511f5615a43c8876b14f2279c21f8aba9f5718ac33284c91eb3291c2208aba99c7210421a8001089610dc55d8c7719c62a2467ec85322b6214426489e70c561dac2b44ce38002210421b8abb18ee113421a88f3202e13242638a57160202040358f5915de180442980d30002295c3f387e90c6e3eac33291530ad22694671893919f93d6652b86771eb1405e21b8abb073e210463b84351c2a210421a844b089a10dc55d8c7708563d646f68fab1c0636ec43c8a889c07380c2b44faba2ba19e452b4f59908231dc4294f018c063c047284f13a0ea08dc1254f0f81a63482780cba323392f162398bc49de717cc01685f4985f17cc2fa8c2f1e250006404800115513a56428879b14e900064038e95000229b43a988071d2a0004536840110253ae67fc8a669d2b3fe40008a669b3721443cd8a589aaf18043018ada97fb027405182d0926724cc1d74ac18fd21bfc38085070456152c6ab83ae92d308ac80c485f92d22c12000c0011596201c57a880910bd25a612087e70fd2034c5f783b315c22b6c49b8b771e3524c656c8ae512272fbc579488b97460eca42fcaa90e7631823dbc0af02ae2ff40864001900e000457a455f839a366a000c73b0abe3eac0008af08abf217c2af800110c21edc5738bef11162bea3dbc86110be157c3db8af315ca222e369873711151ede430885f007e157c441844f0fd2090439883af19b2137445087750eee1df439d835512ba3c043ec87e10c2e1edc74a488b889e1f9c3f480d31ca2180c49b88a116ee282c2f08d610a0e431a430c80715e9217e0008af10e0b363c56c455f95ee201c57a80010abe2f4457886070c1e2b9456c8bef18922bca2afc0010a0e2f442fe87e70fd22bc4303860f15ca2b640698cf917de269457989391ca20ecc21a822b0e09157669386ee89bb1fa448982ba8003201c00085fd06832f4457a42a7a0ea2f62000c8070fc60a9c115824100020d042278ccf0eea2bcc6998af48683201c57a82a704822bcc11c824104560d021d5cedd0f2e2a1a000c2a704720904115880715e62bd400083419a663b7457b4001854e08ac120823900020aac1a083ab100e2bcc57a822b110a34cc3ba8d61234228421a0c1d9110a201c3f48e531b062aec21a844f23522c245438b0505cb1e5c6994001854e076444287e70c6e0b9400080d322a626944cf8963115626f409886a3055624c2172c2a703b21fa4065844d05c900060ec8637000222143f1844f140e21244308b6c800318dc153822f047e08e412081d9100e1fa42af8abb09ba10d400082e59b060ec4155896880030a9c11f822f0abe07644428809018600045be84f70942218415586a3138622ac653812e800308bc11f82391012))))) (q (q (q (ReplayFast.packedGroup 6 0x155c5798b350e5a0ac458484ed105e30a424787c710f10cde13c83fd1772203c0329019005a1f9c3f4833714c229945358e51126e22845bb895d1912298c3078a6903b243b453783e30f7632c42a7848f0fbe0d54276433787fa2b2c1d58bb90bfa1f9c06987e9005a369c4079019066e19141f18713884e2bc219bcbb9101e406419b87e70fd20eac069802d177217f46d386371ca224d449b8ceb1d962ddc67c8575124a09e4407901907521c4c57d8aff048214544178c2910a632c43cd87bb20b621dc3ba84c915022ccc34a8abb06ba05b430b888c8e27034c3f48e51126e33ac2fe8ecb0fce2ddc2ba88a112ba24d449281d91cd62adc62b83e30e26153c2984843905e21da389c7bb0fae1f7c3ba835509da123c6588879160a20ec41c8241157644344468a86875709e41fe8bb9101e019480c802d0fd22b245748241075e22844ae83ab07c6109c57381d91572221c27843ab805a1fa413c806515d209041d788a112ba0ff45648bb9101e406408d8aed105e0f8c6588427091e133c57381d90c2a13b41aa8cac84f3299c13c8bb90cb2203c2fe9019005a1f9c3f4854901a639446d3893716ee33e4283854d0c8a3a641d58ad90e461c4c1aa835d14fe1e5c37f87e114121fe4356880d982621ea391c22b0472364453f4713807e210c26e43ab95fa2b6c397803f05162a043cb8d91045613741d583550b2a1f822a6c7e9005a15243f380d30bfa369c31b80011d1a2bda2a4c06515c90eae39787e9075e24dc49a8929114a152438982b6851708e41ae84dc84f32ee440785fd00ca406401687e70fd209e453280d31ca224dc5bb8cf90a0e0f8c624842714de35cc53442798da60ff45dc880f0bfa406401687e70fd209e40698e51126e2ddc67c85070e061bfc115828b1ae60eac19b8acc87571fa472888a114161dd48ac85fd126e2ddc06987e71ae624d44528ceb0da6203c74c83ab007e341c27587228757203c56d8337884e0f8a145c6d3101e1f9c2fe87e9005a394449b8b7719f2141c37f86e107fa0f2c1458c7b15a50a2e369880f0fce17f43f4802d1ca224dc5bb8cf90a0e1bfc3ba87030456034c2ba8935124a229467587090dc24064765854d07560d74183830d002e203401f8f310566018c19b8213051622da406c7e70fd22b84417907e8a9b034c3f48e51126e17f43ba87e716ee15d467c8935124a1c2437080010a6e0eac1ae830d002e1464406896684f30ff45dc880f00ca40640168ac90a9a09e41fe8ac9101e183c573888712d20f8c3dd83550a9e1f7a2a6c6d3101e17f40329019005a1fa42a68ad7007e157c560823917220d7449a88a50e470acc13a87bb0e4515360328aed20321e4c2a64bb99022019401687e70fd22ee45328e51126e2ddc3a28a6b19121d445314c898c064672489c91315b12ee64088065178e1d444984b358fca2bcc12086ed0eea30a457b4ac195da29f4525882f119f121c5fc455f8fd2157a032c065119e103456548cf80ca406401687e9119e203c304853115b2299c32c803f15822bcc3988241075e24d445282b704ea40ea560c6590c1214c465148cf80ca2f4432c47cb9606202c556465995960ff4167d0c715e90b1631b85fa80cb40640168b3500ca17f440786090a620b3c2008f1f218e221c57a8db1085e1eec3fc848f1fd221dc16286830fbe16545dc42cf80ca1824303880f0bfa2cd480c802d0fc61fa43e58a6715b22bc401f81d9110e0b3c57991a304820ebc32c8937114233641b1835b19d62574505877d0eee04bc27888491167068c89142cf805a406459a80650bfa203c30386090f962bc40ec87e914ce2b6401f8d830196293444384db02360ea42098843116608ac11c8a7f0f2e364438085070daa1b5c46783550fb2452c3de806b14060b3a467cad9007e414c57a895d122225e415c87130a8d22ce01f87e9075e196449b893511420d541ae8ceb114a257453f812f056e13c43cb810304ea123c3f083f10b2a200456048438e5e2bd23e5c4db02360ea420982798a620f8a032c4db02360ea40328401191101965e388110e522cd426d9019005a046c1d484130f962f44803888707961f943f48a6715e62b645788241007e0ebc26e892f126e24d4275836306ba0d6c2728947114e229459d82b70dda1bbc87788430efa1ddc28382790cd62934065817302ea36640ce80af00ca043446788b284f309d456c803f0fc61fa42f985fb100603046cc810315ea0fc413c84c91576106c20e82e1033a3bf23e5c4db02360ea42098a67200e2f1c4088b35203200b439487e50fc61fa45798241075e24dc49a88a119d6229459d895d14161bbc42485070c6e17cc2fd88030ff6030456c803f21360adc57882751af606fc50a86c10f96304c43c4d7b8fd213c46bd8d9892d31f8c0ec8ccf12d2196259ac4db203200b4000811b07521f943f48b3508023c7c34d81d9191217f4407860915ee431c298882f210a2bd421787bb20b621dc7f4836d0d2a0a443ec866109a61dd43cd885308e629fc52680cb0762360c49a8b3b15e6091c3788ad90a861bb259ac4db203200b4000811b0752104c57b882f166a203c30386090a6245b41f18af32346299c57881d90fca1fa412083af126e24d46758b3b0dda1dd4427867715b22934065907ca3474684531872b14d94686398872d15bd) (ReplayFast.packedGroup 6 0x142c63189a116761bac3778775048e2f0423e8a7e9b33103c5de47cb8c6e191c3e588529b1b31841674b9f9f662cca59ac73b173e2cca1eac579002e22d2000c3d5059e2cd40008a33082236a266cc1ed01012cd61ea8cd9166935ee23888509af31f8c443909299b30b3c6bc8cd91af635241674d7b859e458c8204d798a62410266cc001075228a4209880b1c9532b6417887881471f5c05187d8995720e42904295852a1c921ead00d07aa0004651cd031465325e1f1881287ab0f5459a4c7f880620521eac0010fc61fa45338acb15e228cc1ea8af7089e221c63f8af304822d841d78ae5114219147064c7f800228cc2018bbc87ab0004519840314ce20bc40a8b611026184c572872915b21d1457982410a1631fc21a83d498ff1f943f48c9698f72b942ff8ad898e30124638432f83920cba638c1ed02952cd659a8c1498c71f9c28585ff0bb9315e6d6880710122aba60acaf910122aa25dcc4ef1b1a0aca59acb3510261cec4304b358002100c5194b33800228ca430c86115f12c2e0e290048e7f1cfc81d4ad187522b4256acf59089a10dc5224ac9834e3312560c41d033a1eda55cc83713ed298659e86f0943f13241cf83f092d306340c881ad012a081a47dc473085922ce3308568911b110452a479f8cda1e7a290c5210ad1222e3dc8568911319cc3cfc79f18511e8e29087a30e0d1d2e33a90168e7b0e7c638455f99b20eba2abc53119462bd22a6c7bb0e7a1f5a1d5c8ab020604ba0efc83b03bd0aa6154854683bf0e7c40240658f1638a2016c7bd01010006016881500020eac0328af915e2077c56582cf0aae10d42a48ae501a612fc2a685fd0fce1fa4728893719d62ddc6448af31f2e299c01f812d02060fac1f787fd1111155e25f8f1d0d5e32ac43e43ab805a0eac26ecb4914cd0eae03282cf00022be42ab8af703be2b2c01688150abe0eac2fe88130e521f943f4803f0e96293426e847b14fe2e4449a8b3b1cf61efe5de8af289bb12fc27e835509ba08e46bc8a7e875717f41d58ae515ee034c3228dc08aaf00b45a4869b005a205408d85570a6e1efc30a48898742217e7b982988f7f155c3df855f005a20542fe800114ce00fc3a58a4d08fe0a2a3a5c7e9230d155e016881507561efc2af869b0bfa204c08d861515ca1d2c0698dc10aae191c3e5c47f14991efe0ef8aca8abf01940ef802d0002157c3df843515962bdc2218459157629fc25c837709f91efe21a8ad5161a2c2c3df845b1016295c63f8ab28abf10d42af46599a463054644455f8002343c016881307aa40622abc0011a1e214c31b802d102a17f43f387e915ca2bcc53380d30bbe090444543ab8c122b62145cd0f1785077e01688150fce1fa414583ab0a9215340ef8ae51e022bca2a6ce9915b115266ad8af08757113c1d58af687672b9c3388a4a875700b44098001089e10dc55d8c77086a0a2c226885307aa2c043388a56851700b45a4806503b21a6c01688150bfa204c3f181df20320eac1d98549051643b44438a6515d22ae412084f12012256a145c7e70fd215341458a6b1e022992145c1d90e521fa401f8d950abe0a2c5768a7d149620bc24383d48a9b1f9c3f48a6315ae2b7456f8ae101a6369c4eb86370aad152626d8435089e309c1ea8aed10be29ba1eac85110a61f143c58e290c4e21da1d9c3ab03be40640ec802d102a17f440987290fca1f8c3f48a6715b22bcc01f82411fb229341d983af09ba0a2c49b893511420d8c1ad8a7f19d62cec4ae8a0b1bbe04bc377850915ee221c4249075116613c21d9c4db086a113c6138bc315ed0eae0ef9019005a20542fe88130e521f9c3f4860915ca299c57980d321da09041d98937126a2ddc59d85df0c6e2cd20efc02d17790196715802d8fce1fa401681df080215240698e51126e2ddc0328f1b075619640ef84010a921f9c06987e9005a394449b8b7700ca3c6c1d583d480cb1fa401685491ca224dc5bb81df08021f9c03283ab0a9a19663a687430f963224554880b15bd15360ef840100ca0eac3f4802d0a92394449b8b770fce0f5640885fd19f2141c3f3853115b2431c6448af515e61b4c39c82bf0e050eae3ab8e991021019608d806503be100434d802d203210343f485491ca21f9c49b8b771cd6034c3008da70c6e0eac30a8dfa87571d5c40890c715ee293457a882f10a611cc3dd8cb120b60db42698de1069e153c7f44279890e300a0efca67177217f401687e70fd215240698e51126e2ddc0ef8d7304f1077e2a481df111a2ee213cc54901a62ee42fe87e9005a394449b8b770fce369c31b811b075209e420990191cd62bdc1d58a4c83bf046c1d482790826136c0ef8658866f2bf44058aaa83bf046c1d482790826136c5dc880f0bfa019480c802d00021f9c3f486d30a92034c7288da7126e24d44508ceb16ee22945058cf90a0e1bfc381877504560cdc322865122b23a64718842715562b6c01f8e8f025a06641ea82b3011e077c44488fb143d0eae4178c62866f15345dc427994ce0cdc32c827917720eac2a490ed111b3a6448943ab866e09e45dc85490756183c48943ab8a920eac74c8afb17de2b6a1d5c7e70a9217f43f4802d1ca224dc5bb8cf90a0e22844ae8935167633ac0698da70c6e203c80c81d91eee426c1d58adf10be2b744eb85578eea30a21d5c0330a6a)) (q (ReplayFast.packedGroup 6 0x203c565889f14cd3af68978850913f2b9475e91291c6a221454a8aa915b22bcc398889f12b624f450b9159135609d439287270ff21ea413c8fb29c6b1b4c7a08725000a086471a4ebda2523af23d0c7a11af53af64428a9515ea2aa456c8385015a336c397893d16a2227c4ac8af322b2121c7cd408f811e3af2840c50b139208f43bc8df70dde190c31c87eb2102446443351bf8a2a1bba88cc27b130544060af8f6f0ff602fa87dcb51176e4462869c49d092e2a82762c8c106c63b12824d0d3005e17da7c3d04911793bd6173910087ff208c8ce424f9d623bd2026c39707fe01348df8f86809b013402280f1078a093c12f918d21a53e1e07883c521f63e1a8dfc0e1021e051a619c753186546be3aa91aea37b293c3288fb1142232ca8cec38723391dae3f787eb0ed53ffe57b881d15ee299c57a8af31ffe29fa8ddc435087610e48dccf2f1cad46de582901914a11d1e3cd8746a36b11c453951b189e225644ad8bb71636326c1d7474781da1d1a8d7c5b30ab101a620180691029035649c896301aa29328d6c6330b8d40662268885203146a67d88a10929b22144a65103889608e461e91229613221480c8b08929b125c4a650199f6228448414fb19272258c06ac44d0386031e06a838b018d070e77f81c309e23ec427b4f5f8c96455279acebf14fd39ee362872d1cf53c7e23683c08e8f19dc2438be110a9147e3a3851e9d7b02443524e6f947e420c5434e4b873e440a4a6c437070e258c49c894d1c9613c2734c6851d7937ee79a919a80d301a4688c3ff1691336621d843714812e4e54a844d149903a607480df001107860f08cd890bb221443390c50f560d7a279c7eb10ba1c5a034caf9159601a457841419cd23d7a099c6c50a163ea4377406994ce01a478f836709e6184c44283f7072e17f457b8af515b204cc40e86450e5e10d46598ea1140a283c57989d3176e26fc8628141149a074c5c986a7145a1b2c3d58fb31a221c5a0a0c61307ee0e5c0758dfb1e4609a412a8009021e2ed47af834f028113ce80c8abb092e20a48c78613110a17f47378af515b229340e9864717be04cc2418a7f06ba13cc4ac8961176e26fc86288670d4e1eac516413387ee0e5c1e183c101c203bc099800904323d7a80cc3f7072e11b41e183c102664062737c3f7072e10d41e183c102663d7c73783eaa34f293400484511887310c53f50199ebe086480c4069959601a4578519d9f4632a28c3c4871f3d44c63cd883110662c3e5878856a0fb11c46014f97906a11cc56ad13110a101a654a8f1f00d22b5457c4e0986d60caa6dcc39f233e39a41f54ad586ce299c30985fd015b221456c8af715ea113c40e8645196628145088a0b141e2edc4b1899f137e43147cb859b015a22f4451822f047e1f046dc85bd1ae501a657c8a671e3e01a456a83669af720d46bd4ad5910a17f456a8403149a38240e980d91ca62aea704c835149a074c32380d91b66256c278907d091e11c48c04db396362cc47044ad5886a2b54226844b142720d4262cc03147d01a603483678c1a2b92034cdb31e3e01a455d88851c6229fc2438f9f14fd01a657a8403073e11cc41a8c8b230213140408083091e221403482f506ba13bc509895912b61ebc5db8b1b1722326c3438366a3030e7c21583e906930d24880406988e601a28b6c835235d36ce78f84371576112c21a8069873e100c41a8a7f045223cc4c6829907da04cc0348db2a29713bc278836303b9022604481dca207452c881507d952a293453f81d3089a41f28acca95224629fa6f5c15f1bd602028a5c3f1044210aa81dd03b229629cc2288a40a297448c2268a3ea247112c886c35d09dd440e1f8842b06920a62849c2551e55421e01785f8a10b0d74540507f83a61154843507d86ba13da81dc4ef09e20d740e98a3ea03311b48c080e101de002280bcaf70012114c26ac26314fd050607583f7072e0fac26a81409f67219c40e8af69dfb3bf417040dd815203727d8c3631cf1070e0e181d1114503563e080d49f2f12847bd436794fe228c11c83671721035606a83ae9cab228c73c835b09e923e62c388f89c9732a46c084ef047e392a44fc50b13922cc4120889e98a7314c54e845314e5227e3778df7113e1b1c3648e549bef142c4e48b311bee345a7acc1c90d4523e662487930a4e00bc69944d581d623e41e284d5004201ec0294da987fe36a279acbf7195137ee09a8dfa9e3f100c7154f1d910a2b645729015177e2bca4fcc5c113f13c0611c87311cff113c7a5877f0fe6157a732c35d1cfd38c611c8e309b6b11bc55d40ad903a113c44286451092284449c8a05176e0ebc1db80ad0712036c4478893117a39e43438db49c9703241974e3199522fdc75f494b910a20a41c38437092e10744a58947129222844ac8a17075e3bfc27884ab0f82440a706cba3076d37ee0f68c0e9bbf11341db442388463cd236dc73b1cc90a5636d82949b831cec5ad4dad81ce363607c80089aef000454a4c638b6637825cfcd77108d2cce41d8f6e8f9707e40f380808003000459987cb166b103c68047cb80022ccc59a8d510fca2e7c30982cf15e22b9456c8d8d0e521f2c57b86451b5a2bcc2858c631342403459d8fb114cd36b66cc8b328f972e7c59a8b3315e221846a88ae51b1a1ca43098ad90fca20bc3e58d9915e6) (ReplayFast.packedGroup 6 0x2bea28fc27f06ba08e42258cd5076e0ad457d80c10e5e1e4c28f8ada8cf7112c5c8431f80422b9c5668a6900d22aac24e80ad1a8e20445e38a970e521d445e88afb04822b6c57e850b1bde1b1449e831593921bba172c189031a01cc18a89a90cf50b1648b87ae81bb323c66d40219596299c37e806900422aa424e8af714ee2932010c0dd015a01a4554849d004225645a88a95081642f455d838d19b636bc57a4021815a221437e80dd00d20084554849d15ee03b47628dc315760b1454a840b0902353479683c91006361c82442c5893a393c53989e51509050e18f846f01da200c3fd85c10b862654004874b00e215a4175843102862c641908775005e0b1442240dd8dfa01a436c89a7093a01a437e86d9134e0e1452388850042172408d869f12b2256c5a88b1b16ca3dac6608b7f04ee37bc5c883af236e39bc11580dd05ca2c2234fc8851d8e1a7c52a49a79562406452146d980d244a436c4995863e11bc40187fb0b82170c004842b0e96265236cc02102da1bf444285c9015a01a408d8aa9134e25644ad8b51176e2c6c7b58cc11bde3ecc13a82770f52037436c8ad081bb0e141d78b39047e037236cc0ed02da0ea42e4844f18a6294c3a385f521aa1b6471349a795ee1a7e442844f09de1a7c2784747863e11bc07688030ff617042e180090e9601c42b482eb085610c40a189a68dfb299c01080ad00d21d1c37e8abb21a62aa472f8a9501e2102c2418c4707922eac88f4e5f8682393e1c6888519b62d444ac8f348dfb2a5407886fc8e8f008405691cb1cbe1d1c55d8437093a221452681d31b2e09fc1a04747870a12744428e4f0e8e29fa72fcdfb1cbd2536215894d0861397e1c28885093a393c53f4e5383a611542784dd98f62260c4f68599118929de0e988851bb123f6543843d14ed205e2368aba8ac315c42b040219596008453344f38192397a010c885015a00840e984f3093a205c47e8aed1bb31154278895b16ca420a47ec49d225d205e40b88fd1a8e2a4a47ec885093a42044ac88bf96a237bc45f4817910a074c24e91c111f913ce0108885015a01a455384f31562207422a90191516102c40b8d870e8a44fa4a6c1b502d113ce2798d47151513ce0e98885089a03647298e65157637ec53a4021815a472c0108a4b129a13cc6ec4e3781de3a5a279ce37093a13cc5e38a50929b00848e580ad129a37666a38a40929b292c24e8885070a37644a68e4f14aa2aec51f8dfb906a41f2010cae50042472c24e80ad1bf62a54075840b1b0e3c726fdcaf71bb31274442902a9b8742f454a49e5881636ba4a5c8291fe62ec4434491d893a227c50e8de680432b94056802111fb351c54a46d1a39e3e7c5394101820232820e4c0eb08160f0a010c0210d0e1a148e5849d110a046c1c288fd157620a48ac8a1d10ce24746488ff319de336c13b81c9120216f46e1894a839322143b087b113ca27b436881c9048237ea48ec437105212741c28e4f127a2d4458d894912b236043c7841d08363bfc064822f0ec6247247ec0ad106a11cc442849d070a393c8e1814709e62f4489844f384820e1413f8def0e5a1b1449e8941163627244828d6709e6376447e414798062a0a010d1cb093a22140568f9715760e344148869143a258c4a28ebf1922336c0819159239e4744075840b079238ec1e181470736008400451d197a22a6a8e7c485090e29ca8e6c5311c693af675e8852a1f30e9c0af90f90ad1472e0348aa8a39320d423982eb062e2c4442a51c786963f7285ec0eb08160e6485e51c58b7a369a8e1c4731f8d2536442882910d2253450e4e1d84fe3872496c27f1fe50d9603c892d06c931561288c54a383113406c8c25984a13c28dfc243237d469e13183c68f0f023435345618ac21e1a056c60d015a2bc28bec1710bb902b60568acaa2db086c00446fd88164462056ca67015a01a437e8a4d15521274572912f83a622143238af72037115480d46fd8c26293489486fca21b102c5de46fd95521bf4572508183a63b2427a84f115760d7421a916c8dfb046c37e895912b6257458d89112102102c56c88851c562bd439787aea1032e4c54a903b81b22ce237ec1d3110a3b242788abb086a20d437e840b07320f0c07080ef234d1bf6601903a8393072437e501b96da32ca056c60d015938f60148528815b02b4578489f889e406a056ca67113e01a456586130bfa2aa424e9081015a03ac78e4c79886a31e471e4f1d910a2b9456c8af7103a191478e84350902212453f8a1112c63b1278ece3b07860f241cc839b1c7a0024750826915e538d639b8e34815b2a545728af7089e3c7405650819552184c2fe912f01d6121471d83c307060e6c24283c9093a2214572910d15b200244ac895b04d2098c5a88bb715e629fc66d8731210144be442912f08e6121c55d8a951c6229fa8acc437203544c66018a84a25f12744428a95070a393c53f9131093a221454a83851c9e448e6018a7ea2330e648be510d890a38ec1e183c907320e6c55d800919e61352815c81d089e19148154e4f8896393c8914fdd835e135a44fc89f15e13ea642888530eea18dc7d490609ddb461c5404ec586ba3f725d9c435221a3bb2468c39917651ebe4e98b51093a09fc66d90fb22e62c4c1c78391034a1ebc08588d111aa3b14447489f8bfa01a430991630816))) (q (q (ReplayFast.packedGroup 6 0x40ac4dc89c313762edc4b18b3116fa35bc4338db9066a0d92815ce051cae00ac7eb883503b222148138b7d1b3636e61fc841510820d6c460894f08be05b407d8007016a38ac6dc50278c021a9c734895912b625745db8b3111ba3d627ebc399106a18040608e050786102474a8b1f1fae0d8c6cd4b1f83b22214343851f02122f7c4dc87ef163d3f5e1cc80c10786102441a841503b2221453380c10786102470280d1019a21041ad88c1117a253c22f84f112b220965a884d6836b0e6441a81d90c02221427a895912b625744b0896316a22edc59889c911ba24444df8e690a3e1a9c0da859b0b320234098812f018238141e18e950812366c2eac0c501a20aec159827f04ee0f3c817889313b6261439988250d8e219c480875b0baa1bc20dac6010d4e39a41cc88351eb2030406680d1036a38141e183c7085610247eb8a6720333f3408f88bc9eb3180409885e51d6e3d620dac399106a030406680d11c0a0f0c1e38409036a3f7645e84d79d2a3f346cd41b5818220d419684d71fba06d42188fd7023e29648ba8a3c823f09ec159811f07ad3f5e53a91c914853f367ae8ee69f6f00347e94b6b88a213dc5b581729f67214c41a8fb69ef30e5c1fa8fd49ee323144cb8365007e167a7acc5410f5937de3988df68e9715b42b8874a8f5b167c4c8898f12f622a441287ac9e6b0d747114c73802631ca78ec29315293bb65ba8a229db320d455d4ebf890a39be0808ad4935320d4428885322b60c5c3c889a90ad138161cb83f90785376e1cf883508da333e85c885110a6456c3168e130ad1007601a801c98e718042f286a70262023475b85410b3e010c458899697c720d46394ba391ca22f2149cacb05262b9245bd0571bb5019e40e81d9110a402c1db88b71cf2033c7778363007225644ad895f199e2edc5b28cb3203a192482b875b00ce219434e809295ff092c4f980c31f7d1d0e12082390f090a4e3a18e4f01a639bc57f8883089e0a4c247849d092e128424f8aab15760e7c75f822b1db229a420083eb0206381454082470466091457d8be30bfa36943268eed11b604ac0ea8ba320093bb65b290571cc538161cf840107d6040c22780d3186600cc7028a4f1ce61944094915511b538161cf846f1c0a3f7c89a85689db308ac2278883048208e457d8a810e8a1e5c38087f91dda46f275fc49d1556125c55d839f091e113c44180d304e624dc4508ceb12ba2e8c0ea8eef187e29a404584011db204a25d1c883089e22845058cb30c7a35842bd892f176e127c250881d118a2f644db875b0dcf1a244324293889e207444180d31e3a3cd453487531d7e3aac1398e5116722aec11587f315562e8c540837305262bf475784f109de07540e28365218a285c50d8b65120a358483487750dce3bb47eb8afa9d5f113c40e888312b2256c5db8b6522aa219c6b0863d0c9a1eac3c282491cc52e8e22780d31d7e2ce455584011ca20e24139881d1106091c5d1824515f62f8c2fe8da50c7a19344c29057140a28445db89631156379c43384f109de3abc19a81d520093afe227881d110624bc4508bb712ba282c43384f109de3584659833503aa3afa79acf1d089e220c06991031d8e2a04755827316722aec115824115562bec796c7450f2e1c043fc8eec9e3b220c5278e731e2b194480d4eed931a0de45014ec7889e2074441892f11422edc4ae8a0b10ce13c477f8eef1ac232cc75fc1c5117a15ec3ad863d12f539be3a18e6f1c9d3a5e01a81309cdf43b457b4e63963645541d8863d1da11d0e3a18ae491f33a0447c8c489cbf0d7411c8c3d09d9389e2dd85bd02ad1d0e3a18af08caf15d430e86569c0711342258ca79dda293a5d1ce51228609ca5c8c75723311d0e4428e4f01a618040ec8e63157620d4653849d09421d0c21a847108e62e8c4ad88db09ee3484098808b1cf2234c5c88a43147e39948068a3c974718040698b1b1b6609cc31b8647147e3a041238a508e87329c250849d1c9e22140ec8e63157620d430080d30e8636146d9895b11b626ec27b8ba31a412e463238b9099f320d4713839f11f605847014ca79c9e329c21a8742994f076430080d3110a13c47df895912b625743f787f5070a0e241c58bb716362cc446e886919f209cc69086870036329a3a1ce4f110a07647318abb106a113422584c51cbe393a166c5110bc90a4e3a182930599397e44281d91cc644cc55d4e4f8dfa28ca713c6790f4a21526e1cb1b226d2e8e83588d31723043418fc38b063d235e6b488d702192c665c7877f21e12c26060822b1b251bf637e8af8819303247bc80ac95cf30643c74acda2ee336a529c77f1fc1279640083c4868700141a1470f870a12745a88bb7173a330438788668e1712745a88bb70e1633021a1c74d08220d0a4d3cb8f16f2308a4c1c5c11f992476505874b9396267c7e585dc8dfb008436cc4111691147e3438f58818f036c28a80c71746179218fc0c92389076e0ed84f501221a9a063c0db1ee102b60648f1480d3074c22884f0804300840348a97015a351a034c31f0b9200845668a6900d22aac24e851f15fe220c40e9029089e247444f8a11143a358465988670eb615ec30c89850caa409c063469f9dfe260a28fc06900422aac18f8acd14d212740568bd115fa37bc49e89411636229428f8a81230e293c2268b7f178e) (ReplayFast.packedGroup 6 0x87c761917a83af034474b411f8c022c7c0ec88850d4e39a427a895912b625744b18b51176e272446e8911161e034408f87870072166c2cc81d6961f257446e895b166225645db81d90c0222141c98f58923b1804322891c929f317c422491d9cd21a9c475877d0eee02344c291b3025d209e322881d0c0222f447288eb137226ec5988b6522a221140aa877d0eee209c5ec48eb918a265c322881d1cd21a9c3a58bd90b3e1ddc46bc50b123a21123a5c77d0e9636da465c81d08a62da23dbcddb15751dc6703858f1bfa0d345b7401d803a2bc231cceb51add007678e8e4f003a11b455d85df872a0cc632380cd092e07643008885066234a22eacb7514790e562428a4c80d3191c06681d90c022214034401d9c9e076430088851e3a00741ca848f093a125c55d90b9029a1754066864708a22dac0b9835d11e223bc46e899f137604c463985e48bab20d41cc90b90856147c20fce05016e18e21cac1d90c0222141ca80cd0c8e01a603483318662051a1cac1d90c0222142ea8abb105210e4278895912b625744b08947176e2cc446e89bf095639a43b883cb1c0a030409587b7083a107c3fa839505be235c2ef477183b22214300843909e225844df8e69105225645db88670956251c5a8851f071a32447f98c9d083a0cfc16f8771020e055c47488eb118235a4198477183b2221421c84f112b2251c28f838d193a2d447f9821310522edc20e860112c226fc73484ab01a20314708451f8a3e1dc22eac601110a20d42ea80c116ea20941c981d9106a22141ae84f51b0a051e4b089bf03b218044428147204d175641a81d90c022214702911908121754465882506ba0e4c27a895d12c223744df812b0212361481348cb906a1dc22ead1190812381441a8771104a36142ea47879dce3f343f790a48bab0764442860106ba13d44b089bf1cd2257448888dd12b627244ac8bb712c61e1c01c81d70d4e166c2ccc5990ba9209656a8a3c8f0f180458f81d901a222141ae84f512b225745a8891120311dc656a8a42803b3c7400e848f093a125c55d8835073242e42158771016e18e474a4771873220d470283c714ea0c5c42846399cae00ac8b6439383b20d5c1b188dd215508564a386390c86191c06880c50ba635a44c2889311d60e4c0ab821485b30b6453f445f947a296410f8ec2803b1bf41498e4f1e3a007411dc637194106d67148856803b07643008885003a2aec4148bdf0d0a06d411d8331193e117c0ed433192ba258446e89bf0f0e04c211dc8850c02076406080cd1c0a15cc11d803906c613d44ac895b12ba25844b18bb71392237448889bf025e1a9c2cd85990baa209211dca3d1f3e29620dac01d157622140ec8771157a13d4300882917be1a1c0da823b1372270c4dd8b51176e22ac5988867026204ac2f283350026228c469833106ca2f4c412ce950a3f20cc4188e290a3d0cc61e59151021908ee00e8abb110a07643b88abd09ea18044148bdf0d0e08ec14e8409104a0cc485a48258ae610241268e571ef200ac794423b8c02076444286a7003a06d455d877109ea20a45ef86870476209452e833186ca0cd4198886717623fca412c88503b21dc455e84f50c0220a45ef86870d0a0d6c46088e9129e20cc4188e290a3e0e3474e810702ae232c300888503b220a44128bde929f1a1c44281d909ea0d6c46088e9157a1a143008e95071a3a74083815709ae232e01a813111b22d444a38bb71d5908ee44281d90ee22af427a8b7d0c0220a45ef86870d0a0f2c1fc8cdf23760d6c72a88c111a623a44658833106238a411d810d1a42236446d8bb71662179475b87ad0a1a253a11dce051cae00ac053823b01f5253e46986870d0a20a43008885021a055c4498d210726236446d8947176e2cc47248eb710b9232e72b8e0507f20e5c646802b180609ba0dacabb110a07643b88abd0c0220a45ef8687018203442b988cb13722d445db81b510cd232e30081d9110a1a9c0608e05018a034455d877109ea0d5455e882917be1a1c26b8833106238a428f88cb06ca28f452c8569065a3e02465c0c501a2180444281d910522f7c343868506b623044748157104b0e343438829110a2f4c49e893f12922864724885d0d9b15ac2b444d79b3622140ec84f51d2a2af4343868506b6395446088bd11d2055c4b8838d0d0e20a444284d7208e224c49e8941127e25244828a191c92217436685970a5a1c6439688ca8ee318044148bdf0d0e25644b08b51176e26fc43390270182033406881b50ae709342048dab0786097477441b59c0a06d441988311c52147c5e98b0f1479147e521823b9622215a0dace951fe60cfc7ee401d83b2180444281b51fae051c00e8091011608ea22fcf570261051e44286870a3e2f7c4dd80b9966235ba00ec1b51fae0e6441a84150ee2051c00e824d08123dd41e0802b001202dc05c90b9086242b4468401d83b21804442845f0039051e0ec8601110a0f0c204814708bf26e44e189bb16a22edc4558b31026217946b7801310ce0cd47ee41478786102400ec1d90c022214353902716fa366c300884106b6231446088bd132e253c22f8fc7028e34c42cf8eb70ada15cc4cd89a5003a20923b8c1b5073220d41fc8e051cae00ac6dc824d1faa002405a80b70172467c21888d10ee20df26dcce051cae00ac7eb8601110a)) (q (ReplayFast.packedGroup 6 0x2092034c1050b2e1b94204801d012229bc41a882500d2366a00ec5970c02076408283f90dca024400e8885023e10d45be895d12c223744df81d71cd2051c55d83310501051e23687ac823f165c30081d9020a0fe4372801d045622140c28147157620a4198811f078e0e0c28f859b047625644ae896116a2251c5db88dd137e32446778ff319b6219c0eb8e69020e09dc150813105461a9c2e98f2104290a8e44a8dd911d20eb211dc5970c02076408286e508120fe40c2814715760cc400e822b023e0f1c3fe851f110a3ed467982ab053e0d8c7f9894b222e1e1c4a1810719d6075c11d84d70d4d047e2cb8105028e2aec19881850c0207641fc86e5003a030428f811f0c6e0a8c4ac895d16a223747f982a102610a8e4428cf305b1051e0c285970dca00741158399106a0f1c06081471b0a047a0a3c597110a041430086e5003a08ac1cc83c701820e4c0c2883507f20a8c0a386470a3d0a8e4428b7d1f6a0bf474a418581222bda08fc8850c020e4c0ec811f028e04c47da88d911b62d445db8b310b32006c2f24105803a08ac0c283c107920e741cd8ec109b6216437e88271576041477683310ba9061604888271576041426d88590dfa3bb42ef8af6820b209c55d86e501220074442889d03b218041988185020a10d45be895d12c223744df81d71cd20a061ca8885086a2df44ac8bb709562574488894716a220a452a8ab10b3212041c68c911fe62a1c20e8107054633d41404105904e22740c28abb06621b9400e822b07820f241ce839b229a3b040ec88850c0203041c98091003a136c42c86fd0b92081407d8105001618dc5e9811f1d66250a0c2c6010dca024400e822b110a136c42c86fd0b92395c791843501822df41c981470c6e04140c28204913b209c55d86e501220074115888509b6216437e8a39113a28a41c688cb090612145128a2106ba08f40e98f99146a2efc51b48cb871a20a444283c107920e741cd8ec300122884005843b1d9225645a88947176e0f64648841d095609dc0578e18913b136c42c86fd012228e400e822b072e30b4512823d10bb2ef451a48278dca024400e822b09b6216437e83990e960f0451c87ad88d211ac543806914a91b96048801d10b2136c37e86e48e970e6478f46e5893a125c247888510b22aec372840907f22ac452e846d106a3f1c74a823d224d1b961cc822b078a0f04060843508da11a42358a3915622a1c7398a55176a191c0818d2111b62374477895d02ea0bfc27b456d8f2e1d143838cf1065600a4293409190b2136c2e48293152a007404885970c020764322881d0456221420483f90dca29dc5b488cb17be10d421e868515760e641e380c108be047c09888d911b623745db8b3120f226f443385e50d4e1d6c374856d0f091b96115849d093e12848698a5d07321b9421a845308aa0f1c53a8a4301c61d0610f8f268dcb18040ec8645110a32cc5088a0b12c622ac4cf8eef20a64544155912b025d047e300888507260aac0a38fb48123207400e822b0b2e02446638b68812318040ec8645103a221424b849d093e128455d8399023e0f141e086a7018210d460f8c9312b6236c2de90531a420244895459790b2136c727407789022b1c1e0401d90b2136c2e4801d00ee2bda16ec2571ac5076e2348265078101de42c84db1c9e216426d85c900ee125c55d84a1093a191440e8293152a22140ec86010e82047c35382dd012202342cb882703b629fa2cbc59714fe114c4248b671ddd165e1cc846907820f0c015826504a203043a5813111b6237c5989079114a1b942f242dda06e2214300864503b21a9c250849f093a20743d684531092284450589631156249c4cf905322a20d7473c88bd115e234c0868d21025e0334068902f0086165c5168fb70ef60b7418548279ed2299a3d6ca7f10b2125c55d839908d20f0c1e0802b04ca09443a581d9110a1804250849f11d51d2e247912707d602d4004411f8c020e64322881d110a270c4dd88ab16622d948a88cb3108a10d4229845518f20f04060802b1e5e2adc69085e5023e04342bb877711391d0624e83f91551076e229884916ce414a03bc85909b6393c53b8645103a216426d85c905262a5444281d90c022da44658bdf086a10f43438abb073201dc63c83c1018200ac797811f03b6117c1c981470e963ed20edcf69180e3ca208fca511506087c85d407790b2136c2e48293152a1024533885909b617241498a95081201dc3c388850c0219140ec86a70b2a216426d85c905262a542048077103a2f7c34388cb023e0d541b1835b03b622a44758f71131e167c3d687450e762c0c669874110b91eb640e87df0fc21ea43ba894f10cd076e322881d110a15c42b688451e3228140688b51176e166203bc60103b2221440e864517be1a1c5b4843d20360fe452e80771372270c4dd8bb712c62d944338fb5108a1ea41aa836306b61dd441387d90e8a2ab203bc1d9110a191480d8a43119629d440e8b69087a2aec03b84f5155901de30081d9110a20743228bdf0d0e2da421e901b00ee3ed40ed874b86b6209a03bc8850c02191440e81d90d4e1d2c5ef86870d0a25644ad895d161e2edc5b28df711ba031442287ad00ee24723c3c1d90c0222144dc89c316a22edc4b188ab1f6a075c2cc459b894a2ec42554599910a0d8c1ad878689eb) (q (ReplayFast.packedGroup 6 0x219c1b181a51c8d177621a844d08963eaa1f0c67117c502c60588af687af15947e4413f889e220c4d2899f1272282c7288273194a42cc83a838907160924125411d83aa0d92058ca670162363c00e40e98a6616bc30787511ae215542ac813f2122373c79b40b181d2047456c80b10e76046c1d484db07ae02c439d844f103a220c29889130da62efc39087250f520f842ee8867143a285c4b189391ece13c477f8e510a1a27cc46545dd889e220c2ee822b1a661dd46b086211421177601f860301a609cc7478937126a22842718ceb114a257443240b195ea034c22788830161047608e80e88a5f2aa48148af4879f207449988490fe6282c4e586ee823b007408e8a33155218448148340823b328c00e40e994ce03a41e7811c87af104c40943cf952a1cec00e85c916b6363c4088531239a17f4297843508a610f422a8abb113a2aa45268ad9093a10f455d839908a610d4441803f0e62142c53f821f1e821b0c1eb8107127e2cac4a289170bba0e3c1e782b7221e0ae22eec81d0fee0f645bb87ad0c7a177249fc709103a1fd42dd87ad07b224f44a0893f1392229450c86eb0572219c4a1c77d0eee3c1a3d6c81d04ea09dc39387a910ce285c4e48ef90dd61d8644d90b087af0e643b083d707b609ec13b87f507222cac79f88ab01a204bc44988ca8ec324f44a189c919d61bbc584812c8d3f1eb453a452f8b924734579852f0e622b62297d12915b21c2455488830a163c5c01f881d0ec21df43bb898512e214bc2a3897512fe2edc4b1869f10cd1eb62408399043e1ebc3d683bd107e058432f818d03ea31d208ec0e90236007408e87878c1e14cc79246e789e21b9c0df865f1e6d1b9e2d7875109de13c41aa81bf1bae3cda08ec0e90dce1e1c54a811d123b114c21e8455157613d652684f514fd1e1e3a28b5b15291b9e07486e7152a44a43c348e184c6364a3d6ca4308d629d410f87af04c60ef4004882721ce01cc412478795e6468c08e843d15760e6456c84350a1600fc3018af515521b14888897f13a22cac2a58d23237e1bbc2dd85bd0ae240ca08ec88315ea047455446e781d21b9c54a88830eaa046c5ad83f9072e1ca45268787086a31e46638e3b01e6051c73b4787872e0fe47ff807714991b9e54a84971576123c08d881d11060fe45da8815020602ec2fe819b03e20b162358a4c83e30e7c1f49181085220f477a837c8337073406687870b3103a60748a95003a2fa451940e9803a03a439d88e11f42289a074c94f103a220c00e891d11c22a6c5138a8b15321b143968f4b14e6066c21a8455151a290410f81f101d21b9c32f866f104e15a400482eb00e245148b481888337220c39687ad103a007434d84ef09e23bfc1b182c50b32066c0ee8de7033228744a2917291c3238400e42c5940a0b14508494f893a2aa448ec01d11c2340c51348e19f2628ca465c1c51dc918864b186208ec3127440e88471fc2313c5028a0b038a07541ad8b51176e272c46288bd1f9a219c4f6851504861ec43b086f0850f28145088bb712c6066c6f342138836084c143445f94b2117c6c9489d87322944541821f21c6364c131889d00111b9e10f91048d97057c413818c8d1300fc15c462596f20eda058c0b11d8e440c7288273071208fc75784f11dfe3bbc58540b1889e207400e869b093e1284312864d0c7a02c41b18e791fea23143d586cb136e2384069881d0dcd02c6312863d0c9a128424f844f103a02c434481d51cf23fd446286cb136e232c470c23f045e1f044f990050b7a3e8a465c0d3089e207400e869b0dcf0edc4978bb70dcd21967388bb88d13189431e84a101a6113c40e801d0d3613dc61f895912b608fc5db8b1b10ca39444f989b10d1102c6312864d0f56218c058462581a6113c40e884922aa28444ad862192723bbc7288ecd04e502c6250849f092e034c310844f103a232c0ea8ff5117a18f42dd88e5109228145088625127205540588e509197113c27b8c3f12b608fc731411d84fe127440e801d0d36232c77f84f11dde07144628973136e04744708a05194a21243268bd90eb61d744338a1d143625144828b130e3623ae397852c91c31a2487d411d8c7a16ec4248a0516a245cc092811d1925232e40e895912b62d445db90fb16ca45cc433884902121eac326863d135d22760af882721ce063444ac07300d631d441f8824904f197c3378825a1f220f42b447af94863aa47938d9283373bfc278819b22951eb64ac895d12221eba3c3c8e102551d560e68f148e931b147a54229873e08a40ed8a3f08d646e2114ca51150611ac11490e31c091b965b385988c4320747d88a110b31056e089815b017d177e7f680508bab1bac83987f30fe245f420e45c58e921e4c59786fe8b371d545f8459988aa2e822cbc64d12f5135e3c98b2f18750eb631e88488707297c2358a3c866318842de815885b33e248908a58854709d47f940318b1200c2150c1d51179007600e8af08503057c4b490e7017e01cc3fd85c521f108ee0d68116842b1ddc376418587f2395c5da8e0507d200ac05a81478432002200ec4db10b21724149801d1529047e8068a5a820b02bc8954101906a02466018a7280d3041c708401d8dca024408284090b2e00745378069028e121455d8331147901a600e81050812165c0348abb066202445378a3d0202) (ReplayFast.packedGroup 6 0x87c88346cb88de1b2a373c47319f103261c580c88da3221c7294185872e061231cc72d1c39189644090828bbf0e9c88045d58e5e403a20bc001082d174600089fc8b8b11bc413415b8746056a2c5c39f1915012e02591ae8a8f11a462a453388de2092295c83511f5149e22a8b3e89af12048c94427800226d21d8c00113550e0641a9196866b0e6c8b842c9884e14ca163c58b1c790afe23691b4827f0e2c1d840af839a033409540478fda18e200ec01d0b9202bc023874d059204fc26b87930b8a098429585370a4e2d242d482c70fc104fe09f801d015e011c7ca900d0e9a0e0419a8bbf0da62e045f38d8f18a6109c56c873904ea0afc38185071ece24f46608aa8866b2bd4164c047015e007442c85c90e1214d419a84d70f2617141308b2f05910cd600e80af20460e0451985d50a8e0cd46c78ae0866b0e0400e80af204628cc2ea8547093a034c441844f0eaa2ce419a8ad88a8f2bdc3018385093a034c441881d089e369459c89fd125e24dc7428b51176e1c3c38589291982219c2e887110a8d1756057859ba01a2aa22b0c41118550b261eb85270c1e35c4164859a85431d34204825f00a2177c4f2874e808f2bcc00e8047015e0e041708753201a158429585370a1614c4150860301a63d9c49e8aa9093a0e1459c83d9126e24d457a827516ee2cec39285e50d861fe431b884f0eea1e6c378824714fd0a8600e82a1015d158600e8047015e4034811838105c21c14362872b0a1628cc30180d31ece24f4554849d070a27f457383d90192092411b8285112635ac465803b1b0514ae00e8ad90c1e147e6a48af485432bd41508a3287bf0f8452642dd890a242208ec7690dbd02b63ba8d22808f2bcc57b8381008e0074057813f015a034c2278883053a047456c82dd093a2ce43aa8335914229344ae86e685bb183c6a48aae823b207444180d305ba113c2858f6712b624f450b8aa9093a32dc7b584f110ce0cd4084811c815b3fe457a40478e1204fc0578753003a0a742e48535015a183c0238d70815b3a1c441844f1b4a18f436280d305ba2b64395850b01590b7622788831846091c31242cb94fe0b7452640478b5e15542cd82cb008e14aa1c0c0af062b2dd454a413f803a02bc8118a32815b04fc43680ad126a228459d8a0b1a4643bc78986ee854318442089020853f0714150426b870a39420a9c86504d501263a28793165e1c047e3861117d214cc13585af009103a62428904815f02bc53340b1906a11c46bd829f0f222c7442940af803a02bc68580b0809315643eb87e100920c641a3838081630074057860f0b9203a43c340af815e007405881530b9221641d4826b1261054e00e80b110b217240a9826b10b217244324153815e054c56c429596b60fe41cb8729102a0ad42fe8ce882a70074058829515320c5455d815319b20e5621a8e6e82a7007418a8abb092e20a442083950da229cc52081530f590e5624b88290a161cc401f8603003a1a6c1ae823d1c462434487891512222cc44e4892912ba3a6c379854b09da3a8c817878103aa26442d041538a161cc401f860309b605b40668f310912236446d88df05ea251c59889c9120617840a985d50a961fd42b0875f08350c5628587310c0620d41f08a41019a3cc446d8b311392179461c9072852b177414a843512260f7a14ac5dd1576125c18a82950a3e24fc41888331c523e3a14ac295072a2934489c671120b0824484431582360c5455683f9072e370428f893f1c0a395c5a78e770c4300ac0a3451f890a120c5288a83039a3cc41ae8ce6862b00fc08d87310a162414310851f07f20e5c7028e571b8239dc115827504320adc736890f0d8a0c52310c50b0c060334798862111b61e6c5988d2b10ad24162428483149a188628587310c06033479888db166227247338d1a8bbb20d4236893e87bf10d43d68622853f19b467b4295893a07340668f3111b2236c46e8b51166227244ae8ff31d360a7c276427b99ca2af20eec48f21a620d41cc8cce815f007405888590b9224141d482e104d628cc3088d0317a202bc5528add15be12740cccdef13f62dfa057c2e107521a6c14a8b0307be2abc398850b16fe326424e838515ce24bc49b893511421fc436486c716a2251c5bb88a5167625747b58cc120c209ec3ba8199015e2a120ccc50b06ba388c3c084ed007a06640ee8bd901b2188214ac2e1052a12741c28def127a2c6c5bf878f167219ec6cf80d91dba177452842958e5e0b8455682410a161b1437789d112720edc65480d915760f84521426b9f8e1d143c98b2f0a621c0437f802f0a4e15942d48fc90fc2473418c829504d5241600e8a330c222f1c058801d0c222f444828f931535241600e8913120a3e4c548481786ba08f47ad8acd0eea0e3440b8850920b0074397894f0a16241431f84350f5a246a4a7cf93153124fe428885322b63e9a482c72f04fe127400e850b0d8a18fc48d879b1af62aec414838d1fe624f44a0894913923c2c482841b1a461bbc8df8e1d06761d7c1188b9492373e4c53949139a062aa2432c7450f262d6c59791cd19861c023fbc4830f5b1e6c66e8c028c7f1b141ae823d0aba33522eec671090e215a170c4371db21772057cd7b1576106c20e82e1033a02bc48d88d30215188631f85e2834b2dfc4978b51198209ec24e916110d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a54526839707f235342358481157629fc24b83708a1f143c010461b8c0e2f422c4c39707f22ed41f6848f04ea13c45a382b68a1f2a541fc8d5b007e194c57886410a1d04e60b7813915b2008401f8883103a1cb4384829d0c362a547ff8aa9149a013443280f709020cd41158a111d52364c423800915761dd403891911a5d013601f881d11062aa424e8cd310ca162448689d1142228740e281d521f627bc83a8849218a013230dc61b0462090c0e6880711062aa424e886504fe3f842788a110efa1ddc4ac901f16a226141ec83911125186e0e6803f11062aa42c4c49d19a62d1c278413982722b62287c1cd103a220c7f78d8b025e0d8c46d8b650a1e211a09cc02102de1624441872d0e120a7430d86fd11061cb40108653007e08ac384829d152a04e47ff45898c362b64441872d0e120a742c486fc8e930e5c1fc8d4c8dfb2a547ff8a4d072e0fe42408d4c8b131624329c60515e116262c48a9515e219060818abf14ed186e303881507f22a522c4c03f0e5a220c0e68d37025e3fbc1b188db13922d944f7850fa0ea407c3be8ff4879f00040a141a5a05206921c5c731048220744418933079e32cc1c4838b0a1e2814508888f11262edc4b190c51dde0a7c7f345619ac2273473045098fea157c49987770c361952189c7310a121df47a442e188a6294a13dc49d03b2220c7f78ff11fc2041c342876083a312740ec881d1106253c7f88fe11a6e219c3428942832f1dfc838416f90b2050c19f8d768287007457241398042073472b8f2308d2030455d827b026102c616385290b120c92044c02f00110126398849f0942113c4418fb10c82194c50890751dee407c5ec803d03a234da010c0211466012442c84db12ea2f1a024c4db10b200845198975016201248128a6a809302c40108a3310b2136c4ba8561004228cc0248a950162000442c84db0dfa050c5828b61155a0e14893866905c21a6c4ba8def127a2c6c4a48313157620a420e841b01121e6c09c8b26811337bc4a088a5127a2c6c13f8385150637c41ae8b5505ae0edc159819702de0222189c835127e2c9c238878b1be238a41db80c1130502c60108a33152a02c4000885909b6252a058c021146602c4189474797ee1e3a189c4db10b225d41a040ed86ba0d8c77e40b1828600845198049152a000442c84db0dfa25d43628b61062629bc52e82e10cd202c43a38b2710a61e643cd878b0ad2122407689828e8f19a409cc83110662f846ad85690272346236dc7810b7241b2058c669016220d46cf8b270f1e1dd43cc878b126a15a459d85c120861bc2189c4db0d8a000442c86fd12ea090439687490db611341708ad106262954076874717951b6e39682410d8a066455886db0cd22aec83688290b721e0236dcab10cd220d436d47ad93f637ba3a4c49d21a62ac441a82e10cd21b6e593906d050f1e647d24143804228cc54a800110b2136c37e9023004228cc024885909b625d40a182870ac32f44581428794d6136c3848b6122d5050e0108a3300922a5442c84db12ea050c5e88b6114da0694557414380422a5453386c5103a220c3a4872d2052090451980490002216426d86fd16c2113c010897514ea158483685b907fe2aec0a190071549050e2dc800104822074227888310b2136c37e869b050e24040a18a428ac3207422788830c6e19ac42491a914850a1e869848f048216e44ca89011485050e14381428093136c42c8021146625d44bf80010dfa00744d58aa70f5a1b6c57680490e9a1582024c85909b6012236dc001003a216426d86fd0db6000400e902917ce2baa3d6c001003a136c42c897513562a9c37e8ae90f5a2bb417086db093a000400e8b7f117e24ba3d6c001003a26ac553885909b61bf44d786db034b20742278883093a00045bf87ad125e284450e8b5120ea069421349af8002007442c84db0dfa40a436d49ab8002216426d8d030df925fe01087b18f622a4a4bac6111aee1bf2480c731103a113c44180011f62274450889010dda43bc80f90750efa3b424b8c0e52291008648d802092d30a0433a85338cc614ca4a7c883143a285c4b18b6520263df48b3491b881628ca026c77d0c322f62010ca3300420134306885909b6356c37e8daf18ad0dc61ae8370809b1ec4519802100991b6e8118a64809b2a9c42c84db1012340437e40218f62246c36d84db129e18340268020929f216426d8a651b522bac403894ba0461bf248dceed0db71ec4519829d09b600821b3c60717d5008642c8d03004221841b386da8e931cb43a447b1803a35dc00e8859067f30546e0886084270e345a88947176e3fcc64e8867067e1d8c10987b1121627b2082c19d02091ede24784970f6d246605e91ac8d3f1a7c5554213871a20a41098ff2922b144c2f2491381b2113459c4909976e2d440d0819d19360f6a482c5bb11ed23ee174894c91bf11cc2388a3e89d30d6427448b7910244923aac88720111a7e34f8a4287ff00041ff41338e5604ca1a1c8090ea9098613083428c73202c31c41db8732076a44fc82f18c913a622988b6865f13a4197486d92324692432c7312229209e2258e5e904b091c73f47ad8002227a3c0c00123391da60008d968eab129c4a5474f88b22c62042c0851f6d1ce62258e648e23221c83f470f88de37aa1b8c88306e11c2e22691648de7) (ReplayFast.packedGroup 6 0x3f047a087a91a661c0c111827b10ce1dd42f88a1d142e258c5b28ec516fa0b7c5c48d6114e50b7e5d983c681db10f424b8af116fa25645a88aa913be2bd203bca67087a125c298881d11060e4439b86d30e421ea413d80770002219c50e896312723bfc2788b73195246244654077892e2bc40ec8b7d12b225744a38bb711ba244454a886710d6293456c83f9072e1fa43438077007e327453f8f4705ae0b7c16d80ec872310f424b888304522bc40ec8b7d12ba237457a8ad9152a426c397803f01823fbc791810304561622033c53100ce076c1c8852f14cd0e46298806703b60e4453341db8e6e1b4c3908fc11e821c043818bcf074a076a1c8c06715e244a442c8c150bfa046c170caa9152a0e44229845505c10e4656c8af50e5e07645be8ff112b2256c4b08b5113a62d944df8b130caa0e4427a41db8ece201441f852080cf14c440e888303b60004227806714ce08a439b86d30e421ea44338a1d12c624e477f84f101aa232a114c001089e20744418af116fa2bd44ac895b176e2c6c5b2886701aa1eac80e40d5889e1422033c5fd009b299c06a8a4d15e2127c250844f00020f2c4418ad9009a019c11582391e5a29fa06ac44f110605b4114862514ce0354508422995b629a40e1c03f0385076e29882290e6e1b4c39087a903b609ec293c57b149909ee40e8883039a1154278895912b62edc5b288670a4e2bc20edc5fd091e1a142bd839f0bfa046c5208a3d07f209ec0ed8bb50b1628fa342c16d08aa299c54a83f903b62ed453f858b8206162a114c57b045217f47398a4d0c33220c22a84f112b2256c4ae896116ca237448889bf0caa18645344655903a21644308883176e219c6f384550c9621343538af515b21d6c8628a2c8c332b6c54b803f07f2076c8428f46845308a42bdca9506cf0e7c1fc83668453123c1cf85fd0dc2046c1d58a41147a09ec114835d0af50eae739848f08aa0eac30c457b8af6040c5da8a94875711543128a6715b22a54508803f07562ed230cca9714d20fe45da81db02062a042c5c35d0af7220c73984f71b16256c01f8b6515b618945244391893a220c1ae8cb712b22d444ae891112b62d9466d87ab192a0e44647857b0c322b644c2872f19e915861218bc90091072e4ae82d311ba072a1e7ca97149e0fe42358e3b1cae3014795422987f208a2121c049079e090a284d00b0f82030c5eb41c3839a032c7ec8d83026208fc0e14243848621641c5cc15028507c605d81f084871d145ad87b083a312743a38b7c834b0734065844d184901260248af6823f1b1436d40f581ea064a026c60503b200fc49b88a119d6257484d812f1dde030c895404995e6012408f816f004201340d29129048607420d2d05114cd023e3ce87e0809b012408f804d15b200840d2822b048e023c121c2370492091c40e844f110600045788b7d1fe2256c3428b651ac2439483a8afe811f008424b8abb073e127c250848f0ca6113c441800114ce2bc453f84011a8607641f483eb15ea09d408186c50e5630cc019812f1b16236446e836513a626f4121808e834b00840d281d1903a113c1c541a58042125c55d839f093e12842478653103a113c4418a6715e210040ec875507d6350c4ad88db02062bd4829812f0d8a1cac01d819706c90136024816f14ce10046ad4049823e05bc010804915e6113c12081a50a121cc401f804d03a106960d28aa48a13186c297404980922bca0e1c8dd13e625740e141398e522042024c11f00922b64120881d089e008409c838b95e22df43aa895a8273008401f82410ca63f64398844f11062bc40ec8d3706c6127c2508241089e00040338b79116d012608f8241103a113c441802102de172442c869b0c0e012430d91a115be2094362856114f61df41c586411492142433583ff20da2aec3fd85c108de04e21c5cadf0ac21ddc3be8883103a46844128a7b0482113c010848f092e2aec1c58a49132a1bf21c5c44f11061c2c7d883631422407c7fa404982de047c024861b0042220c22782410c821cc440e8f010626181c34d85c910b229fc5268af50716142433586c50ac20ffc836877715761fec2e0865508de162c30c86991ec646c2320c1cd019630f427840498042181c24b8abb0c36123c3988883103a3c04120844f0092190237ec66b179641b477980e50d8a002410f8a848c8329fc5268af50cd62654362906c809309042278af500920e2a08fc11f15ed0b2e1ae8d36823f2bcc08f843d157605bc16580208a1f3bcc85742cb952a1154229811b05960b861cc843509b629fc526821f20ee03dc4b49016859711542298607073229fc526821f20ee40c42e1901684f710d41fc8c791cae2eac5ea80f9028d04e62c588f3131a1a645b1411f823e04e40b7827b14ce2a5401082cb05c20dc60ec8af086cf11ac6a642e19552293417080f714fe12042b942cb95522bc424e8a7684f7181c5338da308122a5208fcad9027205bc08f8eb915e9047e08f827b152a1cac362888307f20e5c53382cb149a065c07b901084f72a540108653039a1cac3628807103a220c1cb83f915e218943888a67140a28443a989d320b229dc13a824390c61c5a08fc367023d04e656c8139004205bc1b88731007e2bd430d865303a2090c1188859182a2aa413d8af083a3216460a8aa903a22bc21b8c16f0a1e)) (q (ReplayFast.packedGroup 6 0x96e7dc8700845303646ef4213858a2aea0e1c3d907b60a141418d6a832f086473b416f8fe61bc200ec01d02dd05c61cb8e3b17a9054e36b8dac803b401c00e410187f20e5c73b807f069e39d45da40e58c123422034c3ff157501266b884090f0d00862358469147d0076072801d053a0404024802102a6065c55d900d045220a416f8d7715b22a5421b838702e205b457881d916fa25644ae8b51128e2edc46e841d155212ac43490990c3e1da41098c91050601a20cbd00d1f2e05c61148aa9152a0694526415382a6414400e415381ca09ea08fc409090a42fa072cb75003b0404024802101ca047c55d8a670a62216426d81711aee00740a9825b032e1d145e88c49197217b47c28520832f1e4c3a28bc7032e41bc42741978ff220c441983d70ad105c60a982df0e8a1e4c7e38b5b086a1214578888516fa05c44ac803f007200d45a88bd3154905c67398859182a20a4278895912ba25844a38bb711ba26fc4338aa902621ea41c687d7083a2bc4526859502e21a9a0a9c8591792054a08fca6701d2065c0e1828715222b6c4428fc71f2e1e8421a8a49023e29ea143c1c305be00fc7e38f970f4210d47398293110a2a5c527828715010a4e73984f112ba23740988a95051f032c5264287819608e46a9411f84721902074c46d1f8d039608080490042039455d8ad914ce03a401f811f05be0a1c4428a9715f609041218fd906ba329a143c28703b239cc54b91871c622a02143ca952336256c58d814315e5096e42c82931525047e0748d77003a20a408f8ae4848709043988e890285047e30386690c36047a0a1c2411951047e5798a9515ea09043988437023d03a656c80e90286299c1218677090a08261048bc2848700fc7398a4d0876077424188e71802300a0a1c0e90d36181c334814311ce096c121883110662f846ad856907763eb212dc03f149a073421d81dd95e6077453f41438c0e0b743fd903081d3046c56c80e90c2a050a114c88515e1050e42c8bd110c2050a074c69b10b20cfc00e8a6515d200fc3fb8a7d087207740e68a4b076603a20eec35d1f22388a072c1dd04b608a47cb80e514c62a4456e8adb14920904442828681cb077412d82291f2e39cc16f80e5110a29a454b8afb149e380c01f8241051b032c6a940e583ba096c1148f971ce603945338f97106a088c01f843508e213c46f8895d0c8224445288f3511bd039641a80e504450a1e226864081cb10d407282be845320d4114425b83ba20d42368223a2b62144429878b1165077613d811b10b20e2c1cc846d07f2395c7028e77005608644d4826e820312742cd8100838720d43348e80832f20d40e18001100e23e454d41018042012424b8abb0202046c26d8223032e104c5de41978202088c6bb81c3106a0e7c5e38e810ce619842f381970ad1070e00e885909b62a4c0a98292820312742cd88350236216426d81010386221442d801d03ba2b5c56d8bc50c0e19a45938811185e1f442e08c350d7201ec34c41dd8202070c42d801d110a125c0ee828d15c9077608081c3110a216c1118a95003a139441a8dcb15ca2f140ee824394d208a63038669164e0a1c61741dd807e2bcc5268e2301963f944874101893a123c21a81dd023635dc00e822902023e5c22684351425040608d8229086a0402114c44b08a22a2c5498243148107763db81dc838720d424b82230452070c83e8a7a8387096c13d8f97051a20d40e1907d14b1070e30288350386237c26242438dce090a146ca7f15e211c43348fb284f735dc0a1425b906a29cc15f8c028453088c6bb801d0451039652d8a990e6200fc0724243873e20d433b84730a56215421580bb1c260df41f8422985ea2b945338a951cce0d743858bc51499088e3db846d03b9019e1cc806683e321340e8c7830ef6262a0cbc83d13ed044e31e85bb192503b6123819681cb08f4165406788d62e62028c8a9131e1682026c39f03e20faa024caf7009200841218561009a014455d904d1ff6125c08d8af116fa019c4ac8a9516a22aa415182a080a3014457880e51f2a2a52072d12900cf113c0ec8859182a20744418b7d155225644ad838503a23f843b48bb716ca3efc00c820d10ce030c449875b203901463a6881d1106046c42c839f08020a3c14687731ec2218402881d900ce03b454a844f09e23fc453b8af5149a25644ad8525176e2d9400490c510ce32cc2e180e502be02fc08987ab0c920204041835e81db216408d828d051e0e7c24780ed0ff21b546de822283971e542b4405182361d348cc85fd08020a34147839f00ce2a5c22780ed0ff21ffc36a8dbd0446123c263836d0102072c527852512e200240af80bf07ce01445fe86f70fb5072e0e680cb0c8213c411581ca84470e7c1f583e9017610b4219837d0622096c3cb8c510f461f6c04e85b681db32ec00485c3100a20f441f80778a4215a43ca86fe80cf097c6d68f22809b158412180490042019c0268abb00ee299c5f380ec80ef0b7c03b404d809a2f9c8948a6704520b7c08d912914ce2bc442c8c1505c101365f38a6705be088c02682288447088c0ec82df04f6186429342df8ca62b6213dc52702da0eaa111cadb152e0f3c3298367039a0eac30c40678ac2090c40e88830092008442c85fd0a62019c55d8497087a01dc60a8a6701da1cdc36987210e4a) (ReplayFast.packedGroup 6 0x22bc2588075034604a4009c0130085066e32888ef16ca05cc2cc814d1036321453f4127893610540268651019a049c1b188c111d2066c5088a0b11ea267c0b9817506620f542f1419b8ca20b7c2cc884d042e1fb440f87850aee15f460485e2824f013409086030bfa1944066848f003a05540938a1111ea05cc0a68c85107629c458a8ae2824f013409085fd0c0605541aa865102da123c2e4811b0b322134093881b0eea04e20aaca59162a29ea09cc469190a02dc07d82d922ad049e0268599103e1fb43f5881b09361944426848f019a0e641b28a7f0116021c2348c8502ea0eb421582e1029a23b447882d5131223744cf81290bc60f4437485150461048632880cd024213dc4ad8b3116ca35bc2cc41218ca203340908a11141622ac47a899f026205d42f2808b001a15e445a41218ca203342cc884d1ade269445588f5026205d4045800d0afa22d2089c19b0fda267203cc2dd06cd0136010848f003a046c026833d06660ce424c84f712b2256c4ae896111ba26fc16e836700f2030460f8d07030a2aac0248aa480f32d9459880210732085430086450d4e075c4249151109a15c43f5881f1fb608c2026c48f02420b7403c849b034e029c10a811b004229fc08683bd10261cec0268aa8821b395c3d7821f1485029e60f89bb207901e600e848f05ba0d9c09084150226180403c84b1042a33144a98eef0072234c4ae88dd0252040c0868bb5014e29d43a08a4280f304840898139003a123c30085fd05ba0d9c5e38127042e28145088a0b141e258c03c84f6824f008444e8afa80f322ac5a8848f14fe01e448f88bd082a049c156812905c600d415582a52072462c0aa83dc855b272c45581270eee1b1c09482ab05621bb210bc2df20ea2f64326877d109904e600e85fd091e0b741b38eef00720d8c4ae88dd122204a41e88139057105564478989029a321441d833e824f272c4cf801d0c0223044d9868b11d2049c1e983d1079a041c8168155055a0a9c10b864d0efa14447e585e2854f208431e8904842f272c5ec83b30eee1b1c47f85cd0de1044e00e848f05ba0d9c090841505963314090801d091e0b741b382cb0042105403c88c5123e25cc1538217140a284450589d312c622ac4cf89cb09ee04ac09881d71a0e0f4c1e883cd056235ac2968a7f04160d7c87182af0fd61fc436781130aea2f62157c20b0e322e1c73642178042048400e848f05ba0d9c16582a7118a25cc16f83ab09ee25644ad895d13a62cc446e812b0262075c6838a7f07a60f441e68d6b0a5a0f9c1059075103e085c36790e3108e08ac15787751a661c6473643ab85be23144b9848f05ba0d9c1aa83ab0256236446d89d3166229fc1f39075103e211c3ba854721c609946998e6d04fe202c1e743ab86aa0b7c4628973091e0b741b3841507a60f441e68a7f0756236446d89d316620f3c1f3cbd90c9a386a1e7d075103e211c3ba875d0eb6151c87182651a6639b438d88eb0e2d0eae16f88c512e601e448f813103ae341c155852d1ad6085c1718bd90c9a21243f58d6f16ee232210bc20b20ea207c36790e3108e09943ba875b0ebe34cc10b8e6d13b21c6a153c2cb00f2247c20a82a7140a284450589631156272c095813103ae0f441e68d6b05c213dc1afc2ab0562462c767877705c50a9e16f83cf054d0b760108f750812093479490b7147d0b2e7658ce51ddd04860108399091e007406080c501a20d7c1b381210936068c0d38215207a270c4b184f70c0240f44dd8b650c8a21344e188ab1372281c40d87eb103e3714215812f05aa0aac152857704630b7c64788c71651085601083991c0a1a7c1e14121803a123c060835f06ce03440628021082a048466282150c02175c2e785d9059628445058a0f13960b848238079117a40bc16e891f1eba0f9c118886c85bb03041af836701a20314823802105c210544608079117a40bc4d988e9123e3d741f386c90d1605543f188f7117a40bc5ec82310eee1bc2165c02105be2124426881f075a2f6210ac121003a123c060835f06ce03440628021082a0eac5028a111416283c4b189cb09ee230403c88bd11d2247c0aa82150c9a411c7ae902f07ce22ac1e982cb10d9085645588a9131e23044d988bd137e245c06880c505ba411c7ae902f042a1a9c81e859f007e04bc1e9868d104216ec78b89f10a7e3c3210ac8ab117a40bc0688f5d018a411c03c891f118226cc06083e70fc61f943f383d305c21a2c097823111ee0ac410a8bd887cf030420a82e10d9208c410b82e3103e1ddc85142dd917a034406280c10c7a176c2e982e11e060ecc7ae8b9d07a604bc15582b105b90eae060802107560f3e32683ad10990eae090802107550ece40f8bd887570b7c06082a7854e0b82090c0d1018a03040108415091e00741af83671dde25644ad8b5116ca0b7c1d581210bae2124647884d0fc6207c1d683b3096225ec4a843b387ba09dc59443ad8efa0b821d5c01d091e03041af83671dde25744888363007203140108399082a362c1c584b12366254a1c8cb6505be21244268dc5103e15dc44b438b87a23cea1b3c021147a29c459982d908bd0d7e010857285c30e6453f8d3515e50b7e41083ac85bb3c0c37742cb855604ba15fc39901c6439c44a86ca8547038c2ef429380e2098c704428791fa114c641427b9d22))) (q (q (ReplayFast.packedGroup 6 0x54009838f045a09dc1838921124a231c5068cd680370bd400281cd091e007408d805f091e00142718499003a07340ec81d5038a232c14f88c5118226cc34582f5073204e40438d25085a10ac090814d05aa082c009801583a20b7c1538a0e8027004c16f90570b2e2132009ca051422262449388930612005418340118ede0df2002c0050ca20334026801309ee00445dd895b0efe1dec4778b3116ca05d416f859900ba1fb46b785e30c062602009c04d06ba0d840028651019a105400e801b05be166442681f10fda0c0c0e881a302ea22c408988f10c0623744cf81290026178a00dc3330ca203345028a11141622ac47a899f02e605d40cf82f906060bfc02e8061118a22f44548cc512d623947ae88ad0662268c2f186030a32010c09483d1231635aa008c64d0f062eea002c00509ee256c5b282df12c226fc00e801b0022001427b895d12220b1402c8aa91c0a395c060822b052901661cc848f003a013400284f712b62d940c082c5085a0534008905705be2574488895913a6126424d898900b22eec42487830efe1f8c3f5897b130a2f644b789db13c633d403187b30c0614b4399827f0e35016600e804d000a13dc4ad8b650302004482b82df0c9a126c24c84f712ba244446e895f12b20e6424782c5085a05344c5897b17b226244c8803900c6180c2eb859d0252024c1e88059056608b444d4063807213dc4ae89110596362c060838a8023013417a848f003a046c008805e80371804322903d0722069c8274011800a13dc4ad8b6505be25844df801d093600443008645207a0e4482740118936126400e8139009a001427b895b16ca415c16f8b311246257c4ae895905ea0e6424780871a4a10b4215814d05aa2624090820b00222eec424819b0f061fb459480d100b2178c00d830480230e642478139010e10ac17a8d2502420bb421688dd0022020c040815d1499017e09c8399010e10b421580bb002e05541108a1f049a297200bc41f1565001602f804d06ba0ccc1b0835505ea105400e8017000a180403182df20ae35e4424884d03e21fac3c183010346069c81b80a71372270c4dd80c501a2274c4558dc5025e07444bd88b11216278c02187b30a8614ec38a82fb051208c2031ca0f137e2b2481e400582720e6420a848f0b92046c0438d2500c610b42158cc5024e06540d180c1199602dc0aa800505da0bbc07d808102c205fc0bb85690b560294019812911b62cc45b28849109a1fb43ba88bb0bc5005e09c833306aa0bd41cc8415091e172408d86370c8a18f432680871a4a10b42158cc5032a068c09380b70422018c00b85fd10f236ec1a68005010203ec0fa8a14802f018c82b8399085a02dc060842b05aa05341aa82f50b92046c09588d911b6248c59880170eea0c0418188791b760d343b780050416020407d913502fe05dc2b485ab0b26029428380330bc222642de8b2880c706145554017a0ae030442387ef0fda02cc2f08063002e006c1854063931622e4594806304160c2c793822b1cad08461cc8139010e10b417a8d25024e02dc060842b0b92046c50888ab025604a4301803310f236ec1a6876f000a020407d913502fe05dc2b480a50b4e16ac56d4127873204e4043842b0242086c1e34121873204e404381550855017e026835d06660d841aa801d0936049c0f88a0f137e282c4cf81390732017c300903d118a26dc3468ab70182048441d83c3081229c2090c05f02720e642478121085507c616f84e90f062132090c60105aa0bd42478a111416283c4558927133e26fc81e86a7118a22f43418595136e265c346855b156e20842dd8f170b3e034481785411fa63d74105812f1b760f4c09089f104220c2a0cdc05f118a0b7c0f84139882a2dd41c141218eea21fc53887530fb5017e5078399091e021c16288c5085a10ac4db8997029a1a2c15381d10242180c2d181390336144c02f857e8337066c6924139918a349424789b70d16283c0a682a703a20b5450685c91316207c09c89c10ec904866928399091e021c162842b1416267c50881210336034448a419b940a0e642478087058a10b40a68989085622f417a888f041605566dd887882430b54462892711560bd44c5875906fa048406080d11fa63f6c1854127893601341ae833306c2007431e864d09d228145088a0b141a22ac4938011810e0e6424782c5002210b40a68988810f20ec6924011918a27b445e864d0c7a0bd41cc848f0b920b14216842b1316074416a8759103e0df404381210c06172c09381390eca1ed440588ff079a04a40428011061504e636189191009049e45e8f5d111e2e6c367812907a623fa090c2d505ea046c0958131010a0c2c0088d6b1736082c11a85371b7621e453882a1160d021e06885d3205e3d7436788ff0eca202c3da407596ea299a026c48f009a021c4ad8075066613da043c0cd033501d620a804d0ca20334247801d0336256c27b812700ea284447a817302ea067c0438cc480eb0074247804d019a1054090819b12b613dc093835511b6180c2fe865107321664647884d10361fac3f6881f00ea0d8c6628a7f033e068c2348173025210ac47688f105560a9401a82d50166267c11885770bc501d6328884d0eea0b7c066816d082a123c2e4811b02aa04e42348c85075a05340b988f1133e178c44b898512aa) (ReplayFast.packedGroup 6 0x74687806301a6123c2e4811b073e048421a8473029a427c5788a4d024e191c6d988db1e1e040c658811280bf007424780051a1e018c02f8435086e214c4288abb0c5637d4714405f80be001409c808f155104e60e681d907be2bc2047c0630936126426d83a9000a04e400e8d0f091e053406983851b0609ac49b89bf16ee229c20a848f10f61a0c65687b915e206042398a4d0c8e39ac04786a102c20cc20c0d15d19c6214a0b0c08d174505360978cac8273046c2fe8603102a2044209875715b104be3dc80fa80c325cc03041298f3219e461441278802204c40a87570c29044e43d811307e1048643c88530c56456c6ea8850822f120c5fc41139ee60a64010c007044a0082059c225000e4372031c0630922123c0028a951552007468785c9023602ca07dd0970ad21e643368c28816721e443d803117d62d6c35487c5109d00160028af6811f191c0b94063891e00140318af7152a2aec236839918d6456c4288ded1f19018e417883b158500160268005009602ca008c5ad06f2023a002c0b3000a03ec41d8abb1d5624dc67584e701a600446c7900d15b2341c533400581660044002848f01f6206c227883b15763aac4508a0b108e1dd41c38dbf0b92013e41b88390ad229346c7900d0b52018c049886f009d04364fa891903bd03ee059844f0022001424780f3a01a034643c87b9212e15a42d487bb15ea14d443d86910b92046c7928a6701262b6401f872f0e8a1e543f083551d1608e4062c36b14fd02f605d8e75031502ce0028a9480bb1cec6d8401180ba0014008804b152901e64438af080c31c6c38b853d0a59016654590ed1555012e8768af080232aec41d8011103e20842478879212e1ee455486cd091e126424d806117b100462478abb1076046c43c87bb0a6a00442fe860315b2012c7924011957620ec03c84e701662aa424788790f7614d43dc887b0d22425c00284db0236172402c801108263c945de8092802316d4008836d0ea628243ba884b0ca22a542b48a4d01a60e142c881f516e2360a03cc0b300f2126455440b3800a029e2278a948097012c02c407980f2126c5544079800a136c08d8079082617245de8d7101272a54041c93114cd01e62478abb1076001400e8079108e1dd443d869100b20db43a98a0880f3123c0088cc500c3020c02c4011942224e41358a94800b01340088005091e172408d8abb0922018444384e500f200c4555407990721ff403a829d15522ed41fc8b5b17d6040c67683e90e52183c13a8079019a2e9456c40638b5219bc03140878e5a39ec11e905513a10186043804300c1021e5ba8011091e01840028839176a040c6768beb0bfa044c03ccbeb0ffa0fe45da88371072046c5de8a4d0ad216a433780630d221abc73a8115031a0f140018007090209ba031c87d0d7a1ef458b4061800a017e55d805d89222aa202cc87b10f21a4401640118022013600e8af88023001455d8491091e046c43d887915520e5c5da83f916b606ec1f4871d1cea04547b98f23000e0042021c11b0b9200c65ad8b4317d5005e12e8f2280230b0c14c4005803a00140c0801d15f2139c27088870732123c2e48011002e11a443d88790062001c6dd8433029a2934066865102e623c446e8af1023601d40248d0715b100c61cc801b086636ec1138021900a18bc2e3401b8c622f6a00bc399085a10ac43d88790c6206dc1a6876f02d2001c17880b7017a34d41e388050f762d2a008c399091e11ac7b780111c2a004c0044011873211ac2e48014800b0e64247801d000a10d422a8453002220ec41e883f1512295c2b4821f00e6004c00480e302be0a8c0c481ad0236005c1e58116802703cc8d34011800a114c22a84350732123c00e842d085600445448a571c2a0bac89a8f6f02ba0024009856880230e642478005086a10b422984550b92046c0088a3f0036290c0868e0504c602dc07d401b800a004422a843508a628fc1cc848f085a006c05b8d35017a10ac1758d93100a2d2c3dd8ed480370e642478435085a006c0b486312239006e0db911c80271e741494011891e001421a80111c2a3dbc760911f1b2500461cc848f000a10d42158453002229d4009821b1cad004e7b7800901e63812008c399091e001421a842d02ba0534215801108a6115426f801d0932126c00981550416089c0408083117a40bc300839900f220142dc8d73133626944c488ab03ae223a009c399086a10ac1a68878802300142298455086a0e64247801d002220ec00d8b011512295c58b821f05ce10a40bb815f223e0f1a008c00508aa2934002848f0022046c2298399086a10b40bc817702ba3dbc89a842b09b629fc70a82eb05ce2c5c0048569040e233413180990062280a008c48f000a114c22a8012800b00742478005037e07340ec80110026006e010883b107a20fc5808a8914ae15a410f866f00e61bcc0c780b71d81004e1cc8021085629fc70a82eb149a2bc489a8f6f0ad2002433780731c81004600281cd003a004c2478011002f0e6441d8ab314ae0fe41f4846b1c76395c31083c280230bd41cc848f058a10b4215801715520fe41f4801110f1004e00d800509c607640ea81c5039a123c00e84990025005641d91351ede21e421585c71b76089c40240139182228c46288bd13661a2c0c08399058a10b4215814d05aa)) (q (ReplayFast.packedGroup 6 0x307c57b8d0f1962416c43b83450d2a134c31390f2801b01642e484db02360b3c0238af5001a104c40a8d3b0c29003608d80590b921d4c40886150a6e0054554909d15e2191c00680cd039a00140498a94801b427400281cd019a2a546d9826b070a17444ad893d126e360c1ec810909da229c5bb8283050a022c0ba800d1d49011e02c909d003a005406681cd000a02e43a88d3b1022011c0258af51552007468790fd000a01d453f881715e5012e7cd8793077203ec38389a50aa2258c0254047a13a03340e6800500c6011c555406395e2018c57b40b980b242742e4811b0c2a02e440840479562221c0234093870a36cc6c180c712b624f4276808b0385016602c86030e0901660938059002a17248068d8f01262a5456c8a670e8a3cc409688da824f01645f5860f01722d6a091cb4d1e4502e63a28015019a0734002807515b22bcc798803f0a16236c0ee8b310bca18dc32888e715ed016602c801509b6048c6c780b9039a001416780cd15522a5456c8af5025e40ea05cc4db0246363c2ee8abb017201d202cc11b09b6049c02c801502462bdc06681cd000a19441678aa9152a2b6457a83851b0636cc49e8112824f005426d81231b1e2bdc3288075019a00145548af515b23cc446c88db16a22cc46068cda817300145548af515b20e34798893b19b5011e32884f1008e02e44ad40fb9d1a1e4c38386371a19012e5c284ec808f1b942784015809600540a680fb008e293c73980050c020f2c069801d1a1e403451e8827147e300c3cd88df109e291431b8eab070e36cc6d3892f11b61fb42dd894715823c3a023c015003a343c0a6816101f6012c42085c902362aec0938279213a034c002804703b229fc4138a66808f3aac49b8b7719d624bc4a380d3000a2a045348ecb104e0714023416188e633f2010c4c9004103ee07d814d009600542e4900d1b1e28f45248bef1db62944597879f0e8a096a023c387008e106c20e82d7118223a44d68e270cae369a07dc01501f60532023c82b105a011a07dc67118521e2c094856901f6304c34781f516b90536526801d002a343c26d8161030219e40a6418189b6001400a801d1a1e012c0b080d310a62f8c2438abb02e23aac49789371142251c6758b7712ba42747468af103b23ddc7878ab709da022c0028aa914fe2bcc084810706b2334432182cc82c319c461483e102521e2c0b0856903ca1a3c84b884306a6134a0b8c385070e2a820b0c671185204a43c585690d1e2e9c421404b80962a520a6c6650ad21ee478290d710f1012e0258a4c8273343c028d05f0df5012e00a801d1a1e012a027c1af09a5012e2428ad4802b2bdc00a8051009e012c06440d18d2621ea064c005152e07644438b6909e2206c4118961157626fc2648419206d013e028801507960b246c7900d024a013c54a80d30b922b6457a8a4d0126299c301872f0e8a00fc096895b11b6034476581c509d60322096cb1b1ece09cc28387228193034c46d890f025a0aec15c822b047209f453f912b1b22141c06440d195b200fc30180d3000a17242768e8f1b06209c1aa822b070e29fc6da856c809f403454a80d31b1e00142e4809314ce440c53f879702720dac268804f01a104e62e48d8f201a024c3a28a0904f6304c3fc80d0824b1cec64b4051802a014404284db02470b2482087530f7601742178fe916421fe41488c7d20b6134a028c4db0236014404280598c1e204440a875708250146002812300b2355c0318adb152e0cdc57e80d3070a17441358109020e24bc49b8b5112522ddc08983b11b060a0c14281d5168214340284063910e018a091c005059e04e40e281d515521a6c54a80d3070a17441358123024a24bc49b8ad915ea2d444948b7703860ec4286828500a3179432680510a961c342a24139859e00145548a9501a60e14135892f126e2b6457a8b5119d6180c84c81310076070a097c385125e360c5a88113807600dc0e14015802a2bda086cb7514dd010e0af85c5057d005603a8015149a010c5f5860f15b200fc5ad87290bfa0fe414e811b1b822ef457a8af3020229fc1ae8e7b1cfa2742080c3f90902395c702817104a202b60808298802b293400a808480c71804031408595524274578888700c5005603a829d000a172408d82c90092410456c8aa915ea00fc13f872f002a208c1c68d2f19b60d541ae893d128229fc4a489c9114a120420d8cd305aa08ac2b68323015a2bca00acabb042620ec1cc80f314fe00541ae8087099631f45798b170b6a02143a2868f10ea1f5c3c481ca81e70e6410f80130012038c3658b3309962c5a047c4c907d102365b68846810b021432f8b5c80c7001400e8062810b21dc3dc85690cde3b7a031c1d90c8a2da427887ef0fc620844ac895b12c22d441c889bf07b626cc81b81090d19017e1c38da6800b0014026402190f632b40108121017606ec23889f5022a001c6dd402190f632b41cf873d143e0484200802108e2044c6dd871f021900162478005195a017c0ec812f15e1017e031808f15763aac49a8925126e26fc6758387092a124c21b805f0796007424780051a1e21ec34185c9023603cc34d86011eee3c3c04686370c8e190c61487750f3629fc0938e8d010a299c6e5835d0619023618f86a1011a44aa079cabb086e007468783a901e62bc2047c05f000a) (q (ReplayFast.packedGroup 6 0x6b408a405d8202170c3ff8b751d760e5c1fc8bd500ba081c0d68c0e80bb01f402e829882032dd41cb83f90201044e41b8fce821b0e5c5f6856907ca20dc402876d10fd040607b83c3078a12040c3908704dd03ee5f6814707d903ce1cb818b032633b424083b907d60fb4609821904de0af416080a481c714c41cb8b7507f204940808d40819b086410e83e88193090415d40c793d61eca01dc007044e006c2194037800a00dc01d80c714ca20bc42c879b18522c9c88486730ad21ee478290d71959031e01b803b002621643a9879b06e630dc61491090fb2160c4454091965a18aa03cc5e90c1500ee01d8a6680870e64234826522f6010c03380e71b5a2ebc47d404382a645ea01dd00d15520c5401b804300762aec17a8af700f20dc424880908077031c009904b0c0e18242fe8aa9062a0a3c73984db148e0e1459c8d831142293457b8af115b200ec4ae8a0b110e069449584f6818f00dc009904b043e25c4303846f09b6046c0638071019209641b98fdf13324502064c6632215031e237821f018e002433a83a70501031e237821f12e200241d38533050102be12b8f2281230e1c411844f09e225644ad894716362d9420d841d16e632a46be8847041e1d7c055861d019e092a042c887092236845b386d080c70e5c1fc800717aa08641128f230bd63e72030c39707f236b4791826f0006217c5ea403794ce403401b40519afa2de45b9403794ce01440318a4d14fe2dd455480130ea620443048085102217f422881cd152a2bcc56c8001070a032c0578247125e24dc6c18b5113a633ac01b803b025601845fa80c902260d543ba8df315e90186084848f09320f446568cb11ad623143d48af50d920182042c74d1022222442c8793010a44248a9405195ee29fc02880c715522dd40488a94818f018c52640a790222bc43038ae4812311440658b391142257405380910da1018e533900d00c502e64c288212039018e53f800500c620bc05c8859108205b426d80cd018e2a9c52e897d15162f144278abb0eea02145568247195224d459d9007154a14c44f78aaf19621eec82d84d3069e3fa2066c43508960a2c54940c780c6004c33b8bc5157602140638a67092220bc33b884f0eea401c064c53115e62b6412380af125e24d45a88b3b076227bc13a873f15e9031e002882f152a02e637d8677023e2992057c2470f1d02164178e8080c72aa453f8063015e314c57b81d9110e02e4278895b1636031c0428a95070a2e3c5794085910e0764278895916a2256c58d9007152a109c3b48d6d0212155c11980a7050a0d8404240c7910e0764278895916a2256c58d80051526109c6b680a7021208cc1b08359010902e654a8091014d02be0578b7514b102be0868005015e0764443845309e2256c5b280b9018e2aec41180c9108e1dfc5ba8a6a8193299c07b84090e9a097c29290d11c860f12063d08b14cd02e65ba8a64815f123c2488abb1076422c235839914ca10ac5cc821b02a9029e443845303b2414c4ad8b1b16ca35b459c90570466091406188931136407441081d1165219245dd409189361264229836112562de40484093848e27ba048cd6d046602166b682452009018e00284db023601445328a691ab601d4209405985ee106a028caf100874144009c00515c900361249064800b0074002800d00262a7c2258a8909b6367468789e680270074002800d00262b1421e8b0d1a1e10ec52b843500a1004e002801d0026295c00684511512115463b90fe8027007400684350272001400e8399001a10d42e484db02362c342298a89043e004c00480e31d52057c0218e0505ca01643fd823b017d01660af8f6f238e10c2025cb6f00d60202024c45108962902018c455087a2912002c00d086a00740028d0f0062012c024844d08961312025c031003a0014687800d086a0162024c031003a0014687800d086a012c018801d000a343c006843510a645742e4811b073204842658085009219f42b386290c5a018c4684085801a10d400e80051a1e00c4428885322ba172408d80850cfa185431388110f8a21da042c5dd0009018e218822718060bc202ccc030c45012e5208451012100c600283950019001657b8005014e0032002caf700c6172408d803100c601640028751001a10f455d845308aa29fc526800d086a0e64009821f10760024754815f1ede133463e843106d616cc18b87e0800b427408d800d087a2aec1cc85c90c2a2044394807515e22aa456c88870c8a07640068435000a00fc025850b01820f1c1158df71a5a236c487897706c60d6c4c38cd30551018e57b800d086a1154229843d157629340798a7e80b32bdc579891d0019012e32281d9000a0e4c68388d911b62d445988f1b0bca14347e1400d801a0132023c62f0d3100560408c7d214d003602c8af10236172402c800d0062403484e83cb002a03340e68005003a191c023804b1b660c7c4ad88db09da02bc098808b15ee343c0108abb1d5624dc53388a706b60704895404b80b2003408d85c900622a52023d0ed0191003602c801d002a05b42e484db02360034023808515ee343c39d8bd10f7638ac658905b0c2a21dc209869506da189c63187d910a631f4831404780b2003400e8015019a073400285c909b6046c5e887bb16ea1854820854f1bc20d54276895b15e2) (ReplayFast.packedGroup 6 0xa6e14d853086072f1c746874520f500360068784854f0a9c15042d388c60b4a146c24108b60a32155c5a505550c0607c88e085ff118c1b4832085bf2dfc49a88a5125e2d4412086c505fa1cb416f8ae685fb1b14120872f0a162b9a068c83901a101761c38443104600046be8051126628145a88947176e017217dd1471326093a17cc28907d1098623b8d4c811f0e7c047421b921e272473d41c388862c8a096c40b05610116130874d008a14c40e1812d0505075e203881b10462aec2308a8f0972075c27e887904360c3c6dd42f78ca244e2145c48505150bc63ba822b10a21ff469f402b88f234fc643802b080e3502171c2e305df079c65740d198ba034404042e988fa1e6c7268c0110a10b961c38441075d028e43c88770fb2028c0de8c7d068a304c26942e385c213f425d87ca85c30fec25e42df8a2a010216ecc5d10f50b66309851e85af11041da41a398d644b459b408b88b61892020c27f070a00041ee8def0346335471083330116010216ac27f0d8a0e1400080d3082e35948898ddd021224bc49a852d13a622944b990691c4200e446242d3847606b40f38d5c85730adc17e82b8859f001c174821f1299069e22281a6859b115c8c142cb8f7a130443e42c58ca2036422d82c5076a24dc4508b7714160b266b7884a858b1fbc3fa8d5e84971c2412540f58e1203d204dc709013505860b08af48387070c57a40fb8e1203ea056c709015906560ca8af483b7076c57a42c38c362bd208ec70902390986384826085831c2472542bfa39a2bd215ece3515e90ac67158af4855f1c248d142ad98c62bd2155c54d15e90aa66e08af4854f0f8c57a42a5a2be2bd2151ce5915e90a8681a8af4853f10bc57a429b9f7a2bd214cccb115e90a5e82d8af4852b1c241eb429397ce2bd2148c29115e90a263848298850f1c2414d42858e4e2bd2141c72115e90a063dd8af484f71c245a542798e121b7a13ac6d315e909be384853484c71cd457a425f8e762bd212ecbbf15e9096601f8e16849f20ec43c887b049e36ec2158429074e006a127c007074a006c216424b86a61f0a122c45b0ca236ca05bc193016e063a121c47d21ed05fe8478b3882bb191461040ff892a124c7c38d7c801b00344c240b781fa05dc05b815d02fe03fc6ae802b1c1e14020bbc177022508ee28284ff06ea305a119c83508ce214a118c38708860eba112c47f044a31a475e42098cee08220e8c465045a07cc7058c1703a108b627f82170a09056e22c815a844b1e64875421786fe305a10ac40f1815084e3a98c608423382c08982e702f20c9a107c3870841083633b87931a2907e6302803f051907c6809824e83c310445de41dd8d361a5206ac36501aa228a0ebc39913b905465a88cef1146224c0a8898883ab36341e441d186de13f20a0c6c904ee0b6c463410f8276205207ac3f7072e001c087814107d501c603880f4831f11bc089818e839b20dc2b441cb8ffa03ac2028f428393221c322874e838b073c146413f818604fa0e1c6d319f506de3188d4a831b063473d41ad8a0a13f40fc8c16834f20a420e8c9d029e054451541a59bde32d46be41459aa22b9200fc01f0289066e25f8b3518c2400c70f81e71ffa1f2a0cac73b0f760a5a0c6c77f21e9062e23e8c0280bb017400c84a719223fcc64e88670152083471c4189906e432c43c418782e20eba0c2c1851bf222320c2ca9d089229020c1c03715f106061ae8181000a047c49a8b3b114a24bc4e9843f048e0e1c00086c50e5a275c37787791dc60ad42bb827d0a2e259c4b2896d0f6614b438a4181807e090a0bdc55f0ed61fcc5cf416b8d8a142c398855d19a505863dd90e082b722044d341558e5e1a220a9c42d062210ca00acc7d002a21ec0db842c8137026c03e85b3214105366b389351676229439882410d8a444c669853b0ddd051e60c83b482730e6c62241318dae2e22097c40b16bd04b63e482d2824f1c241cc840b17f60f041e1802b22da0e6420583c117f6072441d8431129a159c31988050dea2d2a092c5b30fbd04863bf88d6823f0e1c123843f075d044e2378e0b05ce453a086c39707ea320207dc9f50692287a079c601232902b61fc8397015a39da066c01d15de001451d405d8952106c19d8866805f0a7401b40278922277a00bc0f7072e005c1fc83c5005e17e42fd85c3004e08643068bd4804f03dc00b802f0bf6182429880f7072e0fe41e28017005e17e42e1909321920f0c240826f004e17042fd846b1ab6183402e818b017630c40b5402f872e0fe407b83c5002e00bc12a86f90112170c086402f81ee0e5c1fc83c5005e0f0c240846b002e044c16385290ac616040798b7502f609bc07d8007019a06b408a84cf03c1044e07b839707f20f1401783c309022fcc137851b072e0fe407b83c5000e033410c811f09a2304c1f685e918e20452086c5f9157232ac40240e3850e2b4c53c84471569018683a90571505005e00b85e717d5005e3a484810cea198c1cb80f70242005c0018007021a0f1413780e30bda2e442944017872e15a441b8113100a1b7400480171e4600bc2fb860d00c1048633a8663072e2ae42b4410d8e92060c33a86630cd603dc0ad86950219047e82e84a281c703dc2e185f9023e03dc702839701ee3c8c001818317da043c071411f81ee170c30485f68203))))) (q (q (q (ReplayFast.packedGroup 6 0x2d40a541e789060f84429836d1cb9003e13f86390482276449c8945122e003c6b34041880a11e40f3913c801f003c02041e78f96079c165842b18d5048e08b90a905960d2413440ad8f4a11f41bb87711c99018e1fc83971aaa018c14480ad02462f521a8cb5b195a21ec5da87c5037610ac427408f811e438423d835104420a220cbc3c10786065c05643ed890629fa08fcb3d023d0bfe443815c85cf0e1c23542659bd229fa0f9c26514fd05f61aa835d0fc205e63cb8a7e81bb115432586d1110e03720bbc0cd003a1d345ac82630f263a347e380a309121ee4588415f8ce630a2089c21f02fa07cc705811302ee0b9c0af817905fe02244e285f90ff60fb2231c37708c6140215ec2bd052512f68038ae288472c1c00e8ace8463123c25384fd08c62aea02ec23100ba18ec4508a0b125e251c5a883851102207425384431afa070c64886490845094e1298a7e85bb20e419982dc8977001451a44b78712323c31d8649165112c629b842f0c120f560098a32857f034c27981071e7902763ef858507162ff403e809d050f316c14342b9806e288a02cc27f0e5e00fc4048829071a129c49683d5127a25041158949114a36440aa8a7f0572016212ec1e104ba100c15f43d987b23baa1f7c88703b2208c7788a0710921a0c508887b12c6123c5c1427d86b609f41f78eb086d30ddc53f42a986660da4154880c8437086c79a44af807e05aa255c1f50ad112a62318a7e894701ec0f381bb003d0fde3e981ac810f0d7404342ed8f1a0fda06ec95912b62d445b280dc8023004453f42dd85da0b72090c881103a17fc322823d02410ade2de85bb165107d63dc82b71e0907960f281f4874b298c4eb8adc83db089456541c790ee21e426181dc8213071c25781088353045c1ba8371066e07b2084c109074a1a1c0d444a190ee0ade43c8019837a0772007c00f00320ada24fc1f70a090ee67698ee683d713fc27e81eb195d0e862bb85710a950de61d08bcc85830b2c08b837884d321bc19b8dc884ab132416040e381ee08ac12a82691f1634dc004810313c2038a10ec0f70772353477d821d0112271214dc2b104be0a6c15342f188f243a44d08b3b08660bc4691402b872e00aa24ece5b1021125e70f90031025049e21a812701c5124e20782b0890b3a6428f447ba19e1cf21e7c4bf18360f3c43e44719b7a096a076c72b01d911ae21f8247028d00363bb877d00190d9e1b3850288bf180c17b44518efe221c7f1444d889a112c2278a4914f62b8433b8e3e879b0c541e642d7870e0b5a219c6c50e563802217c61315b110ae31381dc83f7347c52a41e983f607a4040433f85ea12220f6c33f0101037e41d846f01be3dbc63e84cb099a07b438740c983fa140a01ec03d06c60322214c3771fd60c841a584fc884f396c5868d0f061a14dc37084271186204205cc17b0eee2c6c4e48b65075e419c7e880b8884f396c1868c2f06e20dcc2e088e2884308f473d8d27046905f60be8112883f116407944198456090411e8a9f151211d454744179cb6033219dc33b1bad1006186884e87f7009c4fd8ca887ef1ee4782833706d507d60fa808087eb199437d42bd8e263a6415e43f38922009c5a98cf287df2d1c0aa43ed982e10aa0f1c1e3096e14021f4c46105f50f9e23b90de87cb12547bd43e383d607fc6ae8c5d09f90f862418bc086570cac191809518990f7e3a28ba886d70dac3ee411783d607fc040409b9a1e045a011c33b0aaa156404d802287bb2c6c67043db88ca07dc28043d987de0e8414443d788f63fda1d9c3b31bdd0f5613f838d046a2f741ec43d383f2292a1e8d0031c3d0f3e41c81dc86df0ccc2b4420f90462dea0cfc1f706de0de2055c019045e1d0c3af820f0836067c0558e108477118c11d84fd03fe305a1e6c36d0ad10ef623b81f707e50ee623b8e3a876b20bc65e42d98616351a15fc2d9057d0eb637f87010a0e08ac70685e4852b11f47e34263906220cc2b483ad0f2620bc3fc829504ba098c37f85870b02215c27d87e08433086414443b397ba08d21d6cd0f003a2b2a171cff315750b8617182e0816f02dc7a8806b182d03ae56580eb0757001451942ed867e07fc1be42019d32361a0b3ce5b178d03c641c85c106d20dd428785f5055218d4003839b01e203dc1dd81ab02ce080404082ed13b90b56198832706e50aa61ba80a106e50a86152825f055214c415042598e5a0b52031c60d00c508d63978258828308d40a040ed88b203b21d2c80912110bee25c82fa85c70fec171439588a645e21c9c66313f1061620a818484071a6c10142078d36081a1c8c69b0cfd0e3e34d867c87171a6c2db42058d3608121c1c69b0d2d0df635f8af086f31af457843758d762bc21b9c6b915e10dc63608af083f707ec57841ff83fe2bc20f2c1e515e107a60f48af083d707ac578436f8cbe2bc21b6c65d15e10da632d8af086cf1ad457841fd83fa2bc21b2c6af15e10d863568af086bf1acc57843598d6e2bc21a7c5b515e10d263588af0867f16c4578433b8b5e2bc219cc6ab15e10cde3488af086671a3c57843318b522bc2193c66715e10c5e3378af0862b19b457843118cd62bc20fac1f515e10c3e3548af0861b19a4578430b8c222bc20fbc1f715e10c266f191471c150c1e3fc8291052e0202161c2c315e10c165bf8e830c71) (ReplayFast.packedGroup 6 0xa4519802f00e6198c33a84aa805300641cd839d025e002426a80f9072e0e643fe804309b600544e28029005a36ac165803100e2135c02781b710f500b600c83970732010c00a843505ae053a00cc0190162026c021812f005a2dd4025805700de01ce018801480df0b5c07b818880af170c3fd812f07f22fac5ea85eb1ee608641e2403180de00c457b404b8ff60d2418082cf231900b608e812f0032026c0218015100a20ec025843505ae00b407c80e70776002440a881320ba17bc2f880570ea601be06e8aba80af0eec40983bf01820b5c21a8e770442015c18d87d50b25015e40a85fd002a0c9402b806f18260fac0818a4d15ee074c325817511e223740958a32805b005404d801900960b5c21a88051076010c0a780af002a136c097804b05ae081400c8805106e047405883f91e462fac26a825106320c74304800900aa430c2b4802d0b0616042fc402d86d60294016404b8032201441d8abb106e047409780b10136010c26d8015018a38142b48af7087a053c33a8073032606440d5820700fa027c02540c590762aec0978043002a03e407380f7001209441268e570572293421d80c4823b0064058801506ee04720c4c13906960f1a08ec1cd0ad21d9c25040b190722eba04dc3ed05490066021801d016200641f0809b08f6047200cc0b10ffe010c00a801905ae06247918b5b03e609ec2b285670722154a0c4c043002a006416b8349086a053e55d812f16ea037615c8a4d018b031406e888715ed0376526917f155103164ac895b16a22d940138ab11efe27fa00cc0b10ffe1fe40218015099a0f1c13d856703121db400c887681631fe46d6814f07760a94097840905720fe411386d704a203dc07380f90ffe010c00a8aa9149a02c42fe80c5223a037457b40c58d06006c21881e7157502c6803881105ea21e443b81bd0856031405885f285eb1f343e28322854b0f8463586610995053e6d6822704a203dc060801509d620544098c43086a0d242fe8abb029e1a0c0f3caf710461c44526414f8ff2005489d8877091e1f343e2832500ae293457b81d30c9631043684043854a0a6a00ac14f1cb60d0400a83ed15ee0cd40a785490792005421a82d706922aec56581670085053e1e480f195960b641ea4015866a216400a8d0f03cd005600a8af6818f0ccc0784015868e0cd41a28ae505ea396c224834d002a2aec0188bc70087208c42c8e5b10221ca420583f90086431c03a8a331552293456c8af304fe0e342488027007e2194362893d1a5e276438b894906c60d6c20d841d0ec6053c06340439cb631b200ac34d068e0cd41a28ae51cb62044224840b07f220ec0218c6d10760e6439490c700ea00545198aa915b22bcc13f834f10ca1b1417689d90e2e1ea443b826506dd0d361a282c315c90d2e26a918c868f0f24565434587920f8c48d844885970d1443c8347069a0b2a1a2c34b068a0b2a224c815061615241e4840595ca28cc1f1c00515950f3625d8ace87930cd420382b707c6130219ac335102a0cd4409844915ee122412183cd08090f0e1e483c309aa3ba2224c72915f2207472d8ae51d3217f424482b708fa0cd41b4848d03d608ec24f811706b22aec1a987dd0eea2b64526850b0ca2112479c4489866a13dc565447d866a13dc5658af3066a07cc244846f90021382121c8310485101623e8cbd080a11bc63344f78a92205418580cc866b01342038aca85eb396c16b82f5062203dc19a88030b8617ec04483c685eb0c4407b8e5b0be90a5614a8a7e80e301c453f4149829229fa0f3c1e714fd02b60568a7e80c70bd4031417785ea05da089c11314fd118e2318a7e846308c453f44f5a2de29fa071c2f501c5049e17a812687c70f8c53f436b86d629fa1f0c3e114fd037e06f8a7e85db0bb453f409b813629fa11dc23b14fd0f5e1eb8a7e87bf0f7c53f43e985ea0fa2214c42914fd0cae1958a7e816f02dc53f42d385a629fa17dc2f505f513b671b8a7e86030c0453f42cf859e29fa0a9c15314fd00ae17a802a85d30ba453f44eb9c8a29fa121c24314fd08461088a7e849f0bd4127418f831e29fa098c13114fd13a617a8b4c80c30bd40304139827229fa0c5c18b14fd02be0578a7e8097012c53f44e79bf629fa021c04314fd139671f8a7e816302c453f44e38f4229fa270cb8914fd137e4678a7e843f087c53f44d789ae29fa266cd3514fd132e72e8a7e866b0cd453f416585ea0592263d04514fd13167a88a7e89833c4453f448d9e8a29fa245cf4d14fd12266ac8a7e890f2e5c53f44839c9a29fa240cde514fd11f667f8a7e88f7311c53f4475986e29fa035c06b14fd0c6e18d8a7e85d70bac53f446f8f2229fa235c2f50f4d11a62438a7e864b0c9453f407380e629fa037c06f14fd10163d28a7e84db0bd41364323864629fa1edc2f509150dde3ce8a7e86db1e6c53f434988d229fa128c25114fd0c7618e8a7e84cf099c53f4319863229fa12bc25714fd0c862378a7e85af120453f42b788ea29fa124c2f50919072624783da801b1b1428585ff0c8a113c1c2831f1fc63c5c57381c9001908de41186510bca26944cf893914160b5c11b86e317fd08de4cf8a0b133608dc124800110460e1c5ff8b9d0eee1df415b42cb864229fa134caf7029739ec579407180e20cd47548008829335747a740b58292)) (q (ReplayFast.packedGroup 6 0x401c5728751042a0a7402082810f5200a4057809700ea123c62e84f900962bcc6f78f9b127a28e458d8044815f351455440a19a7600c204fc7511d3206a416e833a812f21ec018900715ca1d4410a804105021ee43d490a9005234ec2038a9500ea2bcc5e385fd1d3228cc04b84351f36140470581b1040602840c287e115760bec0bc409781a60e14728893711422ddc50580970fc21dd43c98af70c8a0b2204bc5b30b4a03442b440758e5a01c4007404581a609ac6b28435045608e41ef404190f231742618caf00621d44092403195b200a60148a95006220e404b8877066601d40208044812f00a454a840710261f1406e407580ea00a454a8407006220e485480d106fe0f9c7c18af3002a0fa455d82b11c4a14dc6aa80970cc20ed203ac02900df01d454a403180522a5420388130e5238942fe8f83002a02bc40d882f013e00c42a4812315ca44f421a847715e6293417b8af6806301bc0148a95002a0fa455d80af105e2bdc22387fd080e38941588f830a6e3554130807500622bca037c0af105e2bdc0148a95002a0fa455d840705623e0c5ba85371aa22b940378af2813f00a454a84071c4a02bc40987d30fa21f1400a8f83105e20dc2358dfd01ce2bcc1f3809e81cf0b0443983650a0502be0148a95002a101c40987291c4a3e0c85480e70f8a1f4c43b8af307ce071c1858549022e0c3c572913d197a02ba073c0dd10f2130c62e8caf0fba071c1a740dd80522a5465f840710261f340228029152a101c1f38f8315e632fc00a88130e52027c2a4812315ca44f4057ca33086a2bdc52681d708bd027e0148a95002a0fa455d8407056201d404bc01515ee111c018404580522a542038f8315e600541f48abb05622dd429b8d5105b22b940378af68063005457b8a4d03ae192c0c640298a6e0004022809f081a0374579874501ce02bc39780310f2a16143f087a90f7a16b42c08c5d01021bfc38386c3227608ac0d88501005210d41c28bad1d060eba018c0eb0f7240fc07587b90ad21ef43dc8537013e103406e804515e602bc0738745081e136c068807b01ee1f84050834f012e03bc43d862b185203d40a48481149a2aec07c82e5045604c401840f9926e33ac7e28a3281df103427c8fc701dd03de0738537013e103406e804515e602bc5e3840f09b61dd43c981790f8e08e407a887b0bfa2bdc0258e5b033e2b941628a4c81eb21641998af7004a11647a9803f146503ae04f840d01ba01145798745178e1f7c3ec87930f1203ac1b0903f10f203be0258af681d740fc43b40e7813e03862068a6681bb027c206840f07fa14dc1b484fb05f602bc5338abb087e0d5411c872f030e24d445282bb056a00fc13f8a28815f14c40ca409f8f7e011604f80af008a066c5544045946602bc04f8085053a046c5f78ae50a92011455440af8a6e14c4042829d032a0904370814d01ba28cc11a80cb015e24c206ec0850a6e14c414e8195013e053406085d5020609046a88ae502d6031606c803318de293204fc40f1466021429b8531053a065404f814d04822fbc11a80cb15ca02be4878a4d1636227c184832916fd027e1fe8aa881370a1c16840859716299a039c0d9046d01c6120825880df0abc71285fd002a075c3228447031a44e4531404f8f5a2dfc579404b90b2136c01283cb091e12e462e8abb0096110c53381991bde24f458d8dc7030e08ac5798c5d177a13e41ef404b832a0ab4298402d8ace00b2003c007211a00c61798324804b2b2c55483fd00622be401280450f7a31843e583d0808b351425f83fd0a6200940ca87bd008a012c0808496809712fc1ec4045800e0e8c17c40319596084c554402d906e07d2014ce2d1551009625f9001079d006657b881d15f1005601680150062101c087848b00610056025802d0062101c15b84eb008a3b0c00c8ae501820054510802500120e74014822b009e28bc68e89a1167610cc158404f9a7a00c2012c02d0062101c15b84eb09aa0094664842880970114018840710ba00c42038815005a04ec24540458062006400a811b080e2d5a018cacb00322b94002802d01d628cc0168015081603bc0708d47008a204c12f8bbd15ee221c526842f0012006457280150c8a0e6c128803115763c2450590cd15e5011601680e101de102c621800880872a8c5538005145100c61cc8349078100b601682b70272101c1e1402d809e102c02183ed009e102c565803100de2c1400c8ae9008a0a740168aad1e461354128804a80df013c20581f308de0f1202bc3cd15d1013e565801907a901160188acb008a001402b804f1465015e0f9825714d5013e2058031078a20045a484e114d501160188acb003a00645778ae914ca07cc0178409021a2f943a683c51462184c40080451c6500c600c8ae5159600c403a83ab0816013c021c1390085013e1d5840b009e31e400a88871082015c1a48f7f1d4234ec552404f8756015c55883ed009d015e79184d504a20a74205804b856203d40044031959601d4018813900960eaa027c1390097102c021cbfb09da0022018c3ed15ee00b61a48abb05ae001400a8645110e021484a812d1441006601684d504a2006420382b717560022016c02d0032101c15b8bab03a9006600c8aca805b00641cd8acb00530adc69f4019809a026c00c812f07320e5c3fe8043002a) (q (ReplayFast.packedGroup 6 0x1cbc0718af2804300a45658011000a011401782b915ee221c54a8413089e2ef4409872915b22bcc1898241155202e4487823480270014022801100522b2c519802f05360ae45268af708aa221c0098015152a015446d8fc515b1004e56c839512ba24441ae815504fe2aa2002ca3300522b2c0098abb1f2e001442c8303008a010488487750b82159c010846d152a10d4273882f00220764017829b1b9600dc02184c9073e077c01d887a808729340fc8aa5070a0e92020c01315763e5c00280411c5201a2020c82f03ea0042010c01315763e5c002882f0345001603a80290082015c565804500421cac0098abb09ce0044002806316ea2b941fc82b90a1618fc02140058052010402b8acb008a00840098abb09ce00445a48065152a01241238005057101963a5911909d23d92031ca950092091c00280371465001651981d9000a0f4a020c0291596011401080131576139c00888590e8a03a47cd8a95086a11cc519818303b2001411c83d2802700a45658a3300260194806882f008a004442c83030536010400a8beb06a2133c031404180ca40340148acb14660ae454a8011005a01a40148acb053621641818045008101a642c910902be15a2020c437070e1dd41b683a50e5e00fc0204065882a20bc022801100522b2c42c8065060600b42988069152a01b4140825f05320a5c14d82850522134a036c43700da12440278037145e28d459b8c290eea0db408f809280db10dc42c8aa514522ab459b81d9006e09040c084e503f22932034c85900ca0114008802915962dd400a82a105160ae452681d312ae2aa2032c01100522b2c0218491071a01d40348b75002a2b9421c800505723afc032406980ea00a456580430922105454a843700d228c40178037082606640364075808a00446aa834080d300a454a80431596011401080690572104c17e806d977a015a034c02900862b2c0228021105e00443a9806906da448c23a8c2908d2160c1c78091071501a60bb8057048e1cac28586c515cd01968608b5480ab032c7af404598da00a42588aca801f1cb40074011809601545e3801115e5010611c835d00630aec1ee890e802301040188029008a0a74032841300d200442648abb152a2b2c42c806d030228ca036c029159600c454a804500ca01a40088041053a104c26884c91576304c1a7805500da27a43ba82ed06d6025c43a82a905aa15a2036c143126a2cec120802108662b9202ac02900ca01545654069808a0a74020825f06821c4c1534011802201940148acb00ea015672d83d4804328bc0028ad6802337fc032804500622a540148acb04821cb404b887910f61ef4199833701020d3c034856900222aec21b814313d224d43ba8b3b08662b9472d8327012900460148acb00ca37fc0188a950082011404b887b066615a443c87bd066e020414e8413073e027c21a8055101e396c1b2830f00220084124806d017a0fc40598288813f0e7c21680bb04a901566ff8029159600c454a804500ca025c43c887b00aa0cdc3de8081069e1cb412080a106e202540f283770f32027a050c041006200a4022829d00ca104c1cf8acb152a37fc04b887b0dc20c5c01d8804813f0924127403b807609e202ac333066e1ef4040834f00622a5402280650e5a090414e856910221f343e2809506720c9c2c780a50b8e000c02a40958d8a0dc40f280950b26141c37789d112720edc1478a3280d31ef4040834f008a1cb40188a9504821b140208029053a01942098acb145e15a40028ad71cb61134193881106e241b43e281e50b72170c0af8169022a2b8407d8068812f1cb412086c50ff620ec61388391576050c49a8b3b013e28bc2b48005012e2b5a04fc72d04821b14219856915ca025e72d832720d90196022804100622a540148acb08060c2c1a08065012e090404f883b15760fec554409f9bfe21e443d87a90f7a0ccc19b81e901020d3c1b88569062e0c5452383051551025e1858075978e2bca032c30b06822f1c0208403008a00c454a8029159601d441b883910e621c42b4833100ca0dcc6088dfc80eb123c022830b06822f1c020840300622a540148acb15e62aa4038c199086a112c227912315ed0196247837115e62aa40cc8b93062e15a2022c04100522b2c01b8a330822299a020c8150a9200a45658013061628ca018c02915960b640188041008a15241ea404585b200545ba83f9008a00a4078404580522b2c15c835d0536396c5e38af3047a086c3bf803f1ba1010657b82d900522b2c4178a33000a2b942a48e5b0802031c032403185b200545ba80291596298c517835d000a2b9414d85491cb60fe45e38aa515ba09fc11e8d89010e1dd4570882f080100a601480311a7a2b62018c4db006201d40208839106e00a426d804b0ad22a94749833107fa12fc7b6900306ce039a018c0450062012e74c8c6c808b00a456c8a95008220ec55d8839106e2e2c41787f90052401c10a8ae514ce28cc57b85690652034c3228d39041e2bcc3ba80710555010602080450f9a012c409407590b20092025c0311a7a2a548038ae5008201143e6837f215203443e7837b06d20d5414087b90f5200a427d82fb015e299c55d826f00ea08e4670827f15e624d44528569056614740d94045805201145c6875110260384022c0a1006234f454a90a9013e) (ReplayFast.packedGroup 6 0x103c62c8111195e140c09a8f6c80272a940908ab0802313fc17781ac801b10540068a95004a0044010872f0026005c57b801d106220cc5658af3155215a4362850b05c2006c0564025800a0514565801d15662d84577402180221cbc0098af7002e0074565818b15e62aa4362850b05c2006e173847f01b2293200bc00515f1004e00884431046004c44388810049004e7508af280232b64007c005042a302c5658403003a2aca006cd47025e2b942178005009a2b2c00a8af915e62aa409082e108f22bda002c005001a2a548868af3001a2a54002840b10261ca40088d47005a0ac42fe910d001e01140148acb00262b6400a823d0a1610cc31f89cf15522ddc1cb8017231e29343238d1d026603042dc918504f63e7200bc01515ee049c228401380de00360108a6700522b2c006882f0062006c57980450042004c157800f000a046c12082df004e005c285843313a224e40a183af04522aec3fa8fa908e6293200bc005008a005c63f8aa4806310d42259122802f10bc002401380260012006c045001a2b62009c01700610036007801115ee00a4565801300362bcc0068887202a299a006c029159600440028af7110e006c579800f008a104468882b115b22aa4395800c80630014158825f08220a9a017ca671a222aa2013c00f0b92011463d80108037003c002801100522b2c5de8bc7080617f40178abb004e2aa400d8af6804f00145de840315520044007800503c22ef45e3802f157600a456587450b92097420185fd006220bc26f8a670082009a018c02d07522aa401d8037105e00c201dc23907f500de00d8a6e80633a047cd833f02523eba017c005177a100c5548005178e003c2e4825d00522b2c017827f006e00ec01880df007a0ec4020c93d1636244c526403d874e000c01d8005178e2ef409e8137002200a4565848f223a00f43ff80bf02c6241c0ee403d82f220ec3a2800f0b92011440286ff04b624642c081530fc100ee1298130806300a43a2883b159600440228005001e2f1c2e4825d005e00dc0bc80a30f52138c13f85fd000200c4361800904ce1c1c2838ad915ee1cbc44380130c8a1c5c6e289d4806f09fc1c2867b06ba08e449a88a5056a1cbc21740318e8a05e427080890dfd00be00281e114cd008636c80048037191421b82ff1416267c2798a111272258c50289471046221c1c384910f1e05fc27784f101b60cba007c00515ca18345e38af3000a2b940978a950c1a0d045b08d4f023601140148acb00362a942268a63001e06643d4848f0922446c43c401b95ca00145b08aa9000a04bc54a801b048218341a088110e52046c0148acb0baa05341fd80a9157620ec038848f0932126c43c810b0f52235431c88c113b2245c01e401b800a353c5334017a2c60d02009c44f08a6001e00a8a94800b00140148404800b01140148013000e14c4002828104be0a7c14d8283050a2cb41834005800a001c0108a32800b001c0098abb000a00440148acb16ea005414d82b915ee221c1f98aa8800f004c0028029201a0a6c003801507f2005c1cb83db032d001e519900d00522b2c54a82b900262aec1c380050022001c11c801b072a2fdc666401b80522b2c806829b06ba08e40228ae1007e1cbc0184007a01a00a45658a950572004c55d80051a2600440038bc70e8a17f40168af7110e208c00d8947005e256c58d8b651b0235f40e18649008100be44381d907ca3bbc8298eb109e205f4021848f0b2a26f4352868310f644ec41c80768037221c4978959195204fc01d4007802200a456581d9201a2a5415c801315760e1c022829b000a344c00d8683006e1ef457b8887005e181401f8d830186001c4978959195200ee1f281f0800f07640178605070e00fc6c180c3019e032c060872f1046221c3418f05128e00ec247849510f61fec41c85690ad60ddc003895b16ca211c6be80418c760102003c02f110e09f4777905306aa010c5058d7d0c6e17e41638523000e00241058b408087228406a404181960e1c4ad8b1b015632a201dc6051046221c0ec8b83011a10744ae861f034225e41d08f32806f3c1443b887d1072304c13285688037001400880291596403415c80130536011454a81d915760e1c68985c915ee221c411802f0c0a00fc397801b140e360c3fd8637018217e42838af30d8a090460c8142805f208c44381d9070e2b741d2824102861ddc3aa88a112b6282c77780ff09e1006e44381d9152a0e1c302803f0e5e0fbc6c186490c76033c0618af31aea09040bd83ff0eee16fc4c24013800a00440148acb1076004c80684c902c20e7c6ff887b146600bc0208037008600ec0ef80b10b86077400d81bb01f5010e264883b0642027a01bca95006e2bda020c3f9011d00de229888703b200dc1ca873912b6033c0618b1b16ca19ec03084b6805f00440148acb1466076441d8013099221ec3418161201a00145de8bc70e8a0fe42fe8037152a027c21a802f06ba2bdc44383950e7238bc4ad896101862c6c5b289bf0cf6415c351856f071218ec594402f8992058441d809f086a17f443d868321c21ef41cf8179064201e41bc8289143e02ec0a987e10b2a2bdc0ec88870d4a26ec02a8a4c802728cc0098005008a00440148acb005e0a6c15c8af7110e008400a8067072a256c4e48e7b15b20d740ec8605007e)))) (q (q (ReplayFast.packedGroup 6 0x33421384bc80270094013802f0ea209bc009402f95b2003c1fe8aa9005a009c0128023001e101c54a8dcb0022001413f8235121a243c5a889c904d2020c57c82e3061a08ca016c02514cd009e0078407152a008c012801105861214041401f803e00b454a801100460b0c572848515e6009c56c402d801e000c00284070682105c565401f804600940078005003e2a541fc84071596108c00e8ab314e209fc0434025801e000c0028753081a2b2c24e80cc803f008c008800f0006001400f83fd1596108c00e80cd14e2401c571803f0435007e22c8011004a1d44533801f15b10096008802304de004c0538dcb08b209cc49a8b3b0296298c2198a6a8047003c3a2802515960ff420680290056101c57b8a9508b2008a015c745004a2b2c00782631f361e4c74084fb0fc20d7c5e34029893a0af2011c00f004a2b2c206802314cd0096001800502ce0332011c74504de0a74009802315b1004e00180050025008e00783fd0022007e01f8f531551004e74c80228023000c519400f800628cc00b801f001e004c565801111021efc15886c5004a2a54076802b09522aec014864b01960142014c029149900ae014801315960ac400f800f002e1efc36280111102009454a80ed06d2181428281bf005600fc1468a4c805700ac8068a668057299c0098acb0562007c00780170f7e1b140088881004a2a5407683690a0a000c01484fd035e080c04c807d0ea6026a014c01315960ac400f800f002e1efc36280111102009454a80ed06d21b8429b81d107ae436455d8aa90a0a13f400382311c160d4c0278a670ea60272012c0131596009457280290c6e00ac23b821c8057003c00880290c962932014c00f0f7e00543bf801315960ac4362801f0e56005c0088881103a21145028a0b141e274c4e589bf1cf61bac01481bf039e00ac1bd8a668057141423b8a4c8053004c56587bf05621b1400f872b002e201c00780111102181429b86a714ce14e43a9837b201a3d5404e40258562003c3df80170022220440e801f00262b2c3228025152a00543bf8c1c804b142c3228881103a034c0138d171e320da44d0899f0eea2cec5058433196608ac21a8505065613f2008c0110049009e3bf850b01a6091c0138c890fea1fc453090da804f091c3bf89a5134224e459d816f21b50046409874515e6097c3a98729003e180c014800f00262b2c285802717de034c0158369002208ec51e8237157500ae06986c50a16091c3bf81470fea1962013c01f04be1d4c394800f002e20740098acb152a00540138a6708422aa41de8a4c8053003c0098acb086a001c0f58abb182e07fc116402788ba117a012c54915c900460098acb06d2436424f400f801e080456c881509ba004c565800f1cb62b943df8003004a28cc14e86e117de004454a40258f7e003c72d8ae5000628cc1588bef152a2aa400a823d095d003e00787be801b08e4006400f9692299c001800f14650086273818b048620cc0568568801f003c00fcc4b1025004600a800300562bda007c0131596003c54a801115ee11e400f82091499007e54a8015047a0ac429b800315ca35542578beb155100460098acb001e0ac454a8af708f20bc457282230ffa20c44198c87102a17bc0da400f802e004c12082b1001e004452681cf03f2110455d84e715ed00460098acb03a20f5c55d8aa9094e0eca007c24115ee07b4526800d839e115c0fc4003800a000c3a2800d1022204c2058974801b3664001c6d91f760034001801b001e004455d802715e62bdc2078005000e007c54a802106d214140f78024803f001c2078015003e0ac2003c443088e001a013caf3086a004455d800f0036103c0018027152a00541588af7003f208c3bf801f110205147f18ad8804f10d40088abb001e006c001800d000a2bdc01090d9004b00945718a57028a142c2ff8072804b22040a2815d1422282c49c899f16fe298c68f8a3c80430e343bf882302b6007e0028ae314e2051428585ff0e62191479c4011801e006c2078003001a00140e882d3003e2b94008846100422a545838ae314e22c3420c802514ad004600882170359008621a8461152a0e146e58021160a22043228932804300845318a6f147a00962ff877f058900861c28b7f126e2ddc0ad81fb15c1007e6a8801a801f006c6a88af300362b9420782b1000600340078a9514ce2b64120840f0baa05340b5810301820312007ca6715ca31ec56c8015047a103c15880050866273c57c8b77001e1ff40e58c87149a030468e400f847a10cc4e78b7713a2249c4e3894708f232f4428915b0c6e1dd43c581331a2e15a43fa80c107ea44645268abb01ae050422284a700b6069a001c01b061600341e58005081e07f440c825f004203242828d5100060d3c26c837d06e207442338627164a1a041258dfc8007103c1858819004203240fe8025001a0f2c00f81190006014c05a400d801a0c2c007801b081e35fc40c80210192009c006830b001e006c20781fd1afe206401080c9004a00141a7837d06e2189c34c40279b9a2aa2012c07b0372007a010c1fd195e1f54251837c80372b2c009c01d002d0036002800d009a2b2a006c493005e003455d8017003a2b2c20780130702119c1fb88128027005c00e8acb028a003455d840f05a6085400984b30035004e0098aac8037) (ReplayFast.packedGroup 5 0x3c2038a9515ca001c008860101a600141fe80851552005c01380291aca24dc6758357125e2d4400a8001081a002c016802300561dfc583402d802e009c1c08af68057220420f400b88ca0da410f81e3042205242478c171dce121c0058270805311941158239090e0da460b82110a01009e3ba8023004b089457b402395ca001c0088601001e101c54a80d3000a0ff40428aa9002a00043228af900462074440803f140241e415f822f047e24f446d888f06ae0ee2011c00715ca19140088601001e101c54a80d3000a0ff40428aa9002a000457c881d110228044229079048208bc11f8a051422282c49e88db0212267c1ab8ee7095a3a92010c36908ca08443ec8dd308c5007e1b4801708ca003c2038003000a1d140bc82110fc21f6423180b7182e12d42c185b308e1005e0088abb000e003c1fe8407152a021457280091552005400080d30c02007c135892f126e2d444a38ceb16ee33bc2528357156e22f446288e51dc2005c2538c91083a041c0ab401f801e101c54a801f044a0ca200fc009149900561c28aa88013001c0028003001e0ff42038a9515ca002400a8021003e2be2010c00915ed007e440845b01e5005651d8a2914720e1440e88811b7d00260018a33001e101c54a800321122b9400a801f002a001c0e78ae50c02000c007840702da03f454a90890c8e0214206841509ce119c8d5838104da372c22b82cd0b1a370c0e2831f126e0e3c46d8033006a229c5bb861702ca04ac74f8173001206740ac820b1121007e00381cf0c02191c042800f080e2a54000840d07fa2aec0b884411dae017c6ca8db3125e24dc3f687f1006a00e446d88a7025605cc0e0801f0042251c6e582db0836231c13b833d0209007e0a88ea6802b001c0e78ae50c02003c2038a95000642243238085000a1b843a282950f263e6c006823908ae0b341c084fb1b8607141d6892f126e2aec3ec88db006a00e413a8dbd114e2ddc095832d02e6070475281050c9e2d12009c1db0525001e02580070e8a12740168013002a2a54007801b07fa00940038745005200ac57b836902f21f643f08011000a2b9426380d30daa36f45e3824b00fe17f41ac846302922aec5268245127a2be44968aa8803b129c55d40078022004c00a8a95000e00940414007804a0b0c00382af15e5001e0128a6715b2003c00d83fd0586004c1748af706d2005454a801115e60904003801d0622007a003c00708b62aa455d8a4d03920eca00ec013002a2a5412082c30d8a004472d800f00360ff4002906d003a007e52680cb029a2aa200ec1f706ea13140de80468027000c0028023003e004c5658423003a)) (q (ReplayFast.packedGroup 3 0x101c54a800107fa001c0028ad915ee006444080110026005c11a890d121e2edc58d8d6d0019005e11c81790051004e007840d0012039456c808507fa101c54a87450a620014005820d0032001c57b888100221cbc13f803f0c0a2aec1718059094e0d0c4a08507034a1a74481854a802309d4009801d054500360bc802080172934004800b001e03940428407152a001c002801115b22be47e2800d11b60a545b2808b15ed002e0048a4d200e003c1fe8aa915e6003c2038a95010a001c0018a330196359c49b8ceb1a0a2b62004c009149a005c0028007001e101c54a8ae50022009c1c0800b003e2bdc0158af88017) (q (ReplayFast.packedGroup 2 0x1c440800b000643641b48005001e0ff42038a9500120004554816d010a2bcc120805d1576044c0f184630706305c1c9806b09ea0bac21285690cea063a001c00f000e0ff42038a9500020054001815b15e5000e012800a8003003c1fe8aa9000628cc0028af90012003c20680e50a62002c1068745010a) (ReplayFast.packedGroup 0 0xd800515f2002c0048003000219dc241400195ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723561 : (runProg 6 (evenMask 217) (s1723561,get4 s1723561 0) p1723561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h28 h43 h58 h107 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have good : Claims4 f s1723561 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u121 Z2943 121),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z805,Z3866,Z805,Z805⟩,(R u124 Z1429 124),Z2236⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3267,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z928,Z4010,Z928,Z928⟩,Z1543,Z2380⟩,⟨⟨Z492,Z3481,Z492,Z492⟩,⟨Z1089,Z4152,Z1089,Z1089⟩,(R Z1656 u128 128),(R Z2589 u122 122)⟩,⟨⟨Z685,Z3661,Z685,Z685⟩,Z1229,(R u101 Z1932 101),Z2772⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z3111 57),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z3939,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1472,(R u37 Z2294 37)⟩,⟨⟨(R u71 Z369 71),Z3333,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z973,Z4034,Z973,Z973⟩,Z1563,Z2457⟩,⟨⟨Z550,Z3527,Z550,Z550⟩,Z1123,Z1755,(R Z2641 u123 123)⟩,⟨⟨(R u7 Z720 7),Z3712,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 Z1276 121),(R (R Z2035 u39 39) u56 56),Z2797⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3158,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z879,Z3962,Z879,Z879⟩,Z1506,Z2339⟩,⟨⟨Z440,Z3386,Z440,Z440⟩,⟨Z999,Z4060,Z999,Z999⟩,Z1588,(R Z2487 u128 128)⟩,⟨⟨Z593,Z3577,Z593,Z593⟩,Z1151,Z1831,(R u124 Z2681 124)⟩,⟨⟨Z759,Z3763,Z759,Z759⟩,(R Z1336 u122 122),(R u121 Z2096 121),Z2850⟩⟩,⟨⟨⟨Z267,Z3230,Z267,Z267⟩,⟨Z906,Z3984,Z906,Z906⟩,Z1527,Z2361⟩,⟨⟨Z469,Z3437,Z469,Z469⟩,⟨(R Z1046 u5 5),Z4112,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1610,Z2541⟩,⟨⟨Z635,Z3618,Z635,Z635⟩,Z1196,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2712 37)⟩,⟨⟨Z785,Z3818,Z785,Z785⟩,Z1369,(R Z2141 u58 58),(R (R u120 Z2911 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u57 Z3012 57),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z810,Z3875,Z810,Z810⟩,(R u124 Z1435 124),(R u124 Z2263 124)⟩,⟨⟨(R u7 Z339 7),(R (R Z3289 u56 56) u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z942 u3 3),Z4016,(R Z942 u3 3),(R Z942 u3 3)⟩,Z1547,(R (R Z2404 u39 39) u43 43)⟩,⟨⟨Z499,Z3501,Z499,Z499⟩,⟨Z1100,Z4160,Z1100,Z1100⟩,Z1724,Z2594⟩,⟨⟨Z699,Z3668,Z699,Z699⟩,(R u57 Z1244 57),(R u101 Z1937 101),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z3118 57),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z859,Z3943,Z859,Z859⟩,Z1494,(R u101 Z2307 101)⟩,⟨⟨(R u1 Z389 1),Z3338,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z980,(R (R Z4042 u43 43) u107 107),Z980,Z980⟩,Z1568,Z2462⟩,⟨⟨(R Z567 u28 28),Z3540,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1127,(R Z1761 u97 97),Z2647⟩,⟨⟨Z728,Z3735,Z728,Z728⟩,Z1288,(R u120 Z2051 120),Z2806⟩⟩,⟨⟨⟨Z185,(R Z3181 u58 58),Z185,Z185⟩,⟨Z884,Z3968,Z884,Z884⟩,Z1510,Z2343⟩,⟨⟨Z450,Z3401,Z450,Z450⟩,⟨Z1010,Z4070,Z1010,Z1010⟩,Z1592,(R u57 Z2497 57)⟩,⟨⟨Z597,Z3591,Z597,Z597⟩,(R u71 Z1167 71),Z1843,(R u120 Z2686 120)⟩,⟨⟨Z768,Z3776,Z768,Z768⟩,(R Z1340 u122 122),Z2117,(R u120 Z2889 120)⟩⟩,⟨⟨⟨Z285,Z3234,Z285,Z285⟩,⟨Z910,Z3992,Z910,Z910⟩,Z1531,Z2367⟩,⟨⟨Z477,Z3446,Z477,Z477⟩,⟨Z1054,Z4134,Z1054,Z1054⟩,Z1620,Z2560⟩,⟨⟨(R Z647 u69 69),Z3635,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1210,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2732 101)⟩,⟨⟨Z791,Z3823,Z791,Z791⟩,(R Z1389 u123 123),Z2145,(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z821 1),Z3879,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u124 Z1440 124),(R u124 Z2268 124)⟩,⟨⟨(R u7 Z344 7),Z3321,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z950,Z4022,Z950,Z950⟩,Z1554,Z2418⟩,⟨⟨Z525,Z3510,Z525,Z525⟩,Z1104,Z1729,Z2613⟩,⟨⟨Z703,Z3690,Z703,Z703⟩,(R u57 Z1251 57),(R u101 Z1941 101),Z2788⟩⟩,⟨⟨⟨Z87,(R u121 Z3136 121),Z87,Z87⟩,⟨Z868,Z3951,Z868,Z868⟩,Z1498,(R u101 Z2317 101)⟩,⟨⟨(R u1 Z404 1),Z3359,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z989,Z4048,Z989,Z989⟩,Z1579,Z2470⟩,⟨⟨(R Z572 u28 28),Z3564,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u7 Z1135 7),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z2663⟩,⟨⟨(R u71 Z740 71),Z3753,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1311 u28 28) u58 58),Z2055,(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z3206 u122 122) u128 128),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z895,Z3974,Z895,Z895⟩,Z1514,Z2348⟩,⟨⟨Z455,Z3424,Z455,Z455⟩,⟨Z1021,Z4074,Z1021,Z1021⟩,Z1598,(R Z2511 u33 33)⟩,⟨⟨Z605,Z3608,Z605,Z605⟩,(R u71 Z1174 71),Z1855,(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨Z772,Z3783,Z772,Z772⟩,Z1358,Z2122,(R u120 Z2897 120)⟩⟩,⟨⟨⟨Z290,Z3252,Z290,Z290⟩,⟨Z914,Z3998,Z914,Z914⟩,Z1535,Z2371⟩,⟨⟨Z482,Z3454,Z482,Z482⟩,⟨(R Z1072 u69 69),(R (R Z4140 u43 43) u107 107),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R Z1629 u28 28),(R Z2566 u58 58)⟩,⟨⟨Z659,Z3645,Z659,Z659⟩,Z1220,(R u37 Z1908 37),(R u101 Z2745 101)⟩,⟨⟨Z797,Z3833,Z797,Z797⟩,(R Z1393 u123 123),Z2158,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z840 65),Z3883,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1468,(R u37 Z2278 37)⟩,⟨⟨(R u71 Z365 71),Z3325,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z966 u67 67),Z4028,(R Z966 u67 67),(R Z966 u67 67)⟩,Z1558,(R (R Z2434 u103 103) u107 107)⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z3519,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1113,(R Z1735 u33 33),Z2618⟩,⟨⟨(R u7 Z710 7),Z3701,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u121 Z1268 121),Z2026,(R u120 Z2793 120)⟩⟩,⟨⟨⟨Z158,(R u121 Z3143 121),Z158,Z158⟩,⟨Z875,Z3958,Z875,Z875⟩,Z1502,Z2330⟩,⟨⟨(R u65 Z422 65),Z3380,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z995 u28 28),Z4056,(R Z995 u28 28),(R Z995 u28 28)⟩,Z1583,(R Z2482 u128 128)⟩,⟨⟨Z584,Z3570,Z584,Z584⟩,(R u7 Z1143 7),Z1819,Z2677⟩,⟨⟨(R u71 Z748 71),Z3758,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1325,Z2064,(R u120 Z2834 120)⟩⟩,⟨⟨⟨Z259,Z3211,Z259,Z259⟩,⟨Z902,Z3980,Z902,Z902⟩,Z1518,Z2354⟩,⟨⟨Z459,Z3432,Z459,Z459⟩,⟨Z1027,(R (R Z4106 u43 43) u107 107),Z1027,Z1027⟩,Z1605,(R u121 Z2525 121)⟩,⟨⟨(R Z625 u5 5),Z3614,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1184,Z1869,Z2700⟩,⟨⟨Z777,Z3792,Z777,Z777⟩,(R Z1363 u28 28),Z2132,(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z3259 u123 123) u128 128),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z921,Z4002,Z921,Z921⟩,Z1539,Z2375⟩,⟨⟨Z486,Z3469,Z486,Z486⟩,⟨Z1079,(R (R Z4146 u43 43) u107 107),Z1079,Z1079⟩,Z1633,Z2577⟩,⟨⟨Z680,Z3654,Z680,Z680⟩,(R u120 Z1224 120),(R u37 Z1912 37),Z2760⟩,⟨⟨Z801,Z3841,Z801,Z801⟩,(R u124 Z1424 124),(R Z2168 u122 122),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2944 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z806,Z3868,Z806,Z806⟩,(R u124 Z1430 124),Z2238⟩,⟨⟨Z334,Z3268,Z334,Z334⟩,⟨Z932,Z4011,Z932,Z932⟩,Z1544,Z2382⟩,⟨⟨Z493,Z3485,Z493,Z493⟩,⟨Z1092,Z4153,Z1092,Z1092⟩,(R Z1657 u128 128),(R Z2591 u122 122)⟩,⟨⟨Z688,Z3663,Z688,Z688⟩,Z1235,(R u101 Z1933 101),Z2773⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z3112 57),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),Z3940,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1473,(R u37 Z2296 37)⟩,⟨⟨(R u71 Z370 71),Z3334,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z974,Z4035,Z974,Z974⟩,Z1564,Z2458⟩,⟨⟨Z551,Z3528,Z551,Z551⟩,Z1124,Z1756,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z722 7),Z3713,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 Z1277 121),(R (R Z2036 u39 39) u56 56),Z2798⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3172,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z880,Z3963,Z880,Z880⟩,Z1507,Z2340⟩,⟨⟨Z443,Z3388,Z443,Z443⟩,⟨Z1000,Z4063,Z1000,Z1000⟩,Z1589,Z2488⟩,⟨⟨Z594,Z3578,Z594,Z594⟩,(R u71 Z1161 71),Z1834,(R u124 Z2682 124)⟩,⟨⟨Z761,Z3764,Z761,Z761⟩,(R Z1337 u122 122),(R u121 Z2100 121),(R Z2858 u103 103)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3231,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z907,Z3987,Z907,Z907⟩,Z1528,Z2362⟩,⟨⟨Z472,Z3439,Z472,Z472⟩,⟨(R Z1047 u5 5),Z4113,(R Z1047 u5 5),(R Z1047 u5 5)⟩,Z1614,Z2548⟩,⟨⟨Z637,Z3619,Z637,Z637⟩,Z1199,(R u101 Z1891 101),(R u37 Z2716 37)⟩,⟨⟨Z787,Z3820,Z787,Z787⟩,Z1372,(R Z2142 u58 58),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3014 57),Z35,Z35⟩,⟨Z811,Z3876,Z811,Z811⟩,(R u124 Z1436 124),Z2264⟩,⟨⟨(R u7 Z340 7),Z3317,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z943 u3 3),Z4017,(R Z943 u3 3),(R Z943 u3 3)⟩,Z1550,(R (R Z2407 u39 39) u43 43)⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z3506,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1101,Z4161,Z1101,Z1101⟩,Z1726,Z2601⟩,⟨⟨Z700,Z3670,Z700,Z700⟩,(R u57 Z1245 57),(R u101 Z1938 101),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z3123 57),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,Z3944,Z864,Z864⟩,Z1495,(R u101 Z2310 101)⟩,⟨⟨(R u1 Z392 1),Z3339,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z982,Z4043,Z982,Z982⟩,Z1569,Z2465⟩,⟨⟨(R Z569 u28 28),Z3545,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1128,(R Z1763 u97 97),Z2650⟩,⟨⟨(R u71 Z733 71),Z3739,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1305,Z2052,Z2817⟩⟩,⟨⟨⟨Z186,(R Z3183 u58 58),Z186,Z186⟩,⟨Z887,Z3971,Z887,Z887⟩,Z1511,Z2345⟩,⟨⟨Z452,Z3408,Z452,Z452⟩,⟨Z1013,(R (R Z4071 u43 43) u107 107),Z1013,Z1013⟩,Z1594,(R u57 Z2499 57)⟩,⟨⟨Z598,Z3593,Z598,Z598⟩,(R u71 Z1169 71),Z1844,(R u124 Z2687 124)⟩,⟨⟨Z769,Z3778,Z769,Z769⟩,Z1341,Z2118,(R u120 Z2891 120)⟩⟩,⟨⟨⟨Z287,Z3235,Z287,Z287⟩,⟨Z911,Z3993,Z911,Z911⟩,Z1532,Z2368⟩,⟨⟨Z478,Z3449,Z478,Z478⟩,⟨Z1058,Z4135,Z1058,Z1058⟩,Z1626,(R Z2562 u58 58)⟩,⟨⟨(R Z651 u69 69),Z3641,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u120 Z1212 120),Z1905,(R u101 Z2736 101)⟩,⟨⟨Z794,Z3824,Z794,Z794⟩,(R Z1390 u123 123),Z2147,(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),Z3880,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1441,(R u124 Z2269 124)⟩,⟨⟨Z360,Z3322,Z360,Z360⟩,⟨Z952,Z4025,Z952,Z952⟩,Z1555,Z2424⟩,⟨⟨Z531,Z3512,Z531,Z531⟩,Z1107,Z1730,Z2614⟩,⟨⟨Z704,Z3691,Z704,Z704⟩,(R u57 Z1253 57),Z1957,(R u120 Z2790 120)⟩⟩,⟨⟨⟨Z141,(R u121 Z3137 121),Z141,Z141⟩,⟨Z869,(R (R Z3952 u43 43) u107 107),Z869,Z869⟩,Z1499,(R u101 Z2320 101)⟩,⟨⟨Z410,Z3372,Z410,Z410⟩,⟨(R Z991 u28 28),Z4049,(R Z991 u28 28),(R Z991 u28 28)⟩,Z1580,Z2472⟩,⟨⟨Z576,Z3566,Z576,Z576⟩,(R u7 Z1137 7),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u71 Z742 71),Z3754,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1312 u28 28) u58 58),(R u120 Z2056 120),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z3207 u122 122) u128 128),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z897,Z3975,Z897,Z897⟩,Z1515,Z2349⟩,⟨⟨Z456,Z3425,Z456,Z456⟩,⟨Z1022,Z4077,Z1022,Z1022⟩,Z1600,(R u121 Z2516 121)⟩,⟨⟨Z609,Z3609,Z609,Z609⟩,(R u71 Z1175 71),Z1858,(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨Z774,Z3784,Z774,Z774⟩,Z1360,Z2124,(R u120 Z2898 120)⟩⟩,⟨⟨⟨Z293,Z3253,Z293,Z293⟩,⟨Z916,Z3999,Z916,Z916⟩,Z1536,Z2372⟩,⟨⟨Z483,Z3456,Z483,Z483⟩,⟨(R Z1075 u69 69),(R (R Z4141 u43 43) u107 107),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1630,(R Z2567 u58 58)⟩,⟨⟨Z675,Z3651,Z675,Z675⟩,(R u120 Z1221 120),(R u37 Z1909 37),Z2748⟩,⟨⟨Z798,Z3835,Z798,Z798⟩,Z1421,(R Z2164 u122 122),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3105,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z843 65),Z3884,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1469,(R u37 Z2281 37)⟩,⟨⟨(R u71 Z366 71),Z3327,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z969 u67 67),Z4029,(R Z969 u67 67),(R Z969 u67 67)⟩,Z1559,Z2435⟩,⟨⟨Z546,Z3521,Z546,Z546⟩,Z1116,Z1749,Z2620⟩,⟨⟨(R u7 Z714 7),Z3707,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u121 Z1270 121),Z2029,(R u120 Z2794 120)⟩⟩,⟨⟨⟨Z159,(R u121 Z3144 121),Z159,Z159⟩,⟨Z876,Z3959,Z876,Z876⟩,Z1503,Z2332⟩,⟨⟨(R u65 Z424 65),Z3382,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z996 u28 28),(R (R Z4057 u43 43) u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,Z1584,(R Z2484 u128 128)⟩,⟨⟨Z585,Z3572,Z585,Z585⟩,(R u7 Z1145 7),Z1822,(R u124 (R u120 Z2678 120) 124)⟩,⟨⟨(R u71 Z749 71),Z3759,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1326,(R u57 Z2070 57),(R u120 Z2837 120)⟩⟩,⟨⟨⟨Z261,Z3218,Z261,Z261⟩,⟨Z903,Z3981,Z903,Z903⟩,Z1519,Z2356⟩,⟨⟨Z460,Z3433,Z460,Z460⟩,⟨Z1028,Z4107,Z1028,Z1028⟩,Z1606,(R u121 Z2529 121)⟩,⟨⟨Z626,Z3615,Z626,Z626⟩,Z1187,(R u37 Z1875 37),(R u37 Z2703 37)⟩,⟨⟨Z778,Z3794,Z778,Z778⟩,(R Z1364 u28 28),Z2135,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z3260 u123 123) u128 128),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z922,Z4005,Z922,Z922⟩,Z1540,Z2376⟩,⟨⟨Z488,Z3473,Z488,Z488⟩,⟨Z1080,Z4147,Z1080,Z1080⟩,Z1643,Z2580⟩,⟨⟨Z681,Z3656,Z681,Z681⟩,(R u120 Z1226 120),(R u37 Z1913 37),Z2762⟩,⟨⟨Z802,Z3850,Z802,Z802⟩,Z1426,(R Z2169 u122 122),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z807,Z3873,Z807,Z807⟩,Z1432,Z2241⟩,⟨⟨(R u7 Z335 7),Z3274,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z935,Z4012,Z935,Z935⟩,Z1545,Z2385⟩,⟨⟨Z494,Z3486,Z494,Z494⟩,⟨Z1097,Z4156,Z1097,Z1097⟩,(R Z1658 u128 128),(R Z2592 u122 122)⟩,⟨⟨Z690,Z3665,Z690,Z690⟩,(R u57 Z1239 57),(R u101 Z1934 101),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z3116 57),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),Z3941,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1487,Z2299⟩,⟨⟨Z386,Z3335,Z386,Z386⟩,⟨Z976,Z4038,Z976,Z976⟩,Z1565,Z2460⟩,⟨⟨Z553,Z3531,Z553,Z553⟩,Z1125,Z1758,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z723 7),Z3715,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u121 Z1279 121),(R u120 Z2049 120),Z2799⟩⟩,⟨⟨⟨Z181,(R Z3179 u58 58),Z181,Z181⟩,⟨Z881,Z3964,Z881,Z881⟩,Z1508,Z2341⟩,⟨⟨Z444,Z3390,Z444,Z444⟩,⟨Z1001,Z4064,Z1001,Z1001⟩,Z1590,(R u57 Z2490 57)⟩,⟨⟨Z595,Z3579,Z595,Z595⟩,(R u71 Z1163 71),Z1840,(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨Z764,Z3769,Z764,Z764⟩,(R Z1338 u122 122),(R u121 Z2109 121),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3232,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z908,Z3990,Z908,Z908⟩,Z1529,Z2365⟩,⟨⟨Z473,Z3443,Z473,Z473⟩,⟨(R Z1048 u5 5),(R (R Z4132 u43 43) u107 107),(R Z1048 u5 5),(R Z1048 u5 5)⟩,Z1615,Z2553⟩,⟨⟨Z644,Z3620,Z644,Z644⟩,(R Z1205 u56 56),(R u101 Z1892 101),Z2722⟩,⟨⟨Z788,Z3821,Z788,Z788⟩,Z1373,(R Z2143 u58 58),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z3024 u43 43) u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),Z3877,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u124 Z1438 124),(R u124 Z2265 124)⟩,⟨⟨(R u7 Z341 7),Z3318,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z945,Z4018,Z945,Z945⟩,Z1552,(R (R Z2408 u39 39) u43 43)⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z3508,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1102,Z4167,Z1102,Z1102⟩,Z1727,Z2604⟩,⟨⟨Z701,Z3677,Z701,Z701⟩,(R u57 Z1248 57),(R u101 Z1939 101),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u57 Z3124 57),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z865,Z3945,Z865,Z865⟩,Z1496,(R u101 Z2311 101)⟩,⟨⟨(R u1 Z395 1),Z3351,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z983,Z4044,Z983,Z983⟩,Z1571,Z2466⟩,⟨⟨(R Z570 u28 28),Z3550,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1129,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),Z2651⟩,⟨⟨(R u71 Z736 71),Z3746,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1309 u28 28),(R u120 Z2053 120),Z2821⟩⟩,⟨⟨⟨Z187,(R Z3184 u58 58),Z187,Z187⟩,⟨Z891,(R (R Z3972 u43 43) u107 107),Z891,Z891⟩,Z1512,Z2346⟩,⟨⟨Z453,Z3412,Z453,Z453⟩,⟨Z1018,Z4072,Z1018,Z1018⟩,Z1595,(R u57 Z2503 57)⟩,⟨⟨Z599,Z3596,Z599,Z599⟩,(R u71 Z1171 71),Z1846,(R u124 Z2688 124)⟩,⟨⟨Z770,Z3780,Z770,Z770⟩,Z1353,Z2119,(R u120 Z2892 120)⟩⟩,⟨⟨⟨Z288,Z3236,Z288,Z288⟩,⟨Z912,Z3994,Z912,Z912⟩,Z1533,Z2369⟩,⟨⟨Z479,Z3451,Z479,Z479⟩,⟨Z1060,Z4138,Z1060,Z1060⟩,(R Z1627 u28 28),(R Z2563 u58 58)⟩,⟨⟨Z652,Z3642,Z652,Z652⟩,(R u120 Z1215 120),(R u37 Z1906 37),(R u101 Z2738 101)⟩,⟨⟨Z795,Z3825,Z795,Z795⟩,(R Z1391 u123 123),Z2154,(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z830 1),Z3881,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1447,(R Z2271 u107 107)⟩,⟨⟨(R u71 Z362 71),Z3323,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z958,(R (R Z4026 u43 43) u107 107),Z958,Z958⟩,Z1556,(R (R Z2430 u103 103) u107 107)⟩,⟨⟨(R (R Z541 u67 67) u107 107),Z3514,(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,Z1108,Z1732,Z2615⟩,⟨⟨Z705,Z3692,Z705,Z705⟩,(R u57 Z1254 57),Z2011,(R u120 Z2791 120)⟩⟩,⟨⟨⟨Z155,(R u121 Z3138 121),Z155,Z155⟩,⟨Z871,Z3954,Z871,Z871⟩,Z1500,Z2325⟩,⟨⟨(R u65 Z415 65),Z3373,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z992 u28 28),Z4050,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1581,Z2474⟩,⟨⟨Z579,Z3568,Z579,Z579⟩,(R u7 Z1139 7),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z745 71),Z3756,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1313 u58 58),(R u120 Z2057 120),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z3209 u122 122),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z899,Z3978,Z899,Z899⟩,Z1516,Z2351⟩,⟨⟨Z457,Z3427,Z457,Z457⟩,⟨Z1023,Z4078,Z1023,Z1023⟩,Z1603,(R u121 Z2519 121)⟩,⟨⟨(R Z620 u5 5),Z3610,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1182,Z1865,(R u120 Z2692 120)⟩,⟨⟨Z775,Z3786,Z775,Z775⟩,Z1361,Z2126,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3257,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z917,Z4000,Z917,Z917⟩,Z1537,Z2373⟩,⟨⟨Z484,Z3458,Z484,Z484⟩,⟨Z1076,(R (R Z4142 u43 43) u107 107),Z1076,Z1076⟩,(R Z1631 u28 28),Z2571⟩,⟨⟨Z678,Z3652,Z678,Z678⟩,Z1222,(R u37 Z1910 37),Z2753⟩,⟨⟨Z799,Z3837,Z799,Z799⟩,Z1422,(R Z2166 u122 122),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨Z61,(R u57 Z3106 57),Z61,Z61⟩,⟨(R u65 Z845 65),Z3886,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1470,(R u37 Z2285 37)⟩,⟨⟨(R u71 Z367 71),Z3328,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z970,Z4032,Z970,Z970⟩,Z1560,Z2437⟩,⟨⟨Z547,Z3522,Z547,Z547⟩,Z1119,Z1750,Z2627⟩,⟨⟨(R u7 Z716 7),Z3708,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u121 Z1271 121),(R (R Z2032 u39 39) u56 56),(R u120 Z2795 120)⟩⟩,⟨⟨⟨Z160,(R u121 Z3149 121),Z160,Z160⟩,⟨Z877,Z3960,Z877,Z877⟩,Z1504,Z2335⟩,⟨⟨(R u65 Z431 65),Z3384,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z997,Z4058,Z997,Z997⟩,Z1585,(R Z2485 u128 128)⟩,⟨⟨Z588,Z3574,Z588,Z588⟩,(R u7 Z1146 7),Z1828,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z751 71),Z3760,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1328,(R u57 Z2074 57),(R u120 Z2841 120)⟩⟩,⟨⟨⟨Z264,Z3225,Z264,Z264⟩,⟨Z904,Z3982,Z904,Z904⟩,Z1520,Z2358⟩,⟨⟨Z462,Z3434,Z462,Z462⟩,⟨Z1030,Z4108,Z1030,Z1030⟩,Z1608,(R u121 Z2532 121)⟩,⟨⟨Z628,Z3616,Z628,Z628⟩,Z1193,(R u37 Z1876 37),(R u37 Z2706 37)⟩,⟨⟨Z780,Z3806,Z780,Z780⟩,(R Z1365 u28 28),(R Z2138 u58 58),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z3262 u123 123) u128 128),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z924,Z4008,Z924,Z924⟩,Z1541,Z2377⟩,⟨⟨Z489,Z3477,Z489,Z489⟩,⟨Z1087,Z4148,Z1087,Z1087⟩,(R Z1654 u128 128),Z2583⟩,⟨⟨Z682,Z3658,Z682,Z682⟩,(R u120 Z1227 120),(R u37 Z1915 37),Z2770⟩,⟨⟨Z803,Z3854,Z803,Z803⟩,(R u124 Z1427 124),Z2223,(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3010 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z809,Z3874,Z809,Z809⟩,(R u124 Z1433 124),(R u124 Z2261 124)⟩,⟨⟨(R u7 Z337 7),Z3280,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z940 u3 3),Z4015,(R Z940 u3 3),(R Z940 u3 3)⟩,Z1546,Z2392⟩,⟨⟨Z496,Z3488,Z496,Z496⟩,⟨Z1098,Z4157,Z1098,Z1098⟩,Z1712,(R Z2593 u122 122)⟩,⟨⟨Z694,Z3666,Z694,Z694⟩,(R u57 Z1242 57),(R u101 Z1936 101),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z3117 57),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),Z3942,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1489,(R u101 Z2304 101)⟩,⟨⟨Z387,Z3337,Z387,Z387⟩,⟨Z977,Z4041,Z977,Z977⟩,Z1566,Z2461⟩,⟨⟨Z555,Z3534,Z555,Z555⟩,Z1126,(R Z1760 u97 97),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z725 7),Z3733,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u121 Z1280 121),Z2050,Z2804⟩⟩,⟨⟨⟨Z183,(R Z3180 u58 58),Z183,Z183⟩,⟨Z882,Z3965,Z882,Z882⟩,Z1509,Z2342⟩,⟨⟨Z446,Z3395,Z446,Z446⟩,⟨Z1007,Z4067,Z1007,Z1007⟩,Z1591,(R u57 Z2493 57)⟩,⟨⟨Z596,Z3589,Z596,Z596⟩,(R u71 Z1165 71),Z1842,(R u120 Z2685 120)⟩,⟨⟨Z765,Z3775,Z765,Z765⟩,(R Z1339 u122 122),(R (R Z2112 u97 97) u107 107),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3233,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z909,(R (R Z3991 u43 43) u107 107),Z909,Z909⟩,Z1530,Z2366⟩,⟨⟨Z476,Z3445,Z476,Z476⟩,⟨Z1051,Z4133,Z1051,Z1051⟩,Z1616,Z2554⟩,⟨⟨(R Z646 u69 69),Z3632,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1209,(R u101 Z1901 101),(R u101 Z2729 101)⟩,⟨⟨Z790,Z3822,Z790,Z790⟩,Z1384,Z2144,(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u124 Z3098 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),Z3878,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u124 Z1439 124),(R u124 Z2266 124)⟩,⟨⟨(R u7 Z342 7),Z3319,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z948,Z4019,Z948,Z948⟩,Z1553,Z2411⟩,⟨⟨Z522,Z3509,Z522,Z522⟩,Z1103,Z1728,Z2607⟩,⟨⟨Z702,Z3689,Z702,Z702⟩,(R u57 Z1250 57),(R u101 Z1940 101),Z2786⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z3132 121),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z866,Z3948,Z866,Z866⟩,Z1497,(R u101 Z2313 101)⟩,⟨⟨(R u1 Z398 1),Z3353,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z986,Z4045,Z986,Z986⟩,Z1572,Z2468⟩,⟨⟨(R Z571 u28 28),Z3563,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u7 Z1132 7),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z2657⟩,⟨⟨(R u71 Z739 71),Z3752,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2054 120),Z2824⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z3205 u122 122) u128 128),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z892,Z3973,Z892,Z892⟩,Z1513,Z2347⟩,⟨⟨Z454,Z3422,Z454,Z454⟩,⟨Z1020,Z4073,Z1020,Z1020⟩,Z1597,(R u57 Z2506 57)⟩,⟨⟨Z602,Z3602,Z602,Z602⟩,(R u71 Z1172 71),Z1849,Z2689⟩,⟨⟨Z771,Z3782,Z771,Z771⟩,Z1355,Z2121,(R u120 Z2895 120)⟩⟩,⟨⟨⟨Z289,Z3251,Z289,Z289⟩,⟨Z913,Z3997,Z913,Z913⟩,Z1534,Z2370⟩,⟨⟨Z480,Z3452,Z480,Z480⟩,⟨Z1067,Z4139,Z1067,Z1067⟩,(R Z1628 u28 28),(R Z2565 u58 58)⟩,⟨⟨Z653,Z3644,Z653,Z653⟩,(R u120 Z1217 120),(R u37 Z1907 37),(R u101 Z2742 101)⟩,⟨⟨Z796,Z3830,Z796,Z796⟩,(R Z1392 u123 123),Z2156,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z833,Z3882,Z833,Z833⟩,Z1461,Z2276⟩,⟨⟨(R u71 Z364 71),Z3324,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z964 u67 67),Z4027,(R Z964 u67 67),(R Z964 u67 67)⟩,Z1557,(R (R Z2433 u103 103) u107 107)⟩,⟨⟨(R (R Z544 u67 67) u107 107),Z3515,(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,Z1109,(R Z1734 u33 33),Z2616⟩,⟨⟨(R u7 Z707 7),Z3696,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u121 Z1265 121),Z2022,(R u120 Z2792 120)⟩⟩,⟨⟨⟨Z156,(R u121 Z3142 121),Z156,Z156⟩,⟨Z873,Z3955,Z873,Z873⟩,Z1501,Z2329⟩,⟨⟨(R u65 Z418 65),Z3375,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z994 u28 28),Z4053,(R Z994 u28 28),(R Z994 u28 28)⟩,Z1582,Z2479⟩,⟨⟨Z582,Z3569,Z582,Z582⟩,(R u7 Z1141 7),Z1818,(R u124 Z2675 124)⟩,⟨⟨(R u71 Z746 71),Z3757,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1314 u28 28) u58 58),(R Z2059 u103 103),(R u120 Z2833 120)⟩⟩,⟨⟨⟨Z247,(R (R Z3210 u122 122) u128 128),Z247,Z247⟩,⟨Z901,Z3979,Z901,Z901⟩,Z1517,Z2353⟩,⟨⟨Z458,Z3430,Z458,Z458⟩,⟨Z1025,Z4105,Z1025,Z1025⟩,Z1604,(R u121 Z2523 121)⟩,⟨⟨(R Z621 u5 5),Z3613,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1183,Z1867,(R u124 Z2693 124)⟩,⟨⟨Z776,Z3789,Z776,Z776⟩,(R Z1362 u28 28),Z2130,(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z3258 u123 123) u128 128),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z919,Z4001,Z919,Z919⟩,Z1538,Z2374⟩,⟨⟨Z485,Z3467,Z485,Z485⟩,⟨Z1077,(R (R Z4145 u43 43) u107 107),Z1077,Z1077⟩,(R Z1632 u28 28),Z2574⟩,⟨⟨Z679,Z3653,Z679,Z679⟩,(R u120 Z1223 120),(R u37 Z1911 37),Z2758⟩,⟨⟨Z800,Z3840,Z800,Z800⟩,Z1423,(R Z2167 u122 122),(R (R u57 Z2929 57) u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u57 Z3110 57),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z3891,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1471,(R u37 Z2291 37)⟩,⟨⟨(R u71 Z368 71),Z3330,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z971,Z4033,Z971,Z971⟩,Z1562,Z2439⟩,⟨⟨Z548,Z3524,Z548,Z548⟩,Z1121,Z1752,Z2633⟩,⟨⟨(R u7 Z719 7),Z3710,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u121 Z1274 121),(R (R Z2034 u39 39) u56 56),Z2796⟩⟩,⟨⟨⟨Z161,(R u121 Z3150 121),Z161,Z161⟩,⟨Z878,Z3961,Z878,Z878⟩,Z1505,Z2336⟩,⟨⟨Z436,Z3385,Z436,Z436⟩,⟨Z998,Z4059,Z998,Z998⟩,Z1586,(R Z2486 u128 128)⟩,⟨⟨Z589,Z3575,Z589,Z589⟩,(R u7 Z1148 7),Z1830,(R u120 Z2680 120)⟩,⟨⟨Z758,Z3762,Z758,Z758⟩,Z1331,(R (R Z2086 u33 33) u43 43),Z2843⟩⟩,⟨⟨⟨Z266,Z3228,Z266,Z266⟩,⟨Z905,Z3983,Z905,Z905⟩,Z1525,Z2359⟩,⟨⟨Z467,Z3436,Z467,Z467⟩,⟨Z1032,Z4109,Z1032,Z1032⟩,Z1609,(R Z2537 u97 97)⟩,⟨⟨Z631,Z3617,Z631,Z631⟩,Z1194,(R u37 Z1885 37),(R u37 Z2710 37)⟩,⟨⟨Z782,Z3816,Z782,Z782⟩,(R Z1366 u28 28),(R Z2140 u58 58),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z3263 u123 123),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z926,(R (R Z4009 u43 43) u107 107),Z926,Z926⟩,Z1542,Z2379⟩,⟨⟨Z490,Z3479,Z490,Z490⟩,⟨Z1088,Z4151,Z1088,Z1088⟩,(R Z1655 u128 128),(R Z2588 u122 122)⟩,⟨⟨Z683,Z3660,Z683,Z683⟩,(R u120 Z1228 120),Z1931,Z2771⟩,⟨⟨Z804,Z3861,Z804,Z804⟩,Z1428,Z2234,(R u121 Z2942 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1723561 ok1723561)
