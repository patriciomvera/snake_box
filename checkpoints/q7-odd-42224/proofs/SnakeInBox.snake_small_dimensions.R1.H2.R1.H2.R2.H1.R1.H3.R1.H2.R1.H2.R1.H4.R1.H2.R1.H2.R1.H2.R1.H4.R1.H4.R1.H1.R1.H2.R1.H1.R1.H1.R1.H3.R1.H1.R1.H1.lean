import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 208915598884956) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 16107503656) (lf 10671579287) (lf 10671579287)) (lf 139100905906333) (lf 53332555817045)) (node (node (lf 24740957888517) (lf 3227927) (lf 24740957888517) (lf 24740957888517)) (node (lf 96218610196643) (lf 126458065109076) (lf 96218610196643) (lf 96218610196643)) (lf 125907840311429) (lf 59930430972003)) (node (node (lf 29139004465157) (lf 3424585) (lf 29139004465157) (lf 29139004465157)) (lf 11068532859376786292772) (lf 14832738501) (lf 136904835670185)) (node (node (lf 84122774184073) (lf 3359091) (lf 84122774184073) (lf 84122774184073)) (lf 12550824083) (lf 103367511432038939215151174) (lf 8892402629997261095088))) (node (node (node (lf 2483200005) (lf 17114800369) (lf 2483200005) (lf 2483200005)) (node (lf 10625756950164884652048) (lf 117659958689846) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 106115691405471) (lf 121510733455517)) (node (node (lf 1695903) (lf 3490077) (lf 1695903) (lf 1695903)) (node (lf 57727649128487) (lf 16644882534) (lf 57727649128487) (lf 57727649128487)) (lf 57729259987013) (lf 129757943210210)) (node (node (lf 117110136316053) (lf 3277139) (lf 117110136316053) (lf 117110136316053)) (lf 7449485359) (lf 53331750395977) (lf 9224444023324234498218)) (node (node (lf 10404369013426501156891) (lf 3383707) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 93694038668630720082395158) (lf 53332287348809) (lf 2056419))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 2886000675) (lf 14362869846) (lf 2886000675) (lf 2886000675)) (lf 12953559201) (lf 122610245099679)) (node (node (lf 14026940553) (lf 3457325) (lf 14026940553) (lf 14026940553)) (lf 1044931881915957384) (lf 114912455598217) (lf 127008828350631)) (node (node (lf 47832446984211) (lf 3211615) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783085) (lf 5839151123) (lf 132507057823917)) (node (node (lf 51129505521691) (lf 14228185172) (lf 51129505521691) (lf 51129505521691)) (lf 31339772813353) (lf 123709622493385) (lf 16712130743))) (node (node (node (lf 110510650499205) (lf 3383707) (lf 110510650499205) (lf 110510650499205)) (node (lf 55528894308389) (lf 2031811) (lf 55528894308389) (lf 55528894308389)) (lf 46734143692805) (lf 15101272225)) (node (node (lf 14161207443) (lf 3359035) (lf 14161207443) (lf 14161207443)) (lf 102815948431523) (lf 1794253) (lf 128108608659625)) (node (node (lf 7896026205551422750854) (lf 3408231) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691421747) (lf 12544200348022960848916) (lf 132507192058031)) (node (node (lf 8117414155484147122316) (lf 126454038577176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9224227823600260169882) (lf 6241869851) (lf 8523833451)))) (node (node (node (node (lf 1204357) (lf 16980353213) (lf 1204357) (lf 1204357)) (node (lf 14966579351) (lf 16107536428) (lf 14966579351) (lf 14966579351)) (lf 9298023808193998979228) (lf 68725718605853)) (node (node (lf 86321394720901) (lf 3408153) (lf 86321394720901) (lf 86321394720901)) (node (lf 127005338443943) (lf 123159664394326) (lf 127005338443943) (lf 127005338443943)) (lf 8412670172895966150788) (lf 55531981545509)) (node (node (lf 83418980732527781374738436) (lf 3162443) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 130304007577771) (lf 14832738445) (lf 7449976939)) (node (node (lf 119307280507017) (lf 3252619) (lf 119307280507017) (lf 119307280507017)) (lf 11363446580124630417428) (lf 103367511432038389123694614) (lf 974899))) (node (node (node (lf 10000343173) (lf 16980582641) (lf 10000343173) (lf 10000343173)) (node (lf 88521223381137) (lf 16644489270) (lf 88521223381137) (lf 88521223381137)) (lf 105015911309487) (lf 9298167940976811344076)) (node (node (lf 5435957261) (lf 3359011) (lf 5435957261) (lf 5435957261)) (node (lf 57728185999397) (lf 16913399932) (lf 57728185999397) (lf 57728185999397)) (lf 44535120437257) (lf 1892455)) (node (node (lf 117110136283269) (lf 3424597) (lf 117110136283269) (lf 117110136283269)) (lf 11879702695) (lf 132505178579145) (lf 68726792478765)) (node (node (lf 120407194837147) (lf 3506559) (lf 120407194837147) (lf 120407194837147)) (lf 93696104730989123407757334) (lf 53332287332377) (lf 1859763))) (node (node (node (lf 40133315338245) (lf 3260675) (lf 40133315338245) (lf 40133315338245)) (node (lf 15235080355) (lf 1966272) (lf 15235080355) (lf 15235080355)) (lf 581699) (lf 9371954918370892693662)) (node (node (lf 7674638256168252833928) (lf 3391797) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1400875) (lf 8560262142083443769540) (lf 9076843046387410583718)) (node (node (lf 84023517546408279781031942) (lf 3440993) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132504104607919) (lf 14295916691) (lf 9298240007368016167116)) (node (node (lf 88521223397525) (lf 1966215) (lf 88521223397525) (lf 88521223397525)) (lf 1405154423445291048) (lf 119311307448473) (lf 16577781975))) (node (node (node (lf 92919001391241) (lf 3326221) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528357404677) (lf 117661166649416) (lf 55528357404677) (lf 55528357404677)) (lf 55530505150469) (lf 7181475939)) (node (node (lf 15944596496403) (lf 3211583) (lf 15944596496403) (lf 15944596496403)) (lf 129204361715875) (lf 1925339) (lf 136904835915977)) (node (node (lf 31338296188951) (lf 3178857) (lf 31338296188951) (lf 31338296188951)) (lf 3959873587) (lf 117112149942421) (lf 9372026984762365821102)) (node (node (lf 4228128799) (lf 139648178307096) (lf 4228128799) (lf 4228128799)) (lf 139101174472891) (lf 104576584825608357357961242) (lf 8255135803)))) (node (node (node (node (lf 1335431) (lf 14093884496544902529118) (lf 1335431) (lf 1335431)) (node (lf 18144022470681) (lf 117659824472116) (lf 18144022470681) (lf 18144022470681)) (lf 69823216705591) (lf 68725987057741)) (node (node (lf 918828891648401540) (lf 3522841) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 127005875298467) (lf 138552827412566) (lf 127005875298467) (lf 127005875298467)) (lf 98531217785703672605851654) (lf 59930162274341)) (node (node (lf 99516339626131) (lf 3293515) (lf 99516339626131) (lf 99516339626131)) (lf 1062952877965025450) (lf 647239) (lf 109412288176133265261609002)) (node (node (lf 972861642219094152) (lf 3375485) (lf 972861642219094152) (lf 972861642219094152)) (lf 103366241173652) (lf 9076798002144061571222) (lf 811091))) (node (node (node (lf 13221666949) (lf 16980385985) (lf 13221666949) (lf 13221666949)) (node (lf 106113677861009) (lf 16644522042) (lf 106113677861009) (lf 106113677861009)) (lf 140200551833775) (lf 1826911)) (node (node (lf 3288604689) (lf 3375401) (lf 3288604689) (lf 3288604689)) (node (lf 89464347826477860678582308) (lf 139654889193596) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 99135164195684672269221896) (lf 61029808136231)) (node (node (lf 7822230220957683957892) (lf 3359063) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226795) (lf 132505178546321) (lf 68726792233005)) (node (node (lf 102815008776339) (lf 10470088732) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 119311441764553) (lf 8523800679))) (node (node (node (lf 22541666230281) (lf 3350935) (lf 22541666230281) (lf 22541666230281)) (node (lf 55528088969251) (lf 13423370312) (lf 55528088969251) (lf 55528088969251)) (lf 1630403) (lf 53332690051105)) (node (node (lf 5570207763) (lf 3522869) (lf 5570207763) (lf 5570207763)) (lf 58827831877675) (lf 8560262142083443769480) (lf 57731273498697)) (node (node (lf 100615985504407) (lf 3309923) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766673) (lf 8043744303020015894674) (lf 9298240007367613317292)) (node (node (lf 121506572230797) (lf 17046757502) (lf 121506572230797) (lf 121506572230797)) (lf 11585104749883086422042) (lf 136904298930329) (lf 16712130777))) (node (node (node (lf 6198790635083801870468) (lf 3260687) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56627600613411) (lf 16644636744) (lf 56627600613411) (lf 56627600613411)) (lf 97926681115943859833552900) (lf 15504023779)) (node (node (lf 46731190509587) (lf 3178821) (lf 46731190509587) (lf 46731190509587)) (lf 1053944579064430763) (lf 5436448781) (lf 132506789388489)) (node (node (lf 48932092846101) (lf 3309933) (lf 48932092846101) (lf 48932092846101)) (lf 12282405043) (lf 121510330671253) (lf 16175194321)) (node (node (lf 6375596059) (lf 126454307012636) (lf 6375596059) (lf 6375596059)) (lf 103916399599773) (lf 14832853147) (lf 17114816731)))) (node (node (node (node (lf 873787397950718084) (lf 17114718399) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 53328528777241) (lf 139650057355316) (lf 53328528777241) (lf 53328528777241)) (lf 69823216672799) (lf 68725718556701)) (node (node (lf 1302673) (lf 3277083) (lf 1302673) (lf 1302673)) (node (lf 8486322024707295297670) (lf 16644833376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8486430125394151096454) (lf 13134568224772871192612)) (node (node (lf 99516339658901) (lf 3211601) (lf 99516339658901) (lf 99516339658901)) (lf 1062952877965025420) (lf 1695943) (lf 15906726059)) (node (node (lf 32437673631771) (lf 3473789) (lf 32437673631771) (lf 32437673631771)) (lf 1499191) (lf 1777753) (lf 2056439))) (node (node (node (lf 319495) (lf 16175079617) (lf 319495) (lf 319495)) (node (lf 8265006124671624741008) (lf 13423345736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12953575613) (lf 53332690001951)) (node (node (lf 9731940489) (lf 3195179) (lf 9731940489) (lf 9731940489)) (lf 128104984289447) (lf 114912455614661) (lf 108203214782563847118569510)) (node (node (lf 47830433718291) (lf 3490135) (lf 47830433718291) (lf 47830433718291)) (lf 8781505959783715651750) (lf 5839167571) (lf 130307900350637)) (node (node (lf 981871590655615122) (lf 1572999) (lf 981871590655615122) (lf 981871590655615122)) (lf 1107989974220161190) (lf 123709622509721) (lf 7986798647))) (node (node (node (lf 79791760533807327459983364) (lf 3490053) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 29140078370853) (lf 15033983072) (lf 29140078370853) (lf 29140078370853)) (lf 46734412161093) (lf 12986944728738332016672)) (node (node (lf 82814444134824463330082835) (lf 3473719) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 10994736881380318601250) (lf 876611) (lf 1621353597059760200)) (node (node (lf 118209782145171) (lf 3457381) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607913) (lf 46734814781461) (lf 13503516619794991923246)) (node (node (lf 6936696433977169445004) (lf 13087473688) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224227824150620029098) (lf 9150593986187843141784) (lf 8523849851))) (node (node (node (lf 1155085) (lf 3358995) (lf 1155085) (lf 1155085)) (node (lf 30239724199971) (lf 1966287) (lf 30239724199971) (lf 30239724199971)) (lf 117111478853765) (lf 15504007331)) (node (node (lf 46731190542357) (lf 3227975) (lf 46731190542357) (lf 46731190542357)) (lf 26941055131685) (lf 7315496973) (lf 128108474212521)) (node (node (lf 84628054252200188107210772) (lf 3285391) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12550856883) (lf 990909030104334484) (lf 16175177905)) (node (node (lf 10805829787) (lf 13087604776) (lf 10805829787) (lf 10805829787)) (lf 106115557073053) (lf 14698569883) (lf 9372081034554964132026))))) (node (node (node (node (node (lf 286739) (lf 1711436586065690716) (lf 286739) (lf 286739)) (node (lf 12819095707) (lf 16644374568) (lf 12819095707) (lf 12819095707)) (lf 9298023808194401697964) (lf 68725987057755)) (node (node (lf 42334217805837) (lf 3277079) (lf 42334217805837) (lf 42334217805837)) (node (lf 100616656707747) (lf 16107864148) (lf 100616656707747) (lf 100616656707747)) (lf 125908377182341) (lf 57731139264581)) (node (node (lf 46731190509573) (lf 3457353) (lf 46731190509573) (lf 46731190509573)) (lf 11068532857727317475340) (lf 15906480325) (lf 9150666052579048063176)) (node (node (lf 119307280507029) (lf 3391859) (lf 119307280507029) (lf 119307280507029)) (lf 1482805) (lf 103367511432038939215151126) (lf 1007735))) (node (node (node (lf 4630683653) (lf 17114800321) (lf 4630683653) (lf 4630683653)) (node (lf 88521357631641) (lf 123157516910646) (lf 88521357631641) (lf 88521357631641)) (lf 106115691372719) (lf 123709890928797)) (node (node (lf 927837191354318982) (lf 3522845) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 31338833174537) (lf 138553901154406) (lf 31338833174537) (lf 31338833174537)) (lf 40136939708425) (lf 127558718603460)) (node (node (lf 99516339626117) (lf 3342675) (lf 99516339626117) (lf 99516339626117)) (lf 7449468971) (lf 53331750395921) (lf 1941613)) (node (node (lf 10404369013426501148690) (lf 3408255) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 93696104730989123407855654) (lf 53332287348761) (lf 2056403))) (node (node (node (lf 1630343) (lf 3195139) (lf 1630343) (lf 1630343)) (node (lf 6644097059) (lf 15033958496) (lf 6644097059) (lf 6644097059)) (lf 12953460897) (lf 9371954918371161194702)) (node (node (lf 11879587985) (lf 3522861) (lf 11879587985) (lf 11879587985)) (lf 127554691580040) (lf 128107668906181) (lf 9076870068535266394310)) (node (node (lf 47832447049751) (lf 3318163) (lf 47832447049751) (lf 47832447049751)) (lf 132503030849709) (lf 102157552558725185994768402) (lf 132507057627309)) (node (node (lf 15944730714125) (lf 14362402902) (lf 15944730714125) (lf 15944730714125)) (lf 31339772813337) (lf 136904298930389) (lf 17114783975))) (node (node (node (lf 92919001325701) (lf 3227913) (lf 92919001325701) (lf 92919001325701)) (node (lf 55528088969221) (lf 16913031292) (lf 55528088969221) (lf 55528088969221)) (lf 55530236715013) (lf 15101206689)) (node (node (lf 14161240211) (lf 3391803) (lf 14161240211) (lf 14161240211)) (lf 129204227498147) (lf 1925325) (lf 136905372803303)) (node (node (lf 1253401) (lf 3424615) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 12544200349672429617172) (lf 131407411994799)) (node (node (lf 8117414157133615890572) (lf 16107372568) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557187765) (lf 6376087635) (lf 8523833435)))) (node (node (node (node (lf 1335429) (lf 1139548160517701820) (lf 1335429) (lf 1335429)) (node (lf 14966841503) (lf 16644407340) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 53332555767885)) (node (node (lf 95118293082253) (lf 3424537) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875314855) (lf 126458199326806) (lf 127005875314855) (lf 127005875314855)) (lf 1630279) (lf 59930430971973)) (node (node (lf 86321931657363) (lf 3195211) (lf 86321931657363) (lf 86321931657363)) (lf 130304812884139) (lf 15906480269) (lf 7315742819)) (node (node (lf 88520954912905) (lf 3449251) (lf 88520954912905) (lf 88520954912905)) (lf 1387137825643986964) (lf 119311441649815) (lf 1007715))) (node (node (node (lf 13221568645) (lf 16980582625) (lf 13221568645) (lf 13221568645)) (node (lf 106113677893785) (lf 139650191573046) (lf 106113677893785) (lf 106113677893785)) (lf 105015911309471) (lf 9298167940976811344028)) (node (node (lf 2214731785) (lf 3424547) (lf 2214731785) (lf 2214731785)) (node (lf 57727112224777) (lf 17047617662) (lf 57727112224777) (lf 57727112224777)) (lf 57730333745221) (lf 61029942616135)) (node (node (lf 6641530511650192507012) (lf 3473749) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819243183) (lf 132505178579089) (lf 68726792429645)) (node (node (lf 102814874558611) (lf 3539327) (lf 102814874558611) (lf 102814874558611)) (lf 93696104730988573316399126) (lf 48933972287513) (lf 1728691))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 22541666164741) (lf 22541666164741)) (node (lf 1017911383730471075) (lf 2031808) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 680003) (lf 1843297)) (node (node (lf 1204243) (lf 3424565) (lf 1204243) (lf 1204243)) (lf 32438747504683) (lf 7969930299079227113608) (lf 9076870068535266164902)) (node (node (lf 87421443301523) (lf 3490145) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766697) (lf 14698602707) (lf 9298240007368016167084)) (node (node (lf 88521223397517) (lf 2031623) (lf 88521223397517) (lf 88521223397517)) (lf 1531963) (lf 136903762026649) (lf 16577781943))) (node (node (node (lf 110511187435657) (lf 3162383) (lf 110511187435657) (lf 110511187435657)) (node (lf 55528894275589) (lf 123158724870216) (lf 55528894275589) (lf 55528894275589)) (lf 55531042021381) (lf 6778806307)) (node (node (lf 29138736029715) (lf 3277119) (lf 29138736029715) (lf 29138736029715)) (lf 129205167055019) (lf 1053962173398220994) (lf 136904835915945)) (node (node (lf 31337759301641) (lf 3211625) (lf 31337759301641) (lf 31337759301641)) (lf 3691405347) (lf 121510599237829) (lf 9372022478413690945710)) (node (node (lf 6375612447) (lf 102265050841116) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 14967087323) (lf 16980599019)))) (node (node (node (node (lf 1335443) (lf 14093884496544902529086) (lf 1335443) (lf 1335443)) (node (lf 53328528793629) (lf 123157382692916) (lf 53328528793629) (lf 53328528793629)) (lf 69823216705583) (lf 53332555702301)) (node (node (lf 918828892453732493) (lf 3162395) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 127005875364007) (lf 139652339056726) (lf 127005875364007) (lf 127005875364007)) (lf 98531217821735768159698950) (lf 13134568226422340206660)) (node (node (lf 117108525670547) (lf 3342667) (lf 117108525670547) (lf 117108525670547)) (lf 1062946280693907596) (lf 778319) (lf 16040960235)) (node (node (lf 972865490711134344) (lf 3391869) (lf 972865490711134344) (lf 972865490711134344)) (lf 12148162708) (lf 9076770979996205891734) (lf 811059))) (node (node (node (lf 882786900221427845) (lf 16712081633) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 123705863905425) (lf 138550948364346) (lf 123705863905425) (lf 123705863905425)) (lf 140200551833759) (lf 53332690034775)) (node (node (lf 5436088337) (lf 3408169) (lf 5436088337) (lf 5436088337)) (lf 89464347826474012186542088) (lf 99135754527523827993837576) (lf 108203214782563847118798918)) (node (node (lf 7822230220957885309060) (lf 3408215) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819226791) (lf 8265082710607389065360) (lf 13429720636300764741676)) (node (node (lf 120407194820755) (lf 11275395112) (lf 120407194820755) (lf 120407194820755)) (lf 135802505322663) (lf 136903762043093) (lf 8523800663))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (node (lf 29140078338083) (lf 14227767363) (lf 29140078338083) (lf 29140078338083)) (lf 1728707) (lf 12986944728738600517712)) (node (node (lf 1812127763) (lf 3359031) (lf 1812127763) (lf 1812127763)) (lf 58827831894059) (lf 8560262142083443753096) (lf 57731273498665)) (node (node (lf 118208171548823) (lf 3375461) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607917) (lf 1744981) (lf 1957999)) (node (node (lf 121506840682637) (lf 100065759117336) (lf 121506840682637) (lf 121506840682637)) (lf 94905178124557991190806554) (lf 136903761928345) (lf 16712016089))) (node (node (node (lf 7379382255801213173892) (lf 3293455) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 30239724216359) (lf 15034081376) (lf 30239724216359) (lf 30239724216359)) (lf 117111747322053) (lf 15772459235)) (node (node (lf 46732801122323) (lf 3227973) (lf 46732801122323) (lf 46732801122323)) (lf 1053944578930204834) (lf 7315497029) (lf 132506789388457)) (node (node (lf 31338296188937) (lf 3162479) (lf 31338296188937) (lf 31338296188937)) (lf 12550840499) (lf 990910679573217476) (lf 16175194289)) (node (node (lf 4228112407) (lf 16107405340) (lf 4228112407) (lf 4228112407)) (lf 106115557138605) (lf 14967070931) (lf 17114816699)))) (node (node (node (node (lf 1089541) (lf 9408965512754617893054) (lf 1089541) (lf 1089541)) (node (lf 53328528777233) (lf 12886392886) (lf 53328528777233) (lf 53328528777233)) (lf 11732412989545260630046) (lf 68725718491165)) (node (node (lf 1433745) (lf 3293467) (lf 1433745) (lf 1433745)) (node (lf 1384489) (lf 16107995236) (lf 1384489) (lf 1384489)) (lf 8486466157489704943750) (lf 13134568226422339960868)) (node (node (lf 117108525703317) (lf 3244369) (lf 117108525703317) (lf 117108525703317)) (lf 1433647) (lf 1827023) (lf 16846282987)) (node (node (lf 32437539397651) (lf 3506557) (lf 32437539397651) (lf 32437539397651)) (lf 34638441930775) (lf 53332287348821) (lf 2023651))) (node (node (node (lf 581639) (lf 1144052860462170336) (lf 581639) (lf 581639)) (node (lf 1335331) (lf 1572943) (lf 1335331) (lf 1335331)) (lf 12953575601) (lf 69825498701855)) (node (node (lf 10805715085) (lf 3244331) (lf 10805715085) (lf 10805715085)) (lf 128104447402121) (lf 110514274869385) (lf 108203214782563297027211302)) (node (node (lf 30238650343447) (lf 3539287) (lf 30238650343447) (lf 30238650343447)) (lf 26941189365801) (lf 6107603027) (lf 139104127639725)) (node (node (lf 981886983952621714) (lf 1597575) (lf 981886983952621714) (lf 981886983952621714)) (lf 1107989974220161174) (lf 136903762043081) (lf 7986667575))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 24741763391493) (lf 1966147) (lf 24741763391493) (lf 24741763391493)) (lf 55530505183301) (lf 12986944727638820388896)) (node (node (lf 10134659219) (lf 3506487) (lf 10134659219) (lf 10134659219)) (lf 96218878664867) (lf 876635) (lf 132506789404901)) (node (node (lf 118209782210711) (lf 3506533) (lf 118209782210711) (lf 118209782210711)) (lf 132503030800529) (lf 12544200349672429731908) (lf 13503584176538449985582)) (node (node (lf 8117288054694580748428) (lf 109961363914776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224227824150620029082) (lf 9150593986187708924056) (lf 8389615723))) (node (node (node (lf 24740152582149) (lf 3178773) (lf 24740152582149) (lf 24740152582149)) (node (lf 56628540137507) (lf 2031695) (lf 56628540137507) (lf 56628540137507)) (lf 125907571875973) (lf 15772442787)) (node (node (lf 29138736029701) (lf 3342663) (lf 29138736029701) (lf 29138736029701)) (lf 59926403964965) (lf 100344827939109294114897932) (lf 136905372803273)) (node (node (lf 84628054252196339615170568) (lf 3309935) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12282388643) (lf 990910679573102740) (lf 16175145169)) (node (node (lf 10805829783) (lf 116559507521576) (lf 10805829783) (lf 10805829783)) (lf 139101174472861) (lf 16846119067) (lf 2072701))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 208915598770268) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 14966579355) (lf 138549740404776) (lf 14966579355) (lf 14966579355)) (lf 9298023808194401632412) (lf 53332555816989)) (node (node (lf 9887797121270329483268) (lf 3326231) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 127004935774371) (lf 16644735060) (lf 127004935774371) (lf 127004935774371)) (lf 7822338331541218279556) (lf 59930162520133)) (node (node (lf 46732801187861) (lf 3490121) (lf 46732801187861) (lf 46732801187861)) (lf 11068532859376786243596) (lf 13758931085) (lf 8855486620552901755048)) (node (node (lf 88520954929289) (lf 3424627) (lf 88520954929289) (lf 88520954929289)) (lf 1387139475112869924) (lf 103367511405016791359471638) (lf 974947))) (node (node (node (lf 4630814725) (lf 17114734785) (lf 4630814725) (lf 4630814725)) (node (lf 106113677910173) (lf 126456051843126) (lf 106113677910173) (lf 106113677910173)) (lf 106115691372703) (lf 121510330736797)) (node (node (lf 1187857) (lf 3522847) (lf 1187857) (lf 1187857)) (node (lf 57728185999399) (lf 139653412798566) (lf 57728185999399) (lf 57728185999399)) (lf 44535120453641) (lf 129757741859012)) (node (node (lf 117108525670533) (lf 3375445) (lf 117108525670533) (lf 117108525670533)) (lf 7449468967) (lf 53331750363153) (lf 68726792478821)) (node (node (lf 87421711769747) (lf 3441023) (lf 87421711769747) (lf 87421711769747)) (lf 93696104730989123407855638) (lf 48934106505241) (lf 2056371))) (node (node (node (lf 1122313) (lf 3227907) (lf 1122313) (lf 1122313)) (node (lf 87650737709102135901454371) (lf 15302393956) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 869299194305052832) (lf 8265145767599913156766)) (node (node (lf 14027071633) (lf 3309873) (lf 14027071633) (lf 14027071633)) (lf 1044931881915957384) (lf 119310502109321) (lf 9076870068535266394278)) (node (node (lf 84022336846697872777953286) (lf 3375457) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751783081) (lf 14430150867) (lf 130307497500845)) (node (node (lf 10478164982626875818004) (lf 15033491552) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 31339772715033) (lf 123709622493337) (lf 17114783959))) (node (node (node (lf 110511187370117) (lf 3326217) (lf 110511187370117) (lf 110511187370117)) (node (lf 29140078338053) (lf 17047249022) (lf 29140078338053) (lf 29140078338053)) (lf 55531042086981) (lf 1859683)) (node (node (lf 7748434236364146507923) (lf 3440955) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 129205167038635) (lf 1794243) (lf 132506789404873)) (node (node (lf 18143619768341) (lf 3457383) (lf 18143619768341) (lf 18143619768341)) (lf 3557187619) (lf 119311307530437) (lf 9372026984762366017742)) (node (node (lf 1302559) (lf 16644243480) (lf 1302559) (lf 1302559)) (lf 106115557187757) (lf 6376087579) (lf 8523833403)))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104918) (lf 100067638165556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576148527) (lf 68725987057749)) (node (node (lf 95118293049477) (lf 3473689) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617059360931) (lf 16107880534) (lf 100617059360931) (lf 100617059360931)) (lf 56630687899719) (lf 59930430971941)) (node (node (lf 99516071190675) (lf 3244363) (lf 99516071190675) (lf 99516071190675)) (lf 130303739125901) (lf 8707854109071898083468) (lf 7315742763)) (node (node (lf 720660063086346376) (lf 3187075) (lf 720660063086346376) (lf 720660063086346376)) (lf 1387139475112755220) (lf 9076798002144061571270) (lf 1007699))) (node (node (node (lf 10000375941) (lf 16980582593) (lf 10000375941) (lf 10000375941)) (node (lf 106113677893777) (lf 12886425658) (lf 106113677893777) (lf 106113677893777)) (lf 140200551866543) (lf 9298167940976811278492)) (node (node (lf 3288473609) (lf 3457315) (lf 3288473609) (lf 3288473609)) (node (lf 57728186064937) (lf 16913465468) (lf 57728186064937) (lf 57728186064937)) (lf 48933703852041) (lf 61029942616103)) (node (node (lf 7822122132367603810436) (lf 3490133) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040468655) (lf 132506252353737) (lf 68726792429613)) (node (node (lf 120407060603027) (lf 10200743943) (lf 120407060603027) (lf 120407060603027)) (lf 105015642841255) (lf 53332287234073) (lf 1126035161941164210))) (node (node (node (lf 40133852209157) (lf 3293443) (lf 40133852209157) (lf 40133852209157)) (node (lf 24741763391523) (lf 16913006716) (lf 24741763391523) (lf 24741763391523)) (lf 811075) (lf 53332690051161)) (node (node (lf 1543675923) (lf 3473717) (lf 1543675923) (lf 1543675923)) (lf 32438613270563) (lf 8560226109437932765320) (lf 9076870067985174806694)) (node (node (lf 100615582834835) (lf 3514795) (lf 100615582834835) (lf 100615582834835)) (lf 97318390276241) (lf 14430134419) (lf 9298240007368015970476)) (node (node (lf 86322065875085) (lf 2031751) (lf 86322065875085) (lf 86322065875085)) (lf 11585104751532957909034) (lf 136904298930377) (lf 16577650871))) (node (node (node (lf 110512261177481) (lf 3211535) (lf 110512261177481) (lf 110512261177481)) (node (lf 1368103) (lf 126457259802696) (lf 1368103) (lf 1368103)) (lf 97926090784102505085681668) (lf 6913024035)) (node (node (lf 46730922074131) (lf 3350935) (lf 46730922074131) (lf 46730922074131)) (lf 129205167022243) (lf 5436448837) (lf 128108608430249)) (node (node (lf 31338296188949) (lf 3228009) (lf 31338296188949) (lf 31338296188949)) (lf 3691405331) (lf 121510599237781) (lf 16175194349)) (node (node (lf 2080595991) (lf 12886179868) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 14832853203) (lf 16980599003)))) (node (node (node (node (lf 1597587) (lf 14093884496544902398014) (lf 1597587) (lf 1597587)) (node (lf 53328528793625) (lf 16107601972) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705567) (lf 68725987057693)) (node (node (lf 918828892453707908) (lf 3195163) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6715398561535624495238) (lf 126458870415456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023060679) (lf 13134568226422340206628)) (node (node (lf 117110136283283) (lf 3457357) (lf 117110136283283) (lf 117110136283283)) (lf 8707709976289488486540) (lf 909391) (lf 15906726115)) (node (node (lf 972865490711117960) (lf 3416479) (lf 972865490711117960) (lf 972865490711117960)) (lf 103366241173652) (lf 9076798002144061472918) (lf 679987))) (node (node (node (lf 73735) (lf 16712081601) (lf 73735) (lf 73735)) (node (lf 123708011454617) (lf 1572931) (lf 123708011454617) (lf 123708011454617)) (lf 9371810785588751483038) (lf 69825498701915)) (node (node (lf 5436219409) (lf 3457321) (lf 5436219409) (lf 5436219409)) (lf 89464347826477860678582280) (lf 99135754527527676485877768) (lf 108203214782563847118798886)) (node (node (lf 1237015) (lf 3424599) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 8855446076609906966672) (lf 132507057873125)) (node (node (lf 120409073901723) (lf 12214919222) (lf 120409073901723) (lf 120409073901723)) (lf 135801968320663) (lf 119311441764505) (lf 8523800631))) (node (node (node (lf 40134926016521) (lf 3457285) (lf 40134926016521) (lf 40134926016521)) (node (lf 55528357404707) (lf 14228676692) (lf 55528357404707) (lf 55528357404707)) (lf 1859779) (lf 12986944728738600517664)) (node (node (lf 5570224147) (lf 3408183) (lf 5570224147) (lf 5570224147)) (lf 58827831861283) (lf 745549) (lf 57731273269289)) (node (node (lf 118209782161559) (lf 3391845) (lf 118209782161559) (lf 118209782161559)) (lf 132503030833297) (lf 48933972369477) (lf 69826438324327)) (node (node (lf 121508719763613) (lf 12886147096) (lf 121508719763613) (lf 121508719763613)) (lf 105015911211163) (lf 9150593986187843240136) (lf 136905708339416))) (node (node (node (lf 7379454313395251101828) (lf 3326223) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628003282983) (lf 15302516836) (lf 56628003282983) (lf 56628003282983)) (lf 125907840344261) (lf 15369789603)) (node (node (lf 15944596496389) (lf 3342661) (lf 15944596496389) (lf 15944596496389)) (lf 1053944579064422562) (lf 5167947789) (lf 136904835899593)) (node (node (lf 84626873552489231146975240) (lf 3211631) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12148170915) (lf 990910679573217428) (lf 16175177961)) (node (node (lf 6375596055) (lf 16644276252) (lf 6375596055) (lf 6375596055)) (lf 106115557138589) (lf 16846151899) (lf 16846250171)))) (node (node (node (node (lf 4630585349) (lf 17114833145) (lf 4630585349) (lf 4630585349)) (node (lf 53328528744465) (lf 13087719478) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405495) (lf 123709890978005)) (node (node (lf 1302663) (lf 3326235) (lf 1302663) (lf 1302663)) (node (lf 31338833174565) (lf 16644866148) (lf 31338833174565) (lf 31338833174565)) (lf 1646665) (lf 128108474425541)) (node (node (lf 99516071190661) (lf 3342673) (lf 99516071190661) (lf 99516071190661)) (lf 3288719399) (lf 1958095) (lf 15772442795)) (node (node (lf 50031738724379) (lf 3539325) (lf 50031738724379) (lf 50031738724379)) (lf 34638307680279) (lf 48934106603593) (lf 2023635))) (node (node (node (lf 1122439) (lf 1144052859925168320) (lf 1122439) (lf 1122439)) (node (lf 2617548835) (lf 1695936) (lf 2617548835) (lf 2617548835)) (lf 12953575585) (lf 105785658223678075989245982)) (node (node (lf 10805715081) (lf 3309867) (lf 10805715081) (lf 10805715081)) (lf 96768366002312) (lf 119311039013063) (lf 128108608413863)) (node (node (lf 47830836387863) (lf 3359067) (lf 47830836387863) (lf 47830836387863)) (lf 26941055115281) (lf 5704933395) (lf 139104396091621)) (node (node (lf 1286173) (lf 13422878792) (lf 1286173) (lf 1286173)) (lf 1107986125593821334) (lf 119311441666201) (lf 16712130791))) (node (node (node (lf 84122371432581) (lf 3522821) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528357437477) (lf 1966275) (lf 55528357437477) (lf 55528357437477)) (lf 42336097181701) (lf 15101305049)) (node (node (lf 10403094675) (lf 3522871) (lf 10403094675) (lf 10403094675)) (lf 102816082665643) (lf 12175328519692063703106) (lf 136904835916005)) (node (node (lf 6715326495144419672198) (lf 3539301) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132504104607889) (lf 12544200349672429731860) (lf 132507192090855)) (node (node (lf 8117414157133615939732) (lf 116558433779736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9224227824150619963546) (lf 1794139) (lf 8389615707))) (node (node (node (lf 24740957921293) (lf 3227925) (lf 24740957921293) (lf 24740957921293)) (node (lf 56628540203047) (lf 2031823) (lf 56628540203047) (lf 56628540203047)) (lf 125908377247941) (lf 8634112179769926238370)) (node (node (lf 46730922074117) (lf 3375433) (lf 46730922074117) (lf 46730922074117)) (lf 59926672416805) (lf 14027432133) (lf 136905372803241)) (node (node (lf 84628054252200188107210760) (lf 3342703) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12282388627) (lf 1761367) (lf 16175145137)) (node (node (lf 12819112095) (lf 117659019165736) (lf 12819112095) (lf 12819112095)) (lf 103915996946589) (lf 9224371956933029675162) (lf 1711436586065690716))))) (node (node (node (node (node (lf 1106053) (lf 16980484285) (lf 1106053) (lf 1106053)) (node (lf 12819095703) (lf 12886310956) (lf 12819095703) (lf 12819095703)) (lf 9298010295745849426076) (lf 68725718605909)) (node (node (lf 9887797121271134814221) (lf 3375385) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 100617059377319) (lf 138552693194836) (lf 100617059377319) (lf 100617059377319)) (lf 8412634141899923931268) (lf 59930162520101)) (node (node (lf 46732801122309) (lf 3539273) (lf 46732801122309) (lf 46732801122309)) (lf 97318390292621) (lf 15906611405) (lf 1925227)) (node (node (lf 119307817394327) (lf 3539315) (lf 119307817394327) (lf 119307817394327)) (lf 1387139475112869908) (lf 103367511432038939215052822) (lf 974931))) (node (node (node (lf 78582687194285503361908741) (lf 17114603713) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 106113677910169) (lf 16107618358) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117047) (lf 139103053717661)) (node (node (lf 1140957193) (lf 3178785) (lf 1140957193) (lf 1140957193)) (node (lf 57727112241161) (lf 2031856) (lf 57727112241161) (lf 57727112241161)) (lf 57729796874309) (lf 129757943210180)) (node (node (lf 117110136348821) (lf 3391829) (lf 117110136348821) (lf 117110136348821)) (lf 7449600047) (lf 12396576851988690042896) (lf 59930565189677)) (node (node (lf 102815008792731) (lf 3473791) (lf 102815008792731) (lf 102815008792731)) (lf 93696104703966975552176150) (lf 53332287332425) (lf 1859795))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 13745036271621) (lf 13745036271621)) (node (lf 11476983971) (lf 15436611686) (lf 11476983971) (lf 11476983971)) (lf 565315) (lf 9371954918371161129118)) (node (node (lf 14027202705) (lf 3375413) (lf 14027202705) (lf 14027202705)) (lf 127555161366664) (lf 128106595131529) (lf 8781695141208057757862)) (node (node (lf 84023517438318590189256710) (lf 3408225) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030849705) (lf 14698586323) (lf 139104127393965)) (node (node (lf 10478164982626875768844) (lf 1966087) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 31339638497305) (lf 136903762026697) (lf 17114783927))) (node (node (node (lf 110512261111941) (lf 3195149) (lf 110512261111941) (lf 110512261111941)) (node (lf 55528894341157) (lf 13893173320) (lf 55528894341157) (lf 55528894341157)) (lf 46734412128261) (lf 6913040483)) (node (node (lf 1220629) (lf 3522875) (lf 1220629) (lf 1220629)) (lf 102816082649251) (lf 1925315) (lf 132506789404841)) (node (node (lf 31337759301653) (lf 3506535) (lf 31337759301653) (lf 31337759301653)) (lf 3557187603) (lf 121510330785989) (lf 8855513644349823500462)) (node (node (lf 2214846487) (lf 138548666662936) (lf 2214846487) (lf 2214846487)) (lf 106115557187741) (lf 6107586587) (lf 8255266875)))) (node (node (node (node (lf 1204359) (lf 69827243663423) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 12886376500) (lf 1318945) (lf 1318945)) (lf 34638576148511) (lf 53332555767837)) (node (node (lf 112711552966797) (lf 3490073) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005338427555) (lf 16644751446) (lf 127005338427555) (lf 127005338427555)) (lf 98530627489893313900199942) (lf 57731139018789)) (node (node (lf 117108257235091) (lf 3260747) (lf 117108257235091) (lf 117108257235091)) (lf 846773498580123788) (lf 663631) (lf 7449960491)) (node (node (lf 972865490711134356) (lf 3219847) (lf 972865490711134356) (lf 972865490711134356)) (lf 12617949362) (lf 8191327264458147414166) (lf 1007667))) (node (node (node (lf 13221601413) (lf 16980517057) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454621) (lf 16107651130) (lf 123708011454621) (lf 123708011454621)) (lf 140200551866527) (lf 9298167940976408625308)) (node (node (lf 5435957257) (lf 3326247) (lf 5435957257) (lf 5435957257)) (node (lf 57728185999369) (lf 17047683198) (lf 57728185999369) (lf 57728185999369)) (lf 99135754527527676485877828) (lf 61029808365639)) (node (node (lf 7822230220957885309074) (lf 3539285) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11745452199) (lf 123709085524113) (lf 59930162339885)) (node (node (lf 120409073885339) (lf 10201653272) (lf 120409073885339) (lf 120409073885339)) (lf 100617327796375) (lf 123709622509781) (lf 2023543))) (node (node (node (lf 40134925950981) (lf 3326211) (lf 40134925950981) (lf 40134925950981)) (node (lf 29139809902627) (lf 17047224446) (lf 29139809902627) (lf 29139809902627)) (lf 1614019) (lf 53332690051153)) (node (node (lf 1812111379) (lf 3506485) (lf 1812111379) (lf 1812111379)) (lf 58826892337187) (lf 8560262138234951729288) (lf 1908841)) (node (node (lf 118207768879251) (lf 3539297) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833321) (lf 14698569875) (lf 9298226494919463764140)) (node (node (lf 121506572230805) (lf 16912539772) (lf 121506572230805) (lf 121506572230805)) (lf 11585104751532957909018) (lf 123709622395033) (lf 9372063017957162926262))) (node (node (node (lf 110512261243017) (lf 3244303) (lf 110512261243017) (lf 110512261243017)) (node (lf 30239321546787) (lf 16107765832) (lf 30239321546787) (lf 30239321546787)) (lf 97926681079912863791333380) (lf 106993846205060452603936802)) (node (node (lf 29139004465171) (lf 3547567) (lf 29139004465171) (lf 29139004465171)) (lf 1053937981860438178) (lf 6241787981) (lf 136905372803301)) (node (node (lf 31337759285257) (lf 3359083) (lf 31337759285257) (lf 31337759285257)) (lf 3959840803) (lf 119311307415701) (lf 16175194345)) (node (node (lf 4228112411) (lf 13087506460) (lf 4228112411) (lf 4228112411)) (lf 139100906021045) (lf 16846135515) (lf 17114816747)))) (node (node (node (node (lf 1597603) (lf 115457101795695841518534718) (lf 1597603) (lf 1597603)) (node (lf 18143888220177) (lf 16644472884) (lf 18143888220177) (lf 18143888220177)) (lf 69823216672815) (lf 68725718556749)) (node (node (lf 9961593105864873607174) (lf 3244315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8486285992611741450374) (lf 16107962464) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7896134315035445444742) (lf 13134550210374361710628)) (node (node (lf 86321931657349) (lf 3178833) (lf 86321931657349) (lf 86321931657349)) (lf 1062952877763674252) (lf 1712335) (lf 16846266603)) (node (node (lf 1269787) (lf 3441021) (lf 1269787) (lf 1269787)) (lf 12617949332) (lf 9076798001593970114710) (lf 13651140118577370775602))) (node (node (node (lf 188423) (lf 16711950529) (lf 188423) (lf 188423)) (node (lf 8265006124671624773776) (lf 1597632) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9371810785588483047582) (lf 69825498701911)) (node (node (lf 82209907429036952849055752) (lf 3522857) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 89464347826477860678565896) (lf 99135754527527676485861384) (lf 108203214755541699262988326)) (node (node (lf 30238247673875) (lf 3473751) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 1728595) (lf 132507057873069)) (node (node (lf 120409073868947) (lf 1572871) (lf 120409073868947) (lf 120409073868947)) (lf 855784546461073558) (lf 136904298930391) (lf 7986798679))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 55528894275619) (lf 14362894422) (lf 55528894275619) (lf 55528894275619)) (lf 1613893) (lf 12986944728738600452128)) (node (node (lf 5570256915) (lf 3424567) (lf 5570256915) (lf 5570256915)) (lf 10994736874783114616866) (lf 876621) (lf 57731139051561)) (node (node (lf 100615985488019) (lf 3424613) (lf 100615985488019) (lf 100615985488019)) (lf 106114751733905) (lf 51132995624981) (lf 69826438291503)) (node (node (lf 121508719730829) (lf 10201096216) (lf 121508719730829) (lf 121508719730829)) (lf 7010609527555859234970) (lf 8265118743802991411352) (lf 2056315))) (node (node (node (lf 7379454317793297612932) (lf 3490065) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 56628540153895) (lf 1966159) (lf 56628540153895) (lf 56628540153895)) (lf 125908377215173) (lf 15772475619)) (node (node (lf 29139004497941) (lf 3162439) (lf 29139004497941) (lf 29139004497941)) (lf 1417261) (lf 7315628109) (lf 136904835899561)) (node (node (lf 84628054144109948558278664) (lf 3244399) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12148170899) (lf 972894631594852500) (lf 16175177937)) (node (node (lf 86441664369572614550798358) (lf 12886278184) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472885) (lf 14967070875) (lf 16846119099)))) (node (node (node (node (lf 1409392645) (lf 17114833089) (lf 1409392645) (lf 1409392645)) (node (lf 10625473221738958618640) (lf 116560447045686) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115691405487) (lf 139103053766869)) (node (node (lf 1433759) (lf 3375389) (lf 1433759) (lf 1433759)) (node (lf 57727112241189) (lf 16108011622) (lf 57727112241189) (lf 57727112241189)) (lf 44535120453701) (lf 1062977070778040516)) (node (node (lf 117108257235077) (lf 3227987) (lf 117108257235077) (lf 117108257235077)) (lf 4228259887) (lf 1712209) (lf 16846250155)) (node (node (lf 10404368998033204142098) (lf 3359103) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307581975) (lf 48934106603545) (lf 2023603))) (node (node (node (lf 1237127) (lf 3162371) (lf 1237127) (lf 1237127)) (node (lf 2885984291) (lf 14228652116) (lf 2885984291) (lf 2885984291)) (lf 12953559217) (lf 140202699612375)) (node (node (lf 11879456905) (lf 3326251) (lf 11879456905) (lf 11879456905)) (lf 127555161366694) (lf 119310502125705) (lf 131407143526599)) (node (node (lf 47832447000599) (lf 3162463) (lf 47832447000599) (lf 47832447000599)) (lf 1369121227842879504) (lf 6107619411) (lf 132507057823949)) (node (node (lf 18143888236565) (lf 1695879) (lf 18143888236565) (lf 18143888236565)) (lf 1107989974220062870) (lf 136903762043033) (lf 16712130775))) (node (node (node (lf 92918464454789) (lf 3547567) (lf 92918464454789) (lf 92918464454789)) (node (lf 29139809902597) (lf 2031683) (lf 29139809902597) (lf 29139809902597)) (lf 55531042054213) (lf 15101304993)) (node (node (lf 10403111059) (lf 3211577) (lf 10403111059) (lf 10403111059)) (lf 129204361732267) (lf 1679555) (lf 128108608659657)) (node (node (lf 7895918115861830975622) (lf 3359079) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1466419) (lf 12544182333624451366932) (lf 140203907735783)) (node (node (lf 8117414157133615939724) (lf 117657945423896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9224218816401005428890) (lf 6241869907) (lf 8389615675))) (node (node (node (lf 42334217707533) (lf 3211543) (lf 42334217707533) (lf 42334217707533)) (node (lf 88859811084653856798556166) (lf 117661971955796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111747289221) (lf 1876069)) (node (node (lf 46732801155093) (lf 3408201) (lf 46732801155093) (lf 46732801155093)) (lf 59926672416781) (lf 14832771277) (lf 132506789159081)) (node (node (lf 84628054252200188107194376) (lf 3482023) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12550824099) (lf 47834326425623) (lf 16174948529)) (node (node (lf 14966595743) (lf 123156577386536) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 1810525) (lf 208915598884972))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5fc57e88c89853199c3698bf118521a5263dc17f15fe0e1a63cc361074d31de3ce857298eb15142d8857498e7149425a4b67877a0eec1998b6698e3164425f859698df31745c3880098db1fd45f44c6b872631a63d5857698cf0fd41cb4c658f1e1e4c4018c6392b21a52630c5d30e02317e03784ce98bb18342ae4c5b8f1a157262cc3610709315e09d8137159131561308c2786c20e22493c45f184d2326464892718a70e245b1c7950ab922d65b188b498a3200c627cb870ab931361418b2a989704fc3dd83a498931bdc3514c47891a1ada622c3510682028a621c2190cb52e063fe895997022562609c3f3071d22462d68c12911f2da4447488b9316222a42fc85f112121b6436809698832bfc0bf4c3f82420e4261ec57908ae12ca42bc857116930ee0a780e498730a2c1dc4c378a0a1a9261ac6db0d4130ce07c8c12986304d420583ba985f05641de490d921a1372616c2c9079930ae57e8926985325544594c278cce1a4a612c7a30f32308e0aa85929843174c3ea4c0381be300a60fc5bf0fa930760828c1b8c1e305a60cc6970f22157a60bc5a708be158a60ac1550775304e10c805702fd304637086a0981f03fc2af4c0d830a0af2605c2830771243e23e86a490971374425890e9813023c18c4c0784e610341d14c05865e091c17a4c03840206ea600c94d111d2ffe23d86a290a7232c466885310ae265c4ac88030f161a525fec36315d12fee5ef82c30d421a8c281802b09092fe60aa83bc97ef19c43e484950dbe1b225fac7b904ee0e8a5f9c6950f161ffa5f8c6d304ee0ac25f6c7ad07c2151c5f64bef87b20f5c3fb8bed840206e25f5c2770daa0aca5f1c61f17c524c64d0893097d30de420e83da97cf0f8c5a548eb90e225e44754be58186028a43dc005021220fc4c6887a97c7151c2bc4be18ce211dc36f86a297bf120c3514bdd8eba19dc3614bdb82a2028a57ccaf911c12f6656b8bca933f267c4d088c697af1c6c3d64bd5868e028a5e9c7350ce61a7a5e8c11f0aed2f3e0328479099d24261ae834901452106420890909b92f360aa84950b252f2e3ec87fe97930d8c1c58ad70ffd2f1e4c58996978b14e42c14bc38fca0f325e0c7890f1e20525dfca1704c22a725ddc60d17752ef63cc87d49777216c1c5878f0f2a20042b08b87932e24a64c5892890b7232c467885310b6265c4968b86846f07ec11b4bb98f6a10441d24bb78f1e20025d5cbab0146069c21583da97570b745d54bb588ee1a7a5d9c4950b2d2ec60d58b44975f19d43504bad921613725d5c42907b1228642d88a0885f1f1c1dd442d885a10bc0514ba985c20f7a5b9c41f16e52e9e31b8814972b07e40fec3db07be07f45ca4ba5962a26425d1c41d07752e863808b9a973f0a1c0514b9d95ee157a5cdc7c10fa92e6657b838a972f0e041bf8018972b0cc40514b938ce21a7a5c8c28b05852e3e1ff838e971b12543e4859297171f6439687fe97131f7c4004b878ac21e344004b858f7a1efc24d46638f361a8211bc663046d2e0e3cc83da91830c1446087fe970325fc4cc4b7f86960b1a5bec4770d452dee00c8b79889e11442674b7787122dd6562869696e710840514b7192b225fc4954b6f850e2d965b2842316db1e7c1df4b6b85060dec1db4b69929a266a195c32b16cf07f40514b6588460eda5b1c8571199228e42f88a2918326644bf88c096c30d140514955932a25525afc375071d2d762a385748913134426784fd09112d6e429894896b318540e34b478f4e19d45a3857696af18644014b5590fe22564c7889496a704545a24b5186ee04341c84b4f969e0d2c1a78a48969f281c1ac8a08969b172408781909173263c45c4b4b86e60e3a52aca5500312d262e985c915092d1e0878018968b152407249579316255a5a1c9f7140220d45014b418f7e1f5259fc5d30b7a2a3a59ec6f905852cee58a894496731ea43514b37959a22c259ac6750d452cce2088814966305e4469c8d31342221a597c09709ba21b44c7890a965b13a43164b2b87720ef4103815e96531e7c1c94b2788ae15da592c7a70aca1a8a4a5c94d12952c8e2e587d4964319544c9c993132a251a58fc5450b252c76537883514712c6e1bb81150721258e4c589629633120c2bc48dd90be237258bc6f70d412c564d0899e96270dc41dd4b118a921eb2587c6710dc21b12430c63710c224c42c14b0d8c6e1952585c9a511af262c46b4b0986e20a2c1dc86c90d9619dc19b8768960f2694582c98b12692c0e2a387ac91a3217c4684b018a8a163257fc8c915fb26544444afb8e461ffa4c0c7971002260457cc9a113212bde56a88ce95eb043c2a4857495e718644004af193021e5a577c12707292bb6045831890eb23ec428c09710a221d2575c6150ca92ba612c838495cf022c0644ae584ce0e12571c24705312b863778adf8e821a8256ec35b00d20b1256dc26107092b662df8a6895af2aec4cb4ad590b624b2569c363070d2b464ca8992959f1ee4333825d04ee1a5435a895312bf26844af4acd9342234a565c1c7038a02040cd81991593001404b8843131e21b2423c005108b211c4224ac78d2a2b164668ac392fe2562560c361070d2afe4ca8926957b001426e88451312243255dc85311952ae63ef87fe956f26544644ab58dce0a2c16244e789ce0062559c4770ae5) (ReplayFast.packedGroup 6 0x25be3e58b0892db0fc45ca40a18fbe2f2204ec09d014125963dd8bce8033272400c4951938a25924a6c9cf12a1250e4d7894c927f27344a1493d936a24fa49cc9b91279248e4e08a549243270c49c491f9362248a476c9d11241191e4d9891e8a6726f447644eb937e13aa228c04308a1146628c85328937010432344998a32126a24bc519092d124e28c84988893144422444918a221242247c511091d1126224849289231124248448f8892123a275c9bb09d5005e00b84ea801b00342754015802a13aa00cca5d0031259652c801892a3298c00c494d93b200624a1ca61003124fe50e8018927b28dc00c493994ae0062491c9ef003124865328018923f27e400c48ed94a20062272c4e500311146228801888a7114c00c44df89be0062227c44f0031115622a8018909f23b442748bf91da22fa457c8ed115d2276476889c910b23b4442486991da21a2432c8ed10c913764a184dc812f250c04b40059286001244dc943113521264bc88488a8726242a14915931225b2440c989110121f64c4887c91f3262447c4911931e2eb2421c98f1085219e4c7886690bb263442e4905931a25ca449c98d112523de4c6893e91df263447b41f791de07da013c8ef004d22de47788b6918723bc46148a593162292437c98b10dd24064c5890090f3265443c48e3932a238a05bc94d016d21364a6884c9207253449c48ad929a241227dc97f09f521ae4bf886a90ab25fc42a48ab92fe2592454c97f12051c464d087108bd326842f442459342091206cc9a101b11e5e4c38796914b26143cb487993061e5a388c96f0e2119be4a8866e8bd324f42f44543923e150a43bc9230a8521ce490854289f7245427d44dd92221372122c8a9048921be455824490d722b412241f7914a07da06cc87901b102de43b80b6812f21cc04b485d90d6025a42cc86f012d009e42e802690ab2154013484d90b2009a002c84d000921264248004909f213c0024c338b42337a5cbc4e5172d2fee01b8c56975700345fd4b9586f22eaa485c51512152de62d38c32814302845ca4b4788aa2d1a244cb7909112b3e3698ace979f167c6864bb9844633425b4c41d16d12e3e37f8c96970b17245e74237818a08da59ec36917712c4e0378b3c828b00dc0a2427f807209fa2a1c44b0a8519be226866e8eb714543ad45278a1e149a237c44708dd1d6628a87588c7b144c31e4471888e11c2236c44708d9016e01a805a80b300d402c44938076124a248c03b0921123e01d848e829300dc0a44147806e051a571c7c116251d9e1ba8b8e8a6711445c24485889e121203ac03d00e901c601e807080e700f403945178a2e14ca29ac5170a69057e01f815e82c300fc0b0415d807e0572323c32f15c50a5e02082968a3b14743b3429580820a5214cc0410531146e28d86468aa3114c2a84487889e121a3b2c51d0ec91da628e87688cfb115433e46458a361912324c51b0c91190e28d86428937114424d449788a2125a3b5c51d0ed51266228849880ef00f403b4c8b807a322a689c6670d69344662d88009a1f1f2424a86c29a1b14e409f858298bf125462f43dd87ba025a651c619194521c6438841a9a171e6c352484390860012684c05f0579341e47189951345341622f84b29a0709dc1594d0185c60c42473c99d079e238647788e68657268447040c381860caa67fc675049533f60ac83ba99f7291413089f695e32684578434386aa0d0c0514cf985c20f6267bc7f507b133d60a5854f01c92b9e0358ae699e7041c422c19f000a211444b490b89ba1d64485898f12e933c63e6815b077533be5b1838699db141c284831499d7313c4004ce98f4e1e8c3904ce786f21fd417283d899cb098454d4ce383720f6a670cccd0ab5229e453809699bf194c24f8580843f025c10f88a790d626344534cdd8e821a9a651c105194516562088aaa8b1f163c3ce859499b71f6440048eb8f9212542ca487191d6025a1eec97910e10f5e1ee87a507ad33661b08bf4972f17c466b81d9011a2e5a66bc5ef0be20f6a573c53115cd335604581d899a71f641b08ca299a3042c0a5818e999f0e2445ac8b5056133363c885590d2d332e0a78590999314e42ae4cc780561a8a662c26d057d330e28e85190d952e7e1dd83b902a22e7a660c155031d32de2458cb6997f0a1c1dc48cb8fb2232a430c861132132f62058753102517b62f685eb0b1913fe28084ff099132ee08b81949973109421180a2996f115c2644cb58082010c3654b6186c22ba2219c35716c110c62188433014532ce0aa8192996301a40644b6986f20f9c1ed492d925a2da44024caf90021e342ad4cad8a721612655c72d153532a627486288c5f1bc434f462b8c5e13843154ca780ce0b0a652c7890f0e321a651c8cb070d2f1e09a85909197232c5e38800994304d43188590993f1f343d64c9d85c20c3a64dc2e1049532660d581dc992f0d6c03682c4992b0d8c1c546338a7e18cc2c04c938fb2205241fc98d107e0012479c98911e5324603782c490c7262443144af895e1604647c93111f92d6e32a893596b624d2646c5930b2a152c3234a2b95261eec5154c8b817a00a40c58072991316cc2c84c87870e321657b855c99071f7c640c6151001244e48984dc98ff0e1c57f817498f716a407f8c7a98fb1f5457ec6fb107923262d480ff0c1a)) (q (ReplayFast.packedGroup 6 0x2c02716c5290a192dc622f86d7182e2dc434d4bd5865e2f52715c26b071133e61bf8cf89c530e040d583da97ab091c177435b86b62f52713c37307d60e3a5d1c37107712e761bc8ba292b70f1c130895b0f261e445ce838892b709844ad4e259802252c0bc8ca10ca9388e45588d89c4315cc70fc5751c3b00c42434e1b809603d40bf4e198f1e204a5edccb907720eec1498bda9ba31c9c6e84e178a7e150455e4e158f9a055458f4e1386f60df42274e1186d60db44214e0f88ee1a8c706c7a70aed2d6e2d48b5b12c927ae1fa89ea9117222c4a44e0b95d20964466885717d53826700872d158626643ff4e078f6618dc4084d718f6624c458a85811ae22042702c3c51bb5361e2d3860d1002265c4ab89291322117c36b8c171bf237c42ad872b0e4a1e543c3853d199a244c6c38263109d375e07c86191bae2bca6cdcd9b1c072b5c5c44e018e5a359a6ffc3f5072137f63de86c90d8637ee19a8294985730ac0bd4df988be1b5c6fbc6930f22156a6fac3cf01a637ce1e683cf0e1a067c44e89129be314ec3038dd5100137be59c8c129aab1efc6aa4ded82b215345c64deb8b5218346f4cdd70ff9379e1b88392925722a44954de587fa35426f1c3c5143537861bb8375127d377e2cf8cc88423066410881c49bbb183429c87b30c6e31742c181650ca9376e20883691ab22c2c6254dd99202265a6cdc3c71b35103e2d48c5c881b103c2068858914f06744534dd7932e24a42b14dd5932e24a42ad4dd38ce22b7a576c35115d937463348d669b9f18c46494dcd83da067a0fac1e703ea195245cc8b912eb25d43ac49238246044449148c5863a2312579c7df15e5301e1b48c069b4b0da409d8da49b971e4435b4dc9921a19ac4234dc78dca37163e5867905221b126d5cdab088930664aa8abf08d6098c60c4dc38e122cba6e0c411102525c620883d2918b025c19fc8c5067d1cce39984dd12e136fe1e883cd03de067a6dec53b0ab536ee4e38a5b165d36e610a813b02f936de2228cf1188910be213842e9b6b07b41e74db380ae12d26d8c50f0a26194a49ec377127936be22584470ab5365e3358d969b5b19c436f86a09ae735cc2af8b2e97671f245d94dab95da32e26d4c19f079d2e0e1d18b830749369e33a86a491ef23c447b863c9b4b103c1d24da38ea61c826d0c6311029367e19e82b6842f014410b817e9b3b29e400b800d002a00626cdc363192d366620c841710d9365e12886949b2b180432a4d9386e20e426c8c4ef09da158a6c7c45308aa1eb26c6c53b15e1157e22584470abd352e3e486df1a95362e31b8148914f14ec30086350bd107ae0f481eb1029088645382209b13112c2268af09af31f9431d8d789b0f09443358ccd15e136160e3856300f2115c0194d838ea61b126c0c9a711561aca6bfc123072d35f64178a4a9af714ec300855c9af3105440a462f88ea18ba6bbc7b3151d35d60cb86310bf9256e34b895d12b6234456a83890f2a303a686ca3d1a1935ce01b803502f535766ae85929ae3122c3a986c29adf23e44e1848f07121acc6b6c8ab119935ae33386d30d2935a62938841122d359e12e86949acb1c4c28e4d6381b6057a6b0c5831abf24c44434d5d82b6146c2c64d5b8b5203e4307855c9ab31f945d34d578ce21b743504d558dea16ec3ea4d5388f61a7a6a8c371071d353e36186c9066a1da26a6c4570d2d352e24a867117ee1b0c19a87690e261a826a4c0f3020e2af26a3c8111a8b2c1c2c04d4388be1a5a6a0c6010c16244a69fc5250a42347a5d3c7b3174d34f62dd8d3b8dd21f5269ccd291a5934de42c88f9092134d63dc82770da634c2699c2771a63199c35b4d2f8dae117c60c4d2d955a34ae5268835155134a66828d229a4f080c10585fc972f00345cb4d2593f20e22691ca4b1a4320bc5534d1f8c6a18ec5974d1d80a208740bf4d1b859a19b412240d98a7a04dc06c4d19867a01f41824d178a7a157268ac82d103a293a686c017002a003449c4d05905a33b64148a4899bf20b44ea4cd18246044449f4c9781fe0e1a446c8a91119315e1bb8111072130ee09a8b3c979f1b5c6824bc98e1e001600288bd05ad2d56069819f16aa051a5d6c4110f6a0da41e28b3d07462e0e1398b82972f005c00a893e972b0b2c5644b8384de2fea5b4c26f049a0aca43ac51110ea1122584c6dd0ce2299635186a10a06121205bc07d0a4a02da531c7b50745298610080df02c129761f8808b061d29563d18574868310741f28a59088a0d04622815114a929661a5844494af120c3a4831894ab0de41db83bb0f321f2c1ec82e1052d29461708cf7002d28de1c08cd70c4a06ac00a87f507b528761b0898b070e27e655b88d493df1fdc2fe43d587ca0f5421d831493b3163c2c887c9092527461c0837f09c9273e0878c3a938b06bc3fb8b6893870d941b38846938326f46768315137f14142bc49bd8a0e140c2bc49bb8fee26141ed49b587ca0d041a889a093671e7c5c149b18c6a18dc489884b10e6213c3358af0935f0e042a4814b036203924d0cb730146069c1eb49878be21fdc4c3899586fe0f7a4c7c7a30aed26363d5857893170d841d2498986c20e8a4c3c7f709ca26141c083de8d8f1b1c3cd86ca930b06dc27249838f560dfc4bfc44f0af125e651e82e5001a28f417082e5002a24e24b9c3f1172d) (ReplayFast.packedGroup 6 0x185410c8b209e932b445c54f4781ce37aa7a2cf45148229242d1883314853d1641b8835152e168c5464f4386d210441d54f4193aa20d44f14f3f941e0f0c4ea4f3d82ae0eea79dc7011e7301bc1634f3780da0b1a79ac3dd11322cbc0cf87e7079d3cce3e387cd155e18dc5474f318402057a797c11b0b9215ea169c90d05a62162796c37b05220ef2795c07503253ca60c7802903253c9e4fb8f1f878e2752661c9f7196b0f0450d4c81919e2aec56a89971a212ad630c8dde92df0dec228495b8b561b5c4ad48198d921b1c3b98f22897f0afc05f82c2866f0a2c37587d51e3e206419b83b9076e1ea401f84bf0d911b2e08280f713b90cde37587d50d960a2c19b86bf0d92010c25f46bf85161bac35f8f2317221dcc16246cb85161bac36586c5196a125c3d485d31655206678f86eb0faa0a2c00788190d9612fe25f82c290330a2c1be83b9077a05341038135001e25bc37587d50b32330c40c80e1106620d4414835b156a01144f68a43141e32044ea4f258c2a2c82640c21901ee05dc4448ad1149e29345ebc7d9190103861be83b9066e20641de80e11e462f5c3b44f1f85163c7c617c37d185d3c7e375828b1e3e0b0a791c7a90cee0ee440c87689e430a2c37586cb0d8a162c3d483bc9e3f1bac3ea828b198600f45c8858b077a0edc3d4837b0d8a114402f82bf19721dcc5244b91807a0a2c3758cc30d961b243d087a90cf20ef41dc8d8f040e0cdc02f80a292df1bac3ea828b19860dc41de83b9007e081c78f8b910b161b2c3648819066e1e8433c896f0146363c1ad805f15692e461458371077a00fc37587d5165606245c84f1f85160dc41de80db1bcd12fe25f849696db1ef437587d4876f2db41db4133891a1ecc2d0863702661e2c3c88d4697cb07e45f24f1d80ae16b40bf4f1b86620ccc1254c378a1630da78cc7371a013c5e62d87fc9e2b0ff45774f1384c20d9c07583889e231f6c39287fe8c0b181431a86549b9319a46e443bf86ae0d1465c80a302a20efa5a6c14d16993c3e0aa87cd0b6a2c7a75fcc63171518263048ebe9d570e341c280ef02021e3c1b28bb7108e1ffc304861b1d552f6e3e58bda907f20fc478846c9e1b05440c94f0b832a07ec0c84f098aea15cc073845716ea0e32783c321063a1ad2782c257108d3c0e130869a9ba71b6c6e942f586320c3c39b82f49df308b477c4f018eba19dc6874eff86b20afa77ec75d0cee1b1277dc34f18113be611280a28a1307740ec8509012137ee3388bf71bf6343a77bc4951c293bd605780ab0cb128c671e8a309de7372c2c04ef1872600a40394eef8b661f52776c5450b6615d2775c7db0e521ffa774c60d0b5232126b0c2150c7235840be4ee784e609bc5644ee584120572759c3871d66200269ec7bd1a793b8e566895f074e1adc09a848b0b253b863dc813f0b4a123477085850f2a1e441d38e230d6d3b863dc893b126e237445583a70f261ada72dc3c51cb53b7e2d4860d0ca93b76708886c9677205459d86549db715142d987bf1c5e2c7c73c82090aea3b662f5851a9daf1c941288abc9dab05ec769c0ed01fa210a768ce11074d3b3e58a8e069d9b1efc7484eb78fba18cc75b88009d971bdc3ea4ec98ce219d414c4ec784563b1608d818e9d871e742bb4ec18c063afe3ee88009d7b20043ff84f70c06243275dc40b041e111275cc7bd0dba1f52722c9910f22391275bcad112653a2674486529d6b1d4c7034eb381ce17fc2ba4eb181f6270a757c86d10b2210c4e180eb070d3ab63c587fc990b03fc642899d132e23444948cee990b03fc5db8801192e1e346424eab8e4a24324adc45f12b537fe1b88dfe8acb159470987ac9d531c04753c5c70fa93a9629c8c6f8c1a31ba647cc8f09653a8e29c80ff18b92c8659088009d432c546494e9f80123a6474d898d16553a764c988009d3700a41614e9980560b0a74bc71905e93a5610c8aea8d971bac3654e93895205bc2b14e259c4a266a495c92b096d3a462dd8e329d1f2e945e54e8d929630cc2ad4e8b8ffa264c3294e89926a160221ac3bd066610d2743c1211c7538f671e8a2c9d0b1bec3ea4e838dd21ef43ea4e8192b2201259ac6ef166939fe1f98d509cfb0d3c15f4e7b9c8e161a3cbc79715e22344492899107161584348880296632cc44c54e798b26163410480db02b9397646d88d71206269472e4e778b1e164c64687ab041633c273ac4990b76124a737c58b0d911f863f08e6e9ce714e42c04e718a8a15ca737c7e3165d39b608c83909cd7047c2bb8e698056064230fc61f0ae9399e3f188109ccb11e45e84e63827e168c62587950b0539863c886989cbf03dc4484d6b84c235aa72ec5830f1a2e9a72dc7950f0e2e0a6a4c6010c1635224b1c36115b504ce359896712c6240c4d285810f1a381a097c12f001204ca469c3a711a605ea72cc60f1caf14e42ae85811cab2afc499495b81fe256a729c4830d4d39462c18d5f02f1393e33a8b7c9c9b0fdc1c74e4b843205e2724c5010d4d391e48189669c770e4c635837706ea38ea722c95f0d6d390e09a863113b139063d585749c7f17242bb4e3d906a28ba71dc483089d38e61f083d907ce06e271bc8a5132d38d61d383a3109207cc44181469c6316a47184e338e021f52718c36101fe0f0c62e8af7070d313e07c8619189e2bca717c7bf0b66))) (q (q (ReplayFast.packedGroup 6 0x290472a8a3f0fb23e9424b8a3d0dfa00245338a4714ea05ac7bf848317be1a9c66e84090cca1e843d387a90ce61c8c39f8579001a2f547d485ff0bba17c41ef850f0a4214947be8e3d0826105451a89b7140e201459789910e231d54168871082d720d47b186fd02de284c7d284971f36293c4148a4d147220cc52185ad1482395451f800914ce291c31b87b30f8229140b58a738bfe29ca53ac8351ec61bf40b78a131f4a125c7cd8a4f1052293451c8833148616b45208e55147e00245338a470c6e1f0474f8e99057e17fc3bc86a7148a29ce0b488de94cf1f041458b910585237e3ec86370f66123436886670b0e24cc49b8ad111561ff435b872d04da39f450341698fb205a4590416b94823e9474f826d0516291c24686d10cce1adc4b388ad120616042c3853702d630f2299c16f10661bf45098b9b1de2175c7e085331bcd19f633e88df0ff22c446c748df89c6139c24385490af119f63d3867d0af2138c2434533822a3dda0b7c7c10dfa3bbc7ac8829106a293441a8f9b149e1bf43e08f63106620d4509816f0816302c2998a3d1f4a290c51c8a670776237c7dc4a678c1a16b43ec87a9141e200407f89971252305c2b18a4512a3115c35148df88160ee4678828706b63e6405145338f8205bc2058c0b0fb220cc37e8a1306e22b8c7d18cf102b214cc5338a7311be2542533cf770c1a1f041b88fa30dfa3f3c6f3877906b600c440086a7132e3e7453a45338f820dc47d186fd14ce14cc46fc35b1f9d05be41a8a1302de28e23b9c631167505be4198f5d0fb218340b789a307932b44400416f8fb21f0437e8a130ee61d4c790816f001e15340ac84930b2e18c440a81738f623e220b7c6fd0ee61d4c79085151ec61f643e08eef106a284c7c387b10eae1d5440a816f06f60a0c0b98011147a0d6c15f416f8c6a1f6441988290dfa0f2449c801b0c6a18342d587d9146a26dc50788df169e281c69f816f058e00ac66e48df81fe16ac7cb880119d6094c4cb853d108e24a448684590ac50f261cc829b070628d41e48f7711be3f3c4888de7169e11643988f469de30dc477847738fb220d437e88130f621dcc7908f889de30a0c25f8ef09f9b15340ac85968ee71ec43b98fcd148d3f3e6f38029058d3f3637e8fcb85160afa7e4c773057d3c863e08f210fa93f1e29286589f8b0fc40d581e0988f1b443338c469f873c4475e4fc18252379a7dfc6fd0f7a1f546ab86710ef21db439f86a3058e1b0c01584970b6612127dec2c705860d1c3bc8baf05312ce6014802b16720e4a7ddc525096d3ece22d846315793bc677882c282e70ef410383b882df293451c8a451486291c51f845f0c1a1b440b9865b128e252455f8901182e05bc25b417388be05cc0b68fb29f73056449c4fb78fb220427dac82114913ece4958c168aa315443d64df79006265c49489571bed3ec6133838a9d03183474089269f5f1eac1c94caf957e2b446574f7f97be120c7bf86731f5b1894310800c9f5715dc2ba84570bfe3a043494fa99f3e27b27d3c5770aea14042434fa5801e001c00889389f4700fc02083bc9f430ddc08883929f3f086430a865b132620127cec929182e039c1c94f9b901a3d82723c7b70f161e3435b8e470b0931361bd8c4c9f33017c1634c0b86f6302a7bfcbdf024a3d563d385789b97152406d8578998b372c2c24a139ec2284c3ec8f8e94273d046628a131efd3a462d18e5494273d045098f551f1e1f047548e91147d3e5e07f8f919f2233aa748c5a90f8239547488a409eab284c7a08cc51f1a3e5c2d488350f823a447aa4c6d8b520d8c6364f978f823aa47ac4f858a3e01142664f3181be3cc27aaca1501fe3a945464c6d81fe18347c24a1394261f046364a139e82331450988371e7d31b67aa8f5c93430de420e83e707760ee414382831f260d2c1ab80a31342080463682ee9eab1c047aa4f9580ce0b1a72ac7b30c6e39527adc4111ab13d361f68390925b03e430c892d0ab93d1607c861919d533167668f971ec23e3c7b987b31eba18dc662883513aa3d1472a8f591e9a3aa272ac5391f2a05b40b48e5518b933167b98f5d1ec23e3c3ec87fb101a3e5c76689e3107a3d145f38e3d198a2a0c7ad8f5f0822289a662cbe71c7a1c042e38ea917361e7c513838f1ea610fc6624f5f8b363d7c6f34f958b4618347ca4f979d9a3dba7cac655128a251c4988abf178a059c6ef4f9387ce3be42224f918f2a3e127c7cf8b1f1b20d44168aa89f1729244148a4c9f132a7c7c3c835148d3e16640838a9f0716a431b8ea31cab39545e24f81942a20d45074f7f9e7e20d47a74f7d8fb22e9c4d18ad10ff93dee51f882d150d3de6522883515353dde49c883500313dd62ba8573022a113a7b9c8371ee320cc5244f6f94823db641a8a8c94470cc41774a1394260f0c5114f6b91a232527b4c63b10293d9e3fe899712ae1a642ac89809ecb17fc10786549ec720d44ea4f619ea229244108a4e9ea3208c7a84f5f81ce3a927aeca43106a2a5a7adc7b30fb218dc3068ba71676268c0b68abf1bbd3d6651f8f57906a2a0a7aac5cd0fa93d4e3d9813f08223d0c5858ba69e7b0df465c8f3c9e7f3cfc50d4f3d9e7a028a447c88f02ed3d4641a8aaa9e9f289c1e18a149e9b1efc5208833148618dc3cf839301ce20a452687d91d4a28fc09389ed1e97) (ReplayFast.packedGroup 6 0x874028817c9fcf025c4bd42eb883e0bac1ec4fe58e5a117c6fb4fe38e6e0c427f0c7a90e413f7e55f8ad11e2d3f7655f8c529fb31cb41338fd8932b1fd44ca4fdb8e6a1a827ecc7df192a2b5c4014fd7906a28a27eac7f7035e0f6a67bc71919ed3f4e116808903c53f461ba839099971534665414987ba220c0a44fcf8e5618444024fcd8c3214e42ce8cea9f93363c27384e50ff13f0637d8ea69f67097c127884699370dfc33c8c9a9f5b15d47d68fa69ea715145808e7904123e9c004815c9adb1b4c33387b904ee31546b686b69b0709b46c14f3d835e078279ac2e50e6e1d743904c878c1e041429c859b190d3c860d789ee9dbb1e9c34f4e6d976a11dc2e48e0c9c1701a40c64d898f3e39b2289cd890a2515963de8564979b0f047054a5788fe295a446c05311192f163e68bcc93631bac79049638782258a06cc0ed01b106de00781b6866f1f2c19b47518c1a1f644008991162a381c2cd89310a721ecc31b89971252156c4cd894b18662e9c1938bc503e6145401b86550ca602cc276885d122e149a3a5c74b09c61d42289c51313612e0e1e28b829c170d847054ddd8b36377252bc02f14ad00d601a8edc911b16b44464f13888e3eca69fc5131a7d20663e588189d031b447404b3187862cc2773c0391dcd396e2258e5a9cc71eec7314d478f66351a68fc5131a3d34961e18d2494eb1e9c53a4ea58fca3d4a749c00f1e79385e2cd8ea4895b12b4749483f888e20fa6ddc44b1c2d357653b8dba994f1f346ae40b7843602da528c37f14a12d9e7d18b669757329c5d54bcd8b7a2f3277dc3c71e2513f600884fc9d471d0c77d4dfb8dbe37ea6f8c5a91d4531561e08c54914f1f746f847e98fd2229a68dc36f1a3503661b680d893070e044c14d018e723402684c3c51e6906de3fb81b6869b0d346844c3d8f3e30f2493c6d1124d3efe37c8f949e871ed47a1467d82c619f2611c7cd184530d63388c348c5f1cfc3174aed87f22bb243ac03b10e9273e2a689ce813b026404e4f338f823cca617c7cd185d3ef63e68fcc9ebb3dcc7ae4d319a62280a780c6e51e01248e0938922972f29f45cb49af821e26ba73ac0431ce9146602185188933010c24c44938086124a14bc247052d3b76028804b1db934961b080ff1a4a0e9a7dcc0db03253ea609a820f031d3e962448fa1823a0e4a7cec5cb1f392236292821d096a22340be4f9d80121efc3e0879d023e018c7358f999e1605827cbc95f08693e1e05e8074964f039c5934f7d85ca0f7a7b1c4770aed08de037819509a208dc0c84e4b827e168c7254f3584ee3cd2564c7231009013e02a804f15913d2656b88049e8f0264034816103253cfe231826b0d2d3cd636a8ee09c2b2a142a28a8e9447199c3688694937716642d685a10b4e27945478e15150906de0db83810026002427489bb14460f7a6d5c3f91b553bc608989f49ddf0df449f4e9f8f9a29f44e686f91cfa3cf4571893f0f522ffa73ec3571e6d3956092893e9c7b10741bc83b89c3b1f347984ca78df2329a698c3c7142d33c67098b02989b10ec15f4c3d8f560ebc2cb4b91850e0d1415f4b45905a2a8a595c82d1521038636486c70f5203842ebcfa31655159633886c31a9e1c4c6ab44978ce2175c24b86c31a9e1c6c389869f0906159259cc043092d2c4622b87231bd52b8e65c8cf1014512fe25f8073058510a61bc828708520ee253ac5730aea00c406d8454925724ac2ad4a738f561632533c3571f31237e27085eb1dda38742b94779942e0f0c514467d82d229220b6c679050a1b120b4cf9b14261bf441a882910663d8c0b48f3f137228e45278a4d148616b433e8a3f0ef205b452247798dfa3efc7de8b390dfa01cc04d84bf053219d459a86a10e7e12120b6c5ad0c1a1f64400899b129636c44cb89291b5e2644195845f182e37c42ad816d01f203b43ca8b210cb627b431d85210a4a1de45af8d7f18ae3dda3bcc9ed07fa0fb471e89b71436281c2088bc305963cd233ec7d902d6290431b8f4b13da049c7d0839707260ff41f687a906ea38f47bb8bdf0a1e2912299cf491345143e3ec8a1b140e10445c58ba5174d05ae3df8eee82d33d8c4198829106a1bf47cd8a130f8205bc7d28a431482293c5268a39092e16b472a8637147e1f5427e816b0ade143c49c812500520b1c3bc86a7148a27b430a816914ce237c523450f9caa28fc3ec863706fa044c06d83bb08162e9c4d4894b1d2a27b221ac6d11a6105ae3e0816f106a3e9427e8a13092e1bf421a816b148d13f60098c4c886b0a2c7e486c682d73d8c41a816b12723e6c5278829149a284c51c8833148616b40b78a411caa28fc31b8fa5147a1f0437e86a9091a10d452286d102661d4c539854906fa15e4243850309fa13843c0867d06b6055c0d88b44886b3d8c41a8f9b149e20a45268a13147220cc52185ad02de290472a8a3f02d624e42a4837d1f4a28f43e086fd0a6615e423e84350f5a1a843bc87350a1e0b1c00a861500e602e405e85fb03b627b221ac54906fa1e84339801514ea2d141dd81b3130a10d253acf3102ae19242fe450f86fa18dc3d987c10a1d14ce1be86fd0f8220a452688331486395451f87d50c6e1ecc2ff856b0d4e143e3918f7d08160eec09a858712662b44402416b9ec614cc41a8f9b149e20a45268a13147220cc52185ad02de)) (q (ReplayFast.packedGroup 6 0x1a9a24bca3d19ae005400684eb1b1d10a622b857a81c30384525849714061ed451487b115420a2c55386e71dfd05be2b980310ae903863da8b77118a16643d987b101c22a2c2d985b715022a5407f842902de2a8a214c7870f0631ba0b7c7b101c220b452340e1918a125c3d981630f5e05bc2db85cd13fa1bac145883301c105be50280ff0d7e1bac68288c50b3220340b187af194a26c42148a310b1605bc7ae8f8f15a61834640458b851620f45c88f230d92162c62683b6994b03fc46285990f661e1c3c18a8918de2a42502c8c513fe16cc7ac49ff8f663dba35fcd05118a166424b87b30f0e1e0c4fe89ff140a16cc4fd80ff18dd10a61458c2f13621bac1bc84290d7e39ba5bbcfd7143523163d88f89092e2312536c5a90b5629aa462cb6d140220d44fb4497918a17fc7fe849714da0e0c5df83c716ed27c678086e5092a2c0427f85eb172d231624b8a6d153a1ebc65287b115421ecc54787b51452154c70a8aa7209e29c436b8ffd07062efc4e58a7b078e1e143c489f10b3216bc54c88c501ce15e422b90518d2e25744688384918b1b5c02b83c70f0a1e241c488cf119a300442b8ac31a3a05ec0bf82b7056638040f388c4a09f16c47808ded092a2e34580803f0aea15cc01884731c2624fc5cb8679209717d43d64ffd94da416a79aca4b19e320bc55649f18f0a1e242b989f10ae929b624b8ca5078e0a6c7c78cf10f663dbc1c1816b106a3de436789c114da17fc5bb4cf18f661ec45238a4114921b8c0b54b778f12232e4658384968b19dc3fa8f3494db16cc2a287850f123bb42b989f181ce115c5bb4497892e1ec45509051092e1ec4550867114da27c2595c43d077527c64f887b1092e2a8433883c70f061e245058259070a2aec4cb87ff0e461a82536cadf154d28962d88ab293e3125c5568d23092f32943d987b1092e291c5a28a40892f32942a987b30f6220340b187830f5e2cac5128837106a125c5458a950a8a16cc0b58d5514da124c2d68b1f1c5e329c01f86310bea17ac7a5904b0ae627c4092869d19e1125e33886dd1d7205ac80c8ea7092e01043644a258f621ed43d98ca5144a28845a2c6dd02d52cae5a286dd02d62caa652d0591ffa28fc07f8a49078e20a45268f5d0b5218346524ffda0b21ec47c487af0f6a1ecc82c882d078e0a6c1c187870f12417c8318aa9151a2a0c07f8ffd1d722a6c4e0895b071229bc467904f15aa103c54b4ffd8f662a3455483c70f5e16dc2dd8a9714de18346cd80571ffa419651881351739418e41a90589cdf39bc1de506195ee0e2282fc835144d41766908aaca0b32a1482c905b9a462ab282aca9920aa292a82cca4b0f0e03fc3c483c7192e233c56a840f20af2a6482ac839154d414e55090518db62a9a827c6e90b6e1f52826c5ab14e13ff63c380ff0b5630ac7fe504b95163bb4540504995422a3c5388bf71539411e23b857aa08b195427786589c9b0dc472650438dd61ef45914e5d8c6e3972820c2571d5d40fe42788faa07b08ac52c503b81d603ec4274e878b6a3a1a81cc5bf0f7e3b2a81bc48d0b0140d62df858e9c3b0ee470e83b6a06708ac22250318242172c71d502f81ce379a816c37315dd40ae08e839694fb04646334a79848e0a5251eca7d14f220d451e5029826a161a60ac2590719218e3e68c1480b301644318858a04f09dc1d04a6386d2298a7d9cfb31d7940960938dfe9d7718dc5d38ebb0ca9408e13083c1056540861e08cd8a03f03341d3501d8de63bfa5b0c3c116c1406e47188d4962f19d458b501982d63a9c59c45cd8b9a16dc59c501383e605e21d4cd0914dd0e861d4878907412fce1308a449753233455d8ac3132e2fca216d013085a0b84008800b17520fc40e487f5002e1d0c18b4551892a1542809d0131491405e14883b8a02b0f04514501387e2004417089b5085a0c3a629c0ff0c1a16a43fe899d132e23444948c5295ff2bfc0bc4a118f66284265accb5141d403e3e08e3c9e371fd43f987689943328440a432d865a1da26d7c7c117f133966d780f31085326e07f89e494a30d84514442d8022002c5d483f1011e10b45284a5d850a326a4e0ca0119ca28520e4c37f05c20fc41ec83df040610b400889c081870b84008800b17520fc40618a5107ae023c0d381c913830d0c18741c987e200440058ba90186294467c82e107ae1e8c0d381c91491243e3a2890e839331144e081c9088926565558aa90e8f1f645d340c380221d1c21680c3132a080c1a182e1136a29224cac2e10022002c5d483f103be26543128016886f1ce4807442d85c200440058ba907e20dfc047808b002e2dcc216867b132a1fd4101896d1e3610da3a3c2e10022002c5d483f106fe327452e808f002e19ec4ca8f1b0406028a39dc7470e76005a808c1cd0af1403e3a28016a01b280454d900b8da62a7a0e7c573039e15da804ca9b0dae29ba803c479024a15da639c5bf0ba62ce202ac05518e540160ee81e101760242531c41114c532a62718ca8a0072adc5688bb7070d40061b98390965b138c5964ba987e206bc3fb89d117513ffe2e38ab29ffb03fc2ae4c1981fa30627fdc0ed1a2d3f5e7eb8a269ff3107c1eb4d9b8c1a366a7fbc48313193fd63068fd89fe718342b14ff186c63ec27f7c72d04ba23027f6c08d063124f61ba893c9fd7205419388109fd3) (ReplayFast.packedGroup 6 0x363a85fc53109a12bf63e087d5217a2bf424950bd8f822e7e0aa8b9ea1770dc40aa80bd1a5e405a85cc615200542de33386d31c0142d623b86f1099142ce11d82d6a1631d4454740bd8f9a05540c8818f017a2812857c6370b0542b63788e6ca15702d432c4d958c6a3652854c7ab12de308a72cc1051cb1429e3aa86b49df32c54498895f0b021e343c888151df21ada4bfc45312fd429603482290319368629b878d1b42165a851c7551a3d3f5e30c8fd6990f0414643878f1c2d42861a183189d133adc2c08e89126614845688801100a1f6c399509f8a42194a677cab7157e33ba84aca8f0b9629fa83cc37907b20ee4822c32f052d3f1e7f586550ca607ac796c0b3043d39ce01b803b0b0d00f601e907899ab003c0d58cd501451cf639e86f10d41332630781051991352610d8fc68c0319548228601122134de31b8e728a23144469b4ce188be255455f826119c134be3e58f2c99c31a5c6708d2f0cd219ac6a44ce188be255455f8ce1182d405e086811d127d0cb636486c70cee0cb2676d01719da292a4fdc9fd0ea227ea676ca4f19da290a83bcfeb12162042676c5cb148228fc67690738ea22932746c539134626a455f89031d19159636e85649e4b1f647924f218a8e3c825d8c379029a2ec280bc5bf14953f5e08287d919461e546754b63994604145b14df58c76324a6dacdb51be93e8e5cd8d778dc620f2631c6791f4526c64d8858f040a07fc0ec4bd180263f5a50ccd77155d28460708a1114312d960d580e493c305542da8f0f1cd611424a8c0310d4520c6595829316c91e262418bd082e70a2c1df40e182e627840708aa10f6217f2070c17313c23ff407046c180c601bc7d3463f98c61ffa2b0c7f10c7e206a1deceef202e24fa169c4830d490386070817313ca27344e58a5f14f627843c387890f5e2abc3da87b314522a3c0aa909714621b042dc8235106241cc0c781931e522ab42058a9501ce3bbc052806b00d20ef45388a03052224fc087810b150a27d45798619132226744cb832b11a224a45e18c950ac208fc12f845905a51b06070817313ca2abc3d98a8f15321b042cc85b50b7a2a145389095155a20ec3068cdb132e24a483b8a9d0ce21b6c4a8509582e634844f049518f0e25442ad46c182e61ebc4f080e113ca2abc3da8a290f662a3c0aa8b9f20e6109421e8f291dde0ef43608291127e15342c8904b0a3541ce4e683bb076e3bbc1498f29165708c411380a293d32aac3d98a8c82e727844f481731ea127fe1dd8b2b152a01ac0c949e981c22784411883513d241cc4ff8aaa93d327844f480e1105a20d441b8783212a3d444f18aa9152e271c53b8a5b15361ed45138b6d0d7a34f45a18f591b0e29ba84ec5450236426e0ca8577213300ac7d3509782aa2e7284ac9ff1ea1424e035819493d3038441188351d7227a4839c5bf13c527a675c86dd20e627a2848ca0b0e86423e39b8b96a11b1cfc39a8b96a11738542bb50898e8a1ce45cb5087831e06540a98069014542162ff86151dda046c4f65083890624e2840c62120cd27864f08a4aa0ff08a40c6907d822e042c49f42d38f061e241e783cd033606740cc884705a52b9e1aa822915cd307e2be860d150a38542da8c1e9f470a4436444319f4610c454049e19f6a278283dc05d032941e603580a293c3278451550778f0e117c2d3855a9457293c3da8a1a944328ac3da87b314413a163758701092527864f08a4a983f17fc30a8575023627d2545cad119b527867b989e08d7b055435e816a93d327a43d989de93c303843d78d05107a307c4f08a8b0b7e05545cf8e850925307e682883d0dc6307a83acdd519b5307e07087af149e1ecc4ea8c1f1edd2a9652087b3149d1af62a28f0f1cd61af44b78dae95172a943d887b3151527864f487b113c141ce63985649d273a4c4ce4e559dde33f449f49a182263952020c9a1008238f2838c6f3154d41be54787b7154108e683386a2817707740f081fb017608e24b7c37d12dd41b622786a2a0d718443fe50698a4e194a833c48308fa418e2758f93802a005c22745fd9ffa2aba070c5fd154e03842fe8aaf104a3e4a82fc6750f59416623e87450d4d413e3178b969fff18843128b968b1718942c54ffd904a2a9a5d4cba907093f5e14885d69f5b11e42bd4eef86f63bba7c9c5fd1495010e01f80430b253dfe01f8041076d3b960f9817c954b3b945524f538ce21a8a791c1351df309b420583b69dcb1edc54945fd81c23d820d6c1ad0bf93a4e4688ae89cef1edc5464e6f944e1eec5464db78a8a3d4c2c94dab9dca163265cc6311641329623b8edd1ffd28f638f824a944b1514512442d947a10b2646ca3d1f5910ce51e84328e7728f439d4437947a10da0e4ca3d039131be51e8daa818728f40614c4d947a3e4a5f2ca3d17c90efe51e83be934328f44d04c45947a3a4a571ca3d15c52f6e51e8f7e973f28f473b4b73947a3be25b3ca3d17b50d6e51e835a958f28f46db400d947a003200aca3d002928de51e8a36954728f462249b5947a26d200bca3d002d0d0651e8340952b28f465c4431947a10c2540ca3d173d0d0e51e8342940b28f45b349b1947a3232484ca3d121107f651e81fc92db28f44b648c5947a2dca051ca3d01451afe4cb8afa8b9b19c43a08bb48b6f2b1c1c2458b824a11fc2bd44818902)))) (q (q (q (ReplayFast.packedGroup 6 0x255c4948e610ab5031e29a80c7058d0fbe083846b07de2bdc2b143ef820e38aa1f5c2d11a7d07265af9017072d030e52183ef149634143718d05149a120452589b913ee33b450d83ef148e09dc0618a0f024215fc2ba85770a02330c52286d30cce162c520863703921d1c4078a39165231f20e4ca4d0fb2102c2088a2d1a960dcc3168cd707d607222c5c1210b16264a661c121196f26e471d4ca9951624ca407c9a9134e240c4558ca08aff04847d740c393ee33b450d8a4704ee3414526848114960fbc66183610186203c5208ca90ad215dc22b857f196d15a6526811b0ad218544f64cb7948a18dc52687d9146a28ec2ba85770bfe11dc7498a3905ee168436a848d19b63914744480f818629346768a1b06c2291c84285690aee08a422b8a4504c21b4c33390508ad3039c669456795ae2b02114c7bf1dda15dc23b84931c5e164c1048ed8818729346768a1b06c2291c3ec8545148232a42088a2d0186291441e85670dde046c2b489ed1dba185465b40c3882228b42058537149a0d843ec89b9136e28d451d82610da6199c4078229118e26440618eab13d9159e2a28a410a92151c3d187a7148e29343ec89b9107a1bbc66c8567090611dc833897f14721cd417686d51b4604ca66cc57b1dba17fc65bc7411d2532a63a38b0b19b115fe13086d30cce1a5c4a98acd12be203c1d3857f1a6532862d086d5091a3bca407c6d30cce257c578880f1a252f963778a4896cb2b3458a8ca1131526c67218814932715143df8eed0aee264c63e8501092618b42f58e2e8dc71ef44c9458b82361efc7768c7d206242740ea83968187030c1f887ab0f46151c2a4845307b2162c172800c84070f6410183de8c031bd45da45238eb2242c4be852310a1125e5668b15074a390c649448199da286c65b8411145a28fc4fb89b7146a28ec52583ef1a0a29343ec8a490902283c83990c1148112065248a3f1a0a293430687d919da286c65b8417083226dc51d8a4b02c60d846618ca30902290431b859b0a722f944a28931162a2bc469b8fb70cca1abc52387bd0dc635c2240cced14360d8451f8d05149a1f646618ca313da32dc2088a2d13ee183474983f1085a29242058a4b07de1efc3008939022e02342408a45092e291c3df8992892f0d8413b86d3092e23544b083a71a6604d424589b0892f1b4c333826106c22adc4aa90c310f11206300842d1272045c3df83f10dde1d042408b650d4232a43d087a9092d3a4e5268a071d262002861cccd18a942ae23d86a6996f28fc52583ef1a0a29343068a492186290431b859b0a721d1c85589a3135228e455f890312961bec65b50c3949228fc6828a4d0fb227dc4db8a351476292c1f790c18f7e31f43ea8a390dde361c5224fc79cba262a68bc0f31a2d080e10181b8996f194c2ad8d370a3e32da7a6c7e514c62c2c40a4ce18b4e3382746c6e91841396659c8b089c330e040d58f7d0029352e08c83731e99344e13b8d1290eb301c43a432184ee298a18ec31d064238641d1426384c64302539c0af0cb51cf6338873d1a9524de3cf8a728c03042c49b43ef9f8e290c300859919da286c51f89ed149616fc2e98c73148228e431b8e59141e430c31b860f21563a345268d5907de28b2861c411145a41ce83983ef86e60fbc1c74e59947228fc4fb8a1b1992041472c892f091a23445238c551612291281fc105158118063008fc78b96292a796d0670af1121e01784868c03290c4fb8a4b18e6174c2df81bd0b3233b40b18a3b146a26dc50d8a3f148228e429c86371a0a29343ec860d21563a347e38601128e291c55f8b090ab6117c5224b098dba2c225f2c6551e5a194a5b2c42d137224dc49c808d062e0c640f181e105ba2f9249bc381029e2d92454d03f09211ae636a8a70800300040a34601882e106431b8277091a1b5469b8937126222a4455894500aa1ae410f8d990eaa1802855c6370c1a3a343a34b098ce237f40058b08816302c485550c188d61a5a814c1ab1c521e8c0724b658a9a2d92676c05d149d0a5e16e829680bb33b402e8a4b20522e6a85ec59b150940a637e8a489a771bf469d4ef997ae27b26bbc4770df2133a69dc35b0589323608f893e97630314502405d80ba290a4c9cd770fa916de3c7878b0b6d01765258ced00ba0dc45cd8d051f4620f437d8493217a264c57ec1210725264e7c78a3f148204263ec8f5e80bb292c3e08ced147628d44db89f7141e341452687d915fa2c8c41e86cf0dc61bbc7e08a47148a124c51c82610cce3c3c52086370b4204cc24687550eae08a402e8a2d021227b4641899110fb24c48148ef882130d8c2a987d902c606f408d89931356268c468895515a221e464a8f3f1f86150443e81089327168431b8d79132617fc30186110af615d459784570a6e149425749938fb22e244c98fc680bb1f0459186e3148e1b3c5268fc11472124c7878a4102661d5c2d08637137226dc51d8399079601744f68bd71e4a264410d8213162a21c4649405d8f823f0459186ef02362ec4646805c845329340e4ce09140d01763e0896d039208a402e819495fb34144fb8a4b0f8233b451f8afd1d7229148608d3b1471430652687d9136e28d451d8d8695fb34145268a3f149633b457e8751148134166828a4a9cf7311c2d0848d1cf532363d187f5191901761bc896d00ba) (ReplayFast.packedGroup 6 0x2c1e72e8c4b160e398a878c71907bd43b62d990ec9a0b2d7c68250ef81ee3102876ceb909263b6a620cc41071943ae39f86a6a1d304a408a893ea1cf180c872c7310e52244a871c6070a7633aa870c2671d7d376622d872b096637643ff429786f20a5c1dd4ca78e7e1a7a021c7c10a8a010c1bc849304522c7c7178ca701b617ac3fb8e7102de1eb433a844ea1bf419c544c7f7160529ae5448a6b1512168c53450db8f7a1b7433886c31bfa1a843518b2506fe436a86ec7f70f59436e38987ad21b31fdc83350cb86f2432a86bc6371941360e3da8d82a1ab038453942979e620a5a867d0cf0ae9434e09281e293632c5456687e513622cf2868c4870af53dd60b78f74a19f15cc0b78113089d43361b990cb87da2bba864c129022a00627d1d0c71f46124a863c5b30a8a38bc65384e10bd6330a544c5ad0b4a2a22491c397071e0dd44914ebf8e5a3afa7edc6731fb532360878c8ca18b11dc37c830b96fa0c2c7074fad823e3eb234ec5730d3a1eb2861c7a30fea1fdc8338572a1832c547f54f098a6e3c2284ec96313f2408284bc11f003141ee08f907a9d6716fc2e88a1103a5202e46389911d651cee39d880a9c8b391470cc6250c4238624a1c129022a250a834c7c120d122be36986670d2e2564400403b807600e435b427f86d22b341958b1514c62f0c40983250e1e09fc3ac88af12f942163958692a053003400b8d8e9eff0e544a8c95114c93d360f381eb0f1e0e9274dd07d1d3509fe1b487e504fe298a233c4670ac5372658a8acd03e207b45e083a496c718645b14ce5820e33924f8c5b113e135862d18d609a6f1ed46e44d138f72344a664c59b19912f462cd8d3688631f1c21847cb8f962f4262fc6ed18bd36c63e690969a3f36c468f4d6f81c235ba5b2c0e116c9338636b8ce08f2f03843cb45238a2a148a75bc6031d6d32863db8ca09b431e1c6d049f18f9227c26b0c13d1ac12b1e7bf8ac69df3174c77c4dc988223d32407c7b7101d11362268dc89cf71edc73d4cd587e233521dec7cb077927862a289e09f071ecc7c14b3181c22cc250ec0e11439344e3698d129a6f1ecc69b4f49870240a20b9c7cb02e52f461bd8bd098bf16f462f46bd8b7e1af2692c0e11a493bde1be8f489d271edc749451180761442732c5c91cc9311e3db8c469c330fc470c4e0b8b623bda652c6f51949173636d85cc94eb08c4705490f8cea243a01fc03f14e9262e070898a931303844c44e1f8f9a387a2b0c7c50ac1318e3e58c62a0e70fcc1cb50198a3240626c4c3f51b11121e282848694f30cbc53c493d86e224f2834c7cb15414146079836786ce0e1a0adc03f02b6028a7eec2dd06713a6e0f1808d127d2fe63e68bf8846f1bdc25f8e9b046e2eaa64bc361192d3f1e5af8d05072d3f163ec88cb10021e4c4cb89570d2d3ea63918bca852f0de41dc907907ae1fd414b8bd484ff0f34120827e856b015c15a4fa595ae0e3270cce190fea005265dc06519753e7601482bc9ecb1bfc1ad8f37050e0afa7a4c157034a039279bc6ff06b63cdc0514e558f9a302c72a4e9b9d3612fa796c15303253be63808e3300de1e7c28c8fa49de701a40ca4ed9a02e0e42755c6d514053a4e29c859d206d3a2630388009cc30cbc5f74ce389d21fd46714d678cce1b4c6b34c398f9630e26c1cacd162a298c6c188129c8b06ac05d8fc501ca023c3d1854f1c31390e2dd86fb09a5121601784849c5733444fa4da39416368c4fa414987fa0e3a01bc037029131f63df85bb18f92c1e5838bc09c3f15340ac85909b4710b46684d5f88be120624087fc9a7732b46af817a9a0b0444091801894e7074c4ea8a43147e16a466c8d05149a183464248c981fe16a4306877f128e087453988c89a3f214468f891d20d133b63a9878090cb1964057c6371481016e2d485630cb605fc0578d910952149c02d8865123933667938a4902d2292a669cef502f92ef64e1854315e12ca613082590e65294e29e8af093af11942b149938dd63f2a3bfcab71fb9162e3f186351029112e225844714a6303c4eb41d383a6293a2b4cae50e5a3d22280c7a30fee1fd4796430b823e2d1a0e9c1d3148508de3d4839283ab0ddc086839283a7030c4c981d3024234145258b290b15074e4c980c31a0a292c2e5904319a612640e9806f0e02031c268877f058d074e0e980c3132634146768a1b1496334c52086372086291c2e58a4d147229242d0848d0dfa2c8c3ce81d50e8e0e6c2c3893315a208dc2ba85ff19b5075631b8a4d134626a456889031296161c09a81d5046f046c77c41d58aea3d940c741d38186264c5078d0519da286c5258cd3208612642e58361137215a4185806f0e023aa406382371aee065478584d10f3a291469d835b0eee15d46d1849b03aa074c18a430b9326283c6768a1b1a0a15a40618a4b19a629042e58a4d0fb228e452485a10dfa2c8c5de879b0f3e1e747ce85750aee3e9c2ff85011c3e102c2088a2d19b218b42f88cd707c2102418586a09c3f18dc59d8fa91f8d368e5268a071a672b9456b8b8a8c3f151c30f458b8b162c8a0eac06f0e0208dc0ea819499b31e742e5811b1f4e15d42bb862120ce1cd43314cd38b1605aa063c5cb00de1c0463084d108e6031a661ce1f1ce1264e51f8d050186292c5268751148216fc3df87d50b171bf441e4481932e)) (q (ReplayFast.packedGroup 6 0x324c7fd85e505a22114233890a809b3d747b080bd13aa246452087bf143610441b48a49104228ac7c787d91ee626dc51d8a3513ee05a47198ecd147e28e4536860d19b626444cb8acd06562c5413f890114c60f3489b88131926013435686b105a234fc25a49199436376c702867d13ed143e50d8411017a27545038b8b0a1e26445208acd162a1efc2d98545192638cc31889f70b22378c61d4783949220a420284030f0628fc0938de68f0729244148403080a3d847c787d910423d747b985530c1a04343c18a41132e31f44948a39123229148178c1692331bbc6f38111024624e433a8a648f0729244148f8f224220042c2860d147d16163e08a490dde1f542c28de68c7b1fd486c4585825204542b78b35127104360868f5c818738dc40140bd9ee2030c51f81210179030e0618f8a83a728ac0e940c39ee2030c2c287bf0b7e2f943ea458594862904086c7511ec1030e2a9810d1df213c45238f711f6a293c3d880c2821b28e40868f73017b3e6c0e98aa5145616fc1b880bc821b29140738119021a04744f6893906ea3dcc5218c1b1252265c2c28a4d1a2a20340e987b1154a28ac52382911b5d16165eb8f6089e31ef474644a98fb61c943fe41f1843216a430c80f9147628d468889331112251c32d8aeb095224bc49488a3132e404c0e38af317ae3a2440081f1015213c43c1878d0fb6244c488889d123225040d1863d01a605dc8898584895303e42d486190ac634446ad89d70952292a721c8f3123512a622b8a41043216a44a38aeb0c62186432d851f111203e47a9813502ee01142548a391c8629227a9ca410f7e115c29b85910b2e16ec73a8a3908be292452286ef1ea5344655f8ad11a2144fe3fa87aca27b1f242a287ad06ea3dd289dc6370b0d22d612c8361078209dc45a8384a27310541e781f11029357e3968d5ea2570d8c57250fb918a33da7fcc2e5136a0c527aac3f116e60b747fc4f279eaa1a9278fc72d171626744cb88d112ae43ec1c24cb5885a3914092893898971bd46104551802619e42a8483398962f2a27bca0f1e4e04ac20084f7149101764068a0f01c232d478f8a4b1066017227bca4d04760bdc4fb80e7136e28ec51a81bd023610b44ea8a2d192a231c55d832b162a265c8958cdb1e22028427b8c7ea25744ac5214c7f81c21f641b191371af2180c42584dd1226226445e82d710a20f44028821d033e034c63f513788260f341918812a26b392c520513388ee1e9c2a38edd0c5e1cd46865131912227b2179c7a10ce60bcc177833107b53a0e2e38e82a25f16cc7384acb8432185439687df1006267445188c31a322b2c896c2cb06760c02895c833149544a63fa8202a00f1384274874e9beb0d846514ae983a603845074165824a29247c787d902ca26745c58bcb1002291439185ff0dde120c76e857882cb448c4fb82590fb2049400d80e1136e28ec51a88d115d2270c1c687951d7a26444cd8df51262252c51c85c708f2401c2bd85450bfe290458686370b4605942c14ebd9dd63af26fac0570b5a09644688c5914361f0457483650f260d7c45b885f003603844db8a3b146a26444cb8b1512ae44945228483224e291c36a82b3056e09d419e8eaf0eb637d2893c6ef0ce22e4c544c7350e7e2a2468651258dae3802891c0e10dfa2f6c522872d1716099c4c8899d132e24c4468895715ca31643c9879514363afc34c87c1173605ac7e08599148228e431b84a10b0139160898e4494e7038452786fd1eba3dcc30a8bd703a629cc4ce899b13aa05a4468894b01ee08645608b0d143629042d98b9aa24329145268a07145a1cb455c4f999f3206420fcc1f90375447e0fd815e9fcf256434d4ee58de242fa119c2331656074a3adc1e91dc9145628a8fe70eb51c7638e87aca23b0344578511b8dd630e61458c390f521b22751c08d1fda3a8c79e8737001939161f883811c893cf63108f3ca10315dc8408574a0db2f6c22a906c9c6716cc719816b1d963a146db4cfd86fa33f257fcaff1581446637f847719b9329e8338ca6a22f2e2456b8ad2a22b141c3a651118c4236724e1c9c32221444e2528526a2230e1c07590eaa21f1cb41338a22a21b31641298c5904ca3aba885c26b1e09442618c808b01452cc609f8b30a20f017c0194ab591fa12ca4ebc0f9156913e60e384f91005182e30589d680a701b4266404d80a6013413e4e2397ea388c69a510589d60054814424d849a09c468d4c0586320c3c39b8c04a027183c0e24e1183d2404a121ced31c22090c43c50f1a112282a1adc35b21e1440e09183948c2f185c398880484871e1412183a688cf03f42334e898fba3a22880c36f059a2f0a878c06d01913df6140824a9daf0c9440946938fea43c2303c607089a1a5c76b86929e931fd47be450582223d22242c505090907060e081bf0ab92a2e2ff8a8aa1ff43ac08390fd84ca0e32875c8471386094c1c24dbd88ea43aa303c6071b790e961b8886284fb0e8c1d2827d04f62fea87dc7930d312c362d18b0ca1f315e433a89a093e327c455050ab975e42ac49f50f38bfe43ca583c13f0b4618dc58350f78b8e1bd487a506382de15cc2399062a1eb11dc26784c9018201c40148e0ea1e710b48674fa58f4e19e47ba4e6397ae03dc7d24ca581ce2b02625ccdb0e4617fc6524bc18fca066431d8bc1079d) (ReplayFast.packedGroup 6 0x31fc4fb82e38dfa2e6a16fc67515c107e66f28a0f145a0d8c0fc808f01160b7c49c82e31a1a151c310857485c71f6417187370806232c1c285ff118e3bb42ba8b1514823ad467444038cf63c64570834f19f50b7e4dc85490aea3bdc31083430146343416f8fe283f326e40fc85490aea3bdc31086250686343439b831883f324e40fc86210c4a34341718737062d0d560218a49011a0d5420141f98aea078c0f0854703f1100e3e087d50eea1df418c43558036010c6f28a0f14923dcc4108f6121aa09fc516836300ba3d7466c8f8f01c21f044ea87d9136e28ec51a85990fa616cc2e3901914720d5439187410ffe29144c8899d13360cac58a88d1129635e489b838505f641021aaca41011a049466c89d5149226e41aa840313ee015c204800d0c4207840d490a0881318dc1b180e1149228ec51a870717ba291c2468eb70daa21f446388fd13220e1425a8b89179613bc594440385ee2d3c7f64355824a002423f86250a1a26340f1852b223e281213fc7c1104201741bc842d07e2391465a8939011a3cf413f847f0c4a1d0c77681e303c214347988bb084ff26e468689790fea1cdc18a835512d9090e22b8dea83a718343da87d90c6e14e4583813f16b6259420c8417043a24ec499886d11ba2afc20780fd0485010e7b98a49104201744ea80431436074c026c67d1bc627da021c0431ee62924410805d13aa01345038f611eba20a47c787c104fe432c7e089ed0c2a08642c2805d13aa29145c5899b12962c341f6ca410b663e8a13fc0431ee62924410805d13aa01347ae8f8f147e09fc0f882ed87da27b20e9c0431ee62924410805d13aa01345038f611f1e3d740e98a4505da27b41f68b5f1afe0bce62b893885db2e2c4cd894b132e255c4ce885f1322257c1cc805d13aa1f644db8a3b03e2185410c8a3f161a29043df8edb1c66122c4fb8d35148e125451c85ad0dae015c44891250c0a386c6ec817d019a11320e9cf731492208402e89d5009a010c1b98f5d1f1e1bbc17690cd13da0e4c07381d3133a05ac42f913485db29247b9882100ba2754026804306e63d747c78a3f03e227b41f6910318ae2d7c49c41d3824e04a408a89ed127218545648bae8087281c7b98a49104201744ea8f611f1e3d7450790d519b2010c50d83611a66291437781d302d629020e9c6ef03a6171c4198477226626742bb88d11949074e09f857d06c203843ec89b7147628d451c8b3902ca291c3de86710d861b243a9826d1c0e2c2c1d3416581c22c1c20b8419027e168c31b83610fb212342c3893b160a234446e89a5221a0e9c70386ad1119010e7b98a4910423d8450790d500ba3d7466c88291f1e03844ea804d140e1f644db8a3b146a0de43e0869f05e610240b28043148218dc2878a391672074c52286ef0806291c2468eb705da1e9c33a8939022606ac07281350b0e24ec4998931160a234442f8ad1128a26944008ebd1dd60bec3a38feb0c22270c59780fb1c21010e3e090d51f82010a34fc7c121aa01744ea85ad1f8228e2179c7c11ee6292441090d51f820bca2f2c959216d143e2e38ba113ee096437d87c119b21f642be86370a1e29143968b8b1e3e26444ce899708ae23444ab8385071a359c3ca80e7148e38346b8450f8b8e2e843e0837921ee11dc893849885e73dcc524882100ba275402683791ec23d7466c90d5140e3e3c3ec8a390086290459c863703a629142018a47091a0bb43d0867508ce27b40b2893903560bcc1ef446784323c92176c6ef0f820de41768a890d3d0bb63e08379090618f43d68b030a6e15248338d4712721cd4176875319d1100e37787c106f2449c3388bdd21bd074e3e0872d1716099c4c8899d132e2c5446889570e8e0e14511840b0f26291c892911b13ed010e51c90d50b66010c52290c71716099c249899d132e2db4468895713ee0e143c99124808715142d987c106f2010c89386710c7a1eb202ec0bd15d101360268399080629244148a2d140e3d847c787d91eba3dcc4db8a3b146a074c4fb827f1aa2283c02e80e104b22ff41b188cb118e233c4668abb0c22180c1958b151802215c4cb8d79226e448475e8eeb11022cbc10e833d1066014415b8a390daa16b478e90771fd203ac6c542fb843a3f0451c85ad02d61494432427f949220847b9827e83a720840e9827fa1aa09fa0e9c6fd02c61f040b58fc114d6074c13fcd51141d074e3e08fc114721bf40b584fd10422a94520901902d229cc4f6912312720df408981d308160eec61c81351e62291c05d848d0bfe32a489d41d386c61f643a389ab134623444708ad1070a0f3417d8bca809b29245168a071ec23e3c3ec88211eba3dcc50d81d306d210444ea891914821efc13f89f7009a05a450790d50b6610162a28b65101509fe7ae8f61145a29244108f7303a6275448c8a410f7e286c2088a2b1052281c7c787d91bc609fc51f85b30a8a10145078b65118e2ff213fc9b7146a07c413f440583a627546f18a2d1232290450d841106d228ac4dc850f0b6615145228c7d196e28e424b80e7024e221c8984403949220a45168a0710423d847ae8f8f136e28d42018405017a06f44ea8783143628ac48c8a41009a378c13f8a3f024e143c2d98cb7148909fe20883690fb218342d48cdb1322265c566832b162a24a46d28c0717ea0f3c1e691011026))) (q (q (ReplayFast.packedGroup 6 0x11041cb8a1513820f047e2440595523d7453788231556172c7b789e90c6e1d1c2d089a313522b444818405026a160c29b84a313e612d608d822b2135128e5548bd7155508a67ae8f7314de208c55585cb14022a7c3d882291ede18dc3a385a1091a203c4d189a904da09dc5688903144e44ec8078135145e3b1c64189f28453124c2e58a01139205ac2a287bf163e2e7c3828229206204d451380e7142a0f0450e44099eb2172c41190431f1220d47c78f731eba10247b7903902d615143df8ecd1d0a2c7c2c68153092f237c28d44098b963d843d890430afa1d1c24c89a313522b4448180c714de1684246913b026a10167638bd713e5100e6c0881687fb007c066884687db0e9c1d181f3028d08fe89b802117860f3c409870f047e033c002423da26e00842088b3d14c62f0c40980cd047a2f221c3c6970cce2a7a1aac47908e63e4a1a1c4eb002e003400a844f08a615ca17dc0211d5d0bce5d485b70f2618fa171c7e51b810b7e415881d21a90ad6325883c84ff18643fe899b01f22b542b141f9826a14dc2c941f18fbe2bc20ebc267169e0b1a0a4c043149502ee36a82b4809f123436a827706c203841c288c7119a2b344af885717ea0e9c35b8beb0832105c0a0866d009d02be4a48b0c80bb31544668ac310ae1b5c13086671ada2fac2518696809b2dd41c5404394923e3c7b98f5d104201744ea8043009a28fc86a8a0f015e052409180ba829301744ea8149072d02be7c78f5d1ee62924410805d13aa010c0268a3f21aa283c0a480af03ae27b47e882f283af07c44ea414987fa02ea057cf8f1eba3dcc524882100ba013486a8a0f008628fc4ea80af017707c44f640af822224e41ba8148809b3dcc524882100ba275405d804d1456286c0218f611eba3e3c4dc80af141e389c516891906d2104452087bf0b663b6c2a28e33091627dc0eb81f9024e04544f6893905be29147118c83148e264424a89b083f3122c2a285b3196e3e9c52284951c46291a0ebc5450b6610444dc8129196e15dc522845708f228e44d885ad00ae1b5c55a41ad963624e2057c0bb14360d847b98a49104201744ea804d1ec23e3c3ec8f5d015e171c0d68a2d1232104452087bf080906b605785c714923e3c7b98f5d1ec2010c05d81ad148a286c1b0882100ba275402689b903ae27dc1308fc11cc6232c3ce90f313d902be5248f8f1ee63d747b08043017606b45228a1b06c2208402e89d5009a28ac3ec8a35147207e451681d713ee098436b805712c6398c4658ba9118e23344f685ff0c22180c3928b1510ae32d45f58eed015e41da0ebc04305ee3dcc524882100ba3e3c5a78a7303ae27b20fcca1b06c201343ec89b91232104452085b30a8a125c40541d7885a0fc47228cb51d4624e20d6c82100ba27540268a1b105226e43778741035a075c5398b171ba627b4249906d1db639145208ddb1459075e51c805d13aa013450d89f721da40645208ddb1a1228b452390db0dc506b63779119203243da05dc0431ee62924410805d13aa3d847ae8f8f017627b40f88615043228fc0d68a0f19b229cc07b8e6313ee400c1308889148a3c743778cdd08ee28e20d6cf731492208402e89d51f1e3d747b080bb13da07c451f82190c2a1f043ec88290b0a3f0451c85ad164218dc1f640bb94923e3c7b98f5d1ec2010c3e082f7104201744ea87d9136e28ec51a8de5141e038486a8cd904fe28b405d81ad05c616643e985b30b8e290451c8637070e04940fc81d713ee2d3c5ed8993057e2914523826d0da2123473d887d0272100a0fcc63706c603843ec838503f2231c3d3853712622c5457885811ae2381c3578a4685c729247c78f731eba3d8402180bb035a3794507882121aa09fc516836300ba336407087c105ee1f6451d8a3505c627dc0eb88cb070a184430188c715760cac58a8997226e0bec5e585370a8a2bc4520870b1c0e1ccc333890a85f7283c66c836313ee075c46585ff13aa26e40fc8125219e13dc16f8a4483af098452286ef19ba0b7c84141ad9042379450790d50f8226e42a4837d02263bdc1a181ad0aea18840eb86251a1a1cdc189871f0e3906b6410805d13aa1f046f28a0f21aa336413f8a2d0a92044c0fc8ef706fa032c3ec89b7147628d42cc87d30b66171c80c8a410c9228e417d899108062e2452285ff19ba3f6c0d68ae085f703843e087d912622c5470387470ea6102c1dd813522761234523911b0d8627dc3388bf283f30d8c07087d9136e28ec51a88cb070a17fc3088603118e233c55d8eed0aea0cac58a894b132e29043e982fa8177010c6f28a0f14923dcc4108f6121aa09fc02e8f5d19b23e3c4ea835503f216643e985b30b8e290451c8637070e15240898ef70c9202ea17dcd79226e381c17d8dc3179502ee4dc81130a923bdc1a1837d0196171c51c90190b66379450787c10176291466e8fdb15c215ac0d6d0670f4206b205dca41145a33644ea87d9136e28ec51a840312be2c543a3840b07760ee4798826d180a02ec623808f0c42291c5ee8d0c88070d8c463899115a60e147e180fb1e090e1e52080e10f82275449c837b0f9613f42eb8a4713ee09b436a848d00ae0b7c43e8a451162098415941f99bca283c5168363037a0bdc4db8a3b146a07e40738113222e0e1c49c8611118e2aec11d832b162a265c16f8a451e22) (ReplayFast.packedGroup 6 0x3dd2652c0071ec925fe003897e82e7001c0b94b2b800e2caa640c007210d20c6003883098ff001c7434433800e10ca63ec0071f9131be0038c6e989b001c62643bf800e0efa571c00715c52dce0038b7298c7001c7094a41800e290262fc0071c7530ee0038d8e930b001c4c249d1800e2742551c0071545260e0038982889f001c2274455800e1152272c00709c92dee0038b7a89cf001c2734453800e114a4c3c007130d26d600389b489bf001c26f49d9800e27621a0c00706812a560038a949503001c5404973800e25ca484c007121107f600381fc918b001c4624b47800e2d1a051c00701452c664de8d9d0e92335c58c432986520a5261cc9bd1b3930d62838cd71b3930c64068f61154d304685481551e51301e1e08ac0980b19c436e86a297ef0a143634bf3942a2fae4e088b897cb28241fc8d0497c3001c1f88507011a069c551831897bb18ec0f58654978b171c2bb4bc1906a1f4c54f4bbd8b621632029c6ff0a62014a5d9c0f715812ec66d5859290431f644104ba98c3204144b2838b119e2aec56a89971e2d25963c7879518a124e641189388dfb0f8c51846a98d522592140c6a9050113c627886fc8b0b161437e4b9fa27a1bf22a8c5510df92e563548d64852f1aa414b4b939b061bf25c6cfa50df92e065ee86fc82db05b437e499393261bf2196c32d0df92dd6354907896db396437e45658aca1bf2584cb090df91cf639e86fc96cf382c37e4b659a5e1bf25add0bb0df905ce0b986fc96a71aa48374b0f961e1bf25a2cfcb0df920c641886fc877b0ef437e4b3598c61bf2599cc5f0df91af635e86fc9617410c37e48eb91d61bf257ccb6d0df917362e686fc95d71aa48054ae98d524032570cb450df92b2e5d986fc94bb297437e4ac9978a1bf240cc8190df90cde19b86fc956b374c37e4aa58d5239d2550cd0f0df92a7e6a786fc95132e4c37e4a739a7a1bf2536cdfb0df929ae78086fc949f3bf437e4a47986a1bf2522ceb90df9290e6fe86fc94832d9c37e4a399bda1bf251acdad0df928ae6ab86fc9447371c37e4a1b9b8a1bf24ffcbe10df927de5fb86fc93db2e3437e428f851e1bf2149c2930df90a2614486fc850b0a1437e429185221bf224ac4950df91d863b086fc8ebb1d7437e47638ec61bf233cc6790df90a2e14586fc8e0b1aa438246dd8dba1bf23e1c7c30df91f263e486fc8f7b1ef437e46e78dce1bf2370c6e10df91bae37586fc8ddb1bb437e46e98dd21bf236fc6df0df91b9637286fc89371aa424d451d8d52147214cc6a905311b3636686fc8d8f1b1c37e46c58d8a1bf2364c6c90df91b0e36186fc8ebf1d7c37e46778cee1bf2338c6710df9126635484988ed71aa43b547038d521c0a249c6a909251b6e36d86fc8f9f1aa43e749e995a22f2a4eac1dd07f202424e6c6370f05272602b8d0280230874669400f86ce3eca003c011000e003c49c89cd106a27221d4c9e314022a341d48a269387099c78f477b8ef61ddc35049b980de055446f8b6f165526de2df8cc0847f0e143f2823e8ae315ac2b8819492f310741bc83d892db18dc4988b150b0630c43a34965a01e2e7420e837906820f94822814d04562fba4a4cc81158125063068b88923308ac03785bd032911c62388023004a0e2a0c3cb2b030e2dba480d10b1219237e2de8cb28ecb16fc61143398fba438a140c37f088a2cac113828105ce338c3b2833891730d8c1c248a99c320772446ceb1071921961f3841d206520f603182c690672dcc7aa82dd03960c52415c5450b6a15d21e8c36307a120a60708bbc90433af44e180fb21f90c2e23b85c9061520762d6805721dd1bf637e8a46902f1bc45da480b86ee2d4a3e5c7dd0c061ff23c1c7e516651df63ac897d0c6a18ec291890b0c22196c10e88508e7f04fc85746fd8dfa2a7a39ac397071e1ea44a8471f82520e5a38ec60f18851bf641a8aa0815f24a405746fb84ba2b2a377c41517811b8e1e78af90ffd1ac645c82d68d5f0234869469f87e23d540ef467d8e6a1cfc006463f8b42149432946178fb2336c8608990886f10dc6d345d79002439c3ff41398b06160409c88a8816b0874028865b016a0ada2dbc62508e63cba1b3c0eb06cd16163388c108a673bac30b8e89121914ae07083630fca2bc2287c54d029e164a27ec4270749100e20188170f223512204c7e5079e2f0c0cc819b172908a62048835045113de7948f2a870f14cc3a3405d87820172114ca8304523a0c11488231556172c50089c9153e0e1c2a287bf1aaa3e3c7328a9b0fb213dc51384fd02423bb420285ff0a1b42dc3968b8089fb2a6c500909d142913de0aa90a913fd0e1e7ae882315562a341c3811b13e63e3c277c74709d7268c25acad117ad0e1e25a8a15151a208c5558a0104523d7431b8a9f0f62172c4e484eb2042289c3e08ea71f1e1b3c37a8c93153627044d1866712aa2b4470083871412115c4c7857b0bfe2e245178341083a110483c44eb951a3d744118aab11ae26943a38f8e896b2a341148a01094604842028f5d153e208c55583f707ea2aa44f987470c2a268c4aa8ad1216e201454d87230dea39b2251c121072d10168398a08845320b455488231556172c5008f5d04523ae420285450d7a289c25a89f30c2a128c0908a1513820d841e088ca894728048048a9b0aee3e9c22b802b032a)) (q (ReplayFast.packedGroup 6 0x2e740a880a3029a10741bc8195017e00f4432870517da18f44c7426397e640947a589f284073e3c62e8f5c815b3e3c7748f5c80b30e0c33f89c1140229dc4e38aeb00b2256c101405994022bac33383c1070619fc4e08a77138e02b4613805d118e233456688571586098c02c40ad9402258c46382811199016613b83c106c203841d3902103e62fc4811831f015a0162140ca01159a40844af8d13064e09dc1e0836101c20e9c0f98aeb0cce0e0c33f89c114ee271c52d885715862fc48118d6b0d2e3334056870909e62bc43f08514840709dc33383c106c2038407f8d25184e35b4667813f0276231c466848f12be215c47d8f072046014442842018b523d720e7c11d16a200620b2c37f05ce3df2071c357196100be6188a2f039e00ba06fc01305c210b4101402f949200bc06f8aa901c602245558723071e2854100801902ca36743a4874d0fee19d41708cf912f2092c2058a2704da26244f488d482cb2aa40178089071e285452482010032037c0718aab14ee271c52d85070a060a041778599154e44bc2e385cb0b862a345378b3913c63cc454b863708ce27cc2168a090e9619d417d87bd0f82059451342fb955629dc4e38a5b173a289c0b28bc085df140c2838aa9005e02241c78a151492080400c80df15561c8c2b98e710af61e8c54680e7154e29247ae8bcb1322267458a88d10e8e2b042058a2707b2091c80742818a06142c2838aa915561c8c553912f151a2f2c4c8899d13362c54468894b050216642e585c313c62a5c3a3863708163a541eb89f305ce2dcc0ef42818ae615ec3d180e717d22b04513420181120e3c50a80df01c62aac009854904022a9c2a48aa90aa60a04205841d0452289c1778d9d0e9a1fdc1ef830d05f6188430e89f3152e03dc2b38bd685f703844f7869f0c6227cc07b8ac11d42231a177c5490a0e140c4de912f0ae6039c0898a8d0b32170c4f98b3104322a5a140c549186a0f6c3fb88371b3a2a5c28189bd225e15cc089810f151a16644f989e302af18dc23340df81c60224553838f142a0a0420e87c1201e20dc61a83bb05de152467e80df1b96055c324850313de3672177c089077600646058291048e28045ba8bef078e1e8c3fb89e31b3a046c4de42818112038c553838f142a154c5138f4f0782278c1148a010b962c2c2058c3515ea0064140874d0e96140c33a8c48850310b41a58280840300644c280dd1871038e43080e282bb15143e487ac81c7022467b840b0d261c6438b8979144e1c542748553154e08a40ae8a151e9e08040d580e313e61eb407b87bf143a04fc54642018e321c5c4bc8553011233dc205822909d205747a78a151552338c0528a2715561c8c53b89c714b6006411d83610fb21ed45e58991133a2b3458a88d1131626244098385158204ec19282fa82bb2c6c577820281130dfc1c08018805f2924177808909d21c5c4bc802f07be0f5c3cf87ab06e610842058a270012154c5248aa70452058c7a7815d1eba2aac3da864b0a362c1c6448a8c805f2924177802f0111073e3fd81b99f1e2a9a017c8610e2e25e45138723169628541b081b908ae120c017847915361d2c187834b140227041e09009070a2b1434d41b98e461c5c4bc8a2715522d2c50a8cfb15561f643838009037208042ff8623152e1ff44c8899b12622c544a583310f56073c5538aab0f6a2aa43ec859917ba271c52d85b30b8e172c5468a6f13c604fc4ca86372276381c20b85830ca6123429f852286632aa438a871719ee102c3a38a8d0a8a2a9c3df87ac840326347e98ce2837313a489487ab131a15dc59685c3154d02261778a4910c202241eb8331005a06e427081b513721d320dcc2ef1492218404483d70662049400481b90402295c4bc87991739295e55487231a050cc61eb833114ae1eac4c689bd0be2367252bc3d90f462c62044cb4b142a102c462841d14ae27cc09280891fa63cf42838d9c9697002c1b990c90729295e5138aa90aa62aac391838304523d3c07b8bd9158108a6553822913c526e6551830e85df29241778861905a2a9a184ced713110bbe38c8a4906120bbc4308507222121860928aab0612289c3da871906622aa43918fd3131a15ec4628fd50b32367428581e3045608bc4f18a970af214dc2a28a8d179604fc43043098e320cc41bc841d186a0c22198c4830a061d22184c009066215ec55385cb06110cc6004811f154e0c2620e87190f82403c5ce8bd5225e447c184844485df2aa438c800b00121c8c5248a27154e26e42418a57222a1d3417784e1013e0cc40dc8b4b1a07340c0948a149a07289c67dcaab17b233ea5a5c501131a0f6a52bc483144e2aac3ec87190e460c243a28b4b1b3a28542a38bcb132226744cd8b1511a2252c67d85790aee17fc30e85990b662a5c75d8a8c93732aa438c8aab0e462a6c3a5874905ba0c241868a57169628545ec850712c6280467d898d137133ee073811f15820f0c4f149b9937a441c3d1809d918a028c04e8444800f001c4dc46a9800e1aa20c3c007030d0a0600382809067001c419430b800e0c2a34fc0070d3d08ce003823299d3001c7fc4ce3800e43ea66cc0071ea92e7e0038b9e86ab001c1aa4cd3800e4422660c007205132de00390ce9363001c4d8435b800e0d6a5c6c007171932d600390c49967001c79b4ca9800e) (q (ReplayFast.packedGroup 6 0xb7a5f4c3bb029a0ef2095c1bd02552f564168d208be717cc82545f98bf217ec3d64bc181ce03e463389f28e171ef43854bbd8bd617cc2b94ba18a8a330a5c9c6df0ce22ed25b7c4951779013e1e0804e84fb1ee413e49b18f6a26c2473c6e911cd074e74881d283d71edc0f54249887a092240ec3c710391b8e3ef86e29697208c5e04b478fca44da598c7e522712bfe1e18afe965b07a47a64b19943a33824e4c6d513912c262708ca6960f1eec5834b038f6a3722577c7b31cb92bae3db903695330f1c72f4a978f6644ea1adc09906b510a62de842881c708c407142e38f6a0b8a3c1c7b50f0529ee1e18c9694ef18847904233813608ca52bc6f319b9290e2e48fac907720bc0a446978f622aba325c64b1075175632585d48bb7192c2ed462d8c9618b2314c64b0c51176632585d88a2f192c28b45358c9614d228dc64b0a35191632586448c93192c32446438c96190a315c64b0c55197e32f86968c3b187434b4235846a1a5a2d7c5af0d2d198633086968b7316e434b45cf8b9e1a5a297c52f0d2d14b629686968c47188c34b483990721a5a32ec65d0d2d17162e286968ba3174434b4827904e1a5a117c22f0d2d17062e086969477141c72446c98f9212543644837906e1a5a50eca3b14f620d453b49e98de2262c5da49cd84c21b4c17949b98a42184432d49a788222e4a480ce111ed11cce4808732931711dc2e48b4692f30dc41f9839091f70f944da830e91cf1efc24a8a4300262ec22b3cc650acd22ae2b28c73148922a63ba8c6e90fb2cac1438c0d16dd21863e484951cf1214e0d588a884f709ec422423d86c61f7c0708b89222e232c4c88acd06562c5411e481986c61f7c0f181d90bfe065c4738b8890231bfc79c4809a0d238f23f0cad1157e186478b474d8de22df23a5c2850dce3bfa0f8c36903e11d261188ef28e2f0dcc1f183908e2b08c4520470b8dd21f5234fc67508a91a5e7ae8a988d2711dc7078b250af10c1e4da8aa3060e069c34f45c38c3220122b3c853071514565228c731611142e1e28320892f1ef433c8b0301bd123e2b7839288531254287442186e23e8220ac5b113d9104e03481928807202422243318b9232d2197c8c507b50c9621d843302a20eda17dc15101450bbe1488a1b197a0ee2131c2890145079e0f38f9b02d63a142d987bf1d963dcc86341e78b661efc2a2816b03ce3b2c7428db71c5e054c7cd8f73092d031e090882a8023154c09a801103ce172c2e385c313c629bc59c87d3018d07ae3f284130eae100a063c13503ce2a3409f8a270f822e745178b6f1f1e3d840639025142a003c14588191689031e54b813503ce2a344f980c7066d0046541813503ce2a3457c80111ec21f04513813f13c63b1c4f988371f1e031c7ae4011826a079c57c8e77151a1f5475486cf14de3e3c7b08f731eba12342d08637018e27cc00881eb10fa098a0f3c7bf0b6605ac7428b1e818f15f424c81e70b8e031c5d0826393c604fc51341e78c6e1ec43ec8a6f091a079c58a8feb10221d5417741e793222f5a008c991128a29bc2468f611eba18dc3d88f8f0fb2292400890371d2644ec319879519b61ffc30882fb134e22ac0f38a010daa3284099827504c5079e09a8a83037a07ac4f1813f03ce289c517831f8f8201020f5c5cb1d8d00467b08f8f0fb21ec47ae8637160a26944088755149215f44a2881503d62644537848d0932043454188010c6e1f6458289a51fd6251447e85ff0c0618440088d5d13c63bd429285cb023610a4258400f891a3d742d1857d09323d8431b87b11f1e1f64524846706c627cc0868eb71506003c4a2899117121ffc30881e7227624ec58288e1134a44e489b88110eaa00420f3c9f3091a18dc3d88a7714b604d409f8a2705f626ac4d388e1115636d42058413076e079c13687550e161aea17dc6370f623fac40882638eaa079a007cf8f021a2a0c7b08f5d0c6e168c23389f3070612343d887d9149224c458a913b102a273409a840b144e0edc43e87c1001e0a0c36786d107762a6c1be8bdb0031003e50a83630f82168c0b1857d093218dc3d887d914ee271c52d8a01078e003c53785c71d4e43dc3678a9b1382098c33388cb118e2bc42ff8f08801f0f1c2d186370f621f6424686d5026621f43aa88c71322003c1c240118fb218dc58289a5102a24c44a2893b10be292453b8a5b0c0618444888d5d11d2087432c852514de00442e38163160a269449d88d1139a289c8128ba1142a280487b83c717d500465248a2f08360f9c1cc813f205a3d3c00841eb88161ec43ec8419082a2f745138a2f0c1a1f0402083e7150607ac0b1829683cf296c53b8911150616840f386590a4a357409e81f30451079e09a8a77138e083c0f3886d043a278c2e58ec485df18542d086371e4a13bc5eb8eb703d2086c4cd8d5d1296427a173c93112be3312140c6310c6e38bc54641eb8f822e74807841d06f2278c2e5814d049207ac1418a8120f60062124c4410456398459541eb8f82278c7a88f8f173a05440a685cb1646154c114900f083a0de441b8a9703d60a341978019023e0654015898f1c1a2c0c71c41eb97ce28546d88a8d0c6e1f645ce8151029a03841e5839914ee271c05180a520f600641488249048e0a04073811b13e618545eb8617132226744388b15114607ac0f781c48503) (ReplayFast.packedGroup 6 0x15841b88cd1005204b406d83b708720e3a0afca4b06e216e41c7800b0026280c525815f08722daa0afc7cd0572280c15e82bf0806057c04c80730b8b1bfc55345b9974610e45af45838cf628f43d645718432223c5eb42b994060ae45254561a1d2379a28eceef1f3a2632218c6770e4110be5018aa70dce0a2c77f8a4a882733240828b98806300c40ca44039406001c52543b596721b321d7c7530d890d0e0ce8199165d0c963ec8f9085f72e3c55342e98cce1b446a1420389ce139426f862d0685062631b8e56830f2cfc56c8a70830744042044007800e20944118aa6800f00940038181907205ce41b8aa6800f2f546968173030606041418287030e001c595818905761edc17387c104050b9e3a885b88407039c41a85831eb2166c29c820312da249215dcf6f151d06260aa8413068d061e595874905f6063a0c0c325057a01a454a83b702a2028c0c0800715020e4c0a687c10f3a1e6c43e844517f210c40318183151e2abc49f816504960b6c174905d0ff6101c0c38a8521021b020c3c75120ad060e0c1806f030e0c9415e418783062d2459f85d30b9e001c143818702a232cc5534187885e2abc3a8905c830716640b984930a3a060c2058a95084e107421d806914620af4163828307620ecc3e9907f14ea2abc4fa80e7191a16e43f2860f0baa34845568b8719d6268c6d041838a3a061c003817310c6100c136828705060aec09a814d02a206240c183b508660b1c22287d314e217541738aad105e201c1d7870285cf166421982c70d9e1f4c5a98a8f091a0b9c4c88e470ac2259c4818a970bf9158621982c70fa62a3c6238a9d0de62bec1d742bb88060a0c143826d000e218c28e818702e60eec217879b0f3a1ebc3e08aaf14e21754547848d191a063453a8aa700c60aec051882f127e2ab467080e513ea06cc5eb823913223e5c54e451d8ba2415a201c325076e062415e43af8b8a0ebc2b886a50ac2100c3d086730c96147440d45618bd619121d7cd2f12fd001e0b987a906e20de41bd8d41000e0af4163887d050e0ebc1d68445032606343e983bf145e1be437986a5172a15842dccc8d1509158640380e70ac216e44138aaf20fa29c45568a8f0fb23f344fa4b878c3234422b0c553100e192c2ea856120fa42242034a2f8fa60dec1bc837102e628bc50b8a31153a3234542907d13ea2a9c37f882f14e22ab460e8b87128128be41c85cf0e05001e003882305710efe0188c6285730d6455340078866089c6a08151031a039c786879f077e0ae41ac87a902e6351408f811700621a8c55587b106e20d6450a835906f20d7c0b98a2f169e2a0c4f98a9b0fca099c333838b118e233c5788ad50a722a3400385b9183629ba6a2c35906f60df400c4d4180c6350441a8eee9a830df41bd8063003105ce145817313260af403180691a7b3bbc5204d358e462a22349c6f90d2534be2418f26999f22540d144538a92114a299cad1199e14ca68ac8d11171344e2a4847908a5338e33c82850d911ab613686cf0ea61ab43e48ce281131eac73280888b07043c84b430793e628241838a2e828315040a0858286930d243738289057d28b6059821f0ca927ae1ac844485db27ac1f182ec93d727ac5164935926a2c32059c0b30ca9343e33886a09a1b1c243ac439d8f2a0e742c14a338fb21f945194a4d80de17240ca4a33949a2f9c5194d0985a20b2c59740b38166194a682c1150252137a48fcb5f123d05e63d486c4815705e4055817a923f2c6c38f891e99f71cb467d4c5b84be03ec61341b187020cbc0d880a298a72cac0ca478f8b52183407f8c530f1e418462d4d03878e3ba267dc26705e5338e33886c498f3038463c4cbf8f560ddc5d844218df22df21a3c7cd152a32fc57142c391be05541198a048533002c031883d08420b0c1a3829899c3053408590a51dee028a012cf61155d008e01280230719333e82890fe947f28fc5414cc5918a0f62661c19b033a2af251fca85106a28fa5d5c7c9092a17b2589c6710dc22c4c5d58a64966f09dc02b89c901762da412d833b067a2fba562cac5221d2ca613b8369078a272459b83a28e1b00841278b290e1a0f441e681ef019e211265ec615119519be26e8abd0cde447265ac9770eb1315e0aa8a04973f01ac54a8862971b04840ca909918d52ace2fb851a84733f6c11c461d8a8e18745594b6f833603a40e249bf87ea315a0f0d005137e078250ec7c90a8a2dba236c46d11e62432110cb8d173d02ae0558220941f0b7c5074733943a1cca2ebca1d0bad1df650e877c90432874410404f943a013a0e9ca1d03a514ce50e85328df7287437d4409943a1022658ca1d1ad1181e50e8606994f28748724abd943a2af213eca1d04f92ca650e8b28806f287401b444d943a1132438ca1d10e1087e50e821e806b287401a4c9b943a3f0a64bca1d1e25322650e8d4098df28747734c5d943a396a61cca1d1d5d30d650e8db4981b28746dd4c0b943a37ca5fdca1d1b0d103650e840c844328741104b83943a2e0a5f9ca1d1b312cbe50e8b2e97e328746b944dd943a1372420ca1d1081212e50e884a922328744884913943a244a428ca1d10a10f7650e83dc90db28744364097943a025a42eca1d10b9243650e890c90b3287442c4bad943a2eb25f7ca1d17f52fb664d8a8497d72a541dd42df905a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185462141618a9215140b0439d959a24c41ce83a68cbf15144128861092a0a1c3e485ed18e91976090806b18a5191623c81290aed0a1e3e48286885f210c21745af8a8a16bc2ba461d8b821872303c13b160618ec0fb45e786d20b8c5a38bc30e1e0904358407980de01e22f0c2051565164625487fd0e56244a28ec67506fe1eb226ac7db0fba2432262c7910a7a421430344a586da407a21ac36d14a510be5f98b82884300f446f41fb83f6028a143c5450b620a1a1dbc37b20bd0ece689857a87630a4433c86e50d910eb63768ce286b719d4210434d8a5a17044ff84992169087e31a87e31b2a3fac0598bdd043d0a1e24a89ed050e2c021a3c677227d0bee5f38a30858b19c43618a9f0e2628aa15cc5c70e150a1e104851a850709dc63c41839412060c50541d782aa16d478787cd0a8a124c735859112de218c5fc82c30666082c01e4183906a281a0afc08100fa04be1b4818282132d7c87483968187102c20886fd0889017e02f83cf0bc2179c061405f91ca0cac45289910bbe200a026ca4b20ae05c4557804d1406057c1418a4b00be2a3c7268aad0ac20424542405f949641740b88aaf03ae28c40268a03149610bc34b815f050609b420189e506e20d1c04c8561150a183466d8991162a017c49f8e550816324c5538631194a124c7de405f8c1a336c4cd894b132e24a44c88b1512be0cac2d487e5014a272c52f805f14ce04bc36780e71c5633ac74a871d0f2a1e446c88b4721461ad20ebc04d06e2292c1f1838e82ef38ac1cb41719ffa292a097c9971252267445185a918ce27d407c82191b0901365258ffd009901e637c82c680a73254518404d9406100c21782b91496057c0268a85050627945578aa700f21bcc029812f107205dc41d8aad03ae2a3c0ab817113ea15245ed893e83af39541a387a917bd05de41c86f3155e299c49f8e550a9220ec0b8caad13ca2a3c2ec815713ea26847ed9080825f2abc4f2804d00f2014c2498a710de62a1450b8283084a0ecc1d683b1152a20e453385ad127e152441d8aad025e17642cb86311566119c77880e4825f2c7c5478aaf0c6e102c0708aad02ae324c4fa89a3151632da029c6f3009a2a1423b812f152a01b4298805302cf134c2d88498825f0a0c7df893f009a2a1423b82871caa12640298c450f361d3203cca17153a01e479a8667155e09b40b38a71107204bc32282c482cf20e421c849d155e059c4fa8aaf0dfe39f40bb41678cce272c52f83e707f228c4505836317161cb41338d331322265c0508d1b02e2059c295895701f603ac81d86cd0d3221dc26a883e82ef03dc0ab8bd7151e267472a834711a2019c1af81d7071501e650b8a9d155e0a0c143826d107220ec55681770dfe0bec4fa80f702ae08645eb8a8f133a228c5ac8079069a3e5472a434d952a10f4298835a85f72dcc2228425194905de3338a8514e21914505812f13ea2dcc4d0844508162a5420e808b103228c2097ca710b5a124c07080f702ae185410c8f2517ae2a3c70a86311e6626444ce899b0b2e257c42f894b026a10d40bb84a50cb5013655388251a462ab44f28a1701fe2abc3ec88390b521834026840b084a0ecc1d8875119d6344454789a3194a124c6d0404d9a462ab441c860d13ca16a455787d9142e03fc2a98283050e1d446758cdb151e14dc4ce89970f9a39544518929025e27d45b98c4d088a28c41fc8a0b1fea013454e8a671d3e056c24985db0b2504be30685a901fe154c0de821908ce04bc3188d8500ce017c2498c3d068d0b1628e8a0a809b0d8c36786ff0de629c454e866708be01320afca030572292c201842f02be0b145428a1717da0d341db89e5142e1074518836305f629c42d58aa70e42131415f42fb85f62a52322c6d121c10ede69183b90f8e2abc55683b7026a285c4f287cd151e3e0c82b434d82be0b1450b840317da2a145018a4b057210bc4f2835f06f228c415f834d14e216ac83884c58e0620bc55684c50b8b183441c451d87f227d2026c267009913163ef8a710d9e272c52f8a9d0cce3f6422f87971bee013429d853d0e4a1cac399434d8b8a0afa162d05b02be285c5018a4b057210bc2018645058a102c54a8427083a415c50587fb069a18544fa822d0c9622a415f434d94160d340528a3106c62abc3ec8eef0ff603844e58b8913220cac58a8b31079a35645a3881319261c3c54780971e6630bc45e90b318f90b163228a0b142e27941db8135058a0ee43d58eef057a0114014802b0a3a15dc2cc865d0bfa1fec40684c313ea0fe431286211fda423c32544c381ee15c2162c645141619ec51887df076e27943e687c7151e2abc16283f913ea415c0abc5a302ad0b163ce8445041e07ec88f8d630cbe168c31b8b210bfe15d46e585d909861314162465f8f3a198432f85748cf70de41f28e3d1c3a26ca322c6450cf62a72390c6f3057d19ee83882be8c8b285c2a980e113ca272c52f86670e5a191454787cd1c7a28c41b187df0cf6254c4ae895706562bc446889971fe2200c07b80fb01d6177c4148877112e40ec1668dbe8cf7285c13386670d2a1b3c15f4645942e279432290570cf60edc09a85fd0d9b1cb433380e10c6e43845e5899112622c542c386ab1f6d19ee2058427070e2aba322c5a320ad16e630a883882bf292c1b88a030572100c15e815f0726) (ReplayFast.packedGroup 6 0xe6414d900916da1ab47a88f8f0c1a021c68889a2810f0b8c17d4039858a05e406a80b714160a9c14f82a504ee09cc01c8399053620d441b83e5184e021c46388cf162a300456a8a830b52157c0bd8db91a3a0e7c09b8c6f089640245b686ad087a0092225c85d12d2127436c43e5816e05e416283e501a910f642e8969087a118436c443d81c2303c3c68812810f0a9414f8c27119a2b0c4678ad518020b140bc80d502c602dc153827300723d5c2d48d7b02fe05ec305844b1b72347410c813717e221b4637866910ce11ac34c88550e4e021a1f2c0ff1ead0b160bc8277016e282c1f287bd0d9e20d480c82c520110f9605b827705710f4e1b08f8f1ec23de452d8d3306a724543804179808602da06ac0b702f2035413b87bd0d9e2c8c4f1417981aa02dc367827707320a6c4f181790a2a40220bcc7bd1841035605b80d5008505d629c87d90c6e166c6a340d5906a02de05b8a9d154e282c5578a4b02ea060c36b8a710f6a0a7c15286cf04ee09b441c882f155a03540bc89f5122a389c50b417994960f945708353085a05e41378b97035e1fdc1e98fed127d0f4e1f2838115da0cba137c3e506a630220bcca4b04de0f94570882f155a1c8c3a1876d171e2e5c20581af1faa26cc0bc426f87ca20bc556883906a617fc30a860d13ea2a140d2883316e610f43b68fdc834b10b44d086af10a624fa06aca0b155e292c05b8a9d154e20bc55687d9107205d40c186d714e21ed452f829f054a1b3c13b826f04e609b401c8a3106d210442f38701142e06942ff8b8f0d021c9439589a71216244c171889d117e26ac4d182d711ba238443c83d3167a03546e649a786d21ed431a87831356268c46e8879167a14dc29f853b026a2a3c20a8a848e0322e411e860316d5179e20887b5190626441958b150bcd06965258a31107209dc13689f5034a2a3c7028a7d13c906964fa83f306a61b2424a87a90cf21b1c8818e2b0ec21db43808b7319a606940ee4175816e2a7436b8a71154e282c5578a4b054a1b3c13b826d00722b6450b8839105e2ab43968b9913ca05d45d08a310822269c55c417584da09dc36782a514162abc05b8a9d0dae29c456c8a1705420a9c5538a4b107220bc5568b9913ca1cb43ec87b514be185410c8b8b1fde2e3c4ce808100fa10641cf885f18de03a40ba4ba186e6292c1f189f517422a3c364867917f338ac1ca4ba1955e292c4178aad1072297c0e990cd15092e665d08b990d922a3c5e18a3106e630fc3a88a84978710441c34ba194960f8c220843f171628c406189a7934e26425ccc7a90cf23b625cac7d906d2104459e901b079d2e3e3ec8a4b10721ff44c88b150e8e204c5478753092a1b1a4d3cacd167a04d458a87d90f6a0e1c64989a7151e18c43d38aca96031f64396880295bf04fc2cf8c2b1bbd2b6605b8aa714162abc52582a515b233c201fc6790f4e16c420a89f1007d2b6654e8ab386c234ca05bc0b7154d24561b08cbc816f292c41c8a0b155e416c3ec8ab30bba09dc338867f1496297c15382a1053e0a94367827300722b6456f818317ce28c405b89f507ea24544d38991100a183449149a7962a269c7ad87c9151d245636787231a1d02de20883690fb21ed430a8b01194e1ca4398890d1216245440989ab1352237447086d9016e2cf41e781ed10a12c0620888051322267419588c302be0c1256cc6711496297c367826d142e0d8465e89f515b20e142ee87b5118e2c545b58a3107ce2c025b5cabb132e231c1958acd06c21f642088b8915722cf458fc61118692c0653b81af0c62324c7db840b0ea626cc3624ad9942e0d84542860d1195293e338908d176a293a559caa7211a09dc3678d0e949f2a248338a4f0eba1f2459c86c68a933d8c82387ab0a92151c2838cc0951722e4228cad71571005e00b800d002a1142540c3f70391294e5188a3d9c0622e2517ce2b2001282e7cd8170937f2b7c0c147018cf21152314c7b91dc511d638085d318c201bc23a84d10a6a08c47a38fb90e9115b62e3870118c201bc23984d10a6a08c47a3810f0e91145e28b80c1058d080e1f98b5f106e15b458d8553072e248c101456d87e62d7c31589bf1afe18a2101c1290ada080a314c4df09ca18a231cc63903d21962504cf81142d281e1b48411178502ce7f580b310d925b666e818292cf1c4c361492b8c1a1ff2475c7b508322fcc6378ed0898b1b5c2d5845f157e255460c88ea896f015c36b85ab08be24ac25b88ff157e255460c84c491d713142ad48a99d3a194a452c05510d919261a981828bd70f940c144f7818a192428d84e10bd62e82062c099044e082427b403189a2122426780c5006100d67f482770f720e9c813836b082e10645f980351da921f62cd855a8bc71f642d3860d04ba357a09ec48d15d6161c29f813d165d177e2f185df0ca521de31a8e66905314ec55e47ed8fca0f3c8808cc28323063c7c38190876b19e4148906914460ed23f5c7a30fd61fb41aa85789037171c83148199ef62a12403c3831a6227923f3c38309b71de44f241ef86c6136c16887e707a20f340f788448fc716b44f247218af21c842bd42bd85120af21dbc7cd076d1ede0268a288f2f1f944d347218a8a1762381c631026a23aa366c28919211ac610a84190c0d1a5e1b484110fca0f3c6ba87828cf7173c11a81948cc3)) (q (ReplayFast.packedGroup 6 0xcde3da860d001e280452d89c703a60f142d48a8d0f7e1f542dd8a6f098a12dc02b88d5111223fc2928bcf1b720c8443a432d863e060c1f9839714b6271c18f818303ce278c0e98a8d0f7e16a40078a01078a18340738be50fa627cc10c8c4f190614dc712431f95361f64306800f1402178c6558a6f0ffa1794374428b9eba2a9a0f3c3f301a9078620683ce815b01446cf40419fd231bc47583a08023183c1b4899113360cac58a87e91296281c5a38b3105c61c3c3ac852312fa196c10d8850801f2a9c524800f0022278c1fd89f300a6285402081791551010641b800f0022278c1fd89f300a628540038553015a01047668ef9093211d2020c0ad0ff6003c00889e307f627cc0298a151ea228cc53785a700822a6c81c8740815b003c00889e315f216fc3a0404188be18640298a150da201042b180e71fca1012020c929132e2bcc17d4011801e058c0088a1502e602b44f9401182c6003c05689f3106e003c07f838302c616a40088a3100823d3c7cd8a13105a2aac5378aa90c1a3a444a08a8d132e24a47f98c1708ae2a6c37b8c4917221ea433a8ae306ae299c24f801880833e3c0088a31001e03fc30691168023003c2d480ff07063e3c306831f144e3d3c4a4400f9eae079c546800f146201045138be7142a0d847c78f51106e00447a78b0702ae102c4f983e7005e0a2c17b8d3315361bdc58b8bdb0032114c08981ab146e0782145c3e703062d3c0fa844480233d447ab81e7151a20dc31b80411cde00444f183fb161627cc24c84670ada26445378931091a16842c34041801e28c47ab87c100820cdc4f9400f9eae12b4513800713c60cdc4f981731ec2285440681e70f823aa459c8a6f151a003c375828b065a2d1219bc00713c6079c54687c11d5229bc2d28011037a0cdc2468f8f1ea220dc30a8a97043224d2256cf61095a27cc7ab81e7151a10441148f8f02ae20da256cf5703ce00440b983fb142a0f0c7b08411167a235c4d284ad1f1d079e76681e6895b2a343a3883687f7278c0038a2709860f9c51883fb0452208c2ca43fb89860f9c51883fb1552278c0038a2702e628540de8f51095a20da261c8371f1e208c55587d902e6285428484c313c6001c5138361045606f430684ad14621a9c3a88801151a26742df903911a22a6c7d880e7013e1d2421988c508891a9e0c18b4f085a40f400c88c5022e20f43e98748895b18343ec836113c6038452d89c7082225043a88991132e2a34566832b162a24a481c83cf140e2cc42c58a9b16aa3d0c12086b70d4e305c25646b781e633ca353cff50ea22a6c81c8a8c8a13278c003822b1eae08a408d85cb149a102c3a4818f032a079c52c8a6100c61422261c82315560e0c7c788370ea22a343df84c313c63ba424f8f4f087633f2261c22b021616fc0a7818e893f183466d89971252264458a8751151a1efc1c1816301fe3ba42078f4f1426264c67e81590926102c6d0417387ea3f1a056caa71f1e292441b8f51015a28540b98929132e2f5a11bce27030505ce4f180f9149220dc2d48f8f0c1a275c6ad8563151a1e1c3c884571d9a29bc60d8a9b0dee08dc3538c0504da1c8c3f08f9f12c2129c24f86b6815b278c07c8aa7149220dc2d48f8f1ea22f5c7eb8997142624a453780ad18362a6a029ca49020a2a9c0b98053144e0d847c78f5108ce1f644ce89971bea234449483c1015a280454d8c1d1f6212b65378b4f1e75014e5248173154e014c54d80ad1252265c233cf8f17ae3d42029ca49000e28040b98105154e09847c78f5117ae1d444ce8a8d11a236c402940ad954e3e3c5248aa7020a0e0c0de86190e86278c4eb8a8d0f7e1c347668201015a3d4441b8a6f0aba34442338f4f043214dc4a38631066e196c24984ad0b2e04d4261470d94020f1c38647438c3204145248823155620dc0868cdb151a26742df90391aaa23445228a0114de301c24985a7144e157429b8c228e1b2a9c7c78a4910462aac3868a6f1aaa1d060868a8c8e1b20dc2d38fd685bf154c16f8aa680b30164513409f813e089c640426b8b6a09aa16ec2dd030509ae2a28e7115ea05bc227400584ae09ac002430f861e060a357c7c90852125403786ed075a2e145bd46ad9cd20642252c361094a093c1c246818326036c0ca44a586c20e14560825f0949179e3d38e65131510de21b81828b370484635433f87c630fa04bc097067d157e428891c894b129471a4515892a2a7a1ffc3ff0305144666f89e48897041464a443d8c221c321fbc6df17fd0f964428ca6873f1d9c0c142c58e82060a153c93115d50a963cc879f0f361ef40ae8a8e853f14c403584d283ef41a45388a8f030e125446f8155182210a4612806516ca30ea0facb7319b20b740e588fa839f2c54566863b083207d45818b2d03ed05e61fb80d596be073c1cb40b7a17e028a043c35d0f0100e605b8179058a20d454180d502f202dc01c8f81106a2f04043417b94620bb48004087816e0b147ac80b702f209dc3de86cf106e1f5441680d514160a9c15280870b7605ec5588a930c1a2b7a0bdca0b073209dc05b87bd0d9e05e43ea80870b76288424e8599106e035415382a504e605ec09f86370a7235847288d3b043a14420bdc277016e1ef436781790faa021c2dd8f6c810f09dc05b87bd00723e0436781790faa166441b8835058a) (ReplayFast.packedGroup 6 0x214c15c86d30cce03147c090e10bd624f433f89c1011201d42f083c1122a1ce431e85b71faa3672060c40b0cfe1fec35982b5127a009427b80c1144e1044518807580ea3e04062c3e3094501d63598853017209841b083c10ad224542f5863d045601d453b8625088a3674172846681831acc429867f201229bc4e38a5b0ff60ad449e80b9004a1f04591870501821af47c089c1167228445468281018a251c56888ed17ae2e2431e8a3104560d02062c5a107321f640b1863f0caa07a466d8617132226744388a2d10a221641958b1511a232544be8e07020203bc0df8759108e0b541e840c1857215fc06240bf8ff61acc15a893d018202fa062c4a308822e32060c5450f7e1acc0b1802504522a6c5228d550f121ec40eb8493144e38bc2878411018a0064518851b0fee147205fc7fb0d660ad449e80b9004a1f640b18f6f0c6e1ecc4298a5b138e08a454d8a45093202fc31e80c108ee058453740c1948a1acc2638a6f1896179c30086f50f3a07d426484cf018214d2263c6b3138e296c42987b30c6e1f640b0c6d50b42123409987570eaa058454b863303e63c94454821b054f14845974161896a24ca05fca450c6e02e4359811b04563b1c0ca8135008a02fc2bb8ec30a6e312c66d8a6f1322168415340bf90a6115c23b8a6f0daa16842468c8f152d01d608d80750af502e62ff893900ea185431e4075823608ac76381950aea2d74015879d1646131c03a8099017e02e40b081db10ca300a49ec6b3001d24e62ff86150af624d608d863c924718f42298cb6924305cc31e44a59322267456688d109491d2601c84a48e1b11ec59946238b7a1f2421445678c4618f216dc28d05b633fa117c619020a159a103c22f0c7907f60d58e2903fa0f7c07282dd040e1c3231ec74913e90ebe13683ae85af0b5c1e841e78bd6369c170837f0c7a33140f383108b3711dc2e4859a8cbb026c32e491fa216135220ac5450829243e0f3844488531bb403783ad08522dea47dc11d00c60652476cad112aa38043968eac917f085459745658dba1acc80c85648e931acc4f947458b26163c2a580c50a351cde28c8aa50fa910163de8671148a2d2c4b38a2a8703047c3c48e650aee121c18c400d8d662794518822b085a1cdc83e8381127e02340ec81af0e9200341a7874487030e040d5873903b2022c04788c5080a2e5a39bc42d20fa326439b486b86820de438a46a98f821aa213cc27910d5225609482d30f520e5221ec36315721f7c5c4843d1171222e0cf889510d921d61b08b7690cf24ec49988d115a2208241ac0ff0c32158c57b8a7a891f123c351455f838e02a42938b470abd207612c82191039135664d8fcf09a91c262d38d5e8d6720d4021427181ee42e201dc6670da600ec2468c470d6609c43848c0c90ab22e451840d181a221ca0b4c1690099214e0078a0090671bcc7ed455d8a7a03c42ae47e1835a24fa057c0af1bbd1f4e41680108e3f20b41ff41ad9f1e06b43fd83ff808620d4008439f843a2fca0d6c1ad006e010a0d6c1ad072d080e4c68394835b0e3c08a8129035a0dd449c41ad8fa6080c1ff839f0e3e06b23e9c82d040708dc101450384322c344458e4a8407154c7ae8a310a06010c01b8203096e248c58d84a3072e247c3d581291286086465488ed129a24f42cc85b30fca18543da8411167618dc490450386ea12dc02143b3876615d20fac5030a0e15ca0c1c1f5030509be1378182834b06940c142038406060a3b3c9790305125e24b818281bf037c0c1476594ba060a3a7cae1030517362e681828d531aa40c1474997c2060a3a2cce903050bde17b90068e771cec0c1474394ae060a3a0d11903051ce67a481828e6f3a6c0c1470d99aa060a375d05903051a9e57381828bcb2ad40c1442d885a060a2cad073030515b668081828a4733e40c14509921e060a0dbc2f7036d131678a818285eb0bd40c144c39bde060a25bcc13030512b65638182893f29640c144759546060a233c9b503050f561ea818286830d040c14407993a060a202c97303051006673818287f72dfc0c1408b8116060a186c30d03050b6e16d8182812b0bdc04a42e585ca060a1fcc73903050fce17b874e811b02340c142e185c2060a1f8c40103050d2e1a5818281270bdc049409185ee0242178c2f705e10c5e18b818286270c4c0c14315862a060a047c08f03050d5e3a2818286230c440c143198632060a1a8c2f7080d0d3e39b8182866f0d3c0c141e786a2060a0b9c3f9030503561f88182806f0fcc0c14011954e2a0c0078a0114b6271c554828b0c1a30c4555804303ce00dc513817313e6004451883e32002035407389e303a60f142d48d11151a22246aa8b7914dd00466418011065b1d44546401193222c543c18631159a10441b487b5001e280452d89c71aaa29bc2d3801104ee124c1d5850b026a40d44f1403783ce2a9c5f38a311bce1d445468d5514de169c3068cdb1336252c4cb892913222c5419583990fb2003c50080e71fe633ac22b85370f2a1e1c29e8b31168e35441fa89f3180a124c01b876513c500de02b86610ae2149401b41e7954e2a6c0f38a27065a0c7c73f8182865b2e6c1968a6f0b761d02196c7d9001e280452d89c717f5079e54d8aa70fb218340078a0117ce28c4196833713c6079c0c185e3178629bc546850d14e5))) (q (q (ReplayFast.packedGroup 6 0x1f641f980e917861cb451881b10c7a185402087fd13ca26744688b61067e28220d8c55507ce3f541ed81a703621d741758087014506c65cb83550c4a404471640e9954e0fcc152863720d228a43d787990f3a1e7c26280e90c7a06c44f28e0514621d3c1378b96836305cc51481631b12003450490151a6d03a63ec89cb14be01044f28e6517ae264458a8f5b0e8e381c518840b0ea61d3c2f580df07b2021c5cb84df05ba06c2020c6150c6e168c1e2813f0a062c1c74a80f501d210644a2894f159a217c02044c5953a1f6431b8a2914be1774262863d0a461c9439584eb20ed13160de84c487e71fec8348a29054a1e643ce879f0e460fcc17b85230c7a131631084c5030718f451489cb14be28245df90150e0206940c18a308a471f6430a87fd13222c547ad87471462102c2f5852307b62614732815713c90fce8488723153a1fec8348a29054a1e643ce879f0aa609742b283f303ea26f42998b49024e27942b4c1570c7915965e18a310e461f6438c85650c7a18543fe8387133a102c46883d916c20f8c504456587ce33dc2aac40b070d14763cd84fd01421b3c3698b7d153914664e288d110a913f6050829b0d66016427e85190f7a43dc57444fd81421b3c75340a18142131c553856509ed0fe61fc82d2814313dc36786b30d72028468741a5922a18f44e58a5f0e0205cc0d28a30870b05642a285f90be603942b78e1e814313dc35986b90ce205240128d390fb21b3c39182c5211a0d0c3b686a30a3a028424780c70ce21acc59c8a8f0d861b1c834826d09f9031e2a38a710f9205742f985ef018e27943f18057070902862a386710d660a6c5048259091226744688b61145241a420186c30f5a28c459c85ef014114ce5148a09202a2f6462c44fd8d6613f45148025107218dc69b82fa870b15d44ec80e7024e04d431e86150432223c40240a186c61acc24480a1133a039c468882b100e0e1228ec35f09ee00942418c631bc227445148a0903ca28c401c8411202a2d844fc83a28a2b1454518837306f22824514901518b1145668c80251396297c377850f055a0a8453188b914520dc4504450f860a0c040418d0889fb28a480a83c514122bf44f244f7a0121acc53886d71539131e36a8a6e89471acc79a448995f6291a233c7c90a2910b60b9864920661a9c54a44218d460e4c22b80e71fe5021e298808682c317240b0441f8c4a023c716440386f243721e9c6210c790f4608f907b032a29040158c68879b10444d843c986ce0e3407d90ea8773099c5628c5886871acc41c8a4a82d31acc40383c702d10cb61b887cd18ad07ee1dc83bb052607ea18fc16d17ee1f2459c40498092213216aca29202a0c820b4c1690ef10b0e33487270d290ad61e683cf05960d0a140cab70a6508be411805884531ea466341e98f521a820f2c0e10f6a28320ebc1270c7906fe3ec8369082225c42c5819f113a16420c8c8c507ad05e6359885282c30dc432e8a40818b05340c840c18a8a16c47b140bf86e213f43e680bc81733fac65a4075804a016403a80b90c7a041441d826701c2292c55688390fb21cb45ab8ba91fea2eec70b822f132228c42aa8a8f0d0636c45288af0817301d441d8267004a01645258aad107208ac3ec872d0c1a24ac3a8899d151e234404c8a71017228a443a8b610716280c07389188173100c28681f6813318343844075954e016601286b300ea02e433f8853001e29240608f81138220b455487d91eba183402c80990bc604342868a6f030e1c2a04ccf5d0d662924029863d0456271c429867f02e602640518475088a107c54a8a31144e0f041e940998d662924029882d15523d7430687d901c2271c52d885302c6079404c85990ba616fc5378a8d163218dc4a389a3017d02663598a4900a618f44168aa91eba18345dc809902a60cb204cc6b3149208ac0c78f2901ce3ddc66d842d133a3dac5184059804a1acc524807501823e04029863d045602e40628173121e009403a80b901823e0404c809b1eba1acc52480530c7a20b455487d90456271c0078a5b10a6102c0bc8161021a2fec7b78a6f0dd2108402c41799eba01d405c86b3149203047c0882d138e296c42985d30b7e29bc5468b19134626520b0c6b300ea29244168aa9021a2d047b740c58132026c3598a4900a618f44168aa91eba18343ec822b10a619fc2a9831f0bc604342868a6f1ede061c24a8cbb007a1222060c6b3149201d42a987d2817f3fac51640bd973e0b0a05cc0750aa61acc05c80bd017e05e400840bf817202f42e885bf0ba6166403a80250d66058c7c08a11138e29bc54d8a8d00a622ac246863717a224c45828945134a20b455487d90c1a3fac5ee8a2c817b02f475940b9804a01d405c86b3153635545468f8f0ea23d7205ccf5d01721fec35982b50d6602fc4558a9a817f124c0128075017202fc3df860d0d661f643fd855310a6003c00887451f0204d40aa8a2707820a0c1e488d4817f1acc19640b99a5620b469580750aa602f450740759f1e1acc03a85cb150501d603a8f5c8113096446540759eb21fec35982b5004a1f640b1893d017202fc33f88530452102c06082b90cce01d4518850d19b606b44c8899d1f02270429588d1192a22bc29b8b2680eb0ae433386b310a61b4c49e8025018a3e0487080750d52289a03ac6b3004a) (ReplayFast.packedGroup 6 0x18343d8849d17121d444c8899d151e061c56688d105aa02f4608801f04560b1431e8259089501c60058aa7150a01c40a440a18b3e1f643d8860d0c6e37c472b89250d563b3a038ca090536201c4f28ee91071018639182c510062b5c60a401f8f52354c777400b8d9e028427e8a4b00161b4c54e8aa700c23cd423b811b004a02dc2a98071144a126454790b5169217044f281570c7a007c40b8edd21f1007e162801f211901c601280b708ee0a6c093814d00e227a44b6908d01d218720a6c477005225b470780e90b81049e01280b708ee2f4c04d876b0686021c07482c48237059c26640e9941211dc5e9829b04b2007c8468b97102e18942f3863d13ca201c73140b788ee2f4c14d859b105e393c4f28aad21d2030424c8a8f069a43d4592857902ae024e7ff863c80c313f400586d3153a1b3c0508477154e2f4c0128a4b0a3e14b42948b970a8e01844178aad0fb2393c87480c11ec615e454785990bfe18dc454406188ee2f4c2948b970a5a20ec556896d003f282414d8259003e0c2c4f2401f9412151c23b8d311cc618f4310857901ce26841c6867515762ed44cb8fa88017002c27e9054801713f4050800b04de00cc00f8a9c806742345c9401f8066009405084fd149606c4556806100160a1c54780931412096431b8a190b921f6407489cb14be12743968b8b070e26444ce840b12622c5446888c31fd6381c4b18a29016e28c48958c95055a2304180801f05a20b343ac897711f2211c1fe84910a82162205bc379173a20240a6824907a20ef2049c59b02c2048454e8a29178600fe38b8a30806713f40308a4b0066282401b902b16be046a019c4fd03622ab413780a10b9a2a740059091149619240128287151e18dc03085c90fb21b3c019863d17ae26444ce8b1511a2381c4b187531452021c3c08a410a521eac777862d02dd00ce0b184fd14960284012842d02e628a480a800d007234da005c0a109fa292c074826f00c227fc3678025036200fc50c80b70066024c09c8bbf1412002c0098a8f155a049c0b985eb0c7a28c430a84ef06c6232c20583bd2029049e05084fd149603a4137806113fe1b3c01281b1007e286405b8033012604e45df8a0900162a3c31b8163155a07f40938a29202a00e469b8915001a18f20fec649004a1a9c119863d088a102c2774139806e2d7a049c6cf004a028427e8a4b036209bc03080e9007e286405b89ff0066151c2e48093006e191408dcb1b0fc1024e27e86cf014209bc030803f151e06c4556802505ce292c0748a19016e27fc01986370a8e17245048bbf012624fc08d82332125046e0128a4b024e28a480a80391a6e2454518863d0bd627443fb81fc8127151c7324033953a00fc547854709c2172455682f702360b9c09c84791486019414f8621012600ca09cca9d0e5a1f6449f81d514121ffc4c8899d162a234470389630ea628a4043812792de290208dca8f0b92004c08d8a0902c2048471f84bb1f31046e39687d90ffe26444ce8b1511a2381c4b18753144628a205bc0b713fe2a7205bcaad016e01ac5c2803f151e13843ec867f024e1d4c3b08e071656028c4d18ad117ae18f4310811b035227540ed4127955a02dc035803f151e151c14d86c30d8e1e843d4867914820b9c19484c51c7e0bdc2608780816f2e1401f8a8f0a8e172414d84cf09a211dc2988a9d0ee21b0c36387a10f5219e422a8a4115ea28a453c8295098a17c41998bc307c228c201fc5c9092a287401f8aa10c821d8401e80b680c309bc07484fd01421b3c14d81390a8e049c24a85b1143a00fc55086c90c821d84051853109a2018411b801314720a5211bc49517620ec449f41278272177427e829b004a028452581b1155a27944ff8a9d0fb2297c50c8a8f024e18dc11b8a091a622efc17581570e4a1cac31e90770c4226ac28c818282730cfc27e89e504de06c455680e91496028401286cf050e286454781270c920bb44a28947162a2b4432487d91c0e1d4c3c08529172e1c1c31b89ff153a297c09c853f20ee1cac83542ed8b4618dc74a863d05da2e5c3ae874f17021e0451884bd0972147c7028653145217fc50d89a10af50bb6239841e8273192409c85a30c6e27fc54e8a5f093a160424888f909a904e62d186370fb2272c52f8931160a25144d288151fd6381c3a987810a3e14a432c86530c722e5c10e86030c221c1c597412789fa2a3c0128a1903622ab414d80a1149627fc54e849d02ae18f409c84eb05da049c281d001146104e639685a30c6e1f644e58a5f02710cfe27e81b1155a0a6c01280a1149609bc4f289ff153a1f644e58a5f093a1c8c19f828714322a3c31b85a32122140c09cca091a6234cc4e188670f2a0d943ff8139133a23440114503955a2a7484881570c7a13ac8668a3089d72f0c514815707e7409431e433f8e46009405084fd149606c455689e513fe0bdc175823789fa292c01b81b1155a0094050826f13ca08dc518833f078a0f6e6a88a28867f151c4f2833f13e218842b48a8e867f279419f863d02ae2a3c2d8865f076232a219fc127204a31d45148ddb151d0bae14d8a091a622efc731863d0c42060c4e28a8b146109be27e8aa6836313f455384fd1af903a627e8a4b01420094367851d20d228a401c89ff154e20e46788aa7153a41a451482a50f321e743cf89cb14be)) (q (ReplayFast.packedGroup 6 0x28aa043cf8f00c32a9c5258cf102ea021c514801f0d72002c5428aa7149629c401286cf053606245048061100e0aa415681730c7a04140cc8a8908ae2eec1a141998c7a28243fd8723058a2ea41a8859d1b622a3a0b9ca0901c21f644e58a5f14e219fc1f3817314620d8c5238723211a20e42ee85a70c1a25044608325132226744cb810706562c544618929168e35e418082d1059a3394337807f10d90186367800b003e1ae45258aa7010e28a40ba818914122a14030863d07ce05cc5188bfd1576265c0cc4061804a1f6430c810500c2291a0c4c67112a2379a0bac0871452002c00f8aa714961ae4367817503120f6c5044189804a20bc5568a851396297c0ce89e503120d0c1af860d03d2232c12c82c4833b340c1a1418981c200943ec8a41068608cc1ae860d088a2004205841d13222674518832b162a23441b1911717fa08fa0baca4b0d9e007c553808700161ae401282a9105e2ab45148671150a29c414d83db1412201c1a185a70c1a1d441928a8f01ce0554418818d198e2992043c01f154e292c35c800b0d9e00e40438399031205d42f24189a02a1cd45044175804a20bc5568a8502ea28240c48a3114c623545688199928220e20c4c67106e63dfa0baca85105e2ab41b085c50111021e01c8399149600940c48a09202a05d431e83e702e6021c5184175873206245049015001600e45428aa7149600940ba903f14622aec1f48997033a2ab20c4c01f0d72002c5428aa71496272c52f8a71004a20bc2f283f507c62ab431e8a31031206644ce819d97ae20e20ccc36908221f643da803911ba23844618a630756057c1e783c505520ab40ce80d303320c141f2814683130da420886190fb200e436785390b3a06c446e88e11186298c15481890fb20f3c0ce9101020603c4204884f194e34620d8c92f133a156c40184571a69062630c87d918a202863918a46803f028400f8aa682eb298c4fc903e82df17ac1ec408794c627e45fe401f8142292c00f8671093a19fc00580250d9e021c0b78a8f2092061c24a8aa114d60cd46de8b970a9627b40a9803d1dca028a0b7ca8502cf20e441780ab8ea22ab2043c49d003e19fc36c896911de12444b580250142021c51487b50072002c5428a4b1396297c36789e5078a059c547859f027e32b4417893b12662ab442f88dd157e074c1d383a113ae0dac20c84171da602aa0b3c9e51396297c3388025053629b439e801304762ab441c8ed30fb242ac58886a2829b114456941278a5e134a043c0a1154e021c367801f014219c468786a308f624fc3b68a22810f0284367801f024e2a3c834800b150a292c338849d0cfe00941be814d091605bc36c8969120a021c2a787ad02ea20e2043c6710c5e41a484680150eba059c0438c4482eb2f4458289a512662b443eb8d23155a05d43068747064e34343fe416f81422a9a0b3d06905261d8c362414d81421b3c00f8127151e41a40058a851496009455386cf0ce21b0c3a9849d0cfe1b644b488ef0922348c55681751071049e8348671092a2a8459a8127127e3bbc2a68fbd0f5a17cc38d904f08cd049e3388bfe8143028402140dd8ce21a8a050c01f00b21acc24e867f0016009436c8f5713c61c7c4b48a0911de038407f803509222aa435988371aaa080430681891519007e00580250292007c35980591eae278c38f8a0901fe00d455488371aaa028454640bf86c200e41e380ff027e167c69282ab11a501c627984ed1d1500d635982de803f052401287b1093a002c52f8a85154e007c4178aad0fb201c441c80350e460b14846892b0bba2644566832b162a1d44547854b024e0fd41f180dd0c5628c44f28187017e28a401c86971e8617d45e34127804a002c5428aa7029220bc55687510fb224ac4ce88c311a2264458a832b159a17743d88d51145200e417d8d790a1610441b483211e861b8c1548b550a2a0e3a06ec5a90fb224ac4cd894b132e24a44ce88a3132218341fa83e30c7a28c410c80f91e8a1c740e38d910f2202a43888cb0806b00945538149003e20bc55686cf001601c441c8a850c1a1f6424e90ab006a0f8c21c8751100228c4547899119fa2b3458a8a290f06142c31889e5030e332a01aca85105e2ab43ec90ab175e03741bb89cb14be1ec45a889e5024e0e4406d83bb14520f1401a41278b522ebc4178aad0fb2102c1c880e71c562e1c4a389a30e3a204c28f8cec806b16a4065860d0fb220044c8899d159a217c2858a31024e18f428281350069049e3ec860d1002266c4a58991133a1ac4451885f159a16a410c80f91e8a181470d821720263174074cccf17e503761bb860d1212110c21f843b16a20e444f28e2b01b603742d4821919720832038caa7029220e45538149105e2ab40058a85004a01c43e690b0816f2d7c7154071804a2a9c0a4801f105e2ab4367879b137e1f640058a851396297c3d88a290f9e00e42be86630e46423449585dd132226745668b1511862f9c518836908220c847a1850b1af21b8c15482ad16aa3464287401f954e3cd400f8a09154e0524038883902c600943ec800b150a272c52f87b10c1a1d444008a8f132226743e680b6803f28240058aa7150a272c52f8149004a1ec43678f350fb201c40b188390c1a007c518875110022a3c4c8899d1b6202de56688d1145240543a4401f804a) (q (ReplayFast.packedGroup 6 0x129607c86190b56117c6f44497806e0422173c7dd0fb60b9a216ca8514e210b46fc405380a60802248c1ad00b22792239cdd5100511b637286c4883313dc429432f8f1618a2186c08f062903561bf80d483bf06bc20c81df118a0c341eb430b845a0cba04bc30b012d11a61ec808f003d119e11680a2834f05440d3411982320e5a215c52108550bde361871305ed11461178aac8897023408b801e888f1c3431144438d9a2caa1f4d0d1003d0ad649a83e90c3e1cea110c5b104422eac104412f882204bc23482b488772b0460a87b688630dc464f442d8d6641341004415955a29c454e8a0916022564887434d8536013219fca31151e3a94100401786ba1e841a6833f002e1b0a00ac015036633d2104c41504122872215c72f0c26020c22d84fa8853154c5478e150b6a05543568576884f10441958b15168e281c88082e305a2107e42189748833022c0ef4409926a20aa202c48d0b4a12ca1efc3d316b901b626784c900da14d206ac0d505c2037c0d783de87fb124c6db43f98e76114a1fbc593041308241d843f58a7221f21f8c065022e06520d3c42b034e08320dec1bd0c590d460de8350825b06f40964131837a04c204ac1bd012907660ec863c83bf077c31e41db83b618f20eec1dd0c790fa61f8863c8447088c31e4225844a18f2045c08b0c790236046863c822f045c31e4125824a18f2091c1230c7908b6116863c845708ac31e43e78c4e18f21f2c3e70c790f6e1fa863c8217042c31e4113822618f2088c1110c79046608c863c811f023c31e43d98c4a18f20d7c1af0c7907360e6863c83a3074431e41a9835218f20d3c1a70c79072e0e5863c835706ac31e43cb901a192a1dec80d0ff10ec6406851a875b203432143a9901a1da2012c82700490e762138024870f1d7c0124385904a00921b7c81f00490d763e18024869b1fc4012433f8fde009219bc7c500490cd63e3802486531fcc012413d9ce604f2059cbdd016509161e08244839f1ed40e741ef89b207ba177c37b05dd00ee3c3803a864f0854303405f8fba017a191c6d5166d01c63088070863b1eec1ce431386fa0e12187c1050d6d001613380048617105c18e40c58b76239a004c00901890c1e1bf849685f71ee459442f78fa22d2a176c3c3176507b630781ec82e71acc0b942e7888e11b216fc6dd08090b561e38c5a85331bcc14c42cd8f3e32fa158c649060d0aae1e289c8855316a438e42a1801e0ea2086c10d1f1d06663fa819882e30f1c0b8428387820a0a06fc37f01bd0a5633883f682831eec0a04287835a368a13fc67307f109be359909082d30e0c0b442638d664232124c7cd19f901660d68058818b043c062424581c2129211fc323179108de58e8a708467186c27c421793961acc4e342019e8227920feca5f0d66296a015c2c7072600ac6f041fb962a0cac1b180e1047e2b4a0f6c0f90432071a0f4c4e31611078e21982271e5906fe24d831281ab035431e41b1866e1b9c41e419d83da2d520ccc2e50861062671b87fe82ff1724357417181ee30520b3cf79153904e65a3888b079d03761878e97063102fe5048a290ef22b02018ca8f075a12543e486ed202e01bc59f8b331e1600c421482631d3102f612e866b059a0dbc6cb824505420c02043cfd50c7901d663782b080b3016409c8a4a80b3405c5258037205637841c8401f83c618f2005c171001500365af8ed880170164525807514120bec02c801f153a2a9c525882f155a0d0c03a8a09001a18f404389e50da6002c54284f7093a0094641875113222a3c0c38acd162a2d6c51480390f061c0c7a14075801a18f402c808713ca007c54e8aa70da6002c5428a4b09ee009408280751452315455d899710722f5c678407581c2009403a8167151d01d683480bd0f562b22006c00d146206f402c808713ca007c54e8aa700162a1452589cb14be13dc0128343105e2ab403a842d145229f45048bbf202a1c0203ac07514fa2822006c059010e2794525801f153a2a9c0058a8507960f9c0068d4b00ea2822043c059010e02fc06e8a4a82eb08642d480f904fe3f7c22b8889128e05fc7c2866081bb2f9c50440bf810e282400f8059153a2a9c369800b150a292c4e584f7093a009451880bf02e60374514837119e205d431e83f503120664205819d151e1d1c4d189a9157e240c4a58ddc833b0ec46688dfe83330dc48348ba3088a0eec149835d02b642c20c4d06916e608b421181fa82eb16a43f28c83189e375c10c80f9132226743ca87870d161194590832b162a228c7cf863b0abd037602c8a4b00162a1400f8a9d154e02fc0b985a914621b4c0128039078a298c46a88db11ae2afc568894b134a03742b1868b105e3c5c55641738c1a33c206ecad1157e238c20883690f6a16a43f289cb14be03e407e80ed01ba21e42ab8cf1192635e417184a9037e0c8c3be40dd8f2219ac3348683109e32242ad40bf80b24152043c059154e292c41c8059154e002c5428f3500c3058c14d88071dd1016600f84f705361acc574805914e62a3202cc01f00b20a6c3598ae91492018450489e300163d5c41b89c101c21ef401280bf144e3e3c63690651f0501863598a4900161c7a00fc00b00c21acc02c8a49106e278c00f87d31f01007e005801f00c21acc54180ff098e009436780870fb2037422b8deb0e46) (ReplayFast.packedGroup 6 0x39c1ca405f8f6a0f1456685a907460e9c57884170ab2347468f8bef059e21ba023c7b5042e07f45188369084d009e01184c102920f6c25187d902ce1cb4359802b0402085c0fe8b430f6e04243da8a8502e616a44958991133a265c4cd832b162a24a44ab894b17ba3fec013874b02ed009e35983db02122a143db81670e5a199c4938a71004e0dcc37f83db0d6613641cb8eff1cfa38ac1238cc4804f13043da87d902ce1cb4518836908221b8c02f910102722114134846b01fa011c03d8026807f20bc696402b82920af426081490046059c35980cf107634b439687d90c2a20044c88997133624c44ab894b00561edc5bb829b04ba002c704850d06e2290434d87850f2208c401f8a850242058411b84290c6e30ca01fc4c102ce178c018c75103ed00ae067883b1a5a13040b386150fb220044cb8957133a230c4c8832b0e5a1acc0a48023042e07f4015825d0016346434d8c65058600c45428121007e13040978166806313040b386150fb220044cb89570e5a1acc005825d0d36115c70486650a1a178c3a88a71030e2a3c3728aa1092a1dc4264402b819e20ec69684c10c2a1f644008991162a1acc0a4802316860d64015874b0dce405c0188a8502123ebc26283e3013e42547ad8a3080631acc01184c102922d0c41d8d2d019e059c30a87d910022644015874b202e1ed44cb89290e5a085c0fe85530ea200c411b85a70132117c239855d04d21e541cb84270df900ae1ac84c102ce1cb4359866702e22a1408481211f5e0f8c5188bc3151e16d47d585770d9e00aa0b8c6b302ce3a044088a70819f008c08c814881971c3c3f640838a8a1f2424a85b1041206dc5d840238982059c0a48a0904ce008c69c808302f2103410083c71cc620da041c149154e28240118d39019e20e416c8aa702ce1cb413384c102922f5c30a899d132e23444ab817116c227945bb80cb01060d7c3c98c6514821a6436784f700d614c422b8b4909a5020e260814905b2059c5eb899d11a22d845bb80cb150a05c44f2899712ae230c4c8861505361f64396826701c2085c0fe8ae51f62039c08080ef01062a3c5b3842881072c5426081670c6e381c7f58083055a365c6e8841e81072c5418083050e1e020c0e190770a7e17a2065c4c117ae2674468817113ca18543ec81670e5a099c0828b7101961d440fb835f0e290b6655384c10fb2059c0a485b90a19033e2608d3902ce28243db804d06c2033c26d8d32819f033c50480231a721edc1b08149154e2d0c41c84c10292059c3ec80cb150a1cb413380e1042e07f45eb8615132226744cb899913362c54468895712963ec4073810101de0d1411b842b01723afc0c48699094e12ac7458bdd0bbe196c31b820f04362a3c2a188590b6a0c6c64040b9962a13040b386690cd611342898847017221da067c167004634e45a18aa70ff6052406782e71071033e41c81670cce282426083590ff6099c30a8ebf082a1b3c79c40cb8e5a04145ab8ad71f61008e5048149019e34e428e80231eb208bc10083c7045e059c39687fb0772273436784f70f7a3a9a011c51d141234e40678149154e20e40b3872d0536099c10b81fd09822e2c4ce88d11186032c10088071df60f2469989c319f644ac45d836500461b5c41f84d709ea0c14181833b05b1032e0b384c1171626744688b6116ee265c4ab90b720d2264458a8931150a2a9c3ec872d01c2085c0fe814902c608ac49a8529046e13dc8928f030f22365c3c984631f6221ec06580cd0a5a0f440c7893f02aa0bbc3b783b48a5b16642da90af151d14a6542893504562d241f881950a4701ac69e451d941234e406781490a3a20dc26087d902ce340c30685e30402143427882368a3b282469c80cf02922a9c28e8b77107213043ec81670ea2340c30685e313ca143411581f68a3b059c26083c1156511fe6968f8f1a41110e09281130031033e4298343141211fc69684c10fb205e43db83610292214c5a18359009a059c13380e11a662e2c26d8991133a265c115832b162a23444ab8fb108862a141118237221e1b9c0678a3107ca27ac0cfc8c500d20b1a067c411140e2cc41718b47079e162c1688759019e067c44d897a8887039c26087d902ce1cb430680991ece1d445388667030e110a23fc149105e214a101c1d707b211fc101451b950a2a3c70a85b110c114660eb83968a2b0f4c2fb81dc863b04fc18e450f823227740eb85948397072c1eb4505824a24fa27ec3d31b390dbe1b78aac89f3171c33385450c522f144a98d4c89d70f645cb44d19c56364a15ec22f154d027e2da86c1013e065421982bd1655110e03786ed09a206521a2c6ed149a2cac1a2844289b31e945af8bf888cf089423344bb89762a9a26ac06f0dda2d2452684d19e1610cc221440d845e052213ec369081a09f2267c1110246139a1dcc6b313c62aa41e38cfa85cf282413386670f6e2ab402684db13ca134439683b90c2a086407b88cf119a2aec4508ad51586265c0e384cf0d32200c04080830aa60b9a268ca090f6e013426d8c58899f2fb454285a90c1a3c5a266ca090f6e136c5f68c2682330f6c08c44c58d820b1a1b7c36f029113060a484bd870a3d4455344bb870a0522111c935149906a613683aa822f088c0d481dc8217045c085893e897316f45ad41f583ea3882254c28521d1))))) (q (q (q (ReplayFast.packedGroup 6 0xfec715828900520864096854d01b6016c2ed8c8b13b2030c3b9405b996631c40ff820b0889009e429804513ca1edc54289cb14be00fc0b38bed02d2009c22f805a804f00fc542860d02ce01144f285a90f6e0d841f784c10046272c52f823d0fb2328c5f683830f6a01346f58ff30e4a1cac492892f11a21ac426682570d0e3634013405b8c1a059c2d4836107de13043da87d901a6095c348868912563f7c4c8899d132e23544448947134610d4358892900b6442c421821d10b22fcc18440d38b5213043da860d0fb2059c3c7877f0e4a1a1446a89a301a6105c18440cf9396130452f8a85008a279401f87b703a62a3c02681490046059c33380cf093a124c2ed80d9141200dc166838e81b3059c542845f09821edc3da803f0c1a01144f2804d1396297c3ec802307062fb41b08c171bd6249449787250e5610d457888d10a761ccc26640cf90a605240118a710dfe033c504803707f6019c6f0838e819f059c3338853150a01144f285a909821edc3da89cb14be00fc3ec802317da05a41b080cf0eae1d540698deb1fe61cac49280d115e210d429d873281a718340b385a906c20fbc26087b50fb2119406882570d2224ac4c88af1086a20a2068c5a90c1a1f64464877f1112251c4d189011a3d033e0b384c10fb20d8406786670b52074c3da802301a637ac7f987250e5624940688b15086a21dc39940d382ce13043ec8361019e18342d483ef0cce074c3da846501a2095c348892b1fbe26444cb8889128e268c21a892900b6204c421839e81a318342d483ef0cce0e243c78d6f119e1c944868ad51af5033e2d480cf1bd63fcc3469060819f1a3c345878e819b028c16e83d6808b2d0c0bc84c1007e1f640118059141203840a4816713962a143db860d06c2033c06685a708be214c0d886e70ea2336c65788a720ea2a3c4c8899711fe251c4d185370a7a1f24195892917ba307460b89210456039c24f840b1926204c318875302da24fc0a7818d14ea165c02288c5091628c425885250271033e011805914121edc1b0860d1396297c26087d901c2059c33380cd0b4e117c7408cdb1302229c392872b132e14f44ab873305d10336538802302920d2c408885281972bbc1d5403f829200fc42940bd8aa605245478e15013d02be0578a90815b0f6c5af817681330b8c518408394062794115822280bf13c403285228047017c011828a80fb186c22d8fe71005017e011834280570da42088a0701960b8a013c84b157a22640d080d88047008c2608167029207f410b802b0402009c553885304ba017c10c807d0ff61cb43ec8615015a00445eb850d146226744cb899b05720f8c80088a312ae252c11b841901ce015c2d682c31b2e1a6c0e285710c0a034c64b407d804e06e202fc023004e2a9c260814910a600ac100821703fa059c1ed81b90ff61cb400881d71b2605ec1c88b7717862ae43d287ab078a02645468991044216cc1e640278056080410b81fd0982052401181670d66128c3ec80270c2a017c286807d150a020c5bb80ad14620f8c4049001052243a2056c16709822e2c4ce88c30e5a097468c899712ae228c4c88b150656185410c80bd0dde2dbc37d80f5108644b443640838d6600ac10084a3004e017c03e8a850c2a059c26087d90a1a09745c5899712ae267442f89991322055c54782190e5a085c0fe814900460e641e287b5015a28c41f180cf01063194161869b046e015c3f188910856118c0be8b21019a144a056c16709822e2c4ce88c30e5a097468c899712ae264456680bd175a03d437d407d8c2a059c26087d90a1a2e2c4cd894b132e255c49486b302ae2a3c10c872d0aa616a407c892d1dbe10b429b87910c621b9424a8e01159605d415781350ae1017e0b384c10946009c5c5899d1146264458a832b005608040ab861504321acc10b81fd0292008c3db87b500be2a1408483e3146210445b7858b02be44040e380f5008e212433380d103e1017e26087b502ce128c0138b8b1336252c4cb8929133a228c4c88b1513321854015820104321f64396821703fa16a407c892d094a07b41548d951ff62f744b2860b0f22020403e85271962246c48b884710ba09541678278804f128c0b3872d0d6600ac100821703fa052401183db004e017c54281d71b262ddc04c80ad157205ea056ca8503ae059c12e84c10e5a26444cb893112ae02b41b980cf1c021a6c332879108ae04bc0b08a8f1c2a0a940ae83470af21fdc27541618f6a1cfa097ca850b32168c84540cf878a130427b803901062a3c2d18637063a2c1a056c991078a267435888b7162a0cac56687b50fb228c41b484110dc6298c59e858b01a600e4056813881330f140b3825d09821f6439690b7159e30a44a9895d12ae1d5c3aa833d0d62265c42887fd0f961844489405f804e008c260814907b6128c3ec81670e5a1acc01582011256178c4c88997133629c4498892912ae252c85b8ddd0dca2a3c24a805f16ee2cd4268405f8982059c01384a30e5a1f64495899712ae42dc494802b040226444cd894b0b52008c0a481731ff6267445b8acd04ba120423583db042e07f41e287b5008e026402f8d97016a10ba02fc1670e5a13043ec892b132200ac10085a91336252c4ce83c5039e217c12e848108d611944cb85e3042e07f401c868300bd02661b98795081e) (ReplayFast.packedGroup 6 0x2dac0fd83671322247a030c16108d201761e98b96803334b40598023124201840418b7702ce098400983c7070605d4260802306c2085c1a98a31011a1acc03a80e7024a044c02e8019046e232c06a85c70bfe036a03ac02302ea13040b3826100260f1c1a989210d6600bc042827706c21b4c0b1801f00ea2a342d987bf09f20ff203ac02305ca1fd41e3817509822c1c03a840b0ea63f840b7408d804624840ba84c103062a9c1ec83d30c9203b2030c0b30046248403080838a322822030c1750982004c05980231242059c1e3826100c21acc5bb8875042e0d4c518802f010a020c09281130032232c18382e10bfe1fdc3fa82b1061a3672041c083003d02164908225045a11d446280a305ba072c18a401f8d66008c00f846909f9020e359829b02c6008c33b82e503321d4c03a8a8d0b661514062812d0aed01d61e3817509821f640b385a3160e04fc70389ab11a2217c46e82d51df63fa4475401f804603640ee801f0b8e06ac046848712fe037c2bc406182ce098400983c7070605d426080b3004628a44e5818306a60f641e980971461004e05e80130401000e00180d705ad004e0308023124205d4260822b068202cc1178935079619242228423152a1094045801f03b20f4c0dd801301b90186068820100ea02cc49a822f0456008c490803902ea13042488061010a02dc50487d906c203f40418a0314e2127c1e5840b028228c40a185ff03ba0fa40cb85b5212a0f3c6838f5a8287059c368836102ea13043ec87b10cce2e244c08991132e2b341958b1512ae0f3c6bc8f5b0b163cfc0ce80d704f60eaa0a0c935045e08ac4908161118a0f4c045826f07aa076207ec17509822824011822b124224d4234822f07822efc0c18aa706a60f4c3248a3101db2e5c13782e5062101d603a80bd8a2203b405e407580ea02cc1008023124205d4260822b126a21ac11783cb0c9211142118a950116007c0ec83d318062d9417a407581a201d2076c3e7004624841158935003e112c076848717c615e43d183f881db24d41f385c90fd60ad41d940d18a2208bc69040bd8ff600e440c40758982008c01c80750a1e07940428201004600e42878a0900c205d401384c1045e24d40418a03079602f40118935124208ac24f840b069608bc538836102ea13043ec81670c6e16843a389ab134626a44708ad112060504068826d019604d40a18a75118a28c455c8ec11f9e302a068c6e7057d01d603a80b7939608bc4d6407580461244504808500c201d410040b3807228fa03ac02302ea13041e0816704c20d4c5188921007208ac51f822f126a0694553846907a601d204bcb970e9e0f2a042ca29045e274a03ac74f172d014e1188a04807300e47c7805280c311444f34053a0b600e626081750046059c3ec860d034200e43598043035a3e04070826100a6366c2d480ff078e256c464878f14621dfc0fe821701da1c942f588d5128e268c0688feb0c6e18d454689111962196c107806116ee0de420e84ac80c32fcc139898880a7008c01c81ad1f021acc0298201004600e40d68f8100860684115806107822ddc26080390086059c0d08023035a3e0413086b302ea18341a08a3117121d444ce88d1192a039c4db8a8c80c3130401c80430456059c0d08023035a3e0413081750c1a28f4518834110ea232a01cc149030e06840ba860d09821f640b3802314be272c4f285a9007203e40768bfb10022e1c4ce8997128e228c49482a903da158c0548527123a21a42358084807301840ba860d09821f64400899d11a226445668a5f0342272c0c389e514520f1453d8a0900ea00e4059407582ea183426087d902ce20044ce89910b52266c4a581a1078a073c3da899712523fec42f8b15159a2b4404b8ceb1a3a158c3ca846b170601d420b88eb04a22fba04bc1750c1a13043ec8167100226744688a7b141226442d4899b129606841e281cf0f6a265c4948ffb162a2b4407380fd012e01d46fb86890ab206241af8392816b1f341b88a9515c60a345d1406180c228240118921016e02d2076c17509821f640b3872b08ca37aa05ac0231242364a030c175030e279403081a08167008c2608a6301660a1c51840b38982298c0bd409781da03f426087b502ea16a40d0860d0fb2059c5ee80970cd609441b5807510f22554666409781da03f40b3872b0e4a05d42d4860d09821f647698abd0c6a02ca03ac8b311aa0f1426087b502ea008c05a809700e9061e0d08187149506862a9802702e9061e011805914122efc4e58a5f02ea183426087d902ce1d445fd8801151e061c4ce88d112c628a46d881551462325407381050456063a0b0c01f03ba023c04681ab035e2e5c0b0893e82fb41a4149876108d905de091839482eb06040a440db8fea036a03ec72b00f9037e3d1854701bd05ce229881a82e300dc0d6876716be43a20b0c7f501bd04be011857303ea04b6243831682130e9c1d0836d11d503d664a819b0009036652a80d501b1036e3d187f720c5036600f857b03ba02340d5844e81a706b424b40cf82261412061c0d5080e1fdc3fa808f172d016e72083bf1ce101161248fbd0816373a01fc5ed00530fdc2c64027968605e44e584c114be2a1402289e5007e1edc0e98a8f0b521ed4306814900460d2c3ec8853019e1f243738027141200dc2ca874b1dfe)) (q (ReplayFast.packedGroup 6 0x185410c87b50fb20f1400581630ce2030453880570fc6008c55386db200228c420887971676221c44f88b1128a264431a80279c362dbc5b489b9100a1ca455e40238006179455340138bfa0f6c0eb8a29078a004c2b382070b5e07745478197027e2e54281401b8006075c7e88b1b072a24fc13f8ff704060172009c00303ae3f4451483c50016058c3388aa70db617948008a311c0a2a3c15280130f2e29c444388b1128a015c3f18db916d2006c47288e311ae268c53183af05c5006e001841106d22a9c2f287d91396281c1e782d10596006c46b89a505c61df43c1401b8006065c36d89cb14c62cf41368135026e293c40585dd09ca006c422401f8006058c3388a0914061b845ef8de113fe0e4c25484be8027000c10483d31449001633f800383fa00e451f8149000620b40a4801f0007052482e801302ce008c2608149000a05c4504808d04c2038400181750fb218545eb88af1322265c4cd893112be255c4a58d6b0e56009c4f2805114e2124c2318f0f151e18dc01d8c3280a300140098023098205240b88a09011a009c4f2817500062f5c4cd894b133a23440b382610c2a1f6445784571322199c0288a8f093218dc277840b00ca0d045188c950a56039c29b8e3e80cb00e45a48175041e195c28f84cb00ca062c0c28eef1d860eea028c167004605240b88a09011a09842a28db11c7e28c40738c94804f059c130800302ea13041e38e6280270524009882d0292004c00fc22f0402059c01184c1029200140b88a09011a09840018175078e398c69640138292417401184c1029200140b88a090006059c0468261002627944358a3106c605d45eb899d11a20e2c077810101ce265c4ab8991162a1f944e5829b01c200e4553801f14e213dc03e80b90d2a14ac392851320ee14fc214401f82ce008c260814902e228240468261000621ac518836302ea2f5c4ce88d10716039c4c88b150fca41a407080391692017c3728b4d032a0bbc49f8b2b08f238340be4013800a059c01184c1029205c4504808d04c2000c0ba83c71cc64172002c039000a000c2608023150a06b47c08a1f02ea009c1e0816704c224547bd400596ee007c5048149000a05e4416800309820f040ba816704c22454696400582ce007c50484c10292000c0ba80050782098448a905c800b05246908a031396007c504836102ce014433384c103ca000c01c8175155a1f6430a8bd7130226444ce8997133614dc1958b1511a2255c4a582ed13ca025c53886d11e7e004c5188411168e281c1718783079e1d540cd800500fa144a009ca71000605d4556861509821f640a48023069617ac1e5808f0b6a052401185eb0696027c08f8c8d05c2004c097898704dd027e0a48023069613147d387750701025e00f8a0900062ab40ba84c117ae267446882ed13ca280c03784c10292008c1a5817507961bfc163405196ee130400f81e5141205240288f8d003e2824260814903ca4174028c36102ce13040a48003007205d401187fb0fb218545eb8991133a266c566832b162a23444a5896305da02dc0bc89e5140601445188411168e281c7ad82e30f060f3c3878e15151e18c40cd80f50b6a05fc4ec8101026a08fc12083aa80a313040a48023069600e40ba85eb0eca0f2c64684d514e20144047ca8f010b168475d4051804606c42298149191a027a00fc023035a125c0a440198a820512004c0070b6a2d9c0aa800916ca2782009c2e10621000e0a481fd17aa34b400c80130046059c04b801f016605c40018a09078e098451e8a3101660a6c0b1802312420214391802f0d660142042c41d06f2248404280610f8212b414b400382ce025c011801902e228241308013078e007c369800305e50146011817102ea130455382eb04de0182001c217004600640b88a0902ea184430185ff02ce025c00f86d309821ec433387d9002624843918725000628c4158841d010a1112001c167121a030c4668857119e252c4638b150656137445e884b04c20f1c01c8175004613046bc8363168e14ac597800310e6014431b82b70b4602c2030c921083a1004030401f807228fc047809702ce0064009802302e228241e38261147a28c40118171124205d4260801f0e4600bc35982eb04dd007e0118921083a100404280610d66403c00f8291088501860428921154e018432480cf05c20f5c0e68314811f006404b8175002602cc04785ad0b4619340118171141205d42608217046e031415c82eb04122a3a047c167012e008c00c81711412098400983c7011e0bcc10b81750c22180c0b384c10e4a031448680c30c6e193c05e88f9119e08dc22488ad1b65023e0ba86110c0617fc00c9069012e13043ec80130072008c0b386cf09ee28fc10b8171141203841e38261017a3a9c55380c5011e1c1c3a79077146234544d540c581c205d4308860309821f640b38725121a41dc4cf80c2811f00e451f84f702ea008c2608aa705d609bc5cb8355011e38b2061c261078e223456d40bd807228fc0ba84c10c6218dc50e82ba812f0064046c179009901d60458318803334b45bb81750982059c0118013016600640698a09078605e4429821700ea020e32489210186033c0418225045a021405188c504de0b740d783d681071924490816100c20d3c1728315011607440c84075946210441a9823d0c06) (ReplayFast.packedGroup 6 0x2245148aad0092280c1e08009150a1f646fa8921005e297c5018a290782272c0048a850c1a08f451887d91bea00ec8584063950a3ba44f2402f879600240d280970c9200ba01dc1cd038606e455081b101aa0a3c01d8f1a809300245428aad0c1a07340ec804917ce073c05680d11462018c39184570fbe279440185a901f2265c4948ff2809317f45148a0903b200245428aad039a1f64066877909b601245eb8105132e385c4948a8f04f229c42d38ff308ae0342024caad0fb20d840708009150a183452f89cb01a61d4466d8a8f1322265c4cd827906562c54494894b14e2169c68b821f17ba043c1f28a31082204e488083cf108a0c3c230826500f60122087caad00122a143068cdb13222c5407089cb1336252c3a88a8f04f229c42d3821f06562b343ec83cb151e1f24115836101c207641ac89eb107a102c409875303a205b4136810b127e0eac0a7819d14ea0f3c4628a30819b2ab43ec8a0903b20024542860d1452297c4e581cd1bea034c14087511dd2336c46a8a8f13ca26443e4822b0f2e28c41f280cc81a7073c04b83ca80c700240e681ff03aa0a2414280d11656113c47d820b023a20f403185d50866054c0c640cd83b20f2c4f5840b118a26241368adc80731fdc2a58d27044e054c32081b5041900ce0d781df045a089446280cc805f0364009c48506310026009840d1a52002200aceef17d1002625d8a4b002a2ab482b8aa70fb2004c0048a8f20d207340d2802f16721b0c0c887530e463a3c703402f834a004c03e85c900660a7c2a38e651a79005e01d83ca802b297c00a40138026005c02187bd032a073480c82f70fa9005e0d08013949617f452f8d23002e004c55689e5004641541cc87b704b20f1c5259069039a398c0698723179626744688bfd146200e41f2823f005d034e0c88aa6811f17fc2f783d9147a2e5c3fa8a30808f0df42a2808f02b23ef402380e4812302dc0928720811f13941e9811306261c8200bca5f002e0dbc6918014802f297c3fd8016803f023c0074017949617f400ac149155a2a9c00b8a2900261f641c1803b04e626744688b6114060d6401d81cd034a034c0f4801f040a034415f82c70692151c14280691656113c04880a3021e052c4d780150366063c3d2856b1a4e076c1a889ea802f005c55640518a8e0f940d7851513dd005e0098a2913ca005c1768abb132e2f5c82b40178026008c55387e714520644391801714062f645b04017834a06440dd80170eda0c7a00bc1cd034a034405b820507a6151c2278017146206943ec81cd04e626441958b150f2e1e6434b401787ca06da009c0130086065480c82568027292c5568013141201441b88017154d01460098a0900a20a1e0908de680a30144553427f8e360ea2001cec9000509ee34f800284f3111c00142738912000a0f4c1e9000509be13f800284d30edc00142298452000a019c0330005099e210800283cf079c00142639066000a130c89500050976247800284af0b7c00140c18182000a12ac59b0005094616d8002848f317c00142418bce000a11fc263000508e6878800284470b4c00142218dd6000a107c5490005082e14a800284130d6c001407980f2000a103c2990005081611c800284071a4c00141ff9626000a0fdcb25000507de198800283eb2f4c00141f1902e000a0f2c74d0005077651d800283b31b8400141d1961e000a0e7c58500050736338800283971cd400141c7946a000a002c00508e1070e36f8002837727fc00141b994da000a0d8c9f7000506ae3bd8002834b1b6c00141a19456000a0ccc4370005065636e80028323291c001418b8cfa000a0c4cc050005061e2808002830b369c00141838e86000a0bfc741000505f687b800282f7430c00141758d3a000a0b8cd77000505be85a800282cf42b4001416194ca000a0afc789000505768338002828b28940014143800a41220a0d01d000504de63f8002825f15b4001412d8a12000a08fcc37000503f67df800281eb2ed400140ed9aaa000a06fc4c300050376729800281b718bc00140d992da000a06bcd0b0005034e5ef800281a31a8c00140c78de2000a062c47b0005030e002846e817b0d5c00140b988fa000a05bc483000502ce350800281631a9400140a18cea000a04fc6730005025e1628002811f1bcc001408d8dee000a03ec4770005019637c800280bb1bd4001405187e6279402881571071014600186db06e212dc83486710aa638542b082911436092c2c18be70ec20bc2023c205076100ee2f280028073151c2014013955a05242fe818100062824009849113ca04842cd8a2917ce29c41cb83db0c2a009c40280a1154d009e30a8a3108220da43da89cb0fb226444cc832b162a057c50383cf05c62d1c3c1858b05a2066c4858d3f008e1cc422e84fa8027004c556401780060d7433886db070e07a400b86c302ba27fc59c401f80061b6c7ed40139496007c50485fd002600e401b83e3146206040018a291396002c14d8041151e0a940138a710dbe393c53640278006185410c84110f6a1f641e289cb02c619c43f18b3b0c6a009c8298796804f015c30a8219078a221c44f88b1128a26440134039802606040018a291396058c338855300822a3c01c90e90a360dd455386db148e08e435187230ade031a01cc003139628a402082a5151e))) (q (q (ReplayFast.packedGroup 6 0x170c400860910b61f6c279890d11e6220400080c2807700ac00e400b8b7a058c0fb82550a8a280c504815f001600cc3e681551dde014a005c00900160304073854514be272c30a857d1452405413b824506c2301c5eb8801118e0cdc197402b8b7a01bc0f18078803b2ab400e800d151e27940ab85fc803b2ab4006849d003a00ac02189e506e212dc54285fd01f216a430a8bd7170e26744cb8947114624a433081ed0ac6364404080a90075010e03e8545028a03042d88645022a09ec21885ef037a341428381848057010c01589e51452280c54289cb0bfa002400680f90b520f1410c86150fb22e1c4008f4506722c8446a8889133a1e5429e863b064234744518bf501d2404a015c043003a15f4006849d00ca2f9c4e58a5f13ca28a45428a310fbe03e42d482190c2a2bcc6eb8b2106722e1c4c8899d08ae251c4d1832b1146037c15481ed042213b4040802b11ee030a021c01d0a8a03042d88645022a09ec0f28aa6803b010c00e8a09100e018a00ec34d0039010e00e8399001a010c504880713ca1edc02582591cc617f2025caa700fa031c06c4043801216c4060814500fa0194021812b01ba019c07e8a670a0e046c1ac85348087092470f8425073a2ef41d8401d8012003430a849d09b6010c50486cb1396297c4f28a29150a086471880bf06c216a441a8cef18f61e3429e853b119e2aec57f88d5003a22844cb813b03da08cc0e280c3014e23c4479889304fa068a021c00909b6003430a8545018216c4073804300960cdc02f8a0913ca28a421d8a0304320d8413b88c7119e2aec00586291142265c45a878b16b20bfc401405f8012012c19b80c101ce16c42a284db141227945148aa7140602fc1b08277018e025c00588c70c52199407a404b8182039c26d8a0900932f5c4ce88d1158228a2021c00f0182039c26d800d02fe28241c2803197ae2674468843a801b0034117800d106e002400680ed093200c402e86b300fa171c0be817100da082403384e109c60f640b940318d663d640868a8c801b415c0068119001a08ac5568a090062010c0198099151d010e0188a5f139628a40218045954e280c03283591e7100c65428031154d010e5538385007b0024306827702c61f643a88245100100ce3e6815511be16f40358c1117d500c60638030805f0e141158db1083a00bc1d68445034e2422018c07d0b9224d40b381f5131e3b0c107400d815a0032012c0090f720f1413b8991133a2b3442f8fe90211005601387a9014205dc22a400d801a2ab44f28a09002a340c02640159412279426d8ee8801b2a14056800d004a2ab44f28a09009a34c400a80a10062096401e8033146100f645c8abb132e1f7c3ff8aa70e4607c2019c015014200bc01e8b9701b62a9a00ac04d002a096401985ff07b20f4c5cb8a53007b027c1bc841d07ca33dc0f88aa68067033c03e85790f4e151c2298033154d0056067807d002900ce0c581f0804b2ab4004800d09b6297c4f28a091452280c0058277004a08ec0188b6104b222d446388cd06760cf4566885705060acc0258bee8063028403e8921033202c42a383d30e4600cc2bc8a3101ce0532012c00900fa033c0608a8f027e0a0c46a8ab716c2005600a83d907a608e45cb809f0161008e3d087a9013e441200ac5790f3a15e44c687a70f46151c229822304de02f4882400d80ca01f400681f5154d003610480cf0126080a004c00d00860034416800d0086003400a86b30012004200ac00d0046005441b4023801a1ef40ca87d518e6095a00ac00d00863d4400a82011a5a00347c080ff0fb2062458881a0802b00343598009150500366948a4b03022ab40128a4b14e217f400a800d06e2005c0048a850b4e07345eb8023132e24a41334025955a292c2fe8015001a005c105849d00122a145eb87511322265c5478143162a24a425c84950522279449f8d5b0f0e011200bc3db1aa100566948a4b20ae292c006804d14122ab40128a71002e0024542860d154e169c12c80e1139601ec4f283850fb2336c00a83251322266c205841d152a0414079832b162a252c2c58a31014a2f741b18138802b0034834801500122a142d3860d009a096419280e7020a08ac0068009150a1d440118a8f02aa012443140179496415c52580170bf900965258087155a00c4012800d00be173c11a819302a21a040e180890f4a290404d803d018a113c50d883904fd02262e7800d00be08d4340867b038600240e680ab011204c2055c00d00be19ec11a85cf038641a400483f102163bbc69e8a1b166a154404d883909d20ea204cc7510bf900f62e7803d024e028a018c1c3093a07340448a4b00122a140069069002a34f41ce82310061021e556808720a9022606280d0810f28244f2807b801a01340048d0315090126114818c8077149c72180c2805f0de420e83e5010d0036525800d0301009e1bb811107290036691800d1495008e0d28aa6801b17f4017804900122a14556860d1452297c01180ab151e00ec66d800d14e22f9c013400d80122a143068a2919b6264458a81cd0386003455083e30ea6026201dc00907b6003455381a5039500361058de1007600344f2403b83861f645148009150a297c4e581cd03a62a3c0dc81c71fa21c8c06880e7048500be2fe8049140628a450483c106c200245428aad0c1a) (ReplayFast.packedGroup 6 0x7600480970c921f6400084931e1e2a3c115892101061114518840b152a0d8c3a3808b13560c544708c2c801b000c1cc80011412007400689e514e220743db400d8012002c403800307321ec400089cb14be2ab44f28a710f6e1f642d680571d5600ac07380eb01f600342ec8a8f091a18dc0998eb70eae1d5401085ff11522c842908525117d0086004848d0aea1c84018853708ae08ec2578521157900361cc87b704b215143e6800d0bfe0f641e9808f1196008c1af87ac801b15144e58a5f13ca0e643db87d914e216b402b802b01ce003401082688057002412c838d1882233455d821d042a215c4cb82b30bae09d442840218012096453889e500ae16b452f89cb0f621c840c3845714620d8c5fe8a3d118e233c55d86030c220cac58a88ad132e2d1c5988fbb1dd62cba006c0cf0019007655380090016000c50488070732000455689e514e21edc755801d04e2222454c401d80120e643db89e5000229c402b85ad155a1f6452f89cb012e19240308921146200742ec8a8f091a18dc0f5802b006217fc5c49117147a22a4590899d0042093c292821511a230e2018c091124500ae00480a1025a04bc0588b9708ae0f7c20280e7120e2344569401d8012248400084930f9a00ac067800d07b20f4c00e8b9680571f342a280970c9202841bd81e704d204bc1288319077a119c04585fb0be62a54051815b04190076011826f008e139a006c0090f9a151424980910e4225fc05c8c63008e05647de80230bee0392005c34d000734a400480010006002c0b1800d1396297c5568a0914e228a45018bd704ee2644122893112be435a006c0090016000c0008aad141229c45428a2914060f0413b800d003a2a9a006c00907820d8452f89cb04b2013c00688ca803b0d840008a7114be272c0418a31047a00ac006cc1f151d002e001800d00162a12006c4db155a27940068a088017002426d8001155a27945048a711452280c02b8bcd001209dc0008a71154e297c4e580831462142c208823d1a6e011446a88db0ca22dac4718ad1180210f478e4003950a000c0058a090002003c00f8359003a2ab45148bd713222c5401883511462025c11082e30a2e33b2018ca29000229c45568a5f1396003c1ac801f02c617ac0188039151e385400485b5001e0d6400f80010926098c16382bf00d2126c4628033007e07743cf8799037a17c41f0403980122f5c4c889310b421234277839b152d00ce2da826b1ce202840b2815d0072028a018c00917ae266c4a58991159a0d843d88031122a04040778253057e2124421826d110626241f68bf30b4218dc6a4401d8012002c00f800f06b220f40018a090f6200042498aad14e228a43ec8bd70c2a0d844c8899b159a0cac58a894b010a2a3c70a85b5003a28c42088a070f060f3c1648631032e16342c78937139e1e6c09a893f0352092a00ec0090b6a003c00f8359003a20f40008493006600fc3cd879f03d2025428b81bd01c6231466b40338b6a003c1ac801f04d605ec050837f058e0594034809c8007002c5048001001e007c43a8359155a29c400183e5146228a452f893504c60afc136802b151e16d420483df09d500ae0048411008a1f643d885a1174e032c4d589a311c22b4466d8b1f1795000e1ac822b13d60b1c0348935057e0ccc00180a3040a0f4c08b401d8012025c188849b057d002e26d8a0900162ab44f2800d81ee0122005c01f001e136c504829b10ea00345568a290fb200cc015800b14620f9400e400b93ca297c4e58411008a2dac021800a808b00243d8858b174a3b02021c0eb01f610443ec8b6b104243ac4c8899d112e0cac1938da880570f641e9802a80670a6c07380cf0016028455d86bf0165007600080910e42260c05c801d0057098c5cb401d830e06bc1858050801b00241ac80011242025c0c18319016e0c44045849b00e60b02000cd2900020602005c9e5009a02fa000c001045e003400589e7003a2a1c07c860f0432000407680af1ea1007600e800080170024000805d0d6600ac7c0873700160042015c00d0002007401580ed00663d440ab875113b900ce53f8d0313bd00ae0068001003a03b4015803313f63d42019c01d14263d44643815713b900ae53f89df13fa284c774401d80ba4064005c17d0b8e01f402e86b300da3aa427f8c7680032ab40048001093200740068a8f001609545f38a8514621f7c7af8009003a00340008b5309322a3c0058be71462127412a8a85217a297c4e58a2900120da43ef85390c2a385c5798981020603c44c88997133619b44278847065624a44a588f507ea030c276865b043607040f0400b941201140058a851992041449788d1180e28a46648929132e1d4414d8615176e2e242098a3104b200aa005c5c90482002a015c009073a0cd419485eb16e9002e55381f10eee05ba000caad003a00040058a29006608c4196400b803a000400681630afa272c52f800b150a01640158b4317ce28c42fe803b80120da413b87b90fbe185466d841113222674566832b162a09343f488c31e861bbc1e78b470336051c43f8883110a210c1ee8ca704b63462000c00d003a282401d8a03000228a401987cd02aa08c450287a91dde031406880c7154d0006004800b150a041452f89cb0c2a15f40b1849d04ee301c12288c7159a0a0c81081f3020a)) (q (ReplayFast.packedGroup 5 0x8643d887d90c2a104459d836911aa236c46b88e3129626945038b4707d6198200cc009000600dc04b864916be12dc2ca831106320ddc24d802d0282191a009c00300020f6c0138b5f072e075c09184cf0396191c26f84e5011a2e5a003c001046d000e0018f51000e08bc00140078006001c41b400f802602c2003c00700063e043598f5902f2278c1e380351dd234b2003c003105a002400084930006001c0058f810d6605e44f18a6f151a131c004848d0c6e16b40bc8057078e1acc52d89c70732038469681330fb21d5c3aa800d110e23f44c88055080a01c409e8b05134a2e9c3ad88711aba180c5c4400d8012123431b893112be2c5465085871e462e9a005c7c11c5e15142d9816b005200fc2fa805b02e9001e004800100061acc24982a1000b1efc2a285b3007e39e42ba4003830217f469080090006000453885a7155a18343ec8a0914be272c3d88aa7000a336c3a88991133a265c4cc899b151e0cac58a88d11252252c5ee8d17001a058c0038db1009a28c412c8363049a2d1c64a8105020e339410f81ef145a213c4368abd1a7e329c22c807f09f5001e004860d19b62674468800114e2169c553800d132e24a468b899b1296264458a895f06561f6452f89cb0f6228a45b08a03003e0d640038105064a0ce46758ff304ca094c3c88459057e2af413687550d76128435a400780120d840b187b117ba087c0038a31082244041e7830f108a09941c5400784560f940cf8444800b00245538003000229c42d38aad0c1a1f645048a5f13961ec404b800f19b61d444c88997151e257c4948d17000a001c6d8800b009a3aac518810516c61fa41928ceb1fe60a7412f824f0f2211648538abc800b297c4e58553000a28a401e8a02801f2a9c001800114e2169c556860d141200364f281691909002e324822b1242111403a8a94800b0024000800f003e0d640c18097057e12140df40039a422a14004800b00060e643d88001092600340b18f0f141200744e58a5f155a29c43db8aa7151e1f6475589bb091a18dc0998eb70eae1d5400c891111d20014518802109de3c94109841a800b00243ec8637003204cc3aa87570f62123475b80050045006639886110a423a2a002c00906c604cc3aa87570c6e12343d88911108221fc4788019118e23f4002805509662cbc151880f1af100660048637091a1ec41958931162a2cc45758019152d008e004836304b21ec45fe8a3d118e233c308832b162a22b44888b31114900861f2802e803b002400084931e1e28243d889cb14be2ab45388aa7151e1f6475589bb091a18dc09987570eaa007430a8f2511523adc10d8213054d) (q (ReplayFast.packedGroup 4 0x15c2007c00507321edc14d8003002e0dc425b8001001e110421f8de721d204a405080b500ee06ac064811f0129003e0018d510009001e0018a811559001625e847f0302001c009800f000a07f410b8b77045e00740b1800317ce28c4008801500762a1200aca8f026e000a008c00904ee18dc4078f5a801f000c08c80058012001430a8013000e003c0fe821716ee080413b83c50b5a004415580bb0646096c17e80251009004625a88b2801f00240028013000e000c0008493035a00dc24881fd042e2ddc5538041012e192454783110632003c2ed8485059a035c05883950f4e39e2007c00309220f1401b81ad00022c6c130854504f6378449f80b1072a0b842b780e7146222441e68886800b002400183db000e004c36a87fb0002124c5bb8277001e08041e28ee1002a1acc0088005151900565af8a2f00120f1413b8a310a16104446a88d905f6238c42b8a0705f202ea007c00307b600040d68015154e006c04b8649001d004e00c8012803b016400140198012000c5a181d50002214c00f820704f603440b0844f0242091c1ba825c8027004c003817910a600645a18b770402002452f89cb04321f8c30a87d90f62000c000849317ce007c0a0826d14620cfc2088b3b0c6200747a181350b1e176c0fd85970f361e7c12e401d8012) (ReplayFast.packedGroup 3 0x149030200047a885fd000300041178003000e0002001c001045e000c0028001039210e41d28a8f0ea20a1c51f400180023e3c00740018012003c00280010926004c0058015040200240088615000a1f643d885ad043205e40068f6e802b00240008493000a003c009800b0022276c0ab8a688027003c3fd83ff000500463fd8003000a0fcc1ff400fa0ba00240018005002e279410c800114e216b41cc87b70f621f6430a800f151e0036586800d1289003e00487fb0796000c00280170c2a1f640008a7113ca16b41cc87b700ae124c3e6800f150a176c07c8ceb03f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h32 h56 h58 h60 h82 h92 h122 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),(R Z3995 u56 56),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1546,Z2330⟩,⟨⟨Z264,Z3425,Z264,Z264⟩,⟨Z944,Z4135,Z944,Z944⟩,Z1757,Z2542⟩,⟨⟨Z457,Z3654,Z457,Z457⟩,(R Z1098 u30 30),(R u101 Z1936 101),Z2693⟩,⟨⟨Z574,Z3833,Z574,Z574⟩,(R u121 Z1280 121),Z2191,Z2908⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z3295 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z782 u32 32),Z4042,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1582,Z2362⟩,⟨⟨(R u71 Z331 71),Z3456,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z977,(R Z4159 u60 60),Z977,Z977⟩,Z1821,(R (R Z2589 u82 82) u122 122)⟩,⟨⟨Z482,Z3703,Z482,Z482⟩,(R u7 Z1139 7),Z2022,Z2748⟩,⟨⟨(R Z623 u5 5),Z3881,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1362,Z2228,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3318,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z823 1),(R Z4071 u32 32),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u128 Z1648 128),Z2421⟩,⟨⟨(R u71 Z367 71),Z3531,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1019 u82 82),Z1857,Z2636⟩,⟨⟨Z509,Z3752,Z509,Z509⟩,Z1210,(R u57 Z2080 57),Z2792⟩,⟨⟨Z656,Z3922,Z656,Z656⟩,Z1396,Z2260,(R u121 Z3029 121)⟩⟩,⟨⟨⟨Z180,Z3341,Z180,Z180⟩,⟨Z879,(R Z4098 u60 60),Z879,Z879⟩,Z1727,(R u128 Z2480 128)⟩,⟨⟨(R u65 Z428 65),Z3589,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1054,(R u101 Z1891 101),Z2677⟩,⟨⟨Z545,Z3786,Z545,Z545⟩,(R u57 Z1239 57),(R Z2142 u58 58),Z2839⟩,⟨⟨Z703,Z3955,Z703,Z703⟩,Z1499,(R u37 Z2285 37),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3200 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z749 71),(R Z4013 u56 56),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1552,Z2339⟩,⟨⟨Z284,Z3433,Z284,Z284⟩,⟨Z950,Z4140,Z950,Z950⟩,Z1763,Z2551⟩,⟨⟨Z462,Z3661,Z462,Z462⟩,Z1106,(R u101 Z1940 101),(R u37 Z2703 37)⟩,⟨⟨Z581,Z3854,Z581,Z581⟩,(R Z1312 u58 58),Z2196,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3301 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z795,(R Z4047 u60 60),Z795,Z795⟩,Z1590,Z2376⟩,⟨⟨(R u7 Z338 7),Z3477,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z985,(R Z4163 u56 56),Z985,Z985⟩,Z1831,Z2594⟩,⟨⟨Z486,Z3710,Z486,Z486⟩,(R u71 Z1161 71),Z2049,Z2762⟩,⟨⟨Z629,Z3885,Z629,Z629⟩,Z1366,Z2236,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z154,Z3323,Z154,Z154⟩,⟨(R u65 Z853 65),(R (R Z4075 u32 32) u56 56),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u37 (R u1 Z1672 1) 37),Z2433⟩,⟨⟨Z386,Z3564,Z386,Z386⟩,Z1023,Z1865,Z2644⟩,⟨⟨Z519,Z3760,Z519,Z519⟩,Z1217,(R u121 Z2100 121),Z2800⟩,⟨⟨Z679,(R Z3932 u56 56),Z679,Z679⟩,(R (R Z1416 u32 32) u60 60),Z2264,(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z184,Z3380,Z184,Z184⟩,⟨Z883,Z4106,Z883,Z883⟩,Z1731,(R u57 Z2493 57)⟩,⟨⟨Z441,Z3608,Z441,Z441⟩,Z1062,(R u101 Z1901 101),Z2681⟩,⟨⟨Z552,Z3793,Z552,Z552⟩,(R u57 Z1248 57),Z2152,Z2856⟩,⟨⟨(R u7 Z713 7),Z3959,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1530,Z2299,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3232 u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z759,Z4026,Z759,Z759⟩,Z1566,Z2343⟩,⟨⟨(R Z296 u69 69),Z3439,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z958,Z4145,Z958,Z958⟩,Z1788,Z2560⟩,⟨⟨Z472,Z3668,Z472,Z472⟩,(R Z1124 u82 82),(R u37 (R u7 Z1971 7) 37),Z2722⟩,⟨⟨(R Z596 u92 92),Z3873,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1337 u92 92) u122 122),Z2219,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 Z3306 128),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z801,(R Z4062 u60 60),Z801,Z801⟩,Z1597,Z2382⟩,⟨⟨(R u7 Z342 7),Z3508,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z992,Z4167,Z992,Z992⟩,Z1840,Z2613⟩,⟨⟨Z491,Z3716,Z491,Z491⟩,(R u71 Z1169 71),Z2056,Z2773⟩,⟨⟨Z637,Z3898,Z637,Z637⟩,Z1384,Z2251,(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z158,Z3328,Z158,Z158⟩,⟨Z868,Z4080,Z868,Z868⟩,(R u101 (R u65 Z1698 65) 101),Z2439⟩,⟨⟨(R u1 Z396 1),Z3570,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1032,Z1869,Z2650⟩,⟨⟨Z525,Z3773,Z525,Z525⟩,Z1222,Z2112,Z2805⟩,⟨⟨Z687,Z3938,Z687,Z687⟩,(R Z1472 u30 30),Z2268,(R u128 Z3084 128)⟩⟩,⟨⟨⟨Z188,Z3386,Z188,Z188⟩,⟨Z921,(R Z4111 u60 60),Z921,Z921⟩,Z1737,(R u121 Z2516 121)⟩,⟨⟨Z447,Z3632,Z447,Z447⟩,(R Z1073 u69 69),(R u37 Z1909 37),Z2685⟩,⟨⟨Z562,Z3816,Z562,Z562⟩,(R u121 Z1265 121),Z2161,(R u128 Z2893 128)⟩,⟨⟨(R u7 Z720 7),Z3975,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1534,(R u101 Z2311 101),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z3246 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z771,Z4033,Z771,Z771⟩,Z1572,Z2348⟩,⟨⟨(R u71 Z320 71),Z3446,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z969,(R Z4150 u60 60),Z969,Z969⟩,Z1814,(R Z2566 u58 58)⟩,⟨⟨Z478,Z3690,Z478,Z478⟩,(R Z1128 u82 82),(R u101 (R u71 Z1997 71) 101),(R u101 Z2736 101)⟩,⟨⟨Z602,Z3877,Z602,Z602⟩,Z1341,Z2223,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z3310 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z809,(R Z4067 u32 32),Z809,Z809⟩,(R u128 Z1636 128),Z2389⟩,⟨⟨(R u71 Z361 71),Z3519,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1003,Z1845,Z2619⟩,⟨⟨Z497,Z3722,Z497,Z497⟩,Z1177,(R u57 Z2067 57),Z2786⟩,⟨⟨(R Z647 u69 69),(R Z3910 u32 32),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1389 u92 92),Z2256,(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z163,Z3336,Z163,Z163⟩,⟨Z875,Z4090,Z875,Z875⟩,Z1723,(R Z2460 u64 64)⟩,⟨⟨Z410,Z3577,Z410,Z410⟩,(R Z1049 u5 5),(R u37 Z1883 37),(R (R Z2668 u56 56) u60 60)⟩,⟨⟨Z535,Z3780,Z535,Z535⟩,Z1226,Z2126,(R Z2829 u56 56)⟩,⟨⟨Z699,Z3947,Z699,Z699⟩,Z1495,Z2274,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z247,Z3401,Z247,Z247⟩,⟨Z928,(R Z4125 u56 56),Z928,Z928⟩,Z1753,(R u121 Z2529 121)⟩,⟨⟨Z453,Z3645,Z453,Z453⟩,Z1077,(R u37 Z1915 37),Z2689⟩,⟨⟨Z569,Z3823,Z569,Z569⟩,(R u121 Z1274 121),(R Z2168 u122 122),(R u128 Z2900 128)⟩,⟨⟨(R u71 Z733 71),Z3986,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1540,(R u101 Z2320 101),Z3155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3183 u30 30) u58 58),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z745 71),(R Z3996 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1548,Z2332⟩,⟨⟨Z267,Z3427,Z267,Z267⟩,⟨Z945,(R Z4136 u56 56),Z945,Z945⟩,Z1758,Z2544⟩,⟨⟨Z458,Z3656,Z458,Z458⟩,(R Z1101 u30 30),(R u101 Z1937 101),Z2694⟩,⟨⟨Z576,Z3835,Z576,Z576⟩,Z1288,Z2193,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3297 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z785,Z4043,Z785,Z785⟩,Z1584,Z2368⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3458,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z978,Z4160,Z978,Z978⟩,Z1822,(R (R Z2591 u82 82) u122 122)⟩,⟨⟨Z483,Z3706,Z483,Z483⟩,(R u7 Z1145 7),Z2026,Z2753⟩,⟨⟨(R Z625 u5 5),Z3882,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1363,Z2230,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z827 1),(R Z4072 u32 32),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u128 Z1652 128),Z2429⟩,⟨⟨(R u71 Z368 71),Z3534,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1020 u82 82) u92 92),Z1858,Z2641⟩,⟨⟨Z512,Z3756,Z512,Z512⟩,Z1212,Z2086,Z2795⟩,⟨⟨Z657,Z3924,Z657,Z657⟩,Z1397,Z2261,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z181,Z3353,Z181,Z181⟩,⟨Z880,Z4100,Z880,Z880⟩,Z1728,(R u128 Z2481 128)⟩,⟨⟨(R u65 Z431 65),Z3591,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1056,(R u101 Z1892 101),Z2678⟩,⟨⟨Z546,Z3787,Z546,Z546⟩,(R u57 Z1242 57),(R Z2143 u58 58),Z2845⟩,⟨⟨Z704,(R Z3956 u56 56),Z704,Z704⟩,Z1527,(R u37 Z2287 37),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3209 u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z751 71),(R Z4014 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1553,Z2340⟩,⟨⟨Z287,Z3434,Z287,Z287⟩,⟨Z952,Z4142,Z952,Z952⟩,Z1765,Z2553⟩,⟨⟨Z467,Z3663,Z467,Z467⟩,Z1111,(R u101 Z1941 101),(R u37 Z2706 37)⟩,⟨⟨Z583,Z3861,Z583,Z583⟩,(R (R Z1313 u30 30) u58 58),Z2205,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3302 128),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z796,Z4049,Z796,Z796⟩,Z1591,Z2378⟩,⟨⟨(R u7 Z339 7),Z3481,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z986,(R Z4164 u56 56),Z986,Z986⟩,Z1832,Z2600⟩,⟨⟨Z487,Z3712,Z487,Z487⟩,(R u71 Z1163 71),Z2053,Z2770⟩,⟨⟨Z631,Z3886,Z631,Z631⟩,Z1367,Z2238,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z155,Z3324,Z155,Z155⟩,⟨(R Z859 u82 82),(R (R Z4076 u32 32) u60 60),(R Z859 u82 82),(R Z859 u82 82)⟩,(R u37 (R u1 Z1677 1) 37),Z2435⟩,⟨⟨Z387,Z3566,Z387,Z387⟩,Z1025,Z1866,Z2645⟩,⟨⟨Z520,Z3762,Z520,Z520⟩,Z1219,(R u121 Z2102 121),Z2801⟩,⟨⟨Z680,(R Z3933 u60 60),Z680,Z680⟩,Z1447,Z2265,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z185,Z3382,Z185,Z185⟩,⟨Z884,Z4107,Z884,Z884⟩,Z1732,(R u57 Z2497 57)⟩,⟨⟨Z443,Z3610,Z443,Z443⟩,Z1064,(R u101 (R Z1904 u69 69) 101),Z2682⟩,⟨⟨Z554,Z3794,Z554,Z554⟩,(R u57 Z1250 57),Z2154,Z2858⟩,⟨⟨(R u7 Z714 7),Z3964,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1531,(R u101 Z2304 101),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3233 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z762,Z4027,Z762,Z762⟩,Z1568,Z2344⟩,⟨⟨(R Z297 u69 69),Z3441,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z961,Z4146,Z961,Z961⟩,Z1791,(R Z2562 u58 58)⟩,⟨⟨Z473,Z3670,Z473,Z473⟩,(R Z1125 u82 82),(R u37 (R u7 Z1973 7) 37),(R u101 Z2729 101)⟩,⟨⟨(R Z597 u92 92),Z3874,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R Z1338 u82 82) u92 92) u122 122),Z2220,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R u128 Z3307 128),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z802,Z4063,Z802,Z802⟩,Z1598,Z2383⟩,⟨⟨(R u7 Z343 7),Z3509,(R u7 Z343 7),(R u7 Z343 7)⟩,Z994,Z1842,Z2615⟩,⟨⟨Z492,Z3718,Z492,Z492⟩,(R u71 Z1172 71),Z2059,(R Z2776 u56 56)⟩,⟨⟨Z638,Z3900,Z638,Z638⟩,Z1385,Z2252,(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z159,Z3333,Z159,Z159⟩,⟨Z869,Z4085,Z869,Z869⟩,(R u101 (R u65 Z1703 65) 101),(R Z2456 u64 64)⟩,⟨⟨(R u1 Z398 1),Z3572,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1038,Z1870,Z2651⟩,⟨⟨Z526,Z3775,Z526,Z526⟩,Z1223,Z2117,Z2806⟩,⟨⟨Z693,Z3943,Z693,Z693⟩,Z1473,Z2269,(R u128 Z3095 128)⟩⟩,⟨⟨⟨Z189,Z3388,Z189,Z189⟩,⟨Z922,Z4119,Z922,Z922⟩,Z1749,(R u121 Z2519 121)⟩,⟨⟨Z450,Z3635,Z450,Z450⟩,(R Z1074 u69 69),(R u37 Z1911 37),Z2686⟩,⟨⟨Z563,Z3818,Z563,Z563⟩,(R u121 Z1268 121),(R Z2164 u122 122),(R u128 Z2894 128)⟩,⟨⟨(R u7 Z722 7),(R Z3976 u56 56),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1537,(R u101 Z2313 101),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3263,Z35,Z35⟩,⟨Z773,(R Z4035 u32 32),Z773,Z773⟩,(R Z1574 u32 32),Z2349⟩,⟨⟨(R u71 Z321 71),Z3447,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z970,(R Z4154 u56 56),Z970,Z970⟩,Z1817,(R Z2567 u58 58)⟩,⟨⟨Z479,Z3691,Z479,Z479⟩,Z1129,(R u101 (R u71 Z1999 71) 101),(R u101 Z2740 101)⟩,⟨⟨Z605,Z3878,Z605,Z605⟩,Z1347,Z2224,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z3311 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z811,(R Z4068 u32 32),Z811,Z811⟩,(R u128 Z1641 128),Z2392⟩,⟨⟨(R u71 Z362 71),Z3521,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1006,Z1848,Z2620⟩,⟨⟨Z499,Z3724,Z499,Z499⟩,Z1183,(R u57 Z2070 57),Z2788⟩,⟨⟨(R Z651 u69 69),Z3914,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1390 u92 92),Z2257,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z164,Z3337,Z164,Z164⟩,⟨Z876,(R Z4095 u56 56),Z876,Z876⟩,Z1724,(R Z2461 u64 64)⟩,⟨⟨(R u65 Z415 65),Z3578,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1050,(R u37 Z1885 37),Z2674⟩,⟨⟨Z538,Z3782,Z538,Z538⟩,Z1227,(R Z2138 u58 58),(R Z2830 u56 56)⟩,⟨⟨Z700,Z3948,Z700,Z700⟩,Z1496,Z2275,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z259,Z3412,Z259,Z259⟩,⟨Z932,(R Z4126 u60 60),Z932,Z932⟩,Z1754,(R u121 Z2532 121)⟩,⟨⟨Z454,Z3651,Z454,Z454⟩,Z1083,Z1931,Z2690⟩,⟨⟨Z570,Z3824,Z570,Z570⟩,(R u121 Z1276 121),(R Z2169 u122 122),(R u128 Z2902 128)⟩,⟨⟨(R u71 Z736 71),Z3990,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1542,(R u101 Z2322 101),Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u71 Z746 71),Z3997,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1550,Z2333⟩,⟨⟨(R Z270 u5 5),Z3430,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z947,(R Z4137 u60 60),Z947,Z947⟩,Z1760,Z2547⟩,⟨⟨Z459,Z3658,Z459,Z459⟩,(R Z1102 u30 30),(R u101 Z1938 101),Z2696⟩,⟨⟨Z577,Z3837,Z577,Z577⟩,(R (R Z1310 u30 30) u58 58),Z2194,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3299 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z787,Z4045,Z787,Z787⟩,Z1585,Z2373⟩,⟨⟨Z334,Z3467,Z334,Z334⟩,⟨Z979,Z4161,Z979,Z979⟩,Z1825,(R (R Z2592 u82 82) u122 122)⟩,⟨⟨Z484,Z3707,Z484,Z484⟩,(R u7 Z1148 7),Z2029,Z2758⟩,⟨⟨Z626,Z3883,Z626,Z626⟩,Z1364,Z2232,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z141,Z3321,Z141,Z141⟩,⟨Z833,(R Z4073 u32 32),Z833,Z833⟩,(R Z1653 u92 92),Z2430⟩,⟨⟨(R u71 Z369 71),Z3550,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1021 u92 92),Z1859,Z2642⟩,⟨⟨Z514,Z3758,Z514,Z514⟩,Z1213,(R u121 Z2093 121),Z2798⟩,⟨⟨(R Z675 u30 30),Z3926,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1402,Z2262,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z182,Z3359,Z182,Z182⟩,⟨Z881,Z4102,Z881,Z881⟩,Z1729,Z2488⟩,⟨⟨Z436,Z3593,Z436,Z436⟩,Z1058,(R u101 Z1898 101),Z2679⟩,⟨⟨Z547,Z3789,Z547,Z547⟩,(R u57 Z1244 57),Z2145,Z2853⟩,⟨⟨Z705,(R Z3957 u60 60),Z705,Z705⟩,Z1528,(R u37 Z2291 37),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z754,Z4017,Z754,Z754⟩,Z1564,Z2341⟩,⟨⟨Z290,Z3436,Z290,Z290⟩,⟨Z954,(R Z4143 u56 56),Z954,Z954⟩,Z1773,Z2554⟩,⟨⟨Z469,Z3665,Z469,Z469⟩,Z1112,Z1957,(R u37 Z2710 37)⟩,⟨⟨(R Z593 u92 92),Z3866,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1314 u30 30) u58 58),Z2217,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3303 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z798,(R Z4050 u32 32),Z798,Z798⟩,Z1594,Z2379⟩,⟨⟨(R u7 Z340 7),Z3483,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z988,(R Z4165 u60 60),Z988,Z988⟩,Z1836,Z2601⟩,⟨⟨Z488,Z3713,Z488,Z488⟩,(R u71 Z1165 71),Z2054,Z2771⟩,⟨⟨Z632,Z3895,Z632,Z632⟩,Z1378,Z2241,(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨Z156,Z3325,Z156,Z156⟩,⟨Z865,(R Z4077 u32 32),Z865,Z865⟩,(R u37 (R u1 Z1678 1) 37),Z2436⟩,⟨⟨(R u1 Z389 1),Z3568,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1028,Z1867,Z2646⟩,⟨⟨Z522,Z3763,Z522,Z522⟩,Z1220,(R u121 Z2106 121),Z2803⟩,⟨⟨Z683,(R Z3934 u60 60),Z683,Z683⟩,(R Z1469 u30 30),Z2266,(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z186,Z3384,Z186,Z186⟩,⟨Z917,Z4109,Z917,Z917⟩,Z1734,(R u57 Z2503 57)⟩,⟨⟨Z444,Z3613,Z444,Z444⟩,Z1067,(R u37 Z1906 37),Z2683⟩,⟨⟨Z558,Z3795,Z558,Z558⟩,(R u57 Z1251 57),Z2156,(R u128 Z2887 128)⟩,⟨⟨(R u7 Z716 7),(R Z3965 u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1532,(R u101 Z2307 101),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3234 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z765,(R Z4030 u56 56),Z765,Z765⟩,Z1569,Z2345⟩,⟨⟨(R Z298 u69 69),Z3443,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z964,Z4148,Z964,Z964⟩,Z1799,(R Z2563 u58 58)⟩,⟨⟨Z476,Z3675,Z476,Z476⟩,Z1126,(R u37 (R u7 Z1974 7) 37),(R u101 Z2732 101)⟩,⟨⟨(R Z598 u92 92),Z3875,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1339 u82 82) u122 122),Z2221,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3308 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z803,(R Z4065 u32 32),Z803,Z803⟩,Z1603,Z2385⟩,⟨⟨(R u7 Z344 7),Z3512,(R u7 Z344 7),(R u7 Z344 7)⟩,Z995,Z1843,Z2616⟩,⟨⟨Z493,Z3719,Z493,Z493⟩,(R u71 Z1174 71),Z2061,Z2780⟩,⟨⟨Z641,Z3906,Z641,Z641⟩,Z1387,Z2253,(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z160,Z3334,Z160,Z160⟩,⟨Z871,Z4086,Z871,Z871⟩,(R u101 (R u65 Z1704 65) 101),(R Z2458 u64 64)⟩,⟨⟨(R u1 Z402 1),Z3574,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1041,(R u37 Z1875 37),Z2657⟩,⟨⟨Z529,Z3776,Z529,Z529⟩,Z1224,Z2119,Z2817⟩,⟨⟨Z694,(R Z3945 u32 32),Z694,Z694⟩,Z1487,Z2270,(R (R Z3102 u92 92) u122 122)⟩⟩,⟨⟨⟨Z190,Z3390,Z190,Z190⟩,⟨Z924,Z4121,Z924,Z924⟩,Z1750,(R u121 Z2523 121)⟩,⟨⟨Z451,Z3641,Z451,Z451⟩,(R Z1075 u69 69),(R u37 Z1912 37),Z2687⟩,⟨⟨Z567,Z3820,Z567,Z567⟩,(R u121 Z1270 121),(R Z2166 u122 122),(R u128 Z2896 128)⟩,⟨⟨(R u7 Z723 7),(R Z3977 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1538,(R u101 Z2316 101),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u128 Z3291 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z776,Z4037,Z776,Z776⟩,Z1580,Z2356⟩,⟨⟨(R u71 Z327 71),Z3449,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z972,(R Z4155 u60 60),Z972,Z972⟩,Z1818,Z2570⟩,⟨⟨Z480,Z3696,Z480,Z480⟩,(R u7 Z1135 7),(R u101 (R u71 Z2000 71) 101),(R u101 Z2745 101)⟩,⟨⟨Z609,Z3879,Z609,Z609⟩,Z1353,Z2225,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z3314 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z814 1),(R Z4069 u32 32),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u128 Z1642 128),Z2408⟩,⟨⟨(R u71 Z365 71),Z3524,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1017 u82 82) u92 92),Z1849,Z2630⟩,⟨⟨Z500,Z3733,Z500,Z500⟩,Z1194,(R u57 Z2074 57),Z2790⟩,⟨⟨Z652,Z3916,Z652,Z652⟩,(R Z1391 u92 92),Z2258,(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z178,Z3338,Z178,Z178⟩,⟨Z877,(R Z4096 u56 56),Z877,Z877⟩,Z1725,(R u128 Z2473 128)⟩,⟨⟨(R u65 Z418 65),Z3579,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1051,(R u37 (R Z1888 u5 5) 37),Z2675⟩,⟨⟨Z540,Z3783,Z540,Z540⟩,Z1228,(R Z2140 u58 58),Z2833⟩,⟨⟨Z701,Z3951,Z701,Z701⟩,Z1497,Z2276,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z261,Z3415,Z261,Z261⟩,⟨Z935,(R Z4127 u60 60),Z935,Z935⟩,Z1755,Z2537⟩,⟨⟨Z455,Z3652,Z455,Z455⟩,Z1089,(R u101 Z1932 101),Z2691⟩,⟨⟨Z571,Z3825,Z571,Z571⟩,(R u121 Z1277 121),Z2170,(R u128 Z2903 128)⟩,⟨⟨(R u71 Z739 71),Z3991,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1543,Z2325,(R (R Z3179 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3199 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z748 71),(R Z4002 u32 32),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1551,Z2335⟩,⟨⟨(R Z271 u5 5),Z3432,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z948,Z4138,Z948,Z948⟩,Z1761,Z2548⟩,⟨⟨Z460,Z3660,Z460,Z460⟩,Z1105,(R u101 Z1939 101),Z2700⟩,⟨⟨Z579,Z3841,Z579,Z579⟩,(R (R Z1311 u30 30) u58 58),Z2195,(R u57 Z2921 57)⟩⟩,⟨⟨⟨Z61,(R u128 Z3300 128),Z61,Z61⟩,⟨Z790,(R Z4046 u56 56),Z790,Z790⟩,Z1586,Z2374⟩,⟨⟨(R u7 Z335 7),Z3469,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z980,(R (R Z4162 u56 56) u60 60),Z980,Z980⟩,Z1830,(R (R Z2593 u82 82) u122 122)⟩,⟨⟨Z485,Z3708,Z485,Z485⟩,(R u7 Z1149 7),(R Z2034 u56 56),Z2760⟩,⟨⟨Z628,Z3884,Z628,Z628⟩,Z1365,Z2234,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z152,Z3322,Z152,Z152⟩,⟨(R u65 Z849 65),(R Z4074 u32 32),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 (R u1 Z1666 1) 37),Z2432⟩,⟨⟨(R u71 Z370 71),Z3563,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1022 u82 82) u92 92),Z1860,Z2643⟩,⟨⟨Z515,Z3759,Z515,Z515⟩,Z1215,(R u121 Z2096 121),Z2799⟩,⟨⟨(R Z678 u30 30),(R Z3931 u56 56),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1408,Z2263,(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z183,Z3373,Z183,Z183⟩,⟨Z882,Z4104,Z882,Z882⟩,Z1730,(R u57 Z2490 57)⟩,⟨⟨Z440,Z3596,Z440,Z440⟩,Z1060,(R u101 Z1899 101),Z2680⟩,⟨⟨Z549,Z3791,Z549,Z549⟩,(R u57 Z1245 57),Z2148,Z2855⟩,⟨⟨(R u7 Z710 7),Z3958,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1529,(R u37 Z2294 37),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3226,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,(R Z4019 u32 32),Z758,Z758⟩,Z1565,Z2342⟩,⟨⟨Z293,Z3437,Z293,Z293⟩,⟨Z956,(R Z4144 u60 60),Z956,Z956⟩,Z1787,Z2557⟩,⟨⟨Z470,Z3666,Z470,Z470⟩,(R Z1123 u82 82),(R u37 (R u7 Z1962 7) 37),(R u37 Z2716 37)⟩,⟨⟨(R Z595 u92 92),Z3868,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R Z1336 u82 82) u92 92) u122 122),Z2218,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 Z3305 128),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z800,(R Z4061 u56 56),Z800,Z800⟩,Z1595,Z2381⟩,⟨⟨(R u7 Z341 7),Z3506,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z990,(R Z4166 u60 60),Z990,Z990⟩,Z1839,Z2606⟩,⟨⟨Z489,Z3715,Z489,Z489⟩,(R u71 Z1167 71),Z2055,Z2772⟩,⟨⟨Z635,Z3896,Z635,Z635⟩,Z1381,Z2250,Z2999⟩⟩,⟨⟨⟨Z157,Z3327,Z157,Z157⟩,⟨Z866,(R Z4078 u32 32),Z866,Z866⟩,(R u101 (R u65 Z1692 65) 101),Z2437⟩,⟨⟨(R u1 Z392 1),Z3569,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1030,Z1868,Z2647⟩,⟨⟨Z523,Z3764,Z523,Z523⟩,Z1221,(R u121 Z2109 121),Z2804⟩,⟨⟨Z685,Z3936,Z685,Z685⟩,(R Z1470 u30 30),Z2267,Z3050⟩⟩,⟨⟨⟨Z187,Z3385,Z187,Z187⟩,⟨Z919,(R Z4110 u56 56),Z919,Z919⟩,Z1735,Z2511⟩,⟨⟨Z446,Z3620,Z446,Z446⟩,(R Z1072 u69 69),(R u37 Z1907 37),Z2684⟩,⟨⟨Z560,Z3801,Z560,Z560⟩,(R u57 Z1253 57),Z2158,(R u128 Z2890 128)⟩,⟨⟨(R u7 Z719 7),Z3967,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1533,(R u101 Z2310 101),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3237,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z769,(R Z4031 u60 60),Z769,Z769⟩,Z1571,Z2346⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3445,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z966,(R Z4149 u56 56),Z966,Z966⟩,Z1813,(R Z2565 u58 58)⟩,⟨⟨Z477,Z3689,Z477,Z477⟩,(R Z1127 u82 82),(R u101 (R u71 Z1988 71) 101),(R u101 Z2734 101)⟩,⟨⟨Z599,Z3876,Z599,Z599⟩,(R (R (R Z1340 u82 82) u92 92) u122 122),Z2222,(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z3309 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z808,(R Z4066 u32 32),Z808,Z808⟩,Z1604,Z2388⟩,⟨⟨Z360,Z3515,Z360,Z360⟩,Z996,Z1844,Z2618⟩,⟨⟨Z496,Z3721,Z496,Z496⟩,(R u71 Z1175 71),Z2064,Z2783⟩,⟨⟨Z644,(R Z3909 u32 32),Z644,Z644⟩,(R Z1388 u92 92),Z2255,(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z161,Z3335,Z161,Z161⟩,⟨Z873,Z4088,Z873,Z873⟩,Z1712,(R Z2459 u64 64)⟩,⟨⟨(R u1 Z405 1),Z3575,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1046 u5 5),(R u37 Z1876 37),Z2663⟩,⟨⟨Z531,Z3778,Z531,Z531⟩,Z1225,Z2124,Z2824⟩,⟨⟨Z698,Z3946,Z698,Z698⟩,Z1494,Z2271,Z3105⟩⟩,⟨⟨⟨Z191,Z3397,Z191,Z191⟩,⟨Z926,(R Z4124 u56 56),Z926,Z926⟩,Z1752,(R u121 Z2525 121)⟩,⟨⟨Z452,Z3642,Z452,Z452⟩,Z1076,(R u37 Z1913 37),Z2688⟩,⟨⟨Z568,Z3821,Z568,Z568⟩,(R u121 Z1271 121),(R Z2167 u122 122),(R u128 Z2899 128)⟩,⟨⟨Z728,(R Z3984 u32 32),Z728,Z728⟩,Z1539,(R u101 Z2317 101),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u128 Z3294 128),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z779 u32 32),Z4041,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1581,Z2361⟩,⟨⟨(R u71 Z330 71),Z3451,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z974,(R Z4158 u56 56),Z974,Z974⟩,Z1819,(R Z2588 u122 122)⟩,⟨⟨Z481,Z3701,Z481,Z481⟩,(R u7 Z1137 7),Z2011,(R u101 Z2746 101)⟩,⟨⟨(R Z621 u5 5),Z3880,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1358,Z2227,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3317,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z817 1),(R Z4070 u32 32),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u128 Z1647 128),Z2420⟩,⟨⟨(R u71 Z366 71),Z3525,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1018 u82 82) u92 92),Z1853,Z2632⟩,⟨⟨Z503,Z3750,Z503,Z503⟩,(R (R Z1206 u32 32) u56 56),(R u57 Z2076 57),Z2791⟩,⟨⟨Z653,Z3920,Z653,Z653⟩,(R Z1392 u92 92),Z2259,(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z179,Z3339,Z179,Z179⟩,⟨Z878,(R Z4097 u60 60),Z878,Z878⟩,Z1726,(R u128 Z2477 128)⟩,⟨⟨(R u65 Z424 65),Z3582,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1053,(R u101 Z1890 101),Z2676⟩,⟨⟨Z541,Z3784,Z541,Z541⟩,Z1235,(R Z2141 u58 58),Z2837⟩,⟨⟨Z702,Z3952,Z702,Z702⟩,Z1498,(R u37 Z2281 37),(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z263,Z3424,Z263,Z263⟩,⟨Z940,Z4132,Z940,Z940⟩,Z1756,Z2541⟩,⟨⟨Z456,Z3653,Z456,Z456⟩,Z1092,(R u101 Z1933 101),Z2692⟩,⟨⟨Z572,Z3830,Z572,Z572⟩,(R u121 Z1279 121),Z2185,(R u128 Z2905 128)⟩,⟨⟨(R u71 Z740 71),Z3992,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1544,Z2329,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
