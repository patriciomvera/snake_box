import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 57349) (lf 57349)) (node (lf 123705863954585) (lf 126456051843126) (lf 123705863954585) (lf 123705863954585)) (lf 11658900732827557789724) (lf 7181475939)) (node (node (lf 1155085) (lf 3211615) (lf 1155085) (lf 1155085)) (node (lf 56628540137507) (lf 14363033684) (lf 56628540137507) (lf 56628540137507)) (lf 12027628456416746422278) (lf 109412288176133265261609002)) (node (node (lf 46732801155093) (lf 11543085063) (lf 46732801155093) (lf 46732801155093)) (lf 1062946280693907596) (lf 132506252353681) (lf 141303419363561)) (node (node (lf 120409073901723) (lf 131951865233436) (lf 120409073901723) (lf 120409073901723)) (lf 3959873587) (lf 53332555702301) (lf 3195139))) (node (node (node (lf 1597603) (lf 3391803) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 116561118134336) (lf 1335331) (lf 1335331)) (lf 106115691405471) (lf 13134568226422339960868)) (node (node (lf 253969) (lf 3539301) (lf 253969) (lf 253969)) (node (lf 26940786663433) (lf 16644833376) (lf 26940786663433) (lf 26940786663433)) (lf 745549) (lf 110016382146554406048989228)) (node (node (lf 99516339626117) (lf 14228185172) (lf 99516339626117) (lf 99516339626117)) (lf 12819226795) (lf 12544182333624451366932) (lf 811059)) (node (node (lf 121506840682637) (lf 125355600674856) (lf 121506840682637) (lf 121506840682637)) (lf 34638441930791) (lf 123709890863261) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (node (lf 29139809902597) (lf 15033983072) (lf 29139809902597) (lf 29139809902597)) (lf 106115624206496) (lf 15638257831)) (node (node (lf 5435957257) (lf 3408241) (lf 5435957257) (lf 5435957257)) (lf 25841543503907) (lf 7315628109) (lf 130307497500845)) (node (node (lf 100615985504407) (lf 98966247473176) (lf 100615985504407) (lf 100615985504407)) (lf 62125695672337) (lf 48933972287513) (lf 1007723)) (node (node (lf 86441664369572614550798358) (lf 125355869110316) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35737953542169) (lf 123710025195735) (lf 3211543))) (node (node (node (lf 22541129293829) (lf 3178833) (lf 22541129293829) (lf 22541129293829)) (node (lf 125906229469349) (lf 15435874376) (lf 125906229469349) (lf 125906229469349)) (lf 55531042054213) (lf 128108608659625)) (node (node (lf 1812127763) (lf 3473789) (lf 1812127763) (lf 1812127763)) (lf 1417261) (lf 909391) (lf 1080995317913796814)) (node (node (lf 88520954912905) (lf 92369446043676) (lf 88520954912905) (lf 88520954912905)) (lf 132503030833321) (lf 1794139) (lf 141304224751857)) (node (node (lf 18143888220177) (lf 125356405981236) (lf 18143888220177) (lf 18143888220177)) (lf 3959857181) (lf 12986944728738600517712) (lf 3211553)))) (node (node (node (node (lf 286727) (lf 3391797) (lf 286727) (lf 286727)) (node (lf 123705863938201) (lf 105565599039546) (lf 123705863938201) (lf 123705863938201)) (lf 4362592311) (lf 7181459491)) (node (node (lf 42334217674757) (lf 3375457) (lf 42334217674757) (lf 42334217674757)) (node (lf 96218610196643) (lf 131955623329876) (lf 96218610196643) (lf 96218610196643)) (lf 40136939708425) (lf 1941613)) (node (node (lf 86321931657363) (lf 12214255623) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 6107603027) (lf 132507057660081)) (node (node (lf 1286173) (lf 98967321215016) (lf 1286173) (lf 1286173)) (lf 1482805) (lf 105180088500219139439820828) (lf 3285391))) (node (node (node (lf 2483101701) (lf 3277119) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 126456722931776) (lf 11476967587) (lf 11476967587)) (lf 105015911309471) (lf 130307497435301)) (node (node (lf 9961593105864873607174) (lf 3457383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678582308) (lf 16644866148) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1925325) (lf 132507057873069)) (node (node (lf 6641530511650192507012) (lf 15033491552) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040583343) (lf 121510599237781) (lf 2040023)) (node (node (lf 990879889489084556) (lf 138549740404776) (lf 990879889489084556) (lf 990879889489084556)) (lf 11437260579666835947542) (lf 139103053717661) (lf 3178765))) (node (node (node (lf 7231862348606289805445) (lf 3375433) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894275589) (lf 15436636262) (lf 55528894275589) (lf 55528894275589)) (lf 1153027620231053472) (lf 57731273498697)) (node (node (lf 9731940489) (lf 3506545) (lf 9731940489) (lf 9731940489)) (lf 10994520702001000833058) (lf 14832771277) (lf 1957999)) (node (node (lf 7896026205551422750854) (lf 10201096216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 62126769446929) (lf 119311441764505) (lf 1711436586065690716)) (node (node (lf 14966595743) (lf 138550008840236) (lf 14966595743) (lf 14966595743)) (lf 94905178124557991190806554) (lf 1008928926440472734) (lf 3408153))) (node (node (node (lf 40134925950981) (lf 3277139) (lf 40134925950981) (lf 40134925950981)) (node (lf 125905692565637) (lf 14227767375) (lf 125905692565637) (lf 125905692565637)) (lf 46734412128261) (lf 136905372803301)) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (lf 7315234853) (lf 1958095) (lf 62129856946257)) (node (node (lf 972861642219094152) (lf 102265050841116) (lf 972861642219094152) (lf 972861642219094152)) (lf 106114751733905) (lf 14967087323) (lf 141304224686273)) (node (node (lf 53328528777233) (lf 138550545711156) (lf 53328528777233) (lf 53328528777233)) (lf 8389091357) (lf 123710025212065) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 1106053) (lf 1106053)) (node (lf 106113677861009) (lf 14362820666) (lf 106113677861009) (lf 106113677861009)) (lf 4228341815) (lf 59930162520101)) (node (node (lf 95117487743109) (lf 3490145) (lf 95117487743109) (lf 95117487743109)) (node (lf 127005875298467) (lf 15302574180) (lf 127005875298467) (lf 127005875298467)) (lf 48933166948361) (lf 68727060930661)) (node (node (lf 117108525670547) (lf 1597447) (lf 117108525670547) (lf 117108525670547)) (lf 4228243495) (lf 51132995625029) (lf 8892402629997261095088)) (node (node (lf 88521223397525) (lf 11274838056) (lf 88521223397525) (lf 88521223397525)) (lf 3557072917) (lf 123709890977949) (lf 3391749))) (node (node (node (lf 4630683653) (lf 3440961) (lf 4630683653) (lf 4630683653)) (node (lf 24741763391523) (lf 589891) (lf 24741763391523) (lf 24741763391523)) (lf 4362592305) (lf 127558718357668)) (node (node (lf 1433759) (lf 3359083) (lf 1433759) (lf 1433759)) (node (lf 128104447402121) (lf 138553901154406) (lf 128104447402121) (lf 128104447402121)) (lf 1053962173398220994) (lf 139104396091621)) (node (node (lf 17044108140563) (lf 16107044871) (lf 17044108140563) (lf 17044108140563)) (lf 62125695688749) (lf 120960776315028) (lf 1761463)) (node (node (lf 2214846487) (lf 105564659515436) (lf 2214846487) (lf 2214846487)) (lf 104465886920854) (lf 9298167940976811344028) (lf 3244303))) (node (node (node (lf 319495) (lf 3490121) (lf 319495) (lf 319495)) (node (lf 125905424130211) (lf 2031811) (lf 125905424130211) (lf 125905424130211)) (lf 581699) (lf 57731273269289)) (node (node (lf 11879456905) (lf 3252619) (lf 11879456905) (lf 11879456905)) (lf 129204227498147) (lf 13758931085) (lf 62129856897071)) (node (node (lf 18143619751945) (lf 116558433779736) (lf 18143619751945) (lf 18143619751945)) (lf 97318524526761) (lf 136904298930389) (lf 16980476124)) (node (node (lf 14966579351) (lf 12080144436) (lf 14966579351) (lf 14966579351)) (lf 12752216218) (lf 53332690051153) (lf 3522841))) (node (node (node (lf 40134926082057) (lf 3473749) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 15033172047) (lf 1368103) (lf 1368103)) (lf 125908377247941) (lf 1117024664621465828)) (node (node (lf 46730922074131) (lf 3506559) (lf 46730922074131) (lf 46730922074131)) (lf 130304007577771) (lf 62128917192781) (lf 13577312605488510992464)) (node (node (lf 10404224882845128286226) (lf 10469572636) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 7084346957107568115856) (lf 53332555817045) (lf 141303956119745)) (node (node (lf 53330676293657) (lf 13087719478) (lf 53330676293657) (lf 53330676293657)) (lf 4362444829) (lf 123709622460577) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 1204359) (lf 1204359)) (node (lf 8264866511433774596240) (lf 16644522042) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4228309023) (lf 13134568226422340206660)) (node (node (lf 112711552966797) (lf 3391845) (lf 112711552966797) (lf 112711552966797)) (node (lf 1384489) (lf 16913186940) (lf 1384489) (lf 1384489)) (lf 99135754527523827993837576) (lf 68727060930605)) (node (node (lf 117108525703317) (lf 1105992) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 48933972254741) (lf 1007715)) (node (node (lf 121506572230805) (lf 13892911144) (lf 121506572230805) (lf 121506572230805)) (lf 12148048020) (lf 123709890928845) (lf 3482023))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275619) (lf 14228676692) (lf 55528894275619) (lf 55528894275619)) (lf 11806208975238511067168) (lf 13208364209916567371846)) (node (node (lf 1140957193) (lf 3211631) (lf 1140957193) (lf 1140957193)) (lf 1044928033423917192) (lf 7315529805) (lf 139104396091565)) (node (node (lf 10256524826167014998022) (lf 16912539772) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 35737416605737) (lf 999917878962077846) (lf 16712016089)) (node (node (lf 6375596059) (lf 13892943916) (lf 6375596059) (lf 6375596059)) (lf 35737953558569) (lf 1826911) (lf 3375377))) (node (node (node (lf 1368199) (lf 3260747) (lf 1368199) (lf 1368199)) (node (lf 99517413531813) (lf 14227767368) (lf 99517413531813) (lf 99517413531813)) (lf 1630403) (lf 62129453998121)) (node (node (lf 14027202705) (lf 3375485) (lf 14027202705) (lf 14027202705)) (lf 129205167055019) (lf 8707854109071898083468) (lf 7449927727)) (node (node (lf 84628054252200188107210760) (lf 126454038577176) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 132503030849705) (lf 1008925627905638552) (lf 210014909087838)) (node (node (lf 18144022470681) (lf 13893009460) (lf 18144022470681) (lf 18144022470681)) (lf 4362559533) (lf 53332689952801) (lf 3391773))) (node (node (node (lf 92919001325701) (lf 3391835) (lf 92919001325701) (lf 92919001325701)) (node (lf 30239724216359) (lf 16107823216) (lf 30239724216359) (lf 30239724216359)) (lf 954875284410613892) (lf 1925227)) (node (node (lf 29139004497941) (lf 10469212167) (lf 29139004497941) (lf 29139004497941)) (lf 130304007577765) (lf 62128917192721) (lf 13577312604388730732592)) (node (node (lf 120407194837147) (lf 14362574876) (lf 120407194837147) (lf 120407194837147)) (lf 3691421747) (lf 53332555767885) (lf 1157563659344150720)) (node (node (lf 88521357631641) (lf 116560447045686) (lf 88521357631641) (lf 88521357631641)) (lf 8389042221) (lf 9445746397716005126304) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 286725) (lf 286725)) (node (lf 123708011454623) (lf 131953610063926) (lf 123708011454623) (lf 123708011454623)) (lf 1564735) (lf 6778806307)) (node (node (lf 24740152582149) (lf 3277151) (lf 24740152582149) (lf 24740152582149)) (node (lf 56628540203047) (lf 123159530176596) (lf 56628540203047) (lf 56628540203047)) (lf 12027736546106338197510) (lf 16040960235)) (node (node (lf 46731190509573) (lf 11543830572) (lf 46731190509573) (lf 46731190509573)) (lf 1062944631225090188) (lf 1080987069898670284) (lf 141303419347177)) (node (node (lf 120409073868947) (lf 16644276252) (lf 120409073868947) (lf 120409073868947)) (lf 3691405347) (lf 68725987057693) (lf 3227907))) (node (node (node (lf 873787397950718084) (lf 3195197) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2617548835) (lf 14362869824) (lf 2617548835) (lf 2617548835)) (lf 106115691372719) (lf 130307766132933)) (node (node (lf 385041) (lf 3359079) (lf 385041) (lf 385041)) (node (lf 57727112224777) (lf 138553498501216) (lf 57727112224777) (lf 57727112224777)) (lf 12175328519692063703106) (lf 110016824881924623630434348)) (node (node (lf 117108525670533) (lf 1753095) (lf 117108525670533) (lf 117108525670533)) (lf 16040452267) (lf 12544200348022960848916) (lf 679987)) (node (node (lf 720662262378037388) (lf 126455112319016) (lf 720662262378037388) (lf 720662262378037388)) (lf 34638441930775) (lf 139103322218653) (lf 3211529))) (node (node (node (lf 11074183301) (lf 3227975) (lf 11074183301) (lf 11074183301)) (node (lf 55528894308389) (lf 15301640259) (lf 55528894308389) (lf 55528894308389)) (lf 140750441922736) (lf 16040911015)) (node (node (lf 5436088337) (lf 3441009) (lf 5436088337) (lf 5436088337)) (lf 32438613270563) (lf 7315496973) (lf 139104127393965)) (node (node (lf 118208171548823) (lf 100065759117336) (lf 118208171548823) (lf 118208171548823)) (lf 35737416572945) (lf 53332287234073) (lf 1007707)) (node (node (lf 10805829787) (lf 126455380754476) (lf 10805829787) (lf 10805829787)) (lf 31339638497305) (lf 123710025162911) (lf 3227927))) (node (node (node (lf 40133315338245) (lf 3211601) (lf 40133315338245) (lf 40133315338245)) (node (lf 125905424130181) (lf 16107044936) (lf 125905424130181) (lf 125905424130181)) (lf 46734143692805) (lf 136905372803303)) (node (node (lf 82814444134824463330082835) (lf 3506557) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 26941055131685) (lf 1712335) (lf 1080995317645164718)) (node (node (lf 119307817394313) (lf 94568469331996) (lf 119307817394313) (lf 119307817394313)) (lf 106114751766673) (lf 6376104027) (lf 141304224751841)) (node (node (lf 35736342732825) (lf 126455917625396) (lf 35736342732825) (lf 35736342732825)) (lf 8389091381) (lf 12986944728738600517664) (lf 3178789)))) (node (node (node (node (lf 548883) (lf 3424565) (lf 548883) (lf 548883)) (node (lf 106113677893777) (lf 13087752250) (lf 106113677893777) (lf 106113677893777)) (lf 4362592303) (lf 1876069)) (node (node (lf 9887797112474236461060) (lf 3408225) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 127004935774371) (lf 16644735060) (lf 127004935774371) (lf 127004935774371)) (lf 44535120453641) (lf 62129722712165)) (node (node (lf 99516071190675) (lf 12214919222) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 5704933395) (lf 132506789224625)) (node (node (lf 2214830101) (lf 100066832859176) (lf 2214830101) (lf 2214830101)) (lf 3557187621) (lf 105181121531399715726917660) (lf 3293443))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 131954281152576) (lf 11476983971) (lf 11476983971)) (lf 864796144030826654) (lf 129757943210180)) (node (node (lf 1302673) (lf 3506535) (lf 1302673) (lf 1302673)) (node (lf 89464347826474012186542088) (lf 138553766936676) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1794243) (lf 139104127639781)) (node (node (lf 7822122132367603810436) (lf 15301640199) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8781505959783715651750) (lf 119311307415701) (lf 2039991)) (node (node (lf 990878240020267148) (lf 98967589650476) (lf 990878240020267148) (lf 990878240020267148)) (lf 11437233557518980268054) (lf 139103053652125) (lf 3326221))) (node (node (node (lf 1105927) (lf 3408201) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 16107044931) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140750441808032) (lf 57731273498665)) (node (node (lf 10805715085) (lf 3539313) (lf 10805715085) (lf 10805715085)) (lf 10994736874783114616866) (lf 15906513101) (lf 62129856929895)) (node (node (lf 1253401) (lf 13087473688) (lf 1253401) (lf 1253401)) (lf 91880723694654925561987088) (lf 136904298930391) (lf 140754468831452)) (node (node (lf 10671579287) (lf 100067638165556) (lf 10671579287) (lf 10671579287)) (lf 105015911211163) (lf 1004422578034032798) (lf 3424537))) (node (node (node (lf 22541666230281) (lf 3375445) (lf 22541666230281) (lf 22541666230281)) (node (lf 125906229436549) (lf 14228774996) (lf 125906229436549) (lf 125906229436549)) (lf 55531042021381) (lf 132506789388457)) (node (node (lf 84672462880915) (lf 3408255) (lf 84672462880915) (lf 84672462880915)) (lf 90673421184014633310388236) (lf 1712209) (lf 62129856946225)) (node (node (lf 972865490711134344) (lf 105563585773596) (lf 972865490711134344) (lf 972865490711134344)) (lf 132504104607913) (lf 14832853147) (lf 141304224555201)) (node (node (lf 53330676293661) (lf 102266795671606) (lf 53330676293661) (lf 53330676293661)) (lf 4362510381) (lf 123709890961569) (lf 3375401)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 123705863905425) (lf 123157785346106) (lf 123705863905425) (lf 123705863905425)) (lf 4228341807) (lf 55531981545509)) (node (node (lf 95118293082253) (lf 3514795) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486285992611741450374) (lf 15436791910) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 57729796874249) (lf 62129722662989)) (node (node (lf 117110136283283) (lf 1105987) (lf 117110136283283) (lf 117110136283283)) (lf 7449468967) (lf 51132995624981) (lf 9445818464107209818288)) (node (node (lf 88521223397517) (lf 13087604776) (lf 88521223397517) (lf 88521223397517)) (lf 11363446580124630417428) (lf 139103053766869) (lf 3416479))) (node (node (node (lf 4630814725) (lf 3473729) (lf 4630814725) (lf 4630814725)) (node (lf 29139809902627) (lf 1597512) (lf 29139809902627) (lf 29139809902627)) (lf 4362592289) (lf 129757741613220)) (node (node (lf 1695903) (lf 3391851) (lf 1695903) (lf 1695903)) (node (lf 792726454291169416) (lf 16644964464) (lf 792726454291169416) (lf 792726454291169416)) (lf 1679437) (lf 132507057823949)) (node (node (lf 30238247673875) (lf 16107233392) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622121) (lf 118761551593620) (lf 136354878636214)) (node (node (lf 4228128799) (lf 11543273516) (lf 4228128799) (lf 4228128799)) (lf 35737953558581) (lf 9298167940976811278492) (lf 3260687))) (node (node (node (lf 581639) (lf 3539273) (lf 581639) (lf 581639)) (node (lf 99517413499043) (lf 16912449603) (lf 99517413499043) (lf 99517413499043)) (lf 680003) (lf 62129454227529)) (node (node (lf 14026940553) (lf 3449251) (lf 14026940553) (lf 14026940553)) (lf 129205167038635) (lf 15906611405) (lf 7584210991)) (node (node (lf 48930482233353) (lf 14362542104) (lf 48930482233353) (lf 48930482233353)) (lf 106114751783085) (lf 123709622493337) (lf 140754468831452)) (node (node (lf 14966841503) (lf 13087703092) (lf 14966841503) (lf 14966841503)) (lf 104466155389082) (lf 53332690051105) (lf 3195163))) (node (node (node (lf 79791760533807327459983364) (lf 3490133) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 25841275035683) (lf 15301640271) (lf 25841275035683) (lf 25841275035683)) (lf 125907840311429) (lf 1080992019110461608)) (node (node (lf 46731190509587) (lf 3539327) (lf 46731190509587) (lf 46731190509587)) (lf 130303739125925) (lf 62128917192777) (lf 13577312605488510992432)) (node (node (lf 10404368998033204142098) (lf 10469629980) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8855234388183685070992) (lf 68725987057755) (lf 141303419248833)) (node (node (lf 53330676293649) (lf 12214403126) (lf 53330676293649) (lf 53330676293649)) (lf 8389140525) (lf 9445746397716005191888) (lf 3506473)))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624773784) (lf 138550948364346) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 96111964126363120197550110) (lf 13134568226422340206628)) (node (node (lf 918820095555379332) (lf 3424613) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26940786663461) (lf 125359358771296) (lf 26940786663461) (lf 26940786663461)) (lf 99135754527527676485877768) (lf 68726792429645)) (node (node (lf 99516071190661) (lf 1105999) (lf 99516071190661) (lf 99516071190661)) (lf 12819243183) (lf 51132995510293) (lf 1007699)) (node (node (lf 121506572230797) (lf 116559507521576) (lf 121506572230797) (lf 121506572230797)) (lf 12148048020) (lf 139103322218709) (lf 3514795))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (node (lf 29140078370853) (lf 1753155) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744817) (lf 13208364209916567371814)) (node (node (lf 5435957261) (lf 3285391) (lf 5435957261) (lf 5435957261)) (lf 1044931881915957384) (lf 5436448781) (lf 132507057627309)) (node (node (lf 10256632915856606773254) (lf 85772107743256) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 26941055115281) (lf 1777753) (lf 140754200363224)) (node (node (lf 4228112407) (lf 116559775957036) (lf 4228112407) (lf 4228112407)) (lf 35737953558553) (lf 6510338139) (lf 3457297))) (node (node (node (lf 1630343) (lf 3293515) (lf 1630343) (lf 1630343)) (node (lf 95119098552453) (lf 1753160) (lf 95119098552453) (lf 95119098552453)) (lf 1613893) (lf 13282128667113555558440)) (node (node (lf 7674638256168252833928) (lf 3391869) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167022243) (lf 663631) (lf 110620845065368920025317422)) (node (node (lf 84628054252200188107194376) (lf 131951596797976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 132504104607919) (lf 1117012018962530456) (lf 210014909087806)) (node (node (lf 35736342749209) (lf 116560312827956) (lf 35736342749209) (lf 35736342749209)) (lf 4362559517) (lf 53332555800657) (lf 3522845))) (node (node (node (lf 92919001391241) (lf 3490139) (lf 92919001391241) (lf 92919001391241)) (node (lf 56628003282983) (lf 2031695) (lf 56628003282983) (lf 56628003282983)) (lf 1026932878448541828) (lf 7449976939)) (node (node (lf 46731190542357) (lf 10470088732) (lf 46731190542357) (lf 46731190542357)) (lf 130303739076749) (lf 101553310987325458780586000) (lf 132507192107241)) (node (node (lf 102814874558611) (lf 123155772080156) (lf 102814874558611) (lf 102814874558611)) (lf 3959857203) (lf 68725987057749) (lf 1157563658807279808)) (node (node (lf 106113677910173) (lf 14362787894) (lf 106113677910173) (lf 106113677910173)) (lf 8389042205) (lf 9445746397715736690848) (lf 3391789))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 88521223381137) (lf 16644489270) (lf 88521223381137) (lf 88521223381137)) (lf 35738356244535) (lf 7181492323)) (node (node (lf 42334217707533) (lf 3318163) (lf 42334217707533) (lf 42334217707533)) (node (lf 88859811084653856798556166) (lf 125358553464916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1035941177349128326) (lf 15906726059)) (node (node (lf 46732801187861) (lf 12080021511) (lf 46732801187861) (lf 46732801187861)) (lf 1062946280693858444) (lf 1008921229322190992) (lf 132507057856721)) (node (node (lf 981871590655615122) (lf 138548935098396) (lf 981871590655615122) (lf 981871590655615122)) (lf 3691405331) (lf 68725718556749) (lf 3252619))) (node (node (node (lf 1089541) (lf 3277117) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 123158187999296) (lf 2885984291) (lf 2885984291)) (lf 106115691372703) (lf 130307766132901)) (node (node (lf 647185) (lf 3408231) (lf 647185) (lf 647185)) (node (lf 31339370061833) (lf 126459138850916) (lf 31339370061833) (lf 31339370061833)) (lf 1679555) (lf 132507057873125)) (node (node (lf 117110136348821) (lf 1753223) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 12544200349672429617172) (lf 1666398938913718322)) (node (node (lf 8117288054694580748428) (lf 131952670539816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 34638307581975) (lf 139103053717709) (lf 3227913))) (node (node (node (lf 13221666949) (lf 3260743) (lf 13221666949) (lf 13221666949)) (node (lf 55528088969221) (lf 15302418532) (lf 55528088969221) (lf 55528088969221)) (lf 140750441922720) (lf 1908841)) (node (node (lf 5436219409) (lf 3457393) (lf 5436219409) (lf 5436219409)) (lf 58827831877675) (lf 100344827939109294114897932) (lf 8855504637150434525356)) (node (node (lf 6715326495144419672198) (lf 102264782405656) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 62126769446953) (lf 123709622509781) (lf 1007675)) (node (node (lf 10805829783) (lf 131952938975276) (lf 10805829783) (lf 10805829783)) (lf 35737953443865) (lf 122610245099679) (lf 3277079))) (node (node (node (lf 22541666164741) (lf 3342673) (lf 22541666164741) (lf 22541666164741)) (node (lf 99517413499013) (lf 2031688) (lf 99517413499013) (lf 99517413499013)) (lf 55530236715013) (lf 132506789404841)) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (lf 3288703013) (lf 1695943) (lf 1076488969238724782)) (node (node (lf 720660063086346376) (lf 98966515908636) (lf 720660063086346376) (lf 720660063086346376)) (lf 132504104607917) (lf 6376087579) (lf 141304224751809)) (node (node (lf 53328528777241) (lf 131953475846196) (lf 53328528777241) (lf 53328528777241)) (lf 3959791645) (lf 12986944728738332016672) (lf 3211559)))) (node (node (node (node (lf 548899) (lf 3473717) (lf 548899) (lf 548899)) (node (lf 123705863938193) (lf 12482838586) (lf 123705863938193) (lf 123705863938193)) (lf 4362592287) (lf 57731139264581)) (node (node (lf 9887797121270329483268) (lf 3440993) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 127005338443943) (lf 138552693194836) (lf 127005338443943) (lf 127005338443943)) (lf 57729796874309) (lf 68727060930667)) (node (node (lf 117108257235091) (lf 12483354682) (lf 117108257235091) (lf 117108257235091)) (lf 7449485359) (lf 12470404363979179180050) (lf 9445818464107210014928)) (node (node (lf 6241361941) (lf 102265856147496) (lf 6241361941) (lf 6241361941)) (lf 3825639445) (lf 123709890978005) (lf 3326211))) (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (node (lf 93469629776035) (lf 16644571200) (lf 93469629776035) (lf 93469629776035)) (lf 860289795624386718) (lf 129757943210148)) (node (node (lf 1433745) (lf 3539303) (lf 1433745) (lf 1433745)) (node (lf 89464347826477860678582280) (lf 131956831289446) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1925315) (lf 130307900350637)) (node (node (lf 7822230218758660702340) (lf 15301927012) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1450033) (lf 121510330671253) (lf 1892567)) (node (node (lf 990879889489035404) (lf 100067101294636) (lf 990879889489035404) (lf 990879889489035404)) (lf 11437260579666835849238) (lf 9298167940976811344076) (lf 3162383))) (node (node (node (lf 73735) (lf 3424585) (lf 73735) (lf 73735)) (node (lf 95119098552483) (lf 16107724912) (lf 95119098552483) (lf 95119098552483)) (lf 1597507) (lf 62129454243913)) (node (node (lf 11879456909) (lf 3359091) (lf 11879456909) (lf 11879456909)) (lf 102816082665643) (lf 14832738501) (lf 7584211051)) (node (node (lf 18143619768341) (lf 10201137176) (lf 18143619768341) (lf 18143619768341)) (lf 91882494582086001678942224) (lf 123709622509721) (lf 17181941996)) (node (node (lf 12819095707) (lf 102266661453876) (lf 12819095707) (lf 12819095707)) (lf 104466155389082) (lf 1843297) (lf 3473689))) (node (node (node (lf 40133852274697) (lf 3391829) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412490009117514285188) (lf 1753167) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97926090784102505085681668) (lf 136904835899561)) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (lf 97318390292645) (lf 53331750395977) (lf 62129856716849)) (node (node (lf 972865490711117960) (lf 10469531676) (lf 972865490711117960) (lf 972865490711117960)) (lf 132503030800529) (lf 122060556427418) (lf 141303956250849)) (node (node (lf 35736342700049) (lf 105565330604086) (lf 35736342700049) (lf 35736342700049)) (lf 4362510365) (lf 141302345474257) (lf 3408169)))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 123708011454617) (lf 125356808634426) (lf 123708011454617) (lf 123708011454617)) (lf 4228341791) (lf 57731139018789)) (node (node (lf 95118293049477) (lf 3539297) (lf 95118293049477) (lf 95118293049477)) (node (lf 8486322024707362447494) (lf 16107880560) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 99135754527527676485877828) (lf 62129722662957)) (node (node (lf 86321931657349) (lf 1597575) (lf 86321931657349) (lf 86321931657349)) (lf 7449600047) (lf 46734814781461) (lf 9445818464106941382832)) (node (node (lf 121506840682651) (lf 11274879016) (lf 121506840682651) (lf 121506840682651)) (lf 1482916) (lf 121510733455517) (lf 3424517))) (node (node (node (lf 78582687194285503361908741) (lf 3506497) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 55528088969251) (lf 1597519) (lf 55528088969251) (lf 55528088969251)) (lf 4362543153) (lf 1062977070777794724)) (node (node (lf 927837191354318982) (lf 3195245) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1044931881915957412) (lf 138554572243056) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 5436448837) (lf 132507057823917)) (node (node (lf 30238650343447) (lf 2031623) (lf 30238650343447) (lf 30238650343447)) (lf 62125695688745) (lf 120960574849172) (lf 17249018089)) (node (node (lf 6375612447) (lf 13087637548) (lf 6375612447) (lf 6375612447)) (lf 31339772813353) (lf 9298154428528259072156) (lf 3293455))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 16913031292) (lf 125905692565667) (lf 125905692565667)) (lf 811075) (lf 62129454227497)) (node (node (lf 11879587985) (lf 3187075) (lf 11879587985) (lf 11879587985)) (lf 102816082649251) (lf 14832738445) (lf 7449960551)) (node (node (lf 84628054252200188107210772) (lf 123155503644696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 132503030849709) (lf 136903762026649) (lf 8255299679)) (node (node (lf 8191210140627843104918) (lf 12080185396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12550750362) (lf 53332690018385) (lf 3244315))) (node (node (node (lf 79791760605864921497911300) (lf 3539285) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239321546787) (lf 15302516836) (lf 30239321546787) (lf 30239321546787)) (lf 125908377182341) (lf 1117020816129425576)) (node (node (lf 46732801122323) (lf 10200743943) (lf 46732801122323) (lf 46732801122323)) (lf 130303739125901) (lf 53331750363153) (lf 13577312605488510795824)) (node (node (lf 10404369013426501156891) (lf 13892812828) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8855301943827497320592) (lf 53332555816989) (lf 1157563659344281824)) (node (node (lf 87045020344130017658339344) (lf 12214460470) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 8389140509) (lf 8302034753247350751392) (lf 3522857)))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624741008) (lf 13087801408) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691405495) (lf 13134550210374361710628)) (node (node (lf 918828891648401540) (lf 3457381) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 22542605918217) (lf 126458870415456) (lf 22542605918217) (lf 22542605918217)) (lf 99135754527527676485861384) (lf 68726792429613)) (node (node (lf 117108257235077) (lf 1695879) (lf 117108257235077) (lf 117108257235077)) (lf 16040468655) (lf 12544200349672429731908) (lf 1007667)) (node (node (lf 88521223348365) (lf 14362673192) (lf 88521223348365) (lf 88521223348365)) (lf 12148048020) (lf 123709890928797) (lf 3522821))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (node (lf 24741763391493) (lf 1753283) (lf 24741763391493) (lf 24741763391493)) (lf 141300197744801) (lf 13208337187768711561254)) (node (node (lf 2214731785) (lf 3309935) (lf 2214731785) (lf 2214731785)) (lf 1044931881915941000) (lf 6241755205) (lf 139104127590605)) (node (node (lf 87421443301523) (lf 92369177608216) (lf 87421443301523) (lf 87421443301523)) (lf 62125695672361) (lf 53332287332425) (lf 1024123)) (node (node (lf 6375596055) (lf 14362705964) (lf 6375596055) (lf 6375596055)) (lf 31339772715033) (lf 6510338079) (lf 3358995))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (node (lf 125905692598437) (lf 15033172040) (lf 125905692598437) (lf 125905692598437)) (lf 46734412161093) (lf 132506789404901)) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (lf 1053937981860438178) (lf 647239) (lf 132507192090855)) (node (node (lf 119307817394327) (lf 16644243480) (lf 119307817394327) (lf 119307817394327)) (lf 106114751766697) (lf 1117015867454570648) (lf 210014908956734)) (node (node (lf 53328528793625) (lf 14362771508) (lf 53328528793625) (lf 53328528793625)) (lf 8389140539) (lf 53332555735073) (lf 3522847))) (node (node (node (lf 684626317392527492) (lf 3277149) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540153895) (lf 2031823) (lf 56628540153895) (lf 56628540153895)) (lf 1026937276495052932) (lf 7449960547)) (node (node (lf 29138736029701) (lf 11274616839) (lf 29138736029701) (lf 29138736029701)) (lf 792728653582860428) (lf 101553901283135817486237712) (lf 132507192107217)) (node (node (lf 120409073885339) (lf 125354795368476) (lf 120409073885339) (lf 120409073885339)) (lf 3557187619) (lf 53332555767837) (lf 1157561459784024256)) (node (node (lf 123705863954589) (lf 123157516910646) (lf 123705863954589) (lf 123705863954589)) (lf 8388976669) (lf 9445746396616225063072) (lf 3440941))))) (node (node (node (node (node (lf 155655) (lf 3375413) (lf 155655) (lf 155655)) (node (lf 106113677893785) (lf 138550679928886) (lf 106113677893785) (lf 106113677893785)) (lf 4362592315) (lf 6913024035)) (node (node (lf 24740957888517) (lf 3342687) (lf 24740957888517) (lf 24740957888517)) (node (lf 88859811120685952352403462) (lf 126458065109076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 44535120453701) (lf 130857723322538)) (node (node (lf 46732801122309) (lf 12080701492) (lf 46732801122309) (lf 46732801122309)) (lf 1433647) (lf 1080978823360118928) (lf 132507057856689)) (node (node (lf 981886983952621714) (lf 94569274638376) (lf 981886983952621714) (lf 981886983952621714)) (lf 3959840787) (lf 68725718556701) (lf 3260675))) (node (node (node (lf 1409359877) (lf 3326269) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 125357211287616) (lf 11208532131) (lf 11208532131)) (lf 105015911309487) (lf 128108474179749)) (node (node (lf 385055) (lf 3424615) (lf 385055) (lf 385055)) (node (lf 89462576903014139050622984) (lf 131956697071716) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1794253) (lf 139104396091627)) (node (node (lf 117110136283269) (lf 15033171975) (lf 117110136283269) (lf 117110136283269)) (lf 16040452263) (lf 121510599237829) (lf 2040039)) (node (node (lf 990879889489084564) (lf 16644374568) (lf 990879889489084564) (lf 990879889489084564)) (lf 11437260579666835947558) (lf 121510330736797) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3342663) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 15435874371) (lf 55528894341157) (lf 55528894341157)) (lf 1153027620231053472) (lf 62129454243941)) (node (node (lf 82209907429036952849055752) (lf 3482023) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 58827831861283) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 7895918115861830975622) (lf 105563317338136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 62125695639569) (lf 136903762043093) (lf 2072701)) (node (node (lf 12819112095) (lf 16644407340) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 1008928926708908190) (lf 3375385))) (node (node (node (lf 40133852209157) (lf 3227987) (lf 40133852209157) (lf 40133852209157)) (node (lf 125906229502117) (lf 16912449608) (lf 125906229502117) (lf 125906229502117)) (lf 55531042086981) (lf 136904835915945)) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (lf 7315267629) (lf 1827023) (lf 1974385)) (node (node (lf 972865490711134356) (lf 100066027552796) (lf 972865490711134356) (lf 972865490711134356)) (lf 132503030833297) (lf 104576584825608357357961242) (lf 141304224686305)) (node (node (lf 35736342732817) (lf 16644472884) (lf 35736342732817) (lf 35736342732817)) (lf 8389091373) (lf 12986944727638820388896) (lf 3309863)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454621) (lf 116560715481146) (lf 123708011454621) (lf 123708011454621)) (lf 34638576148511) (lf 59930162520133)) (node (node (lf 86321394720901) (lf 3473761) (lf 86321394720901) (lf 86321394720901)) (node (lf 127005875314855) (lf 15034138720) (lf 127005875314855) (lf 127005875314855)) (lf 44535120437257) (lf 68726792478821)) (node (node (lf 99516339626131) (lf 12886007872) (lf 99516339626131) (lf 99516339626131)) (lf 7449468971) (lf 1744981) (lf 9445818464107210014896)) (node (node (lf 85837127537679366701088780) (lf 105564391079976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 31339638464533) (lf 139103322218715) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 138551351017536) (lf 1351717) (lf 1351717)) (lf 1581121) (lf 1062977070777794724)) (node (node (lf 1302663) (lf 3228009) (lf 1302663) (lf 1302663)) (node (lf 89464347826477860678565896) (lf 16644882534) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1925339) (lf 139104127639725)) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (lf 26941189365801) (lf 120960776315076) (lf 1892535)) (node (node (lf 1302559) (lf 102266124582956) (lf 1302559) (lf 1302559)) (lf 12819292327) (lf 8265136760400524181660) (lf 3211535))) (node (node (node (lf 188423) (lf 3457353) (lf 188423) (lf 188423)) (node (lf 99517145063587) (lf 2031683) (lf 99517145063587) (lf 99517145063587)) (lf 565315) (lf 62129454243881)) (node (node (lf 10805715081) (lf 3391859) (lf 10805715081) (lf 10805715081)) (lf 102815948431523) (lf 15906480325) (lf 7584211047)) (node (node (lf 13745439023113) (lf 10201194520) (lf 13745439023113) (lf 13745439023113)) (lf 91882494649641645491191824) (lf 136903762043033) (lf 17181941980)) (node (node (lf 12819095703) (lf 105565196386356) (lf 12819095703) (lf 12819095703)) (lf 12752216234) (lf 53332690051161) (lf 3490073))) (node (node (node (lf 40134926016521) (lf 3424597) (lf 40134926016521) (lf 40134926016521)) (node (lf 8412526037914533249156) (lf 1753295) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 97926681079912863791333380) (lf 136905372803241)) (node (node (lf 29138736029715) (lf 3473791) (lf 29138736029715) (lf 29138736029715)) (lf 97318390292621) (lf 62127843418185) (lf 62129722499121)) (node (node (lf 1269787) (lf 13087506460) (lf 1269787) (lf 1269787)) (lf 132504104607889) (lf 1810525) (lf 141303956250817)) (node (node (lf 53328528744465) (lf 12214362166) (lf 53328528744465) (lf 53328528744465)) (lf 8389140533) (lf 123709890896033) (lf 3424553)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 131953878499386) (lf 123708011454609) (lf 123708011454609)) (lf 4228309039) (lf 59930162274341)) (node (node (lf 112710479093893) (lf 3375461) (lf 112710479093893) (lf 112710479093893)) (node (lf 8486322024707295297670) (lf 2031830) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 99135164195684672269221896) (lf 68727060930637)) (node (node (lf 99516339658901) (lf 589831) (lf 99516339658901) (lf 99516339658901)) (lf 91277957943850287122169894) (lf 51133264076869) (lf 9445818463007429755056)) (node (node (lf 86322065875085) (lf 11274936360) (lf 86322065875085) (lf 86322065875085)) (lf 1482900) (lf 139103053766813) (lf 3449251))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338083) (lf 14227767363) (lf 29140078338083) (lf 29140078338083)) (lf 4362477601) (lf 1892455)) (node (node (lf 1187857) (lf 3309933) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 16913465468) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6241787981) (lf 139104396091597)) (node (node (lf 30238650327059) (lf 2031751) (lf 30238650327059) (lf 30238650327059)) (lf 62126769446959) (lf 990910679573102740) (lf 17249018073)) (node (node (lf 2080595991) (lf 11543314476) (lf 2080595991) (lf 2080595991)) (lf 31339772813337) (lf 9298167940976408625308) (lf 3326223))) (node (node (node (lf 1237127) (lf 3244363) (lf 1237127) (lf 1237127)) (node (lf 125906229436579) (lf 1695816) (lf 125906229436579) (lf 125906229436579)) (lf 1614019) (lf 57731139051561)) (node (node (lf 14027071633) (lf 3219847) (lf 14027071633) (lf 14027071633)) (lf 129204361715875) (lf 15906480269) (lf 7449960495)) (node (node (lf 84628054252196339615170568) (lf 125354526933016) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106114751783081) (lf 136904298930329) (lf 7449862207)) (node (node (lf 1318945) (lf 12080242740) (lf 1318945) (lf 1318945)) (lf 4362559541) (lf 53332690018337) (lf 3277083))) (node (node (node (lf 84122371432581) (lf 3359067) (lf 84122371432581) (lf 84122371432581)) (node (lf 56627600613411) (lf 16107044943) (lf 56627600613411) (lf 56627600613411)) (lf 1026937276964839618) (lf 1117024664621465768)) (node (node (lf 15944596496389) (lf 10201653272) (lf 15944596496389) (lf 15944596496389)) (lf 97318390243469) (lf 62127843385361) (lf 13577312605488242360368)) (node (node (lf 102815008792731) (lf 116558702215196) (lf 102815008792731) (lf 102815008792731)) (lf 8855301943827497287824) (lf 68725718605909) (lf 1157563659344281792)) (node (node (lf 87046201075363972919820304) (lf 13893025846) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 3557138461) (lf 9445746397716005191840) (lf 3195179)))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 8265006124671490523280) (lf 12885491776) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691405487) (lf 13134568224772871192612)) (node (node (lf 918828892453707908) (lf 3506533) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 57727112241189) (lf 131956428636256) (lf 57727112241189) (lf 57727112241189)) (lf 630851) (lf 59930162339885)) (node (node (lf 117110136316053) (lf 14227767303) (lf 117110136316053) (lf 117110136316053)) (lf 11745452199) (lf 12544200349672429731860) (lf 811091)) (node (node (lf 121506840682645) (lf 123156577386536) (lf 121506840682645) (lf 121506840682645)) (lf 1499191) (lf 139103322218701) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (node (lf 55528357437477) (lf 15033172035) (lf 55528357437477) (lf 55528357437477)) (lf 141300197630113) (lf 13208364209916567142438)) (node (node (lf 3288473609) (lf 3375473) (lf 3288473609) (lf 3288473609)) (lf 1400875) (lf 7315497029) (lf 139104127590573)) (node (node (lf 118207768879251) (lf 94568200896536) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446957) (lf 53332287332377) (lf 8389615707)) (node (node (lf 6375858207) (lf 123156845821996) (lf 6375858207) (lf 6375858207)) (lf 35737953542185) (lf 12913153249393756454942) (lf 3490067))) (node (node (node (lf 13745036271621) (lf 3440973) (lf 13745036271621) (lf 13745036271621)) (node (lf 99517145063557) (lf 15301640264) (lf 99517145063557) (lf 99517145063557)) (lf 55530505183301) (lf 136904835916005)) (node (node (lf 1543675923) (lf 3441021) (lf 1543675923) (lf 1543675923)) (lf 1053944579064422562) (lf 778319) (lf 132507192058031)) (node (node (lf 119307280507017) (lf 138548666662936) (lf 119307280507017) (lf 119307280507017)) (lf 97318390276241) (lf 1117015867454554264) (lf 210014103650366)) (node (node (lf 53330676293663) (lf 123157382692916) (lf 53330676293663) (lf 53330676293663)) (lf 3959857197) (lf 53332287299617) (lf 3178785))) (node (node (node (lf 756683911430455428) (lf 3342685) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 30239724199971) (lf 16913129596) (lf 30239724199971) (lf 30239724199971)) (lf 1630279) (lf 7449960491)) (node (node (lf 46730922074117) (lf 11275395112) (lf 46730922074117) (lf 46730922074117)) (lf 1062946280693907620) (lf 132506252353741) (lf 132507192107185)) (node (node (lf 102815008776339) (lf 126454307012636) (lf 102815008776339) (lf 102815008776339)) (lf 3557187603) (lf 68725987057741) (lf 3162371)) (node (node (lf 106113677910169) (lf 125356540198966) (lf 106113677910169) (lf 106113677910169)) (lf 11658900736126495326236) (lf 6913040483) (lf 3457327))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c261cc2630c5930de12682cf05f930d6167822c986705ec0d34c3191be1d22617c73d0eb930b6049820503591dfe46a877f001d20fe468883e98570c241d34c2986121bca613c13302ad1e9646887a4984b1adc3a54c2386ba110a0b0c0cf006e058403e4c2189aa026a5a2c66f1689307e2d4853490bb21742514b018486195415748098a7e04042bd815b1602202260ec5ff0c962ee45f1861a98371a243a84c1986f20eaa60bc5930ad9305627a849a982722342f34c118c0a181c4054c0f8af6147a606c71b0a3d302e09a813315b130261218c0786f20e4a436c86d093223744254be188c22f82404c80910da2d661c987230a3d1fc65ac87f0879b05dc1e64c0584162d7a601c36306a602d2600c34b100320040544bff913a18625fec1e50bcd2d8e3a4889d96c622723e5c7cb11a622345fdc54317cd2f462a18bd08fa3234c3e5479f8f3e1f423d7c7af01512fe62ff863897ef04941cb47998f321fc25fac0a910c223543d64bc58d862f123f7c8d30fdd2fce130839497e3099c1cd4bef89a218ca5f6c65d0c592fae07d8bd097d32c842f34adb855e10e456d87ee97cf13cc2f3485790ae128a5a6cb4d17a92f960f88345078a01c4157815b0fe2231c3e64be391321fb25f0c5ff0c312f7e23086530c412f7629f81f102a92f0e0748bc297b704145ecc57d17a92f5e30e871f0a412f5629e84610a492f460f28bd097a715045e8c07102b52f3e3b28752979b04042904bcb88060cb42204bc986d61c5a5e3c4710c6521f611e82ae90b321f43c4c4a30f1221625e2c09906092f0e0e581868f9f224c3e74bc195b61f2a5dfc2d306052ef613e83a6977702b41b1842d0891198633082b49773192c13e82a8976f09f432882aa976b164c29a4bb3883a0f425d8c0e70ad60612414c7b3117620a25d7c66d04c60ae25d6c0d501692eae13184750c612ea608e8532974f0dbc1ad80b4974b17fc30d4ba391ae1e025d0c349159313e437c421f88121b3c3278ac88437086c055821e8cfb02fc05e84388cf719ec33e8618973f17fc31d4b9d8e3a1d725cdc9e704862aa25ccc327063a0aea5cbc8df10df234c4374b8b86ba2e2a5cac41107512e4e1a882b297231d9c5a74b7380c202d4213c17708520f42030c2cd084d017e030805f16e51ff63fe82ea90e70c9415d40638d9e1bc202fc05f10e6018c4a64b8f90aa128a213c427079d2e360bb81d4971709341594b87859e0f525bec1190b5214c25afc41f16bd2dde0e18abb87a20f540e38b7694af0d4405a487380c62aec0978063016e01740128b8703122df44ea8a651232295c51983d707d628344db887302d605a40fc819d021202d401182d506a2093417e4b898e622a5a5c3c063016e27544b88a6507da287c48c8a5707c20fec1fb8a0d14ce26dc3b2835d0896110c0ff841f01692e161038164970721cc5324b8187d60f5c4d74b7d94ca04bc5be4b7f8576089c15e4b338af6179a451cb3311452df650f8971040e21cc0b54b7b95fe14821acc35905752de61f583ef13912dde19080b496eb1b3c31d4b7380c626525b8c25307352dbe35f862c96db094c1ca47d991ba1f625b5c6b10c592da6344856f0e952d9e26784cd0e952d0e2ab8b42908b22ec4224b6584b20e525b1c8c711c12d861ae825905792d7e21080b496bb2274463887096b70c6c0e380b496b31e6440647db8f3e1f6a55dc91914662aea5abc35701692d5637c862116a7230444cc8dd11312d461278394969f1ae43a647d391ae1f4a3fdc8dd0ff52d362f38b1f963e21b25a5c10b072d2d261ae825905652d1e35f874c8fef235c3fb479391321e4c46086f8968b1d8439d4a399472008a5a1c7630e75282e3b2873a9137234c44d490d941624340114b4184c20e7259fc66d0e752cf63ac8b3b962a222259cc3ab166f2b7c3f54b35823e0e5a599c8e9117d2cc6208875c965f0554409c81311d21f1a596c6d10d962cae05484a30f5e2ca646b8854964f16742984b258b521d3a591c59b0a612c8641a88919126224246dc8db163f23744454b1d95d2230258dcb15117d2c0e089839691cf10e458188e6914f234c453481d8f3e207258cc66d0c592c5e2be81eb0bc52c5647488e696270f1421c4b11914e234c4764b0f839603a40a24b0d8d9e1bca585c5a90ea12c26476881791a6205a583c6890e992c1613e863a960723a441648118f3e2042580c8dd0f912bfe3cd880e95fb04342984afb845e0af2466c8cd0e492be605480750f5a23543d04af7824a0e6a57ac63b0e420eaa3dbc8470f1f02a43c787b695e7024c05a4af184560a5a576c66915d92bbe35a82670c592bb635a862c95d703b41cb48738a9e296a3cdc79b10e50b7e182830104520b7a574c8dd11b52b9e2ff823f04fa186c31d8ae5912e2b8e47488a295c320b456fc8e910252b76009801d04d92b6e469883095b3003c054878111ae1eba3c2c00f0f071e143c14ad7901a2b56463889c906f1e7c41b4ad391ba21b2568c0ed0735202e00784a30f06234442b47978f2e202a1b6c50106da1c52567c17d07a92b3646e880890031eb446a880095970f2c18041fd841a07f405a44ad895a008a564c27d07722b1e31d8ac58e420e9a561c2830da218ea560c4f10b02179a55fca19157b0f644e34abb872a0e5c085811b049e008a55cc3b313cd) (q (ReplayFast.packedGroup 6 0x2efc49f83d912892efe499874f0ec61d845df89af141e284c50b833903e21024506c439106220d43e8884d112228345f2c53f00e219642798bd3093a146c2f34bbf880a2e544168adf16ed2eee34486f8972b0f644df89c5171f07c41a2843896ef10141c08bbd125d2b461178ad094a32c543ad4a1d83ca15f429f8a1d0dc923162088381077a23142df478b92662ddc528878b171e26141ed8a1a971f2e3c4b489cd01f61d3c3b187611426285c1ca822f016702cc5064b8f880a1d3c3b1876107b625944bd898103e20d1421c8831072e1f440768bd312e12dde50c8a5587b6260a528c94507b624ea526c021003e21a2462ca3d074d1e2e50783db12ed118e01088c4810f040c043846300d208f43c54a3d84f228f2524ca09123a286a522caa30a962a623c1c5650f052906010801f115d28963b28763144928f613a8af88dc31a543704a39847e307251ac4630a4928ce3948a98943b13cc4f8c7d11825274e0ab87c715be16fa4dac33d0df1265e37c89938fde230a4b7c27504620aaa4a5c4dd0f6e120a49cc53d129924ce1dc83bb127924be3938729152524b6318862d1243133c03f491d8eca1d3a48dc0ab06e5246611f82ae922b265c4c88ad89227072c07481489223024c17e490f953608e4485ca3f14e2249c56c444d863e113456c4293883a240c220835318060504149490386ba1102149c3b10e5e0f3c167829291ff317400f48fb959a205247bc3cb08760c02474c1830b8215b246ec5390e5a116246bc37d06fe1e1246ac4d3099e14d2463c8c707a110a60bb842907a50f361a98363079904f609e817f01d50f365af83cd0169234e2b583d491a30de41d448cf86f20e9a463c1830955231600f887a91770c0417e86a90d6a008400b826e8167150c5bb40af815e02ca011c933004522d649488c4916724e445d48b191ee22d2457c937116522a648588b09127243c4574885920e22a243dc921147121e6492889290ef24bc442486991f621ea433c92d10f1217e47f88769057240c43444e59232219a258c91d0961113648d885e8097012c415431f9226113202cc059063d1166272845889071374241448189ba1202241c451090512062288480896324542584021804212c200bc0170961007e00f84b08047293401148c59482008a45dca55004522d64a580229167294401148b193e2008a457ca1d004522a64e98022912728f401148859492008a43dc96f004521e6522802290ef264c0114869936a008a433ca330045217e51a80229057244401144ab8956008a226c44d00451296252802288af115c011478d90561e32413c82b104d1fa641587e88f5720ac3d547a790561e9a251c885094502a644280a8801f2214007478791761e1a286c8d10a19216e46888ae8f8723443e1484391a2210a428c8d7171d1e0646b8780907b235c45a483991ae20f2411c8d710451e7646a879c838320e40e04035907200d23fac8390fe91e464698790909b234c426472591ba1c923dec8dd0f791ee646e87b88f1723743c5482191ba20823ddc8930f751ec644987b0909f224c4284317918e0c5a063c8c7018d1ffe46388c48fbb231c45447bf918e213a340c8e90d01159e474856681c723a40714725919e1c92340c8b10d011ef645986808acf21dc2b347bb90f6159a3dcc8790acd1436433850c8f6b21a428644c590be1312251c85b09450c5e3ff831683831f740e040e38f7a038a3d8c7bf01c5031e3dd80c68f5b1ee406340a98f6a02a23cec7ad01511e563d880a8806b1e7401a47918f2a00d23c5c7910069003e3c5800e8f0f1e1c007478d8f1a003a5bbc65917c92be60278c0a95e302ac5dd485589c22152573c45518211b9629e8bea816702cc5bb46e18c962b9a36dc04d15f1171e3578bbe8b7f0e045ca428780a20a1a142c05105091436229850c89fb136c27e446f889e11ba283c4e10db513ee26f85be88db113c2364075809a01d2039c04d00e5120e02984828903014c240447989b613ea09dc04f027504e6027813880ff115c23c405580aa01fa03ec05500f9138e27185068a0b138c282450389c6140a0a3c057028d052602b8148828b015c0a2431f863e2bc214ac05905290a4e02c8292852f016414b44e789ce171a23bc45708ed11ee22b847a88fb115c23e44e989d21b82371c4e90dc5172e27385ca8b93139c2e4448589d21b9222cc4590909058602a8160976306645d84b0f80ae2c3a634c6cf173d319e3e287b38f6602a25d1c00f17461f02414c75b0de60cd43ac86f3037e0d1c20dc82908353196146832a9653128c59488808f031e040074c6388c21262630c27d05552d6e16882fe903f23a440f48cd81aa2d6a45cc35f01690d9e47488cc86ab0d9c1aa80b48fab0b3c1e7478382e6003c3c187d490ab128c36d885511ae22e262fc4d309aa0c0262ec2d3079d316e49e824312ad316626484d30e25315e1218aa698ab1ad431a4c5387f60f8c4b44c518a2a14723efc7df0151313e05481f50fbf1eb446a87de989b1ad43174c4b815a02ac2164c4984fa1b3c31f4829905202a23d9c8bb0f65311e1bc8bbc988b15ac1e84c43831216d23f8c3930fe20aa2620c09504b60c0a28ac71f0a2a1872317c25d0c5d30fe10382150b6130f6212842301692d5e1b48b56987701ec06d45b789e61be22d8c5b7094e) (ReplayFast.packedGroup 6 0x114c22a8366882b1d142de8414898b1be437984f10989104e3a2841313331b4c3ad498d993618842338850805b00b44d4898d134d02ce4cc80b299631ca44ce498d931a1d3c3b2898f07ae32c265bc5bf10262f72655c98716da32aa65ac121196709941ce4cab872a0e5c1328caa99632624657c3d907b60e541cb898712c2010c0878b6d10bd32b634988569957043c42f40b3802e008400f885e805b00b40598a070e562ada654c425174d1e460f2857d09e61e42653c403088132963958a069947005409645b78cb216da059c02d0166324a650c6cf0eb1327e073812c993b1794376875e99371a2c300861a993314242b8851e992f1bdc2ec875e992b1b3434586f2882b10543ae4c9397122812648c07114c9323e05880ab06ed323658d86f291cf1aac3a840b3805a02cc3fcc72b13f1118e00b8462816700b43fc80b311cd322e30e88a1113e20443cd83930e462f32639c44b088a10946014c138e5626b2526c72b13e5289600b8a4c942f013c0268156942701c458040b38e9e1d943b080b3142e0f5c51540b38eca02cc504876514260cf44d8837b144a14fc08083c30112289c12186550726203c406879b15aa2f5c2308765143d284e1bd876502020f0c5098a2704860e4c406879918e62c02509c7650112304a059c76307ae02cc5094c89905a2c543af4b819086235c24083930c7228563ee880c81672e0405980891429321e2de813a990b102c20687948167040412180b2990317fc325861a8dcb03ec2be8c810dc9320e44c884a99031f245698bd498ff1ca44fd48e791ce1d3a52ac6930df127664ec8a5497cb08fc30d4b95936e25c45b6810f09c927de4fb8021002e007c4544b77878a0d140f88be50871239e01687f90eca1d8c3b088e7142e28ac2038a63153e07c44f283c5072a0e5c076804317a61f3c41a83db172a2ddc4c048e7805a239c39589ea98fb2b4c2924c7b9132186a473c765005a239c39589ec98f32d4c37947918f221bda464c891119131de29f80fb0afa147a639c071143d239e3b187f9068a0f14393872b140227f40f8840711ce31ba638c65f0c5931be3a2846897cb20d44488831109a1f441e28be496ab099c1ca4b0d81ea041c4054a49867a1a542798b549483118430e49d38a3a1e3447dc5710af221723fcc72b12851eb644c88c116191e4646488910bcd13163668850898708bc1ca44698d9e1d6a016c02d080b28cc55b42c584fa192c16242cb909a230a162c5ff0c790b0e32b846117ad00b6202802d14922862016c40518de1044016874e853f07340e9856c829f1ae43a940c7802e2902040c8fb072500b64ae8a8b145a1dac3b48aa1156602041ef810107020ef43a28a0d0a7e29ec49a8a4f138e053c56f881f162a16fc467875d0eb604cc13a85bb0d9a0b0c035834703de13e4041829f0f921f3456680c70726130c016880a858716ec1de88cf04ea16fc09a81330e8a0e041f082c2853f0d1c27c80830f921f3456687ff07260a7c37c42c381521ecc3fc87d7059605cc1e4414f82020e241de8381100e0e4c5cd80898d7e1d42040ca8b12ba28b43b58aa10ed22acc63983e51306306c04040858b7616f4595408380d607bc0ad4081867a0e041de8745141a14fc53d8935149e0b0c56f8b150b7e0e9c3ae875b026609d42dd86cd010603b407f814d029e06b4462878d010213e442e80c70af2223c2f34083877a16fc099853f0106231411e808881070cf403581ef09f2056c3e680c7010a020c4054089877a16fc09a88c50f1e019442e84f10af20224234879109890b0e19e8381077a1d145068a7b126a293c4e980ed01e203fc0d681a7010205bc3d6881510420f2416182c50f1a1e1463847ad877a16fc462814d029e13e43d64c719032205c476875d0b7616f442e879509e201ac0f780c693a722fc3e3833d07020ef43a28a0d0a7e29ec5278c77047a08c463881ef118a2be440b89d311da0a8c3ae85d90df131de3f583bd14ca31d60388659055d31ce516876915661dac55083bd1392287453249c9938e279c4e4898298e30ef40ad815500d62be2637c405177d31b603282aa81c7142c09980e298d726e44e286b717d7005c5f54c63803e219a5dfcbbf0e9d304e1ef89b0977f1d9455e4b8f8a16147a55ec72914452956010801f002e221250dc78b02b5283613c86d3074e2c243ad4405880a28641eb840514322af420289e7143229544e4cb6d12670e5c33fc121021e22ba202c4050cfe22f61eb8a1a8cff24cc1eb8a0c880b101450d89e9171e0f644e445078d2a2f7a187c7450eb60f24187867f015222f42834b8f971e0f6c4c24b8f98260e5c0878b6d11651e2e3df87cc880b24cc5df878b080a283650789450e9e1d8c3b08a13142e07c42048345141910162028941171e304e04a812103592e3e5b684a11161101649984050e9d2dde4f28b6d004612860878396880b1d843b182e116ee101440a881915be205c4108ad30f3220b44768b8f080a1d143ad875d094207c421c83450acb1ca454a44a189c21d142028927153e0d1436986cd0872076c0f6879d01521ecc41d87f9110613ec1c084a10ac615941e482cb000609d411282a7055201c40a981510caa11bc2924b8f95062e3c5444c1189e22caa605c65718c5003e00787f905952f960f88be497d7007c010882a977f))) (q (q (ReplayFast.packedGroup 6 0x379e1b582b49433353c50c4de583f602d26f1c0bf01821be26f0c0c1017a17926efcbbd04fa1c8431d4ddd83ae056a6edc5470a61375e6eb82b49bb3191c6e04dd7807201f26eac771041e112a6e9c27904ea2b626e8c3650d6a18ac316871704d2131c03f4dcf8a7e15ec2f14dcb84fa372c2344b3b8eba2cec2f14dcd8d1e08d44054dcb96120eb2593c125164d3236646875a9b9323ac44c86189b8f0ab459b83ac9b8b03c407f878085971be4165849c9b8734bc1d54dc188d21b3c6464dbf962a11a2641c619190612526dec2070232059a6ddc27d176e122431e4db98e7a1d2458e80628edb1db4334873a974b1a441218ba49b4f082c0fd8c3d1b4d27c64f8815a9b6f1c643a44db588c2322a6d9c65504860aa26d8c2c90d0136be1bf87809b5b1b4c3668b2a9b5719b412e82b49b5313cc32680629a27344c24e48db8e92236c2f04bf98c8e1b3c5fc4c698c8e31a23bdc5cd0ef5369e60184429b4b01fc35e84cd0ea1368e27985e4965f2cbc4684da18ebe2c6c6bc4d9f8bb21bda6cec6ed18221d043ad4d9b8fde1f440ad8391055d35ee6bd862a9b3305ac0b680e50291365e21c8d4b0de9346e20586d3066e346c3af4b1f963e14726c7c7411b1d365624a863915c621226c9c40b066e10e2656c68b1959364636784690ebe1d040424d8f8e862caa6c6c0851296117c24a4d8b822e0e5a6c4c05d065a0aca6c3c11d0a6600ec0b44d858b2614c26c1c7430eb1304627c8c1095f72bec30e4d818e3e187a386c6690c56131c18ec7170e1a0c742424d7f81f22f42640c24319012c362b88579161935f6315862d16ce35ee023807e96432c8421c4d7989e6196437b4d7389e635ca6bbc6950de535d62c9874e9ae714f42f34b1383e22c4a6b8c89b1186018a6b7c54309e62d3607d81e50afa2d326b6c20b1ad70da42254d698756204c0ab4d67867a31d25aec61916ba14726b2c8a10fea31d2645c1011915358e2a183c51ac523262be84f30a7a07ac4644d6383e20d1403884f30cb2056c3e687d10ffe20c444686f708721d5c2f24d618c9e09f436783ab1a6e18ea6afc1e502a93576358874c9ab72ef457084389a7f193c1a286cf1a7d356658484689aaf166c3b1874e9193179c46486f89aab0f141a28c749aa7095413484ac9aa304bc2dc88dc9a9f1ca45084d4d8a6a18a43a84b6b8cd62daa4e6c3ef07ba2732486c3dd1219352e3ff88329a9321042404d4788c2195c5ea8b5d0c412dee07e8b7b02b61f245668ad3072600cc5e64d4584920e4a5bdc02900562dea6a1c17b07a135061bc8409075134fe13e8409087218ec3ee88329a7b0e544f44c8b8786090c64587210e3e2dee5bd83929a772b8c5ba4c8b8486322a3dbc63b0c7209ec3db84809a73167408c85309a6f1f7440c4d358a5e14c4699c04508f503de03280f702b534c638e875a9a5f0e0c1c28780907311b441c87a29a5b047c1cd4d21877a3482695c759135f2c6c37849698fa22232486c3ef07e60fd44e689af12d20e54129890d072d34a636486389a4f0d942234d258ede347a691c53d0a4a326422e8b2a9a4301c4328827d176e25bc1d582ad047a0cec57c4d1f86ca112a5f2c69d17c934761e280fb03c62f4a68dcb1b0ded2cf659e85e09a33099c13582571057258c250882a90ef25fc09088769a2f259c09088a89a2b25c409084e49a1b043c1cd44dd8a7e15ec68687488937136c26e8cd30596126a436c54108a2114c22789d110da2f32689c7bf10e1344629f84f903de2cca596c6f90de613e42788b2c998f0e541cb826504a6331a607c53f181d343e1c08411177a2c246374d0d91be21bc292487792fe043c43b4d0b8a161482684c1b1037a178a1c3c3870a161c92683c1b102ad34163008618881f0e0409a840e9a07215c30187849333214467089991655340642b8843090133fe44c8ad308d609145eb48b787ba0f8c4e746a188221d6a251c6a1094622da67ec5090a3933ee36b875a99f3077409a815890b31b343ad458990b2162267bc97b021e048445a4cf58b0a33ce34b874899bf136c26f85e09953136c27086f094e7180c66f4a43942e3304595492b94e6290c4958b2a8d971b2c31c487d889632a4222423184621e14032887c846308c413a82a8947b0e9c51e83a899e3120431e4cef80ca09141574ced855e088c1564ceb80d60a1c156440f881e0ea24c6cc9b131a1a4c4284ce98d261a2c30b885d0f1a142c078852097eb2fd423c4a7f94fe008400b801f116529ae2dc875c88c729ac231474b8d621d2a53acc6314e9339e19d82ae99cb01ac0f0815a94f31ae43618a7898c71ac435e8a7994f2008400b801f004529d65538a750d6e008400b8c6299a31ae46684ce3938a1ac44e04ce18832105c3d74cdf846a186a486c10f024224320f4c1e90bcd337611782a8898b1be426284f90f5d336e15480290559336608781211161335e2b885e299ab013c026815899a7136c27086f6896f12dc25a852499a31afc5534ccf89b6137c2f24ccd89e215e42f04ccb8a3e12f42904cc9977a0c3a663c10f004532fe65f84fa998b100c2344cc38a120d9a660c453089e148265fc5090ac6147a2b3c5090ae216ec2b34ba38a162e8c09d4cbd8f3a1ebc41d87810a16147c29084bd08dd1f7e0d981b50eb907de3ef81f69977138426f87589973) (ReplayFast.packedGroup 6 0x42c1048c329d6f10244ff4eb5848208cc3c2481390260ea2759cbe317bd229e2ff827d0c9618f445688a7103a23b4758cb9d177930d61268c349233195c48c4eaf82b2204c1d64dbb876a090c2ff837904fa0eac40a881911321e643ee8dbb0c3928563258a149d5b20744504a158bfe09f46048a150c793a4e13e8071103a1fd45de83ad176e0ab41c1824506860ccc57c4e6990ea2284734852094ff1aec3548a7e9cd70b4c35486dd0d0d36960be856c9b3b01ec0b244db89b63672680c4511a011c36359870c949308fc5244d3f8a7a3692691c3b91a7d334e2288e929747114c5d140e381e2038a0c1c019030520a665d8828997b330465e499999762662340c4db0d0130466088d22965b334c5964d0189be3402118c3bd046128f61de8a3c9b370f0c6cd4df5999e37d26ddc6511b751e462a087909493196452446fd889e1bf26d2c6531cd511f66d2847c9b5b13846d64b2f876e2cba6e9c0511ba5356e1dc8d5a996f0eec65b444d80961132042c4df010902061db80809d27137c7494b4d8a822d325d2c64f174911b6227846c9747013c5d1491591fa2452701c3c31c0530261da8c089d1f1da43a740e3870a038a5adc6ad16b52f863248be08acf1d0c2b3494b80a6252a635ca7918d502be05580ae9a73154c69c4def8e562e22671ce8f134d33663588dee99a3045c66c4a798d5e29e2631c6ab18c52fae6688ce293731da40a7445993722faa063ca7d018d04f6086813c80b7016c22c4b5b84aa2d6a365c5090a161e34423885d09021b2a755c64f068a0aa2040c379020202041d54ea98ec22d3a5d7c079175e0af418c82969caf046c72b4ea78cde1cea6c3c55500261ca4395811d00f2361c752cdf702913a8e16983d49d431abc3a64e9f89e6193424a4bc19782055274ec1cd1761119623282490c391a0637786809c8b20c421c44d98bfe192430d42ed8122004c023803905da0bcc1e880db09b206540c248c7883e0f5411482dc8307060c00e8013095e231c72283d49d1b0fec55b4e7d9d1a2e2473e4e9b8d7e0c1274cc123115d3a5e08084610a4126be4d7875e81d31cc40744e959cce0ad412688ae9d2716ec6804e9188ea18ca747c3c313cd3a363958e7c9b1b1aac3a648db8ca613cc2a1873d0d221d2446d88df11c2238c2de884d0ffe224437885e70d9a1b4c0f78d8c9d17229c4768c6e9bff08e46ff4e8981220c126b8c6951ae239fa743c3fb12f13a161ec8d4e9d07227c4488da29a27344c28e4e81932a0f0c4ea4e7f848e1a5471a4e7d9c4e39ee4f383b7140939e6221844506ae379273bc9a113c20ed44ff4e278e52389a490c66d167e09845a08e770c6218b429589209cef01143184e7581f62f62736c7291cd939ce1f48d4e9c6316e459d4a418c9217fc52044f589ea07cc2f34e2982f606aa6ebc54712a51bf622f846510150db61b6872b0e5239b44a9436d8cde1dbc1b5873b0e4e1cac1b686fd0e1e1c542658505015a38a237ec6fd0e2e38c405683271bad38c624284a90a0a38a60698e308dfb1a0c37e84851c5202b46ebcdd7173117c638787150996035c282436d86d617c415a82bb007201f4056836d0a02121434187168be30dac71485f10a0211241928297002a01f45bf4e7195ca18e2737c97d02423962736ca23077627ea735c46109e6344c5ea438f8ca61184437889b1c020e3c5ef43758a6614c4266847a85730ad415c83749cd32b4430e4e67856a00e415d414787f226c2074c0e9028d390672089da963b2c743a44e6588161b643ad46f58d121bd2731c2630579376639e86911bb139861fe89769cbf128472e8b51116939760908e569cb72d4c30d4e5990ce043c4be4e5784be0e7272ac96709420e541cb824f1a2d394e5518761153d394654687611511393e514833f13853936726876f0eca2ad2726ca2b0ec228ba195c44106563792725ca210eca2a32724c41118dd391e298852f0226115a722c32105b9390e08788789c830f045104e3f883a110a71ec68505b938ee3488e349c7333843d78e378b7a1d7271ac5ff0c8e186a719c72912a538c615d8b7f052d3896348873d1c4938be510876f151138b65118e2b867e26f2712ce250e9138a638b8715064e1a0c2424e2793f60edc4ee4e258d9e23645718e209c47288c3b78a949c4317fc323863a9823114c22785228d0330443768680839707c41e28e0c828f072c0a34e1f81fa019c0ad4b238a8a2c8a2eac8e10ffe236458a86470d9e018c2ea87589c3b01540b54e1b82ce00dc0b54e199c32263c1e0893c9c330efc1e189469c2f0efc1da89ec9b6b150432b8db485730ad406882b891730c6c45c4e1592f22774709c3fb07da28ba512cad311322f5a4bac975144938462a2859b1a692eb653e86ab0d7a031a0e1c1c31759383e53e86b70d4e031a706c0710a86056a535c71b14d615b2705c321064a08b25f7c4d717dd382612b83949c0f039c2b64e05981a1d22701c24306fe03bc1c94e018a421c7c30c4dff8c2e33a428485209bfb15d42dd85e29bf7215c3da874106cd340e27985e0831b1804681418b831606342f34df98aea16ec2f0446d8efe20ec2364df782da07140b44df58616179c2f180c5037e1e526f9c30d061218ea6f8c2390f0937be32e862a9bdb090c3104deb8cba2bba6f4c5ab0d6e1d426f2c20b1bc9)) (q (ReplayFast.packedGroup 6 0x37c3938a2c81bf037c20e87d481bf0b3c00d8c05079a3c947828ca901be0b3c61a801b1dc23c1c0cb8291079a0bf41298f250e7a173470b822f06021a2479489e704423cac5028c0706f22aa45458a4f126a29ec403880f101a1e5c32a8b150f322b5446f8cf519363bac3a4851108d615bc2bb81a9131a21740b788810f1a1ec409b899909f60d1c61783a51b653cae1da8a049e530b3c00d83cd1baa3c92654cf2500363b8416783cd180a30d417e825311763ca206fc2cf186a006c7708f07032e0a4460283cd05fa094c45d8f250e7a385c3ea8b5f016e32a478280df1e5337545594f059baa269a654cdd51551037e20180ed035a15bc17e822f06021a2406f89db0e92237c44d8bdf13a9037e0188dd5140900c61bc83b50caa03b40d6856f05fa08bc18086890e923c1446f8815118223ac44d8ca91dd62b5c2278031158a0ea406f875d037a374a792ce1700360b3c61a83cd05fa094c7708291180a22ec3a3844b0e4e1dd270bc01b1bca107c3ea4c97820215ec29f874911ca237c408886f16b12aae4c986f291730b3c61a830100363be43ea48839c2e273c1dc89ca852330d41678ee1052222e444142919dc20b3c61a8f07192e1a245798aab156e0a4461b82fd1352094c4f4872b140e0ed439383cf1562100c7568c809e1720dc21c4d3d8caa1eb464042f99b6a299a148c01b1dc20b3c61a8f07192e2bcc34483cd05f20a444d48a5702ee0f523bbc4d303510a46517832d15562ad469e8655059e090c1df8f090eee1fac3f68adf11323204558822d04e20a444678a069e13100c3ea4c9780363b841678c351e0e0c0c180822f04a6093419683cd192e2aac55b89e9135228bc7848ab1194a0efc2048a7e9e13325c3938ab6992f1d44167801b186a0c041e683cf06360f540e685a30e9a10ac395877c8f431dfc3d04b87820225725adc8311186325c21c4a7f97722cdc62348b995e629fa441cf1504a60c0a3bbc2a904e208b20cbc19716b62adc1678c3511720c04344801b1dc23c243bb8c0511761f545c381971e0e100c5548a4f14f624d44f38ab30caa0fbc516841d16be281405b820b0e7a0ed41bc8a0d1e0a205447588cf11a21d743ad81bd0d9a1ecc3c788831e161d2447288df1022226c6048ded0062037c6e94f0b837a29ec527856310ba15fc27d4f05959a2ba4604874901da15bc0d648b9859e065c784801b079a22e45ad8197156d22e645c89e69def0fbc4f64c359e161f52602c28b18692e1e0cb89a694af006c61b835f14ad2b5e18082fd0d1208bc30d47778eee1f5245cc3ef14591dde7858b5b180a2e1c45c8ee1059e3c1c0cb8f090eee0c0417e88bb0d1208bc792841d0eea16740d680ed134e2aa44f38aaf15662adc5028e3b15ae30223bbc8b900360b3c5ad81971e120f3478a8776970f3c2c00d8c3706be0c6c77b8b8691733c2c00d8b87039a3c1445c8c369e0b3c247858ee1059e3c1c0cb8f051736269a62bc9a518ae2792782cf091e162c946028b871e2a073400d8ee1059e3c1c0cb8f051e4f2aa45598691156d3c165928f251806112a602c01b1dc20b3c7858f07032e3c244668f0506020bf445d8689045e3014792c403156e3c0c77e8ab3155e3c8e39e84691b8223ac1a288991c76289a790c9e507de28aa78fcaa513c630245004f1d934226946ec89a29e0f095478383029e372c5478cc73d08d13c5e4f2834513113c5616783cf07aa0734785801b1dc20d5478288ba978f09543608bc69e1f3c3c54c4f13933e0d1454f4f1198ea13cc4cb4f0f87de2772786c6e71de6194c4d04f078d5a3c1a785c2cf00363b8404c809300422d7c1ea81cd16e610ac705832905f61a1a782c2cf0036093448883d51c163bde0e680b496b73b842d4875115e71b0c3578020832f3c24167801b1dc21cac57983cf07aa15442aa87390e6e100c0e68b251df22d6c77b8f0b1e0a22ec0cd81970a6922ee18086bb11753c163948f0513393c2e00a8b7f186e032403e4f0984a62bda5adc25516b618b4783c6c100413c167798f0515322a543488a909e0b2a3c4978a99152a296c39e84f308d22c6c0314f039312263c780c3ef13513bfe4f083ef144d3be618d8ef89dfb3bf477f8aa50c9e2a9a77fc64b0caa2ab277ec9a1134a191c4d14ead86f23ab45de4efb859e006c70582fd1df30f342154af3859e006c77087d51df209547058efb08e2008435683d5060607345794efb84aa14bc31985a70d5a008277cc7d5059e00541ba8ef70a5e06641ea4ef7859e006c00a847b099e13342688301119a0c6c1e681a9039a1cac2154ef587de2622779cef30caa196452f4ef3954e195c5314ef187de2502777c3ef13c93bb61f789e09dd71a443104ee98e9a134c3a74ee7834e06ac065809c9dcb10441d34ee38b2616944fb4ee182fa2e1a6ffc1011a8a37fc1c94edf8202147a67fc0ff19fd3b760788b8e9db70d1c19a80848dd31d0c2dd87590dd2178276cca010e4e2812524c41f07a51c3e2308a4889971c54265870e8be3198c2f84ed785b60f5276ac17d03513b4e2bd85249da31d7418a87589d9f07bc03581589d9b107c16c83ce9d97153c4fd4e0595a62ba47024ec995a62d62763c633099a01fa762cc7f14093b0e16682fc9d8305f41e84ebf8d0a0f3a75ec74f0e9a37a42cb86a713ed3aee353874c9d73) (ReplayFast.packedGroup 6 0x2e5e13e8c6881d303a41d84b638d120baa58ccd5907412a9675a885694ff046c1ce4a7d88c21a4428e8a6f972e1d221c7c6f9071e230a52bcd4b0ded2946349885c9403168c3a949ed817a077c4edc0730f4a1e524e7c1f30f1d22e613e83ac9107096c01e830491030a043c047b184b20e723bbc3811dc91cd644c8be089d3090c1da82aa88532d8c5f043a1876a311a1bbc3b306f210241d343198cd609846f34295852a29f2115c38502660eaa00dca330456006c394829514461d9418c42958e5229ba115ca330e4e1ca4537872b085e1b9c115837704a20a5470586bd0d5610ac01081d30573165c6d2422b826e0f441e7817d045208ac16d82d500423ba439a82b886ef04dc394872b085e1eb45a886e70eee1d443a786890e6e0e8429784cf0d8a0b6c1ea81770856382c11784e90f620dda1d0c689085e2a441d084288eef1b9c3bb81370e521cac2178b510b56165c01082db07aa1a1c0bb86890856382c11784e9125e1ec621786cf1c6a191c44d88c31c5a1bca3d6c7630f27168c3a7477786521b8a274c9c107d62782214c9c313c6393c5438a9d14c2091c5ef83bf8ca613cc3c943a18d9e2774715832b13790dde4e183eb13c50cae34a8e7f0c8e31e218ccd6d16be39e214ac2511631089e5ef86531136230c27986f0826f04dc3938030826f2db4018813713cd065e0dd815481bf1eb471a403180360b3c61a803101be10a41138f09032d089e1aa86bb0601065e61a82cf01be10a452b803109520a4400d8ee11e0e13a41138b6d052a065c3448301065a0c645138a291bb228aa18cceef0d223bb214ac22f18ae0bf419682951c2e273a0cbcefd0e8e3c0c0cb87b11ddd089e20e8226832f28a47918a2a81bf00c42548291032e006c77082cf186a3c1c06f83cd186e0c0417e8c5f0d121aec117825309d2089c2018b5f041606b40768319140628044ff431986323bf419589e11cee2a9c552837907263c6c403432b865627944f186cf1c6a1cf4528889686570ed46048807101a2b7c56a8c471d59089e1678c3500360f3417e822706550c6677e89a11336268c4c589a513121cf42ff86cf1c6a0de444b88a111362b8c58a83671022237c31d875b0e920e842898c0681bf00c4148801b1dc20b3c61a8f0701be0c641bb88cd077e093452b830302ee1dda1dfc319186a3b841678f07052200c406f898f077e1aec18182531de90efe1bb832d08063c721bbc2cf186e0c044c786bb11010c6606f82910e8e006c77082cf186a3c1c1e9817714ae263c4c58409052a3c1417e4295865a0d5478e40df81be0a543ea40df81be00c414882cf186a0c0417e86bb04a63c8214ac0df053200c400d8ee1059e30d4783832d119a0a5418c83030d12134c35d81ad154e28ac5568a03022e0efc62b8c1c86330cb420180df1dc20b3c61a8f07045e094c4418f1511710a5600d88cd065a100c06f8031032e005477082cf186a3c1c00e8295060608bc1298883025a22e40d1817706a90a5614c86bb191e3be206fc299059e30d406f825305fa08b418c829481bf0a4400d8ee1059e30d478380df139e32a41a28eff0486272c2048dd881bf220c77082cf186a3c1c148837706021a244ed834501bd276e14c86e71dfa289c51489ed1c6a17fc13e8d3b112d0dde4418ee1059e30d47838291065a0ddc4ed8a2714521a4469e49db852230d477082cf1e0e220c19680df87de0dda018c01b1dc20b3c61a80210faa0f540bb803106021a1c1aa831b01be1b8a45ccaad14062a9c53f89e4875f2cdc5dc437793c2278c4e586911839037e01882cf07aa05dc39788b8806330d4167801b1dc20f540bb8a570faa100c1488f0706ee331c01889a1131e0f3406f82fd134608bc6df4031859e00c4129822d0faa30d41ea8177075e3bea018cc35059e006c770802107aa05dc52b86a906ee331c4ed8f07139e00c24edcee1059e30d47838efd0caa037c51349cf845e0bf41e68a270486273a018ccc706ee1a2477087d508060a441678c351e0e00c44e781371e4628a2018ccc700363b843448c35059e0f540bb8a570faa100c14881971e0e0f3406f841d16be00c473b8a01076a279c4ed89e31baa09f44ef857b1c4928065008dbf9c761cf46df8896806300c44f089ff154a311c39e8d588063082c05b80311c6a3ab63108a8708c22982018c897162a00c478c89e28063228440888971e36280478f873d0061331e1bb801b1dc200843548689186a0b3c1ea817714ae1f542018f07154e28ac4d283cd01be107417e8efd155a280c11782530bfe279430d83b51d590dde77080210d520ddc1488cc71ddd0efe1df8cc713c90dde77080210d5230d416783d502ee295c3ea8f0705220ddc440872f026e26241298efa910310bc3a388811e0b094c781488188060b3c17e832d1e390dde1488ee100421aa43448c35059e0f540bb8a570faa100c783834506ee3bf444083950f62385e65483ef1bb22782654caa50486278a3d8c42f0f61220661a82cf1dc200841ea817714ae3c1c35483771dfa0a4421786890faa100c11782530f633c8c1f789e286ef3b8401086a906ed144632a824508d63baa1bbc13701be301461a82cf0f62144417e822d06320dda3d8c72f01be02b4055842b0fa91446129872713cd0886038854108c20ab43f68ad31132380209bc29107de)))) (q (q (q (ReplayFast.packedGroup 6 0x24d45278c0901ea041c3c38f010f8a15bc68481389f230fac7c889c69fe71cf467a8dac9fe3071c2154fef955e3fb63288a649fd737bc7a587011f7d3d2e5cd8aaf1f5a2992380cdef0c16279c5578a6507d6271c7a58beb1f4a2acc2d587010c5a18ac7cfc26900fd1c063588b471f4a1c047a0868705a639da66dc17d1f3d1896312874c87072b8c56f840904fa2ef475888b91bbe0e0c1c281bd0db204e43e087c519b61e027f4c74f1dd21d342cb86a701653f9e357801f002e1392782c8710e323c1226bc1ad0ea2135c04e4f79812a3de2034c069054234bc1d34fe588d61872758cadf162a3ac27f1c26b04ae217a7d6c65114f6293c49a8a8b1552281423085ff0c3a225c4508adf15c62c543fa8bbd1bbe2edc1c18385173a1b64034806f1f593f862048a0499b71ecc1a18cda9fbf09ac12b88ae9fbb0ce47edcbf1138d337613e843910621fbc66e839a9e971b3c7a588bf15be2b8c10f8a049fb30dd40238532860f0c1c05a4fd7909612627eac079023e0e6413083749fa7047c0b483991cae015c12784570a653f465718b150c761c646504fcf8c9229927e6c64505793afe3a7874d1d7e3d0208ec11d115d3f2e54c83f512f134ee1eb89dc8ef31de469d4fc987da279a7c8cb471f221df27d3c1771f4d3f1e2ff864b17c93f1629e8a6499af16ec66b4fc19c1627720fccfc103f1097e127825f10f53f0e127825f10f107e60fc80b49f8301ec10281649f7f3d1c4f34e658eb6399436a80849f7b1c643aa863a9f7725e443c83f116da26f27dcca2d0a9e288a7dbc54f151d3ed62cb8f349f67269c2a7899c9f63153c4bc4faf9d5226027d6c7810b7a1eba7d5c5550a9e2a027d4c4330bc53e9e0fc81a29f4b1d443a786b10ef93e8e1f589bc9f033e044d58fa187e225927cfc597034d3c7678e81cd03453e7654c887907e609944de4f9b8e7a2a627ccc11511093e5e36187509f233e4404440f38afa2b4c5ec8c5101e6040c11a87849f2b1e54642833308713e467c88f93899a3e32780c74f0ea21ae43be42c388c22264569824305852c367808988812f025c0d642c38c3a314416186010c062c32628c46111322b4c6288bd49f2333643be8b469f1f077c2f14f8d99b21ac403f804717d93e2e7c283969f1302ac0e381651f0f00e402a4f858216046c45748c9954228b4559877d068a1964464868907ea3e0e3a68ab69f030fb41f589629eff1b3447d4f7d8212045443c4f7b87ae279a03bc20500ee023c7bcc1ad009216ac23b4f7787d628b27bac39904be0dd27b6cb51072e3db41ca4f7382f603aa7b8c5a51eb13dbe36183049eb3005c0108f58975311d45d44f6d808622ba7b5c3df14313da6068844a9ecf11d413486329ecb0f8c55b4f63842207fc05a4f4582da14cc01d83748d770fbc7a28ab68d67271c35d86a9018d1a9635986a5018d3d867a0898284a3098c12888ae96df09745b74f5f8d821ab40634f5d8a922df27adc54f0e753d6600f88b09eaf059c0b6814300f602d27aac7ff1e953d4e00b801f0042219a790c9611e42261a7a8c1151e9f04244574f4d950214f452d4f4b868a35e27a4c3d71a9d3d1e1f78ab69e8b0fac5a389c69e8704244494e9982223a6245ec6af018d22de1c488bd116e0fbc50448bd917a28ba508ca9907c62842507ca8d07c6283a510ca2107ae283a7a0c5970b56031a79fc6c3018d3cf635586329e771a2464141c5834e06ac0e280cb04393ce61f089849e6f005c00f802110f13cd600f8017004222d2799c4eb0e253cc627e85e09e5f11d423884b1003e008422b4f2d8e9e3ba42c980c69e5300842724a6f8af629ba6d3cda718e53c965338b4f136d3c8e5338b47136d3c862cb86af01653c7e0dd815894c3166c5b349a394c2265432489a294c3195c3258a60852b16a43a880450a5e1b0c23d4137852a04da018c29500612d5e14a8b5695e70a5457948bb852a22ea148c2950521070e14a81c29b4f0a546d34de5852a379243ec29510f931ce14a8c72802f0a5400b401f852a007a47fc29511fd300e14a8c02879b0a541e64021852a0082149c295052530f614a8c3c919b0a544664355852a0d525d3c295174d2aee14a8aba96e70a545b94b5f852a2d7a05ac295016907f614a81fc945328a45584ef79dee281a78ec1a3035a15ac0c34b7981320bf462f80430359051e5bc8147145d11ce360826908e618d2709ce13130a0fbc4b54f1b8e9e3ba43a687ad0b1e25d435789629e33116c29b4f1582020f045ee4f0988061d7a74ace95138d3c1e1f589c6808b14bc02285309a67164c2d280c696cf14bc2988b671a653c1656a8618981f0fbc54c4a2987de28a2537ca6f181d3c0e2a08a5c9dff034c06c82ba9df7195c5324ef980e2296a77ac3e114313bb63948a5a9dcb0fec4c14ee187c62862756caff07252fbe0208bef00fd39e632a861a9cef0f5c50c4e4f97c61872716caa91c5736d45324e1787d602244e34e0b87da25e2522ca45156d37561f689829b7f15045324db98ec226026b6ca8b130616a455b4d598ec2298a6a5c5a90b2616944ba4d3d9532376c5464d3b87de0fb455b8b2513052d4e5f08b530de1295e52b8438998f1d943a64ca98d26021263cc02b0db507a627c81e898af081c4814c3789e619342bd8db8986b01f41594c1d812a06aa463c8c707a1) (ReplayFast.packedGroup 6 0x3aa455649d7954e3aa44e049d18db2271409b8ebd004524ae1f585bd09be37bc1a28905124628ec4de8137188e21e475e8a91091a296a482c72900d1123629e8b20854f01a469883b90812021c1538d4f07021d143ae88f3103a16fc5de812f07ae12fc08b848d073a05a41028f86897f1c9c4f1448d822e059a153cd3100d20a9c6c584bf091a279225fc7611bd21d3c3a685970d4e2762246c9d713a224141a289d50a7a123210fc4090d9e1d7c47988ef103a1f7410f448d8772102432c848d09e636840ef81f31a361b3c366894b0f1e13cc47d8d031112223458a884d0eba125422e8d8e854f0ee420480691bde052c1f5872912560a9c29e8a6d124628ec4de8a91026e3aa46238243152a21e41a28655004a12fa153c2a71f45311e084817b1a860f5416982cd1fe2068c0d380990b2e007a153c14b1d520a9c52d492b80d21ca47a6892a97db165c4e9492b82963e8c09b80891d7a15bc2d58597125613944e9c17b1d46007a495c6d912463ac454a42a7877210247fc8ef3054e292c4988aa708c20b0c41788151096222c4758c471a82233c3ae875f04f21d043a18bed13a50a9e77983b908120d14153804f009a01446e342a787723d54204848d03e6077c77984f31a36252c1a28da10d9a3fe475882a70ade15e42b888fb0ea224ac22784551e753ac62048ff91d613af604485970b56025413485c7002d3ac61dc8409068a196424684f31a0636840ef81f31a36222444586cd0f662b7c56987c51a82304407a81389a6301a4678cdef18fd2c8632a82c308c213cc42588c1093a1bdc24a806f0da61b3c4a544bf931a22844798c9b0eba1d7c4f687190e861b4c417861d0872119c25f498d8caa0d1441b898d0872177c68d49ed91322b343ae8b9d0e322c841c9498d868a20dc3fa843913da2c0242ac7611d792016444889511162c5441b88990eba1d7c21c87430da607cc4c681df0f5d1b663b08d5c80d301a451640bb8bce02ec0c7449384fa2e7a23fc27d0eed01a603489a683cf0c241868d31074d03ce06280a909b620141a640698db22aa42498def1fc2021c6498a8b02963f14545857d1f9201a44178ad314ca195c6288ad117a901a654b8a8b081207ac49a8a4f14f6079c21c833310aa16e42de8f950f5e11fc4a58a650cae03cc2308815109601a424c447f908609f432585ff08fe205440c80f30fba33c242ac345066615f420481eb162e2cec444888b0e361d043a18b151d622b4c3af851d08ce215236cc49307ea2adc7e483f1138e2fc413386bf1f4a046c76344939306124c54b45159c1e1df2249c493134d12fe153885c8927145408b8c930812021c6f7814b1fc22a2c36c8ab70e7a15ec6808493097e30ba249cab7126e045c4758ae907e61d244e383dd0d123c9c50c8493026e22bc1328095060a3e9c1aa4d019e1e243236ccdef1fc2324c28a8117010e052c78b86d9097f1cb425f4c1d96e2099445744bf8b7a16ec2dc8aa9151624d45278409155e09f432585ff1e9611fc40a881911321f7431d863d0daa307430d861d097e340223fc5ff0c9609f45de88b9070a04bc09c85390f8211fc697863d15ca3e3236ccaa91bde3f845458935149e29ec08b86d9114f1cb455748238e8a286236cc7470712102413e864b0bfe3ac445388971f021204420884710463e346978bbd1032205c3ee88ed0c761d7436c8745054e337419c84009f1b09147f24f8188123d2e60e8fac9e2f3c3c50c811707b23f6a787c11709263b2e7ef839a983b08bc1cd4bed8af2215228acfbf134e14547e28a8a9643146430e47019e0e279a28acc930e022a2c55c84091bde14547a549cf822a3072380ca8b1572102428a8700919303042f3449382123faa043cffd010d12361a28b211b45021e0438fb7010e2a820f3c34303ce10e2043cfb91f663b2c6f780870a9e3f2c2a78f0f0a9e14ec7d883ad081227ea1d6c9fb03d6052c246882d106220d456f8a3b0fde22441d68a5b199e1c9c5498651070512360f5843907da12341cb810b02363eea246cf811d523c5a153c1df139d021e7658087156e0fd44c140879d96260c5458fff192637bc7f08a65119229940f58a8b0afa102429d814b200a20b44178831106a1fbc4488b170bce13d42de900315a62994545857d0672021c1538aa90cae08fc62842a794ca2a2c5278a7b0d623e347f7848d09262fb428e822f0a16374c1534f8d8d6224dc49a8a4f14f60e0c5578bed1f1a08bc12b826b094a0aa406e8dd2a00b07ac21c83392007271c800c39716da3e121d6c04f00a20eb27ffcdd513cd3b2e7658ffd8a92155454b4ffb9e02271a7c8c04108f53b2e7658fb715423b2e7c8854f144637bc7658f910a9e3fde4ce8f0f877227ea765cf910a9e26747c8854f1bde288c2a78ecb1b163c3a765cecb0a9e362c7fb4ff989c229dc1a28da09fef27741f589bd14b63aa454a892f1eab102462386cf1eaa20627c8cdef1f223fd64d38fe1945a0ee45024f91934e3e445164f43822a3d0a7c8cdef1fc2362c7c84feb827e3dca7c8ca2d15163fac29d89e70a2a3d1a4e9c4f51a12252c24c8495054213b421c8d8f0bb21d7228ac9e71bde28141f589c714ca24d45278a7b02963e445548b9b0cae118416188151116234446782751fea203c406879b15aa2f5c30e851501ea041c30089d29feb)) (q (ReplayFast.packedGroup 6 0x9847ba44f5823e3f540b6447d93ce0efe00883bf0e52155461043bf877e004223bcffd00210efe3a3850f075b0fb41f58d6d1ff505767638a8a802300440ae8a2282bf081446f401180d200440ae815e80230fbc0088a9902bb1ca40ae4205913621bc6c0851c82bf27745a88e57169621e20aec01100d228b40af8ab7040a0fbc0ae42059e0e2daa0afc3ed16d505764f38259073a045c4c140118022057c54040118022057c51140498e523d32008c04900d2004402bcb511696395c00dc72910f10046024801107da2c82008c069009237bc0088b210092057c4bc8f4900d201246f78b45040a006c52d8a95077e2a4200dcb450e8e2a544de83ad0036311c02b815d10f10eb65a28747152a26f400d8c471efa21e403c8168840b2dbc7d1415f8e5201220aec25b040900462a789dd00223d2206ec66d0d7e097475e847d0c6900462a789791f461d1c1488c4700223df443c815d02be096c75e8f7880231d1c1488c471efa21e475e801080932a2c0248a2c814f1aac316404980d2273c02489e680ef10e427a85e680932a5c7e28cdd1f92260c03b80691bde0fac4e3867b014e15bc73b867b0e8e0a4462388af00f2096c08a809500923e5c23b40a795522ae41bc80e1014e20b4424886b11122c7c24b83ad157210246a080dd06ed125e2de8f8e875b205c4768ab91552271c2048fc9130624dc49a8a4f14f61d1c14c8a6508c22f5428e80ed0e3614243ae875b0b72237409f827f03ae0eb445782911ced0eb603c825b1ef109fe21c85e7061a03ca053cab906f22aa4070840915be35041bb80a7112a222c446883715a6213458f80dd0b7a077c1d6813988c2299206ec935149e29ec55c814b02721f043e287c30f02211413f82810f2a120c0f9867d087203145328461092d029e56f83771572350458a8379155203840a580dd014d0386083846b17262bfc29240dd95722b7c6a08d0906ee2c544e384091f92260c49a8a4f14f61d1c14c80dd01ea038458f856710ea0f5c4088a19180e0a4411788af00f204547bc81d70bce3c2c27ac30901e5029e49a8a4f14f6342405384f514c9029e053813904fe319a5e2c1f3087203142f34b93820e351253fcb51169621ec12f8a7e80ef01dc0348b6b93ce273e5a88f8a83f30fc44c1407780ee2a2a008c25b00f20254024801103f23de203bc07714591aee07a8d0a814f1e343c387810f8a04e405380a11a1238e43a088fa8cf709745b5407799ba1024680838900d237bc35d822f1f92260c5b5867b172601dc1bb467b871210241d98fc91306234403bc81711da205444c8ad31552092411c8a6508c208bc49b8935149e29ec29d874707ae0e4450c8c9917aa14841488c470ade15e438d850b115e273c3ad878500f2045403b817710ae02d433d83511f992dae5b58b468d77299449b8cdd076634041bc874700d237bc35d8aa9178a04bc5c98377102a2b34569839307ae2f6c0768a1913060a4462388af00f2096c04a8f7903f201225c9c12f04e224dc3a383ed07ae260c50c8291188e22bc03c825b022a2e4a5e2c937076610241bc874707da23444c18815159a0e4c1eb80ed14320a4462388af00f2096c04a8f79009205740fcc1f908ee0d445e246bb84ba1aec5b5cb6b0ef9138627084df0ebd2e4e7bc8b9303f134067bb89c686571b3c19543bf848e1a5419f83bf0a0d33766f78ec4840b2dbc03c8115012a37dc0b68049040a02d41a88f6f08ed2dbe3368b6e997304fc46e4c0f86a23b0a495ca9f07d63aa44df406980d224ac547421f8772102410f492b8e52303a10fc92b043d303e0348aa087071fd41c1413d8d2219543a4889d1bd901a60348a230e5201a451640879aa21d72034c087027a01a43948fca83d70f746a74069981e01a40f58bf713b9303e0f58087181d2df6529873d1971016e31b805a810f07ac034808719ba2df468089dd023e2dc41ce8b031a47099443c4d01937a0fc44bc4cdd83d601a40438c2196fa382a0c2c3cf030a0f52453cea9140507ae394813d952e04f40348f4b010e2adc4f383f51306340408f8fd915ed04f64d38069010e3d2c6f78fe116fa28144f389830812047c0f585311f022aa44538593130607ac08f8a0508123f8432585ff1eaa348c4e38a7919ba0cb409e8c1d87b6286209ecd33023e34b41698c1d04ca0f3c180813d18423e1e056842a9f03047c3968aaf1fde3f6c7aac33919b93d2e7a3808700d237565be8dd4920b1b3c7e8406980d224145114d319b5a363c3ad4b8f8ebe1d743a18dac854f327421c4069854e32c40344b1f81ea2e3a1d6cb3b0bc61c6c58f42a780d237bc1538d31075a0fd451943ad88120ee40c487291e9a0eb20c2c1cd03093cee36783450b7a10e452b882d09e613e42788ae3162a1edc38c8e6499130d143678c8908712c4608d8cb2925724ac588871d17790a9e1538f0f00d13c5e4b18397072a042c08d886984a621a2787c72912f1377e32f86bf011218b431584cd1f3d2c46367864f08d224ac5888dde9a370fbc51942a7854e346c1f7890515310b0e29e82c2854f0a9c0348ec78e522a02758c74f1dd21d342cb86a708c5371e1f589ba9b43343c49742a7854e346e0348d8b16431ca44ee492b902e23b440c87dd04fa193c7de8468854f0a9c0348f4907d601a44958729152a3aa44de4aad9386) (ReplayFast.packedGroup 6 0xa9e2bc84f10bcd0a8e0be82a706fd01de29f8101193213840f883c1068a09041198b13106220cc41a87d10ffe22445ee815b071a0a8c2b785790ea21a2423e86f3026201da28cc3eb091b1ca44de447d9b5a34c45c783370ba2365a21acd93087234c42de8c9c814307c429f810107822b34569883f072607cc2bc88f311e21e7c4488bdd0142056a1c6c4971746147a0f9cc9907262d6438e8b9d0af21d6c0d7c5bd1b5906762d585971eb101de3c68f7e80e70ddc3a3801107da0fac1eb893b127e353c14881df00e6100c6a188b118ba3b0400b407386ee00441f6893b07d624fc1eb8d4f03be01dc13989571d52256c039839118b62bfc3a8847d091a1a24357819d03223d6449c856103ae090c1248239045e24fc47a8949129e07cc2bc838d065a0d2419b82fd057e06bc47588f111220e3c2de8da312990e3e6c78b2b1b5a18043de41af866e0d2419688f51292253c6c889590cce34c40d7821d019e0af21c6c1d7087220b44178b1515a629ac2908461129907ce0f98d9308720d241c688eb11e22b4c4488b1f092e2b621c6c56114d6147c437888d0bce125c07941f3905a20bc58a8ad314d6147a0efc5ab1f2d01de1f6893b07d624fc1eb8d4f04e6255c754895b1c3210d457f894d0ea214f427986530d120e3a039c07300220fb449d83eb127e0ddc1eb8d4f04e6255c754895b0e8e0a4447a8949129e01dc0eb81df03e610dc246856f0b56165c57f89d3127a22c432a8025071a14f42eb85df131a232c479867b0df112363a886c30d5e3d640be81a908df0bd41ea438d886e07cc0ef88f5129220fc44588c111d611bc3bc8b8f1b5a367a03bc01106ee24e403b407380220fb449d83eb127e0ddc1eb8d4f04e6255c754895b11ea25244a780ed071a041c23e8aff127a195424681df03e601cc29e85190bae263445088f30c4219ee3498b8e891b00441f6893b07d624fc1eb8d4f04e6255c754895b01da11f457f893d0caa0d1407a8107071a23d44a4894f00ee10e428c882d105e2c5444c89ed0c4218742dd8693031909ce3a3829101123af42d5859713a622c2039c43703e6077c0eb874707da24ec1f5893f052223d44a4894f01da041c07a847d19b615bc2d58aff1eb2274c49e867911623af404a8957034619540b782731112223c40285670ffe176452a807284e7195447a8949129e11bc03987430b761de428487bb11e101ce595885d00e61e3447982730fea36ca237c67b09e21a4c37c8205118501ce32a8dad10a221745ad87a30f1a12343f7807319d901de00883eb127e0f5c6a78ea912b623d44a4894f0e56250c1bc846f180e201c407879715be2c543cd889110620e9c64c8d9308720d141a48c9d00ee16f45a2c5791a6111be1f5893f07da24ec47a8949129e03b423e856f15fe11bc49e447d8ea21b0c3578f5902fa336c0d5809305ea08740e383d288df03d4083834508de11f427c8b01912a179a41fcacd1d9111be1a28439105a20bc4188835162a2b4c3f788910ef2125c2f38be709e236b43ad871b0e82147442888570f4620fc0398b0108dd0dde1bb8f46953f00a4080824300d601c41198cbc908b00a40808edf0a4a179c5d1848f018208cc36d47a1820232640f883c11dbe125c38d8bae8dab19f40ad42858e822b7c58a83a70eb61b5414246d78e82102436b875b11e620dc40e8c2b08710dde1bb856f07d63fea153c7c70fa22c54418888d054d0dfe124853f020207c41e0815b06fe20b458a8a6b16890dfe0f8853f078204040ad8bdd049208e421c8d9306fe23c44488da30db601d409887a086ff092429f8a6b193a2d144444377802225745458aa103e20f5c50c853f078224dc49a8a4f07120fb41f58983138e2114554837f045e2e6c5b7886b10ea21bc56f8b15106e22343bc8a9f16e62814204807706ed2a7e04985c7153d2dbe124823900222574550853f020224d45278a7b19323b74292878508ce215c33c8a9f9e823c021bfc3ed13060fac4e38845155200444ae8aa1151614fc08081f1078224d45278a7b16de21ac43a886f162a20dc408879f111a1de4603839317ba056c24b85e70e3a0dfc0608a9f02761f0c6428baf84fe1d6a5b7c10117aa29921bec15b1b1210e2050c0a106f920ee5c9822306122be23e0c22315f10df6391837d06fe2f3401587810efe1f0441d846f091e321c2f24b459d2e2f3403a86130f460d9c3a0885081431c8c1be837f1d2e2f3423587810f461f0403a80a1027501de24b8cdf00ed2bfe3a382910b56165c4e98f5911621abc1698c40953f00441f5895d1516271c4228e2c89831d0c2dd875c88a7114c2278a37179a252225ec4bd09821882422c74707ae28641488e171d7a16ac2cb89d3115d1f16027891f1e2a23d23bcc7430b763ea43ae467b88ce12d44a881f10bcd13d608d826b0739139e13e8eaa875f0ebc5de447d876620dc40e8439119e077c0f98dd288ef11f455041c9802a11da008c011039211f63948a8e877f1d3c1df8ee91f6911de3368bae877f1d1c54f8e531d7507260088aa080d32af451640118022288c3948a2d0023004459a81c90e5227740e480691a3507264f380110ef201a60088069077e07242aa872913ba047c31a41c9802201a423b847d152e047c298859309ea07242738fd51fa5139e00c8cb88393072427346358732))) (q (q (ReplayFast.packedGroup 6 0x7b40ed881b0f9e055c039856f0ea21abc79a817d08de0032039c0290202147c292871b0a121d6c3698dad153e117436d400b82022b346038ad312f6077c4938a3f0e8e04bc099800b0ade1d4404486af15363cd411c856102fa29ac665858b04921e3443f400b95a604dc28f800b0e3602543ae88b50b72274c7b985971c0d00362cb8ed480172b4c41f851f045e1c6c2e3875d1e6a16e415c4005800a102c204837700e607c429f81010782004400588f311d623c4477879f15a622443ff87c502b6114c03b80a1001a017a050c1f10a7e0f0408088f30f3e056c5ee88f1112223ac56985df107d01de20483d71a9e0fb41f5843100ed017e2b7857d1b721d3a005c00508120ddc1f683eb001600347d78962801b1cac42a8a028017001421883eb07da1034204837700e607c41eb8d4f0a7e04041e08011001a1f2444588c10f8a2f740ad8ccf00be32143e1800b00ef028403b400b801604ea050c4031a8614fc0f8805f199e335c205840d0812304c09b872b1152009475e80a11d6d017e27c8de100be179a050c78f0142131464a8a508143194c32a86da801b00141f583ed08120ddc00680778e56259a02fc56f0eae1bd43a8400d800a10241bb800d0e562422006c37700e60f5c6a780050806350c008853f15a6114c2048101078200340528c13026e077c39588a9004a025402f822f0b8e3b044fb405f95a63264566883f072615bc2bc871d0e42235c3a883cf10ae1a2415f86cd0f7900361eb8d4f0806350c29f810115a63264205840d08120f046098137001a1cac45480251d7a3adc11c89f515a6102c206853f190a1ebc3fb8ce905921e141c785791db900365698c99159a20fc1c9856f0af21c7439087511b5a0f3c65d8689057e1ef4595400586ee01cc0f8853f02020f041f683eb000a23e44b9896d12c63aa44c0800d11e623ac477883710221e7c40e87dd1b2610e45ee815b068a0d24050822f071600a402f822512cd017e21c834512c2056c02e832d0e5e0df415e897f04e219b43678e2112f900360f889631d5226044b6897311f214fc1e0800d105e222c21c8cd7069210d2006c1f112c63aa44c0896d12e623e429f810107822b345698c99001a259c1bc8b2f0266301c03b80a3069213e421c882d106220d456f87d111220e9c0ad80830bce088c02f85790f0a1e0442b87e5050901de080853f03e22cbc09a813306f232641e08077062e20b44188adf0fa20e9c0ad822300521e143c68af90efe1b5c3f1885711f60a6c125400d930207c429f8101078200341a4843910621f440ad806d12e1003629f810115a632644c0896d12e623e40f883c10e5e25fc36784690ebe1c6c3a089710b7a332c59584f30c9a0cdc52b400587d60ddc03981f107ae353c29f8101078214647548005149629dc0f989d7001a23cc41b88110f3e207421c8bdd02b619f43958a0306f20e9c41d8c06801b07c429f810107820dfc006882f0f921b52006c37f014607c41eb8d4f07d614640f989d71d5229dc52589310a7e04041e08ad3001a32641c58243047209243958a03165e04cc3c2878d0f021f941c6882d050a0a8a1c6c0a303e214fc33e815b0f8e1f44142888d11f62f121bfc1f10a323aa453b893107d614fc08083c106fe20bc40a87c908722f740ad872b14060de409a83a706120a841a6c80106990dfe0f883d71a9e0fac28c81f313ae3aa453b8a4b126214fc08083c115a6003464c838b047209243958a03165e04cc57c87850f1a1b5c151c85711f60a6e233852483e7077c4e88bed01110036566883f072615bc5ce87510b72369453c400586ee01cc0f883d71a9e14640ef853f02020f0400887bb001a001447988eb11e223bc41b88110f3e207456988911b2610e45ee815b08a6333c1a280bf01420e2c01481f3044b1f041d341f383e214fc1e0810102b6333c64c8bdd001a08942b7857901121d444ff86af13ee05f43bc40a182020f0460380a0800b01cc080853f03e21eec006837707ae353c28c81df078200442708005069213e421c882f106220cc41a8acd15a61f443ff889108a632645ee815b0106179c036805f0ade15e43a886891b2e1be436786cd10ae216c46b865b072608e430a86bb0f09001627081010a7e07c4006800503e500360278b2f121100160f8853f02020f0422880050016003422789ef19820de4597813510d621d44388adf106e20443cf87bf074e364c21c8c0702b609c414d86db122a0cb4117805d056e13cc322849483e713840f8853f0782175c27083eb03e214fc08083c1159a2b4c0f9838b00ee0a8c5978133026a0c5c4168831106a2b7c3e88891074e056c11180290f021e3457c87a30dae01d447d8d72862f14fc0808c9909c207c41e08d93168a1e82151c0770a7e040464c84e103e20f041518831106620d43e8889117ba056c112856f0af202243a889ff0d121abc23e89f70b7a0dfa112c0290a7e04041c685df044a088c19b86d3062d0a8e03b853f0202326427081f10782364c3d0856f0af202243a88d3113fe1abc2de82a313ed0dfe0be837e8f4307c41e08d9309c214fc08087a10a3e149444a871b00661e7c3ad875d02b61b342de8c110db501de2708345048201dc5898ae114791eee39583768ef30dfc33dc5b91b49177e0f8853f199e125c42245d7905e222c66b8435886a) (ReplayFast.packedGroup 6 0x1f6c07b808d031d072e07d807103961b943e68aa90f3237ac7f782ae82b31e3c432834d00e213f2045c30706ee022c4c18159078a269c5b283f1138d0566045898307e205620d7c48f035e10da0acc08b130615f418380fb14f607c429f815915660dfc47988eb11e220dc3cf8ad3112210e46c9815b0a4a125c5e28d73068a31e21bfc1591566271c04589830afa0c1c07d8935149e07c429f837706fe20bc418883515a61f444488c0d02b6335c24b85e7054e1d6c0608dac86ff07c421c83450715056604589830afa0c1c07d893514f607c429f86e702b223cc47588f1106e1e7c56988910872056c29284970bce2f1401584b7091e13f4111886106661e720acc6e70116260c2be830701f624d45278a7b03e214fc1bf882f106220d456987d1112214940ad8cd7092e179c06084b702b10dfe373808b130615f418380fb126a29ec0f8853f06ee10e41bf889511161e7c569815b0cfa303459d875b0b7a0c34648834c86ff260c0f8857d0a7e179c1bf84ed14c90dfe29f81f10afa179c2758bc5092e2c5c66b8439138e1ae43738935149e29ec21b837f07172d944d3437f865a24d45278a7b06661b946c7837f15510566247843681170ddc18381590efa29ec527893515660e2c4e3808b078a0e362508f6d134d022e19f818903e210e404582c18ade1d3a045c53f03e220d444882a719ae20bc56987fb105a2c5419f84970bce13e469881af0e361d0476e874d0a3e217434480ff0f561e3404582c105d50e2e3a78ea11e8105661bb815909423db20acc159134d09fe24b827f07161d6a0acc15914c90e2e3a287410e861004413885c82b30c1c0f883c50716225441b843906860ccc19c8889162a13843cf888b031214fc1bb8005002201c40e5855f02b203b40978fdd077e2aa41c6865718a10e2e1838377071620b44188837162a1f4421a8a6488a712d425c8204886f13f4431886110a21e743a08cfa886b07c429f83c5002201c40e5855f02b204bc1df85e30eba15bc289851b0e323e9455486571cd10efe49b85b911ba2a5a1c5c30703e20f141bb800508720ce41c5838f8ade3fea1c6c747071a1d743a28400871b01c41e289350a7e209441387b3071a1d74479879f19f2324a1c6c56f0e823c044d988fa871707c41e2843906860ccc19c853f199e24d40c48747092e178c2f387b3104a1004532874503e20f1449a843906860ccc3ca87c309d614fc03884ed07160e34479879f103a056c0ac80ff01e204ec52788c4871b293c3a2875b0d9213b4038893506860ccc2758339065a14fc732894b138e1ae43888645155211846288fd6871707c41e2843906860cb4358837f078a07c429f88f30f3e056c0768fdc86ff24d43ad86c90e2219745278e65155d0df633686bf0c5d0dde0028b21000a279a18bc72b12b90c1e0088e33060d0c464a68b071a8d0c1e008895c859314fc0808c991dba2a92151c1010a7e15ec41f888b03de232440442858f1e02144328f30806b019401a424b862218ea112c6bd0ea1088e29f85250bce056c06084b7091e13f403a87a710c9001611180051579029e33680a68447001451641af8eb606bc3ae41f391ae14341b340dd87ea25ea052c135165d02862858366800b0ddc68d83770e8e00140508e5115123ac405240a1800a0284052c3ed12ed028e0518c88814300141bb80a108121fe2050c0051442001452c8377000a00444a883891c8202843dd89f9150602940f98349066e07c45348a37123e150c06e8a8504962cbc111823904922be2111c543165e04cc6038225100e203c58a87cf1c3e088a125c6530a860d2419b81f1072203f40778225044623ac47888991122326c6d18be7097a0212111c65309e6088c3ae875b1c7216ec2de86cd0dd61e04428894b0c06117c64142238ca613cc38c82230dd61d54741861a84471d0438c875f1952088a112c65309e61b3c2ff82230d121a4c34587511b2202142b788f11122340a111ce5b0de107ce54181f1087220cc41a87ff112229640f8854309e62f9c06e856f150a1d443298bba814b27e41bc895103e20e24720899b068a2c4c6ad8831150e1fbc6ef8a8514262962051c64f1e7502860028dc680ef2f4c52e400b8e963e4c66c4005800a0ddc005892a80e71d1c72983be801700141bb800b0067102439589fc804b1e3c44384fa80170044002895506ee0fb41f583d7137e353c005882f102a23ac781897b03be0f0439589fd06f23504099813500e6075c0f680250b2e05f4006846f0ea1009609b8929147e29c479a89d3006612b44cf8025147901ce1bc86e702020f044938a3f14e2364c21c8f13069200cc2b0859702fa29ac698808919962dec48788751022301a019c13712523cd44e9803304b612b2005c00500222554781800a806704dc4948f3513a6171c04a84ac80531abc16982fe80172b4c5668377000a0fac4df83ed12f60f5c6a781df0022255408083c1125228fc53887bb13fa0de4603800b11e623bc41b879f103a1ffc6a083a7151e04cc09a82230052075c0f68437006615bc3a880890d5e2a6c79a8249001a369448580930b8a0c1a019c927147e29c428f85250a1200cc51e877f12161f8c369824b19d2185437940299b2610e40ad834900522be2005c3c102022b346038ad312f6077c4938a3f14e2002c5978d4103ae)) (q (ReplayFast.packedGroup 6 0x100c20484071a9e0fc41e783d1072e039c3958d1704520e5201ac3f11d0a14fc1cb80ed006a02e402f80a3009502e65a8839500861ca47218978809707c419c8439106201943e8856f1c1a35643a74035872e03b401a839f03e214fc19f8439105e20c441987fb0fa21ffc0ad805d01aa012c051806d017215bc05d87510d122e841758645057e0f540e6842b064a0c6c15d899481ab07c429f80ed10621f440aa8135106a22441538cd7105a2c54270882f15a609ac032856f0ea21a24660847c806b0354395803481ab03543958e5481ab1cac4c58b7713e5019641a889103e214fc07982ae80bf26944b087611fd100d6501885512cd00b60458377002200b42018409080e353c1e8803503120e5c073872b025626b41328394806b0f441cb80e70e5626b43ea8d16805b022c183853f06ee001401a802d00ca0e5c07680a3031e2d442b7874f00be1d84060c10f0395028e0f8808306861f4472240658afa07c429f8349087220c43e88aeb02b6020c0368199132900b6002830706ee022c01a85710af215f42b7853f01820194051820502e61d141e381f10e8e0044016821b032203dc4168831162a1f4466a827f01aa08740588c8f06e21d840a740f7831e1d140f88439065a1cac07b826b04fe23cc3cf881d02b60a843bb427f8eba16e413f87510ada29e213fc75b0d921d744d989c51cca1d842f889c2840b0e5c1bb40a38e8a14fc051882d105e20c458a8ad30fa2138420a875b08261b3452140a383e210e41a280a283f325b40878121063d028e0b98cae80cb15bc6a7874f0ec21d44051805f138a019409b839b1a1a072e0908022814715bc6a787510d1215f40f8853f0e56072c21c882d10622c543e88cd502aa0e5c0ac84e10ae215e40f88b77014604d4518847c814713840f889ef014624ba0e5cd4f0afa0e5c1a2815982b204ee4b08987026e043c090885e81832bac1bb406580be27141798acf14f100d60f8853f006a2bac032867d03962f12032c831106a1f4444888c902b5012e1a484f917d210e201ac0351a9e0f6c032890111f20e5c5b684a10242012a032c0351a9e07c406084390a7e1d1459d85bd0b76137c5758065111222544458adf162a1e7c569875b02b60554292830d0056113c3ca87a50f8604ec102834d118a07e2102c44f00560d146d6845d00e904ee1cf8edd0275019601a8d4f07b605cc0324199872e25c472e8b9482e70e5c0accb51072a2d94021882a80cb14fc0f885e7006a2bac6a780c108721d1459d85bd09be1d1c395815900ca262c1a6830d06121d6c584877680cb07c4060853f0e8a2cec2de84df03e210e419987b30fae0f6c2dd853f040a0e0465b813302e60664032815b0f8e2b7c40f8b15199105661ed81f1087214fc3a28b3b0b76137c1a282a71316264413f8cb711e623ac099879f15a605640ad802b0a4906660c782c703e210e4102832d07b616f42dd84df06663e543d987af0fae05cc0cc42c793663aa4525419990860e042de84df0e8a06646e98785102a206440b88210fba23b418783c91cca181c15f84ed090218f432589d717d61b641bf82ff138905662f384390e8a2cec2de85bb09be0cdc1a282a70dda1bbc3c78915132209fc42e860911d60b1c3de40c18a7e1d1459d85bd106a224457582ae806b07c429f80c115d603cc0ac8035018a02fc4f841cb92d2056a0acc90116ca3aa447e8345126103ce2de84971676222c5698c0c806b030457583c70e5600d45b2848c806b07c429f8205006a222444a888b15be2c543cf8ad309c2056c2928c0d089e072a01ac1f10a7e333c66b85e7006a261c4c88ea9134a0cdc6b980f311e623ac3cf8ad302b631e42924035840a07c429f874706660d141c587b30f5e20942008159093e12dc25a84bb10d621d401a8adf011905663c788650a7e056427e815b0dca1f344eb8beb0f3231c45db8aac839700ac59d875b0b760c340e587950f5e11743d2808d00e90e2e29f874706660d143c787b30f5e2194412840106fe275c37284fd093e12dc25a84bb10d621d401a8adf03310dfe36c826713890abe29f85e719ae20b44178831162a2b4c3e881ae84d7013c02680511d5d08164c581f9868a03da060c1f10a7e10e4416882f106220d458a8ad30fa2224424b85e703f20304575815a83f314fc2f38cd715d606ba0e5c4e10f5e34c40cc41af8a7e3354270815b0a4a303425b844f035d066607b808d031f261c75489a481ef229c4d6408d9a5e28f2045c377060e022c2018407011a0f1450c89a701ee0f42046c08b080e100c046856f0afa28644c1816f87a23afc3a8817d0a2902ee1e78751057e2d8a046c08d060e24d4045840b081a101c204840306ee281450c83d101ee269c19c80bb016e07e41e789371d7e109c0be877d016a37a416c80c681ef0e5c0738f6c81770f3c15f83d102de293c53d81f10a7e0fc44c18ebf1a8605f43be8de91c1e031c3a8867905b6066405d88af073609ac55480f708ce1a7c2f38205111903de22984bb09721ff205dc0851656363c2f185090f72222a046c38f060e07c449a808b0816103420384030a7e0ddc53d8a19138e31741e88f0102de15ac7a085af130612cc77480fb0efa1b9c5b289a701ee023467287c90fa21f6444680ba811b1e3c3ce88650f5213f40468b0081ef10c40e5408d8f3e) (ReplayFast.packedGroup 6 0x1d8c01a854100e20d1424d84610e9e1d342b7868902a60b2c1178245046a13dc1cd80ed0442149413c887510e21e7c56a8157055e2be2051c5410f261d3c4c0856f01f6028c68e40f781ee1cac4ff40f781ee042213fc6c313ed04263b187931f42042207bc729072e0e54076822f01ee2a52018c0310002001c3b1850f04fe19a43588d7c84ff001c49780010ec61d1c01a8cf104fe297c792829d86722c1c51c427f800200d4328828708c209fc5c8848c850f1ca4548427f8bfe0ce411f8e4f177108963b183ed07d63c6a018c001000e00c40edc7630f5a2d1c3a6874f1dd21aac2c7897507e21162032c625072900c6000800700621c9c032410993561d343a78ee90d5e163c4ec40658ce62d0a018c0010ec61d343a78ee90f5a163c49d8f5907e21abc49f4007800e28ca00cc4a90e19001e1f78cb10e4e00c4003872913ba19a439483f315de26f2003c0190e562c840038729152200d44d18a5b08c201c42a08a9314da27ec4918a3b0bfe3a4c42988a11cd212745f08f8d0c3a142428584b91b990066018801900021ca40a8895280331c9c0188001003225041f989ab120e0fd44e68965026e0824084829d0b22168403289d9110a0b4c04a88bb034605dc1aa40198e5600041f983dd07ea353c00c89a303b607b66c5827e83b700d44ac88f51292253c4a1894d127e24ec2ff8461026e33441cd822f0c3a225c1c188a082a3155c3b640f78caa15042308d55144a1fb2046cc8d08721b4c0ed81ed011a3fcc2bb8748803325f44e081371cde0e6c132801910cd02a61a2865510661ffc37c882f113229cc28888310fde1cf464686d3011a1d242bb8cf50d9a00d400085cd01ee217442888570fd2218c1128ceb08f1023632a8345006a00042e688e511be238441b87f510de226c3ff843914e61be40ed81ed02a20ab402880a90fce0a1c04682af889e115430c42258caa20b44178adf11321444539878502660e141d4408d91b2239456f88370fea10e467781db03da02343d740f78e7a0d1432a8c8d0da61b3401a854100e211840a982cb046a13bc27b82250e9215dc42b8b2b0f0a076c07b422591ca237c41b884d087212640ed894a82a73acc6aa4151809a054c0a884b704490a7609b81ad034e02540bd888484ff3c5c4b2426b82f601940d340318e4e00c20f5c0710559006600c81ea844b01ac0388bf4840b18643a4829d0a2e146c0ad41eb82f6019471481a701262aea032c5910b42274a018c72b006226a455a8ab1043e281a018c0650e5600c4777842f040a10bc10f8ef7139500c613583f513020fcc4e281eb094200c41ca8225072d09ae13f83f504d509fe1a2821f0c9e0fcc4d6827f16aa27fa13fc6910986037a032c065161909ae1ca839710ee094c1f989c2844b010c01140dd8c9e037210ec5a10359081651489e280af1c5438b86a7090900d602b80350409086e55981cb8ece072a102c3bb192500d602b842f0069072e3a7858f1c1e1d3202bcdef039604ec02b89cf1572281202bcdef039604ec02b872913ba0ecc4fd41af835e1a5439a88c083f32d944de41cb9bde10bc7fa87291fed071603d816c835f0cfc6bb4199955e1914324864d15522acc3b386b1033230e403f84a909fe0c720ccc66b0d6218aa0c7cf4f130504260848f9882e7099412988ae82e319444d3415f88a2115431c41598c6e182c339413b9c662572098c76d13c9037611f869501bd00b61308fe2800300045508001085e143c00289df098610bc2878001005a2a8c0f5842f0002143c0168aa307e60372075c17b038a03aa06ec42f0002143c0168aa301ba26fc09b800513be062467b839681ef03c409880b8814731f43e44001885e143c002800113ce0004217850f000a2c82020c04100fd022e33f898280e7271c0af89828003130c217850f005a00045198072800310bc2878073000a2c84008814f000210bc2878073000a2c841e2806587e60fd41cb815912190006217850f00e60004004c72b000f102463f4001885e143c0b883f50af61cf4217850f00e6001459081f10a7e0fcc59d83dd09be16f450c8397072a03b40218d19031e0664003813b01460004032889516261e7c1998345142e03da003cb6516a220aa000c53f0af607c42f383f507e61cf41cb8199008603b459d85bb0b7a137c051817316260ccc1a2808b0002001c004890111f2094c250844c833326cc12981f8831f25f44e081371cb105ce41887d1105e2b4c4168b1503e214fc05181ae82e30044016895f000a01cc590814f87ea24ec1f9890d072e053c49f415f826e19fa0a7c13719a103de2bd873d0a7e1ebc3e9808b1112222c5698ae91dba1d240b8869b0d1e159c595408b8f1e21942bd873d19ae179c0458b2b09fa1a3c079c46102be1d22045c69b08a630c203bc72f0e622a4a039c005005a01cc1f98ab680e701cc1fa8ab680e7260c4f38033138e04dc4994033921a2ada016c30706ee00b40458073006601dc1e280f3133d01de03b80f387e22d944df407780ee0fc44df4077933e03ec0f180771d523c4a06acc5f09aa316419182de80ef10e441887d100ed01ce016837712f6397c016808b0e56267c4fe897b00e6087c3938a9c817716ac11240b9978210e2045caa1005b0c1c04580350059012e6b78994806b1cac736402d81160c1c1bb802d006a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48c0d640b987de1ca405c4087962a2b7c3a280870b7d02e654c83dd143206bc0088729017107f60228e46817327741fa83f3029607f421789bd12f204dc57b812501723e720fec3f50aa22c9c4bc41e383e22a3a08ec543151d03ae086811c806323cc40e88ce802300c407589e703c607f44ae842f0022154c6ea4205808e115a0fec0eb156e00c409841e381d6078c55b80eb0062279c4ae8a8b001a2acc21780110ece0fac1f689c713061ae450041e3806203ac098c3ef13cd03ae018842f01d606bc0f181310cda00445a18d390e5210bc70a4131806203ac0f18131085e0044112803101d606bc0f18131085e004469c8e12826312fc217801113120664098821f13961cc44ee41e383c600c407581af164210bc008819903da10bc00881fd0a1e04642ce8d3c83fb0fb44c241ed8ec629820f1c03107de2c820d7c0071d8d06662ab801081d700c44a08ef112be06640188ef112be03ac4a0800712a20fac1f6893f052a24ea0ccc3d707d60fb44a2893f04e624ea0a8c111024622c2075c0071bae254205cc0eb012f169c2ca89d2806304ec1c480310172025a084c07906e902e609d8b35071200c409d80b9021229fc4cd4109885e27e400883b902122a343b18727150e087c5448151150a0a745c889ba82130e241f983f503d902e61c48031062e1cac04bcb351515023602980510c7900c60038031156e001c000800d0435009634d8618801b00940068e76804b00940cc400d8172009404680970296143c2178001000e279c4c181af1e0e168c49b81370212078c4578095001a0d7c1a880b503fa05dc0d441e3926e05ec6a183d506420b4c0fe842b035209ac0e980991c0e031a006c93704b6025401482fd060a0b3436181fd001a031a084c5a3126e2dcc084820d01260d7c0d481ad02f60f2c0968043122106be04680010172001c4c185a3012e00944f389a707d6271c0448e2c82133b046a1893716e604dc0848c5d06be22bc79f88828333001c4f340b9804a001c7e440a9878a0f044c4402585f61cb40038205004a019e1c68982804b025c6f78007140a08146df809701f6078c55786cf000210241dd89a714f6293c49a808d0a1e02e41a48337067e271c01288f311d623bc3cf881d15a61f74054815b026a04cc3d7878f108e019c36d848100562fe429281af1551019e5578a4f126a06640338881158d009636780010b9a102404b84690ebe1c743a18333026a0092199c3bb102602a205cc09701f6078c36780010b9a10241dd80b9087204d4416882f162a2b4c234875f0e361d043a18cbf19962ca217dc007152d08166f78007140a087c0edcaaf0e5a2a5a0dcc0c718ba271a046c6e70119028e348854114fa16140514097812e076c373808d000e00044ae89830412168c50c8abf07ae279c08b81ad16e2054c68682fb0ea1025e0ed820500021b9c0468007012d06c60d887df0e3a0ea204bc42f12ba260c10485a3012e1c04623813702a73d440a940978b46082475c811703720f3c3a88cdb0736042404b82291c7906e608b8751035a0e6c0d3803f05f605dc7c384d6836f2c5456f81b9036e2e741d442ed934e2dac4ae4205840a076c09d80071432260c6c58f7a840b1b9c1024263894e0bb206ec33d01b9072613181c886471da46ae428599be0a1218ec4e11a610bb605582ec8587195c16140df8c8e037a187c64d16a50c2620b8a0c831b11540c64307839e3e22175c6471ae10b7e5928eb085b30ee427342c78c96124a15fc4d31e410a463288dba84db08446ce421d89a23e42102c1db011a001c000813b0e8e260c2d18d8b13ce3c1c49b829116e63d4461641db800e076c09d41f98e3e148a0edc3ed07e2271c80089e6835f15bc044409785aa0b647a888af012e031a046c007011a2ada054c1e301f60552046c3ef121a0fcc00389c713ce0fd4054808c829f11a42ff8dc8821304dc49b8ec1079e350c16682d3115e07f40638095043902a603987b0811b001c55b83ef000e2adc0038ab3000e269c0188109029e0d1439e8007006a293c49a8a7b15523c9c32a81af015202320d7caaf08121cbc5024153835a02544574109800e042455b814f800e0fd41f983dd13ce271c50c807317e10426084814f000e2ada0a7c007156618dc77e80071552001c4d386910bfe1b3c39e8035068a376437980df086622fc46588c115c61e7c44c8ae9040a31a2084c007156e00c600389e707ea0fcc0a783971b162d2c1ca811b10d2258a003c0070002089408440078e5200c40038bf313b900c6143800102120894018892e8173078c07d80b880630424018872913ba000400387290ec60e543a6874f1dd23f0c353858f003d00c63948a5b000e2a544ee86cf006207e2084ca3307de1ca44ee800707e607e2051c54108c2194c700861901e203fc0c640318c9a06ba003ccb10002001c1128001000e076c018814b0002001c3b1850f0146054c08489d48443007c00b8f2882a70004003876302a6278423086570a821e4c4b280fb1a3a1f2456988990a4a2da4700415382961d8c28781098f262e443a7874d1dd2163c353801f002e0084136812b0735028e0518eec81ef26dc5798fe681473bcc0188007000203dc0848001000e1d8c05187930e9e1d34774897d0b1e0fc47a986af1381028e00080070ec611840518001000e) (ReplayFast.packedGroup 6 0x1fb2244c73b09f624ba206c63709110b1631b82c480af18dc02b400b801610320e4c6370391145e735840c8a2b301420640198c6e0062289cc7108191446632840c8a1b1984206428d851a1032145c28b081913fe36f840c89fb1b74206428f851e103227dc6370ce513be32f840c89db190420644e78e5a1032270c6650819137e333840c89af18dc33a40598c6e016214bc637052d1316321840c897f18dc37144858c6e121225dc6370ce112e6331840c896f18dc33b44b58c6e1cca259c6cf061d12c6230853d0af629f4782851c893f24dc3948924893701c4630449981fa351224bc769169d124e0008892891f0fb4222836916bd1226194848488fb0a4c0308f62879f10741e7434789f20d1c37c427391c6227c13944798f363032238cbfb12d235fa22fc79508be2caa237c17d1dcd117e15c8c9a88b30ae442b419183220d12229c44b088a0d8c5af435b889a082c6f28b5f06b51136222844b06de2d7a04bc097034d10e603c8e62886f152429844358aaa1cea219c73f0ae61d22218c699136900e601c80da88571d1459841d9826a07640aa4047808e189c1ba40a9872e0e542108bb10152231a1adc35b0885109e2be8bfc881b24bc557440b889611142128b568813226c1f8420d812a0832203c8e708ea2ed400b440180ba12721fac11903590fce3b4874c87e31a44329861887df093c57b4147916e051c09b8f43026e06b40d3809502f6224a1f6c44b088608445af43d987b2159401d8ec687b7386c70e403b8ede1554394872b0e7619a401d811f13f61ca43938a930ede1554394873b0cd20f6c395803b01da2a444ee83ed1d5226741c5897107ee26da1f6c3ed14ce26a41c589e887db27741fd896112e20e2e1da838a80770dd4299801300750f6e08c82071e89059e08f816687b310bc1ec83db07bb1ca471143db8aaa1ca439d866f15290f662178e2f151219bc7ad8a8087af044c31a43c18782314c79c43c193d20fa44b243bf8962008400b801f08ae14ba13dc6d104f618fa1ddc06f07730d1c15643b38e8a1a821d6c23b05510ea64c981ea873717fc23086571c9e2eda1c7c0ff146907ae32881ea871b17fc3258e7119010e2e604880d15aa1e6432b82430bfe28545db84890c39039e07383d08707049c659437f838e3c721becbff0e9100ee01d816886ef0d1c19a8b2a86ab04dc49f434d8e9e164c7b840f38d3a03ca1a4c2d3079a0c021a2cde5059a2922002c76300090d0e16d83ce84af1c8473c42298086044c092889312d6094c114825706920d544d842578086044c449825304ae08a44d883430dce04941a28a09069a28bc3a8818506e3129c25786c4868b04944b580430226224c12983e513610d0e0898125068a0d0a1aac3e514110d0e1a68a2f06861d3a1a6c3fd12d50d161a28a090693234c0c2434587ca25aa1a1ce4d14590cfe5718adf0d9e193c13e8af486731d643af830b1b1d05a67528168837b06f4468433783663c7a199c74d0e9e164c53c43178d5a18b2189c25d1e790bee36188bc85bf3aec79642c588a2113c5188e9f148d097e250839517ee097a15cc2491be1053e2bc85710a36053a14eca7918d61a9c4e2429b9b6e186a139c7490e3239e207bc9b70d8603da135c06713cd087e1238bde843715e414d41f198c629d43538aa683db2ef469b82c483bf311479b41978366065a0e5cf5f138d05be1dd821b1409053e0c6861c82530a2411640b986261d6a053c011031a18746e686188083134402040359af618b2019c137135900462bb8cfc801b0e9c1d4828305022be2004cb0302e60e52003c647029d0006003800913ce39dc01980010a1e001c00489e7014e1d1c008814b085e0eb42cd854516461d442978045099e38445d685c111d20ae40944009800e002405c80008013001c000800916063f7c1ca40098002001c554800917ee260a004c42f002200cc003800d00022a840f88035134e2994038850f0cae00244e38c1d1e02164c69985a905a62c0c0c240098e8e10bc00483d907e2100c50c89831ada05ba000c007001a0004545400d8066029c00389370022052c0e58ab3001a2a2c2cd85450a5e077c4738f2f0e62170460b8b0f11b9077e00380a70066072c559800d151615142cd852f1c22133c3a841af8172269a053c007152d002619c823f15b5001e394821f035e001c019800913ba3e8c1be825d011211c405382728013087c0d78009006607b40ef8d3b1431077e28781df0ec20b7c7e041df8e4e2a4452d8a950ca62a3c4ee8a9309e60fac36783ed137a25e40ef85a90ea21a2435789af0cf63cda0f6c1af03da00ca10fc729000e04740d741e3824e21e208ec39516063f0a054c68507a9001e3948033000e1b64395872713f6087c54a4007801200cc008800704d602a43b0811d0ec21d343a786a707da352a08ecee90e9a1d3c353859313b102a6003826b1aae047452d8a95133a3c3405489dd03c601c41a284391b3620c2135c00704d61d8414acee90e9a1d3c35382738b263cda135ca5b000e355c395821b151e2a54786899d03e201c41a28d6315a22b6a10fc99d043e2a4a0f6c55103d904c60938113115d02e65818f6c806702e401980b9156e04c405c8ab707e60fd40398396823b047452d42258c9a193c4ca421b885e39b2003c007150102e605c8a32841b)) (q (ReplayFast.packedGroup 6 0x1a0c20647bb901e20343cd8ad51c011ee635e86ab003d10960008a22828310940a047b7842a154c0b643bf895a12ac25285b3077d084e3508ab28403084c10080b48f4f074c2e545e3838a147a1aaceb50e21030e06187770bc505464a2893b06aa054238ec36b088117ee1ab86348187178c06185e0881717ec5a741f78cf6102c3d382030c4e110a0abc15503ee055a2dac3bd047e3f1c5f1849a8a27090407e8c0689db0d74336825d05fe0ad402c851283f319fc3c4417f875a05fc05a4103820611ac0fc8f8c819f0d8c74440cb88a60d740e18c230a3e032c06782fd05660af402c84ec8ad716c410182170b8e147c05a82cd18be0f4c2b585b4832b06541a244798a7e15ec0808c970e3a3ab460641b3878614fc2bd810104861a440d98479192d09161228c6c877301ac1dc47b38d42347a1acc28d06b117ce2dc84eb0be502be2ef8e3f015e15823d8c58f0b3e118a3d7c0b700191eb60318b1b18dd1eae20187a484bf097c73047a98886111405786268f4f162c10b840a8f4b110c22282030c4d16be36284af0b5d1e8e5f786328f43112c3cec30505fe032c190c1c706411e565888b4b10f51e4e101821701691e3e13e8071093607ac4b7823d065e0cec380478d86f22ce427446e387861b8c1d043a784fa0e041de849b166e0e9a190c32101691e262298443042e147a3c1c0c9056501d641c807485a30b4435782fe84ff1abc13f41f7817a07da3bfc3bd1a1d19d60008a2c88b319d422c42318cea08c20f0c67503c106ee33a81ba810319d4040445f8cea117a3bec67519590dde33a8376867319d419c414f8cea053a053c675014d1de633a880a801b19d400640a38cea028a164c6750591063633a818c883719d420d47778cea313a365c6750d951dd633a8dfe8ee719d460047718cea37ea37ec6750df91db633a88fa8ed719d446d47678cea38e23b1c6751ba51d8633a87b68ebf19d4690475d8cea33a20fbc67503ed1d5633a8a3c8e9719d4670473f8cea2caa2c4c6750b111cd633a87888e6719d4428472f8cea2172396c6750f1d1c9e33a87b28e3719d43d747198cea215a388c6750f291c3633a8ae68e0319d457c46db8cea1b6a37acb87151511fe4a2847f12851bbe33d86ac8ddb085c2c546e3966e126a002c76500091b7e33d875285cf13cc3678da905ce1bda36ec0b112351b662fd82de820f041c2ef46d78da20cc437b46d5840602d2356c59f0ea5197e2c785e90cbe172a139c59b0e9d0206325808083671a4413941b1836606c2161c6750585126e328849a88df129c23746418a8619021fac20707e909ee327827a877719641dd421f8d2a087a31fc2110c7d0f061e383c08d4719ac62645fb8ed2128a2e6c5cd0ee9157e2e6855e8433173410c45b38b9a16ca2d7c5cd0b5d16b62e685ac8abb17342ae45598b9a1562282c5cd0a09140e2e685028b9317342e445b18b9a16c223bc5fb08ed17d62fa84768bf317e423b45f78bee11da2f9c5f308ed17f62fe84768427084c23b4217842e11da100c20108ed080e10184768b83170423b45918b2211da2c7c58f08ed16362c684768bd717ac23b4215842a11da2a2c54508ed15362a684768bdb17b423b45ef8bde11da280c50108ed17a62f484768b87170c23b45998b3211da2d0c5a108ed167e2cf84768b3b167423b4209841211da2d1c5a308ed1a863b984768aa7154c23b459b8b3611da2abc55708ed1a7e3b384768cff1dc423b454b8a9611da2a8c55108ed083e10784768cfb1d8c23b467b8ed611da33bc76906d60fb233aca7b0e5229b2251c00100d1065e0cb8e3688b31164251435f879a0bf21a8c35f06a202d2291c4610a461c7c1f8409782f6025a339c2d30d5a0c0a118c231055a01ac3ca4671849e0a2c2708de6838b08440e2466795560ba2332c73d0c9e1a6419e8dc08cc70ef423f466186b62862283c23f0a0d197e0e984448cbb35945ef4107820e196e0ff8560838738fc20e8bb3088a0d5c0e143c98ed230921d8c4170da630a446741e182b6055c0f08af8875b147c1e841078bbe110c2118634801f0dec083810501ea003c3c183c885d30cf41d642e585d20b94379414182820ec2321c4f7129519060368c14875720f435141bb84fa0ed41bc83ab074206ec5dc84e9061602fc4ed408184fa17fc1da8379020202046038a150fe204d4403880d09022b8c3cc88471be613a4035878e85ab114c1f681ff0b8d04a616a81288c7f0da461d4185803a0b3c09b81848c7b2a543948ab287b32acc1ec895a893f18d461d851f120502e605c88ce8817127c205448f893e123a23ec49f08f9064624f819088a7127c2294637893e369a1adc49f06b5113624f844c8693127c1a44345893e0d12102c49f04090fb624f83ec810f127c04341fd893e07f231ac49f1ec518be24f8f568c4f127c5ab41c3893e070a312c49f1c8d182624f8de48be3127c6a945df893e21f22ebc49f18e5171e24f8c0288af127c22b44ab893e12aa256c49f09590f3624f83cc894b127c25245bf893e2372149c49f0525162e24f8c3c8acf127c4664561893e2e9a28fc49f16bd02d624f80b484c7127c26484d3012a05dc0ca8c0316f20c1456582cd04c602d2019c9eb0066259a28dc5bd0fbe178a258c0f91abd0df62bd865308c21a44258871b0e3e0df228ccbb7107e) (ReplayFast.packedGroup 6 0x16f43b08605010a334c13d4191826e0654304834503220b340bd819306be081429a45b1841222dc0a381370b2216844e98892833b067449d459f9df62aa2106c1371d32083404b88ae8b331d3c55b44fd89fa031a2b5c58f0b3e031a294c20f0b2205f40d48093075910961f38a1884ab095424642d99c122d2c7c28eca8553022c1cb42458e52109211ac65514760ef41dc82450e0208d477c82aa83db195451d8135009e0ef413e85290fd6225c45f83b9048a15ac54c82a90e361c443808d2f108608d45dc82d909360cb451184810eca07b4261c40308850aa629487eb077a09f432a83351b660aa426189dc8ad709f432a83bd048a0ee43488a730e020cd436886f28a5309f45718c68855b0ab44c98d7889df29642bd8a6680cb299c0328b210cd2298c27786450eca0ed413e8a670d9e1d347918689067a199a032c76500c9097612e848c89431c5426584938a0a3bfc05680d3077f2dfc14b437f833e255a0f1cb8d0169067e1be894c81832c0c249402396da008c33f80c116060e5413284a509562fdc2d940c196da16c42508cb505ed008e01180c1187e067c2d8856b0e561ca41018d4f0b8e110c4978403072a08bc12c8953133a3b141d38a5a833f2db410784a1033e0e7413282f681831ca45818b6d03c60e5a011cd1f0bae112c229844515e2171c0e981cd00461ca4060837f0b321544271847686ff2c0c5b6837f1a460e721bfc1270a520efa060c12501810bde25284ab0b59008e2eb837f16da112c1ae84531a9e347c170872913f6172465584a1077a368401140c1873a0bdc0d14023818232cc01145c992f239cc54c437f888a112c229837f0b6217221bfc5c716da1284668837f05ee0e722e4c4530b922bc4225835d1c66155c1ed47a19642279a303c57f19e509de303827686cb12341b287a10885208662a848c9037175c24644ed8d121a64276848c9027079407d842712d205523b1c57b0e91195e20c874b0ec6370a204c4610e7a1a4453e87490e3e102446f451d8cae15042308ad3113233fc28e402f80e2195c2a084611a2612744258ad3113233fc017451d805e1472405c36509192026038839a879316941e4464380e2194c2a08c0b0c8612723fcc3a50772091438045f38e7a237c46188ed0e921bc43ac856f0be51b2624685c708811b1605581ff03a20f6a332c8430e2108c6367864f04fa1a6419e86650de6105c20c88bf11962b7c3fa822b046118a64528b9681e71cf429e857b047e03ca2fdc73d10d621bc58a88df111a1d6c3a485e70d921a2479945c9888a112c62581cf063602d226cc2150cf611121e0c747078206241f183e709b212341ae85e50d22172445f8da913a917263678b151bde17222f2c67f0ff117261d98ec48abb2d94246450d9e1e260a26cc3e312c911fe2ff846108ce1b2a23dc8430ef9070e0e18765171110fe21f85e688df16ec6c1443f8ac6179221dc5710a390dc628e850b062b14243bc424b862a092a165c0771409061e4978ab682e30d0456440bb817629940b880bb0596287a0b8c0bb14b100f601e812c8177057405d8069030e0b2c1b88171080f0e24671895c86e30dc45c483f587120fbe73d895c86e316a47ae83f5040e04646f781a7122609b40b28079013a134429a418785962fdc4f340bb80d202ec1658187166a279a165c7651649061e03480bb0bf612340c385a913ce04946a68af6851b150c4ae4187851a061c78684f313ce06bc4ae8aa9067a08fc34a899718e9061e2d4818713cd0a360668ab2830f0fbc40440cd8b523a3a05dc0690bf602ec0668b0a82f30a3415940cd964a1d9406681719eba2a5a066c5a9164a1d9446a8187080e3b9c4738c1f1e5e36140bc846f091a15740b881ad013a02b40668731085a11020b8c5a911ce2c943b288d5183e3cbc6c2855d080e14ec314862308b61da4105843f00fa0af4344873109ce2acc0b884f3134e0cf437c82cb117e01c456f847e830f2c943b483710b521b1429a85a9043a11ec0d681ab002607ec3048ecd030d02ee03485a9123a044409188af00d217ec2d4848d09b20f7c5858b250ed218f450c8aa90176239c5d686590c9a05f476089a7118e10ec145850c817716a436c8aa914322acc05d88e7161613cc01086891b4a3b042dc81d3080626bc2e486cf09cd136612380ed16161a24405880d15aa13640ed480b848e301c64945fb8fca17ec5924809824a14d22fdc67d1459123e2fd848e900b107c1e848018ba21bc20e0c1dd083207023fec5450a61070609a81b70b7a07021f7c12507de0e7425082048ff701b438047e7853a1d4a017c71f0a16009601280a6804f009c01782aa870b1bcc3f386f081430e1405047f9841e112a3f7c6a1088a110c10185608fd31bcc378830b0fcf03143b947e58cf609ca236c69108d90a3e1388b9f051d1f8e3278c488fbf09f45d28ae518d11bf604189691a2111b6701865511321bf473c862114e611b4390849884ef09dc5ba46fd8d221964566889915d2380c5398ded193610cc37e47db84fa30623ecce7510e22b545838be08b5f247466384d30b5d1f562d1874e8fa7166c5b3448d891a271a358c6b10cd2006401a47c58d3a2f8453247c38d421e4c22446d58cf61f0c36a84488f0709743c18e9a8f87085c33d84488f83151454b40e981d20f423dec7150e2e))) (q (q (ReplayFast.packedGroup 6 0x24bc2ab86b50c6a0dac15d836d00f61414254840d0995058e01d876f1d4e155c1b5866f074e0e7c194844902c60d645cc84a0865300ec3b78ea70aae0dac33783a7073e0ca4250892e80770efc01d836f143228cc1cdc3e307ce0dc600e8b2086df0914148c3dd07da0dbc28f403b848a00ec3948a91048a3b1c394892f08d60e9c2678b21133a296c12183b505220e2c1cd812f01da0dc2267c729133a3b1c3948a5b003a24bc11f8a41113e1e6c3a7856f15d62f521f2c3e5143111ae1228557042a1cec235844a8913004c02a87b288d708542b0870b0d8a11da1eec4450cb60fb21d3c3a7077f1dbc12243a780022af4394810713f5009e325802686ff19a433789a086e3041402e8b8512f10aee1df82ba8103040450a8053048602021b6c7bd0891046e1b68b8882170074457402384ce0d84319401d872e16cc00e811b0216006a00ec783072e16cc00e8cd10046057407683a712760e54117894d17b221c456a8a41125d099671a80df112e0cb458a8cc508850076011801d02ba1e0c30583a70a7e052c122839701da1ca41ca855904b2122424b880b10ae28cc22181d70af6100c2fd8bd514b500766788023074e007442883950b6609940008abd0ede1d9431e837116961e54459846b10cd0dc64a8837f12bd007600e84cf04ca0e52153c3e9143100760118ec700020f741d382a7072e00741ca885106e239bc1de8a1d14bd0a9e0008397021e0e9c1538e4d0c0613cc5a6896b0eca2612301ca1f0eca299a153c60b074e14fc0008397021e03b42bd83dd0dce1a441be8e051462245c4b8888b11d60e540f28d111b9e0a9c11782590b7a16ec39e899513321d24779889d1935133e2d9801a88d70df4272437184ce09644d0422988d611fa0fecc9b0c422f5c30e8693029e180c1b840ff88d603fc5eb40c197f625a47064023804616cc1c180c08047008c3b288930e5207f42c985a51e6d07f648e8023872a0994129822900462c0c0fe4229872a099c0008a230452151c7ec41fd83fa151c43c401188c201c42a087ed0fe62b4c44c851d19fe1f3c0088a731a0a16140788778874f091426788bb072a09641178783125e1ca4678860b0c86122440587890986286452d8953074e267245dc72914b60e5412c822f125e15440ae855719e21ca43c18953133a20261de880890ab3ba4449858f13ed17ce348873b0c8a24bc1ca86cf045e17cc44d8e3a8f071ca44288a908c87155c10a88550911021e2088086899f19fc122448d88c2190a102c25304090dce26784d30a5d0c6e2258c4b06360dca0f1c1e309190d361a6848c8323064424645b18b621232106c20d091914a6294848c8047008c24645af8f061232170c2e10b5d02ee17080ba91733a6c24640d581aa123213fc27f091922de7cb848c83f307e424647898f121232168c2d1091922d67b3848c8f2b1e5424640cf819e1232065c0cb091918de31b848c8817102c24648b1969e12323cec79d09191b7617086dc8ce719cc24642d585aa1232453cb1109190e0e1c1848c830b0614246435186a2123224fc49f0919025e04b848c8a2b145424640a985c202a2449cea1091911f623e848c8a2f145c2464497892e1232229c4530919098e131848c86930d24246488785c22b72442cc570919220e607848c85f70bec246431386261232199c33309190c5e18b848c8d471a8c246400980121232440cea30919054e0a9848c82e705cc24640298052123243fcaed091921f6754848c826f04dc246487b97e2123243bc883091911ce239848c90d322ec246486595ae1232431c2e1118d21865e3848c83070b840c1485f9846123242ecdab0919216e6e8848c8be317c424648599a4e123242bcd1f09192156692848c90a32d54246484591fe123241ec9030919171e2e3848c907726e424643cd879a123241cc8f7091920de62f848c85270a4c246483598ba1232030c061091920ce5c5848c8f1f2dc424646c796c21232361cb490919024e049848c8123024424642f585ea1232177c2ef09190bc6178848c86a70d4c246409f85c2027a169c2d309191abe357848c8d830b8436342f385e6123204ac09509190b3e167848c86bb0d74246409d85c202721b9c2e106e50b7617082dc86070c0c24643018602123204cc09909191afe360848c8d731b0c24642ff85fe1232182c30509191aa6354848c86c71ae424643618d7e123212dc25b09190936126848c84a7094c246426584ca1232134c26909190cee1b0848c84b30964246433786c61232035c06b19cd08f613e807109361e3c0f5896f047a22e419d832f0f0a0cdc38840f181e2309a3d7c4030f5e147a2fbc55708ee17dc26484e290630ff42ae482f968e123216bce8b18d10a2614482d7045920b605881ff0c5d20ae54b800114461d9424740458a920112166c2cd091901162978afd008a115a247c48f07d906f60df81bc85fb0bf424648258e8221623d9c16b01ca05b23b0c2150e371ecc246402784fa0b1c12188ad102220743fa8c09004e06ea0f1c2cd03c51b466bc83bb1db61ddc15346b58c6a112223dc47b09050d36750834c8b931d942e44667815a02c410c45d78b16110a2e4c001128d099e133848c8b672db42464089811212321afc6b509190d1649781da861b1be418686f084f71ccc6a441958c9e1b3c27984f909e2) (ReplayFast.packedGroup 6 0x3b1c12280970eca069405d882e834b02ec449874f1dd2164c7a94027876a009a08cc1191d8d04de1ae844a8233091402383eb14661d943948ee90e9e164c4ce848f14320f7c4498f36812f28cc023cfab008e091202ac1bf0709011e04b867f008e04dc02a8d87167e0dd408c81f0826f069404b8047071219fc39d813713362cfc26f8a85078228641fc81f8834b025c14c8ec700ab19fc49787290e561cec10a801909f62ea40d2810d00aa05ac0a480ab0d8a17da02ac0550156034c2fe84770b1a172a0d2c2150f6e14c402a858d0156034c2e58476808f19fc39d8b2102ba047c1cc80470a6504de00080190296069204bc0010032052c04b8ec7026e06961ec8a2a82d30fe45904137925e05a4395873b0e521914367873d13f6091452d899d09e604dc6508d2b034a1a641b84169800224bc0b4873b07da19b45134097812e3b1a1f5cb35164106561038194812f1ca404b41a5876a23cc40e83fb0fb614340978dbc832b0fec28640978e8e00643bd81690e7a1d1c0008e23133a24bc09b8ca111de1ffc04b8da914b504de497864f0d9e248c51d873d026e06943a488d911c22b8c3ff81950de106962c183eb0ba2173c286845b00c604641038a5b118605b44268400826f1d1c04bc699003a2c841fd850d1b7a0464508813703220a4c04b814910f202547d34169803218f40b481a50d32007459083fb07c6143450c88850232178a0d2c73d0e9224bc00c863d11c21ffc6d48eec82d337bc2b7858307d62bf42868119040e36f46ed81c502d205244898079039e069444284d101390fb6367873d0d2217fc32383ed0c32225c44d8b1511be230c3ac88010e910fb61f686470bfe1a44367873d08b6113c1f587491c4a236447088e30baa01445718b150ffe224428d86390eb211a423786f1165a12042ec88431be90fb62ff86910e7a36a4460889915d20fc43a4845b07d715bc2c1853707cf046428641e183b20ec40f08de30db50f760f78de302b502ee1f583f7017614321e4c59d0a190efe19e86990b6d083e107850c87770ec43b986f886ff1a843c9885886b71a841ad87ee86df13fc1668510867f2ba444c8be50d3a36da11ec81b0c6a108c1a9844281e301c41de80f104790ce6367873d076a0de413e833f0fb635846e587eb117e236440b860508320eec6bc860711da3b6c19c423384661c020fcc35d03f10db64518da88693331c0c187b88653150c3e5815a85bf0064772426387f20f8c00c895d1432081c09b81531ea20b7c4578095034605f413180170d520d2216fc17b1102068c04980990a3e31140634153826e3d44619815283e30fe416a8c5282c70f0c121846c8227006416f40a791322b4c67f80f1014d02be2fe85f90b82156a02bc11310f500ee4498ee280331ca401d8953015e015c00c8b210e523a1a057c001157a015c3b78328803302bc7638bf700ae0efc00c85831e1d006602b8019003a1a740008abd0ede1ca449785ff03e2192439e874911b2237c4718ae3113622447e3861902c6075c225836b1339058e0008abd0ede1ca400c892f0bfe07c432483bf0a86179c4ce84870cde0dac3958d29094102be497805700320efc39e81f100022af43b7857b015e2c8400e869d085102be230857b0e7a04041fc8bd509ba202c438868915aa2904117844b0f3a110a00cc92f00ae000455e876f003202bc160401980022af43b781630e5200644ce8921152100660b1872906fe015c5908a911d0e000455e876f0e760efc01d8559133a000455e876f003200ec1b58bab0942124c1b68609041601f45cc41638e522a441b783bf0076000455e876f0cd21cec2ac805707f22c845fb816286df07c402b801d10fe2c8411783fb06de25e21dfc05700022af43b7839b0fde353c1adc51f042e11320f8c05700022af43b781f112e20ca61ad82c1873628620f8c3fd019b0fec1b840579dda28cc0008abd0ede07c439d84b91d4e03343058057007604ec39587290fa621f476383a7065226720f8c0cd00ae00ec29d85510a963b1c0f88a99027603ec497846100022af43b7887d074e290444f879b058214921d3c22f048e0e545904329901227ea0f8c0570aa23b1c0f880cd0e5600ec09d892f1b6a2c84762801d047e20220f8c0570a96267402b8001157a152c1b585e512f1033602b8001157a1dbc49782870cd21ca439d85510d622a6202fc3250891015e02b805f14660a1c0008abd125e1dbc358405f8e522a640008abd0ede1ca402b805f0e7619a4548405f80022af43b7874f00ae1b9c39485930a4e07c439c862b1521015e066805f14663b1c394899d00022af4497876f007619bc1b5872b164a0f24249836d0cce015a02fc05f14650a565f08a410d1208bc123879c80bf143c0008abd0ede00ec02f8ea70e52156202fc6e700022af40668295125e1dbc02f87d913290a5601d8e32819b00ec719872914b6000455e8329052a1ca454c83a7019a25e21d3cb21003a08fc4978ec7101233c214ac72900022af4497876f15321f6414a8ec68653000455e876f0e520ca44588a9886df000455e876f06b618dc50c8ec508221b8a194c7291b6a28cc05d83f712f100ee122803b0cd21dbc21a892f0d6228cc01d86690ede10d442d872907f22c846c5816387fa25e201dc3a7073e00ec3378001157a1dbc753836b02c6)) (q (ReplayFast.packedGroup 6 0x1432244c5a70a19121e2d5850c82fb05f4286419b833614320bbc1770a19064e0c9850c82f705ec28640f18a8203c2008c3bd00210e8e1d187f88377090c0dd447f8e3e1b2a0b1c1b302c508c61de823082af285c0ab446d876a14620f3c41703cd035625480d488d70d7424f44658a7e204a22ec35d0b5d11361da878c810336d4040443b8032166221ac509087503a620e80e880eb0f0c289402b805601d2214c3bd0935109e29f8426836f10640db4009803a0022211c0190db10d662708358871f15041c74073803a01ca1ccc58f0731103600c86b282370e2408d440180321a920b9c01d02e50fb60008e4a87d70064707416f82de39b451643db8d561a1a1ecca650032298a1e6c935003224c21e0c95d0032256a1d5ca4f0032292a1d3c5a5116d0d3e1a783ab10050e6e3fe8a96873319ec3a743858d121a747c14377809e014460c890886af132428142ab809a014415541c986d61a840e443519d8214320a9c57b0ade161c0a9850c835b06b4286430b9e56269a171c3fd0217229c5a585b302150b86038895c85bf0fec3d0427b8d42177c37687ee84c7052c13182de841b2fdc28641918a1a1e841f1820d03222862112c2e1044a09ea106c3fb0a1a0f8c1068a1885c300647f68344858b0fe43d042af87c61e82150cef30032167a112c2990ca20894531427b84f6196414ac92f14c909ee4978ab284cb165c2864205840a14ca12dc5950a19082607680f907921ff20a9c20902a5092e1fd83e30cc21432122c019047b1a8433a4201803206f455b83f9000228b41fd850d0a523b820dec69f037a163c3a740ab8f76203c406879b15aa02ac30f41f580321c5c38984d709fd07c62a681e380322a5a08dc0190236101a0dec019037a19d20efc2010a9a18ba0e4c215089506f634f8ebb037906fe1f087a0837b006470786ef018d046e08d8e7a8363166c3d841a588ba1de20ccc357088102f605e8776832b0fe455b416b86a2096c17e4159803219d20a4c065134d0496092850c828f32c44d3412f8a3e0f4a08cc001131d02ae38f860d0a41025e0028ab280cb00642b24005803218f4002892e80c70fdc023c7d50a19001605580050e5219f42ab8001157a1d3c32f8096800b019400080470a1e182c05580c30e8a286408c8b210e821d0c0028b0700c6090c394882b1339018e36786471c6a089c44b889b15c6230c5fc815f00c613c413d41198032007455e8d8b05c1030e00080c31642007455e86950eca0e9c13240c38d9e000406188eb11de22643ee8e7f0a1e00143948a23047a27ec163899d10be0d7452d82950895030e06187291245030e000850f000a2c1c36787590b7a1d6c08c8c810185046632385ff112e226c57188c317f2092c6d48063090213e433240c38d9e191c2ff8be11cfe38d41578619049208e406188bf0fd1036618586f28187191c2ff8ae317f211fc24083671b5e2102055c065008e00040558b21018628cc39e86910ec6236446f88e115c62c5444d87ff125e17fc32386cf1cfe2e940468ca108d2018c37985bd049613e43b940d388ca1de2068c2c31096195429e846109e61274037849511d6222c40a83b501a21b4c4a581bd0362368a068c3b50586212c32a853d08c213cc24e88eb1182205412182271af211bc345869305420ddc20c88ce8187019400080190aae0344517867f0e76030c0ac892e818700040688a2f018619fc10a813681a3030c068867f05aa0b02068c04700ca030c39e855701562c840008e13041216c40a381150ade05b450f807908c204f44c740c380ca28cc02381690157000455e80ab0aae1ca454c867f0be502c617185bd0d0102ae055837d1dd902ae00e869514ce13cc259818680cb01942a78a9100ca02ac5a5854f1c1213d443c40ab80ca153c00c8a95164201942a780ab152206642a78765105e0fdc3a78ee91b1a14342cb8f36815702ac0238b2100ca153c0cc892f1f362a641fc85570a9e2a642bd86cf0a7600040a580b111e623ac47888ef0fea2ba442788910fba1ffc162892307360fec3b18cf5143214343468207052627ec1da827d1632105c3f1841901861b4466940b1994211a42dc8b83153228ec4918a11080606541fd8293088214344fd8337079a0ce409781e281572c84032854f1522011c0cc854f0a1e24bc4ce8def0cda072439b892d04ba123c7b5406580ca0a1c12287290032085433f8b3f012e1b142e584a70ad217f427180d90895025e33f82150e521cac00c85f708ee02ac0698d9880cb0914497804700ca1ca400c8a9514b6143c7a6857b0e7a1b3c61b84f30c9a1a6434b868d167a28ec548801d0b7a16ec59087330fc2065404b8b330d320074590892314761d1c000814b07f628440fa8293016e27ec27683db133a04bc19c40978d9e1cf4444888f162a1ffc2348bcb0ded01965198097048a282c3958729125e27ec0588a910eca2cfc03240b180322a52032c765105e1914367899d04fa019419e8d79117e2b8c58a890507663ef450c8469198e247420186bd0d56077a04bc001157a28cc33e872b0e52025c59f8a90812f24bc10a8a0b0cfa006427d882f012e02c40a487b309120d2405680d118961b52058c0b1039e1b7436a4097842a0f6c7b4816a808f3b1c1f580471466025c3058ec702320a6400c892f09f615545058244812f) (ReplayFast.packedGroup 6 0xf461ae8510875b099423140ff8a7e191c2ff8c07101e20343cd8ad50436326464d80ff17021c620bcc95d14ca0ef4788416d956e006455a41098a923f64084882d02da189c0bc863483c707ec0f14121821e0484256438f8f42324c1f786f5180d0e163a6874f04ca0faa1a5c1091fb20af215dc4930e9d073e0e781c702c9063e43982ba822b04540c7430d9296210c3be830c867702544574327860a0bfc049809500b230d2059c6b901650afe3a682bf0e9d0c6608b8396853b1d343a7826505390c1e502801914050bde114852485eb13b464f81ac85e70fdc3d042b5877a1972158c01d02162572059c6af0165009644c8ad30e3e142c7c68024851314fc37e4039812606b40d1817d02f616b441b8039059e0bda143c20b03f6147c2e3844284e705dc26f40db8792154c1f380da84d3083c22942198d720862130c17d09da06a428f825985ea0f4a11bc7ff1b51069629f8101117e230458a8ad3107e11bc58f8525071e08dc0d240cb81960bcc469424f89421d4a054c74f01521d32122c81b0dda074a11ec207035a05940d182651785010e0218396845b0a1c55442178e7e1de40998ece80ff04941e4807f0a69080e2448099035908061d68177016907c640d81fb0416171c2eb41e3841602d20e9c443088a0d4c3c941d1842e35aa0e4c913034505be00e876504e600143d2835882cf05dc1e8403f86020bfc01f809a81232acc554865314c900e604884d3099200e418240cf84d21afc0674145800a2ada06dc07f0695027e2a2837280ff08740d64013837a006455b807f081a19d400982c480ff006433a801304021e82009c0130392059a009c1bd002605742c683c900322adc1fe840c802706f400c801306be2adc20083fd0935004e03f801900263f3c554401380b601fc35080130d1215bc0de80190dce2adc52783c1155229942ff8be108c22d7444b889f0e462b7c3cd838f0a4a09ec07d8ec5093610342da8363134e1ebc3d4407f89ce078a02dc0190dce36fc1e0402f80321b9c55b8a4f126a0f044d38aa914ca147423080711fad005600c86e7005d004e009824509a6005434186fb0dfe06f402d82b5064e1214262401583a2091400c8306802700640e8801307de09140e48a05157228b2009c1bd09a60914009805b002a01fc0ac87610d8219ac6968439125901fe0de84d3048a004c02d801506761c1c36084f50c6234b403f405b84c21b0412c4015802608f40e8824509a606f400c816f0d420dac00a87930bde1c5433583850d820c9442f401586d61a840de84490e361b043358261063207c41928015052d004e11e81d1048a134c0de8019095e016c0b786a106d6017c62180130a8a12d202fc20f0895004e122801903a2016c0b7836b0d420fbc00986850d52134c1e483d7013e12b412781f1045a0a2438282b10f861e4c06d847703a602d202dc24503920562009c0190cea08f402d805f0e0e1c0c00981d10896080c2f485eb042a051429c81e280bf005411e81d1048a0564350836b0e2a399c2f7805f052d05be0b7895c847b006411e824500320f5438485ef089619d21eac4e100321c541b58674860f0fbc0e4867483e31c5415e850100f9074600c8b8882cf085435084d3037a0c1c22585610e1207c410a84770ad207440b38c42848b006433a8019134e0f541ef83b5048a1e82183c2150fde112c1838560848b06f400c824505220d8c08543df80322814122810687ab00644ae83c58032269c00c83c5077a28b413d8a04870b0c64360839702c21b0a183c117060e0e72017ca4f126a2aa453289a7005e0f021b1c425156d0d661ca8397110e010c09542dd94320f7c3d0400b8016044e3b4811280170fcc27f838500160d6206bc4af02fa060c1d683d504160b7465181a68017129c00c8769001606f455489a705960dac055850d0a0a035c22540ab86d606f400c8a8b0a7a11843b4836307ee02ac28886f481570d8c12386890156301c1ef84fa86b30e143b480190f42269c5c488b10e9e1d341b583970896058422181c706b202a4216438589fe0fcc3b4800b0032057421d838501f62574458851385220f9221dc7690e8e099421d4385837a05742be81bd0ed2006455488b1047e0e146a34511840e112a1f9c5110d4e0fca288c019018e1da435b874c8a1b13845e444ff8dce0f6227dc7690dce2864148811b078113b604981a889c7024c0d644df83520bbc1e944d187ce10da1d8c25b0a610d2e1f383c90a6d00ae34887490c0e10cc1f1864707f217fc37884f90bb617741a587c7112e38ec30c83910056056a1a5c6470de617fc56f8ae3076238841a5828110061fdc6d8873280ab1b3c46c88e115c62c543ff8ac31942015423444cf859e06140be83d4867f246411f87ed11320cfc1fe86210ade049478c44cb87fa08321b9c3731a690b260808ad3059220fa25cc54100e2341c5e944a982f6220210cc0990609078607c81e08313062410c412b831204aa04fc189013d026e0c4809a8347068c28641a9835214320d5c1ab0a19069e0d3850c8943168c286449f8b42143224dc5910a1907ee0fd850c8127024c28641a18342143204ac0950a19023e047850c822b0454286412382461432090c1210a19082e105850c840f081c28644938b521432088c1110a19043e087850c822f045c28640998132)))) (q (q (q (ReplayFast.packedGroup 6 0x105421584c1104a104c35d800f000608e40fe400f8d761d14003822d001e086c5eb82490ef102ae10380ab022a059411e813f067502ae1458832807f057404f822d000201a401f806509e61b3c1878689198e28ca054c22d0bfe118432486cf09e636542288053061e1a2c349874505ae0ecc14088eb15a622641c3843501a500fe116809f08c219242ff800100d2001c1ae804902161e846498ab7007e18f425d84f3015204142be8bdb1a7e21c402e8ad515f502a66f7835d040e11040c7805d00f6127428f884914322c54724403f800e0004034835d02161e8411680ab10761da433b80d507a2217c09b8211064200fa04fca59052a001c000806907b208b45328a6700d6030c16a88228093012429e8f4d0e522a2a024c04914c9025e0588a6480d7180c532405f8a5e131c69a40119dae3a741a14007813e0044003833d045a08fc34a80df125d001e04f800100d200440a380070e7a017c33f892f012e2c543d5846880bf001c02f84cb045a0044003806b06fa017c12f814680d7027c52c8a4d045a004434a80070e7a1d8c5188917013e01ac4974007813e017c0008069000e19fc3948a99021206f40b7400780be027c0a380070e520472003c09f02ba02a40038a4c8153004404f84f3125e08b400886950965001e02f8147013e00040348a671462180c52c892f000e286405487a880bf1e841fc87a100be0564519809e82b30fdc084c09f000201a406ec67f008d017e00887a1045a017c27982eb125e027a02fc011013e02c402f892e816308b4323892e813f0044116810901ba0b2c008822d0d2a1b9c048809f0212037411f833d02b21e840588b3502e229944ae8071077a1f0419f417182f20b2a0acc3f9013d042604f80b107f206bc3d0409f816200040348ab7021219ec2cd8753013e2a5a084cc9302b21e8411680110dce0244084823f0d2a0cf40588b3502f105660588ab70a1e02ea084c0b1156e143c0d780bb0f4103c6000806902122a5a058ca6500221b9c0488935149e0004034822d0d2a2a2c058873d06fa03c406e833d0a0e225c44f889b07fa2c5442788df1186083c67a8749086232542b7857709d613dc38c873310860564165874b185d056611685b90bea2a5c241853b0a9a0b8460540f181620ff405883f904d502c65458ab702b203c40b887a10596004419e822d14ca1c3c11f8299000201a434a86e7073e02c415a895c816319ec05880a909b105c654580f1156e08b453280110e1e000403480638cf6018a078cab7000201a44d381710cf603c403381d10f4a147c1f240f1800201a433d8b89134e2a2c5328011045a1e84123821f11422044078417195162994008822d02e20e240338d6f05d905c65458a650a7a00442798159045a11843738091149e1a543d08247043e089c44f889b0da61b34427879b1122230c24a843502e2120c4a588410b7a33343994159845a00443678a9702b21b843988a0482b300040348ab7045a004434a8a6515162f8444d88c31b5219ec4d3815900ce1e940dec0a907c90566008822d15161a545328be11712269c00080691136230c6d4867b114220443d0824701e30e3c24782dc800f08b4008841105ae014400340b18cf6085418d84d8800f08b400886470bfe0e043a2869518de0b5c00388eb11de0a0439287dd0451025e11680110c8e1b3c44b88bf05ca38ea035c8e10ffe237c44d88d9162a2b8c008873d045a1a5436785ff0c8e38ec6508ac30de61bc423780b080bf08b43d0824700221a5417586cf0bfe38d419584f909e2225c1988ae3162a2fe4046815f08de120442088470e661cb43a085bd1941004631e81bd07fa109400c80111516025c1e48125073500460de83fd045a025c0de827102b20f640a5805b01e211841e683ab0d3a09ec02f83c5060e051c11f82a100e21884008891912de228444f806b065e1e7c4278c0b0906252c4208dc5097103c61e683ab0d3a19245f083fd112e228413d805f15be1e7c3fa830701e2051a02fc6a106d6017a138c1590032257404b86a1003206f43a3829106c5083609f88ae837b025c0b681bd0c7905d608b812512a103ce39a87790fae05d407140978c7a025c1fe8019084a03cc1068a8a81e709c4079809684e310940008069012e1cf4116869d003205240d78a8b0ec6237c44d82710ce20aa2138c019035e2a2c3e2822c8227112c221820b0a3d025e04b800100d210940b681130ed20e14138829906b109c60b6800100d21da41c2801902922e241b5844b088602a40e3842d015a062204bc09704e210ec1fe816c81e708b400c80f2887709c400080690ed2144a138c319084905061388140820f1da408344258f420fdc21240f381e6299221ccab302262a2a212c7a1084a0fe40b64425800201a431e8769070910061ce8b0302e50fce0ad815500da04cc39387b487d7064c1e943df824622ba1a9c6910caa0f0c12188bf1196230456f881105360ddc2bf816285372ba444c829a82ff0cdc2e3835302ee05fc19d81a2820703ec29f865510ea22840818edd0436063473c43d78aba051a1eac15502661c043c283dd09f210fc3be438b800a257c1e1822d194a0b1e13e85ff06f219541218c090fe2201c4068ae315aa0b1c3758e78837715f4082864b18120e2c50a8807101e20340298adf0f361e6456a81030375) (ReplayFast.packedGroup 6 0x2b5446f8c9b1dd629cc3a4845b097a16242b18c2f08320e8c0ab853b0a5d03fe1fd80d481cb0d6c55940d5800e034c06a837081b31ca40f640d5800e034c00c80d50aa219fc07280d881ab035455a40e9979e35d413f40e5827603e405487e5156e0e2c49740e1800e14c4093862504a60b3c06fc0070a5e0dcc10e830281ab19ec2cd8d750fcd01fe107807e815302a408c80a9000e03544d489a7015a19fc2a88b2107f603661e4820f00bf017c2fe40d58cf6166c6ba80b30ea5032e26780a50195034e3f28ab6819706b429b81a7012a05ec22b40c385be2ada05cc67b026d02a600080a900d21f9420240a9800e01a405480ad803a06ba054c0070f420fec1f183c9041e28640fc84cf014a069c0d6817b0675029608883de8097044409188a8806f138c28f4003828e003c001800100d2001c01b801d00ca1e8402580a513f202a403b822d0ca61a443a386cf1b5222fc5078ae3051e03a2052c03700ca001c00e80030002003c3d0804b12a239f451b891f045a1a4439e80ad0ca613cc058876b0ae615fc05280fd01de063405c86cd0e320ae430d81f3112d02e634886f111820e4463d40a5923e08b451b876b0afe15cc2a1865301721b4c366872f0e66210424180c30e961cb40ee80a48187150c03681ef1436190205cc54309e608b432983790d221cf469586f10ba622fc4658b1510221e7c3ad8499180e05540ad841704721fea058c54309e608b432983790d221cf400385ff0d9e36a402a8d2b117e232c4608749086616f457183670f3e22642e98ac31c760e441f940ad806e0194003801d0006003c3d080a994b2012e1168691000e007439e8e330ec614fc73e810111b2239446f88e108f213745378b150f3e226c3ff8615089e119c284850b142e065c1ee8dad08be03643ad4037801e08b4545803706fa299201bca8b000625740078a970a7e15ec0008069000e0d7439e863d0152138402587a1072e19c4363808b006e079409580e50abe05842df8ca71c61012e31e800312ba324c5458935149e003c11686f5023602b4230804a815b003c545857b045a000c4ae853f19260de40708935149e0f8c39e83fb0dea0e245c484dd1da61a3c34d886b10ea20440e0838f0472184466180f2809715ec116853f06f2038439e804b0472185c30987631c0a236447288df102a1f2444588eb01420704437822305721e040f787110e9602e2025c53f0af61cf41168479107e1a3c307881511d6012c20b80b88153001c11685ff14ca02a4055c55d0f4102a61168a8b08c2324c007857b000625745c48935149e1cf400383890dea0de45ea84dd10d621d4347869b01420d9c408850908b20e3a025c57b045a14fc1bc80e10e7a119c01f82390c2e1d8c46c836701420c5201fc53f0af61cf4151883f0f92222c47581970509003e001800100d2001c116800f0292269c4d4899b127a1d9402582be801f003c497800f00ca000c519800100d2001c3b2813703ae00fc4a8874f0ade29645fd888f0ffe2c1c6d4409f890e0eb201fc00100d2001c3b2885f026e071c367801d045a00fc0c480a9013e2c1c279830e81531e840e18ef4813f001c3b28137015a217c0e3842d198e2efc06580f6807f001c3b2813710be100c11686470bfe0d74089820b14320c8463788eb113221940d0874e801f0004034800706ba000c1168a4f126a2a2c6498b89156e257429f800f001618f453284610ca635bc03387a107de04041bc8a97007e15bc2b88579009202a450c809f045e02c41ff86cd0155027e10c8029018e027c08940b1845a001c11383ff0d1602ae413876c815313cc20a83b3085636b42e9806d02b61e2c24e4049820223cc475881115a622643ba8e00807f08b408084f30ca6118429f800717aa34fc435887510e221bc0368adf162a07043df87ff111a0eec24a86e908f5003e545800312ba14fc55b8b89192624d45278001000e08b4007863d0d9e00fc2798d6f061e019c34587a107de0404024876d104e0ffc20880a8809308b436784f3061e1a2c34984610c8e17fc29f85251a7e21ac43a806d15c62c540e08ac308de1cfa01fcab7001e18f43678007000201a4001895d19262a2c49a8a4f06ba08b401f804907ae1e82024c57d01f60794323853f076e0de407f80e10472012201fc6cf12ba14fc0038ab71712324c49a8a4f045a019c3d083ef02020de407f8a97045e092411c8219007e286408980291ec2031c04fc17d0ada1d442e28261041610f402ec0b5059a0f4a024c57d009231dc2928c990eba08a44568ae30f3e207445f81e08093191c2ff886b10ea21c44378ae30f3e1ffc4468ac307a900fe367822d0c8e17fc3a283b3007e23ac47785790e4a1f7423f403f8d9e08b432385ff0e8a0ecc47588ef15a61c943ee82f6801f001c2054003800a000c003810b0f420004034822d151629941be82630c79000e0a3803f000624bc5454003807e24bc116809f08c200fc024800702161e840008069149e324c55b800b0c7a024427980030afa2f6c438886f0f7e1ffc446849503d237e42f385e1090606d41864003800201a4005800706ba081c220800f00062a5a007c2070a2a147c20f8115012611ac1ab81ac8007001c1ae82070882100c279800b012224d4527822d08c2042c3d08a190156017424e88491096207c58a8ad31132)) (q (ReplayFast.packedGroup 6 0x162c05b831c8117001c116832d0b8e05046d940818026143c017800f045a25740008069156e017c502810715661954003847d14321d1415887a1126a293c532853d08c213cc161884b111623ac24e851b0bce104c037877680bf2574287800100d2081c00382b10f42004c017800f17362adc116837900be2acc405883b00161da47b085ff0c9609f4223867908060ebc1d08815103222643cc87dd190218742748df308ce02fc1a7405f8026143c017800f149e24d400382b10f4200fe5328013045a0b0c31480d0805f004c003822d0e7a15ec02f802f003200745908243010214fc0d98101078636d41518479107e0eac1e680a10d1e2054475803f1da216ec54a873301161cc4183408b8e9609e44674081845a004c040819f07810206002802f971200bc4ae8013010208b402f8a05077a1b94532408181021e8400383970b66022a050c0130e7a08b434d846709b90206017895d1c5a017a017c001005e28b202fc50f0006004a017c0130e8e001c08587a107f6098c1f182070b9a114c50c4013800e017c000806900262a2c33f802f151a1d3c44981b0805f017c0098a8b000e0074590800100d219fc1f18a1907f609a2009c00100d2001c009802f003a020406d8e2702750206002802f802600040348007005e02040628ab7080e07dc1fa4081810202ac040802f00262e2403383ee8103004c017895d077a324a017c013000201a4003821502161e840178ab70cf6206c05c830a805f001c08587a107f6001c08587a1005e0004034805b9dc208544d3883d1712133c20f851f022a077c04981c904d900be003810b0f420004034821500263cac1498ee0802700bc0028012805f001c009810b0f4200040348215045a00bc02d808101422adc39e8153014601dc09c813c8147001c000806900260b5401740a18cf61284127826105f50206003801302161e841fd8007000202a4034405b800e004c08587a1000201a40178215134e114c05c883d156e147c1fd8093099e18fc08a85ed002900be0038013021628643d08f65000201a402380070026042c77a87a08027000400980690cfe001c017826900260b0404040498e7a08b4348874911ca237c408889b04ae0e4a012c2730b8d004e649800700be0004034802f0026009402d87a106f2257408083c701021d1c3508f2700ee0e7c49a8a4f0e7a08b4532809108c2150402484090f7615dc2c2838f1726028443588971c01028611682390146180468280a11136230c03f40a38ef203cc0db80e280b7083c0398015093e126c06384a902e60e72012c08114320abc50c8081000201a40098077126a293c4ae805b14ca0e0439e83091a1e08b42a084090aee009440a884b081e1232012c54108c21954012405b805e019a009c00100d200bc107800708a6004a00ac1ad034e02540bd817d030a22ba009ca190146001c053840d00260334040805f000201a4017820f00b602bc2758014814f0004034802f041e001c4058447019a0a641cf808100b6005427587130e2e029c26b849f093613f2053c05f015e17e406a87a6802b25745328071045a11841508299126a293c00a849d0b0a214c425879f014d03560008069000e202c2fc81f50b8610b2051c63d019a343c0ed402595a6226401280a2819b0004034802f041e001c09b89a68167024c27682f5079605aa040c13b000e000403480c5005e083c11680810cfe04dc0598db501ba299a059c2bf135102060008069005e2adc023c67b008d00be0038081019a324c0408007019a039400380d5010202cc4ae80e101fe1034009805f000201a435080fb126a293c14c85870e8e08b400a805b0542299401784eb0916147405787c91bb903fe07f895c81cb0354040895d01c203ec2c3873d000201a4116810901ca01da084c0d50102257407080ff000201a4003880b12ba03ec49a8a4f01660a6404085870e8e08b400a805b0542299401784eb08c2147438b81f50a4a20543e484d706fe21c467281d908062b544a5861904f22b1207fc0fb0b0e1cf4116863d01cb1d2446f886f1136148c53240e18e8e0004034835b1e4d02ce0408007019a02ae00389a707f602aa040c00100d2001c06a8081016619fc06d8a0710aa2efa06dc67f048902ce55b8a050cf6018420e83cf0f26111c41a82f10ad61b7a040c22d0276001c0008069018a03540598081125e2adc33d878903a6159c22940b3800201a400380db01c207e44d480b30b1e2efa070c007000201a455b839905f5036e0008069000e036c0fc8cc71351036e0008069156e19ec3a640d594320fa40008069000e3bd4062c7a1003a02a655b867b112615ac3a740978ca6025a03fc22d04720ae43c087790efa1b344128c950de203143a5405f8946017c10a80db000e017c00280d30aa60b7c08f8b4b040a0e7202fc0d500be1e8403f82a7000e00741c187c106ea0384098858d030901de33f821280bf0354770807701fe083c1e480e50cfe154402f407781520a8406a873d085e08b434883e302120e7c03b8ba50d9e225c44d838d162a230c02988288213035405483e3143203fc2178007023203b409181510222046c1e18108823700cc4544119841e0f240d681a7012605dc28f86c8821308b4054873d06f20c2434883c904860a843a3850f1812201c407880d0f2e2c545be87cf0f32) (ReplayFast.packedGroup 6 0x5540ad81d91c3e301c5608dfd026601b411c8dad0ef21a2c378404b8026128c003800f087213cc00180f9076e07944d3835d126a000456f804b17f60ca444a888f00da20440e087ff180e0eec1178689005234cc3a8404b962a2b7c00984f30a86000c07c83b703ca0de4116856f0b0215d43a8868900961f243e687d1159a1ffc4468499180e1bc46d1807f0eae04cc468404b95be004c2798543000603e41db81e506f208b4000800f000e05540ad81d91c3e04cc036818d0776232c408804b180d01be1fd80028013001c004400d8e7e085c13a83b88007128c0078003146e293c1d5802f0e560032017c493123900ae00f831e801b001c00e8b2113de0de41168455089e294c5be889707e228c2001c0070056000c5c4876503e1000e015802f000e01bc249800301020ef40064081940a1d94074400d80560034001800700de020404acd0f06890036003800f08721d9414e4003805601bc0038095000609fc50287651ae9000e017802b00de001c0408003012e025434480ad1cfa1e841a2841106f6004c1168c6f0f5a23cc27c8811103a12640064097812e08b204ac02b00de023624987508103124c2178a190e9e2efc3a884cf05f60294130817d087a09640d540038026001c001863d092620ea015cdef0055017e11780930609012e11c82b90f0e1dc2019c51f084202ca015c4051d8a001c017805f006602b43d0842f009600ac03280698c7a015677084cf014a01540fd820b007e02d428f840d059a05f41e940559016005402686a905a60c04049819b025d00ae11685ff076e191c01583771a6e0232015c6cf045a191c34885ff076e004c39e800f000e02c402a8749005622fc46588c115c62c543cf889918d211a46508e3b074a173c2e9839102a9012e003805f006602b43d0804b00ca18f40a48ee11016145c28a80a500d2013600a820304b6031a025c05f006624bc00380ad0f42269c770800706ba004c37385cd022500ce0178007045a00cc5038ab702da0ef400e8b2106f2061c2ff80d91ac100ce02f80070066012c762822d07121f7c1f18a19009a08b43ef8064809b0a6400381911566122412d880b012900ce02f80070066012e3d08049824a1002019c05f013e0064019863c807f07ec10585c70a3e02d416683eb060100ce017873d000e08b41f180490066012c01f89fa8093004c11686910caa0d4c1a3824307861cf41bc8309009215cc2bf8081181203b401f80a1009e0134028844c814308b47018075002601242bf83c30e7a0de41848163102a1fb43aa8657074a08d2040c73d100e020456f8376809308b432a869104860f0c024829b0fda0aaa04fc3890026017c003819107c6122412d8a19018e145c2e6828708a5022e0fd85c68103004c1168807101a2c5456a876719361cca024c3bd0e7a0de4184822d0caa090c34880490e920a6c07780fd11be20543f6889b0eaa195c53983a2805f37bc0408345085e017c017895f12861cf411688f50bfe001c15887a112ba0f043ef86910c8e01543a483e30ade05446ed8952805f0d1402f8005040e001c00982b1011600bc3d0809f134e0f4441e85cd1dc20f9c0028207002a147c12d8093081a20e40d1409f8f42001c10383e70406001411682990fbe064455983e304b6202c50c8095818e1034169818505fe21a404a826e810301bc040895d0b920aea040c06f092600142688a9680df1d1c007800715160fb43a78893013d01a60fd820b016a147c1b74037806e110202fc00f02b900fe2a38ddb0a6615bc22d813c805f28140028942801f00fc00c863d000e00fc00e8b2100de017c1f080810a1e0004034803f0eca08b4009805f0a7e00bc0078655000e00745908c8b08ce01bc0f282430afa04141e1883f111637f422787c90106285c2588d091b5a109c47588c1160e040c3798811066a136c604841a80bf001c01f801d164201bc77a850f000201a401f805f0eca001c00e8b2100de0414009857d045a00bc007824305aa0c42037c03f0e5601ba045c14512bd01be009850f005e003c1168007007e0074590806f1b6a020400080690eca001c3a78cc704ca03da040c22d0026143c017800f000e00fc00e82f9164101be0378c7f007d01be003803f003a2c84287800100d2017c0378013005e003c1da8da080df1d944498a190e9e0b540ce405f807e00bc002895e807f00bc55b800100d2001c01f8497156500fe01f801300be08b46b78a6480bf001c4e480130a1e00bc007822d1c5600fe00382b10f42017c4ae800100d200fc23e8ef4807f00bc55b800705621e84009850f001e017c527822d140a000403481bb00162acc49a803e80bf143c00382b10f42004c017800f126a293c116805f0586299202fc0130a1e00bc007822d12ba00040348ab7000e0ac43d0805f1e56041c559865508fa286449a8a4f109623044758415010215c42bc8a650a7a1184279849d054a01bc6d68d78810300bc55b895d000e143c000806905621e84009800f00be3cac23e8a1911d610540838ab30826222c425822d0caa24d4532853d08c213cc2f380bd0939017e4ae850f000201a41038013005e003c00382b117361e8455b8935149e08b402f8a0508fa041c50c8ab306f6195404085710af2022c566889917260e4c07a814e8117004c3f688eb0826105404584410806))) (q (q (ReplayFast.packedGroup 6 0xd1453284f30c9a1b3c37389350a1e10bc044856f0052079450e8465084e1e44194888900da2b7c58a8c93026a009a014c345011203d47b08487006a12dc1ae80fb01fe010406a40098f420004559876901e20fdc0404001868a2adc5328011000230dc34487a107f21b9c2e683fb019d000655b87a107f22acc55b87a104c62acc405800b0022299429e8ab70af61e8428783fb07c62864004803f0052107409e88350002031a014c34512ba29944d38071007e1e8428786f5140a1104236805f0a3d009e0f38772801318f41b5800880232e245458345004e00a43d0801100761b9c50289a71e56343c05d8a19011234cc1698ecd097e041201dc439004d0046545804d152e034c1f28055021a03ac06c803b002234ca01dc5490ea20244022852f06d201ec01d8b7e80ab152421b882d038a34cc76680b4809b0d1407a808d074e0d7407d80d5014e0bfc04d805901b500a601383ef00521e844ae8a65151628144d3804d07ee01fc21c404d95161d1c0468423023500a61f78027009a1e844ae8a8b140a079407380bb14ca2a5c044835d01f615bc6998bfb005203fc4448a190a4e021a026c0270f422a2c05d808c804f030c0348027040e2adc3d08a8b140a269c1f383b507f201545598095152e28642a4804d076202bc2548185095901a601380c315160d1403486e70b9a24d45278ab712ba1e8450289a70e7a1dfc0878b191432130c045845280d32adc3d083f900d1009e0138a8a801303ec31e800900dd009e3d08e8d004d01162a480450a5e04a4056811d0169009e013807d0dce17341e8820707ce1444222862706d2073c0e68079034e068c244809c80fb009c3d0863d00122adc1a2836b040e1c740c7807b0a3e3b82013c7a1004e3a3437385cd156e0fe477080fb06ba01742678447014a147c02680930179017607d81e300ba064c44140278f423a34004863d0f4206541a2836b001602dc07d8305004e0bfc049805900fa0ada040c74f0e9a09940404073868a033455980670efe286403980b301421d447b08ecd097e041416d8121072d039e066863c807b039c01e40e1868a1cf41078a051e56025458c8a190806038424f849b018e03a4422834305a603dc08a811281c3038408c80e8821f08c41a241079c920d12012c7a112ba28141a2827d06f2193c1e1820f0e7a2c643bf84031432110419685c7004a1fc40bb849f093608bc1e980c705de02f201ec17d020e00f40d340b3895e04c2030c10f072d00e61ca8397021e02ca000c41d00c22ecc0b3820102f6171c01c8001025904f620e8350827319ec1cc80a10e9904c60be88630729038600a8025022a0b3c07082fe825f2acc03b824a805700ac35641278cf603c2037c00b00dd009619b851f0049049620f8198803f007c266803482470efc34c8b1c80e701cc001411f81da000a08ec29f03fe050c2e2818103a904660be826100bb082c0fd851f00b9035e06b817d100901be03780410609034e24984d0811b124c044407f8e8e03d404480d3011a15bc03f402381ea038c08c802282371e84559850f134e0bcc112823b067a35b460d8178823303d402b875108ae14b43c74009801218f2064c0c905f9044e0bf82fe821308ec6b3410782fa06a2067cee1007e114a000c0cf000104161ed800080af015c000410386920002011c023000103fe189800081f7097400040f990ba000207bc5f1000103d61b0800081e7099c00040f1905e0002074c1cb0001039616c800081c722d400040e184aa0002044c0890001037e428800081bb2cfc00040db88ba000206cc2510001035645c800081a3363400040cd8646000205fc7a3000102f6339800081730c5c00040b78d46000201ac035000102ce7ef8000805b00b400040b19e460002057cba9000102b67978000815711cc00040a990c20002053ce910001028e704800081432eb4000409f9242000204bcb410001024647380008103318c000406f90420002025cbf3000100ee311800080571af4000402788ea000200fc62b0001004e3168000801f18cc000400b86be0002004c66b0001001e3368000800721ec000c007001e128c0008a37149e000c3b280131aea224c01080170055000e0008a4f000e0074590806f14a500066f7800f02ba000c00487a10002002c1fd8a068017281425180070eca00ec040400180121e8400084a3000e002c3b28d751126004c00dc021002e007c00d40138946001c35c85a5179d002e00183fb1465000611680010bfe00243d084a30006003c009893500160ed4121864b07f62adc21c82c7172e1b3c07c88ad114a22ac01387f5113222442798bb70c3a12440c5400b8002128c00389a706ba002c211804b12ba12ec54b8549069603ac086824d1d2a0b4402c8d3301bd012e11680010946002c00784390c8e004c49a80090f42000c0a581e5076e03e40488a1914ca0a3402587c7100e222445f84b11c3e301c6fe8ac11b5204cc11c868b0ef102460df8002801700243d08e8d0005000676c80090f4201bc00583b503b628cc00384a30eca35d400280010006004c5df8cc7069a0ccc2b780f700ff0794238400b80121e840018ef5125e001c4d385150016257407580f08017000c00487a101f20edc00981e50946003c0378ab70872002c49a822d052a02442a184f300961f1c4038889117e) (ReplayFast.packedGroup 6 0x2e1a2864f04fa1b3c000800b001a003c00e8765067a1d346bc8689117e232c56f8ae3120a1fd40af863b1f7a1c8464684170e521d7c4a9400f868a000413e86cf12ba01cc1de8a1d1516008c19e83a91af100361a2864f04fa2adc4af801d077a01c419e82ac80170d14000842f14ce01ac4a680b101a23ba43bf80a3044228640c184ab00860e52004c0010096051a003c00301ce05b2001c001000a3b141a280070006193c36780010012002c11780f30d320cf437988cb0fea10a409d400b872a0002004c345000228c448b80111299001600280e48007000c3a3800900ca2acc1ad8362801301dc000801d1566000400580f306c9001e00380011062051a003c0030002019c0a3867f013d000e001800d00020c64001c01307fa000c00985830012001c000801d056228140f283bd023e0302001c01307fa004c00480070002007407983071566002c4058a9705fe0c1405f800105620ef4079801d00ae038c457800f00060b3c29580ed14322f4404387c680270d1400380090ca20a6439e8001002a1b3c0098699077e30dc45f8ae31d8a057c3f180530246043c2b7895d12a625440ba8dda80270d143738001003a03cc25b80130d1230dc024815c802b00040328038801b0ff40858000801300241fe80df000100260008061005a0e52003c00113e6001c171834513e6003448b8a31000200244a6401184620074532400d8002012c4ca40078002001c4a681171696028c1ce804309c9001e1a28007132a245c5188001001329941ec82310039001e000809716a2018468a4001800e001400040078276007c006800116420024003801100c6000459080150786042411d87ed159a1cac1e18a071532301c080820915190056000867f1352291406e4011801205a400040098002001c0938a3300022c841fd8001000e049c51980011642001c33f83e3001100360008b21000e00341fc806314cd003600080071642049c53383fb068a001c4a6800107b219fc10781f1026e27cc74089951a1e00261348d4e800f001c0008b2107ee000459083f9146600043b2874f01a23ba4132801a800f00047198001003e0084004872b0002006451983451cfa150c0008b210c9a13cc367873d002a0fec003802500e20034008886d0af630dc59e868d004e013c028890906f235a2013c3450a861b3c76d82c9118235e2008c345002a003439e85430c9a28dc48f89f906720de4184813300221f1c3f58807010610a403a8232801b0d1439e85430c9a13cc3678101146e247c4fc833906f20c2409a800d0c0a1a341b68b04804b0d1439e854309e61b3c4c588fd1322266c080857b186e2cf434685bd0b761ccc012808513321d2c1418030804b07bc0368328800f001c16040218002002400f894d0e560004590842f00420fe41fb8a670c061d3c0688ee904ca0882010c3451462245c73e8a5913e600045908379020214fc00c8a6709de1cf41fd83e31a9e001c4ca827d05120c2458c84190e5a1c4442384810fc622b4452881d107e08ac75a401f80ca0002004c0010e560004590800907ee0024000872916420fe40178a98801300043948b2100120fec54c80198eca03c2004c345000200643948a95164227ec1bc808d15321cf452d864d12a628ec49185431cfa28440048007133a2c641848339083204cc00a80110f8e1fac0418355085100461a2827d0d9e0de457180110c0a2c1200ac3450e7a181c34b823711c100461a2890500223b6c12087f0800f0d14003835d01f6017407c8441057a0164064851e80130d14046800116422a6450889230c9a1cf436789fb01da03f407783910012267421487eb0fda2b8c58a8ae9160a11bc303870c80130d14003835d01f60174004803701f2110405c825b064a008414b400d826603f40a680110f8e1fac444843f001900461a286cf15c62c5413b846f0ef100065c4800100221e8400a82f3002a049c7464015808e2adc1fc8047156e0054070805a802b2acc03b804704962ada008cb890002004409c8ab6802328144ae87a1149e24d40008011134e2a5c00f801507f6043c012401f92ba082437a40158f42000409740118f42000400883fb041d004654b834500021e841fd801107c62864162835d01f600540198327093603a200ac001002a127c24d81b8802b03ec1ae84cf002a00f40748877060a22bc04c884480230fec2a28ee107920fe40654009815602a410181110949000600880010f42002454b80270e620d14532853d003e13cc32686cf140a00d41fb8028806b0d1419e8f2b04fa1bdc4c982e880530d140a58a6509e619343678935085e00a42b7803511e223bc44887ff0bce340c37b86d70b7a0d043bb4035868a1b9c01484870a063d844d38207152e041c50c8125097e041416d811504020da461d808f041a09b2014c345134e081c5328a970d9e1d4434480a11b5222fc58a8107143205f408e856d0c4e16e47848440803f2a5c39883450a1e1b9c014808901ea00d414c84b7003d00d61a2808901ea269c1ae80fb01aa0bfc26a805901b60acc03c809a804f2e241a28a6500221e84004895d0002143c37a8e7d004e0fdc32686cf149e24d401a856f1ec219e40d282e6806b0d14502800114ca00443d0800912ba143c37a8e7d004e0fdc2af8a970ea21a240508da9117e021c06b8a18804f)) (q (ReplayFast.packedGroup 1 0x9f4005813b018a0ef419e800d03d61fac56f86631432101409c80470cf600ac3f2839902060e5c0688017025500362178a6700d600ac1cc80d10441) (ReplayFast.packedGroup 0 0x128c000872b1712000600180050001000e7628345000e000c00083890012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h30 h43 h58 h60 h63 h64 h92 h100 h122 h123
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z791,Z4045,Z791,Z791⟩,(R u30 Z1525 30),(R u57 Z2493 57)⟩,⟨⟨Z247,Z3752,Z247,Z247⟩,⟨Z932,(R Z4132 u43 43),Z932,Z932⟩,(R Z1787 u43 43),Z2722⟩,⟨⟨Z456,Z3901,Z456,Z456⟩,(R Z1126 u94 94),Z2057,Z2890⟩,⟨⟨Z641,Z3976,Z641,Z641⟩,(R u57 Z1248 57),Z2344,Z3319⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,Z4070,Z811,Z811⟩,Z1582,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z304 7),Z3783,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z976,(R Z4150 u60 60),Z976,Z976⟩,(R u37 Z1875 37),Z2776⟩,⟨⟨Z483,Z3922,Z483,Z483⟩,(R u71 Z1169 71),(R Z2141 u58 58),(R u57 Z2927 57)⟩,⟨⟨Z693,Z3993,Z693,Z693⟩,Z1346,Z2370,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z878,Z4090,Z878,Z878⟩,(R (R Z1653 u92 92) u94 94),(R u123 Z2629 123)⟩,⟨⟨(R u7 Z341 7),Z3827,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1024,(R u37 Z1913 37),Z2798⟩,⟨⟨Z525,Z3942,Z525,Z525⟩,Z1198,Z2238,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z728,Z4011,Z728,Z728⟩,Z1406,Z2409,Z3424⟩⟩,⟨⟨⟨Z153,Z3689,Z153,Z153⟩,⟨Z905,(R Z4109 u100 100),Z905,Z905⟩,Z1726,Z2677⟩,⟨⟨(R u1 Z398 1),Z3877,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1076,(R u37 (R u7 Z1974 7) 37),(R Z2853 u127 127)⟩,⟨⟨Z583,Z3960,Z583,Z583⟩,Z1221,Z2276,Z3301⟩,⟨⟨Z769,Z4028,Z769,Z769⟩,(R u30 Z1506 30),(R Z2456 u64 64),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3564,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z797,Z4050,Z797,Z797⟩,(R u63 Z1560 63),(R u57 Z2506 57)⟩,⟨⟨Z266,Z3758,Z266,Z266⟩,⟨Z944,Z4136,Z944,Z944⟩,Z1822,Z2753⟩,⟨⟨Z467,Z3905,Z467,Z467⟩,(R u7 Z1135 7),(R u57 Z2070 57),Z2901⟩,⟨⟨Z652,Z3981,Z652,Z652⟩,Z1288,Z2351,Z3324⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3610,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),Z4074,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1591,Z2586⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3789,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z992,(R Z4155 u60 60),Z992,Z992⟩,(R u101 Z1892 101),Z2783⟩,⟨⟨Z487,Z3926,Z487,Z487⟩,(R u71 Z1175 71),Z2156,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R Z702 u94 94),Z3997,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1364 u59 59),Z2374,Z3372⟩⟩,⟨⟨⟨Z87,Z3652,Z87,Z87⟩,⟨Z884,Z4094,Z884,Z884⟩,(R Z1657 u92 92),Z2650⟩,⟨⟨(R u71 Z361 71),Z3831,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1044 u5 5),(R u101 Z1933 101),Z2806⟩,⟨⟨Z545,Z3946,Z545,Z545⟩,Z1202,Z2253,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z740 71),Z4015,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1473,(R Z2433 u127 127),Z3433⟩⟩,⟨⟨⟨Z157,Z3703,Z157,Z157⟩,⟨Z909,Z4114,Z909,Z909⟩,Z1730,Z2684⟩,⟨⟨(R u65 Z424 65),Z3881,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u30 Z1094 30),(R u101 (R u71 Z2000 71) 101),Z2862⟩,⟨⟨(R Z596 u92 92),Z3964,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1225,(R u101 Z2304 101),Z3305⟩,⟨⟨Z773,Z4032,Z773,Z773⟩,(R u30 Z1510 30),Z2465,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z801,(R Z4057 u43 43),Z801,Z801⟩,(R u63 Z1566 63),Z2548⟩,⟨⟨Z285,Z3762,Z285,Z285⟩,⟨Z958,(R Z4141 u43 43),Z958,Z958⟩,Z1833,Z2764⟩,⟨⟨Z473,Z3912,Z473,Z473⟩,(R u7 Z1146 7),Z2122,Z2908⟩,⟨⟨Z679,Z3985,Z679,Z679⟩,(R u30 Z1305 30),Z2359,Z3330⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z865,(R Z4079 u100 100),Z865,Z865⟩,(R u30 Z1608 30),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z330 71),Z3801,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1006,Z4160,Z1006,Z1006⟩,(R u101 (R Z1904 u69 69) 101),Z2790⟩,⟨⟨Z494,Z3931,Z494,Z494⟩,Z1186,(R (R Z2166 u105 105) u122 122),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u7 Z710 7),Z4002,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1388 u89 89) u92 92),Z2378,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3658,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,(R Z4098 u60 60),Z894,Z894⟩,(R u37 (R u1 Z1672 1) 37),Z2657⟩,⟨⟨(R u71 Z366 71),Z3854,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1056,(R u101 Z1938 101),Z2813⟩,⟨⟨Z557,Z3951,Z557,Z557⟩,Z1209,Z2261,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z749 71),Z4020,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2437,Z3439⟩⟩,⟨⟨⟨Z161,Z3712,Z161,Z161⟩,⟨Z917,Z4118,Z917,Z917⟩,Z1755,(R Z2694 u100 100)⟩,⟨⟨Z444,Z3885,Z444,Z444⟩,Z1106,Z2025,(R Z2880 u64 64)⟩,⟨⟨(R Z620 u5 5),(R Z3968 u100 100),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1229,Z2330,Z3309⟩,⟨⟨Z777,Z4037,Z777,Z777⟩,(R u30 Z1514 30),Z2479,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z806,(R Z4062 u60 60),Z806,Z806⟩,(R u63 Z1572 63),(R Z2562 u58 58)⟩,⟨⟨Z293,Z3776,Z293,Z293⟩,⟨Z970,(R Z4145 u43 43),Z970,Z970⟩,Z1842,Z2768⟩,⟨⟨Z479,(R Z3916 u100 100),Z479,Z479⟩,(R u71 Z1161 71),Z2132,(R u57 Z2923 57)⟩,⟨⟨Z685,Z3989,Z685,Z685⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2366,Z3335⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z873,Z4086,Z873,Z873⟩,(R Z1631 u64 64),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z335 7),Z3820,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1020 u92 92),(R u37 Z1908 37),Z2794⟩,⟨⟨(R Z515 u43 43),Z3936,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1193,(R Z2218 u105 105),(R u123 Z3086 123)⟩,⟨⟨(R u7 Z720 7),Z4007,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1399,Z2382,Z3392⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3666,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z901,(R Z4105 u100 100),Z901,Z901⟩,(R u101 (R u65 Z1698 65) 101),Z2666⟩,⟨⟨(R u71 Z370 71),Z3873,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1064,Z1957,(R u63 Z2824 63)⟩,⟨⟨Z571,Z3955,Z571,Z571⟩,Z1215,(R Z2271 u100 100),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z759,Z4024,Z759,Z759⟩,(R u30 Z1502 30),Z2444,Z3452⟩⟩,⟨⟨⟨Z181,Z3735,Z181,Z181⟩,⟨Z922,Z4125,Z922,Z922⟩,(R Z1760 u100 100),Z2700⟩,⟨⟨Z452,Z3897,Z452,Z452⟩,Z1115,Z2031,(R Z2885 u64 64)⟩,⟨⟨Z629,(R Z3972 u43 43),Z629,Z629⟩,(R u57 Z1239 57),Z2340,(R Z3313 u127 127)⟩,⟨⟨Z785,Z4041,Z785,Z785⟩,(R u30 Z1518 30),Z2485,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z794,Z4046,Z794,Z794⟩,Z1553,(R u57 Z2497 57)⟩,⟨⟨Z259,Z3754,Z259,Z259⟩,⟨Z935,Z4133,Z935,Z935⟩,(R Z1791 u43 43),(R u101 Z2729 101)⟩,⟨⟨Z458,Z3902,Z458,Z458⟩,(R Z1127 u94 94),(R Z2058 u100 100),Z2896⟩,⟨⟨Z644,(R Z3977 u60 60),Z644,Z644⟩,(R u57 Z1250 57),Z2345,Z3321⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3599,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z814 1),(R Z4071 u43 43),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1584,Z2579⟩,⟨⟨(R u7 Z305 7),Z3784,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z986,Z4151,Z986,Z986⟩,(R u37 (R Z1888 u5 5) 37),Z2777⟩,⟨⟨Z484,(R Z3923 u43 43),Z484,Z484⟩,(R u71 Z1171 71),(R Z2142 u58 58),(R u57 Z2928 57)⟩,⟨⟨(R Z699 u94 94),Z3994,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1347,Z2371,Z3352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z879,Z4091,Z879,Z879⟩,(R (R Z1654 u92 92) u94 94),(R u123 Z2638 123)⟩,⟨⟨(R u7 Z343 7),Z3828,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1028,(R u37 Z1915 37),Z2799⟩,⟨⟨Z526,Z3943,Z526,Z526⟩,Z1199,Z2241,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u71 Z733 71),Z4012,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1408,Z2415,Z3425⟩⟩,⟨⟨⟨Z154,Z3690,Z154,Z154⟩,⟨Z906,(R Z4110 u100 100),Z906,Z906⟩,Z1727,Z2678⟩,⟨⟨Z410,Z3878,Z410,Z410⟩,Z1077,(R u101 (R u71 Z1988 71) 101),(R Z2857 u127 127)⟩,⟨⟨Z590,Z3961,Z590,Z590⟩,Z1222,(R u37 Z2278 37),Z3302⟩,⟨⟨Z770,Z4029,Z770,Z770⟩,(R u30 Z1507 30),(R Z2458 u64 64),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z798,Z4052,Z798,Z798⟩,(R u63 Z1562 63),Z2541⟩,⟨⟨(R Z269 u5 5),Z3759,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z947,(R Z4137 u60 60),Z947,Z947⟩,Z1825,Z2754⟩,⟨⟨Z469,Z3906,Z469,Z469⟩,(R u7 Z1137 7),(R u57 Z2074 57),Z2904⟩,⟨⟨(R u30 Z664 30),Z3982,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u30 Z1293 30),Z2353,Z3325⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z4075,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1604 u127 127),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z320 71),Z3791,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z994,Z4156,Z994,Z994⟩,(R u101 Z1898 101),Z2784⟩,⟨⟨Z488,Z3927,Z488,Z488⟩,Z1177,Z2158,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R Z703 u94 94),Z3999,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1365 u59 59),Z2375,Z3380⟩⟩,⟨⟨⟨Z88,Z3653,Z88,Z88⟩,⟨Z887,Z4095,Z887,Z887⟩,(R (R Z1658 u92 92) u94 94),Z2651⟩,⟨⟨(R u71 Z362 71),Z3832,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1046 u5 5),(R u101 Z1934 101),Z2807⟩,⟨⟨Z546,Z3947,Z546,Z546⟩,Z1203,Z2255,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z742 71),Z4017,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1487,(R Z2434 u127 127),Z3434⟩⟩,⟨⟨⟨Z158,Z3707,Z158,Z158⟩,⟨Z910,Z4115,Z910,Z910⟩,Z1732,Z2686⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3882,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1099,Z2011,Z2863⟩,⟨⟨(R Z597 u92 92),Z3965,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1226,(R u101 Z2311 101),Z3306⟩,⟨⟨Z774,Z4034,Z774,Z774⟩,(R u30 Z1511 30),Z2474,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z802,Z4058,Z802,Z802⟩,(R u63 Z1568 63),Z2551⟩,⟨⟨Z287,Z3763,Z287,Z287⟩,⟨Z966,(R Z4142 u43 43),Z966,Z966⟩,Z1837,Z2765⟩,⟨⟨Z476,Z3913,Z476,Z476⟩,(R u7 Z1148 7),Z2124,Z2909⟩,⟨⟨Z680,Z3986,Z680,Z680⟩,(R Z1312 u58 58),Z2361,Z3331⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z866,(R Z4080 u100 100),Z866,Z866⟩,(R u30 Z1609 30),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z331 71),Z3803,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1017 u92 92),(R Z4162 u60 60),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1905,Z2791⟩,⟨⟨Z496,Z3932,Z496,Z496⟩,Z1187,(R (R Z2167 u105 105) u122 122),(R (R u123 Z3050 123) u127 127)⟩,⟨⟨(R u7 Z713 7),Z4003,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1395,Z2379,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3660,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z4099,Z895,Z895⟩,(R u37 (R u1 Z1677 1) 37),Z2659⟩,⟨⟨(R u71 Z367 71),Z3861,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1058,(R u101 Z1939 101),(R u63 Z2815 63)⟩,⟨⟨Z564,(R Z3952 u43 43),Z564,Z564⟩,Z1210,Z2262,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u71 Z751 71),Z4021,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1497 u94 94) u125 125),Z2439,Z3443⟩⟩,⟨⟨⟨Z163,Z3713,Z163,Z163⟩,⟨Z918,Z4120,Z918,Z918⟩,Z1757,(R Z2696 u100 100)⟩,⟨⟨Z447,Z3886,Z447,Z447⟩,Z1109,Z2028,(R Z2881 u64 64)⟩,⟨⟨(R Z621 u5 5),Z3969,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1231,Z2332,Z3310⟩,⟨⟨Z778,(R Z4038 u100 100),Z778,Z778⟩,(R u30 Z1515 30),Z2482,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z807,Z4063,Z807,Z807⟩,Z1574,(R Z2563 u58 58)⟩,⟨⟨(R Z295 u69 69),Z3778,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z971,Z4147,Z971,Z971⟩,Z1843,Z2770⟩,⟨⟨Z480,Z3919,Z480,Z480⟩,(R u71 Z1163 71),Z2135,(R u57 Z2924 57)⟩,⟨⟨Z687,Z3990,Z687,Z687⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2367,Z3337⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z875,(R Z4087 u43 43),Z875,Z875⟩,Z1641,(R Z2616 u59 59)⟩,⟨⟨(R u7 Z338 7),Z3823,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1021 u92 92),(R u37 Z1909 37),Z2795⟩,⟨⟨(R Z519 u43 43),Z3939,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1194,Z2223,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u7 Z722 7),Z4008,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1400,(R u63 Z2385 63),Z3395⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3668,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,(R (R Z4106 u43 43) u100 100),Z902,Z902⟩,Z1712,(R Z2671 u60 60)⟩,⟨⟨Z386,Z3874,Z386,Z386⟩,Z1067,(R u37 (R u7 Z1962 7) 37),Z2829⟩,⟨⟨Z572,Z3956,Z572,Z572⟩,Z1217,(R Z2273 u100 100),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z764,Z4025,Z764,Z764⟩,(R u30 Z1503 30),Z2446,Z3458⟩⟩,⟨⟨⟨Z184,Z3739,Z184,Z184⟩,⟨Z924,(R Z4126 u60 60),Z924,Z924⟩,(R Z1761 u100 100),(R u37 Z2703 37)⟩,⟨⟨Z453,Z3898,Z453,Z453⟩,Z1121,Z2033,Z2886⟩,⟨⟨Z631,Z3973,Z631,Z631⟩,(R u57 Z1242 57),Z2341,(R Z3314 u127 127)⟩,⟨⟨Z787,(R Z4042 u43 43),Z787,Z787⟩,(R u30 Z1519 30),Z2486,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z795,(R Z4047 u60 60),Z795,Z795⟩,Z1554,(R u57 Z2499 57)⟩,⟨⟨Z263,Z3756,Z263,Z263⟩,⟨Z940,Z4134,Z940,Z940⟩,(R Z1814 u100 100),(R u101 Z2736 101)⟩,⟨⟨Z459,Z3903,Z459,Z459⟩,(R Z1128 u94 94),(R Z2059 u100 100),Z2897⟩,⟨⟨(R Z647 u69 69),Z3978,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u57 Z1251 57),Z2346,Z3322⟩⟩,⟨⟨⟨Z35,Z3602,Z35,Z35⟩,⟨(R u1 Z817 1),Z4072,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1585,Z2580⟩,⟨⟨(R u7 Z306 7),Z3786,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z987,Z4153,Z987,Z987⟩,(R u101 Z1890 101),Z2780⟩,⟨⟨Z485,(R Z3924 u43 43),Z485,Z485⟩,(R u71 Z1172 71),(R Z2143 u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z700,Z3995,Z700,Z700⟩,Z1358,Z2372,Z3353⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z880,Z4092,Z880,Z880⟩,(R (R Z1655 u92 92) u94 94),Z2647⟩,⟨⟨(R u7 Z344 7),Z3829,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1032,Z1931,Z2802⟩,⟨⟨Z540,Z3944,Z540,Z540⟩,Z1200,Z2250,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u71 Z736 71),Z4013,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1411,Z2421,Z3427⟩⟩,⟨⟨⟨Z155,Z3696,Z155,Z155⟩,⟨Z907,(R (R Z4111 u60 60) u100 100),Z907,Z907⟩,Z1728,Z2680⟩,⟨⟨(R u65 Z415 65),Z3879,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u30 Z1087 30),(R u101 (R u71 Z1997 71) 101),(R Z2858 u127 127)⟩,⟨⟨(R Z593 u92 92),Z3962,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1223,(R u37 Z2291 37),Z3303⟩,⟨⟨Z771,Z4030,Z771,Z771⟩,(R u30 Z1508 30),(R Z2460 u64 64),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z799,(R Z4053 u100 100),Z799,Z799⟩,(R u63 Z1563 63),Z2544⟩,⟨⟨(R Z270 u5 5),Z3760,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z950,Z4138,Z950,Z950⟩,Z1830,Z2755⟩,⟨⟨Z470,Z3908,Z470,Z470⟩,(R u7 Z1139 7),(R Z2086 u43 43),Z2906⟩,⟨⟨(R u30 Z671 30),Z3983,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u30 Z1300 30),Z2356,Z3327⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z4076 u60 60),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R Z1605 u127 127),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z321 71),Z3792,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z995,Z4158,Z995,Z995⟩,(R u101 Z1899 101),Z2786⟩,⟨⟨Z490,Z3928,Z490,Z490⟩,Z1182,Z2161,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R Z704 u94 94),Z4000,(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1366 u59 59),Z2376,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3654,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z891,Z4096,Z891,Z891⟩,Z1659,Z2653⟩,⟨⟨(R u71 Z363 71),Z3833,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1051,(R u101 Z1936 101),(R u63 Z2808 63)⟩,⟨⟨Z547,(R Z3948 u100 100),Z547,Z547⟩,Z1205,Z2256,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z745 71),Z4018,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1494 u89 89) u94 94),Z2435,Z3436⟩⟩,⟨⟨⟨Z159,Z3708,Z159,Z159⟩,⟨Z913,(R Z4116 u43 43),Z913,Z913⟩,Z1734,Z2688⟩,⟨⟨Z440,Z3883,Z440,Z440⟩,Z1103,Z2022,Z2869⟩,⟨⟨(R Z598 u92 92),Z3966,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1227,(R (R Z2325 u105 105) u125 125),Z3307⟩,⟨⟨Z775,Z4035,Z775,Z775⟩,(R u30 Z1512 30),Z2475,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z803,Z4059,Z803,Z803⟩,(R u63 Z1569 63),Z2557⟩,⟨⟨Z290,Z3764,Z290,Z290⟩,⟨Z968,(R Z4143 u43 43),Z968,Z968⟩,Z1839,Z2766⟩,⟨⟨Z477,Z3914,Z477,Z477⟩,(R u7 Z1149 7),Z2126,Z2910⟩,⟨⟨Z682,(R Z3987 u100 100),Z682,Z682⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2362,Z3332⟩⟩,⟨⟨⟨Z61,Z3618,Z61,Z61⟩,⟨Z868,Z4083,Z868,Z868⟩,(R u30 Z1617 30),(R Z2593 u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3811,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1018 u92 92),Z4163,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u37 Z1906 37),Z2792⟩,⟨⟨Z499,(R Z3933 u60 60),Z499,Z499⟩,Z1189,(R (R Z2168 u105 105) u122 122),(R u123 Z3083 123)⟩,⟨⟨(R u7 Z714 7),Z4004,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1396,Z2380,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z4100,Z897,Z897⟩,(R u37 (R u1 Z1678 1) 37),Z2660⟩,⟨⟨(R u71 Z368 71),Z3866,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1060,(R u101 Z1940 101),(R u63 Z2817 63)⟩,⟨⟨Z569,Z3953,Z569,Z569⟩,Z1212,Z2265,(R u63 Z3225 63)⟩,⟨⟨Z754,(R Z4022 u100 100),Z754,Z754⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2440,Z3445⟩⟩,⟨⟨⟨Z164,Z3715,Z164,Z164⟩,⟨Z919,Z4121,Z919,Z919⟩,Z1758,(R Z2697 u100 100)⟩,⟨⟨Z450,Z3895,Z450,Z450⟩,Z1112,Z2029,(R Z2883 u64 64)⟩,⟨⟨(R Z623 u5 5),Z3970,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1232,Z2333,(R Z3311 u127 127)⟩,⟨⟨Z779,Z4039,Z779,Z779⟩,(R u30 Z1516 30),Z2483,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z809,Z4066,Z809,Z809⟩,Z1580,(R Z2565 u58 58)⟩,⟨⟨(R Z296 u69 69),Z3780,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z973,Z4148,Z973,Z973⟩,Z1844,Z2771⟩,⟨⟨Z481,Z3920,Z481,Z481⟩,(R u71 Z1165 71),(R Z2138 u58 58),(R u57 Z2925 57)⟩,⟨⟨Z689,(R Z3991 u43 43),Z689,Z689⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2368,Z3338⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z876,(R Z4088 u43 43),Z876,Z876⟩,Z1642,(R Z2618 u59 59)⟩,⟨⟨(R u7 Z339 7),Z3824,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1022 u92 92),(R u37 Z1910 37),Z2796⟩,⟨⟨Z520,Z3940,Z520,Z520⟩,Z1195,Z2234,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u7 Z723 7),(R Z4009 u43 43),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1402,(R u63 Z2392 63),Z3401⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,⟨Z903,(R Z4107 u100 100),Z903,Z903⟩,Z1723,Z2674⟩,⟨⟨Z387,Z3875,Z387,Z387⟩,(R Z1072 u69 69),(R u37 (R u7 Z1971 7) 37),Z2833⟩,⟨⟨Z579,(R Z3957 u60 60),Z579,Z579⟩,Z1219,(R Z2274 u100 100),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z765,(R Z4026 u43 43),Z765,Z765⟩,(R u30 Z1504 30),Z2450,Z3467⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3746,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z926,(R Z4127 u60 60),Z926,Z926⟩,(R Z1762 u100 100),(R u37 Z2712 37)⟩,⟨⟨Z454,Z3899,Z454,Z454⟩,(R Z1123 u94 94),Z2034,Z2888⟩,⟨⟨Z635,Z3974,Z635,Z635⟩,(R u57 Z1244 57),Z2342,(R Z3315 u127 127)⟩,⟨⟨Z788,Z4043,Z788,Z788⟩,(R u30 Z1520 30),Z2487,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z796,Z4048,Z796,Z796⟩,(R u63 Z1557 63),(R u57 Z2503 57)⟩,⟨⟨Z264,Z3757,Z264,Z264⟩,⟨Z943,Z4135,Z943,Z943⟩,Z1819,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z460,Z3904,Z460,Z460⟩,Z1129,(R Z2060 u100 100),Z2898⟩,⟨⟨(R Z651 u69 69),Z3980,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u57 Z1254 57),Z2348,Z3323⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3604,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),Z4073,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1590,Z2583⟩,⟨⟨(R u7 Z314 7),Z3787,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z991,Z4154,Z991,Z991⟩,(R u101 Z1891 101),Z2781⟩,⟨⟨Z486,Z3925,Z486,Z486⟩,(R u71 Z1174 71),Z2154,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R Z701 u94 94),(R Z3996 u60 60),(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1363 u59 59),Z2373,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z882,Z4093,Z882,Z882⟩,(R Z1656 u94 94),Z2648⟩,⟨⟨Z360,Z3830,Z360,Z360⟩,Z1041,(R u101 Z1932 101),Z2804⟩,⟨⟨Z541,Z3945,Z541,Z541⟩,Z1201,Z2252,Z3158⟩,⟨⟨(R u71 Z739 71),(R Z4014 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1447,(R Z2432 u127 127),Z3432⟩⟩,⟨⟨⟨Z156,Z3701,Z156,Z156⟩,⟨Z908,(R Z4112 u100 100),Z908,Z908⟩,Z1729,Z2682⟩,⟨⟨(R u65 Z418 65),Z3880,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u30 Z1091 30),(R u101 (R u71 Z1999 71) 101),Z2859⟩,⟨⟨(R Z595 u92 92),Z3963,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1224,Z2299,Z3304⟩,⟨⟨Z772,(R Z4031 u60 60),Z772,Z772⟩,(R u30 Z1509 30),(R Z2461 u64 64),Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3569,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z800,Z4056,Z800,Z800⟩,Z1565,Z2547⟩,⟨⟨Z284,Z3761,Z284,Z284⟩,⟨Z952,(R Z4140 u43 43),Z952,Z952⟩,Z1831,Z2758⟩,⟨⟨Z472,Z3910,Z472,Z472⟩,(R u7 Z1145 7),Z2117,Z2907⟩,⟨⟨Z674,Z3984,Z674,Z674⟩,Z1302,Z2358,Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,Z4077,Z864,Z864⟩,Z1606,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z327 71),Z3795,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z996,(R Z4159 u60 60),Z996,Z996⟩,(R u101 Z1901 101),Z2788⟩,⟨⟨Z493,Z3930,Z493,Z493⟩,Z1183,(R (R Z2164 u105 105) u122 122),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z705,Z4001,Z705,Z705⟩,(R u123 Z1385 123),Z2377,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3656,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,(R Z4097 u60 60),Z892,Z892⟩,(R u37 (R u1 Z1666 1) 37),Z2654⟩,⟨⟨(R u71 Z365 71),Z3835,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1054,(R u101 Z1937 101),(R u63 Z2811 63)⟩,⟨⟨Z548,Z3949,Z548,Z548⟩,Z1206,Z2259,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z748 71),Z4019,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2436,Z3437⟩⟩,⟨⟨⟨Z160,Z3710,Z160,Z160⟩,⟨Z914,(R Z4117 u43 43),Z914,Z914⟩,Z1735,Z2691⟩,⟨⟨Z443,Z3884,Z443,Z443⟩,Z1105,Z2023,Z2875⟩,⟨⟨Z599,Z3967,Z599,Z599⟩,Z1228,Z2329,Z3308⟩,⟨⟨Z776,Z4036,Z776,Z776⟩,(R u30 Z1513 30),Z2476,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,Z4061,Z804,Z804⟩,(R u63 Z1571 63),Z2560⟩,⟨⟨Z291,Z3775,Z291,Z291⟩,⟨Z969,(R (R Z4144 u43 43) u60 60),Z969,Z969⟩,Z1840,Z2767⟩,⟨⟨Z478,(R Z3915 u100 100),Z478,Z478⟩,Z1151,Z2128,Z2911⟩,⟨⟨Z683,Z3988,Z683,Z683⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2365,Z3333⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z869,Z4085,Z869,Z869⟩,(R u30 Z1620 30),Z2594⟩,⟨⟨Z334,Z3816,Z334,Z334⟩,⟨Z1019,(R Z4165 u60 60),Z1019,Z1019⟩,(R u37 Z1907 37),Z2793⟩,⟨⟨Z505,(R Z3934 u60 60),Z505,Z505⟩,Z1191,(R Z2169 u122 122),(R u123 Z3084 123)⟩,⟨⟨(R u7 Z716 7),(R Z4005 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1397,Z2381,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,(R Z4104 u100 100),Z899,Z899⟩,(R u101 (R u65 Z1692 65) 101),Z2663⟩,⟨⟨(R u71 Z369 71),Z3868,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1062,(R u101 Z1941 101),(R u63 Z2821 63)⟩,⟨⟨Z570,Z3954,Z570,Z570⟩,Z1213,Z2268,(R u63 Z3231 63)⟩,⟨⟨Z758,Z4023,Z758,Z758⟩,(R u30 Z1501 30),Z2442,Z3446⟩⟩,⟨⟨⟨Z178,Z3733,Z178,Z178⟩,⟨Z921,Z4124,Z921,Z921⟩,(R Z1759 u100 100),(R Z2698 u100 100)⟩,⟨⟨Z451,Z3896,Z451,Z451⟩,Z1114,Z2030,(R Z2884 u64 64)⟩,⟨⟨Z628,Z3971,Z628,Z628⟩,Z1233,Z2335,(R Z3312 u127 127)⟩,⟨⟨Z782,Z4040,Z782,Z782⟩,(R u30 Z1517 30),Z2484,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z810,(R Z4067 u100 100),Z810,Z810⟩,Z1581,(R Z2566 u58 58)⟩,⟨⟨(R Z298 u69 69),Z3782,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z974,Z4149,Z974,Z974⟩,(R u37 Z1874 37),Z2772⟩,⟨⟨Z482,Z3921,Z482,Z482⟩,(R u71 Z1167 71),(R Z2140 u58 58),(R u57 Z2926 57)⟩,⟨⟨Z691,Z3992,Z691,Z691⟩,Z1341,Z2369,Z3339⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z877,Z4089,Z877,Z877⟩,Z1652,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z340 7),Z3826,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1023,(R u37 Z1911 37),Z2797⟩,⟨⟨Z523,Z3941,Z523,Z523⟩,Z1197,Z2236,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z725 7),Z4010,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1405,(R Z2404 u43 43),Z3408⟩⟩,⟨⟨⟨Z152,Z3674,Z152,Z152⟩,⟨Z904,(R Z4108 u100 100),Z904,Z904⟩,Z1724,Z2675⟩,⟨⟨(R u1 Z389 1),Z3876,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1973 7) 37),Z2839⟩,⟨⟨Z581,Z3958,Z581,Z581⟩,Z1220,(R Z2275 u100 100),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z768,Z4027,Z768,Z768⟩,(R u30 Z1505 30),Z2453,Z3469⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3749,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z928,Z4129,Z928,Z928⟩,Z1765,(R u37 Z2716 37)⟩,⟨⟨Z455,Z3900,Z455,Z455⟩,(R Z1124 u94 94),Z2051,Z2889⟩,⟨⟨Z637,Z3975,Z637,Z637⟩,(R u57 Z1245 57),Z2343,Z3317⟩,⟨⟨Z790,Z4044,Z790,Z790⟩,(R u30 Z1524 30),(R u57 Z2490 57),Z3540⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
