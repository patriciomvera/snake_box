import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2456916 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (lf 88255274414894044026257412) (lf 1613893) (lf 57731139264549)) (node (node (lf 3288604689) (lf 105565330604086) (lf 3288604689) (lf 3288604689)) (lf 1342130966160048171) (lf 14832738501) (lf 7315693613)) (node (lf 13745439023113) (lf 106114751766673) (lf 5973401685) (lf 16577781975)) (node (lf 12819095703) (lf 864792845361676440) (lf 123709890928797) (lf 3277077))) (node (node (node (lf 13221568645) (lf 1245208) (lf 13221568645) (lf 13221568645)) (lf 125906229436549) (lf 125908377247941) (lf 1892455)) (node (node (lf 5570224147) (lf 139650862661696) (lf 5570224147) (lf 5570224147)) (lf 3984712917445207425036) (lf 123159329734800) (lf 139654017663206)) (node (lf 972865490711134344) (lf 12282388627) (lf 6510288921) (lf 893021)) (node (lf 53330676293657) (lf 434221) (lf 69825364451359) (lf 3309867))) (node (node (node (lf 84122371432581) (lf 98967321215016) (lf 84122371432581) (lf 84122371432581)) (lf 127005338443943) (lf 44535120453701) (lf 7047274597)) (node (node (lf 46731190509573) (lf 126458199326806) (lf 46731190509573) (lf 46731190509573)) (lf 3288719399) (lf 51132995625029) (lf 2056437)) (node (lf 1286173) (lf 30239992635415) (lf 1008925627771322520) (lf 9445881521099197104318)) (node (lf 106113677861009) (lf 12953575583) (lf 53332689952801) (lf 3195205))) (node (node (node (lf 112710479093893) (lf 117659287601196) (lf 112710479093893) (lf 112710479093893)) (lf 26940786647049) (lf 181426532859980) (lf 128108407095464)) (node (lf 10256777044239291965458) (lf 16040452263) (lf 52232641372183) (lf 16443547829)) (node (lf 1302559) (lf 9076626847213796245654) (lf 53332555816989) (lf 3350935)) (node (lf 8338730055520019054755) (lf 4362592305) (lf 9445746397715736690848) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (lf 99517413499043) (lf 46734143692805) (lf 486445941139456068)) (node (node (lf 10805715085) (lf 123157516910646) (lf 10805715085) (lf 10805715085)) (lf 11611234467) (lf 14832738445) (lf 130307833233612)) (node (lf 396330512580509704) (lf 1466419) (lf 53332287348761) (lf 1040507)) (node (lf 1318945) (lf 16845725851) (lf 1008927827197329564) (lf 3326231))) (node (node (node (lf 882795696314450053) (lf 98966515908636) (lf 882795696314450053) (lf 882795696314450053)) (lf 30239321546787) (lf 1026932878649892996) (lf 4353927054535982596166)) (node (node (lf 945853788618670227) (lf 125357748158536) (lf 945853788618670227) (lf 945853788618670227)) (lf 95119232770189) (lf 5704933395) (lf 1007735)) (node (lf 972878685320454280) (lf 3557072917) (lf 119311441764505) (lf 69827243663423)) (node (lf 88521357631641) (lf 1564735) (lf 12913288357382577635358) (lf 3178813))) (node (node (node (lf 92919001391241) (lf 116559507521576) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 3837319128084159971396) (lf 7047274537)) (node (node (lf 83418980732527781374738436) (lf 126458870415456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449468971) (lf 414379549934632980) (lf 2056439)) (node (lf 6241394717) (lf 531458844581576726) (lf 14967087323) (lf 17249059040)) (node (lf 8265006124671624741008) (lf 140200686117047) (lf 436900846807679008) (lf 3162439))) (node (node (node (lf 385041) (lf 1409068) (lf 385041) (lf 385041)) (lf 468400752277372936) (lf 15705260236) (lf 7449960491)) (node (lf 100615985504407) (lf 26941189365801) (lf 4353854988144777674774) (lf 974951)) (node (lf 2080595991) (lf 101717107974313) (lf 6510321749) (lf 3326217)) (node (lf 55528088969251) (lf 35738289045536) (lf 7181475939) (lf 3277139)))) (node (node (node (node (lf 1089541) (lf 98966247473176) (lf 1089541) (lf 1089541)) (lf 95119098552453) (lf 11953868503918762827780) (lf 486445941139210276)) (node (node (lf 11879587985) (lf 139650191573046) (lf 11879587985) (lf 11879587985)) (lf 15772016811) (lf 53331750395977) (lf 1957999)) (node (lf 101715631349911) (lf 3691405347) (lf 53332287332425) (lf 8523833435)) (node (lf 53328528793625) (lf 137451705548954) (lf 1826911) (lf 3293473))) (node (node (node (lf 40134925950981) (lf 116558702215196) (lf 40134925950981) (lf 40134925950981)) (lf 56628540137507) (lf 179226167279687) (lf 131407277777095)) (node (node (lf 46731190509587) (lf 117661971955796) (lf 46731190509587) (lf 46731190509587)) (lf 130304007577741) (lf 12470404365078758055954) (lf 1007715)) (node (lf 10671595675) (lf 1098979476296319140) (lf 123709622493385) (lf 572024230804963390)) (node (lf 123705863954585) (lf 69823350956079) (lf 140202699612375) (lf 3309885))) (node (node (node (lf 756688309946753156) (lf 126455112319016) (lf 756688309946753156) (lf 756688309946753156)) (lf 1035927981531660455) (lf 119310502125765) (lf 57731139051561)) (node (node (lf 47830433718291) (lf 1867876) (lf 47830433718291) (lf 47830433718291)) (lf 11879702699) (lf 9003002018649834406084) (lf 2056419)) (node (lf 121506840682651) (lf 105015777091735) (lf 14967070931) (lf 3187075)) (node (lf 3422904355) (lf 12819292319) (lf 123710025212065) (lf 3342663))) (node (node (node (lf 1433759) (lf 109963242962996) (lf 1433759) (lf 1433759)) (lf 97318121824393) (lf 7315529805) (lf 15906726059)) (node (lf 118208171532435) (lf 35737416572945) (lf 9076798002144061571270) (lf 8523800663)) (node (lf 6375858207) (lf 101717107875993) (lf 6510321693) (lf 3211535)) (node (lf 55528357437477) (lf 141300197695665) (lf 13060772241828668530722) (lf 3277151)))) (node (node (node (node (lf 2483200005) (lf 116558433779736) (lf 2483200005) (lf 2483200005)) (lf 125905424130181) (lf 112713432342661) (lf 8707908163813707907236)) (node (node (lf 3422724115) (lf 123158187999296) (lf 3422724115) (lf 3422724115)) (lf 3288703013) (lf 123709085556937) (lf 1648386740300103726)) (node (lf 119309428007063) (lf 12148170915) (lf 48933972287513) (lf 2056427)) (node (lf 53328528777233) (lf 532533) (lf 69825498701911) (lf 3227943))) (node (node (node (lf 40134926082057) (lf 126454307012636) (lf 40134926082057) (lf 40134926082057)) (lf 10847144912193109418018) (lf 14362935495) (lf 9076843046387410583718)) (node (node (lf 46731190542357) (lf 1736788) (lf 46731190542357) (lf 46731190542357)) (lf 1062946280693907596) (lf 14698602707) (lf 811059)) (node (lf 14698127515) (lf 134152768102564) (lf 1008925627905638600) (lf 140204578693311)) (node (lf 123705863938201) (lf 11732417495893667069982) (lf 1843297) (lf 3277119))) (node (node (node (lf 86321394720901) (lf 100067101294636) (lf 86321394720901) (lf 86321394720901)) (lf 22542605918217) (lf 128107668906181) (lf 128108608430249)) (node (node (lf 47832446984211) (lf 2080894) (lf 47832446984211) (lf 47832446984211)) (lf 11745452199) (lf 1098999269653364932) (lf 1859763)) (node (lf 120957017759898) (lf 135801968320663) (lf 9224371956933029675162) (lf 3260675)) (node (lf 12013838499) (lf 140200551833775) (lf 141302345474257) (lf 3260747))) (node (node (node (lf 5435957261) (lf 125356405981236) (lf 5435957261) (lf 5435957261)) (lf 8560081976655523119240) (lf 7315628109) (lf 1941613)) (node (lf 963857191877664914) (lf 106114751783085) (lf 9076798002144061472918) (lf 7986667575)) (node (lf 12819112095) (lf 106115288604825) (lf 123709890978005) (lf 3326223)) (node (lf 55528894341157) (lf 1153027620231119008) (lf 15772475619) (lf 3178861))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (lf 95119098552483) (lf 46734412161093) (lf 59930162520133)) (node (node (lf 5436088337) (lf 109963377180726) (lf 5436088337) (lf 5436088337)) (lf 96218878664867) (lf 15906480325) (lf 13429720636300764741676)) (node (lf 48929945346057) (lf 106114751733905) (lf 48934106603545) (lf 16577781943)) (node (lf 14966579351) (lf 12819259547) (lf 123709890863261) (lf 3211543))) (node (node (node (lf 11074117765) (lf 139648178307096) (lf 11074117765) (lf 11074117765)) (lf 8412490009117514285188) (lf 117111747289221) (lf 61029942616135)) (node (node (lf 3025491222364862709779) (lf 116561655005256) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 97318390292645) (lf 1728595) (lf 131407344877742)) (node (lf 972878685320454294) (lf 1466531) (lf 5973286937) (lf 8188166236)) (node (lf 53330676293649) (lf 434205) (lf 69825364418591) (lf 3178801))) (node (node (node (lf 92918464454789) (lf 100066832859176) (lf 92918464454789) (lf 92918464454789)) (lf 127005875314855) (lf 40136939708425) (lf 57731273498697)) (node (node (lf 46732801187861) (lf 1753174) (lf 46732801187861) (lf 46732801187861)) (lf 4228259887) (lf 46734814781461) (lf 2007267)) (node (lf 2214830107) (lf 34638307581975) (lf 6376104027) (lf 9445881518900173848766)) (node (lf 123705863905425) (lf 17114341567) (lf 53332555735073) (lf 3227973))) (node (node (node (lf 112711552966797) (lf 123156845821996) (lf 112711552966797) (lf 112711552966797)) (lf 216195324652584968) (lf 1794253) (lf 1925227)) (node (lf 87421443301523) (lf 16040583343) (lf 4353854988144777773126) (lf 16443416757)) (node (lf 2214846487) (lf 9076653869361651826838) (lf 6241869909) (lf 3178761)) (node (lf 1351717) (lf 4362592289) (lf 9445746396616225063072) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 85772107743256) (lf 1335429) (lf 1335429)) (lf 125905692565667) (lf 55530236715013) (lf 486445941139456036)) (node (node (lf 11879456909) (lf 125356540198966) (lf 11879456909) (lf 11879456909)) (lf 129204227498147) (lf 15906480269) (lf 130307833233580)) (node (lf 396334361072549896) (lf 3691421747) (lf 5973401673) (lf 1007723)) (node (lf 18144022470681) (lf 104465551409306) (lf 1008927827197264028) (lf 3195163))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 1026937276964839556) (lf 4353927054535982596134)) (node (node (lf 15944596496403) (lf 126457259802696) (lf 15944596496403) (lf 15944596496403)) (lf 130303739125925) (lf 6107619411) (lf 974947)) (node (lf 1269787) (lf 29140413874196) (lf 123709622509769) (lf 69826438225983)) (node (lf 106113677910173) (lf 35738356211759) (lf 140202833862875) (lf 3195197))) (node (node (node (lf 110511187435657) (lf 117659019165736) (lf 110511187435657) (lf 110511187435657)) (lf 819750800968704162) (lf 3837319124235667931144) (lf 57731273269289)) (node (node (lf 83418980840616371454885892) (lf 1835104) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228243495) (lf 396363501956268052) (lf 2023651)) (node (lf 6241361941) (lf 531454995955236886) (lf 14832853203) (lf 17249059008)) (node (lf 1335331) (lf 140200686117039) (lf 436899747296051232) (lf 3211591))) (node (node (node (lf 148437157003280) (lf 139649520484396) (lf 148437157003280) (lf 148437157003280)) (lf 468400752277356552) (lf 1679437) (lf 4501501009324950700074)) (node (lf 118208171548823) (lf 35737416622121) (lf 119311441748167) (lf 974935)) (node (lf 6375596059) (lf 101717107974297) (lf 53332555767837) (lf 3178765)) (node (lf 55528894275619) (lf 106115691389089) (lf 6778806307) (lf 3342675)))) (node (node (node (node (lf 1409359877) (lf 100065759117336) (lf 1409359877) (lf 1409359877)) (lf 125905692598437) (lf 11953940561512800755716) (lf 130307766132933)) (node (node (lf 7674638256168252833928) (lf 109964048269376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15771984035) (lf 53331750395921) (lf 69826438324327)) (node (lf 119307817394327) (lf 3691405331) (lf 6510288981) (lf 17114816747)) (node (lf 53330676293663) (lf 137450900242586) (lf 53332690034775) (lf 3178789))) (node (node (node (lf 22541666230281) (lf 117658213859356) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 179227241021511) (lf 9076870068535266394310)) (node (node (lf 46732801122323) (lf 123159530176596) (lf 46732801122323) (lf 46732801122323)) (lf 130303739076749) (lf 14430150867) (lf 1007699)) (node (lf 120407194837147) (lf 134152768102578) (lf 123709622493337) (lf 572024230268092478)) (node (lf 123708011454623) (lf 69823350956063) (lf 1008928926708973726) (lf 3326269))) (node (node (node (lf 900812294115631236) (lf 1376296) (lf 900812294115631236) (lf 900812294115631236)) (lf 1035927981531652258) (lf 128107668906183) (lf 7047028777)) (node (node (lf 30238650343447) (lf 139653278580836) (lf 30238650343447) (lf 30238650343447)) (lf 11879702695) (lf 990910679573217476) (lf 2056403)) (node (lf 121506572230797) (lf 135802505339063) (lf 14967070875) (lf 3195139)) (node (lf 3615787041520735256611) (lf 17114325175) (lf 123710025179297) (lf 3162443))) (node (node (node (lf 11678236816) (lf 116560312827956) (lf 11678236816) (lf 11678236816)) (lf 128105521160359) (lf 6241755205) (lf 16040943787)) (node (lf 118209782145171) (lf 11215841098488869093392) (lf 8191327264458147414166) (lf 8523800631)) (node (lf 3468267126628559306774) (lf 106115288703145) (lf 6241820749) (lf 3244303)) (node (lf 29139809902597) (lf 141300197695649) (lf 15504023779) (lf 3293535)))) (node (node (node (node (lf 4630683653) (lf 117657945423896) (lf 4630683653) (lf 4630683653)) (lf 99517413499013) (lf 125908377215173) (lf 9003056068993060733092)) (node (node (lf 5570207763) (lf 125357211287616) (lf 5570207763) (lf 5570207763)) (lf 3288702989) (lf 123709085556881) (lf 140203773485287)) (node (lf 119309428072601) (lf 12148170899) (lf 5973385241) (lf 2056411)) (node (lf 53330676293661) (lf 4362444829) (lf 53332690001951) (lf 3309863))) (node (node (node (lf 9740061028098951421956) (lf 1277980) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 100616656707747) (lf 15436677319) (lf 9076870068535266164902)) (node (node (lf 29138736029701) (lf 139652204838996) (lf 29138736029701) (lf 29138736029701)) (lf 1062944631225090188) (lf 14430134419) (lf 679987)) (node (lf 10671579283) (lf 1499191) (lf 1008925627905638552) (lf 9445881521099734106334)) (node (lf 106113677893777) (lf 11732696719620923834398) (lf 53332690051161) (lf 3309887))) (node (node (node (lf 95117487743109) (lf 105564659515436) (lf 95117487743109) (lf 95117487743109)) (lf 26940786663433) (lf 128107668971721) (lf 128108474212521)) (node (lf 47832447049751) (lf 12819226795) (lf 1098999269854716100) (lf 1728691)) (node (lf 990879889489084556) (lf 7010591510958326464662) (lf 1810525) (lf 3285391)) (node (lf 15235063971) (lf 140200551833759) (lf 8302034753247350751392) (lf 3293515))) (node (node (node (lf 2214731785) (lf 126455917625396) (lf 2214731785) (lf 2214731785)) (lf 8560118005452542083208) (lf 3984911095072614285324) (lf 7315742821)) (node (lf 963870386419851410) (lf 106114751783081) (lf 9076798001593970114710) (lf 17114783975)) (node (lf 10671579287) (lf 864792845495992488) (lf 123709890977949) (lf 3178773)) (node (lf 55528894275589) (lf 1153027620231053472) (lf 15504007331) (lf 3211631))))) (node (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (lf 99517145063587) (lf 55530505183301) (lf 59930430971941)) (node (node (lf 5436219409) (lf 116560447045686) (lf 5436219409) (lf 5436219409)) (lf 11745468587) (lf 13758931085) (lf 130307900350637)) (node (lf 18143619751945) (lf 797232803100295312) (lf 53332287348809) (lf 16577650871)) (node (lf 14966841503) (lf 12819194011) (lf 121510330736797) (lf 3227927))) (node (node (node (lf 13221601413) (lf 92369446043676) (lf 13221601413) (lf 13221601413)) (lf 8412526037914533249156) (lf 125908377182341) (lf 61029808365639)) (node (node (lf 10403111059) (lf 117661166649416) (lf 10403111059) (lf 10403111059)) (lf 97318390292621) (lf 5839167571) (lf 139654017663150)) (node (lf 972878684850667656) (lf 1466515) (lf 123709622509781) (lf 2089087)) (node (lf 87045020344130017658339344) (lf 368669) (lf 12913153249393756520478) (lf 3211569))) (node (node (node (lf 92919001325701) (lf 105564391079976) (lf 92919001325701) (lf 92919001325701)) (lf 100617059360931) (lf 44535120453641) (lf 57731273498665)) (node (node (lf 46732801122309) (lf 139652339056726) (lf 46732801122309) (lf 46732801122309)) (lf 7449485359) (lf 51132995510293) (lf 2007251)) (node (lf 1946378261) (lf 279253416822489110) (lf 6376087579) (lf 9408965512754617893054)) (node (lf 123708011454617) (lf 106115691372719) (lf 436900847076180048) (lf 3260741))) (node (node (node (lf 918828891648401540) (lf 125355869110316) (lf 918828891648401540) (lf 918828891648401540)) (lf 468400752277372964) (lf 1925325) (lf 7449976939)) (node (lf 100615582834835) (lf 8781505959783715651750) (lf 4353854988144777773078) (lf 2023543)) (node (lf 4228128799) (lf 9076653868811560468630) (lf 6241869853) (lf 3211529)) (node (lf 24741763391523) (lf 35738356162593) (lf 1859683) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (lf 125906229436579) (lf 55531042086981) (lf 468429893160960036)) (node (node (lf 10805715081) (lf 126456051843126) (lf 10805715081) (lf 10805715081)) (lf 15772000427) (lf 8707854109071898083468) (lf 130307833036972)) (node (lf 396334361072533512) (lf 3557187619) (lf 48934106505241) (lf 1007707)) (node (lf 53328528793629) (lf 137451705614506) (lf 995415378645057692) (lf 3178785))) (node (node (node (lf 22541666164741) (lf 105563585773596) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 1630279) (lf 4353900032388126785574)) (node (node (lf 29138736029715) (lf 1638472) (lf 29138736029715) (lf 29138736029715)) (lf 130303739125901) (lf 5839151123) (lf 974931)) (node (lf 1270064574955216914) (lf 134702591025317) (lf 123709622509721) (lf 572024230805094494)) (node (lf 123705863954589) (lf 35738356211743) (lf 140202833862871) (lf 3244349))) (node (node (node (lf 110512261177481) (lf 123156577386536) (lf 110512261177481) (lf 110512261177481)) (lf 1035923583082487970) (lf 3837319128084159971336) (lf 7047258185)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 414379549934518292) (lf 2023635)) (node (lf 3394345040695296950284) (lf 531458844581478422) (lf 16846135515) (lf 17248813248)) (node (lf 2617548835) (lf 140200686117023) (lf 123710025212121) (lf 3227975))) (node (node (node (lf 1302673) (lf 100067638165556) (lf 1302673) (lf 1302673)) (lf 97318121824421) (lf 5436448837) (lf 16040960235)) (node (lf 118209782161559) (lf 35737416605737) (lf 122610110881991) (lf 974903)) (node (lf 4228112407) (lf 106115288719529) (lf 6510321741) (lf 3195149)) (node (lf 29140078370853) (lf 141300197744825) (lf 7181492323) (lf 3277149)))) (node (node (node (node (lf 2483101701) (lf 105563317338136) (lf 2483101701) (lf 2483101701)) (lf 99517145063557) (lf 117111747322053) (lf 9003074085041039229124)) (node (node (lf 1204243) (lf 116561118134336) (lf 1204243) (lf 1204243)) (lf 1053937981860438178) (lf 53331750363153) (lf 69826438291503)) (node (lf 101715094462601) (lf 12282405043) (lf 53332287332377) (lf 17114816731)) (node (lf 18143888220177) (lf 4362510381) (lf 69825498701915) (lf 3309861))) (node (node (node (lf 40133852274697) (lf 123155772080156) (lf 40133852274697) (lf 40133852274697)) (lf 10846928735012546469922) (lf 179227241136199) (lf 9076870068535266394278)) (node (node (lf 15944596496389) (lf 125358553464916) (lf 15944596496389) (lf 15944596496389)) (lf 792728653582860428) (lf 14698586323) (lf 1007667)) (node (lf 10537361555) (lf 1098979476296319140) (lf 119311307448473) (lf 572022031244836926)) (node (lf 88521223381137) (lf 69823216672815) (lf 1144037465621479582) (lf 3162431))) (node (node (node (lf 9887797121270329483268) (lf 139649252048936) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1384489) (lf 119310502125705) (lf 128108608659657)) (node (node (lf 47830836387863) (lf 1884262) (lf 47830836387863) (lf 47830836387863)) (lf 12819243183) (lf 1098999269854716114) (lf 2056371)) (node (lf 87971467575436) (lf 105015642742935) (lf 14698569883) (lf 3227907)) (node (lf 11208532131) (lf 17114325167) (lf 141302345490641) (lf 3195211))) (node (node (node (lf 1187857) (lf 117659824472116) (lf 1187857) (lf 1187857)) (lf 97318121808009) (lf 7315497029) (lf 16846250155)) (node (lf 118209782210711) (lf 11215908654132681342992) (lf 9076798002144061571222) (lf 7986798679)) (node (lf 10805829787) (lf 106115288703129) (lf 6241820701) (lf 3260687)) (node (lf 55528894308389) (lf 869299194036617376) (lf 15772459235) (lf 3318163)))) (node (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (lf 125906229502117) (lf 117111478853765) (lf 9003074083391570215076)) (node (node (lf 1812127763) (lf 126456722931776) (lf 1812127763) (lf 1812127763)) (lf 7315267629) (lf 123709085524113) (lf 140203773485231)) (node (lf 119309428007049) (lf 1499315) (lf 6510288969) (lf 8255283293)) (node (lf 35736342700049) (lf 532525) (lf 69825498701855) (lf 3326247))) (node (node (node (lf 9740205143287027277828) (lf 139648446742556) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 127004935774371) (lf 15436792007) (lf 9076870067985174806694)) (node (node (lf 46730922074117) (lf 123159664394326) (lf 46730922074117) (lf 46730922074117)) (lf 1062946280693858444) (lf 14698569875) (lf 549504032302579762)) (node (lf 14698111123) (lf 34638307680295) (lf 977398781112287384) (lf 9445881521099734106302)) (node (lf 123705863938193) (lf 12953575607) (lf 53332690051153) (lf 3350935))) (node (node (node (lf 95118293082253) (lf 109962706092076) (lf 95118293082253) (lf 95118293082253)) (lf 57727649128487) (lf 7969930299079227113608) (lf 128108541542600)) (node (lf 10256632915856673923090) (lf 16040452267) (lf 1761367) (lf 9224480056518695862450)) (node (lf 120956816408716) (lf 9076653869361651925158) (lf 53332555817045) (lf 3293443)) (node (lf 11476983971) (lf 9371810785588483047582) (lf 9445746397716005191840) (lf 3342667))) (node (node (node (lf 3288473609) (lf 1474612) (lf 3288473609) (lf 3288473609)) (lf 8560118009301034123400) (lf 14832771277) (lf 59930565189677)) (node (lf 1253401) (lf 106114751766697) (lf 1777753) (lf 17114783959)) (node (lf 12819095707) (lf 833265998702641304) (lf 121510733455517) (lf 3195157)) (node (lf 88253503491431971867082756) (lf 9445602264933327044768) (lf 15772442787) (lf 3244399))))) (node (node (node (node (node (lf 141839281831940) (lf 3187075) (lf 141839281831940) (lf 141839281831940)) (lf 125905424130211) (lf 55531042054213) (lf 59930162274341)) (node (node (lf 2951695242168969035784) (lf 117659958689846) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 129204361732267) (lf 15906611405) (lf 130307497500845)) (node (lf 396334361072549908) (lf 864788446912512144) (lf 6510288983) (lf 2056315)) (node (lf 8191210140627843104918) (lf 12013887643) (lf 1008927827197329612) (lf 3277079))) (node (node (node (lf 13221798021) (lf 94568469331996) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 954875284611965060) (lf 61029808136231)) (node (node (lf 14161240211) (lf 123158724870216) (lf 14161240211) (lf 14161240211)) (lf 130304007577771) (lf 6107603027) (lf 139654017630382)) (node (lf 7969822190145161576584) (lf 1482805) (lf 119311441764553) (lf 69827243663455)) (node (lf 87046201075363972919820304) (lf 1423172670111186972) (lf 12913288357932669026334) (lf 3309873))) (node (node (node (lf 110511187370117) (lf 109962437656616) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298467) (lf 44535120437257) (lf 7047274569)) (node (node (lf 83417800140907063963435012) (lf 125359358771296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228243499) (lf 414379549934633028) (lf 2007219)) (node (lf 2214830101) (lf 531458844581576742) (lf 4501428942933745877018) (lf 141304358772929)) (node (lf 123708011454609) (lf 106115691372703) (lf 436900847076180000) (lf 3342661))) (node (node (node (lf 253969) (lf 126455380754476) (lf 253969) (lf 253969)) (lf 468396903785332744) (lf 1925339) (lf 7449960547)) (node (lf 118207768879251) (lf 1450033) (lf 4353827965996922093590) (lf 1040503)) (node (lf 6375612447) (lf 106115288719541) (lf 53332555767885) (lf 3227913)) (node (lf 29139809902627) (lf 4362477601) (lf 6913040483) (lf 3227987)))) (node (node (node (node (lf 10872832132) (lf 94568200896536) (lf 10872832132) (lf 10872832132)) (lf 99517413531813) (lf 55531042021381) (lf 486444291670442020)) (node (node (lf 11879456905) (lf 1490998) (lf 11879456905) (lf 11879456905)) (lf 11745452195) (lf 1712209) (lf 130307430383788)) (node (lf 88520954929289) (lf 3557187603) (lf 5973401625) (lf 8523833451)) (node (lf 35736342749209) (lf 137451705614490) (lf 1008927826794610844) (lf 3244321))) (node (node (node (lf 40133852209157) (lf 109961632350236) (lf 40133852209157) (lf 40133852209157)) (lf 56628540153895) (lf 56630687899719) (lf 4353927054535982366758)) (node (node (lf 46730922074131) (lf 139651399532616) (lf 46730922074131) (lf 46730922074131)) (lf 97318390243469) (lf 6107586579) (lf 974899)) (node (lf 87421711769747) (lf 101167217918116) (lf 119311441666201) (lf 572024230805094462)) (node (lf 106113677910169) (lf 69823350956087) (lf 140202833862815) (lf 3277117))) (node (node (node (lf 110512261243017) (lf 125355600674856) (lf 110512261243017) (lf 110512261243017)) (lf 1035927981128999074) (lf 3837319128084159954952) (lf 7047258153)) (node (node (lf 30238247673875) (lf 126459138850916) (lf 30238247673875) (lf 30238247673875)) (lf 7449600047) (lf 121510599237829) (lf 2023603)) (node (lf 88521223397517) (lf 105015777091751) (lf 14832853147) (lf 3162371)) (node (lf 6644097059) (lf 12819292335) (lf 141302345490653) (lf 3260743))) (node (node (node (lf 1433745) (lf 105565196386356) (lf 1433745) (lf 1433745)) (lf 92919941079177) (lf 6241787981) (lf 16846266603)) (node (lf 100615985488019) (lf 26941055115281) (lf 122610110881943) (lf 8523800679)) (node (lf 6375596055) (lf 106115288719513) (lf 53332555702301) (lf 3162383)) (node (lf 24741763391493) (lf 141300197744817) (lf 6913024035) (lf 3211615)))) (node (node (node (node (lf 4630585349) (lf 109961363914776) (lf 4630585349) (lf 4630585349)) (lf 125906229469349) (lf 125907840344261) (lf 9003074085041039229092)) (node (node (lf 1543675923) (lf 117660629778496) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 1513254010118275088) (lf 1648378493627318318)) (node (lf 119307280507017) (lf 1482931) (lf 5973385289) (lf 2089211)) (node (lf 53328528777241) (lf 4362510365) (lf 53332690034719) (lf 3326245))) (node (node (node (lf 40134926016521) (lf 125354795368476) (lf 40134926016521) (lf 40134926016521)) (lf 10847144907794660253730) (lf 127008023060679) (lf 8781695141208057757862)) (node (node (lf 29139004497941) (lf 126458065109076) (lf 29139004497941) (lf 29139004497941)) (lf 1062946280693907620) (lf 14295916691) (lf 811091)) (node (lf 120407060603027) (lf 134152566751396) (lf 123709622395033) (lf 141304358887615)) (node (lf 106113677893785) (lf 69823216672799) (lf 1144036915530088606) (lf 3211583))) (node (node (node (lf 9887797121271134789636) (lf 98967589650476) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26940786663461) (lf 114912455598217) (lf 128108608659625)) (node (node (lf 47832447000599) (lf 139653412798566) (lf 47832447000599) (lf 47832447000599)) (lf 16040468655) (lf 1098997070630109380) (lf 1859795)) (node (lf 990879889489084556) (lf 135802505322647) (lf 16846119067) (lf 3252619)) (node (lf 11476967587) (lf 17114325151) (lf 141302345474265) (lf 3244363))) (node (node (node (lf 2214731789) (lf 123157382692916) (lf 2214731789) (lf 2214731789)) (lf 6789194545579406164104) (lf 5167947789) (lf 9224444023324234498218)) (node (lf 819742003801809042) (lf 97318524526761) (lf 9076770979996205891734) (lf 7986798647)) (node (lf 10805829783) (lf 101716973658265) (lf 105180088500219139439820828) (lf 3293455)) (node (lf 55528088969221) (lf 1153027620231119024) (lf 15369789603) (lf 3195235)))) (node (node (node (node (lf 11074084997) (lf 125354526933016) (lf 11074084997) (lf 11074084997)) (lf 125905692565637) (lf 125907571875973) (lf 9003074085041038983332)) (node (node (lf 3422740499) (lf 1572928) (lf 3422740499) (lf 3422740499)) (lf 7315234853) (lf 123159329734856) (lf 140203773452463)) (node (lf 828750302635278472) (lf 12282388643) (lf 53332287234073) (lf 1007725)) (node (lf 53328528744465) (lf 532509) (lf 69825364451415) (lf 3195179))) (node (node (node (lf 9740205152083120300036) (lf 94569274638376) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 100617059377319) (lf 1646665) (lf 1908841)) (node (node (lf 46732801155093) (lf 125358687682646) (lf 46732801155093) (lf 46732801155093)) (lf 1433647) (lf 1744981) (lf 2023669)) (node (lf 981871590655615122) (lf 34638307680279) (lf 1008925627905540248) (lf 9445881521099733975230)) (node (lf 123708011454621) (lf 12953575599) (lf 53332690051105) (lf 3178821))) (node (node (node (lf 95118293049477) (lf 116559775957036) (lf 95118293049477) (lf 95118293049477)) (lf 57727112241161) (lf 8560262142083443753096) (lf 128108541313192)) (node (lf 10256777031044749778962) (lf 12819226791) (lf 47834326425623) (lf 16443547861)) (node (lf 120957017759884) (lf 9076653869361651925142) (lf 6510321755) (lf 3326211)) (node (lf 12013854883) (lf 1581121) (lf 9445746397716005126304) (lf 3178833))) (node (node (node (lf 5435957257) (lf 139650057355316) (lf 5435957257) (lf 5435957257)) (lf 1400875) (lf 15906513101) (lf 7315693645)) (node (lf 18143619768341) (lf 97318390276241) (lf 53332287348821) (lf 17114783927)) (node (lf 14966579355) (lf 864792845495894168) (lf 123709890928845) (lf 3227925)) (node (lf 88255274378863047984037892) (lf 1153027619828400288) (lf 1876069) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ca46dc41b09a1 0x206a46ec8b10a0e 0x229a46fc5070a42 0x2292470c8bd0a16) (w 0x238647085070a3a 0x238e2b085930b8d 0x239627286bb0691 0x239e06d859b075a)) (q (w 0x8bc31586b9068d 0x81410a800e91d3 0x23b60df83fa91d7 0x23be0de81ad00e5) (w 0x1e8a478c3850571 0x1ac179876f100e 0x1c3b0875e8f47 0x1d5440287d68ebf))) (q (q (w 0x1034479c00708c2 0x23de066834891eb 0x1d5600387570ea9 0x1ac3a988090ee1) (w 0x341114757800e 0x7c430548f98012 0x23a247ec5e711f7 0x8bc1a348e98dee)) (q (w 0x6cc0e3807291ff 0x240e0ee82529203 0x1de2482c5710b8d 0x1f443b0c06b0ec2) (w 0x241e02e82bc8ef3 0xd2a484c55b0e45 0x242e37b862b0d72 0xfc3b788070ec5)))) (q (q (q (w 0x1924455490d80d6 0x24460e18072921f 0x13c2489c3170661 0x143c45249158966) (w 0x160c2bd8468922f 0x246e117862a9233 0x171a48ec4b309e9 0x29407b491f8b32)) (q (w 0x66c2e3492182f6 0x109426c49238ad6 0x249e18d8332924b 0x3e2494c4b309ed) (w 0x24ae1ae83610302 0x11843b888090fa9 0x5fc09f492d80d6 0x24c636c861a925f))) (q (q (w 0x24ce1ba83771089 0x133249ac5350249 0x12dc05449378a26 0x179c320860c9273) (w 0xddc1bc886e9277 0x1e7e404879e927b 0x227a49bc56b126d 0x1e2a49fc86905fa)) (q (w 0x1bf427a478b9012 0x250e25a84d49283 0xcc24a2c3c3071d 0xbec0394947840a) (w 0xbec11f827c9293 0x25361e2835a9297 0xb544a7c17900e5 0xd8e367836292a3))))) (q (q (q (q (w 0x253611f894d078a 0xd1a4a9c3c100e5 0x255e37689558616 0xd824acc30b0655) (w 0x186a4adc23b063e 0xe3a4aec6df0836 0x25861af895f8d92 0x258e21b870109ed)) (q (w 0x23523e7c7ff0f9d 0x90c13d49659276 0x1bfc1ed835e84f7 0x259e104833687b7) (w 0x3a4b4c2db00e5 0x1ca4b5c3250646 0xef41af496d847e 0x25c62b485ca92df))) (q (q (w 0x25ce1e583cd00e5 0xd6a4bac6d709a9 0xd7a4bbc23f079e 0xbdc039497987a6) (w 0xe4c0bc896892f7 0x25f60ba8969871e 0x254a4bfc5990e61 0xf444b04953877e)) (q (w 0xe4a4b0c31d0262 0x1b4c27a49818512 0x261609880729307 0x261e2d686fd0e7d) (w 0x1ca4c4c3a110b5 0xd7a4c5c3d507ae 0xe74431498d8dfe 0x26461e7838c931f)))) (q (q (q (w 0x185a4c9c7d508c1 0x4d449c49958bee 0x266621b84fa932f 0x26124cdc41b0c29) (w 0xa144c8499d850a 0x4c41e8838e9323 0x26444d0c073133f 0x1b1c360805d1347)) (q (w 0x1abc35a8730934b 0x1cd43548732934f 0x112c03f84488e67 0x26a625284e48e6b) (w 0x26ae0bf85530b69 0x26b633286670c11 0x8d612c81cd0469 0x96603e807b07d1))) (q (q (w 0x26be21e86590871 0x11824d8c5e70c15 0x1ca3a8c7510fa6 0x1ca4d9c09105ae) (w 0x195430d49b581d2 0x3a4dbc5f30836 0x1dea4dcc21f0416 0x1c064874f100e)) (q (w 0x26ee04880728193 0x26f63ba87ff0f71 0x26fe37083751225 0x270618e83bd071d) (w 0x270e117864b04cd 0x2716322822f04c9 0xcbe19786c70671 0x18e219cc6f711fd)))))) (q (q (q (q (q (w 0x17cc38084370caa 0x271e076836091ff 0xaea488c1b11221 0x107c30d49c9851a) (w 0xe42918108883f 0x2736117862c9397 0x1f624e7c0630579 0x1fb43adc4610eb6)) (q (w 0x1fb60f7826a8fb3 0xd724e8c4210c39 0x43c13b49d38476 0x275e031815e93ab) (w 0x2766076837106bd 0x4324edc1b702bd 0x277e0cb89dd8072 0x13324f0c0ed06bd))) (q (q (w 0x132a4f1c511080e 0x278a4f2c60d0d6e 0x68408349e78ad6 0x89c13249e98a2a) (w 0x27b62df810693d7 0x18224f7c0ed09ed 0x1f5c23049f18bce 0x27ce37688908faf)) (q (w 0x9aa4fac0f306c1 0x121430e49f78072 0x27ee10e833693f3 0x27f610b83730661) (w 0x2a24ffc4a50991 0x179c3144a0181ce 0x1dc63b8806a9407 0x277a502c0d7020d)))) (q (q (q (w 0xbe403949df8a3e 0x254a504c301140f 0x1be41a44a0b8376 0x1aec2644a0d81ae) (w 0x101c4f84a0f8656 0x2846113836093e3 0x1d5a509c1f512b1 0x27f250ac0d3019e)) (q (w 0x1acc26449fd8dc2 0x28662b484c8942f 0x134e26986c509b5 0x21fa26dc0bf0219) (w 0x1b6c19b4a1b8732 0x270250ec6e309ae 0x1afc1994a1f8e32 0x288e18b83369443))) (q (q (w 0xd841af82df129d 0x28961cc88a0929f 0x1342513c4950899 0xc2c1a544d18d9a) (w 0x28ae11383649453 0x1182516c4b309ad 0xdcc19747dd8fba 0x13e425c85b4945f)) (q (w 0xdb44a64a3189ee 0x152c2448586929b 0x1b72519c15902aa 0x1d9a51ac6fb0bf6) (w 0x33c0844767900a 0x28e606684e6946f 0x1a3e1c8050f85 0x57a3a7c8070e9e))))) (q (q (q (q (w 0x268c4d28a3b836a 0x28ea51ec6c10d8e 0x1c243984a3b80ba 0x12ac2c984e2947f) (w 0x290e09a81589483 0x29161018211001e 0xad2523c28903c1 0xa52524c2030512)) (q (w 0x164427a4a4b8ce6 0x33427a4a4d819a 0x163c2318588949f 0x163e23385868b13) (w 0x139a528c68111a1 0x1b0c30c4a53894a 0x1acc26346198c3e 0x1d0c36487408c3f))) (q (q (w 0x1d0e07681268e83 0x27fa4a4c3031291 0x243c4234a558186 0x194c3238850921f) (w 0xf14039490f921e 0x15242784a57878e 0x604039454b8a96 0x6dc0e2858894b3)) (q (w 0x297611f835c94b7 0xd7c1ae80e912d9 0x298607684f494bf 0x298e35b84c30c19) (w 0x17c0a9896b0725 0x299e38c846894cb 0x131a534c1f50655 0x2612535c4a50a02)))) (q (q (q (w 0x23b41c882f90602 0xffa4c2c3c3051a 0xf0c1fd4a6d86f2 0x122402e858c94df) (w 0x1740aa4a718126 0x1bac376888694e7 0x15342a7838e94eb 0x55402f896a94ef)) (q (w 0xae253cc54f14ee 0x12240aa899d933a 0x29ee2c48a790b0e 0x29f628985011179) (w 0x161a53fc30b0671 0x29e453d8a81890e 0x4c40aa4a7b8b12 0x144c28d881c9507))) (q (q (w 0x27ce37389f2903b 0xe2a542c6790e45 0xa141c8c3910daa 0x29ec0a881ab00e6) (w 0x2a2625f8a878b12 0x23c2545c1e3141d 0x1740aa854f1502 0x1341be83f4951b)) (q (w 0x153c0aa4a8f8376 0x2a46049847d0b0e 0x296c180804b00ba 0x254c549c4bf0b12) (w 0x2a5e270862c952b 0x2a545498a5b14f5 0x1dd254cc4bf113e 0x26f403547758ffe))))))) (q (q (q (q (q (q (w 0x55254dc3bb137b 0x2a760988391054a 0x12fc2c48a9f80e6 0x2a545498a9905f2) (w 0x21a425f889f14b6 0xc045464a938742 0x254c25f85890376 0x1745478a90951b)) (q (w 0x162419381bb0602 0x2a345448a8f897e 0x2a2417c8a9e9513 0x2a3454784bf0b12) (w 0x6ac5038a889523 0x16245468a8f1522 0x227c5498869097e 0xfb40944a078742))) (q (q (w 0x12c53885490bc2 0xfb629b8a5b093a 0x254a544c0cd0245 0x10dc27c43ed87da) (w 0x12fc1f64a8f8e02 0x19e40a982b887db 0x1c2414687230722 0x2a462ad88d91232)) (q (w 0x13ce27986cd09f1 0xfb447687471521 0x13e61d1883a87db 0x296c54f43ed87da) (w 0xbe41808953097e 0xfb627c83ed11db 0x21a2537c74714dd 0x13453843ed87da)))) (q (q (q (w 0x84415a4a93893a 0xe441c6815312d6 0x254c48c828d0e32 0x2a4e2bd81bf1526) (w 0x2a4a54ac51b1041 0x2fc4114a93897e 0x78c3918a0f0e12 0xe1447882b50cf2)) (q (w 0x17454a855b02aa 0xfd43a381bf12a6 0xc9c549837d07fe 0x254c54e4a93837e) (w 0xc0417c81bf00e6 0x21a427c8a93152b 0xe8444f8a0707da 0x174478815487db))) (q (q (w 0xaf409a89b8940f 0x201c3c649b982aa 0x1ac0d2878d8ede 0x3c14482b89527) (w 0x4d45388041090e 0x1742c3815508fa 0x296c5468a7b14f2 0x74a53dc4bf0b12)) (q (w 0x29ec44f4a998452 0x273c108800e94f7 0x161c09a8a49090e 0xfd453c815506fa) (w 0x2a3454381bb00ba 0x29ec25f8589064e 0x1c0431e4a79913e 0x6ac54f4a7b8be6))))) (q (q (q (q (w 0x2a3418082f900e6 0x227c25f858914f2 0x1e363c6806a8b13 0x21a253cc1bb150d) (w 0x16244344a8d8742 0x298c26345898742 0x246434288d2953b 0x1acc38484c7080e)) (q (w 0x2a7e2ad86790e46 0xae2503ca0712a5 0x2464146871914ca 0x2a7c5038a909543) (w 0x296c53784bf14b6 0x24b2476c8ed097e 0x20ea503c5a30b3e 0x227c2c483a311da))) (q (q (w 0x22b2476c3ed115a 0x23b61f688ed0a2e 0x29943598a850575 0xa3438c84c903c6) (w 0xe8c4168919141e 0x224c40a8517017e 0x23b42c483ed0ab6 0x2a7c3a3898494b7)) (q (w 0x145c48c8aa10e32 0x2a2c15a4985952a 0x2464146871914ca 0x205c28d80bf152a) (w 0x296c27c855b130a 0xfb647683ed0b12 0x21a22c4c6cf0719 0x1cf21f6c3a107da)))) (q (q (q (w 0x1c6433686710b12 0xaf400f8a708b13 0x11f454389b9044a 0x121c15c89cf03ae) (w 0xdb453c85870912 0x29dc1938a7907ea 0x89625f83bd063a 0x2a0a476c1f511a1)) (q (w 0xbe418080730356 0x29dc2c38489044a 0x89625f83bd063a 0xfb24c2c0bf141d) (w 0xe32112c89f044a 0x296e38c89b9851a 0xf440394a65863a 0xef4532891894e3))) (q (q (w 0x8961f68225113e 0x226a1f6c3a31059 0x146c4c249198c9e 0x121c24482b8930b) (w 0x15342a4873e94f3 0x1c1407a835e8a9b 0x89611284f881eb 0x1ca541c36f07f1)) (q (w 0xbec1fc8a858356 0x8944344a878606 0x28ec03942258742 0x1f5440487fa9517) (w 0x1cc23eac4610d2e 0xa2c0f04a918b22 0x38c25e80a88517 0x1cc00784690262)))))) (q (q (q (q (q (w 0xa14144828d12d6 0xaf415b89cf00be 0x2a7e38c838c952b 0x2a5615e805d1529) (w 0xe441c6813914cd 0x17c1568a6792d6 0x26764ce815a9543 0x18c02f82a914cd)) (q (w 0x267654a8a3b133a 0xe3a533c2890719 0x11a44b581350e36 0xa24146805f001e) (w 0x2a5615b89cf057a 0x1ca550c0631541 0x1fe43414aa385fe 0x1a0e23087d3100e))) (q (q (w 0x57a3e9c05d02bd 0x2a5654a87f99542 0xaa423481390715 0x299454a815f00c6) (w 0x3cc1af438b863a 0x2a9638487229543 0x782553c6b90c15 0x2444a84aa98bee)) (q (w 0x15a42898a0e92a3 0x227c51d89529557 0x101c3084aad844a 0x2ac62b48722955f) (w 0x2ab411287f91339 0x267603f826a8ff3 0x214c556c64f11a1 0x2ad611782669567)))) (q (q (q (w 0x2a523e9c7d312a5 0x1f4c1fa837d148a 0x10c13b47d3864e 0x227c11287d2948b) (w 0x1d4c00347d38ff2 0x8941de838a8ea7 0xee21c5c7d3113e 0x1c5c3a247d3937a)) (q (w 0x13e24dec6ff0ff3 0x1dd4035438b8716 0x129406b84e48eeb 0x1c0421b8632952b) (w 0x2ae62f3862a956f 0x2372525c2dd1495 0xb6448148dd94fa 0x29f637189269207))) (q (q (w 0x26f24dbc6df136d 0xdb44a549bd87a6 0x25de18e89769297 0x26c24c8c31d1321) (w 0x146c26d49b18c82 0x2a562818a9489b7 0x27fa47ec64511f9 0x1be44734abb8a02)) (q (w 0x268e18e89a291cf 0x1a52fc37114bd 0x1d7400347598eb2 0x1d763b9806a800f) (w 0x1aa3b7c76f00d5 0x1f6c230406b8eee 0x1dce3f484b088c3 0x12c23bbc7eb0961))))) (q (q (q (q (w 0x1fdc2f844b18fce 0x1f2640387c88be3 0x1dba3dac8070f69 0x20243b6476f900e) (w 0x1df6404877c8edb 0x1f023d5c8090f55 0x20243a947c19012 0x1f6e40489928ea7)) (q (w 0x1f322f8c8090be1 0x20143bf47cd900a 0x1e1640287848eff 0x12c23ccc8050f31) (w 0x1ffc3e244b1900a 0x1d663ff87588f8b 0x1e423f3c7f50fe5 0x1fd400347918fea))) (q (q (w 0x1ae3fa806a800f 0x1da2230c7f508c1 0x1ef43c447698f7a 0x1e5e3de87968f13) (w 0x1eca3cec7bd0f39 0x1be454a47b38f7a 0x1fa614684688f7b 0x1e4c3eb867f03fd)) (q (w 0x3a0ffc74f0eaa 0x1b2c31d413d827a 0xc2c1a446378c6e 0x1b1c36d84d88c77) (w 0x47c29480fa8d97 0x1b4c26b47eb8252 0xc8c1c947f38d82 0x1cc09883908feb)))) (q (q (q (w 0xc9449c47f792a6 0x201636f861c8fff 0x1dcc3af85eb0d79 0x16542cc87dd0eb6) (w 0x2026367895e900f 0x1fda49cc5e90d79 0x25124afc2f90602 0x10c04949938e2e)) (q (w 0x2af638b838c952b 0xe4255fc31d07a6 0x1362560c13107a2 0x1362561c4870906) (w 0x2b0c53c82b9090a 0xc341878754958b 0x4e438d89c0861b 0x236e36f88da958f))) (q (q (w 0x2b2636f85f50db9 0x13cc27a87010875 0x148428e88169597 0x142c291881a959b) (w 0x2b3c48b8816959f 0xe141f782b8922f 0x208c29188ae959f 0x11a438c838e95a3)) (q (w 0xc9453b8585026a 0xc9452d846895a7 0xa2454f846894b7 0xe34144824c95ab) (w 0xd6c1af86c90e06 0x1a2415e4ad7863a 0xfd256cc425004e 0x2b5a56dc2fd06f2)))))))) (q (q (q (q (q (q (q (w 0xfd417c8a0901d2 0x2b5e1de836f15b6 0x19da4bac6c312e9 0x135256ec69b0bf2) (w 0xad256fc6c10da6 0x29407d4ae180ba 0x193c4264ae382f6 0x1a6c3194ae5918e)) (q (w 0x7c41354ae78df6 0x2bae036830495d3 0x99a3bcc7790869 0x1332576c22903ca) (w 0x8a450a4aef8812 0xea42c8873e95e3 0x2bc2579ca0d0f7a 0x14422e4af18456))) (q (q (w 0x2bd636b84f080a3 0x1a5a57bc4370c66 0x132257cc06b1002 0x33c0514afb8952) (w 0xb413340a38952 0xcc0cf810c95fb 0x16542ce892c95ff 0x194420389e49603)) (q (w 0x2c162f3862c9607 0x2c1e37b822f0c8a 0x2c263ae87cd0865 0x2c024bfc6f112fd) (w 0x1f72585c4950922 0x1832586c55d0ace 0x3144794b0f880e 0x75430b4b118166)))) (q (q (q (w 0xb84352824b0cda 0x10dc2f988ff0c66 0x2c5618a83309627 0x132258bc2df0499) (w 0x2c6628a80b90ad6 0x2c6e24b87510fbd 0x2c761d883b30eb9 0x89c58fc0cd06c9)) (q (w 0x129c2ae84c89643 0x2c961d483f49647 0x69a593c21b065d 0x59c39841a78f1a) (w 0x150c264478d82ca 0x5bc0834b29894e 0x6741f44b2b831e 0x1fbc2d24b2d85e2))) (q (q (w 0x1c0432a8b128b4b 0x5260a484c88fdf 0x2c4e26484730995 0x2cbe237846d0999) (w 0xcdc197831506fd 0x2cce2cb85c69663 0xc5459ac3670665 0x2ce62f7862c966f)) (q (w 0x99a59dc55d0b8d 0x541344b3d8072 0xd9c1984b3f84ca 0x7a43054b41862a) (w 0xedc1da87709687 0x1394066835e968b 0x2d2637589a8968f 0x2d2e01981950219))))) (q (q (q (q (w 0xc541b383c906b9 0x9a25a7c6ff169b 0x65c0834b519642 0x9ac0e6826896a7) (w 0x2d5e02f802896ab 0x2d6601681f704d5 0x42a5adc5f70c39 0xd9c1fc4b5196a2)) (q (w 0x1e4c1004b5d8792 0xd1c578834896bf 0x794114826495e3 0x1d5401687ec96c3) (w 0x1c044cc47ed96c2 0x2d8625c86dc9333 0x2d8e2f986550c2d 0x99a5a1c5eb1685))) (q (q (w 0xabc1fa4b658202 0xe422642af865e 0x26361e4898c96cf 0x28222bbc7d90aed) (w 0x9a23ecc3f501ea 0xe42254b698456 0x644069810a96d7 0xd9c52b82ae96db)) (q (w 0x129c26342af80ba 0x2dc6040810c96df 0xbd25b9c319066d 0x3840854b758f4e) (w 0x1e9c17a8b5496ef 0x2de63b8806b0ea6 0x2dee20781f713c9 0x2df6370821d0661)))) (q (q (q (w 0x10c25bfc05f02bd 0x1f5c3e6892d0b46 0x2e0e1a182689703 0x2e163eb85eb0ea9) (w 0x18b25afc74f16bd 0x23fc46a4b878d6e 0x1af25c4c8ad1186 0x17a43044b8b8bda)) (q (w 0x2e3e16287d4971b 0x2e46370821d0c39 0x2e4e16682c504c9 0x4225cac4a90d79) (w 0x5bc2e34b97805a 0xc044b94b9982c6 0xcba5cdc3f907fe 0x17a447d4b9d86fe))) (q (q (w 0x2e8610e8b62973f 0x172c263846d092d 0x2e825d1c1a10ad2 0x234445688d50dc2) (w 0x12f418d86dc9743 0x2e9e28a8a18974b 0x286427280ff0b8d 0x15a425286f10b32)) (q (w 0x2eae33386bc9753 0x3a4ffc50313fd 0xc6c18c8bad8442 0x131a5d7c333065e) (w 0x101c32886090d6e 0xb86170824a9763 0x24b247dc68111f5 0x14442668b230806)))))) (q (q (q (q (q (w 0x1bc42cc872c9767 0xebc3798730976b 0x9a25dcc709176f 0x1a7439e4bbb845e) (w 0x2efe36984f0977b 0x1c8c385870d0fb9 0x2f0e3718a229783 0xce24e6c6f71399)) (q (w 0x273632589cd0d72 0x1d4a5e2c0d70699 0x3a5e3c3110626 0x7825e4c31f0642) (w 0x3b44944bcb8526 0x12b44794bcd8e0a 0xdac1b04bcf8956 0x19f45cf4bd1862a))) (q (q (w 0xd7c12489b48cfb 0x2e7e1b78a5706ba 0x4325e9c6b50e5d 0x92a5eac02d016a) (w 0x18cc31e865903be 0x1f5a5ebc6cf0db2 0x2f6e2188bd98f9a 0x11724b7c31d12dd)) (q (w 0x77414a4bdd8802 0xc9409a838e97bf 0x299e1918a6697c3 0x2f7a5f1c1fb0655) (w 0x1f2c2184bdf85b2 0x1e1c06f4be58ea6 0xd2c1a3875902da 0x2fa629a84d697cf)))) (q (q (q (w 0x13525f5c52709ad 0x16445654bed8db6 0x19444fb4bef819a 0x273621789cc93ef) (w 0x2fc60dd830307fd 0x18a25f9c1a107d1 0x159c5884bf5885e 0x1ab45784b118aba)) (q (w 0x9840864bf78d76 0x283435d84e497f3 0x135a5fdc0d70a12 0x1c443964bfd883a) (w 0x300606684f297ff 0x2f76306802b17b9 0x24b2601c4050891 0x27c06e4c058e22))) (q (q (w 0x301e4d38346813f 0x3012604c4a509c5 0xc245084c058e1e 0x1b6c0c280f49423) (w 0x302e27984f71462 0xcda606ca0907ed 0x91c1b24c0f83c6 0x1822608c31f0e06)) (q (w 0x1ac43914c138802 0x305e3c280dc982b 0x241206ec09701b9 0x100426c4c19832e) (w 0x30761d9892c9837 0x182260fc1f504c9 0x295c6064c21982a 0x24b2606c1bb0356))))) (q (q (q (q (w 0x1f522c9c59b0b26 0x157c3eb4c238a86 0x309e36684d6984b 0x2552614c1b70245) (w 0x30ae11783af0de6 0x1dc4616cbc70695 0x7dc0f482f1142a 0xeb41d5826704d2)) (q (w 0x2e0e5c1810a985f 0x30c605780bd0ea5 0x7a44794c338212 0x2f1c3b84c358cf6) (w 0x30e62b485c6986f 0x30f60d08c3b8a2a 0x10bc27386bb0695 0x143637b80d70a1a))) (q (q (w 0x306a61fc18301ed 0x8a43ab4c1b8ab6 0x10bc27447578456 0x2e1e5c384e29883) (w 0x310e03f807b0b91 0x2f324cdc6df1335 0x6dc5364bcd886e 0x311610b832e94db)) (q (w 0x17cc47f82e1156d 0x554244806491ff 0x83c197406582b2 0x2a160dd8a84988f) (w 0x1d72624c1eb0ea9 0x5c43ae4c4b8f32 0xb0c2e585c7010a 0x182c23a8410989b)))) (q (q (q (w 0x3a409344758c1a 0xebc51f4c4f86e2 0x9ee1b8827a98a3 0x314e34f83cb0e79) (w 0x31563a787bf0821 0x172a5cfc703173d 0x314a62bc1470296 0x14a44944c538df6)) (q (w 0x24d262cc0ed0e0a 0x17a45c2493581ca 0x1dcc38786bc970b 0x16542e34c5b8fae) (w 0x2b419545618ac2 0xcda187c1f5061e 0x285c3914c5d8dc6 0x287620e8a1c942f))) (q (q (w 0xcca62fc0c31575 0x318e18d8c6186ea 0x2d824fcc48b13f1 0x7825b0c7150dfa) (w 0x432632c2db05be 0x26ea633c0390a3e 0x1ac43964c6982ea 0x10bc37885990c52)) (q (w 0xd6e1b1835a8c53 0x27d21b1c317071d 0xb5455149f58642 0x27fe2ba89fe98d7) (w 0x134a636c00b0499 0x114c31e4c6f8a6a 0x5ec07c44538c6a 0x31c60d08c6681f3))))))) (q (q (q (q (q (q (w 0x2d143b8859d0e61 0x15140964c738de6 0x151654283f4825b 0x1d1263ac7df092d) (w 0xc644a34c779496 0x31e62b585c6928f 0x1cba077c0ef07b5 0xf6e37783b10d2a)) (q (w 0x1fdc0bd8a1f0529 0x151417e830300e6 0xd7c1ae823f0476 0x3e23fbc31d077a) (w 0xc7c4e940f9814a 0x8fc1ec835c93a7 0x65c2b885ca943f 0x1354240842898f7))) (q (q (w 0x15f42344c7d89ae 0x1cb2640c58518ff 0x26ac27d4c838e12 0x321e1cc8814990b) (w 0x32261b0818106b9 0x16644bf86b309c5 0x101420588f29917 0x323e24a844e991b)) (q (w 0x1722648c13502b9 0x68c2e54c93892a 0x3cc27d4c95892a 0x190c5824c978976) (w 0x2a1e54383f6960b 0xd7264cc6db09e1 0x326e18e823f079e 0x327652b80f500e5)))) (q (q (q (w 0x2f6e2cc859517b5 0x291264fc70501f1 0xc741ae4a458422 0x15442da4ca1877a) (w 0x54409f4185830a 0xaac1c78093091a 0x24013801f0546 0x8bc286448d80b6)) (q (w 0x154620d84d68a1b 0x2c3a651c28d0725 0x2c32587c5e70c86 0xa141c64ca58ec2) (w 0x32a60ee824c994f 0x56402f8135001d 0x17e45734cab82be 0x2b763898adc95cf))) (q (q (w 0x27d264bc705192d 0x1b44be49f58e0a 0x280625d8a0092fb 0xcda5a4c5011691) (w 0xc8c5e54cad8636 0x2ebe3708bae9797 0x287a4f7c70513dd 0x190c4f84a1f8dfe)) (q (w 0x27c617f8a448c87 0x23fa051c3130145 0xc8c56a48ff8caa 0x1fde1b687f6948b) (w 0x2f1256ac6e309a9 0x1be45fd4bc58df2 0x239637c88e497f7 0x289a645c6f11915))))) (q (q (q (q (w 0x9456c4caf8a3e 0x2ea627f8ba895b3 0x1a2e34584650d1d 0x28a347c5fd1795) (w 0xd465740a3815e 0x2b662118ad89797 0x5725d1c5151745 0xbac50a4caf8272)) (q (w 0x9a418881f705e2 0xe419c834d1386 0xd2a658c22f0dee 0x32ce18586f7045e) (w 0x1bdc01c8c2f1961 0x19445744c2f845e 0x17ec1018a4695d3 0x269c19c4a478646))) (q (q (w 0x32de343861c996b 0x42a65cc36f06bd 0x191447d4cbb8072 0x234c1d7888a997b) (w 0x1dd43c380e0997f 0x330e04b80e09983 0x2962662c1b91485 0xffc1fc82d5011e)) (q (w 0x331e04b810a94b3 0x57a664c55b1549 0x2a7a665c1bb00b2 0x4e41c74a9f8ce2) (w 0xa1415a4ccd8e36 0x1fd638c87f4999f 0xe32668c1e31725 0xa4638c83bf0522)))) (q (q (q (w 0x1c8a669c06b1001 0x86c44588590d02 0xcc0854cd58442 0x1cb266cc19f19af) (w 0xaf266dc731059e 0x1b2c19b4cdd80be 0x3386106833699bf 0x1332671c3a110d9)) (q (w 0xea451f4ce58ad2 0x33a63408ab099cf 0xe424cec0851339 0xf0c55e4ceb877e) (w 0x33b60f1832e957b 0x2bea677cc150c16 0x2f45bd4afb815e 0x33ce05f84c899e3))) (q (q (w 0x260267acaa70655 0x260609c871b12d6 0x163a67bc3170665 0xdc513458f88ca) (w 0x33e61cc887c944f 0x33ee46886511159 0xf7267eccf9113d 0x319415a8cff92be)) (q (w 0x2352680c2890646 0x340e42988d10c8a 0x11a267fc2d519fd 0x82462e4d058d0e) (w 0xb8c15986769a0f 0x5f44d183dd18ca 0x262c2fe87f50e32 0x18c02e846912a6)))))) (q (q (q (q (q (w 0xa2400589810646 0x34261cc88108567 0xe6444c4d0b8342 0x1a146824d0d90ee) (w 0x1fd42c284689a0b 0xa24005898102b6 0x342e68583e89a1f 0x2742688c70912fd)) (q (w 0x2b8a4e8c20b0d0e 0x23c090812906a2 0x5f44a882d500e6 0x21044e2887a9a27) (w 0x34561cc887910da 0x345e1058d050575 0x227c46a8c2b111d 0x227a615c8d910fa))) (q (q (w 0x282c67e4d198732 0x234a505c3231a0e 0x1c8c35887090c16 0x23444d888d49a37) (w 0x347e4af8cfc9a3b 0x345c68e86790572 0xacc00589810512 0x21f268ec3231a0e)) (q (w 0x3474476c85311da 0x2c4c082891a2e 0x34761918d070566 0x5f468e8c6b1491) (w 0x282e1598a0b1a1e 0x259443c83991135 0xaec200895f03c6 0x1b0456184d9158a)))) (q (q (q (w 0x259603185850da6 0xad433c81e30c15 0x286c4504c6b8572 0xc8c68389649437) (w 0x2c4c08a4513a2 0x282c53386c10da2 0xbfc4bd49658512 0x291a505ca4912f7)) (q (w 0xacc522423d847a 0xace005898100c6 0x2b7c26c84590cc1 0x1b4c36089b30c6a) (w 0xe6444044598d92 0x4c422c815e9367 0x1b0411e8ac50722 0x29142c28a670da6))) (q (q (w 0xacc68b89650bf6 0x116600589810512 0x11640ea8ac30575 0x299c52286c10da6) (w 0xacc00589810512 0x23443278c1e88b3 0x75415a82e710fa 0x26041448d17044e)) (q (w 0x214c1918d070016 0x307e4b2823d0566 0x347a687c58502bd 0x347619182891a0e) (w 0x6ec68d855b02bd 0x2ab468c8abd12a6 0x11cc3ea4d1b90fa 0xae433c8d1a9a3f))))) (q (q (q (q (w 0x17ec60f81e103c6 0xc8c6838d1d08b2 0x345c4b2823d10a6 0x2c4c082890566) (w 0x259616b86a488b3 0x1a9260fca4d0e61 0xd1a68dc7190e2e 0x139a68ec6b90d56)) (q (w 0x56a690c4a501ae 0x140c6904d23890e 0x291456e8cfe9a43 0xae4005898108d2) (w 0x2aaa692c2890566 0x21f44658821017e 0x11640df81b71172 0xacc15a820903c6))) (q (q (w 0x161a693c28912be 0x193c45a4d2994f2 0x34a40af4d2b9092 0xa24159895f1302) (w 0x34a669384590016 0x34b645c822510f9 0x82469383df02be 0xacc22c895f056a)) (q (w 0x29e40af4d278512 0x784104887c9a5f 0xa2419185fb048e 0x34ce6938d189a63) (w 0x89444a4d319a62 0x34de693889e9a6b 0xa241598d1711a1 0xc1a69cc00b1302)))) (q (q (q (w 0xc1e15a81e105a6 0x103401e87691781 0x9a459f86091762 0x1abc1a24bc1982a) (w 0x175c39d4345869a 0x190c457434d8b9a 0x28fc29588bb11ae 0x177c2f185910b6e)) (q (w 0x145c21b88ac8b6f 0x2ab42d68bc109e2 0xd341bf8d1301fa 0xcbc2ad85870d8a) (w 0x23441ef815f066e 0x254417388531172 0x116468082510df6 0x23b433686790e32))) (q (q (w 0x291415a8c651a2e 0xc1c03a81e1044e 0x4c450583df03c6 0x260423485fd0fea) (w 0xc8c14482b30016 0xd341a7832e869b 0x282c0f08d1711da 0x11a42fe87f50262)) (q (w 0xa2415981e30646 0xd360058981148a 0x27aa1a7cd3310f9 0x82415a81e105ce) (w 0x214c1a68aad069e 0x282c2fe8d170646 0xacc14487f50262 0x34dc005898108d2))))))))) (q (q (q (q (q (q (q (q (w 0xd3e5058852869b 0x11a43fa81310566 0x1736144800b1302 0x1fd40988d311a49) (w 0xa24005898108d2 0x2714468473b869a 0x1a9c55f88d5111e 0xb9c16a85cd0e76)) (q (w 0xaec15c867703c6 0x29142fe8719069a 0xa241598d1708d2 0x9421a6c00b1302) (w 0x1434456425185a6 0x173612a8d148a1b 0x226c44e89c51101 0x345c0f182090b9a))) (q (q (w 0x2c4c082890566 0x121c0af45cd85ce 0xacc4a885cd0576 0x33f22e6c34d0512) (w 0xa2415982b50412 0x7841048c2a8d4f 0x173453386d10e2e 0xc8c12a86a704a2)) (q (w 0x4c41a742518512 0x94414482b30722 0x17365248852869f 0x348a353c25110a5) (w 0x80c50582bb0262 0xd3c2e689510d4e 0xd3414482b304a2 0x946542815e8407)))) (q (q (q (w 0x7541a68a7905ca 0xa24159895f056a 0x254c0dd815e869f 0x2af453c86a1069e) (w 0xacc191820312be 0x80e1a684650512 0xfa21a7c3bd069d 0x2ac446585b70312)) (q (w 0x235446c86ef0e12 0x1d2c44f88d11172 0xb9c33c848708fe 0x33f410482b50576) (w 0x260468b86a1069e 0xd3423284590016 0xa241018ac1157e 0xd3c67e45b78566))) (q (q (w 0x2afc1a684650d42 0x24b22e6c2890406 0x2a942b1862b0d26 0x179c1d886ef0766) (w 0x22e446a88d9113e 0x19e403a822711a2 0x82415d830703c2 0xea453386d10b9a)) (q (w 0x340c35085b7069e 0x80c55f8ac11416 0xd3423584650646 0xa241598d1708b2) (w 0x57a0f0c00b1302 0xaec24383070122 0xc8c43e8209056a 0x17ec14482b3069a))))) (q (q (q (q (w 0x7846998d27047a 0x21e432788408123 0x1cc09880648407 0x1ca11ec0910016) (w 0xc1e64482b39936 0xd3e5f88953150d 0x16de18980cf0695 0xcba2e6c3691629)) (q (w 0x99a353c20f06d2 0xc64683473b83ea 0x1fd63718b368e97 0x1c1446bc0ed12dd) (w 0x137c316495186de 0x27ae1078a2e9303 0xd12505c21119b9 0xaa41c94a2f845e))) (q (q (w 0x2f841a880a8948b 0x2bd431e4351826a 0x1b8410e8a229493 0xf43b3875c950f) (w 0x278638289e09583 0x2bd618a836b0665 0xc5c58ac6e30665 0xc541b583349783)) (q (w 0x30ae18a833297e3 0x92a632c0cd09d1 0x17ac0e94cdd83ba 0x340625b800e83a7) (w 0x522689c20d0442 0x312c11c4149828e 0x34560fa8cf48473 0xdbc68bc1b707e9)))) (q (q (q (w 0xd7464f835a9a47 0x52c0a385c6993f 0x27ee37089fa8297 0x1d64692c7810195) (w 0x34de21784e29a4f 0x1e003879503f9 0xcba3cac2fd0715 0x6dc56d4d3b842a)) (q (w 0x34f63af87d095b7 0x276269fc0c30991 0xd824ecc705063a 0x1aac23a4d41863a) (w 0x350e3c280e088eb 0x35162e3846f0b91 0x134a6a3c25b0215 0x27e42134d498836))) (q (q (w 0x6445bc4427804a 0x20b24fcccd90216 0x134a5bcc3a30732 0xe644c44d4b8846) (w 0x34be0318d2e9313 0xf726a6c9ab09e9 0x353e0bc82b5050a 0x16a62e585430b51)) (q (w 0x3a61fcc3f09e1 0x156c2694d518396 0x35561d4835a9aa7 0x10046a94d57844e) (w 0x356e0b6810a9ab3 0x29a26aec6e71449 0x194c4564a698d5e 0x358620e84d29abf)))))) (q (q (q (q (q (w 0x42a6b1c31d0db9 0x91c4954d65819a 0x25e618e89789257 0x23626a5c5851a95) (w 0xc7458f4d678dce 0x1b7418e888e963f 0x1b942f988c30966 0x35a636f86ed0dd6)) (q (w 0x23526b5c42108d1 0x230a6b4c6e91ad2 0x125c2e24d6d8dd6 0x19fc39087e11adf) (w 0x336423a860b0f82 0x3342c88a690176 0x245455688d111da 0x10fc293843712c6))) (q (q (w 0x148419386ab0dca 0x2c7c4fc44758966 0x9ac13382270582 0x29a401c80bb015a) (w 0x234447688ad0742 0xc9c37283c919f6 0x223c2908d1907be 0x359c3768d6d08ea)) (q (w 0x232c37488d51ad2 0x24561d1883888eb 0x359c38b84751171 0x232c3568ba688eb) (w 0x35b223ac475017e 0x11d46b38747130e 0xf2444744759a32 0x1bb468c8d6708ea)))) (q (q (q (w 0x332a23acd670e2e 0x11d442949f98b0a 0x1b941b68ca088eb 0x2240e44a698486) (w 0x2c7e0ac815d02ee 0x22b26b3c4730891 0x11d26b4c8d10c9a 0x1bb468c888f14d2)) (q (w 0x1b943fb891494d3 0x11d468c86ed111a 0x225223aca690dd2 0xe6444b47f78732) (w 0x18f2534c6eb122b 0x18d26b6c69b0bf2 0x268a4d7c63d135e 0x1140924d719476))) (q (q (w 0x35d60da81289ae7 0x35d26bbc04b00e5 0x1040944d758096 0x35ee2c887409af3) (w 0x35c26becac91ad5 0x1ce427a4d718e2e 0x1ce636a86d306be 0x1ca6bfc57d1ad5)) (q (w 0x6bc0394d81836a 0x87c40241af8382 0x12042c34d83884a 0x361e38b8be09b0b) (w 0x135a6c4c7790899 0xdbc4b74d8b884a 0x27cc07686e51aba 0x11d441186eb118a))))) (q (q (q (q (w 0x1a1440248238dce 0x357623a8c8692df 0x4826c5c6df1b15 0x363e0208d8d836a) (w 0x156c2e34d919346 0x36466c8800e9b27 0x26241e98d331b0e 0x3b4440871716f2)) (q (w 0x1bac1cc88971102 0x34ce6ae88230dda 0x3576389871508d1 0xe844168d7110b5) (w 0x14a444a82250746 0x11d41cc88151102 0x29a469988230dda 0xe2c4fc881894d3))) (q (q (w 0x3c4d18a851412 0x361c4c884690262 0x2b1c4e08d2914ca 0xe84405880f0e2e) (w 0x204c1e483df0746 0x29a441186ed08ea 0x21840db8ad693f3 0x34a61d183a11066)) (q (w 0xdbc69486e511ad 0x235e4fc86eb14d2 0x235c4fcc6ed111d 0x261c296873891af) (w 0x20841b788c301da 0x235c3a389f90792 0x1bac23a86e514d2 0x4d405444759046)))) (q (q (q (w 0x208e006892a8e73 0x12ec0798d4d0151 0x86c00748d78642 0x21ac4fcc2091257) (w 0x29a60f1826b05da 0x3cc05489ab192d 0x6d44a74d298976 0xd926a6c11b1a67)) (q (w 0x35c63818249079e 0x3944cb49a19342 0x35345194997863a 0xc7407281350152) (w 0x36560898d329467 0x365e66d87d50e59 0x47c6ccc01f00a5 0x14e20bcc06d02f2))) (q (q (w 0x9ec19a86590dc6 0x1dee3a7877a84f7 0x28cc020c041001d 0x36760c985c69b37) (w 0x278a6cfc409098d 0x2c426d0c407153a 0x368458185e90bd6 0xe7442b4b118c1a)) (q (w 0x7d458848578732 0x2e3c1f44b11880e 0x17c0074da38b82 0x3c21184689b4b) (w 0x1b4c38c871b09b2 0x116451d8a3d1346 0xf8c6c98423932e 0x16646888d9390ae))))))) (q (q (q (q (q (q (w 0x36a617682649b4f 0x2c406081e90ea9 0x2c62b589e71b42 0x2de44f3c39f1051) (w 0x10cc2368bd89b57 0x29ac2e2870f0e22 0x36b62cc897f1916 0x1af26d7c5991811)) (q (w 0x25fc33383b3013e 0x1f6a04fc70f176a 0x36c62e38d450aba 0x324a6d9c39910ed) (w 0x1b644d74db58332 0x1cb41d4869106ba 0x1664121870312fe 0x32604b80c8935f))) (q (q (w 0xc1c07289f1001d 0x209c18e8d41148e 0x90c3818397072a 0x15ac52a430786e2) (w 0x291e384872e93e3 0x1a4422986c315e9 0x295658a8539148e 0xd741d48bd101da)) (q (w 0x1c0c67e831506d6 0x18fc01e8a689b6f 0x1b0c039863900ea 0x3f419983cf065e) (w 0xc541b58c8906ba 0x1da43818bd101ca 0x29ac219801b0fa2 0x15a421f8a19085a)))) (q (q (q (w 0x22ec29c84a514a6 0x36dc42a88c5162a 0x3b4066862109fa 0xc541b5870317a2) (w 0x29544664a6999fa 0xd7407683a914d2 0xdac18a870317a2 0x366c4d04a5599fa)) (q (w 0xdac18a8d95023e 0xccc3608a698e06 0xdac18a80ed0a52 0x29541238cfd1913) (w 0x36de58a85389b37 0x366c67e836b062a 0xe7410d88609b73 0x4469e4dbb801e))) (q (q (w 0x3c45a843303a6 0x2d2427486bb095a 0x9fc6dd859909ca 0x29a40668355071a) (w 0x28cc36086e103c6 0x188427e8333065e 0x89c1b583150e06 0x3345a4427f848e)) (q (w 0x10fc29a827e94d3 0x295467e8d9b1b72 0x193c6d4886a84ff 0x78c00788d30436) (w 0xccc1978a330dc2 0x36dc29a836b062a 0x1c0c13f88551912 0x89c67e836b062a))))) (q (q (q (q (w 0x263a13fca55048e 0x28cc644c00f0436 0x2c546cdc36b065e 0x1c0c52a824704fe) (w 0x227c67e836b062a 0x29562b48da084ff 0xe7c418882f106e 0x20926d4c6e119f6)) (q (w 0xcbc0f18da9073e 0x20d26d4c36b15ea 0x13f46d48db9873e 0x33f4297852904fe) (w 0x36f61cf883c9b53 0x20c441985691b59 0x1b8c29c843f073e 0xea43108af509fa))) (q (q (w 0xdac18a870306be 0x36fe13f8da919fa 0x20cc6e0c5991691 0x2bd26e1c39f1062) (w 0x3346e18dc58dc6 0x36a413f8cfd1b7e 0x9fc6dc827f1b7a 0x78c6d0889a9b53)) (q (w 0x224c329832f175e 0x13f4294852f112a 0x1f4a6dfc89906d6 0x241466d818d0332) (w 0x36fc44b85991a22 0x13f419d87090ae2 0x9fc416884519fa 0x6366d488991142)))) (q (q (q (w 0x9ea13fc20d1759 0x45c076836b062a 0x23ac381824317a2 0x6341218bd101ca) (w 0x9320c6c70319fa 0x9ee1b2838d05b2 0x2eb61b281dd0719 0x3740d187851639)) (q (w 0x166455d8b490b8e 0x29cc0394da98766 0xbc458d4a73826a 0x36fe1f48d450b92) (w 0x1dd4589878701b9 0x2c4e0c981a3180a 0x36fc175842f0fa9 0x2c4c6dfc3e91a8a))) (q (q (w 0x1ccc38787110d2a 0x2c4e252859912fe 0x370e41c842f105d 0x31026e3cbad04f5) (w 0x6a40aa4dc982da 0x1e143c781a49b97 0x17145cc80dd0106 0x1af206ecabb0b8e)) (q (w 0x317a3c7cbb50c4a 0xf8c2e34c5f8ad6 0x24b26e7ca3f1b9b 0x31c20180991716) (w 0x1df450c84c70022 0x325c3b884a3001e 0x16442ca859d09f6 0x215c64a81e11b9e)))))) (q (q (q (q (q (w 0x21cc21d88710ad2 0x1c1407685290a5e 0xf6c0a084fd01fa 0x36a204cc87b0e12) (w 0x305c58e44038ad2 0x138c51384e9095a 0x21cc29a8871085e 0x166468883b30806)) (q (w 0x2104324809910ea 0x3f41cc887f10f6 0x36ac0c684fd0676 0x20c54940999b66) (w 0x171c2e2878d1717 0x26445454c1799b6 0x164427d86d3133e 0x10ec2b48225182e))) (q (q (w 0x3b4294852f112a 0x1c2427e80fd0e0a 0x224a545c82d063a 0x1edc29a83b91b92) (w 0x15a42af87db112a 0x336c60b86930ada 0x225c2cc8d11176a 0xcec07e89891516)) (q (w 0xe8c384889d09fa 0x26443788a11132 0xb646544099831a 0x2a2e18e838d06ba) (w 0xc746a08b1706bd 0x35062b48dce962f 0x1b1427d89ab0725 0x9340ea83310d82)))) (q (q (q (w 0xd7c21d82df1952 0xc54076852f17a2 0x36ec1974bd186d6 0x20cc43081e11466) (w 0x6345e8839f073a 0x32a625f809906d6 0x2bd26d4c39f1065 0x32a604c8ca90d7e)) (q (w 0x13f468883e31871 0x2f42654cca90b32 0x2f4604c818d0e0a 0x32a45e88dc51161) (w 0x28f457a4db38132 0xe742ad883110be 0x2c542cc8dcf073e 0x13f451ec36b062a))) (q (q (w 0x32a604c8ca91b66 0x36ba6d9c6931615 0x1afc6cd4dc9885e 0xe7c41a833303c2) (w 0x12fc1b58315131e 0x366c58a88b29b37 0x63404c836b062a 0x8340074ca99952)) (q (w 0x171c0a48c169b37 0x225c2cc84a51ba3 0x3f4384856917a2 0x2f46654889909fa) (w 0x2f446e9cb151129 0x32a404c836b062a 0x21ac51989f897a3 0x28841b5839d065e))))) (q (q (q (q (w 0x12fc6de836b062a 0x28865e888a10132 0xc545108b151175 0x2665e8809906d6) (w 0x8ec08f8045001d 0xdc41b08d951a52 0x18aa510c0ed0e0a 0x13ea393c6b10e4e)) (q (w 0x28ce25186b31522 0x27624b6c96d06b5 0x26425f853919ce 0x1b6c5108daa97a3) (w 0x3b45e8859109f6 0x63421d85390e0a 0x36025e8c4bf0132 0xdc44bb811f0352))) (q (q (w 0x20a2654c099009e 0x21d2694c39f0732 0x29a46544d818732 0x14bc6948d810b32) (w 0xc745104a6997a2 0x1240da811e97a3 0x21cc1cb88309953 0x351460e4d298a52)) (q (w 0x1a546458a411b6a 0x191c0cd86290d26 0x21c44148875085e 0x307629488748c53) (w 0x25b25e8cbd11a51 0x25861b88ca912c2 0x2de4314496d99ce 0x18a41cc887a8c53)))) (q (q (q (w 0x16646c0462992da 0x10ec5e8862912db 0x29a404c818d09fa 0x14d43fb88728c53) (w 0x21c4620887497a3 0x25b64b6839910f6 0x2f4431480cd01da 0x18a6534818d09fa)) (q (w 0x32a44bb8a7112c1 0x32a4039496186e2 0xdc44bb89d907a2 0x20b42b58d3e94d3) (w 0x13f45198a6914e3 0x14bc21d87050132 0xea44ec4a69831a 0x2624ecc09914d2))) (q (q (w 0x276444a4a6992c2 0x13f44f849d98a52 0x355c31649f1912e 0x138c35986b70e62) (w 0x224c323842f17a3 0x225c4f888950a6a 0x13f4534882d13b2 0x63444e809906e2)) (q (w 0x225a4ecc62910de 0x310444949f19692 0x225c4f888950a6a 0x13f44ec80cd01da) (w 0x2766314818d113a 0x1b6c2518a2114e1 0x14bc44a843b09f6 0x225c38280ed0a52)))))))) (q (q (q (q (q (q (q (w 0x21bc4ec85910b32 0x2640c684fd0c52 0x276618a8a208c53 0x1b14510c8eb0669) (w 0x339c2c884fb192e 0x1c14297835f0876 0xc5404c8371031a 0x2641b88db694d3)) (q (w 0x29c63148a69062a 0xccc08f86bf1a99 0x248c4194c41862a 0x350451e49239162) (w 0xdc427e8c411246 0x36a2491c04f0a6a 0x166402783711882 0x29c404c8a691246))) (q (q (w 0x23ac19749238c52 0x394538c37114d3 0x248e31480991246 0x226c10b86e10669) (w 0x15ac51984c7080e 0x224c1d489d9105a 0x14bc1af88950876 0xdc427e87050a52)) (q (w 0x27660c683150132 0x1acc1138d550e61 0x85c44d84e3160a 0x14e421786e3066a) (w 0xc541b884fd1126 0x13c6204ce7912e 0x31e44164c4186e2 0x13f408f81891882)))) (q (q (q (w 0x2254027859906e2 0x225c2cc8ce70a6a 0x2274314809913b2 0x28820c6c923031a) (w 0x27c444a89d98dc6 0x3b407288970b32 0xc54491818d019a 0x26604c83710c52)) (q (w 0x232a0c6cd3b001d 0x16646a040998132 0x26604c88d88c53 0x4841b28c6d00a5) (w 0x1c403681a9030a 0x27bc51884f30db6 0x14e07687050876 0x2cea0c2c48f12e1))) (q (q (w 0xdac43e49238b2a 0x35dc6c649718732 0x27be1e883cf00e6 0x1c6c03885b509e9) (w 0x371a4f8c24d0da6 0x372444b4a21863a 0x2644f780531126 0x2a4427a4a318c42)) (q (w 0x132444b84a30d66 0x20b4061856b18be 0x2641d483531462 0x30e289836b10de) (w 0x305c2c889831441 0x144c38287090ad2 0x15a406e43538282 0xd4c44b85991692))))) (q (q (q (q (w 0xfb4289833b0282 0x188404c80fd0186 0x30e4b8836b10de 0x3340768dc1112d) (w 0x2882061c9710186 0x14c4f7836513e2 0x14e0f0831d0e0a 0x172206ec6df0aa1)) (q (w 0x37443c41e1810a 0xd94113862d0bce 0x13d42c88a3f0752 0x24a4259842d0876) (w 0x268a1a9c6210e0a 0x20a42ad8a3b15be 0x141c1cf8dcf10ae 0x2641a988750b32))) (q (q (w 0x19240618873063a 0xd4e1b583991082 0x25fc1cf8d931051 0x166428384e50d66) (w 0xd4c06680ed10ea 0xdac1cc80c310e6 0x3b402989888187 0x13a4217849686a7)) (q (w 0x19c3c6816d0b92 0x1d6c3ef87b90772 0x1a4c2b6855f0ea2 0x34445da8cdb182e) (w 0xd4c44b85990a0e 0x26419d80fd105a 0x21bc1d187090c42 0x30e061836b00cf)))) (q (q (q (w 0x494091808d129d 0x2f221a9c70501da 0x100c6884551808e 0x39400747b990ea) (w 0x1afc10d8209162e 0xe7457a832f10c2 0xc741a986210c52 0xd4c19d80fd0f72)) (q (w 0x28f445847b9863a 0xd4c46e87b910e6 0x30c04c8399063a 0xd4c6d38d808f73) (w 0x360246ec099063a 0xc741a988dd0a0e 0xc7458a8dab0132 0x32f23dcc0c30f72))) (q (q (w 0x62461c48dd8bce 0x141c5a480cd0246 0x25c618e8353112e 0x225458a87b900cd) (w 0xd4c44b859912e2 0x1ee40618099063a 0x4942a8843a80cf 0x1c140768c0b06a6)) (q (w 0xe5c02988348187 0xdac43b839510c6 0x14e31080ed0186 0x1cc40398075140d) (w 0xf3c4d8867f0cf6 0x2a2c4cf88c70752 0xccc35f86c10dc2 0x1c241b5831d0c42)))))) (q (q (q (q (q (w 0xf6c19781e31b72 0xe6443b836b0e12 0x19c44c8053117a 0x4c46e540538132) (w 0x17c6c7807300cf 0x35c442b8d31001e 0x1c0c07688d7063a 0x2641cc887b10ea)) (q (w 0x2de4414439580a6 0x108a1cac395072f 0xea442b8a651902 0xe643148d1110e6) (w 0xe561cb83950a0e 0xe521cbc4b31b15 0x18a451e4395873e 0xdac1a988c30a0e))) (q (q (w 0xe5604c8395063a 0x364204fc09f1b61 0x3b427a86d30976 0x16442cc8091112e) (w 0x15a460b8b791312 0x26407e87090746 0x144c029889d0e06 0x9a22a8c39510de)) (q (w 0x154444a47b99886 0x363c0394551872a 0x1f4c6088161001e 0x1cc466d8a270752) (w 0x224c2c8851d0ca6 0x2f346b8842d09ea 0xcec07689290966 0x20d64cb831d0e06)))) (q (q (q (w 0x305c2ad84231311 0x20d444b85990a0e 0x26407e81410e12 0x21bc2a883ed113a) (w 0xfb61ca8053108a 0xd4e1b5831506a5 0x129438485691ba1 0x374c2cc80fd0a26)) (q (w 0xc541b58353112e 0xd4e04c839507da 0x34cc09143959a1a 0x86c104800f01ca) (w 0xc541ce8863065e 0xe543818db906d6 0x14c1a988c91132 0x31945e840538132))) (q (q (w 0xe562f388fa86a7 0x13521f6c0e50249 0xdc406144238946 0x256c6b9800e8187) (w 0x1c0c1b880ed13ea 0xc1c02945518486 0x139435989ae860f 0x10bc1a948358b32)) (q (w 0x26406143538c8e 0xdc409240c380a6 0x3a46ba807291af 0x21c40278c9b11ae) (w 0x16641cc887b06a6 0x253a46bc3711b02 0x48c65480451792 0x235a4adc371024a))))) (q (q (q (q (w 0x235e06180530132 0x14c1b880990249 0x16645a487f692e3 0x260c5a488729307) (w 0x36042cc8971019a 0x6a409149718186 0x25b4066897700e6 0x2644b88049009e)) (q (w 0x25b6061805306e2 0x4a41ab81511011 0x1afc26a8371024a 0x81c34741258d9a) (w 0x25840728359001e 0x1140278c7d1ad6 0x135426b857d024a 0x235c35f86cd12da))) (q (q (w 0x230a092c0530132 0x30c09283578a0e 0x20d46c040c39b56 0x23846ba82b2824b) (w 0x256c06680e9024a 0x279a092c70306e2 0x30c2a88125060e 0x343444f80530132)) (q (w 0xdc41f68a688187 0x49604c80530186 0xace35f83711855 0xc1e0298a710185) (w 0xc1c072894f0245 0x30c18a83710132 0xacc02981250092 0x31f2029c0530186)))) (q (q (q (w 0xcd410282171a02 0x26602780450dc6 0xdc404c83ed13b1 0x87c5ab4099862a) (w 0x14e02988d88187 0x49663e802709ad 0x2a1c10bc39d10b1 0x12ec39c42b3875e)) (q (w 0x8341acc00f060f 0xfb637083370442 0x154625d8c850151 0x131a347c31707d9) (w 0x222c20387398ad2 0xbc459f4835910a 0x1e1c5e388d78eea 0x1a542ce80df0f06))) (q (q (w 0x28bc4748313134e 0x20d4470c22f0672 0x14c07e864b1466 0x1b044d5836292b7) (w 0x78c251833709f6 0x101c2f3860d106a 0xea41d78cbf110a 0xc5c325805312b6)) (q (w 0x1ce241ac43f0876 0xebc39cc4071466 0x20d44218849109e 0x10fc21d80530d1e) (w 0x2214587888a8d1f 0x221241ac64b11c2 0x256e1d78cbf161e 0x20d44248b0f109d))))))) (q (q (q (q (q (q (w 0xcdc0f183ed12b6 0x3f434786cf0d7e 0x9fc19b468f80a6 0x305a4adc6e1106b) (w 0x13ec58685910e12 0xe9c35f86c50f66 0x78c0f88693066e 0x101c2f3893b0c56)) (q (w 0xc5c183895b1136 0x211444a822f0c96 0x14c07e868f1102 0x10fc21d83270282) (w 0x46427e843f0a72 0x2382347c05306f6 0x220c42383af121e 0x19241d788e08f67))) (q (q (w 0x14bc443884b12c3 0x225a3d9c0fd0f66 0x1a3c3d988930a5e 0x78c52a468f80a6) (w 0x233c39c86bf066e 0x22ac487831707da 0x223429783af0876 0x1a3c44e88c1116e)) (q (w 0x14c1bd811909fa 0x139458988848d1f 0x322c4d386b30672 0x1cca39cc59912fe) (w 0x1ad41a38daf0c4e 0x3f439c47b3976e 0xebc3d9496d89fa 0x1ece2cc88431092)))) (q (q (q (w 0x25b41d784031109 0x1ecc27e805301fa 0x100e02984fd0d1e 0x4d45f086d30151) (w 0x1af4394862a92db 0x256c44d85e712e3 0xea419f831712da 0x19242528cb51352)) (q (w 0x22044228895045e 0xdec08c84fd0806 0x100e347859900a6 0xd1c4bbc22b0fa9) (w 0x1c3c38885670e66 0xebc5db8dad0d6a 0x214444e88b7111a 0x166429c843f0806))) (q (q (w 0x13f4029868f09ba 0x2e4c17887708807 0x16fc39787db07d2 0x368435885e90ace) (w 0x16742ca84070c1a 0x11246d1872e8d1f 0x15a4552867b0cfe 0x1b1427d842d0e12)) (q (w 0x165434781e3066e 0x101c3298a3f0b22 0x1c0444183ed1116 0x13f444388850a5e) (w 0xd621f6c6210232 0xe74430488d8232 0x884106888d1307 0x223637089fb066e))))) (q (q (q (q (w 0x265e432840710b9 0xe744328da110b9 0x8c10d815f0ab6 0xcdc0f18cfb09fa) (w 0x18343588bb6933f 0x219442e89970d1e 0x13ac31e468f99f6 0x1ccc38386910dba)) (q (w 0x1322275c701176e 0x2f1c2548349012e 0x279445447078ea6 0x1c1c0188013002e) (w 0x8ac27585bf0ee2 0x99413581930346 0x75434782ed07d2 0x33ec11181cb0bf6))) (q (q (w 0xd624d5c1e309fa 0x267c4d589af8412 0xe7442f499f866e 0x300a4d5c3370436) (w 0x1704115892d0ef2 0x99401b85950b3a 0x2ba433e84eb07d2 0x217c2fd81d505da)) (q (w 0x78c27e86210446 0x228c4d589af116a 0x13ae67d8337133e 0x112c2e0826107d1) (w 0x21744cb868f0892 0x13ec216839d19f6 0x36122fdca3f0b22 0x57c0aa80290a9e)))) (q (q (q (w 0x34e41ac499780be 0xfa41308da086b3 0x112422585c10b7a 0x244007499f880e) (w 0x17ec4d5c997060e 0x26ac42f45fb8e02 0x1b1419685fb073a 0x46c27e852f09d6)) (q (w 0x13ae1f68119023a 0x1d9c01e801316f5 0x64c0d1822b0eba 0x193c1f4826504d6) (w 0x1d9e207860c8bf7 0x37c1a486b9178e 0x1d743b880950f0a 0x86c104859d001e))) (q (q (w 0xbac1768861147e 0x193c0f185fb05e2 0x1f5415f824a9357 0x19fc2ca84530122) (w 0x28fc34888610cf6 0x291c384839d1562 0x26ac19b86c30d7e 0x14e445888bf087e)) (q (w 0x188427e80fd09d6 0x1c3c57c42bf87da 0xafa1f6cbb70e66 0x100c029837b111a) (w 0xafe029837b062e 0x2ba46d080371949 0xbb617681f10cfa 0x3c275c21b132d)))))) (q (q (q (q (q (w 0x32fc17688590122 0x14bc44186530566 0x221c4428317060e 0xafc1d783b30762) (w 0x46408e811b09fa 0x1f6a15fc05306f6 0x1c446d687cb0ace 0x36bc4bf84330e1e)) (q (w 0x188421f88b905db 0x5543698a44935f 0x26ba4ecc1350152 0x137429c840309fa) (w 0x1e2404f49af857e 0x2c243e587d10346 0x12944d48daf0866 0xebc1d983b1110a))) (q (q (w 0x166429c843f135e 0x14c07e82bf09ba 0x27e201862109fa 0xafe029888d06f5) (w 0x1cbc1668799046d 0x17a42f58d1d0fae 0x183423c855d0d62 0x1e6620386111b42)) (q (w 0x64254877f018d 0x278c3bfc4c70fae 0x2ac433d867f0b2a 0x50451f87090ad2) (w 0x19343cc8407064e 0x188442483af109e 0x100c27e80fd057e 0x211c029837b1086)))) (q (q (q (w 0xafe04f884b0a5e 0xafa3cccb0b0891 0xafe029837b062e 0x1374176843f0a71) (w 0x210c42483af057e 0x188427e8053013e 0x25dc397409f8806 0x159c2ae86b11a3a)) (q (w 0x7c433e8da10c1a 0x7c452a42bf880e 0x2254275888d90b6 0x24444644eb8ca6) (w 0x256c44d84eb001e 0x194c44a84fd060e 0x46c2978893062e 0x1a5a08ec119023a))) (q (q (w 0x1ccc38783470456 0x13ae2cc897f134e 0x24620f0c08103c1 0xc5c4b6826912b6) (w 0xd0c5848c4303c2 0x1ff427583a9076a 0x36bc06d84330f9a 0x225c21f85991352)) (q (w 0x211444a811d0a72 0x100c310809f1102 0x46427e805306f6 0x1e1c46b8752813f) (w 0x5bc34a80df0f06 0x28bc47483110626 0xebc1178339196a 0x28bc68e8a96823b))))) (q (q (q (w 0x5be1178649196a 0x18e431981d505c1 0x19942068a0685c3 0x183417882eb0e5e) (w 0x347413286b5154e 0xd1c4d383af068e 0x27640074403875e 0x27e04f88ca8c67)) (q (w 0x37a446c39910d9 0x1d7438387850002 0x235e64a8b990ee2 0x31a39cc73905d9) (w 0x12a448cc7590f02 0x278c26381e903ee 0xc1a4d4c4071b42 0x170439849af864a))) (q (q (w 0x96c24883e9180a 0x2e643bc844b0892 0x34f42194449992a 0x10b45138a928b83) (w 0x1a445858a7b0b96 0x28fc3978b990cca 0x226c38485691562 0x14e444986531622)) (w 0x227431d88950282 0x2554115822714fe 0x89d89fa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15717659148632994053505028),(32,729667262072627337),(40,4381515518200931758853165467959428),(41,9371954901326381654134),(50,6346400623618463760516),(51,87421711753356),(53,222654191878160),(72,11611168925),(76,7969952807180618244249),(79,345764107577363285127564784482007359938678),(81,382836206641291283),(88,8052374134706840527387425444798493),(97,8449491586404232265861),(100,25388696716618210167922692),(110,1031443076219551945),(119,9408668240540568117395),(122,7932955736791659724959),(124,117658147291287),(142,314468205850213194672860635160),(146,73752887684684622807498917),(150,1270067323734286354),(158,120407396147332),(164,396363501955981341),(165,436900846807261205),(183,38387748668284466287271977),(188,495233748711197223085636001942),(194,941305654340657184),(198,828761848581210258),(211,29016581061176261829951504),(215,106114550341785),(233,3726467505962992566307),(240,436900846807425041),(255,2211045117288815011800500217724932),(257,1026919682362122292),(267,100067101384758),(274,121501739647029),(282,10846928735012479344649),(284,30829600855720030204313616),(286,783715956098834576),(296,990898032571818124),(300,35738288791561),(317,5071211536932491227927849985130646),(319,125906229436562),(325,71032730632416633300484259),(328,129205569732783),(343,58337423119983486424031373),(345,8449428540405481742399),(351,11601985131855169564827314381151326356718594924585),(368,609136625549358428175966994597),(374,2576158204344220958474122383917118),(387,968371786956849299),(390,218256615301124),(391,454892702174224403),(407,12349513892),(412,463904850171019305),(418,34088551759894),(422,112161797202077),(423,1153027619828342941),(424,75565612191691829754962067),(425,3732416491514034475475223639154761),(427,14362091609),(428,64986330624385616006119524),(429,855785096552431766),(433,137451705639066),(453,6494033124647932264501),(456,12752076954),(458,468430992873725993),(459,1031443076353794181),(493,572024229798092847),(502,2576118587843931478344164735959056),(513,172883050618395255913501818510451417595940),(527,73753035317191153861034117),(529,1098999269854715987),(531,604183958513321706073128992909),(548,6378258778879513694843590951403711826805242343594964679974935),(553,74357719596934553291792550),(556,117109599527069),(560,222658218901580),(570,974901),(582,2787889910604369205879684645435629663971057797),(600,14647120165776485146642),(616,9113790571682373214404),(617,120960776315076),(621,382835107532316680),(629,7423676387373565113074112522543145),(633,999917878962077846),(636,1278005),(646,7379161548077886939161),(674,7121298997547969659037),(677,9076793500193768792262),(678,9445881518899032973502),(680,628947897159989207148361072787),(688,4685909893919765954589),(699,32040076413534074370097180),(708,1153061708246114494),(711,129207650459860),(713,32040113316027771239383056),(722,14462679751585358856222),(724,7099155351487940967603626408411166),(731,531454995149824019),(736,3763460089244863840260),(742,1098978926540431524),(760,14499618279578013556770),(765,1126319676707393929504775545351825781644623896),(780,1062977070777794724),(783,553993337607725124),(788,38387748641263419956830273),(793,440758946115448926011147862148),(795,1071984270166769830),(797,531458844581601302),(801,486445391383535689),(830,481942341511651369),(833,4021867644610805334060),(837,15906668716),(839,170628125823963889470012875066090457480634341639135268),(851,100617462063273),(869,120960574849203),(899,7971279155892918687289646726266884),(915,38387933203288546393972774),(921,69826371108926),(922,3837319124235667931153),(924,19366926235330580429290906030772298197707790819352),(925,3837377660033761067016),(928,1153061708313116862),(929,65289927187904618030112904),(933,117110136479907),(935,213857293451268),(936,213862125879372),(937,216056316706820),(938,218255339962372),(939,16624242828372074685399044),(940,220454363217924),(941,220459195646028),(942,217706389553168),(943,224852409729028),(944,224853215133712),(947,3837377684775725465605),(948,3350793),(950,3219725),(951,213858098855952),(952,215507366297616),(953,14757800630218742456338),(954,220455168622608),(955,15052948535398095282194),(956,3763523139640452431888),(957,152284642295812),(958,3219733),(959,1182064734388749946954151285549761071923003413),(962,3252503),(964,3350807),(965,3219739),(966,572024230804463647),(967,2576168112700459921436119235354674),(968,3318049),(970,58337054131051664845045813),(971,3350821),(972,21103644626024374687175358335987253294),(974,3350823),(975,3219755),(977,1807988108998335512592),(981,3219773),(985,288589690493619209703621491334016441786408),(986,3187007),(988,257520848090868980952139612177),(990,423386199433338905),(992,3219781),(993,3252549),(994,3285317),(996,3187015),(998,3252551),(999,3285319),(1001,2361466997901248151568),(1002,4095654622005155168302),(1003,217710416576588),(1004,532372554574101435022629511328),(1005,216061149134924),(1006,224307486343244),(1011,3318111),(1012,119860459053227),(1013,527418074038609775691406917768),(1014,982955825293259964260374749202),(1015,628947292955396876607883231400),(1017,138003206545604),(1018,117110941868213),(1019,116561118134325),(1020,1148553160883421374),(1023,117108324352147),(1026,8707894651364685938852),(1027,1416263397510015110796392331549878651709440004),(1028,16577446042),(1038,123155503587413),(1041,609136322690525066581593317528),(1050,1099004215307944082),(1067,12081004609),(1094,100067638255670),(1102,1373278402660877460244166237895530489472538409739894464536),(1131,88306944300614222121625407805516539365187780566253591),(1133,8449599696438547857609),(1134,56631627194409),(1135,117657945514073),(1136,21103604058729286973118767725164175384),(1137,3579078226250094084125),(1138,3468384250457521315862),(1139,3579064714899979952159),(1140,4058752127206357917737),(1141,99517145063570),(1142,125356406538277),(1143,123706736386205),(1144,8707723487088370475148),(1145,3911115109376611991556),(1146,262473817026242664836754456580),(1147,680108419080183858),(1148,1026915284316102803),(1149,468429893160771625),(1150,486445391383207977),(1151,69823915659915026832359586),(1152,123708011561121),(1153,126456052408487),(1154,436900846807285789),(1155,8707655931444088512657),(1156,14832058476),(1157,4058752127205888016406),(1158,21762362033678585266511876),(1159,126457260343401),(1160,123706736386201),(1161,134152768102564),(1162,117660629778485),(1163,117661167190105),(1164,15717290159701176636030980),(1165,35667370430758769427669033),(1166,9076798002144061595798),(1167,4685909894469522219040),(1168,100065961246871),(1169,4685909893919766388768),(1170,9003042553245503996037),(1171,134152768102547),(1172,9076770979996407218326),(1173,815246651384152210),(1174,3911115109377417396240),(1175,1004422574141300882),(1176,9003056068991047327908),(1177,833265447134036008),(1178,64382716314359581811826824),(1179,436895897662758932),(1180,4501537037571811065906),(1181,56631627382820),(1182,833258850064269364),(1183,97318120980524),(1184,9408839395470833500310),(1185,1098999270056067285),(1186,1148555356886417562),(1187,1098979476296245411),(1188,106114751733918),(1189,8560158545546373832840),(1190,869295345141883030),(1191,74355727132375418508853392),(1192,118210453495961),(1193,12953575568),(1195,34088551882790),(1196,30240126828564),(1197,125906229543058),(1198,8560320698775009566884),(1199,869292046472790173),(1200,314467903397397362131052339224),(1201,8523368657784919367830),(1202,139654017663153),(1203,1098977826827509923),(1204,1125997774183284880),(1205,1466500),(1206,855781796272586899),(1207,71032841529075849917472932),(1208,2576158204948905274243567503949862),(1209,140200686117008),(1210,124809335472341),(1211,274854729019115365489080344615),(1212,1148553157259223190),(1213,97318390276254),(1214,137450900168863),(1215,572024229395619902),(1216,292185285143130405016711774231),(1217,117659287601217),(1218,414377898519330841),(1219,9445881521098324631742),(1220,12886310965),(1221,17114325136),(1222,9408708773487305965718),(1223,123156845822017),(1224,137451235827885),(1225,140200686010522),(1226,9003074085041038721187),(1227,554661217051602066314928128133),(1228,8523395679382683590806),(1229,8707908163813708046537),(1230,468418894219214865),(1231,141574248110186152124839807446498358575145),(1232,75566386945932976112976016),(1233,1126000523767685264),(1234,1103482525630832781),(1235,69825297104947),(1236,141574248110178724484604095154951748288536),(1237,10747507821232844678062772415757056522899422244805146550018072),(1238,499958389490360388),(1239,118208037306515),(1240,59380540940324),(1241,105565330522165),(1242,824254399589310608),(1243,1040457422299799716),(1244,1126029112211030189),(1245,97318457319582),(1246,140203706269879),(1247,1031430429687971993),(1248,137451906982042),(1249,3800358072196287201288),(1250,3800484172986323378212),(1251,74356870835014338048475289),(1252,1062978716286877836),(1253,328785314464317460),(1254,3800421132488084480041),(1255,8707786537483153735837),(1256,73752924623208766164541603),(1257,9076653869361651851427),(1258,455615133428830169469295992983),(1259,990904629574500509),(1261,990898031430934668),(1262,3246955742287815188500),(1263,3578997135614385790996),(1264,7932955736791659724953),(1266,31435797948646748888268820),(1268,3579051192003785310228),(1269,106115020202153),(1270,29319956425911907836411924),(1273,17047142519),(1274,968375087236694163),(1275,3726571092053158297625),(1276,99517413499026),(1277,125906229543085),(1278,1031430429688086697),(1279,391859898771775508),(1280,968371786755547283),(1281,4353927054535982620742),(1282,3247018800379179769876),(1283,38387305910397901178519568),(1284,106114751766686),(1285,8707655931444424056965),(1286,391847256133091353),(1287,3394597273062567346196),(1288,9076626847211916255271),(1289,454893802491289620),(1290,16624427273292065200537604),(1291,486439343197167636),(1292,436897548071485460),(1293,139650863104126),(1294,7969952817076222853253),(1295,9408668240540568248489),(1296,75566940559930968700682390),(1297,16376045732),(1298,139650862661685),(1299,31435650374687562276347921),(1300,531454996156563478),(1301,9076653868811560337447),(1302,1098997070764351684),(1303,463904850170945558),(1306,77078245471474781429055651),(1307,3246874668697624141832),(1308,5571448183400665071686),(1311,69826907979838),(1312,4353868500592994476102),(1313,120957017759891),(1315,69826908110910),(1316,609138438938069845619039060134),(1317,131403183644834),(1318,9076770979996205047831),(1319,9076798002144061571095),(1320,15301713965),(1321,4353827965997123420182),(1323,106115691372688),(1324,9445602261633181343881),(1325,981896881704902803),(1326,74355948497810652570968233),(1327,74355948493304303560368272),(1328,74357129233564152391721113),(1329,3837377677628765667349),(1330,129205368447149),(1331,137451705573539),(1332,101167217844370),(1333,50583374045252),(1334,9445602257235738861721),(1335,1148541612991053984),(1337,6420246148357993767059),(1338,14362787959),(1339,121510733267122),(1340,995408229403304106),(1341,8781690636508180562086),(1342,117110337872019),(1343,463904850171043881),(1344,1067476271821963476),(1345,9445602264933259804825),(1346,106114550341789),(1347,15369412781),(1348,972878685320454167),(1349,75566940559930968767914152),(1350,1409077),(1351,8523395679932774949014),(1353,19344510362924130330935312),(1354,62870636635070970534658181),(1356,29620711947609596695445539),(1357,4648867771588662247440),(1358,257522056942901639629253148693),(1359,130307900031154),(1360,74356870862036485904154771),(1361,797232803167412382),(1362,8523710556),(1363,486445941139071012),(1364,8449410519962276364451),(1365,436895896656183316),(1366,15301681193),(1367,3984965149813551734820),(1368,67077457846357),(1369,15302197353),(1370,3837386668332527419400),(1371,8781695141208057897161),(1372,4353927054535982620710),(1373,50583374045204),(1374,140200686010538),(1375,17114259626),(1376,21762361988639290457923588),(1377,1099008615502201037),(1378,73752334255336413428293802),(1379,120409476751517),(1380,75566940582470409327886514),(1381,8191327264458147430550),(1382,109961364119641),(1383,77682191642742458437296268),(1384,1144024266716463193),(1385,995412628389208211),(1386,990910679573217461),(1387,869295345007591577),(1388,8634035601530407985285),(1389,7121298991500185804953),(1390,1148547663124029610),(1391,138003475005653),(1392,6494033130150792765585),(1393,117659959255191),(1394,1026943871617933408),(1395,1148547113166889158),(1397,797232803100295327),(1398,3837170490052855488520),(1399,3394597273063909392389),(1400,292172589650920822259486687236),(1401,5192928283521803088329183917916185),(1402,134152700993689),(1403,609138438975003869461706629321),(1404,4095654622002202001424),(1405,414379549934166035),(1406,3837107435809445978117),(1407,3579064689608527872017),(1408,38387305919409498479771664),(1409,30528623955072462795079700),(1410,4353895527687310065702),(1411,463926291654434857),(1412,3763460089245669244944),(1413,38387305919409498815537198),(1416,257522057127369080366684348457),(1418,117110337872050),(1420,436895898602283033),(1421,3911115112128210075664),(1422,1783495275789672464),(1423,67707963330589116440182935),(1424,9076653868811559428119),(1425,436899197540278292),(1426,869295894964731967),(1427,101167217877125),(1428,427891998285537300),(1429,3505277726508231893012),(1430,292768063391211537),(1431,396363501889232916),(1432,9002875898615794270360),(1433,3579082731499056005151),(1434,1098984424232886450),(1435,134153372098741),(1436,4353900032386247475235),(1438,3837251552646923583513),(1439,468400752277372933),(1440,1098984424232886436),(1441,486445941138989091),(1442,1765480877145907216),(1443,40877614983828106290012294208568352850),(1444,51682885672982),(1445,3246811620502199762961),(1446,9408947469215358951590),(1447,1148524020133961894),(1448,334869421927225035357501515223408325107720),(1449,3579064683011458121748),(1450,468400752277348360),(1451,7231902889800170012805),(1452,3837377657284981891077),(1453,9003074083389556687011),(1454,9445881489759424389280),(1455,30225064149928122012286980),(1456,9408938480160462266546),(1457,9003074084491283210404),(1458,31433584114150981452881941),(1459,31435318297265438485454873),(1460,3837170491702525632520),(1461,31435318265738591692202009),(1462,3579064697305511960584),(1463,414381199403425860),(1464,3246847647099859902472),(1465,134152566636707),(1466,14905257468874591666192),(1467,5638727773255976118991888419274760),(1468,12886179893),(1469,31435797948646747076198405),(1470,1031425481885761709),(1471,990887036516016261),(1472,2576128491667399616553449010085904),(1473,2109588495269298967992738181750792),(1474,3726688208735562776580),(1475,292185285143112391168226803750),(1476,1031415580978757704),(1477,24483109237621402424803352),(1478,486447590608248900),(1479,4095654622005155168305),(1480,8707894651363544965293),(1481,499956736397221924),(1482,4501537032622934736915),(1483,3246811618302975180805),(1484,436899747295649815),(1485,9445881489759491432608),(1486,7084369478953727197336),(1487,8523265057399155925136),(1488,8707678449438064148552),(1489,831925025987217026776547139600),(1490,75566940623001157109194899),(1491,436895898602250260),(1492,572010484829167641),(1493,4501537039771236974642),(1494,75566940379783134979580054),(1495,15369437365),(1496,32644723786277426981052457),(1497,2150175606163128555128804287348752),(1498,572024230268117079),(1499,572024229194113079),(1500,69825297129527),(1501,3837386668332997222408),(1502,77380661420849021597499567),(1503,9261373532570816012486),(1504,14295695541),(1505,14295670948),(1506,391847256132993049),(1507,216057726263300),(1508,12282388612),(1509,3837359656632313913361),(1510,69823436044575708728975513),(1511,3911101602428839280644),(1513,572022031244574771),(1514,3246811622151735681029),(1515,71939609568164878675763374),(1516,179777265418316),(1517,38387305919409498479984711),(1518,4381515518200931344485162485579785),(1519,128654404575399),(1520,137451705442451),(1521,454892702778163205),(1522,3173164278886158188548),(1523,2393537275542229060697059556999172),(1524,9002970490153102508185),(1525,9002979499002228711620),(1526,1098999269854716083),(1527,7969961829224554422295),(1528,1098978926540390553),(1529,436884902143983641),(1530,35667370430758769427931209),(1531,25087498400989216531152900),(1532,26598175997108993214586900),(1533,3579091736497542848537),(1534,9002984002601856082053),(1535,572022031244836955),(1536,999917878962077719),(1538,4686026979260921790480),(1539,4686004471159463534630),(1540,4353854988144777797702),(1542,77378373727311667429384349),(1543,134152566751269),(1544,1040435979809480854),(1545,887268507200036962),(1546,7248568412),(1547,21103969179240354177017323686207914008),(1548,436900846807261209),(1549,1098995421160382533),(1550,8006846293676890177588),(1551,4990007617582793217391287194861591),(1552,486445941139406916),(1553,33551602663468981058895918),(1554,1783483733065310284),(1555,1112523262876360900),(1556,7969862735736215904406),(1558,14499672296930857369604),(1559,257522661737785275280213221401),(1560,1769961385082691605),(1561,118780208786918950998032392),(1562,269901457261914398696541405188),(1563,2029371556979827408900),(1565,436900846605959193),(1566,436900846606229529),(1567,4990007617582793537179848369430674),(1569,436900846807162889),(1570,125906430894249),(1571,101167217877161),(1572,14647169687227289714692),(1573,162181052350480),(1574,119687235224578136406892576),(1575,65288746528717261757423752),(1576,572022030170857527),(1577,9445881521098727104687),(1578,25390246441303525124358148),(1579,436897547735506965),(1580,968391031162069145),(1581,544517586435451098012144985773925164531730),(1582,117110136520868),(1584,1098984424098644121),(1585,1098984424098439315),(1587,3578997135614587117588),(1588,97318457319579),(1589,53199119402182096639008866),(1591,990909029500354713),(1592,3578997148809330630676),(1593,118479416344720865891827728),(1594,1747441190741540880),(1595,631424986976067842369496899746),(1597,436897547735506969),(1598,73752887684684622807498884),(1599,1053963823135424669),(1601,69826908110942),(1603,105563317248024),(1604,67706524362956925397893185),(1605,4685909892270431715390),(1606,32040260867454665727688722),(1607,31435650374687562141933576),(1608,120956816351372),(1609,3579091737048036671505),(1610,3579082729848782200849),(1611,999917328065290387),(1612,9076798002144061472947),(1614,64986884076261718724296848),(1615,57430765657770610398552216),(1616,1107991623554752678),(1617,1126029111405682842),(1619,1126004372394074285),(1621,990887036650258589),(1622,134152566636691),(1623,120960977182860),(1624,2109625644955936975099355940069401),(1625,463901001746030614),(1626,4685936917165052977193),(1627,73752924623204367514050724),(1628,74356059205296692592320662),(1629,3246955742287815188502),(1632,25993897577256564964868112),(1633,10256777044239291965461),(1634,1013430872974762131),(1635,3246771085906261729288),(1636,14832099436),(1637,990898031430869125),(1638,120409275383965),(1639,792729753295814796),(1640,743154968391180329),(1641,201763470950416),(1642,55012803256987374534230070),(1643,3246811622151467221009),(1644,3579064689608527888401),(1645,572024230804963375),(1646,819750801170038951),(1647,9003002016999425876132),(1648,1099004215307944099),(1649,100067638165549),(1650,436897548071370772),(1652,549494686386659373),(1653,106114617524378),(1654,12349513765),(1655,6789217030038277103708),(1656,31435797948646747076239365),(1657,3394597273064513642521),(1658,3984965149811403948052),(1659,16376070325),(1660,1474625),(1661,125357748199465),(1662,1573044),(1663,628931272880271853275334295709),(1664,117112149655684),(1665,126459139391593),(1666,130307497607341),(1667,959366238379024547),(1668,98966247579672),(1669,6641512467009475428400),(1671,959379431310467212),(1672,69825498636350),(1673,1031441426817654949),(1674,3984965149811403989012),(1675,7121298997547969519769),(1676,1572917),(1677,16846282926),(1678,54429986775078),(1679,33551602663467881345884206),(1680,4353823461296977666073),(1681,7121298996998213705881),(1682,120895681248669875870777348),(1683,25389360826428660365017092),(1685,1026937274548166740),(1686,121510263423040),(1687,7563957798874498990237),(1690,995412078766850101),(1691,35667112131297494145056841),(1697,14647102133782165250066),(1698,436900846807654432),(1699,26598175997110092726214678),(1700,1031445275444158665),(1701,972894631258988677),(1703,5152207466035533167878189639540876),(1704,9798975523),(1705,118761551593565),(1708,118761550749765),(1709,3246910701343672049672),(1710,17114816716),(1711,13422633001),(1712,990910679573143685),(1713,9224480056518695862455),(1714,680091924392255496),(1715,31435502800738821360656454),(1716,15302459497),(1717,1053968221517553861),(1718,9408947492308324499622),(1719,831925026319303464896424378384),(1720,1040432131183337622),(1723,905319193217540233),(1724,7969822190145161535621),(1725,1153061708312854623),(1726,619044377030187124733630783666),(1727,8634107672321068671133),(1728,117659824472129),(1729,8707894651364685750405),(1731,140200484511891),(1732,17282032968886920589289217169884839944),(1733,1031443076219551877),(1739,314473646569893875051563532364),(1740,900812295524974729),(1741,1031423831544316036),(1742,3579091739248066830367),(1743,3394597273064513806341),(1744,257522057127387096415266742308),(1746,779211806514233485),(1751,38387748641263419956830278),(1753,314470321470447076364236955694),(1754,3579091737048036646929),(1756,123155772080193),(1757,64684209813920352461045825),(1758,139648446742593),(1759,1237835654360820280514395700397278241803804704),(1761,8486403079599613861916),(1762,117110270763161),(1766,3579091739248066830399)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456916,get4 s2456916 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456916 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10cc3e687fd09d5 0x10fc29788971b5e 0x21bc44a8a7f113a 0x14c07e8cf91102) (w 0x26a444544eb89fa 0x194c1938569175e 0x26a2441c1411106 0x233c455889d8ad2)) (q (w 0x28fc4cf83589157 0xc6c0738551085a 0x3c197821b0e02 0xe74347821b0412) (w 0x33ec26e88e11156 0x3f40a08327175e 0x1f6a1acc32f03c6 0x31cc33d867f0b2a))) (q (q (w 0x2ac451f82f105d6 0xd6445485fb0e12 0x2ebc07e832f03c6 0xc1a1acc0fd1106) (w 0x3c18d855181ce 0x1a3e197821b0412 0x14e41ac839d10be 0x26ac197435989fa)) (q (w 0x1ce44438baf117e 0x14bc21f84fd01fa 0x16645dc473986b2 0x1ce444288b11107) (w 0x14c27583590a5e 0x33540074359813e 0xe34384856903ae 0xcbc19986c117c2)))) (q (q (q (w 0x22141cc886d062e 0x14c1ac83a9075e 0xafc42d4359813e 0x3c110821b1136) (w 0xccc18483190672 0x226a15fc32f124e 0x194c15f86e1113a 0x225a15fc141064e)) (q (w 0xafc449852f1a22 0x220404f80fd09d6 0x13f41ac889500a6 0x13ae1928550857f) (w 0x57c0ae828518d1 0x87c02f82bb057a 0x19e404884eb001e 0x1c241128ab11312))) (q (q (w 0x224c3298b111136 0x154627e88950a72 0x1ce62e38b8b0b89 0x14bc44b85990ad2) (w 0x22540a080fd0aa2 0x22041da83b709fa 0x86c42d455180a6 0x2ac40eb8681001e)) (q (w 0x2f841c6889b0e12 0xcbc19986c10dc2 0xea42a8886f062e 0x27c1ac8895057e) (w 0x212c3d982ec857f 0x212427e843f0a5e 0x20fa1acc843075e 0xe64420839d0d1e))))) (q (q (q (q (w 0xafc42283590a72 0x131a15fc09f00a6 0x2abc5818a630e42 0x22cc4538653080e) (w 0x89c229435989fa 0x22f40b784031192 0x2b9436186bf0a5e 0x824007892706b2)) (q (w 0xcbc46381e30436 0x1a441cc8877175e 0x1c241ce872f10c6 0x21341d788b3013e) (w 0xafc44c80531112 0xccc18c8c88813f 0x10a215fc927065e 0x35ac26c4359804a))) (q (q (w 0x114e4d9886c8807 0x36fa29cc5291b01 0x154611583ed0346 0x114e22988830a71) (w 0xe7442c84591255 0x2c5462e811912da 0x221c68883170752 0x86c31945398a52)) (q (w 0x1b8c18b8a2308b2 0x2c54319c11b0232 0x14a41ce8861062e 0x1c442a883468d1f) (w 0x322c4d387330e1e 0x5bc2a8c8e712fe 0x1a3c2cc83af09fa 0x212a229c4530a72)))) (q (q (q (w 0x14c22988431106 0x114e44f809f0a52 0x21dc3718633057d 0x22641ce839910c6) (w 0x1cba04fc09f08a6 0xe7c41d42bf8c3e 0xd1a29cc09f08a7 0x102449b46338eae)) (q (w 0x12444bb468f8182 0x17143878711068e 0x1cc465a89a70e66 0x1f5c05886828d87) (w 0x194c2b585cb0922 0x1aec25486328f67 0x1a3c3d981990292 0x1674332852f1126))) (q (q (w 0x28fc39788970b2a 0x2ac427e83a51a22 0x19945d941998e12 0x15ac6418db50296) (w 0x165405887d68c67 0x19fc33d86530c66 0x16640a58aba8163 0x2c4449852f112e)) (q (w 0xedc1da8a871136 0xe8c42d886f0332 0x13f438483a51562 0x22542b580531102) (w 0x27c29c8845105a 0x226404f8db88163 0x27342a840b18162 0x20cc41783af0b32)))))) (q (q (q (q (q (w 0xe7c27e882b104a 0x27c05885290a6a 0x15bc602419980a6 0x1b0c06d8347059a) (w 0x23944bf89a70e66 0x271229cc5991b6a 0xbd434b889b03c6 0x216c3328a871786)) (q (w 0xe942b88aa51906 0x200c3d383a310de 0xedc1da876100d6 0x224c2cc8db50a72) (w 0x2204422882d112e 0x27c27e80530332 0x2c605885290a6a 0x22620ccc2cd07d9))) (q (q (w 0x27e04f80b11b72 0x223a058c6cf1931 0x1a4452443ed80a6 0x1ad44d3872f0b22) (w 0x1c041a28349044e 0x154616683468a73 0xd245e386bb1b3d 0x15ae64a88d70ee2)) (q (w 0xfa4178825b1b11 0x15ac2b7c5bf0b7a 0xcda2b5c22b0452 0x33429c46338436) (w 0x1a3e21b8a8f0a73 0x1b8427583171069 0xcdc66887748d87 0x1e1c21686c5144e)))) (q (q (q (w 0x1cbc06f84f309ea 0xd1435a8313019a 0xebc26e856b068e 0xf22b5c59d0b22) (w 0x8ac3b18269167e 0x1f543a88b8f00d2 0x1a633f872f0cf6 0x15ac45487091562)) (q (w 0xebc67d88ab0e02 0x13744b08513064e 0x193c034456b8b2a 0x1a3c46787091562) (w 0x16442ca856b087e 0x25841d7831718a2 0x1a636180fd09ba 0xc2436d8a4f0691))) (q (q (w 0xfb404f80688ad7 0x258445b406999f2 0x2c0460289388f4f 0x8ac2b78449080a) (w 0x10162ce83af068e 0x1cbc30686651919 0x1ae41888313154e 0x128c20244498d6a)) (q (w 0x15bc0668c9509ea 0x11241a383490456 0x16542c884dd075e 0x27ec42f44058b3a) (w 0x31442c8856b073a 0x265a2b7c701075e 0x1b1427a81150222 0x78c007832f066e))))) (q (q (q (q (w 0x147420284eb0122 0x217c347856b1146 0x22d451f839d0b22 0x1884380856f1a56) (w 0x27c07e80690f4e 0x137467c83ed075e 0x4460fb876680d3 0x334279842d0c59)) (q (w 0x1a60348852822b 0xfb462885991185 0x1a61cf883b00d2 0xd1a1f6c0850f45) (w 0x101616082c517a6 0x13ce2628b850c19 0x227a2b5c22f1571 0x347408a406980d2))) (q (q (w 0x4561178649145e 0x18bc485842d1801 0x11a22b7c22f0c92 0x1d9e19281351946) (w 0x4fa064c2290191 0x12a406f417d82fa 0x5bc4b047a3894a 0x24ac62e47a7875e)) (q (w 0x21641a684eb062e 0x12041cf839d1056 0x21b437184d509ae 0x1164007434d8966) (w 0x12cc6c5885709d6 0xd2418987568f67 0x33428e8a27068a 0x13d40088871085a)))) (q (q (q (w 0x1674007868f09e2 0x28fc27584590b22 0x1c043d9820310ae 0xebc259882910f6) (w 0x219a101c0fd0f4e 0x1ece007839d1a0e 0x1ecc4b184370a71 0xc5c62e8125004e)) (q (w 0x1b8c26b83af09d6 0x1b0c07e87a70966 0x2a1c0928bc28a73 0x15241ce868f104e) (w 0x120429c858b1072 0x80c37184d509ae 0x3f43d383af0966 0x28fa101c34d073e))) (q (q (w 0x80a1a6c34917de 0x1a41cc809f00a6 0xe74543883e8407 0x1c044d888508a73) (w 0x76c41f86dd0d02 0x78c013800f1a0e 0x13ac18b871918ba 0x14e442786e30966)) (q (w 0x135c2c2857d08d2 0xe7c371882509aa 0x27c25982031082 0x171a0edc39900d2) (w 0x20ca101c5990a0e 0x124c3b0453992fe 0x1a3e34b87d51006 0x1ccc2e482cd0c4e))))))) (q (q (q (q (q (q (w 0x1c441a388e709c6 0x2edc35a86b30e1e 0x1b0e2838599075e 0x3c25b8ad309a9) (w 0xe7442c82090436 0x34441d48317066e 0x21b4371839f1056 0x220c43a47a7910e)) (q (w 0x11a438c87668f67 0x1614412c57d1007 0x36ec25b84d5105f 0xe744308bc30412) (w 0xe7c29c48398dc6 0xebc44188390e12 0xe640ed87a70f66 0x1a6034809f00a6))) (q (q (w 0x27e65a8a4d145d 0x5f61c6817d0725 0x3c1c68d4b0fd1 0x1b6c36984b5096e) (w 0x1a444f41db88b2 0x24b4255854680d3 0x14e660f863a88b3 0x2e1a3d3c4010c21)) (q (w 0x1416282864b085e 0xebc324816f0239 0x1a603488ca823b 0xafa17bc2f7199d) (w 0x1dd406382cd0036 0x37c3c187870efa 0xb343ba40df812e 0x1acc3d1872f0f0e)))) (q (q (q (w 0x112206fc0df0992 0xafe43888790c9a 0x1ccc4d38627068d 0xebc2cc82ed1b5e) (w 0x251c493818c85db 0xfa404285ca831b 0x10bc0cc44498346 0x239c6d787330346)) (q (w 0x144c2cc86c305da 0xb041f64199875e 0x172c16283ec8347 0x16746ce42ed87d2) (w 0x131c207891887db 0x1b0e35d83110992 0x37e1a380df0691 0xebc2cc8199180d))) (q (q (w 0xfa40d185ca8333 0xfb41a380df0336 0x37c1cd83af0892 0x144c0cc83ed0892) (w 0x19346d040df875e 0x1904501419b8a26 0xe6e1bb888c8347 0x3a3d1c37710ad)) (q (w 0x215c10a820509d6 0x1e8e42b87a3065e 0x1e8e3d1839d104d 0x100402280c310f1) (w 0x244263800f0d86 0x37c35d831309d6 0x95407e88290ad2 0x37e1bb8c468187))))) (q (q (q (q (w 0x17c108893f0579 0x225c275800f104f 0x19e40488c170b32 0x3f455889890742) (w 0x20e62b48709105a 0x226c1078ce910b5 0x21bc0c686e1065e 0x216a41cc839127a)) (q (w 0x21bc49e83a5188e 0x83c10b48518746 0xe64436839b065e 0x37c061439b9102) (w 0x30e1cd87a30732 0xcbc1ce820f10c1 0x30c0cc8d8106ee 0x30e1cf85130736))) (q (q (w 0x214438485131071 0x30e03480530186 0xe7443980df10bd 0x1a406188950732) (w 0xe643d9886c8187 0x18221cdc5290333 0xc4c15f89ad03fe 0xd3439786b90622)) (q (w 0x21c43268bb70b2a 0xa443c8401083a 0x114108805f1b16 0x13ac048800f0022) (w 0x12cc12a839d10ae 0xebc1cf88290e12 0xe6c034839910da 0x14c0cc80530186)))) (q (q (q (w 0x6641bb8bc08333 0x1dda061c0c300d2 0x2f8400741998ebe 0x30e061889e83ff) (w 0x263a15fc3770319 0xe6443b8377188e 0x1a6061889900d2 0xa2061c7cb0865)) (q (w 0xdc3ab434d8832 0x30e0618a528737 0x1af23bbc1e31445 0x1d645a185eb0e3e) (w 0x29ac00d80c70f02 0x1b0c46284a51576 0x3c327809509d6 0xcdc4fd821b11a6))) (q (q (w 0x3f41cf883d0122 0x21fc15f8855062e 0x144c2b4839d10d6 0x1dc401e8b68857f) (w 0x7dc0f487070eca 0xfa42fd84490326 0xd320c9c64f0a26 0x11a46bb821b00be)) (q (w 0x4e41468285001e 0xd8c1c68be10262 0x2a21a6c091062e 0x25409a86c311ee) (w 0x17c6a7899689d7 0x13ac007821b008e 0xd341d4819305ce 0x20f44d48091115e)))))) (q (q (q (q (q (w 0xc5c289856901fa 0x234c32786c50d82 0x289443f82bf0dc2 0x224445d839d10d6) (w 0x1a446688a100a6 0x14e03488a1073e 0xddc1ce8c4710d5 0x289443f805310aa)) (q (w 0x100a029c0691142 0x64e369871b0e32 0x209215fc0691449 0x46456a84d70902) (w 0x3c25b81350ffe 0x21ac5e180910436 0xe7c1ce8cf7107a 0x14c15f887f0dc6))) (q (q (w 0x1cc2029c0691142 0x1a638885951b9a 0xafe38885950e61 0x185a176c2ed0e5d) (w 0xb4086434d8bea 0xc3425886bc8807 0x17ee621810a89d7 0x125c01f87690fc9)) (q (w 0x43403f8b2f088e 0xfe28a84cd0b96 0x35ba165c2cb0c55 0x18ae3b08b010fca) (w 0x1b0e0868017007d 0xe32383c039092d 0x2f1c5784769862e 0x43400b84cc8f47)))) (q (q (q (w 0xb343248af88f67 0xbb2412c26304d6 0x2e4c31542ed87da 0x207c327819b0cfe) (w 0x11241f6866513f6 0xe7418b880f0e5e 0x1c242b4881d1562 0x11c42e54839901a)) (q (w 0x145455886651602 0x2fcc17582f10342 0x1c242b487310e5e 0x1c242b482ec90a3) (w 0x68428a885110b7 0x346443e8839073a 0x1fc315483980a6 0x193c0cd867b04d6))) (q (q (w 0x172c23889fb103e 0xe741f183e1101e 0x15a440e8ab1062a 0xebc40688130e12) (w 0x125a433c3b10766 0x1e143f280e11976 0xecc1d78b1d0ec2 0x1c1446047858762)) (q (w 0x222a3f2c3650e06 0x193c18b87e50566 0x9ac06682270c92 0x1e140198cd904c6) (w 0x2ea457d85cb08e2 0xebc1d48ab107c2 0x15a438481a10a2a 0xace33f872284c7))))) (q (q (q (q (w 0x24b43f2c67b0e45 0x15a438489230566 0x1f5c6a1810a90ef 0x21dc33f867b00fe) (w 0x2bec43bc9230b96 0xc544fd884f0c52 0x210c38485691562 0xecc1d78263107e)) (q (w 0x98e0d085150762 0x213e01c865304d5 0x20e4433839d04c5 0x98e0298d1910fa) (w 0x208428a81a110b5 0x204a41cc39d04aa 0x234242dc80f0d4e 0x21e64348867950e))) (q (q (w 0x21e428a856910ed 0xebc558862915f6 0x68428a83b10766 0xebc42d85690e12) (w 0x21f41318839073a 0x13d2131c0531a32 0x100a41cc4bb01e6 0xf7c1314403817a)) (q (w 0x216e67682638e4a 0x19ec33f877f0999 0x1a44fd881f0c0e 0x2074552839f062e) (w 0x3464029839d101e 0x15a4131872507be 0x27a457d8cc080d3 0x14542b4862915fe)))) (q (q (q (w 0x1dfe1d983b1075e 0x268461881e9106d 0x3340708a210f06 0x11c43c2807519b2) (w 0x1dfc05786290b96 0x68428a8569154a 0x9541d983af0752 0x1afc363825506fe)) (q (w 0xe7c51186e10d82 0x98c0f1885b00d2 0x98e1ef872500a6 0xebc447836910a5) (w 0xbb2131c85b04c6 0x1454131839d10a2 0x15a438480690342 0x351c1a2406999f2))) (q (q (w 0x35c18388bc84c7 0x12f43b342ed819a 0x324405480630da6 0x2652183c135163e) (w 0x1a446544bd841a 0x18a6241802880d3 0x1d9e47589f9107d 0x48c09480e91aed)) (q (w 0x139a3bfc5371222 0x123c22e4785885a 0x2c1450886bc901f 0x124094481d8bce) (w 0x21463808af6906f 0x216e234858302bd 0xe56681839511a1 0x21de2bd85831005)))))))) (q (q (q (q (q (q (q (w 0x1744b4871b1005 0x32440ac887b80c6 0x86c007813510ee 0xe4134487f9446) (w 0x4d443b81589107 0x222e0488caa910f 0x21fe18b809110fd 0x200a446c38502a9)) (q (w 0x288a401cc9100c6 0x28e440e48998436 0x2bd4410481d885e 0x1dfc456489b90fa) (w 0x1afc360881d1322 0x21a4280836b094a 0x21f446188211136 0xe74384806911a2))) (q (q (w 0x3b40dc81228eff 0x208441d836b0a5a 0x1a41cf877f10fa 0x207638289c68eff) (w 0x1dfc429811d111d 0x9ec07c8362823b 0x15cc159427b862a 0x1a4c5968a068567)) (q (w 0x9ec1d4872f0e62 0x214c07e86211186 0x23bc42d427b87b6 0x299466689a50eff) (w 0x227636089911137 0x131c08286071049 0x158c2538b290e46 0xfa40c7819d125a)))) (q (q (q (w 0x18b2082c2b30a36 0x190c12b85631702 0xacc2f389b1154a 0x27d4495418f8e12) (w 0x369415e4257865e 0x19e412b832d06a2 0x41417382f1031e 0xea439787310d26)) (q (w 0x934159827b113a 0x1afc36086c51322 0x20ec1ed887f0122 0x21f44348315073e) (w 0x1c2442988d1072a 0x4163108d0300d2 0x14ac35f86c5013d 0x5bc456887f1186))) (q (q (w 0xebc1cf8cb11076 0xe5443e888f10d2 0x474082885311a2 0x27e31080691a06) (w 0x21a2082c58308d1 0x20ec08ec39d10fe 0x1a443e86e1073e 0x414445409f813e)) (q (w 0x5be590810a820b 0x6e46628da502bd 0x2724234418f8122 0x19e412bc21b00be) (w 0x160c43b8723001e 0x63c13dc55b0af6 0xe7441d88690122 0x63e3848069073e))))) (q (q (q (q (w 0x17c3bf432d9042 0x1b045f08991001e 0x24443f8ccd14ca 0xea41d7888f062e) (w 0x9ee048827a86a3 0x2e3430584c517f1 0x1c8c2b18b8f0bd2 0x168466943958566)) (q (w 0xe5433d87d50d2e 0x6241f482eb05e2 0x1cbc398827b1116 0xe74159886906a2) (w 0x1c240348aad11a2 0xe5628d839f1076 0x20ec1ca86e10239 0x214c43e832d073e))) (q (q (w 0x275a04fc09f00d2 0xe6404f432d8b06 0xe560668a52813f 0x16865958b291259) (w 0x21a2321ccff056d 0x20ec1a8877f873a 0x16921a8c069073e 0x158c26287db1656)) (q (w 0x209615987230c12 0xadc43fc28511dd 0x20942628a04913b 0x1a4c32085e70c12) (w 0x209638487230a36 0x1a24245887f0569 0x158c4128b8f0cc6 0xb9c44e86790e46)))) (q (q (q (w 0x6241b483e9111e 0x234444582b3065e 0x21a4370820f04f6 0x28fc397839d023a) (w 0x63c410839f1076 0x27c03485b906a2 0xd2204fccf90e12 0xb6466e418f978e)) (q (w 0xb66242835884f7 0x35b21a8c375065d 0x1bfc4bc43598df6 0x209618e8d70890b) (w 0x20e225ec6e10979 0x11d431d48398e0a 0x22762fb89d08c77 0x2ff2450c5271799))) (q (q (w 0x11d451448a98a6a 0x208e18f88229157 0x36ba459c32512d9 0x19142b548b58de2) (w 0x191635487268ad7 0x5e2354c36b065d 0xc7c5d641798302 0xc7e37a85048303)) (q (w 0x1232176c32505d9 0x1944617448d80da 0x14e623a85388a0b 0x208a393c6df1139) (w 0x13fc45a48238e06 0x15ae37b856a89ff 0x368244ec64d155d 0x1bdc2b748b58a22)))))) (q (q (q (q (q (w 0x1236231848c8adf 0x5ac0b489a70691 0x1e3435a834882d3 0x3cc4d7416382c6) (w 0x1bde1078a2282d7 0x22de381824306c9 0x27a45dc67f0c11 0xc41cd409f8dce)) (q (w 0x22f6013800e8737 0x112a45fc40b0895 0x12ac27148c18c0e 0x12ac27245438a86) (w 0x232616c84d2918f 0x2b82467c71b1ad5 0x2b22446c05d111a 0x19c41c948d78e32))) (q (q (w 0x351463a85c891c3 0x2446104886891ef 0x16645fd4919801e 0x24e6107837e926f) (w 0x2782284c509123d 0x365a48fc31506d6 0x20622d2c7db0b4a 0x1c941ef805300d2)) (q (w 0x158c5b740698dce 0x19e4321838c927b 0xdac36087230fd2 0x156c2bd85830262) (w 0x57c0aa832f1446 0x221c007805f0436 0x1fdc4398091062e 0xf7c384839d10be)))) (q (q (q (w 0xe7c41881b90e4a 0x1a604f80691032 0x24ea321c09110b1 0x21ec44347f783c6) (w 0x328a418c3171922 0x30d4304485f8e32 0x21ee49e8b850c1a 0x288a443c71911c1)) (q (w 0xa040e948e18ece 0x1aac0e7834a83a7 0x21ac082883c839f 0x1c5c38c871b119a) (w 0x24f611083368d57 0x41444449558dc2 0x216e02e885a92c3 0xe3414689611346))) (q (q (w 0x25b63558317199a 0x2a044cb808f120d 0x25b4007815f0436 0xa344b089a300ba) (w 0x33345f0886914ce 0x258618b86ab071a 0x14ac086802f10b9 0x1dc42ed87551862)) (q (w 0x1cc03a849b0eba 0x292c23481cb0b06 0x16b43a282dd0ce6 0x126e4c788610dfa) (w 0x265c197804306fd 0x41400780730436 0x126c533828d050a 0x12fc1ef851b0146))))) (q (q (q (q (w 0xcec095838d073a 0x4c45f08ccd01fa 0xdfa082c317071e 0x1afc67b833711d6) (w 0x126e1ef8a4b0e8a 0x8f43aa80750eb9 0x2f424d81cb051e 0x2d242c880a3020e)) (q (w 0xe3c095838d01fa 0x140c5f0833b062e 0x1c3435e423d81ae 0x1d545e385a7039e) (w 0x1dd43ae87710fe2 0x73c03a8072839f 0x2d240518107017a 0xe3c098812b013e))) (q (q (w 0x1be406b8503094a 0xeb4082823d050a 0xea41c683e30756 0xb744774105862e) (w 0x218437e85ad0e8a 0x18a448341cf931e 0x724634821b011a 0x23bc11ec00f08d2)) (q (w 0x73c533828d050a 0x2f84666838d07be 0xc5c1c7814f0262 0x126c1478072839f) (w 0x263c0de8b490b22 0x73c0988be1071a 0x126e1ce8317071e 0x35c24d887f0719)))) (q (q (q (w 0x3f419d839d039e 0x8f418b83a9020a 0x126c533828d050a 0x4140a781cf01ae) (w 0xf7c6668be10262 0xe3c19d838d073a 0x20ec07e83170752 0x23bc4b04105873e)) (q (w 0x27c25f8869050a 0xc5c1c6839d073e 0xa420c88a6839f 0x2b945a8802b0072) (w 0x86c1978369109a 0x3c234805d13f6 0xa14039851b0dfe 0x218c4448a67051a))) (q (q (w 0x33345f08131039e 0xc5c1c6838f073a 0xf8c1f081051076 0xcb2082c3a9073e) (w 0xa14666846911de 0x2334435883d051a 0xea404f838d020a 0x4161ce839f062e)) (q (w 0xe4409a892b066d 0x20f44778091050a 0x1c5c35588cd10d6 0xea404f81050d82) (w 0x4161ce839f062e 0x1d140e7c5911879 0xcdc10a837e847b 0x8f410ac6bf19ee))))))) (q (q (q (q (q (q (w 0x3f414782dd001e 0xc5c5f0838d07be 0x1ecc3a9432d8676 0x1dc420ccc310146) (w 0x14540e5807300ea 0x8543a2449b8ad2 0x292c0078c3b0b22 0xeac1d6832d0936)) (q (w 0xf8c1ef80fd0676 0x2f84095838d020a 0xc5c1d4838f0262 0xcb60e789bc842b) (w 0xeb618b838d05ba 0xc5c1c68a4b0659 0x42c38385ca865b 0x20fc0838c310fc2))) (q (q (w 0x327c066846b06d2 0x774149818108d2 0x1cc03a832d0396 0x85442c86ff075a) (w 0x14541ce83e301fa 0x33341c681050ad2 0xc5c1d4838f0262 0x7763a6873e8303)) (q (w 0x85667b8939066d 0xf7c3a681cf0e7d 0x2264007432d8b72 0x604533832d0d7e) (w 0x60608283a917c2 0xcb661d859103b9 0xea42dc83e307be 0xac40743ad820a)))) (q (q (q (w 0x139c08585cb1b86 0x129406b8a6b0802 0x1bec419853b087a 0x3f41d686e50dfa) (w 0x16e41cf83e3097e 0x60408285690a2a 0x20ac37f832c875b 0xf8c1ef8181075a)) (q (w 0xea408285b9073e 0x11720c0c09f11b2 0x14ec25286eb0f0a 0x27dc0b588af118a) (w 0x234107885506fe 0x11f424081770392 0x5540f180cd11a6 0x249c45989fb060e))) (q (q (w 0x18cc0078135195a 0x20f4234809100c6 0x1c5c38c871b10d6 0x16e428a81810d82) (w 0xf841cf839d020a 0x27c25f83df01fa 0x24ba046c3170752 0x1bac60441058aa6)) (q (w 0x2360468cf882d7 0x6060bf85530b65 0x1a8a0e4c4a70991 0xd7a183c67305ba) (w 0x21dc418432d8702 0x2e44ff43ad826a 0x10c10880288937 0x145660a860a894f))))) (q (q (q (q (w 0xa140988aa31415 0x2f841c6838f001e 0x114427d453b8122 0xb743a245a79282) (w 0x1d9a314c3d5071a 0x562351c255073a 0xa52044c15d0112 0x262c044858f8b1e)) (q (w 0x4d45f0839307aa 0x12fc19b82050d46 0x292c11e4205862e 0xdfc1e98abf03ae) (w 0x3f41028b310666 0x8164c7831707be 0x2f412c82c1186d 0x239c1a2834907d2))) (q (q (w 0x85c06b89e90216 0x1b9437e86ff1306 0x2344c781a1040a 0xf4c0ff42058a36) (w 0x3f437b833306fe 0x814319809107be 0x133208ec11d062e 0xbca0ffc5690d86)) (q (w 0xd140c782c10f4a 0x47443e42058dda 0x1b1c63b838c823b 0x23bc42d423d8d7e) (w 0x4c4142828d00e6 0x1b1c1b1838d199a 0x2232179c11d0efe 0xf5c03988ef05fe)))) (q (q (q (w 0x1dfc10782f307aa 0xcce4958b9c85e7 0xeb404883df01fa 0x26441e9889a8d57) (w 0x1b1c179877f0d56 0x73c11e42f3823a 0x66c24b41cf931e 0x106405e87e1000e)) (q (w 0x15a40ff88650b96 0x146c05181a1073a 0x11a4039846b00ea 0x73c0e58293051e) (w 0x33341c7812b0262 0x47437086c7071a 0x28e12a82f3131e 0x260c4a085a70a81))) (q (q (w 0x15a461e8a6b0b22 0x1b1435f84bf01fa 0x10c0148401131e 0x1a8c07b800f00b2) (w 0x163c58f404381fa 0x10c09a80a90726 0x1b1c25f83df01fa 0x1aec1a340438d8a)) (q (w 0x1f84160819b1746 0x30c41028a15000e 0x7fc4328afb017a 0xfa4376839d0ad2) (w 0x72c0d0808d0a36 0xf5c4c580750086 0x1b8412a80a307aa 0xbcc4c78217023a)))))) (q (q (q (q (q (w 0x73c0eb832e800f 0x2e8a021c6c7071a 0x2fdc3f084c7080e 0x20fc43284030f46) (w 0x146c046839d0ad2 0x262c03a86ed0342 0x85c003837f0086 0x1b841ef80fd131e)) (q (w 0x14ea003c2f3023a 0x1cc02f84a70906 0x2f84048800f08d2 0xa141b18131199a) (w 0x10e363838d051a 0xe1404484870d11 0xbfc4838ae10ce2 0x1b841eb83d500e6))) (q (q (w 0x1c08e8043041e 0x3f45f083328087 0xfa2051c09107be 0x29cc1a281891a8e) (w 0x244426800f05da 0x2f412d820481ef 0x3341a289e90216 0x112400781350152)) (q (w 0x3dc0d0856907d2 0xf7c07e8b9d0436 0x1b14363851b011a 0xf5c4478091052e) (w 0x1c02180a307aa 0x772003c2f3023a 0x232a021c3d30d7e 0xf7c0218591187a)))) (q (q (q (w 0x21f408e82f3000e 0x2345968af0800f 0x1e1cc80068087 0x1f6a051cb991981) (w 0x1dbc5a185970cf6 0x1f843ef840d0eaa 0x298c5d184c70fc6 0x2bec61e82610072)) (q (w 0x3de175851b0ad2 0x13ca08ec4351181 0x98a095c5670aba 0x2cb41f482eb142a) (w 0x1c5c00384528337 0x11a41ee89b8800f 0x222c09c81310b06 0x1b0417b88ef02aa))) (q (q (w 0x86c02f8633173a 0x24418b83ad001e 0x114422a8b568397 0x26bc27d8541001e) (w 0x33406b88c509ea 0x2f435f86c5040a 0x21540ff820f042a 0xfa40488317097e)) (q (w 0x2342b484490342 0x72c4668c3d0b22 0x3f41ef839d10d6 0x146c04f80071122) (w 0x66c1888042839f 0x23340d081cf0806 0x3f444889f30396 0x21ac28d808d07be))))) (q (q (q (q (w 0x10e003809f073a 0x23c60a8c130051 0xa3415d82b50cf2 0x4e42ad858308d2) (w 0x6f432781551116 0x234c1b489a310aa 0x18cc4aa832f0d82 0xeb4007821b00be)) (q (w 0x2e8a0cdc091062e 0x2ec43598c310fc2 0x15a450b87231686 0x42a0e5c51b0c9e) (w 0x16842c980f70146 0xbac0e5867b0cfe 0x2fcc5968afb187a 0x1a9c42a864f19e2))) (q (q (w 0x6842b48a8711a6 0x10c19d819b119a 0x1c046839d10d6 0x27c6de851b013e) (w 0x7ec6244043800e 0xf7c0218a1a811b 0x1362003c09f000e 0x121c34640438d9a)) (q (w 0x3de1908aa08147 0x13520cdc6850699 0x11a20e5c4d71afe 0xa3415a41cf896a) (w 0x77602f802915b2 0x1d9a0fdc57d195d 0x334c34c41ff94fa 0x85e2398608840b)))) (q (q (q (w 0x9aa11ec1651ab5 0xd9c1ae425b83ea 0x191c3164261862a 0x14a131c6eb085e) (w 0x28b2029c1c3035e 0x25546cd428f8a52 0x1b8c0ff8b408577 0x31409588b483ff)) (q (w 0x144432689e50166 0x36c58440b3880e 0x1702062c4e509c6 0x12945a484e301b2) (w 0x10cc273412b8a02 0x1f5c47987cd01b2 0x1404252812b0b3e 0xbce071811e85db))) (q (q (w 0x33aa149c2930719 0x2a7a17bca85050a 0xefc65342ff92a6 0x13a2199c6c10d8e) (w 0x12cc56a434d8b32 0xe34183873c86bb 0x1c2c3f243698e2e 0xe1638c88ce86ff)) (q (w 0x259a1d6c297104d 0x192c44143dd8632 0x114605e8aee8833 0x10cc0198c330f95) (w 0x8bc11581711612 0x1ef41a58a0d0452 0x114e06b84a509ce 0x42a22accc909b1))))))))) (q (q (q (q (q (q (q (q (w 0x2ef2253c035033e 0x105423444e78e26 0x134635f84d0882b 0x12ac5e78c8d1175) (w 0x39465c44f3895a 0xc422644fb8792 0x24b43b884910ea6 0x39c27b4031944e)) (q (w 0x1c8467a40e78976 0x2622288c0bf130a 0x1b7c0c9453b9116 0x157611482668327) (w 0xd2c16780d90061 0x1ae42f785ed1a3a 0x98c520862f0b36 0x1bac117842f063e))) (q (q (w 0x306c55240318ca6 0x101c43d42638c22 0x172c042826a863f 0x213a2b3c19f0066) (w 0x2d6a14fc29d053e 0xbdc0ad458f9a0a 0x164e593800e82b7 0xffc1fc83c71291)) (q (w 0xa8c16882948b2f 0x169e37e873c8b43 0x170663189f9065d 0x261a34cc2c10ef1) (w 0x1a8e1e187170e8e 0x62e069818b020d 0x2a920cac19519ad 0x2512355c55b0cf2)))) (q (q (q (w 0x2af2361c3170272 0x16cc31446e5862e 0x9fc34547078966 0x14523b3cbc30e17) (w 0x193c3c2c68103e2 0x1ece00f80928f47 0x1c36386855f0e45 0x1352275c47509d5)) (q (w 0xae23f1c4b30a52 0x2a1417b8285029e 0x203e1de8d228fcb 0x209e09a882f02b1) (w 0xffc1fc830112a5 0x1d0e29787429063 0x2522419c08d0fad 0x44c4a6417b82f6))) (q (q (w 0xea465c4113835e 0x16642728d11019a 0x1d0c4a681ae907b 0x223a41fc04f01da) (w 0x208442988c30a1a 0x213605d8be28a1b 0x21564d8801d0c11 0x25ba2fdc19f0bf5)) (q (w 0x99a42cc21d0bea 0xe442789c30d32 0x216e01c8ab48d33 0x99a42ec3751781) (w 0x2ac2430c26500fa 0x158c0e446b58d6a 0xfe417e837c90c7 0xc5c4c9486587f6))))) (q (q (q (q (w 0xf0c38b85a690d7 0x197e310865e8b4f 0x197221dc6210875 0x1884127465d8c42) (w 0x10f6310843c849f 0x23522f9c5f311a9 0x188435045f98bf2 0x18e631c88d48d43)) (q (w 0x235231ac63511a9 0x18f446a46378c6e 0x94e31082528c7b 0x240a126c6210499) (w 0x195446a48778c42 0x1c0e38188d48cab 0x235232cc65911a9 0x1c0446a46578cae))) (q (q (w 0x1bee37d88d48e03 0x2352318c63111a9 0x1a6c46a42438486 0x1a7e34f88d48d37) (w 0x235221bc43711a9 0x90446a4247848e 0x92612488d48483 0x235243fc96311a9)) (q (w 0x28d446a4883936e 0x223653d88d49113 0x2352448c621121d 0x2b9c46a47ef8fde) (w 0x229e56e88d49137 0x2352457cb6311a9 0x2f5c46a48b5973e 0x231647f88d49183)))) (q (q (q (w 0x2352466cc1111a9 0x314c46a48cf956e 0x239e4cc88d491a7 0x2352477ca8f11a9) (w 0x208c46a435986b2 0x209641288d49047 0x2352450c8a111a9 0x188454542e185c2)) (q (w 0x214642888d491ff 0xda245bc8b711a9 0x188418343698c42 0x188661f84f6860f) (w 0x171a46ac52709e1 0x20aa3c6c59d0f1a 0x123403946438c86 0x23c41428389070e))) (q (q (w 0x5445048d2f057a 0x11f4243805f0262 0x12362188b388713 0x1aa2415c1f11139) (w 0x12145ef80f90556 0x1b941b38261153e 0x121637f831d10d6 0x984354c3a110f9)) (q (w 0x2a7c37f886917be 0x2dfa478cabf063a 0x2a14234800f090e 0xe8c41d8ac71b0e) (w 0x299c4c8831d153e 0x240e44f88f10e2e 0x4fa483c90114dd 0x3d407b868908c6)))))) (q (q (q (q (q (w 0xd9c2428b7d0a8a 0x2a7c37f890310fa 0x1c5c4c889c1063a 0x227c55f88f1054e) (w 0x4fe0df8a6e81eb 0x1acc0db8cf31041 0x15a42898ab10716 0x4c4504813f1196)) (q (w 0x299c007805f02b6 0x20ec6c38225151a 0xf0c38b86790746 0x94209fc8b9113e) (w 0x256c3454251850a 0x2a04234848b04a2 0x1b9438b86c31b0e 0x9461e18317153e))) (q (q (w 0x2082242c3a510d1 0x2ac43598b1906a2 0x94441d84850556 0x1b9445c86791196) (w 0xa9c142890684a3 0x16443de882091e3 0x24041fc85df06ea 0x2402849018e8e)) (q (w 0x6fc08285d30a1a 0xfec3a0843d06ea 0xb4416e88d307ee 0x11fc241890100de) (w 0x1a2c051868d13fa 0x1d1c35188c311e2 0x22e4447871704a2 0xc5c54f86e510d6)))) (q (q (q (w 0x3d409f887d0786 0x11a2028c89f0786 0x13e2051c4870a9a 0x292c156813f82b6) (w 0x1cf4051832310fa 0x1c5c404838f10d6 0x20ea051c3c30b12 0xfec0c48a85120a)) (q (w 0x1b7c3454251854e 0xb741288a4b1112 0x1bf425985a706d2 0xe1c38b88cb0302) (w 0xf0c02880a30b22 0x3172128c4fd113e 0x252414a837d03ae 0x174c1fc83fb05a2))) (q (q (w 0x162412888f10a66 0x144051817f070e 0x134c44f83c301ea 0x154c23484870906) (w 0xf0c02880a30b12 0xc1c37d40a3913e 0x28c3a0873f04a3 0x28e44f83c30e2e)) (q (w 0x154c153cac308d1 0x1b1c36786db0e7e 0x16240518abd0722 0x14444f83c30e2e) (w 0x2524169824a8147 0x10940a886ca85a3 0xda61be866107ea 0xda413982410a89))))) (q (q (q (q (w 0x13b41ac889b05a2 0xc8c1e185270a52 0x906192810502fe 0x843458a0903b9) (w 0x2342010c425004e 0x21a4504868518d6 0x22b43238c150742 0x156c0a985270482)) (q (w 0x11a401086cb09ae 0x5fc0c081051586 0xf0c1c886790aa6 0x1b9443e86db0d8e) (w 0x2af41928323001e 0x13e409c82a68043 0x1b6c01087450cda 0xe4443e86c70d9e))) (q (q (w 0xf0c38b86e5157a 0x29dc49240218e8e 0x54e56184690d12 0xcdc0c0c3a310f9) (w 0x1b3431482950556 0x19c41e1871702a6 0x2c082883b070e 0x7763718180820b)) (q (w 0x1212082c83b020a 0x77456142418512 0x3c09e80a708d2 0x9cc004810484e7) (w 0x416338883b0482 0x1b7c26c86cd0e0d 0x332c03982850d16 0x9061e18ccd0e2e)))) (q (q (q (w 0x24443487670d51 0x121c2418241001e 0x361c666813108d2 0x19c41e18387020a) (w 0x1a3415681fa820b 0x13e43388ac308d2 0x21ac36386db10fa 0x1d1c0108105071e)) (q (w 0xf0c07a80510146 0x1a2a010c89f0e2e 0xc5c19b827f0556 0x240ee83a310fa) (w 0x120c34440519076 0x255435440a3884a 0x2a1414288690d16 0x3334234848b02be))) (q (q (w 0x28c66586cb12a6 0x121c63f40f58ce2 0x19c444f805101ea 0x9fc10d868a80a3) (w 0x2418b86e3066e 0x7ec243846881eb 0xe8c41d80591996 0x16607a887d12a6)) (q (w 0xe3436086d302a5 0x54e2a78468820b 0x1b1c36d86cb1586 0x1641c880a3020a) (w 0xbfa02cc051113e 0x13e448486cb1996 0x3d443e88d90e12 0x257c27c40a38cf2))))))) (q (q (q (q (q (q (w 0x9c012868b056a 0x3d443e80a3084a 0x9644f805100b2 0x3172028c325001d) (w 0x1a2c1d0887d041a 0x3c0be809110d2 0x121441d405992d6 0x234455982628147)) (q (w 0xdcc0f180a30d0a 0x19e453e86e3066e 0x4d4053883b0302 0x19c4337846700b2) (w 0x13e202cc96b110e 0x1b8c63040a3826a 0x16602c88d8814f 0x3d625987010db9))) (q (q (w 0xa9a082c70306c9 0xa5c34541dd827a 0xcc453e827f1232 0x4fc66488d883f7) (w 0x1a3438d8393055a 0x12dc561867908d2 0x16400684b703ba 0x8364b581fb10fa)) (q (w 0x20ec120c09110d1 0x3c139c3a30742 0x21f444f820d04ff 0x7ee012896b03f6) (w 0x34144809102f9 0x28e051813e82fb 0x121c245817d001e 0x21f4345868908c6)))) (q (q (q (w 0x7ec36086e30dbe 0x227c012805912d6 0x121c24580a2827f 0x1b7c43e868b0d12) (w 0x12dc56140a38dc6 0xe8c539883a83f7 0xf041f58bc310fa 0xe4c1c782850556)) (q (w 0x7ec234868d0e36 0x3c25b80a303ba 0x9cc051c05912d6 0xf74385833683bb) (w 0x77443e800d801a 0x9409f80a312d6 0x118c0be41dd913e 0x1b0436f868b0d12))) (q (q (w 0x16409f80a303ba 0x8444f802512d6 0x99c14c8268804b 0x10dc69088c280b3) (w 0x1f456040a3885a 0x5b44e2873b0586 0xc2c23a834b14fe 0x5dc4dd407d845e)) (q (w 0x222a09fc3f905a6 0x4c44a441778fca 0xd6a0eec3f5071e 0xfbc4a481fb81d2) (w 0x25cc39f420d86f2 0xa664a9838e852b 0x297a153c1af024d 0x29f453442ab94ae))))) (q (q (q (q (w 0xb4e293887e85a3 0x56a17fc43701cd 0x257c50482a50262 0x120423e845e82b7) (w 0xda60e088b48663 0x2d321f5c1c1106d 0x1d721f7c6fb048e 0x118e3f682690066)) (q (w 0x56223fc7031941 0x7fa044c08912d2 0x27544a641ff852e 0x257a241c1af047e) (w 0x257c15a42a38546 0x13b61ba8b268917 0xcda2a6c6e31131 0x1afc61345898fee))) (q (q (w 0x270c2218b068b4f 0x1e4c19482008cdb 0x19b449d42018e9e 0x19be4c587448cdb) (w 0x1cbc39683b5140d 0x281c25580c48ce3 0x6543388b930faa 0x20cc341419581ae)) (q (w 0x76e0ed84d48ce3 0x1a0e626856d1849 0x2d9a344c50b1a6d 0x232a346c6530a46) (w 0x6fc46545318a62 0x1a8e3a388ca837f 0x232a299c5331195 0x6f446545d78bae)))) (q (q (q (w 0x6e60dc88ca837b 0x232a2c0c5811195 0x160c46544998932 0x15fe2bf88ca8b07) (w 0x232a2e7c5cf1195 0x16ac46545ad8b5a 0x16be2d788ca8b57 0x232a2eac5d51195)) (q (w 0x127446545d18ba2 0x17662ec88ca893b 0x232a29bc5371195 0x14b4465452b8a56) (w 0x149629288ca8a5b 0x232a2e9c5d31195 0x15e446541c5838a 0x15ee2bd88ca8af3))) (q (q (w 0x232a0d9c1b31195 0x6b446541b18362 0x71e0e388ca835b 0x232a0e1c1c31195) (w 0x177446545e38bc6 0x177e2ef88ca8bbb 0x232a2edc5db1195 0x16e42d945e18bc2)) (q (w 0x16d62dc85b48b67 0x128224fc5b9093d 0x16e43a644a18b72 0x14fe2dc853e8d9b) (w 0x162a2c3c5b90b0d 0x16e42a0458b8b72 0x16e62dc87488a83 0x14a383c5351ac1)))))) (q (q (q (q (q (w 0xdb42cb405380de 0x1c2e1b7883e8b2f 0xfaa17fc52f05fd 0xd9c0ff43eb86f2) (w 0x129e28f84a683ff 0x34da1a6c6f10699 0xde4241473b8dea 0x5a637981688907)) (q (w 0x1a22325c64b10b5 0x5940b146898dea 0x5961ef879482c7 0xd4a062c6f90189) (w 0x1be409543538dde 0x1d1e21b88d48257 0x1d2632a85f31335 0x17823a6c1c50245))) (q (q (w 0x1b723a7c49d038e 0x28222aac5550aae 0x155e1fc83ff078e 0x127422e4767981a) (w 0x1ae41a0862c8f27 0x1fde0388aea8f2b 0xaae36486d50555 0x10420eac1d50499)) (q (w 0x1f0c3eb424d8f82 0x1d1a419c4110f83 0x1fc23a3c7010966 0x15e446d47cf8f9e) (w 0x16046374837896a 0x4e4044483f8836 0x1ff434b40898e36 0x13602682788ffb)))) (q (q (q (w 0x9e637e85ad0e7d 0x285242dc1bf07f5 0x2bb40f782e905de 0x8bc01c864b0832) (w 0x1dde3bb864a910f 0x1ca444c4810b0d 0x28fa0d9c1b3038e 0x9443a041c78dce)) (q (w 0x94638b873f071a 0x8bc32480d71215 0x1c0421b854a9133 0x1d9e1b387669137) (w 0x17cc45784270c39 0x12042c644278dc2 0x244c4a385a08b1b 0x5d436087190722))) (q (q (w 0xfdc1fc894912fa 0xd4a0bac373062e 0x9aa1a9c50b0b32 0x295c1fb450b97ba) (w 0x89c2f2863c8b43 0x28fc1158c22915f 0x1c2437383470e5e 0x336404b87ec9197)) (q (w 0x24b43eb8aff05de 0x23560dc812891a7 0x2eba46dc9530719 0x6f403948f186ea) (w 0x191e3238bf49203 0x1d0c0768053129d 0xc0c098829880a7 0x297464e43039292))))) (q (q (q (q (w 0x17323a1c70514ae 0xc6c31045cd8dc6 0x7dc57e49038db6 0x24260a882f6920f) (w 0x1ac4304811111e9 0x23d61bf8b430e46 0x2e140f483111531 0xb1c1a3490f8eaa)) (q (w 0x243c0e882290502 0x11843eb88f30f42 0x7461bf88f50cfe 0xc9414c813b00e5) (w 0x33c11487528277 0x63e5e3818f068e 0x3843c1877d0195 0x1f3424640e1812e))) (q (q (w 0x35c069875d142a 0x7cc05d89588503 0xdb4121847e83e7 0x12361788bba8487) (w 0x1ee43bec59903c1 0x347c22747838b32 0x10cc3e687fc8f43 0x1ccc359870f09c6)) (q (w 0x1ee62cc850712fe 0x17223fec0830b89 0x1e8203bc07700f2 0x18dc31f87b91886) (w 0x17141138691085a 0x1acc27186270d1e 0x36c4d38347059a 0x1c44399870f11ca)))) (q (q (q (w 0x1664376850712fe 0xec001823680f3 0x1e6c239844f0736 0x1ac0628c050ec6) (w 0x18fc2e280790ede 0x10b431386370d1e 0xd1c2718227059a 0x1acc388870f0d22)) (q (w 0x1ccc4d380db01b2 0x141c37688e512fe 0x4a201dc9370b32 0x2ed203cc04f0a6a) (w 0x25c2062c6b10c4a 0x31427140db9302 0xd2a1cdc5990d6e 0xcfc27240db81b6))) (q (q (w 0x195c429433f8d76 0x1a5c332860b11a2 0x199434b44738c7e 0x195e2f9861689c7) (w 0x2032347c7fd0b8d 0x1c46499881506e6 0x19241cd833f01b5 0x166428386ed045e)) (q (w 0x1a3c58447638076 0x13fc3c7850702d6 0x1bb42528569067e 0xed41db85990a0e) (w 0x18aa27fc7090076 0xdfc552868f0cfe 0xd3406b8a928f1f 0x1a4c24b84330b92)))))))) (q (q (q (q (q (q (w 0x1d8449687df0fa2 0x6ba3d0c5990ede 0x124422c42fb85f6 0x2a942e281430cca) (w 0x141c2b889051b6a 0x24b20a1c7090b32 0x2a4c24880d7118e 0x171c34785c50cca)) (q (w 0x166428386ed154a 0xec1da83b7075e 0x1af429f842288b3 0x1b8c5e0866706ea) (w 0x157c2b688b91b2e 0xcfc22c855b0ad2 0x1bb40ba88530ec6 0xea42cc850709ba))) (q (q (w 0xebc44f8729087e 0x5d639285b90076 0x16640ba86ed1905 0x108e1ba8d1682eb) (w 0x1ca601d83af113d 0x12b4227801b0ead 0x17ec272834b0b86 0xe406b81090216)) (q (w 0x212440c84590ca6 0x166401d833f076e 0x320a2e1c6ed0a0e 0x17120a1c5990286) (w 0x141c0b58a6b0882 0x1bb40a181748883 0x50e01d83b5076e 0xe6c311862701b5)))) (q (q (q (w 0xcfc1da83b71612 0x11c455240db8b32 0x1f7c2e28143092e 0x21f41da868f0ede) (w 0xec1db85070b32 0x36c27441758ae2 0xe6e2cc80d70bf6 0x73411b81ef0ea5)) (q (w 0x19a433283a70542 0x1f443d587db0f3a 0x12b431384330f96 0x10ca150c4e50696) (w 0x1af4062866717b2 0x15b42af82a109be 0x36c34780770efa 0x21f40a183b5075e))) (q (q (w 0xec19f870902ea 0x1bb42cc85071906 0x3165e1881880ef 0x193c2b687830f41) (w 0x22cc15d881f0f1e 0xdd44058317018a 0x3341a18711113e 0xe6c03b834d1482)) (q (w 0xea428386ed1906 0x21f40a18175076a 0x166401d83af076e 0x36e5e088b8818b) (w 0x5aa062c87d018a 0x141c2cc80c500ee 0x25d435f863c80ef 0x10b429f855b09aa))))) (q (q (q (q (w 0x116421782270946 0x22ac27284e9087e 0xec26e80d70736 0x166464186910746) (w 0x2084376850700ee 0x15a422084fe818b 0x73423941438b32 0x200412a8637046e)) (q (w 0x1adc21686270f36 0x13a403585c3044e 0x17ec1cd88ab09ca 0x3140a1881901ae) (w 0x166464183a30d22 0x141c01d83b5076e 0x21a2062c0770dda 0xfec0a1c83b02b6))) (q (q (w 0x156c1d487250b72 0x3f41d187390742 0xedc1da8077018a 0x141c2cc803b075e) (w 0x5d429d882c82eb 0xedc1da87390ab6 0x3f41d1803b075e 0x141c2cc8077018a)) (q (w 0x5d60db883a8077 0x3141d1803b0e52 0x1c3c5d5403b80ee 0xbbc0d3810a8543) (w 0x303c427803905d2 0xaee0238120834f 0x22641780891005 0xf541eb81b514e5)))) (q (q (q (w 0xd3638b8be11316 0xe6e0e1849d0bc1 0x6c60e181b100e5 0x47a220c5490b65) (w 0x295c024827706aa 0x3a4138811e88b3 0x44c1b88949041a 0x9c422c83f484e3)) (q (w 0xfd2138c11306e2 0x11ce024845994ae 0xdc4106848304ee 0xfac4da8122841b) (w 0x8fc13bc1af06e2 0x2522106c271041a 0x9c61b883fd189e 0x8342cb82fb0905))) (q (q (w 0x12452b835a841b 0x9be106837104de 0xdc44a681af023d 0xa9e4a682a685f7) (w 0x4a2241c0e505f5 0x1972251c1c50a66 0x137e121820d0432 0x90c10682070cb9)) (q (w 0x137e24184df001e 0xfac22e847d0941 0x22e429a87070946 0x1e2251c43d004e) (w 0x295c1c6407986e2 0x75c03c81c10556 0x24d410688bd1792 0xdc4153407986e2)))))) (q (q (q (q (q (w 0x13444e9800e8383 0x127452b82710bb2 0x11741b88935038a 0x90c385843d0a6a) (w 0x11f426889d284e3 0xfac52b84a1001e 0x24d403c845d04e2 0x10f425188b90a6a)) (q (w 0x8341b884df0e16 0xf1c0fd40798486 0x9f41aa83f483f7 0xdc417d80e91292) (w 0x1e603c894b035e 0x2a52138c37107e9 0x6bc13840238046 0x9b417d8355047e))) (q (q (w 0x116c32e423f841a 0x3c22c82190046 0x252413e8243041a 0x44c11f837103f6) (w 0xff437f85b88047 0x197429b83bd13a6 0x7ec4a4827d0486 0x81c089823f06e2)) (q (w 0x120c0114113841a 0x71409440238226 0x9b601183710227 0x252413e865d0485) (w 0x81c11f837103f6 0x128422e4271841a 0xb9435084650856 0x9dc1f583c5143e)))) (q (q (q (w 0x75c0ec820704e2 0x1e425f820d0016 0x8fc1b881fb1292 0x9b40118243087a) (w 0x19740c2845c8017 0x8fc0fd894904fa 0x9b42898243087a 0x39400588bd00f2)) (q (w 0x4a40c4820d0382 0x3a03cc02306e2 0x39410680790432 0x2e00580230382) (w 0x2e00580ed05f5 0xdc4137810f08e5 0x2e106800b04ea 0x49a011c91510e9))) (q (q (w 0x75419a40798386 0xd6c1af86bf0e06 0x3a4038831507a2 0x35dc03c40e586d6) (w 0x1e61aa82df00e6 0x1e4c093842d0729 0x3a60398d770386 0x2022087c5f90ced)) (q (w 0x61618e8ca1193e 0xff20e0c5251251 0x12c20e1c6a30366 0x1d32050c0a101ae) (w 0xb9c2a241d58a66 0x1e629b807883af 0x1cca0ecc36b1629 0x8b41d883db0c8a))))) (q (q (q (q (w 0x11e430441fb8d2a 0x12cc29284d4840f 0x4fe09f83f6841b 0x86629b804b0251) (w 0x2bc211fc6531679 0xc4c5ca4243968a 0x1bb4324891a84db 0x9c6173826884df)) (q (w 0x9d64a4827505e5 0x1af406383110ef5 0x6c301871f04da 0x9b443d40c78986) (w 0x179c30481110e3a 0x64133426d8ae6 0x22ec43d42778026 0x70213ec6b70952))) (q (q (w 0x1b1c5f641c18dfa 0x1c8c33f87dc854f 0x64459942ab86fe 0x3234017844a85e7) (w 0xd1c21a83110eaa 0xb3434a87cd0b6e 0xed42ca872f0fae 0x1934376803b1602)) (q (w 0x33431d42fb8a3a 0x1a6c3a24335823e 0x6c00b810c868f 0x16740b940178822) (w 0x74a1aac0d302d2 0x1d743cf8753011a 0x22ac4ab816d0ee2 0xeac2a841d38616)))) (q (q (q (w 0xdc6298883686b7 0xe5625987010a71 0x13ca121c7530485 0x218414043c58d6e) (w 0x2f1c16781e90696 0x10c43e5818f0ea6 0x8bc2b58b070b6e 0xd2a0c7c64f0dda)) (q (w 0x44a19fcbc5067e 0xedc1aa41138a6e 0x1d3c4b943558322 0xf1e29585ad04f2) (w 0x1b4c31e827b0719 0x1c0427880b10dae 0x182c2b68b848163 0xf4619480ad0a2a))) (w 0xa4a1fecb590ead 0x14fa149c7190646 0x10ae26c84d30966 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,5704785945),(5,106115154387097),(6,1099008613354455203),(11,802211744924353257518410235929),(16,17114701888),(17,117660630548566),(18,15906545728),(24,31133418919791601765507113),(29,69825498636343),(31,240188176051341563911030865924),(32,729667262072627337),(33,1112523263144796356),(38,70125113921492577663877265),(40,12013813892),(41,42207978871308549479995394234097139830),(44,468399103009931272),(50,6346400623618463760516),(51,87421711753356),(52,116556755902488),(53,222654191878160),(59,572010484828921908),(60,497709628789835538729289326688),(62,17282053283478733099583598636000542724),(68,959364588775907475),(70,1787984580960362514),(72,11611168925),(76,7969952807180618244249),(79,8523522113),(80,119989208389033215431745559),(81,60755864771257289257967641),(83,959372835650158745),(88,4827763196336467520700363597742182),(89,3726679198787327926308),(97,970580657874948922719985008662),(98,684616968858951735),(99,19608323970563887312619399529715925013),(100,1703858592503990330643491647037444),(109,12349513812),(110,1031443076219551945),(111,99517413531801),(112,1744495216163060761650189842948100),(114,824258248886706329),(115,9076770979995400216723),(116,2408754101034130024758884806553955066306027605),(119,9408668240540568117395),(122,75566866754954021261688934),(123,9076766462650938220691),(124,117658147291287),(130,7010587004609114587238),(135,9224444023324234039398),(136,3837377684775725506565),(137,7416460413524660781152),(138,549710667369599465110792233001),(142,54168251868404479359304285120224337928),(146,73752887684684622807498917),(149,252568180981094834244925276164),(150,1270067323734286354),(157,1126006021392851088),(158,120407396147332),(159,9445602264933326971031),(161,990898032772218908),(164,396363501955981341),(165,436900846807261205),(169,128657693180059),(173,990898032773275805),(177,572022027553349663),(178,7121222428106892681269),(180,571991241227755547),(181,423386749323616326),(183,4989943235028163053393220659781640),(186,106113677860892),(187,8707854100823614529693),(188,60453338465722317271195801),(189,869292046204231831),(190,1126019765556846755),(192,1474589),(194,7121298997548439355544),(197,3246874671996763054100),(198,134152768102569),(199,255046176642897876106415906820),(201,138004079018197),(202,778599036777902433951268190664553028105062147277069721625),(204,27204004159657835187290116),(205,9003069581441411424420),(209,531485236082286662),(211,22289918429033734292690911369380725194884909309974),(214,88521357631584),(215,106114550341785),(216,95668317397088),(217,106114550341728),(220,88521223381088),(222,88521223315552),(223,106113677893728),(224,9408807868623033122912),(225,77076142299430157857177696),(226,106113677860960),(227,8523595838),(228,414381199403425812),(229,73753109104161951946784925),(231,128657156366540),(232,160630559199379336801074922532690626494468),(233,17614319603709528420488620353375043588),(234,7859182271293690134624),(235,7121298997547835301937),(236,959367338092019865),(237,73752592536779442112274589),(238,619028357324078051516185051293),(240,436900846807425041),(249,247727119315181573),(253,4685941425712683933737),(255,7859182270745813557288),(256,30224768970496095128010756),(257,572010485164728352),(258,4649079464410648657936),(259,3837377684776262672452),(262,1098999269787607136),(266,73751559365971334055436440),(267,3984965149814424313933),(268,7416419867933874987104),(274,121501739647029),(282,10846928735012479344649),(284,30829600855720030204313616),(286,396351403905458184),(287,328785315336847385),(288,10940031020),(289,21103887893607287786381126137806979076),(291,100616522457190),(292,100617059360870),(294,14499519186090680950788),(295,819747502366670951),(296,1153061707239112882),(297,819750800901554279),(299,71334667056513100069183621),(300,35738288791561),(301,3837377660034230853640),(304,9076667383459068944550),(305,604179122219364580645621506084),(310,19608222563472465800279611880142987305),(311,495452590436704297),(312,797194311400996872),(313,1335349),(314,477900472282767660203753283731),(315,468396903785209861),(316,9445881521097653338208),(317,100067035119783),(318,257522056795314175141183037444),(319,9798975541),(320,160630559239894627827267003932194306654212),(325,71032730632416633300484259),(327,1098996520874180761),(328,129205569732783),(329,15772139683),(330,77380661420849020725108880),(332,1126006021661343888),(335,490932494578032665),(336,4686004480508332490802),(337,869292046472749213),(339,120960776315059),(341,1837535724955205722),(343,58337423119983486424031373),(345,67076987985997),(349,7969898751338826875013),(351,572022030372397118),(357,35667370430758769427734575),(360,117110337872041),(361,7933059333877948137574),(364,125357748953229),(368,609136625364764877852272533606),(374,172883050658962551000883779667838407819268),(377,3579082731499055996953),(379,869289846644121754),(381,172883715272957970601425144729415633281040),(383,9076766468696171503718),(385,9224241329451272839325),(387,16040419431),(390,218256615301124),(391,454892702174224403),(399,2109620689267213691234122830331908),(406,4989948188904125261088249311592598),(407,12349513892),(408,8560284664479895593096),(409,134703127847085),(410,55616491349502043032576053),(412,463904850171019305),(415,292182262275129489041381335062),(418,34088551759894),(419,77078245480484180512456806),(422,1148513023272624275),(423,1153027619828342941),(424,106115020128409),(425,55617339782617703767531593),(426,572010482681241625),(427,14362091609),(428,1148547110884655206),(429,4353931536691911606319),(430,990910679707459765),(433,137451705639066),(436,7121267469051036377190),(440,1031444725486919776),(447,7181475932),(450,138004078960837),(452,66800715568068329194348677),(453,6494033124647932264501),(456,12752076954),(458,4381532852985639442059772473827381),(459,1031443076353794181),(461,77379443782593024921575520),(470,8707642418445713186880),(482,262474724126444760328699133956),(483,77380661420831976885592160),(488,2190757759251507783856273670447108),(493,572024229798092847),(494,134152566710435),(501,972883633726759057),(502,4685909894469522038815),(503,9408708772937415811174),(510,17282012604761788110498187169027473424),(513,3247009785483343634437),(514,4686004453566807679023),(522,1053962173867958469),(524,3800358068347996520473),(527,73753035317191153861034117),(529,7121298995898702078105),(531,71335072920911518094172262),(533,73752592523261496807063649),(539,118210990497894),(541,13423403111),(544,1004424227301081185),(548,3579082729848245305361),(552,3394597273063909433349),(553,2393542236975084184354286167466009),(554,9002970490152766398572),(560,222658218901580),(561,17281079596588255268336518619606491154),(570,974901),(575,869295895434543206),(578,1409053),(581,7121222428656917520524),(582,31435871632023757810442248),(588,114912724066400),(589,47834460299289),(590,114912455172192),(591,114912656949345),(595,436889297707253777),(606,1062977070777671843),(617,120960776315076),(621,382835107532316680),(625,1648378493828644910),(627,9445881518899972260015),(629,8052418699641302172941567645597700),(630,869294245495906437),(636,1278005),(637,77078097667812220329992339),(642,31133566426178101195382809),(644,4685909894469454659609),(645,35893375125102029574022451082675167268),(646,7896107283539995852903),(648,3837377677626752401433),(650,486445941139406884),(658,119311441764448),(661,119311441666144),(662,119311441272928),(664,119311307448416),(665,119311307055200),(667,119310501748832),(671,977398780306587745),(672,977397680794959969),(673,4353850486194484994118),(677,9076793500193768792262),(678,117110136479877),(682,9076897086833690034331),(683,9445602261634725028000),(686,3837170487853496688648),(688,4685909893919765954589),(691,257520848017082000808675057681),(693,495452590638030889),(695,67103352950386161659338793),(699,32040076413534074370097180),(700,121510733455456),(701,121510732996704),(703,121510330736736),(704,121510330343520),(705,121509793472608),(707,995415378645057633),(708,9002826357366263160900),(709,995415378107793505),(710,995415378645000348),(711,73752924587170621149184163),(713,828761848849645714),(720,9445602261634725052560),(722,21103969179243074555277377280701726750),(723,135804183290052),(724,7099155351487940967603626408411166),(725,140202699612256),(726,140202699579488),(727,140202699120736),(730,1144036915529629793),(731,531454995149824019),(732,17249058913),(736,9002880403865561571481),(742,959367338091946148),(743,141302211256416),(744,122610378874976),(745,122610110439520),(746,141302211158112),(747,141302077005920),(748,141302076940384),(749,8191345279406278180960),(750,9445732885817342558304),(751,9445732885816805687392),(752,9445732883617782431840),(753,9445723876418527690848),(760,14499618279578013556770),(761,15369789542),(764,15772442726),(765,3579091737044815364113),(780,1062977070777794724),(783,553993337607725124),(784,609131789255712101706524459154),(788,9408965512753543790767),(789,21103644608691702721597055422102224912),(792,131407277514854),(793,1098977826827509893),(794,9076870068534930358374),(795,1071984267951915110),(796,9076843043636752203878),(797,34088551882774),(798,9076870065234516426854),(801,819744746003333148),(803,4353927053985891147849),(805,3800358072196287201305),(810,128108474212454),(811,9003074085041038721126),(812,128106594902118),(815,128106527785063),(822,3800484182882397790244),(823,9408965512754617893008),(824,269902968419188923580549472274),(830,481942341511651369),(833,119687567288489461315674144),(836,463922444504809545),(837,15906668716),(838,360328107062009881),(839,436900847076179985),(844,17281708413190526589696146536373886992),(845,140203773485158),(847,140203772993638),(849,141304358510688),(851,100617462063273),(852,1474605),(853,15906611327),(858,59380138156083),(865,9408965497908190683293),(869,120960574849203),(870,17248551009),(882,140200686035114),(891,134152566710441),(893,17114783846),(896,16577650790),(897,16577388646),(902,7248552027),(915,1031441426414936227),(921,69826371108926),(922,3837319124235667931153),(924,1967626492090138448963675242070040),(925,3800452665933491224649),(928,1153061708313116862),(929,64986884076261718724255888),(931,999917329072070758),(932,1062975420436652134),(933,117110136479907),(935,77379443782593027605930080),(936,213862125879372),(937,216056316706820),(938,218255339962372),(939,16624242828372074685399044),(940,220454363217924),(941,220459195646028),(942,217706389553168),(943,224852409729028),(944,224853215133712),(947,9445602261084834996381),(948,137451705639082),(950,3219725),(951,213858098855952),(952,215507366297616),(953,14757800630218742456338),(954,220455168622608),(955,73751153181757959999660057),(956,3763523139640452431888),(959,1409089),(962,468429892758118441),(964,3350807),(965,3219739),(966,38387896309796549945917471),(968,3318049),(969,65289410742128094764662880),(970,35667149065308140458106903),(971,3350821),(972,21103644626024374687175358335987253294),(977,55531511586857),(979,887268507200036900),(981,3219773),(985,62870636617056572025176197),(986,3187007),(990,423386199433338905),(992,178677753790540),(993,3252549),(994,3285317),(996,3187015),(998,3252551),(999,2875719),(1001,2361466997901248151568),(1002,4095654622005155168302),(1003,217710416576588),(1004,532372554574101435022629511328),(1005,216061149134924),(1006,224307486343244),(1009,1098999269787607193),(1010,8707732494287625265309),(1011,3318111),(1012,119860459053227),(1013,527418074038609775691406917768),(1014,982955825293259964260374749202),(1015,628947292881546842220405260390),(1017,138003206545604),(1018,117110941868213),(1019,97318323159199),(1020,1148553160883421374),(1023,117108324352147),(1026,8707894651364685938852),(1027,1416263397510015110796392331549878651709440004),(1031,869295345208893593),(1038,7932928714643804045465),(1041,7896035226495378194534),(1042,100617059221606),(1043,959361839124422803),(1045,3984951630217771065385),(1047,995412627248357523),(1048,1153027619828375712),(1049,32039855012065095822385156),(1050,1099004215307944082),(1052,999917878961954963),(1054,334869920387723469511734305750776665530450),(1055,8449568162991060492384),(1062,454892702778204165),(1063,328789163828871193),(1064,71939646556238516089069670),(1066,3984965150914137309189),(1067,12081004609),(1068,8671001156069300281517),(1069,9445602264932790018144),(1070,117110941851801),(1071,129204563058842),(1072,468396903785332753),(1073,50033685340180),(1074,633883637795493608715499864216),(1075,12148121700),(1077,140200686035098),(1083,100067035111527),(1084,12147523628),(1085,2109620689267213691231374051262468),(1087,7969961829224621981798),(1089,1031441426146426982),(1091,257522660704686531363129729047),(1092,995415378645000289),(1093,120957890199709),(1094,8781681621611203313766),(1096,109962437927015),(1100,4058747614810167648281),(1101,8154447287659701805158),(1102,486444290798067748),(1104,7933059328928937877606),(1107,1148547663123529830),(1108,9002970490153102155909),(1109,30240126844950),(1111,9076870049834910638119),(1114,7121267469050499432550),(1115,7010587004609315913830),(1118,108312969625746),(1119,31435797948640151952490501),(1120,71938502750000860926165094),(1122,69218936178212807294337126),(1124,8412706208291128672397),(1125,2576128493783130481337993691283497),(1126,855784545454309478),(1127,8781695138458540515430),(1129,1182081069105477220559045975732515403146182681),(1130,7969822188495894020192),(1131,9076856556085908750514),(1133,1126006021661474960),(1134,56631627194409),(1135,117657945514073),(1136,1098977824678969384),(1137,3579078226250094084125),(1139,8191322758109136601190),(1140,4058752127206357917737),(1141,99517145063570),(1142,125356406538277),(1143,8191327264457543041126),(1144,125907034874009),(1145,3911115109376611991556),(1146,267426484283608803275528544274),(1147,117269383594356077916061712),(1148,1026915284316102803),(1149,468429893160771625),(1150,486445391383207977),(1151,75566940379783685070979175),(1152,783714856452989024),(1153,609131789255658049714836103320),(1154,436900846807285789),(1155,3837377653436489867269),(1156,995401632132112541),(1157,4058752127205888016406),(1158,21762362033678585266511876),(1159,8052366703741283899272020667547652),(1160,99516876611628),(1163,117661167190105),(1164,815242252062326828),(1166,9076798002144061595798),(1167,968378385771700377),(1168,100065961246871),(1169,4685909893919766388768),(1172,9076770979996407218326),(1174,3911115109377417396240),(1176,9003056068991047327908),(1181,56631627382820),(1182,1099004215307944069),(1183,97318120980524),(1185,1098999270056067285),(1192,118210453495961),(1193,12953575568),(1195,34088551882790),(1196,30240126828564),(1198,8560320698775009566884),(1202,139654017663153),(1205,1466500),(1209,140200686117008),(1213,97318390276254),(1215,572024229395619902),(1218,414377898519330841),(1220,12886310965),(1221,17114325136),(1222,9408708773487305965718),(1224,137451235827885),(1229,8707908163813708046537),(1230,468418894219214865),(1238,499958389490360388),(1240,59380540940324),(1247,1031430429687971993),(1248,137451906982042),(1250,3800484172986323378212),(1253,328785314464317460),(1255,8707786537483153735837),(1261,990898031430934668),(1262,3246955742287815188500),(1263,3578997135614385790996),(1269,106115020202153),(1270,29319956425911907836411924),(1277,125906229543085),(1280,968371786755547283),(1283,38387305910397901178519568),(1284,106114751766686),(1286,391847256133091353),(1287,3394597273062567346196),(1289,454893802491289620),(1290,16624427273292065200537604),(1291,486439343197167636),(1292,436897548071485460),(1294,7969952817076222853253),(1297,16376045732),(1299,31435650374687562276347921),(1301,9076653868811560337447),(1303,463904850170945558),(1307,3246874668697624141832),(1311,69826907979838),(1313,120957017759891),(1315,69826908110910),(1320,15301713965),(1321,4353827965997123420182),(1323,106115691372688),(1324,9445602261633181343881),(1325,981896881704902803),(1328,74357129233564152391721113),(1329,3837377677628765667349),(1330,129205368447149),(1331,137451705573539),(1333,50583374045252),(1334,9445602257235738861721),(1338,14362787959),(1339,121510733267122),(1340,995408229403304106),(1343,463904850171043881),(1345,9445602264933259804825),(1346,106114550341789),(1347,15369412781),(1348,972878685320454167),(1350,1409077),(1353,19344510362924130330935312),(1357,4648867771588662247440),(1358,257522056942901639629253148693),(1362,8523710556),(1363,486445941139071012),(1364,8449410519962276364451),(1365,436895896656183316),(1366,15301681193),(1368,67077457846357),(1369,15302197353),(1373,50583374045204),(1378,73752334255336413428293802),(1379,120409476751517),(1381,8191327264458147430550),(1382,109961364119641),(1383,77682191642742458437296268),(1384,1144024266716463193),(1387,869295345007591577),(1389,7121298991500185804953),(1391,138003475005653),(1393,117659959255191),(1398,3837170490052855488520),(1400,292172589650920822259486687236),(1401,5192928283521803088329183917916185),(1404,4095654622002202001424),(1405,414379549934166035),(1407,3579064689608527872017),(1408,38387305919409498479771664),(1411,463926291654434857),(1412,3763460089245669244944),(1413,38387305919409498815537198),(1418,117110337872050),(1421,3911115112128210075664),(1425,436899197540278292),(1426,869295894964731967),(1430,292768063391211537),(1432,9002875898615794270360),(1434,1098984424232886450),(1435,134153372098741),(1439,468400752277372933),(1441,486445941138989091),(1442,1765480877145907216),(1443,40877614983828106290012294208568352850),(1444,51682885672982),(1445,3246811620502199762961),(1447,1148524020133961894),(1449,3579064683011458121748),(1450,468400752277348360),(1452,3837377657284981891077),(1453,9003074083389556687011),(1454,9445881489759424389280),(1455,30225064149928122012286980),(1456,9408938480160462266546),(1458,31433584114150981452881941),(1461,31435318265738591692202009),(1462,3579064697305511960584),(1464,3246847647099859902472),(1465,134152566636707),(1466,14905257468874591666192),(1467,5638727773255976118991888419274760),(1468,12886179893),(1469,31435797948646747076198405),(1470,1031425481885761709),(1471,990887036516016261),(1473,2109588495269298967992738181750792),(1474,3726688208735562776580),(1476,1031415580978757704),(1478,486447590608248900),(1479,4095654622005155168305),(1480,8707894651363544965293),(1481,499956736397221924),(1483,3246811618302975180805),(1484,436899747295649815),(1485,9445881489759491432608),(1488,8707678449438064148552),(1490,75566940623001157109194899),(1491,436895898602250260),(1498,572024230268117079),(1499,572024229194113079),(1503,9261373532570816012486),(1504,14295695541),(1507,216057726263300),(1508,12282388612),(1509,3837359656632313913361),(1514,3246811622151735681029),(1516,179777265418316),(1517,38387305919409498479984711),(1520,137451705442451),(1522,3173164278886158188548),(1523,2393537275542229060697059556999172),(1524,9002970490153102508185),(1525,9002979499002228711620),(1528,1098978926540390553),(1529,436884902143983641),(1535,572022031244836955),(1548,436900846807261209),(1550,8006846293676890177588),(1552,486445941139406916),(1556,7969862735736215904406),(1558,14499672296930857369604),(1560,1769961385082691605),(1565,436900846605959193),(1569,436900846807162889),(1570,125906430894249),(1573,162181052350480),(1578,25390246441303525124358148),(1579,436897547735506965),(1580,968391031162069145),(1581,544517586435451098012144985773925164531730),(1585,1098984424098439315),(1587,3578997135614587117588),(1592,3578997148809330630676),(1597,436897547735506969),(1598,73752887684684622807498884),(1601,69826908110942),(1603,105563317248024),(1606,32040260867454665727688722),(1607,31435650374687562141933576),(1609,3579091737048036671505),(1610,3579082729848782200849),(1611,999917328065290387),(1625,463901001746030614),(1626,4685936917165052977193),(1627,73752924623204367514050724),(1628,74356059205296692592320662),(1632,25993897577256564964868112),(1633,10256777044239291965461),(1635,3246771085906261729288),(1644,3579064689608527888401),(1645,572024230804963375),(1647,9003002016999425876132),(1648,1099004215307944099),(1649,100067638165549),(1650,436897548071370772),(1654,12349513765),(1655,6789217030038277103708),(1656,31435797948646747076239365),(1658,3984965149811403948052),(1659,16376070325),(1660,1474625),(1662,1573044),(1664,117112149655684),(1666,130307497607341),(1668,98966247579672),(1669,6641512467009475428400),(1671,959379431310467212),(1673,1031441426817654949),(1674,3984965149811403989012),(1676,1572917),(1677,16846282926),(1678,54429986775078),(1682,120895681248669875870777348),(1683,25389360826428660365017092),(1686,121510263423040),(1687,7563957798874498990237),(1690,995412078766850101),(1700,1031445275444158665),(1704,9798975523),(1705,118761551593565),(1708,118761550749765),(1710,17114816716),(1711,13422633001),(1713,9224480056518695862455),(1714,680091924392255496),(1715,31435502800738821360656454),(1716,15302459497),(1717,1053968221517553861),(1723,905319193217540233),(1724,7969822190145161535621),(1725,1153061708312854623),(1726,619044377030187124733630783666),(1729,8707894651364685750405),(1733,1031443076219551877),(1739,314473646569893875051563532364),(1740,900812295524974729),(1753,314470321470447076364236955694),(1762,117110270763161),(1766,3579091739248066830399)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456916 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de436807710e9 0x240221ec03b1185 0xb3c1654459835a 0x116e2ca8bfe8597) (w 0x13a425580d51259 0x42a06ac42f0e76 0x20e01a844d0106 0x2c6a226c0cd0bf5)) (q (w 0x15a405c81c90ace 0xb7c31a41c998f6 0x1c3447a42df85c6 0xa52171c56915f6) (w 0xea451742958e9e 0x336c3154473819a 0x123c2ef44798d1e 0x128613e84c68907))) (q (q (w 0x194428c840719e2 0x2d143ab8c2c8947 0x1dc2258c6f3076e 0x1cc2268ccdb0d1e) (w 0x19ba26fc6e70b46 0x156c61044e98e2e 0x13ce26b84d50802 0x2634029804b14ad)) (q (w 0x1afc363836f1972 0x18c422e405381da 0x1ca198c4810662 0x10b4583445d8492) (w 0x84e109886889ff 0x14663298b891559 0x1a8c38a85ab0529 0x17842d78d76852b)))) (q (q (q (w 0x72e25981ca8a73 0x117a105c20b10d1 0x6c420b84990a72 0x140c084445f8a6e) (w 0x8bc28c450381ae 0x30c40614519844e 0x17c43fd40c381ae 0x1cbc35e82a10d2e)) (q (w 0x1c2437683430682 0x14e61ba8cf68543 0xe6443e821d0efd 0x17cc4cd895d004a) (w 0x1a9416e88da8a77 0xcf435e85f10cc6 0x1b3c36480750e5e 0x18e43e58b090d22))) (q (q (w 0x10b421985a30c6e 0x1c241508a531692 0x1294376822711b2 0xa5423442dd8a02) (w 0x28c410845f0a6e 0x1a6c37d889f0d46 0x52441d42958d3e 0x61c23480870266)) (q (w 0x1cc23584770926 0x1f1c03a841312e6 0x6c0d7875f0eae 0x286441080cd01b2) (w 0x16442cd80a314a6 0xa542b4816b14d6 0x18d4216869b0d3e 0x227c16e86fb0c72))))) (q (q (q (q (w 0x97c12e82290456 0x17cc32786530dda 0x14ec45c8501094a 0x89c117863f1abe) (w 0x2a1c434401b8a32 0x21f40b5c39d0267 0x6e556801b0732 0x2e640b4816302e5)) (q (w 0xe2a0b1c59d076e 0x2ac40ad86790fca 0x1b4c46d415b844a 0x122c45e86cb09b2) (w 0xccc1428135029e 0x24240dd8a8505ee 0x22c03241698122 0x68a0b9c1551412))) (q (q (w 0x5f434541878dd2 0x196413d824b114e 0x10dc46783591182 0x68e34d85f908ce) (w 0x153418b8089001d 0x21a440588110122 0xf7c1ce839f190e 0x187c159408980d2)) (q (w 0x195420f41af881a 0x874434424b8442 0x4fe09f835e84bb 0x20d212fc0891029) (w 0xc6467042958976 0xbde0ad886885bb 0x9dc5c182c31429 0x2f92080c10101fe)))) (q (q (q (w 0x234219ec419167e 0x1ac5ba44138ad6 0x277413b8200883f 0xf944ee42018102) (w 0x221c1008101083e 0x34c11786490c96 0x9dc5b841018586 0x1f443a98761005a)) (q (w 0x34c08084310f96 0x1924117833d0586 0x80628d88b88203 0x106c1b8885908d1) (w 0x16443968ad086e3 0x245c2598acb0382 0x32dc1b841c189fa 0x1b8410081c10836))) (q (q (w 0x7cc0f7887d10d2 0x99c3e581e30ea6 0x40429181030862 0x179435885ef085a) (w 0x9bc31788e9019a 0x192437685b71216 0x208420985ff045e 0x104c2ff81008207)) (q (w 0x16dc13785ef11d2 0x226408185210c5e 0x192448588210dda 0xb0c20f4101845e) (w 0x3a081c26510c2 0x6dc41380251b06 0xe8c50c883b1172 0x26fc43e832904e6)))))) (q (q (q (q (q (w 0x8bc3248103113e 0x242c0b6810110d2 0x179432488e9045e 0x706209826f0d6e) (w 0x5b40e081e30205 0x1924474822f1216 0x1b7c29481ca8383 0xe9443988290526)) (q (w 0x40443a800f1432 0x23a41d4826f0d6e 0x2540e081ed0826 0x8bc324890b012e) (w 0x3c3708b728397 0x2540f184130396 0x1b8418b893c8397 0x21cc29483968403))) (q (q (w 0x40410088751432 0x7b4209826f0d6e 0x242c04b81cb0382 0x3f45f38649045e) (w 0x1ae411786ed0202 0x7040f7826f0bde 0x1d94621803c8397 0xc406c84e10ea6)) (q (w 0x40407e81ef0396 0x17bc48586ed0c5e 0x8bc0e0805904de 0x5b454d403d8c92) (w 0x99416188611216 0x1924474822f007a 0x110c2b6847a8397 0x1cb421887dd1616)))) (q (q (q (w 0x1f440e5803b08b6 0xb0c14e829b0ec2 0x16401e826510c2 0x5b4376862f0382) (w 0x1924474822f1216 0xf613785ed0d62 0x10c20e0c5a90b91 0x1fc01b81c10f9e)) (q (w 0xf8413441cb891a 0x1f440e08431088a 0x72c3ba87610fe2 0x5b4117864907c6) (w 0x1bb431783ab075e 0x23a401e822f1216 0x310c3ae41cb8c92 0x7b659f82690eaa))) (q (q (w 0xbc41f2876f11ed 0xc406c84e103da 0x17bc01e83ab0396 0x9bc31788e902da) (w 0x8bc32486ed1216 0x21a201ec3570063 0x1bf446c40d98b1e 0x10b428988b91252)) (q (w 0x1924485862f019a 0x15bc2c8872d045e 0x1bb401884fd007a 0x1f2018c26f0d62) (w 0x18ba01ec1f504ee 0x20fc27c407d885e 0x15ac4688031115a 0x404376822f00fa))))) (q (q (q (q (w 0x50c1c541cb8c92 0xe8c11283a110d2 0x227c0e281cb1172 0x230c01881010732) (w 0x1ae4544834a8397 0x21f429b837504de 0x1924117807d115a 0x40401881c50dda)) (q (w 0x227a03ec8c30396 0x1f40e5887d02d6 0x16040ed407d8826 0x76e1ba8b9a8397) (w 0x1c41e687f70385 0x16b439688d880e3 0x9bc2b786b10b22 0xc403e852d0dda))) (q (q (w 0x28241fd407d8202 0x1ec04082688203 0x72c434407b9526 0x3ec03682988387) (w 0xad443441cb95c6 0x8bc01e8a1283db 0xb341678956807b 0x9be14288688403)) (q (w 0x21a449f816907e9 0x37c3bf416987be 0x227c13bc39910fa 0x1a046104285836e) (w 0x21f406f88690ad2 0x24fc592863a8527 0xe6444f80b303f2 0xa4a059c4070526)))) (q (q (q (w 0x223c005889f0732 0x35a445684070166 0x48c09480cd009e 0x33f2027c5ff050a) (w 0x2a3204cc00b0132 0x2ce31d83a915b6 0xe6444f8c29019a 0x13c45c8099111e)) (q (w 0x264168887c8133 0x23aa027c04f1172 0x37c1978065014a 0x124022812310fa) (w 0x26602781b90252 0x227c00580b3111d 0x48c06680990732 0x192027c04f0372))) (q (q (w 0xea456d83f502f6 0x223c06681b70c76 0x1141cc889f0016 0xe840b28868808b) (w 0x48c022812880cb 0xe6444f81b707d6 0x114622887c808b 0x16e2022c04f11a2)) (q (w 0x175c521404f8786 0x9d42118a6d009e 0x6dc022835111d6 0x1aa4027c277113e) (w 0x25cc2dc81d48133 0x59408b80491172 0x2b6c53683a9066a 0x21f404c8869127e))))))) (q (q (q (q (q (q (w 0x223c0db8045009e 0x11613b889f0016 0x1141bb837919f9 0xe7437b8868808b) (w 0x1c43e88b90dc6 0x2084024c89f0732 0xeb4007404f808a 0x18468740998122)) (q (w 0xf7c1d68a8c80c3 0x26441781768167 0x2a3404cc3df004a 0x94059896b0606) (w 0x13c1b9887d07be 0x21a449f81768167 0x1c6423485850742 0xdcc43e80b30e36))) (q (q (w 0x2ce02783df004a 0x6fc0ad86b3174d 0xf7c1d0806510d2 0x208405988b9017e) (w 0x13c1b9887d008a 0x208400380da8167 0x22e206dc0b3008a 0x63208bc0b305a2)) (q (w 0x1b04314415b8166 0x16440ad86c70d7e 0x2a140df81171876 0x11441080db113e) (w 0x2cc0b440db8312 0xfa08bc399113e 0x2aac2b484db002a 0xe8408b403f817e)))) (q (q (q (w 0x6fc1e5803f1172 0x21f41cc889f150a 0x208412a818901b6 0xe840b4403f808a) (w 0x2cc5e083c310fa 0xf0c0ee404f809e 0x2cc0ad86c70d82 0x22e4003889f007e)) (q (w 0x36e0228821009e 0x227c06d806510f9 0xfc02788b9000e 0x19201fc0451042) (w 0x2cc1a785b9037e 0x24fc04c404f807e 0x22e41ef83a110d2 0x27ac434404f809e))) (q (q (w 0x13c4f5887c80cb 0xcbc52188ea8133 0x21a452887230ab6 0x1b8405981bf0132) (w 0x13c43e815b0e12 0xd3a027c03f11b2 0xfc059804f0b72 0xfe02288210092)) (q (w 0x1212022c5fd0515 0xcbc01f883b041e 0xe7c44f404986e6 0xfc41d8049009f) (w 0xfe01f883b0302 0x742024c0df10d1 0x214c4688aad081e 0x2e4204cc6ed007e))))) (q (q (q (q (w 0x100443480990be6 0x2bec26683a50cf2 0x2e428d8a1710c6 0xf0c12840b38aea) (w 0x2ce05988b881b7 0x14ac21b8bbf078d 0x1d4a06fc6fb0b5a 0x30c3e58503005a)) (q (w 0x294c18883130866 0x273a061c0d708a6 0x244504800f0436 0x2ab423488fb10d2) (w 0x9ec5c4835911a2 0x1b943618be10262 0x8438b83c310d6 0xcec01f88530d72))) (q (q (w 0x1a8c06f4021913e 0x23cc179875681bf 0x33c466c81af06fe 0x6c1148b8911a2) (w 0xfc429834b044e 0x2bc200dc56915f6 0x181c2b387570206 0x6bc171887b14a2)) (q (w 0x1c4688aad19e2 0x2bec376803f10a6 0x12f2081c51b0ad2 0x19544628319001a) (w 0x6c06981030dc2 0x30c461802101be 0x214c28d843f0146 0x227c376833b007e)))) (q (q (q (w 0x1b8414a400d800e 0x6c38b86dc8037 0x1b8419d80fd1206 0x28540f2841e8043) (w 0x1ad4578834b0586 0x9a40f1861d0cf2 0x2f2c2008757047e 0x1b84010842d0896)) (q (w 0x128c22888d10be6 0x15a42a08b6d15f6 0x1c376851b01fa 0x22b401c8d5f0df6) (w 0x22e4059883b001a 0x36a010c03f10a6 0x1d5c13840db8612 0x2bc41d4823d07f6))) (q (q (w 0xa5c18f8b5e822f 0xc14235884f16aa 0xfec34f8d5d05ce 0x1d44b9874104f2) (w 0xe4376851b022e 0x16b406d803f10a6 0x45e003889f0d46 0x120a057c0af146d)) (q (w 0x1024228844f0ab6 0x6fc35185ad022e 0x1c44f83270042 0x22b401c80af1abe) (w 0x214c059883b001a 0x8645c851b007e 0x177457985831ab9 0x1c44f86a301b6)))))) (q (q (q (q (q (w 0x2a6a06dc7bd0b22 0x1d5c13483450586 0x6240b380db19b2 0x1ef4281810b017a) (w 0x84461853d01ae 0x22b46af8039015e 0x3f439286fb001a 0x20ec01f88530a36)) (q (w 0x3645c80070166 0x5540af854f1111 0x1b8410e861d084e 0xa7c46888690be6) (w 0x214c45c85690946 0xd12010c679007e 0x2be66c87570962 0x23445568a5103a1))) (q (q (w 0x164447386db0036 0x33407f8c3b1246 0x2ac43c680bd015e 0x1c2401f88530dda) (w 0x230c28d856915f6 0x1fba00dc0fd018a 0x1aec08180af8dc2 0x1e3419d801b0992)) (q (w 0x15a401f851b0e12 0x3f406288c30dda 0x109c15e401b91b2 0x21a4542821d05f2) (w 0x128c14f802111a2 0x2ac433c801b115a 0x227c059883b0ad2 0x236438488b9000e)))) (q (q (q (w 0x6e01f8853001a 0x2a94251829f10f1 0x214c00688d91172 0x240c19b4021807e) (w 0x173c1d4885a817b 0x16440ac8a09147e 0x21fc278892101e2 0x1c040df833b0976)) (q (w 0x246405e40c58a56 0x31431086c50c66 0x240c0578a5110d2 0x28c46187010a56) (w 0x2a9401088ad0186 0x1bb419d851b01fa 0x1c44f80b31076 0x214c00688d91172))) (q (q (w 0x1692010c01b007e 0x1ae446580a3876e 0x234455688fb0cfa 0x10fc06188c3015e) (w 0x1c24376833b0a36 0x158c01f885311b2 0x294441540bd8ae6 0x30e01f885311a2)) (q (w 0x3161db8343034d 0x130426282a11395 0x1a4431e842d0896 0x89c11580c50e5e) (w 0x1c24376851b000e 0x16206dc03915da 0x137c0d340598072 0x36c38088c301ae))))) (q (q (q (q (w 0x17cc3708059018a 0x22b46af80c30bfe 0xc5c4458869017a 0x6c0df80210ab6) (w 0x20ec00688d90e12 0xfc429851b0166 0x3645c8007113e 0xba43aa823d0eb9)) (q (w 0x2bb40f78a2f05de 0xe432588870832 0x5c41dd401b845e 0x18b421887bd0e56) (w 0x1edc3e580070d72 0xbbc2314021859e 0x841a580d3142a 0x16dc0f78753059e))) (q (q (w 0x10c202cc1e5045e 0x34741a2862d01ae 0x7943a987cb00b2 0x16611785b703de) (w 0x28bc1a58bc70041 0x21845c9802d0502 0x146c00d805904ce 0x8bc32485b700fa)) (q (w 0x2e5c3a9401b8dda 0xd2c18880211862 0x107a010c22f0b6e 0x1c2018b3f0102) (w 0x1640c7886680b3 0xb3c01080d701a6 0x8bc324807d0a36 0x214c00d88690dda)))) (q (q (q (w 0x1643a94021807e 0x10c419e87cb058a 0xc4431680d701a6 0x8419c8d1d068a) (w 0x19242db807d0a36 0x214c00d86ed045e 0x101c1364021807e 0x24c44fd40598946)) (q (w 0xe4042844f0802 0x8f451740818dc2 0x2344040841f01a6 0x197c0f182c500b2) (w 0x10fc01c864b0832 0x1f400d88690042 0x1bb40068649045e 0x1c01f88530a36))) (q (q (w 0x9f4265400d9172 0x861de88fe8037 0xd9c59b86bf0d82 0x344478007113e) (w 0x227a02cc03f1172 0x1b8418a8007166a 0x9240eb82648103 0xef423f81f1044e)) (q (w 0x20441d88d1155a 0xd9c01f8853074a 0xfd2040c007113e 0x2407780a502e6) (w 0xfbc1248593150a 0xd9c1e4898d169e 0xb1420f4085862a 0x137c43082650e5e)))))))) (q (q (q (q (q (q (q (w 0xd7c46182270752 0x173c052883906c2 0x5540af85930bae 0xcbc15781e30412) (w 0xd9c18a8b7d155a 0x21a43b3803f10a6 0x227c0df87090dce 0x1d9c04288d90b72)) (q (w 0x16404088690e06 0x1c44f800d111e 0x9240d940859172 0xef423f81c90fb2) (w 0x2364552837f0c0e 0x227c01f88530a36 0x126c4618575000e 0x3345a940b3881a))) (q (q (w 0x22b4059898d01be 0x126c00d84a31186 0x21441d80b90aea 0x2ab4468851b19e2) (w 0x164040886916fa 0x344478367062a 0x214c45c8007113e 0xdd42e0400d807e)) (q (w 0xc645b088c28037 0x2e94200800f14d6 0x874682861b0e2a 0x92c1ce88691742) (w 0x357c37d85f30dc2 0x193c3248aad0ca6 0xfc42985690c7e 0xa402388ac80b3)))) (q (q (q (w 0x1284014c401080e 0x3c008821b00be 0xe7c41d8091069a 0x5ac468839d10d2) (w 0x214c04f88d900b2 0x15a42898821007e 0x15a454e8ce48023 0xbfc461405999da)) (q (w 0x2362040c6e90dd6 0x1afc36384fb107a 0x2640a488e2810b 0x144c042888f018e) (w 0x20404a8a510ad2 0x208420388ad0d7e 0x223a042c4c311a2 0xbfc29780e709fe))) (q (q (w 0x1afc01f885300a6 0x14c04288c280a7 0xc9c19789190102 0x13b402c8407115a) (w 0x2944434801b0d7e 0xfc4298aad19de 0x144c2b4837511a2 0x14c6a840819042)) (q (w 0x1f5c35684a90eaa 0x2aec59184c91186 0x21a400d84ed0102 0x6bc1bf8cef14a2) (w 0x101c456840f0ad2 0xfc4298aad00b2 0x2344289882106ea 0x2084008889f11e2))))) (q (q (q (q (w 0x14e0e28b5c8023 0x35ea02cc8f11041 0x3a409589730d3e 0x100420788c30432) (w 0x2d0c30880df0a6e 0x29440f888dd115a 0x223c43486ed0186 0x1a8c02981db00e2)) (q (w 0x2ab446881c506ea 0x28a029c03f10a6 0x103c2f488cb05da 0x26c4305889d154e) (w 0x158c1a881e30c22 0x1c243738b43154a 0x1ca038c03f10a6 0x246402580e30666))) (q (q (w 0xdd419781130246 0x21a4276801b038a 0x208420388ad0a6e 0x25448c832e8103) (w 0x21601f885310f6 0x232c17383a90845 0x179c263883b04d6 0x298c06080130d72)) (q (w 0x2145bd811103ee 0x19ec43484ed0102 0x2ab41ba807114a2 0x2344159803f10a6) (w 0x16402988d90e12 0x2b5c43440539042 0x276a040c1c500e3 0x20ec2ad880f0116)))) (q (q (q (w 0x23741d28cef116a 0x223c18a808114a2 0x1644688aad00a6 0x4401f885306ea) (w 0x6e444540539042 0x1662ad85751076 0x3c2bd858304ad 0x6e4048834d1116)) (q (w 0x17c0148c208103 0x20400786790436 0xe7c41d8091069a 0x2ab41ce886900b2) (w 0x5ac01f885311a2 0x14c44f809f11b2 0x10da014c0111042 0x13c4468842d160e))) (q (q (w 0x1bf451186c50dc2 0x227c04f88d90b5a 0xfc42981e306a2 0x16606f80ae80a7) (w 0x145c45684fd00a5 0x1e2029c5011186 0xdac48f881d01ca 0x1e4a03cc03f062a)) (q (w 0x20621b889b0b1a 0x214c03e86910ff1 0xcc42ed4085807e 0x1a7c24c81b11aee) (w 0x12e43a2834708d2 0x23bc27880eb0da6 0x1bf42d68085086e 0x19540d18468810b)))))) (q (q (q (q (q (w 0x20444d88510b06 0x12742ed8d770e2e 0xe6c39b83d50362 0x2142d683d71316) (w 0x1e4447809f11b2 0x145c45685011186 0x22e4008802909fa 0xea408a800d1042)) (q (w 0x27c46c85ad010a 0x223c376803f10a6 0x22b428088c300f2 0x4401484fd0a2e) (w 0x21600688211172 0xac1fa8473024d 0x8bc132826705ce 0xdd401f88530c92))) (q (q (w 0x2042ed408b838a 0x35dc24e859111aa 0xefc4a983c10e62 0x2060e283750752) (w 0x175428588af04c9 0xfd405883f905ce 0x1c040e283750102 0x19cc1c64091886e)) (q (w 0x2441fa89650e32 0x2ab438483170102 0x37c02c88d911a2 0x227c1ba81c50116) (w 0x223c3768053010a 0x140445688c300f2 0x4401484fd0a2e 0xfc429800d1042)))) (q (q (q (w 0xc04434400d9172 0xa610788688023 0x21a2029c21f10d1 0x84443440598436) (w 0x20615e886880f3 0x21a2042c2b710d1 0x18c434408b8d0e 0x24615c886880c7)) (q (w 0x21a204cc2970445 0xa24434409f85fa 0x17e02f88688147 0x21a2057c68510d1) (w 0xbe443440b1851a 0x2e615288688167 0x21a205ec2b110d1 0xaa443440c18506))) (q (q (w 0x31615688688187 0x21a2063c28710d1 0x174434405b80b6 0x36e4c8886880bb) (w 0x21a206fca6510d1 0x2b1443440e38716 0x39e53c886881cb 0x21a2074cacf10d1)) (q (w 0x296c43440ef9412 0x3fe3f4886881e3 0x21a2081c72710d1 0x1d2c434411194ce) (w 0x45e6978868822b 0x215a093c2971311 0x18cc434412b852e 0x56e42f88688293))))) (q (q (q (q (w 0x21a20b2c19b10d1 0x85443441678d4e 0x5ae1ee886882d3 0x21a2022c04510d1) (w 0xa5c47c41719a0a 0x5de199886882e7 0x21a20bdc38910d1 0x2dfc434418d9062)) (q (w 0x68e43288688337 0x21a20d3c2a310d1 0x155c43441af83fe 0x7264bd88688363) (w 0x21a20e8c48b10d1 0x1534434417d82fa 0x75e6c1886883ab 0x21a2080c10110d1))) (q (q (w 0x244445e401b8036 0xb6c16a81ec83b7 0x79602c8d0083bb 0x1644888d010249) (w 0xc6c02c800e824b 0x5ac0f2833683df 0x1644888d0083cb 0x7fe02c8a1c83f3)) (q (w 0x82636581e509b1 0x522107c19f1689 0x8460b5800f062e 0x1dca10ac03f10a5) (w 0xc2c447409b8136 0x63c11789068433 0x82c06c418f8c9e 0xa0461687a481b3)))) (q (q (q (w 0x2184132802d05ea 0x8bc3768b9304ce 0x78420f421b8c92 0x7e60fc84d6843b) (w 0xafc2ca8cdb0fa5 0x1c418e8368843f 0x19c44c288068447 0x14843c687db09a2)) (q (w 0x89e3eb830d08ea 0x20040e982310d2d 0x1a3c03587530fa6 0x165422d82cf09a2) (w 0x14843c68227057e 0xb0420f41d388ea 0x89e24a823f109e 0x2fc68a8721141d))) (q (q (w 0x12cc16940bf8a36 0x15dc2378d668463 0xa42e6424b8a86 0x9460fd8b008053) (w 0xe1446d80110109 0x1b7c5ad80a30646 0x6fe0df883a84af 0xb720b4c6e302d1)) (q (w 0x304554426b8dc2 0x160441d40c1848a 0x25645b288aa848b 0x7720f3c1e70452) (w 0x66c2698459004e 0x70c26a8d0100be 0x13520cdc5810482 0x66c5bc41c39a02))))))) (q (q (q (q (q (q (w 0x48e52c81228337 0x3720dcc1b91075 0xbea06ec4b30a4e 0x1a7427441dd892a) (w 0x90621e888e8453 0x227c136c31719f1 0x9d64c584e684e3 0x9c213bc2d70121)) (q (w 0x1b3439e41b7836e 0x72403c81ec84f3 0x8a42e7827484f7 0x1a444f427580de) (w 0x744138427d91b2 0x17c0db8155070e 0x1104147858683a3 0x1b3c363822904ea))) (q (q (w 0x1be232806f0a9e 0x8a623a86f310d9 0x22f403786ab11b1 0x554191832503a2) (w 0x17c03381b702be 0x1b6413b867680df 0x5541c3806f0daa 0x9f2037c1b700be)) (q (w 0x5ec16b827901fa 0x11a42c18061022e 0xe0c36a86cf00de 0x57c0aa854f070e) (w 0x1cfa037c05f036e 0x2b8c277852d0d9a 0x23641bd8d79023e 0x1b3c07e83df00d2)))) (q (q (q (w 0x17c0aa827b0daa 0x5ec44f406980e6 0x24a08bc54f0b0e 0x5ee0d381010bb2) (w 0x45c0bd8d3510dd 0xe0c034801f00be 0x74400f815f062e 0xe1c18e806f00e6)) (q (w 0x17c03381b702aa 0xdec0d3809280d3 0x22a403087eb093e 0xc7436d86c70b02) (w 0xe1c18b827b064a 0x7c0db815f02aa 0x19c037807303a2 0x21f41d0806900be))) (q (q (w 0xb2c399401f862e 0x1ce466d86950d62 0x1843958a7e80c3 0x21d2018c1630062) (w 0xec67140618742 0x7c028406180c2 0xe64696401f8646 0xcb2028c00d10fa)) (q (w 0x832033c703116e 0xdb43a14069848a 0x45e2be883a80df 0x33f20b1c7091769) (w 0x76c0fc417b801a 0x6de1708336834f 0x20ea0e8cac71075 0xe8c0a141f985ee))))) (q (q (q (q (w 0x9d6112827181c6 0x2a213bcd0108a9 0x9e607984b30aaa 0x20ea13dc0af03ad) (w 0xa9c0f2415f82be 0x79213ec6e309aa 0xa0637181e58db6 0xf7c38483a303f1)) (q (w 0xa0e18a80a683f3 0x19a142c5ad11b1 0x25c6604067863a 0xa1e01c8c670216) (w 0x5ea087c0b1021d 0x1e4040428987be 0x1b603681c900b6 0xd9c18a813f04c1))) (q (q (w 0xe7c00f883a80f3 0x4fe22c883a803f 0xcfa0e4c0370919 0x2252130c50f01ae) (w 0x148c456428b8512 0xa3e01f88ec851b 0x3da149c03f1565 0x1b8c3f140f78e0a)) (q (w 0x9ee2fa827a852b 0x5f214bc5350575 0x82c060417d8646 0x43e38c810e8183) (w 0x277214dc03f0a19 0x1abc3ca429d8a46 0x6161de8184853f 0x95a104c6e30411)))) (q (q (q (w 0x1bd432342578416 0x49e093819a8543 0x1cb20cdc3b50809 0xc8413c42a38dce) (w 0x98637c826084f3 0x1a62152c5e710a9 0x1e3426842a78ca6 0xa1e28f82868553)) (q (w 0x2362156c5271239 0x1bfc46c42af8e2e 0xace38988d88563 0x236215ac71511b1) (w 0xf4c46c42b78df6 0xaee1e488d88573 0x236215ec3c311b1 0x16c446c42c38d3e))) (q (q (w 0xb2e1ec88d8858b 0x2362166c3cb11b1 0xf5c46c42d1879a 0xb561ea88d885a7) (w 0x236216bc69b11b1 0x16bc46c42db8d46 0xb863a088d885bb 0x2362171c73d11b1)) (q (w 0x1c9435242ed8e7e 0xbce39285b485df 0x20ea17ac7250b71 0x4dc41d4135826a) (w 0x53e0a7883a826f 0x20ea097c12f1075 0x54441d41318262 0x4e609c883a82a3)))))) (q (q (q (q (q (w 0x20ea17bc5851075 0x6d441d406380c6 0x6ee0dd883a836b 0x20ea02fc05f1075) (w 0x6ac41d405d80ba 0x6a60d4883a8357 0x20ea0dec1bd1075 0x56441d41ad835a)) (q (w 0x5760ae883a82b3 0x20ea0abc1571075 0x5042c5415582aa 0x65637881948283) (w 0x562023c0470251 0x4d40ad42f98272 0xbee0c182f282b7 0x4e41c942fd89ee))) (q (q (w 0x134a0bec0a302fa 0x45c4a142ff848a 0xc0e2bc89428603 0xc160ab80b90721) (w 0x55a184c05d02bd 0xbec3a3430d80ba 0x8a439742318462 0xbee15e82e28453)) (q (w 0xc7e15882bb05d9 0x4a408f852d01f5 0xb44166807281f7 0x4a60df83fe823f) (w 0x57a166c2b705c5 0x91413e42e385b2 0xd7444d8230865b 0x189410343318a4e)))) (q (q (q (w 0x2c2c3cc85cb0ef2 0x81e4d687610fba 0x21b2199c46d1065 0xf7c1d483af00ce) (w 0xcd617182fe80cf 0x14940df88c902bd 0x4d41c74339848a 0xe3219ecd1b064a)) (q (w 0x1ecc040433f84de 0x16e02d848708fa 0x99c15388bf0ead 0xe406780d301ae) (w 0x119c232814081a7 0x10fc21d84e284cf 0x1a3c035862b1002 0x13d42c8872d19b6))) (q (q (w 0x1ae3c684b31252 0x171421a859517b1 0x1e3423c42a78d1a 0x19fc10b82aa868f) (w 0x168c2cf8a070ec2 0xd2e02e8072842f 0xcfa1a6c131071d 0xd3216ac2af05aa)) (q (w 0x31f2169c2af05a6 0x46418084d7082a 0x2409a87ff02b6 0xfe405981b28013) (w 0x6ec039411987ee 0x6ec07785a08367 0x1e20d8c1b10356 0x1ca03cc2bb0562))))) (q (q (q (q (w 0x3a19fc2990262 0x14065434f80be 0x18c0af40038006 0x14c4171406385ee) (w 0x32e19682450412 0xada171c31705a9 0xb841c682ed060e 0x16541a34307855e)) (q (w 0x234a1a8c7090abe 0x16dc3f643578a42 0x1f5c1ab82e90456 0x66c20f42e98dda) (w 0xd5e3ab82690337 0x44a1acc1350151 0x44e0e285370246 0x262047c08f1b31))) (q (q (w 0x3141c840998632 0x4e4186815712a6 0x48e191817c818b 0x55e12285330669) (w 0x5640af8135069d 0xc16098830482fb 0x3ba18cc30912a5 0xffc1fc82d185a2)) (q (w 0x28e051800e8647 0x4c41c880b902a9 0x2e60ba83f501de 0x161c073805b0145) (w 0x57c0aa8139026a 0x9c0f640a380ba 0x5440a7800f0d96 0x9bc16a8391064a)))) (q (q (q (w 0xbe2013c2af0222 0x17c4b540e7822e 0x7b60aa838f02a3 0x2b8a17cc2b901bd) (w 0xcd62ee8121050a 0xb4c16a834b02bd 0xd3e15781228697 0x33f21aec4bf02f5)) (q (w 0xa2c299832d865a 0xd7644f839d06ba 0x2082013c02700e5 0x9241b2435f800e) (w 0x57449d80a50596 0xb640f181db00e6 0xac40d681bd0802 0x32c1048b310a62))) (q (q (w 0x33f4371827d02d2 0xd7c145824504da 0x296468835d113e 0x227a0d6c2d500e5) (w 0x29605281bd873a 0x2920d3c6e3034d 0x5a2052c89f073e 0xfc05241db862e)) (q (w 0x6b616981ac814b 0x6c2036c06d001d 0x115c19a41b186de 0x55c17f85e302b2) (w 0x2940df82db0a66 0xb441ff4157848a 0xb6c0ab837d0346 0x55e05281bf0196))))))))) (q (q (q (q (q (q (q (q (w 0x5cc0bc808f01f5 0xcbc094811307f2 0x6da047c1bf06ea 0xb6426c86cb0dae) (w 0x3ee37186610872 0xc22089c2af0ed1 0x47e0df811f00a2 0x47c1fd80510285)) (q (w 0xcec0ab81bf05b6 0xc8a08fc181014a 0x208416d81c506ea 0x29208fc0a5023e) (w 0x1e9c17f4129857a 0xb6c04786a882af 0x47c41080a50676 0x5cc1d2811e82e7))) (q (q (w 0x5ce15d888e823f 0x5cc08c836f111d 0xfea08cc0a505b6 0x5e61d18173837e) (w 0x46608f81191041 0xe84541808f10d9 0x2940e2811f05b6 0x4641d281290232)) (q (w 0x2dc4ac408f9042 0x3205bc17303ea 0x174405b887d04fa 0xb7407783fb0ba6) (w 0xbb205bc88f05b6 0x1f408cc2b7055e 0x2dc1708691111e 0x234405282db0252)))) (q (q (q (w 0xb740778178816f 0x23c05b82db0576 0x2dc03c887d014a 0x1e605282db011e) (w 0x1e408fc2af063d 0x23c05282db016e 0x28344614079842a 0x1adc47d40b7911e)) (q (w 0x230c28780d709ca 0xa1453a864f111e 0x462094c8d10b22 0xaf4094868111fa) (w 0x46605288d105b6 0x1adc18a8367168d 0x1bac1d088fb10fa 0xa1432788c30a1e))) (q (q (w 0x234405282bd0b22 0x23c03c81190562 0x4a416d811e8253 0x1e404780a50232) (w 0xb3203cc03f042a 0x6d40d6408f8586 0x179c15b86dc814b 0x1043f541198bca)) (q (w 0x6b402e8155026a 0x2941ce834f05a6 0x342400f839f073a 0x4e4234404186f6) (w 0xbe41c78063023f 0xc7415c82af014a 0x104684812b073e 0x3a020c89f02f6))))) (q (q (q (q (w 0x22094c11503aa 0xa0458a8129073e 0x10a2094c3170dc6 0x2c540a4811b00c6) (w 0x14d437181e509b2 0x46c197412b84fa 0xb64095815f03de 0x79413e84d90a6a)) (q (w 0x4a208ac1150dc6 0x10444f817b073a 0x46c1ce81da8237 0x46e020889f02f6) (w 0xabc15c813506c5 0x5ac19b8059001e 0xc541ce839f00b3 0x5ec02086e30236))) (q (q (w 0x4e41c74041913e 0xc5c0ad88e08237 0x45417b811708d2 0x7dc69341298dc6) (w 0x319c08580cf01a6 0x193c00383990072 0x5a095c5210342 0x182c2b685e90f82)) (q (w 0x148438685150c22 0xdfc1998c208293 0x42a0b9c70d0b96 0x34e327803901a6) (w 0x33e4371805902d1 0xa2c13680fd073a 0xe7c020889f000e 0x5bc11f4007913e)))) (q (q (q (w 0x2941a540418072 0x29616b810e80b3 0x6b208dc2b90235 0xfc003416f8db2) (w 0x5e61e88cf4800f 0x68e0da81a900e5 0x4e402c815102b9 0xc940ad405988d2)) (q (w 0x78c2008cde82a3 0x6a62f389b10c12 0x14d405380470131 0xdd40ba832f001a) (w 0xabc17d4047800e 0x29e0d581b28133 0x85412a83a5008d 0x15b417440478d52))) (q (q (w 0x1e14447867d0e1a 0x20840a48191166e 0x7c4003843f008e 0x234434082150c9e) (w 0x3437184bf00f2 0x217400640478d52 0x2db433e82e88323 0xe43d1855f0ada)) (q (w 0x64459b8821111e 0x1b8c02388ad0a3a 0x1c03c864f001a 0x11e46882150d52) (w 0x3264ab80c90c75 0x50a0d9cb850c15 0x6b20dac0e3044a 0x6ec01341b78376)))))) (q (q (q (q (q (w 0x3fa013c2bd0356 0x3fe1c7838d0272 0x76e15e802707e9 0x7d4327866d0079) (w 0x60c14b8050807b 0xcf4077814304fe 0x264176808f07f6 0xadc0ba82af057a)) (q (w 0x26615e8006811f 0x4c01b8a9b0191 0x58445682250456 0x3bc0a1826504b6) (w 0xf7c04c83fb05ce 0x193c1958047000e 0x23c468821503ea 0x223c01e821902ea))) (q (q (w 0x854003836f008e 0x45c234401391a2 0x940528059006f 0xfc407188b900c6) (w 0xf7c447803d0026 0x1c1b78175008e 0x60443e88d1042a 0x3c02d815e8027)) (q (w 0x4d4008805d0376 0xc744e081ad01fe 0xe8c15d82af069e 0x1c009881106fa) (w 0x4e10a8255008e 0xe8c41082bd0171 0x11c003801310fa 0x4418e81ac8027)))) (q (q (q (w 0xbe4031846880b3 0x22e4157831d0236 0x16c01388b880b7 0x193c1be851100b2) (w 0x3f410a825503ea 0x23e05d8178804f 0x1a04cc14f0721 0x4c4688047004e)) (q (w 0x223c0198756804f 0x99412d8b5902c2 0x76c17380ef00b2 0xc3c05f81f51172) (w 0x9c149821503ea 0x4c4688047000e 0x9345c640138746 0x21f2013c92d0ee2))) (q (q (w 0x1b8c00d40138026 0x4c00688210037 0x56202cc007008e 0x84205cc1170aa6) (w 0xabc15e8363026a 0x2fe17b84688177 0x4c00686e30175 0x3205dc007008e)) (q (w 0x3fe44780c98fea 0x1834015855d18a9 0x1d4235809301a6 0xfc41f981e30186) (w 0x288c04a813b08d2 0x2c4007813d1782 0x75408883070232 0xb8c18b83630502))))) (q (q (q (q (w 0x1b8c15782bd0226 0x1484327800d097e 0x53404e812c8057 0x1f843b6878b00aa) (w 0x2e640b9867f092e 0x2f544ef8aff020e 0x31ec0cb89050ae2 0x3fa02ac5210c9e)) (q (w 0x24142c88bd50056 0x148463d848f032e 0x4c02c82150176 0x234403c8007008e) (w 0x4e1da890c800f 0xae11880b90e8d 0xc2c0f381f30485 0x1a4c33540478dce))) (q (q (w 0x8dc2538c4a80b3 0x21a03ac5b7019e 0x1e60cf8035092a 0xffc1fb81bb12a5) (w 0x2cdc2598240810f 0x1a041ce889f04c6 0x85400681f10dc6 0x1aa400388d10526)) (q (w 0x7c434081568127 0x14c414988d1042a 0xe9404986a9001a 0xb6402180fa813b) (w 0x2cdc19c815f0536 0x1b8c0df8539048a 0x227c3548093001a 0xe9404e803f073a)))) (q (q (q (w 0x1bcc5a28a3e8087 0x1cc13783908127 0x2c617e84f0813b 0x1a4452340b98a96) (w 0x30e03288108177 0x2840c3872b0691 0xd441a387d717b6 0x1af4552837f0cfe)) (q (w 0x1c2446886e70bce 0x320a069c30b000e 0x315434980cf13da 0xf4430481eb1066) (w 0x157c2b687211362 0x1b9c2f3864101a6 0x1c468830b109a 0x3ee34983c481a7))) (q (q (w 0x349207fc26f05c9 0x1cd43ad810d0816 0xf8c25684ab006a 0xf6c51f873b01aa) (w 0x10bc38486e70c82 0x23442f382a10d26 0xc6464035800e 0x1cd43c0810d01a2)) (q (w 0x1d6c0ce82590106 0xd4395859f042e 0xe7c1258aa50cfe 0xf6c21782a10d26) (w 0xa34384886f10e2 0x190400386e70bce 0xe42001c02311a2 0x9bc41283cf01f2))))))) (q (q (q (q (q (q (w 0x2b7c091817c8047 0x18c08f8158806b 0x6fc139817c8107 0x34602183a3048a) (w 0x44602181bf0195 0x416082812f08b9 0xd5a089c0d110f9 0x2d6401c89cb019e)) (q (w 0x1c37380430336 0xcda08cc8d10c9e 0x44c3718317024a 0x464456411b8086) (w 0x46608c88a4823f 0xf7c5a5818b023d 0x2daa08fc28d042a 0x151c2cf88a5086a))) (q (q (w 0x23cc3e88565028a 0x19ec35b85eb0ebe 0x11ac131860d1276 0x754511842903c6) (w 0x193c00387090086 0x2ac371828d11a2 0xa041048401016a 0x10c0898215023e)) (q (w 0x65208fc11b0a4a 0x66c08c884f138a 0x1b9c0218b4b0316 0xa34468864f000e) (w 0xd041a180b68233 0x22b401c823f0216 0xcdc0f18119028e 0xdfc39183170cfe)))) (q (q (q (w 0x46c292811f0ab6 0x2344003870907be 0x44c371828d042a 0x21f205bc821111e) (w 0x34405b81198fea 0x446088887c816f 0x3c408783a90175 0x2ee00386e70086)) (q (w 0x3c05d831b0b11 0x15fc20a86790802 0x9f418184f309ae 0x1b8c0ff828102d6) (w 0x44405b85310226 0x10c468864f01a2 0x3bc1fa40b7842a 0x174098837d12a6))) (q (q (w 0x6fc122815f02b2 0x346321800e8177 0xdd463181a7065d 0x14cc0c080f18dc6) (w 0xd2088c043016e 0x71412281138a66 0x10c08880b70237 0x5f4011813e816f)) (q (w 0x2dc44f4111848a 0x13e05b804e823f 0x2dc02780430659 0x4fc49d8022824b) (w 0x82406581e30802 0x10c37181691662 0x234412a804f048a 0x47c05b826d042a))))) (q (q (q (q (w 0x442065c1250a4a 0xf9c1fe41119046 0x137c1a2810b0626 0xebc06b8a0d165a) (w 0x21c401c811110da 0x32c1c088750006 0x49427e85250a62 0x12fc021825f0732)) (q (w 0x9540278709016e 0x1c468864f023e 0x6e40894003842a 0x10c02782450006) (w 0x13e00681808007 0x4fc0be40b78006 0x446006887c8197 0xa24021805104e2))) (q (q (w 0x5ec05b81bf0006 0xe00188b90006 0xcfa028c30501dd 0x2de36386c102ee) (w 0x1654491868f0349 0x1ebc3d8875b0f22 0x15a400384bf0512 0xa2402183a70006)) (q (w 0x2a9433f867b097e 0x144c38485690f1a 0xc00386e711a2 0x16544ce8b1a8227) (w 0xc003814b18ae 0x4964a88874823f 0x10c0ba81b50225 0x13c07e84bf0512)))) (q (q (q (w 0x12fc144889f097e 0x44e2ca82a8809f 0x2082096c1bb02a9 0x444006828f130a) (w 0x13c0018569097e 0xa6402e812c809f 0x48c007896b026a 0x1c01d888e825b)) (q (w 0x13c45c41318006 0xea407581008277 0x14a4380839500d6 0x1b9c02188c305ea) (w 0xdfc33f8003000e 0x1c24468855b154a 0x230a075c175000e 0x5d407580350a52))) (q (q (w 0x230a075c13b0086 0x3ac28e88ad0056 0x4ec0ba8003000e 0x1eac089875a81d7) (w 0xdfc1d3867f0f5e 0x1b9c02188d1154a 0x40600387090006 0x156c01a81151839)) (q (w 0x5d402183df0202 0x21c401588748227 0x44c27e851d01e2 0xc003813b01d6) (w 0x4c444781750086 0xde17b80368057 0xfd2075c05d12a5 0xac41040f18632)))))) (q (q (q (q (q (w 0x4c608b84d88057 0x206201bc0370105 0xac021804f0446 0x4f602182228107) (w 0x1b4c38d80e508d1 0x1cc05b80db04de 0xdc0d581bb01de 0xde02183bd01be)) (q (w 0x223a015c02b0106 0x4b201ec8d1007a 0x1b242d38871083a 0x44c01a80b90a3a) (w 0x1c43a85290966 0x6c0ba80430006 0x223c01d8b07085a 0xc0038043007a))) (q (q (w 0x85409d802b11a2 0x5d4038402b9042 0x1c60158043007b 0x13c03880371031) (w 0x264048402b8056 0x3bc4a9807304de 0x182201bc1ab0376 0x13c4688b8518aa)) (q (w 0x4240cf801280e3 0x4e06781070c76 0xc290800700e2 0x20e3ac8c5a80e3) (w 0x157c2b687210365 0x223c0f980470ace 0x193c29081f5061e 0x1c01588d10006)))) (q (q (q (w 0x2dc0b5800e8123 0x17c02e813506fa 0x2660af815901e2 0x50c04c8025006d) (w 0x156c080409987be 0x95429080430132 0xac07e80910006 0x7ac038409187be)) (q (w 0x41c107863a80e3 0xd4405680cf0fb6 0x2a941bf867f03a6 0x1c2429086e70086) (w 0x1c001830b109a 0x1c40bc40e591a2 0x157c2b6872107a2 0xc426835501ca))) (q (q (w 0x1c6185800711a2 0x33c03a83b50c75 0x160018007000a 0x2a941bf867f03a5) (w 0x1c00187090086 0x234041407591a2 0x1c840bc8b8503d6 0x1403a855f0ada)) (q (w 0xec373804f00e2 0xc185884d06aa 0x2562002c8d1000e 0x2a9403a8605015a) (w 0x2344003830b109a 0x316c3e2841080e3 0x2b45c284eb0c1e 0xec373804f12b2))))) (q (q (q (q (w 0x1c001830b109a 0x4c0cc408391a2 0x7ac19486010d7a 0x1484373804f0106) (w 0x21341aa803b0e12 0x193400380030616 0x157c2b6872111a2 0x16001800500e2)) (q (w 0x12bc25382331259 0x1d433f80cf0b6e 0x21341aa8aa506fe 0x1af4027852101a6) (w 0x234437380030bce 0x4e18580070e12 0x16fc49686930545 0x16dc08384a70466))) (q (q (w 0xf440f58199019e 0x157c2b687211362 0x190406986bd0026 0xc2c42680050bce) (w 0x2344027803b06aa 0xc38485210dce 0x742084005800e 0x1d6c2f48b8d0c16)) (q (w 0x23443d687af0f86 0x640864013809e 0x67c2df80928033 0x41a00ec003000e) (w 0x852038c0a10136 0x5408540838122 0x10c400b829f1276 0xc01d8521009e)))) (q (q (q (w 0x564688641000e 0x102c01780191275 0xc441898755002a 0x1f3400e80710d7a) (w 0x1d6c3eb87db0f86 0x1c2429086e7009e 0x23442f380070076 0x56001856d0abe)) (q (w 0x212a00cc0830275 0x1c2c885990e8e 0x1c1a388470006 0xb45bb401d8006) (w 0x1d1c43840018002 0x10d4346802f90ea 0xc2c885990b7a 0x1f346cb8071800e))) (q (q (w 0x1c37387090fae 0x20e001856d0abe 0xe414e8cc70ea5 0x16fc038802f0f96) (w 0xc29085910b32 0x8f41dc4071800e 0x1ea400987b50072 0x193c2908043074e)) (q (w 0x336c009c8d10006 0x182c0fb8071147e 0x20c33d85e91686 0x193c384855f0ada) (w 0x1c37388d10006 0x1f3408e82268107 0xbc3eb8039054e 0x10c2c885990b2a)))))))) (q (q (q (q (q (q (w 0x2344001864f0a42 0x1a3c57c408d800e 0x19fc04682a319b6 0x20c391837f0f1a) (w 0x234400187090a42 0x3592041c0070dce 0xab449d822d046a 0x2f6c43884110c5a)) (q (w 0x1b9c3278521009e 0x21d42c888d10bce 0x23600380030b32 0xe414e80e10215) (w 0x1efc3cd8001011a 0x1d6c3a884610f0e 0x16742cc8521009e 0x4a000c0070006))) (q (q (w 0x1a4c02c8a47058e 0x1c37387090cf6 0x15b42af88d10bce 0x1c1400040138006) (w 0x1c2cc85bf10ea 0x872000c33b0006 0x10c0168b59047a 0x2344001864f0a42)) (q (w 0x193c3908608805b 0x1e202cc8d10bce 0xe411e892d03c2 0xb402b80591066) (w 0x1dac0008a3f19b6 0x157c2b680130ea2 0xcec0418709009e 0x148400386e707be)))) (q (q (q (w 0x10c3fa802b0006 0xc29083df0202 0x23c68a40018056 0xc0fa855f0e42) (w 0x241a009c8d10c9e 0x87c4968b590582 0x1e342b380750cfe 0xc3c009872306fe)) (q (w 0x854327800103ea 0x234400c833b07be 0xac00185210dce 0x2bfa000c0070e12) (w 0x24b43c48cd91986 0x14843c6837f0556 0xc38487230cfe 0x4e46880070dce))) (q (q (w 0x2202000c0010275 0x2102002c399000a 0x414580430252 0xafc5c74019809e) (w 0x21b41d78d0b0452 0x3f41cc826d02d2 0x1c24027828b0086 0x1c3738003113e)) (q (w 0x4468867f0cf6 0xc4c59f890e8057 0x1f5c1ad822b0592 0x291c15f8b8f0faa) (w 0x1b9c001864f075e 0x234433f867b000e 0x75400480d0805b 0x1b8c1408bc1062e))))) (q (q (q (q (w 0xe64016800990da 0xa2c021802b04be 0x85444f8007009e 0x4ac017402b8002) (w 0xec5db8b2d0b22 0x9b40b4886d075e 0x13c145804301fa 0x234400080070006)) (q (w 0xbc42008206805b 0xbc1f48d5305d6 0x16742dd85bf0a52 0x291c0e388750b22) (w 0x45443683af0076 0x1c342ad802d04be 0xac5528b430732 0x10c10a864f113e))) (q (q (w 0x1b9c468804f0516 0x1c00087090006 0xb6000889e8057 0x21b401d8505031d) (w 0x10c07e826d02d2 0x1c00183990516 0x15e00088d1009e 0x32d458081c917b5)) (q (w 0xc46883af160e 0x2402cc00703f6 0x227c1cc805704be 0x10c33d867f042a) (w 0x4003804f0516 0x26468802b0c82 0x1b8c552855b0351 0x1c027828b10de)))) (q (q (q (w 0x1d646886410002 0xebc00a8693148d 0x9b4552816910da 0x13c145804301fa) (w 0x1d400080070dce 0x21f200ac02b0012 0x5412f80190092 0x5600380010086)) (q (w 0x225c30485291ab1 0x2a9412f88810076 0xa2c00a80050732 0x40018007009e) (w 0x234401586410bce 0x1a4c02c40058012 0x97c08a886d0ad6 0x15c1cc855b0ada))) (q (q (w 0x24002889f154a 0x10c468802b0c82 0x1c02780010516 0xa443e40058006) (w 0xec41758bf28013 0x14242e385950026 0xc29081a10e42 0x14a45304013800e)) (q (w 0x71c43a85910966 0x1c384800312fe 0xc1018006802b 0x21c428e806a8057) (w 0x21d429488a101da 0x1c8400a83e30056 0x854009825f1b8a 0x1b9c027828b0e06)))))) (q (q (q (q (w 0x1c24002833b0006 0x234433f867b000e 0x61a015c02d0002 0xd1c5ed84490e56) (w 0xfb446886e70c56 0x71a024c003000e 0x12464a82511b9a 0x7ec33f867b0e12)) (q (w 0x1c46886410e42 0x28ac31640498006 0x316400a842d0752 0x141c43a870501da) (w 0x97c6e2801f0092 0x179c32082150026 0xa2c468802d0056 0xc00386e7009e))) (q (q (w 0x4e00080050676 0x4c00fc0011a31 0x71c2c8802e8027 0x1c384800312fe) (w 0x1c422680268057 0x7dc1d983b100ce 0x157c02781490056 0x6842908aa50ada)) (q (w 0x2344001864f1686 0xa1a013c0070112 0x2cb40e382eb0b3a 0x334033897f1a16) (w 0x1c2401380390216 0x22400181a10a42 0x78c1314027800e 0x9c3718281066e)))) (w 0x10c13682150c9e 0x1c468804f0516 0xb400980010676 0x27800a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15302402076),(1,1867872),(2,15302311964),(3,1867902),(4,959367337285681196),(5,106115154387097),(6,1736885),(8,106114751537196),(9,15301713948),(10,609135415959262362211719823412),(11,802211744924353257518410235929),(12,8412471986465083293724),(13,959372835649953836),(14,2542574901125370335346711082138818044144189480),(15,15301255196),(16,75566940393294483953090663),(17,7896030718496965705772),(18,15906545728),(19,1026904284769714204),(20,959367338091946028),(22,15301345308),(23,67103242112291333256839220),(24,11601985131855335637184769679861059513225297756184),(26,8117540287060440875036),(27,1062955625736405020),(29,69825498636343),(30,869295343664463900),(31,169),(32,40877614981350711733550390980802510873),(33,1867821),(34,8670771446647633502252),(35,314468204079177131612887466000),(38,70125113921492577663877265),(39,1867861),(40,66498041377798303212994588),(41,125905155432492),(42,250093207486023655595853422612),(45,6752228976192945225756),(46,79724055724060),(47,77524495597596),(48,7896026217644439642157),(49,959379431309541404),(50,106115020169260),(52,1098996520873361436),(54,8707624400198174908460),(55,7932969247040450404496),(59,7896026217644439642164),(61,2109529069008961982502910709432344),(62,60480052191273),(64,1062946280089681964),(66,1062946280492531756),(67,1153027619828400156),(68,83571407069208),(69,130307497500716),(76,544757999706724759912413757468),(78,855770800954933292),(79,106114751733804),(81,64079562414144953503809564),(82,1062978713132253228),(83,106114550341660),(87,130307900350508),(88,609132393755537921764811071585),(89,106114751782956),(91,1103488021241888796),(92,609133300449902632736692101217),(93,4320631145445736334107345198350364),(94,130304007315500),(95,1053963823471042588),(96,8449433042359063699500),(97,7121204404355286269976),(98,71636972365953642808049692),(99,129204361715756),(100,12953510069),(101,8117351107834249838620),(106,160630891546948053393114602613965475487760),(108,9003042552144851132460),(109,137451235827756),(110,125908511531209),(111,129205368447020),(113,6493974536619681030188),(115,120410818740252),(116,77682191642742457229213740),(117,869299740905668636),(119,106114751643692),(122,75566866754954021261688934),(123,968378385838825619),(124,117658147291287),(125,21103746038074206555613330798652178436),(127,8781505959783715618860),(129,1031441426414854188),(130,3854110964551113968865206933962780),(135,1071986469457674284),(136,1736756),(139,121510733455388),(140,117110941868084),(141,7859182254247433830428),(143,37885148072806216798443439566914560021),(145,137449892577308),(146,7121267470150010585140),(147,9002984002600647262261),(151,87421577486364),(152,9002997513400738152476),(153,15369412652),(154,10403078172),(155,120406926319644),(156,14698111004),(157,1867988),(158,1026926830194729062),(160,995415378107310109),(161,990898032772218908),(168,129202481627164),(169,128657693180059),(170,87971266134044),(172,120957017735196),(173,1058443778832302108),(174,120956614967324),(175,120957017620508),(177,69826371133527),(178,9003069581441411350572),(179,100617462030380),(183,1022396288706379804),(184,130307497607212),(186,106113677860892),(187,134703127846956),(189,1736896),(192,1474589),(194,869295895434543256),(195,60480052568134),(198,1153027619828269100),(200,12953493657),(201,138004079018197),(209,95668317397020),(213,106113677910044),(215,7859182270745812500520),(216,9445602261082954891292),(218,58336574137350600991801372),(219,7121244941704700985372),(221,106113677795356),(222,1572909),(223,106113677393948),(224,866596112242148767599620784158),(225,9003002018649834012804),(226,106113677860960),(229,75565759801672666694475922),(231,128657156366540),(232,120409476751388),(235,8707894651364685422636),(236,959367338092019865),(238,172883715272957970601425167249064245780505),(243,3837170494450901999641),(246,9224227808755241549852),(249,247727119315181573),(252,7121015222936581611564),(256,61026586763311),(258,4649079464410648657936),(261,125905155678252),(262,1098999269787607136),(264,134152566489132),(265,125905424130092),(266,40),(269,2251602503416454389421705592602649),(274,121501739647029),(275,1967594299905833852116760302698521),(284,30829600855720030204313616),(290,121510329843740),(291,100616522457190),(295,819747502366670951),(297,819750800901554279),(299,8707894644216517910572),(302,125906229436460),(303,105563317854232),(304,423386197419933721),(307,129207448117277),(309,15369412771),(313,1335349),(314,7121163835125805785132),(315,73752334192262376191942764),(316,609140252142318315476933337235),(317,1058471820808724524),(320,117112149811244),(321,959372835784401049),(325,14228652116),(328,129205569732783),(330,990910129817165977),(332,1126006021661343888),(338,486445941273698309),(341,1837535724955205722),(343,2056318),(344,16577388670),(345,16846250110),(346,16846119038),(347,16576921702),(349,106115691372670),(354,122610245099646),(367,9076843043636282515558),(375,131407344418943),(377,1004422574275289185),(378,17248018529),(379,121510330736668),(383,972894630654509084),(384,1098998720098902044),(390,8117288053044708474908),(408,64987622022584757836890209),(415,9224241329451071307804),(419,21103969179243074370800930443997315144),(422,1126004372393943068),(423,89618653741084),(425,55617339782617703767531593),(428,945853788350210076),(447,7181475932),(450,138004078960837),(533,73752592523261496807063649),(541,13423403111),(644,4685909894469454659609),(658,119311441764448),(664,119311307448416),(671,977398780306587745),(672,977397680794959969),(688,4685909893919765954589),(707,995415378645057633),(723,135804183290052),(731,531454995149824019),(761,15369789542),(780,1062977070777794724),(783,553993337607725124),(792,131407277514854),(798,9076870065234516426854),(811,9003074085041038721126),(815,128106527785063),(822,3800484182882397790244),(833,119687567288489461315674144),(836,463922444504809545),(852,1474605),(896,16577650790),(897,16577388646),(932,1062975420436652134),(937,216056316706820),(938,218255339962372),(955,73751153181757959999660057),(966,38387896309796549945917471),(971,3350821),(993,3252549),(996,3187015),(1003,217710416576588),(1009,1098999269787607193),(1011,3318111),(1017,138003206545604),(1018,117110941868213),(1026,8707894651364685938852),(1041,7896035226495378194534),(1049,32039855012065095822385156),(1050,1099004215307944082),(1072,468396903785332753),(1083,100067035111527),(1089,1031441426146426982),(1094,8781681621611203313766),(1096,109962437927015),(1126,855784545454309478),(1131,9076856556085908750514),(1135,117657945514073),(1145,3911115109376611991556),(1151,75566940379783685070979175),(1154,436900846807285789),(1163,117661167190105),(1174,3911115109377417396240),(1181,56631627382820),(1192,118210453495961),(1193,12953575568),(1205,1466500),(1240,59380540940324),(1280,968371786755547283),(1290,16624427273292065200537604),(1299,31435650374687562276347921),(1303,463904850170945558),(1323,106115691372688),(1339,121510733267122),(1343,463904850171043881),(1357,4648867771588662247440),(1362,8523710556),(1368,67077457846357),(1382,109961364119641),(1391,138003475005653),(1421,3911115112128210075664),(1432,9002875898615794270360),(1441,486445941138989091),(1453,9003074083389556687011),(1461,31435318265738591692202009),(1478,486447590608248900),(1481,499956736397221924),(1508,12282388612),(1509,3837359656632313913361),(1514,3246811622151735681029),(1517,38387305919409498479984711),(1524,9002970490153102508185),(1525,9002979499002228711620),(1528,1098978926540390553),(1548,436900846807261209),(1580,968391031162069145),(1592,3578997148809330630676),(1597,436897547735506969),(1607,31435650374687562141933576),(1609,3579091737048036671505),(1611,999917328065290387),(1625,463901001746030614),(1644,3579064689608527888401),(1662,1573044),(1664,117112149655684),(1673,1031441426817654949),(1676,1572917),(1683,25389360826428660365017092),(1700,1031445275444158665),(1711,13422633001),(1713,9224480056518695862455),(1717,1053968221517553861),(1726,619044377030187124733630783666),(1733,1031443076219551877),(1739,314473646569893875051563532364),(1753,314470321470447076364236955694),(1762,117110270763161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456916 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2b7c01a80db0345 0x111c11c82688057 0x365c2e48b8d092a 0x14a443888750b32) (w 0xf8401584fd0a6a 0x541d983b107c6 0x2a942ad855f0ada 0x1c0c384833b1b8a)) (q (w 0x234432786e71686 0xb400480190026 0x10c027828b000a 0xc0038001004e) (w 0x58c3e48430802b 0x5c34987bf030e 0xc290804f1066 0x349a013c8d1000e))) (q (q (w 0x31c40f4810b012e 0x182401382150072 0x2a942af856d054a 0x22429081a11362) (w 0x4c0018007009e 0x5432085e7005a 0x3ec344402791a2 0x21c443a859902c6)) (q (w 0x371401585350a52 0x2a940fb81e90ab6 0x9c00480191362 0xa2c02180150c82) (w 0xc00388d1009e 0x7c0098001000a 0x1644032802e8003 0x19ec60c8509003a)))) (q (q (q (w 0x14842e58aa508e2 0x1b9c4688043032e 0xc2b880070e12 0x30c40640058002) (w 0x21b403288428013 0x19ec60c81dd0027 0x142e58aa50922 0x10c00481970a42)) (q (w 0x15c4003870911a2 0x47a002c0010006 0x2ac47981e9044e 0x2f542e585610f1a) (w 0x10c0cb852100aa 0x193c2b88709009e 0xc00380010dce 0xcc4003401591a2))) (q (q (w 0x5441040198006 0x14552867b0cfe 0xc2b8800711a2 0x2d40fe40058002) (w 0x1fc30681cd021a 0x2f6c58d80170c5a 0x179c0278043000e 0xc000819711a2)) (q (w 0xaac3cb87d70f86 0x172c482856103ba 0x15c438481970a42 0x1c37380030002) (w 0x2400bc8d10c82 0x205a004c0430026 0x24ec336840117d6 0xc5c40d833703c6))))) (q (q (q (q (w 0x204401d86e30502 0x19fc00480151026 0x10c0028aa50cf6 0xc2b8800711a2) (w 0x19442440058002 0x2a9433d867f002a 0x10c002881910e6 0x15c400388d1009e)) (q (w 0x224a002c0010006 0x5c60c801903ba 0x225c238867b002a 0x148401d85cb154a) (w 0x97c4378881032e 0x1c242b880050516 0x1c4688001009e 0x3dc03640058006))) (q (q (w 0xc741de823b00de 0x14240c2867910ea 0x21042b8836d154a 0x40cb8043035e) (w 0x52004c0070006 0x31ec552837f08e2 0xc29080010ae2 0x24009c8d1000e)) (q (w 0x1fd44084009800a 0x2112004c0050012 0x97c02180130052 0x14004886f000e) (w 0x4c0b388488013 0x2064002804f0086 0x16027800910e6 0x14004c3a30001)))) (q (q (q (w 0x1400d887c800b 0x280410840138086 0x10c0a0854f062e 0x135c24080010006) (w 0xa5437184b30a52 0x21bc440803b112e 0x1400180070026 0x137409240138012)) (q (w 0x19fc1a340158506 0x16641a98aa50cf6 0x4f400a88750a0e 0x1b9c00087090ae2) (w 0x23441b78003000e 0x1400980090506 0x3714004886e8007 0x4ec00180050026))) (q (q (w 0xc1cf80008007 0x1c6c05f81928003 0x1c0418b86dd11ae 0x1b7c01d88c30966) (w 0x2001c0010be6 0x344c36e40058266 0xadc18b82af066e 0x17cc36f888f0006)) (q (w 0x4d441a40038002 0x6fc0ac86df062e 0xe0018001048a 0xc003c3a50009) (w 0x1b7c598400390fa 0x85412a800104ba 0xacc234400981fa 0x4099887c8027)))))) (q (q (q (q (q (w 0x412001c003037a 0x295c466800f0642 0x57c07c805f00ba 0x1b7c10681bf02b2) (w 0x1b7c21540158002 0xbbc31e40178002 0x5fc1794019808a 0x7636f80008037)) (q (w 0x200fc65b0001 0x105c00040278836 0xae37080008053 0x2016c5f50001) (w 0x1864000402f8bee 0x10e30e8000806b 0x2024c6170001 0x1094000404f8c2a))) (q (q (w 0x15e210800080ab 0x202cc08b0001 0x184c000405f8442 0x19e30d800080cb) (w 0x2035c0af0001 0x40c000406d900a 0x1c66b5800080df 0x203acd8b0001)) (q (w 0x2d6c000407982ca 0x20e6be800080ff 0x2044c1710001 0x364000408b870a) (w 0x23e6a48000811b 0x2048c8830001 0x223400040938be6 0x26e32b8000812f)))) (q (q (q (w 0x2050c7490001 0x75c00040ab8416 0x2be12e8000815b 0x205ac2130001) (w 0x304000405380a6 0x30606e8000817f 0x2061c26b0001 0x9ec00040cd84ae)) (q (w 0x33e08c80028003 0x76441081bd0011 0xc43e80cf062a 0x11a41d181308007) (w 0x266808027003a 0x19e4055805304ed 0x7401380a10122 0x1c0416f83f6819f))) (q (q (w 0x2f429f82f500e6 0xc040df81ab0376 0x45c09b815902ba 0x19c0388055001e) (w 0x24c00e80790136 0x24c012806c8137 0x147c647406d87be 0x22b44108039008e)) (q (w 0x63201cc215111e 0x31c0424047806e 0x17403880ef00e6 0x5640af8137025e) (w 0x25401c8245037e 0x100402a8065001e 0xdf404d863f00da 0xc19380cf007e))))) (q (q (q (q (w 0xe600183a304e6 0x11a036c3df0049 0xdf405d804785ea 0xc05a806d064e) (w 0xe600183a30072 0xe4036c3a10005 0x1ce0ba80e68073 0x74033807900e1)) (q (w 0x11a4032810e80f3 0x1c0405884d70c62 0x230c00e84b30a52 0x24c031807300f2) (w 0xc1d181750076 0x3a032c0030742 0x1cc234807982a2 0x5d4055805300c6))) (q (q (w 0xe403283a10746 0x357c10a40658006 0x26e1d1811a812b 0xe400180650742) (w 0x34640014039911e 0x1c201cc03900cb 0x26402180a5022e 0xf7c049803f004a)) (q (w 0xe41d083a3003a 0xabc36e40718006 0x1562052c96b0133 0x3c29f8137058a) (w 0x7415a81170602 0x340405240bb9a02 0xe840558053014b 0xadc049801d00e2)))) (q (q (q (w 0x19603280030072 0x22038c65316d5 0x2ac050806b00b2 0x261d0809100a6) (w 0x4bc33a80ef0109 0x3cc13c80a908d2 0x7402180570966 0x22b4038821480a7)) (q (w 0x1141778097085a 0x14c00780bf048e 0xe8c38180430802 0x24c056831d01ea) (w 0x9e40074053803a 0x2ac0074085803a 0x24407983588123 0x2456684b300a6))) (q (q (w 0xc056831d0746 0x62029c09300ca 0x24c00780bf048e 0x6618e80910e06) (w 0x12dc36e808b09ad 0x14c29f84390032 0x7404980ad063a 0xc00480650e06)) (q (w 0x6602a80168013 0xc1cc80250011 0x325c00d80a88013 0xc84259808501e6) (w 0xc1d080088037 0x20840018399113e 0xe8c12280148013 0x8c41180ca802b))))))) (q (q (q (q (q (q (w 0xe8c09382450a4a 0xc9c032801d0702 0x240328015007e 0x2600183a10006) (w 0x91c055804508d1 0x26425a8d0100de 0x2b4381801d063a 0x24c6b140158126)) (q (w 0x73c0328703003a 0x1640358009055e 0x260328009002a 0x2200ac0ad0149) (w 0xe8c0d8400980da 0x24001809b05ea 0x8e00183a10072 0x33f400e80af17e1))) (q (q (w 0x1b401180090072 0x7401280148013 0xadc049834f002b 0x2467e83a307be) (w 0xe0368003064e 0x6ec0d589530139 0x632004c139018a 0xe84088402385ea)) (q (w 0x116001800c8073 0x22e2029c00302f5 0x2404440038006 0x8940a180e3006e) (w 0xe8c1d0806587be 0xd2001c87d0006 0x187c55840298052 0x100433c85130ad2)))) (q (q (q (w 0xa033c0670092 0x552001c053008a 0x1c6c09c81ed01d6 0x444a98050808b) (w 0x14e13a88b880a3 0x254c02e80e90619 0x1460c6805107ea 0x6d202ec3a103f1)) (q (w 0x1ae1ef831d036e 0xd3419f80ef0145 0x1b61de831d01b6 0x182037c0c111bd) (w 0x16423440618182 0x12d468080ad0002 0x21600e84d90dae 0x156c5528679008d))) (q (q (w 0x11a2023c027010a 0x5600a802d805a 0x3c00a86cf02b5 0xbdc08b84690002) (w 0x9c1ef8047010a 0x2ac012807e802b 0x9c00e83df002a 0x2a6a00ac03f06fa)) (q (w 0x3364517859b059e 0x8bc03e80d704c2 0x21b4408884110ea 0x18406083a10006) (w 0x1bc01f83df002a 0xef406f8468802b 0x214023c2f7022e 0x232030c6a9004e))))) (q (q (q (q (w 0xe84013801d03a2 0x5600a806110fa 0xec130859b0409 0x11a441088c30cc6) (w 0x8bc03e88611726 0x45c0018649111e 0x17c68084d905ee 0xc5c10a833703c6)) (q (w 0x3040618027003a 0x13200ac0150fea 0x1a4c1dd403b84a6 0x67c3db82690d06) (w 0x28543a987550066 0x32cc2db820102da 0x79c117807d14fe 0xc374864903e6))) (q (q (w 0x7c02c80288067 0xec05b4029816a 0x2d404f801f02ee 0x21dc026403b8006) (w 0x22e2026c3930532 0x4e40264015802a 0x19c36886d9005a 0xea00fc003003e)) (q (w 0xa400f86c10246 0x14200fc09f016a 0x3fa014c009006e 0x6ac053895301de) (w 0x440b7403b8376 0x1204040804305ea 0x22402885870912 0x10e25f818d008a)))) (q (q (q (w 0x2412781df14ed 0xdc01d89530112 0x86a004c0030376 0x1a44004804303c6) (w 0x21b4408884100fa 0x7c1be843f07be 0xda004c003002a 0x8940da80290112)) (q (w 0x44051402987be 0x240bb80b7014e 0x12fc00f837d0052 0x7e40354009802a) (w 0x2600a800910fa 0x2400a84bf0071 0x2425f800c8013 0x12c19f4009802a))) (q (q (w 0x11a40e582910242 0xc0436d84b705ee 0x3045f487f3011e 0x5d400e80270a6a) (w 0x169c01040119172 0x22e401385350fe6 0x441b7821504aa 0x6d443e40118006)) (q (w 0x240ba801107be 0x2600481910d52 0x46013853105fd 0xf7c0da40159172) (w 0x6fc43e8015003f 0x3200ac0090d52 0x2600480150022 0x3643e80651171)))))) (q (q (q (q (q (w 0x22008c1810011 0x23fa003c011000e 0xbd40434009855e 0x2cc05380228023) (w 0xdf443e83a10022 0x306434a8db28023 0x21c4408807d18f6 0xe8c001884110da)) (q (w 0xfc0088007159a 0x11a400080788023 0x1cc0448063019a 0x24b2000c3a102ea) (w 0x157c2b6807b1926 0x1cac1db83b50d26 0x29fc117807d0062 0x228c44288490a3a))) (q (q (w 0xf7c448887d0002 0x3f401f86ef000e 0x54a000c0030022 0x135c500826700ae) (w 0x25ac066800f0fc6 0x2a941d280750cf2 0x15c400e84b30a52 0x41d1887300ee)) (q (w 0x154c05440018022 0x6c0798c97005a 0x5c00780571792 0x1c14259843b0032) (w 0x2ac024400f8006 0x1a4c06a4011805e 0x6400e81c2802b 0xb4267804e802f)))) (q (q (q (w 0xbdc08b80b90112 0x10ec2598705001e 0x5a007c003003a 0x9cc007853f008e) (w 0x21f4003865f0746 0xe84001803f0002 0xd4c43a400f90fa 0xf200bc00310e2)) (q (w 0x10ec62c80170746 0x66001800706de 0x10ec62c83a1002d 0x64001800706de) (w 0x52007c001001e 0x58c2cc8bcb0d2a 0x1b2405888b1085e 0x16401b806d0da6))) (q (q (w 0x74406f846908d6 0x150440c83a1077a 0x224400086ef0876 0x1c45183a30a3a) (w 0xc01f800f10e6 0xd4c4a888b0802b 0x3c451801506de 0x60018001000e)) (q (w 0x17400084bf0221 0xcc41040018002 0xf7c447887d042a 0x102007c007159a) (w 0x78c36c805b0312 0xac415d8035009e 0x4c0414015803a 0x15c5e48d010176))))) (q (q (q (q (w 0x2b34008801500aa 0x9400e82b1000e 0x22e445688210cbe 0x1c1ef821504aa) (w 0x6040018001001e 0x604032887c801f 0x3e43e83a1001e 0x12543f3842f0381)) (q (w 0xeec54d87bb144e 0x29fc167816d00f6 0x32cc03e822f0a3a 0x223c10a88ad012a) (w 0xc07e800707be 0x3c43e83a310fa 0x2c00440118002 0xc15882bb06de))) (q (q (w 0x6000800f0022 0x22b2004c01d00d1 0x24006400b800e 0x21f400088c30746) (w 0x22e2004c87d0742 0x212006c1bf003e 0x10bc13980710802 0x3412288ad1042)) (q (w 0x137448b82150002 0xc43e80070012 0x21f41d0887d0746 0x21f408d8052800f) (w 0x1aa40c081c507be 0x644000c0070002 0xac3bb8820800f 0x85400580030002)))) (q (w 0x40648007111e 0x227a001ccfd0003 0x1400140018002 0x1073a) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  intro h28 h30 h56 h58 h60 h62 h64 h74 h93 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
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
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2456916 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,Z889,Z1712,Z2545⟩,⟨⟨(R u7 Z342 7),Z4035,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1047 u5 5) u29 29),(R u101 Z1936 101),(R u62 Z2771 62)⟩,⟨Z548,Z1222,(R u60 Z2226 60),(R u121 Z3039 121)⟩,⟨(R u71 Z748 71),(R Z1446 u124 124),Z2368,Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3956 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,Z910,Z1755,Z2594⟩,⟨⟨(R u1 Z402 1),Z4078,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1099 u150 150),(R (R Z2061 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,⟨(R Z594 u74 74),(R u121 Z1277 121),(R u60 Z2242 60),(R u62 (R u30 Z3178 30) 62)⟩,⟨Z777,(R u62 (R u30 Z1518 30) 62),Z2398,Z3524⟩⟩,⟨⟨⟨Z178,Z3981,Z178,Z178⟩,Z950,Z1819,(R u60 Z2649 60)⟩,⟨⟨Z458,Z4142,Z458,Z458⟩,(R u7 Z1135 7),Z2122,(R u121 Z2931 121)⟩,⟨Z652,Z1355,(R Z2275 u124 124),Z3261⟩,⟨Z801,(R u93 Z1582 93),Z2444,Z3633⟩⟩,⟨⟨⟨Z291,Z4009,Z291,Z291⟩,Z982,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2699 u120 120) u124 124)⟩,⟨(R Z519 u3 3),(R u71 Z1174 71),Z2188,(R u121 Z2981 121)⟩,⟨Z705,Z1391,Z2333,Z3328⟩,⟨Z859,(R u30 Z1608 30),Z2486,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,Z895,Z1727,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z362 71),Z4043,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u93 Z1054 93),(R u101 Z1940 101),(R (R Z2800 u120 120) u126 126)⟩,⟨(R (R Z570 u28 28) u140 140),Z1235,Z2230,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z758,(R u93 Z1493 93),(R Z2378 u126 126),Z3430⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3962,(R Z87 u74 74),(R Z87 u74 74)⟩,Z919,(R Z1761 u97 97),(R Z2615 u179 179)⟩,⟨⟨(R Z436 u74 74),Z4108,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1108,(R u57 Z2074 57),(R u57 Z2919 57)⟩,⟨(R Z598 u74 74),(R u30 Z1305 30),Z2253,Z3226⟩,⟨Z785,Z1553,(R Z2408 u39 39),Z3598⟩⟩,⟨⟨⟨Z184,Z3990,Z184,Z184⟩,Z961,(R Z1839 u164 164),(R u60 Z2656 60)⟩,⟨⟨Z462,Z4148,Z462,Z462⟩,(R u7 Z1145 7),(R (R Z2140 u58 58) u170 170),(R u121 Z2935 121)⟩,⟨(R u30 Z668 30),(R (R Z1364 u28 28) u155 155),(R u101 Z2304 101),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨Z809,Z1586,(R (R Z2460 u64 64) u176 176),Z3642⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4013 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z995 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2716 37)⟩,⟨Z525,Z1183,(R Z2195 u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z716 7),Z1422,(R u62 Z2341 62),Z3359⟩,⟨Z868,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2493 57),Z3703⟩⟩⟩,⟨⟨⟨⟨Z35,Z3942,Z35,Z35⟩,Z902,(R Z1734 u33 33),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z368 71),Z4049,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u93 Z1064 93),Z2022,Z2806⟩,⟨Z578,(R u57 Z1250 57),Z2234,(R u57 Z3117 57)⟩,⟨Z765,(R (R u93 Z1497 93) u94 94),Z2382,Z3473⟩⟩,⟨⟨⟨Z157,Z3971,Z157,Z157⟩,Z932,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2626⟩,⟨⟨Z447,Z4132,Z447,Z447⟩,Z1118,(R Z2086 u33 33),(R u57 Z2923 57)⟩,⟨(R u93 Z628 93),(R Z1336 u94 94),Z2260,(R (R Z3234 u64 64) u191 191)⟩,⟨Z791,Z1562,Z2420,Z3603⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3994,(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z968 u67 67),Z1846,Z2663⟩,⟨⟨Z497,(R (R Z4154 u56 56) u120 120),Z497,Z497⟩,(R u71 Z1158 71),Z2164,(R u121 Z2939 121)⟩,⟨Z682,Z1373,(R u101 Z2313 101),Z3318⟩,⟨(R u1 Z828 1),(R u93 Z1591 93),Z2465,Z3651⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4022,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1002,(R u37 Z1908 37),(R u101 Z2736 101)⟩,⟨Z532,Z1199,Z2217,(R u57 Z3011 57)⟩,⟨(R u7 Z725 7),Z1428,(R u62 Z2345 62),Z3384⟩,⟨Z877,Z1650,(R Z2511 u33 33),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,Z906,Z1751,Z2590⟩,⟨⟨(R u1 Z395 1),Z4072,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u30 Z1087 30),Z2048,(R (R Z2830 u39 39) u56 56)⟩,⟨Z582,(R u121 Z1270 121),Z2238,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z773,(R u62 (R u30 Z1513 30) 62),Z2388,Z3501⟩⟩,⟨⟨⟨Z161,Z3975,Z161,Z161⟩,(R Z943 u3 3),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2644⟩,⟨⟨Z453,(R (R Z4136 u56 56) u120 120),Z453,Z453⟩,(R Z1126 u94 94),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨(R u93 Z635 93),(R (R Z1340 u74 74) u94 94),(R Z2270 u124 124),Z3253⟩,⟨Z797,(R Z1574 u29 29),Z2435,Z3610⟩⟩,⟨⟨⟨Z284,Z4000,Z284,Z284⟩,Z973,Z1858,Z2683⟩,⟨⟨Z509,(R (R Z4164 u56 56) u120 120),Z509,Z509⟩,(R u71 Z1167 71),(R Z2168 u74 74),(R u121 Z2943 121)⟩,⟨(R (R Z701 u74 74) u94 94),Z1387,Z2325,Z3323⟩,⟨(R u65 Z845 65),Z1597,Z2475,Z3666⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4028,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1019,(R u37 Z1913 37),Z2753⟩,⟨(R Z541 u67 67),Z1210,Z2221,(R u57 Z3015 57)⟩,⟨(R u71 Z739 71),Z1437,Z2356,Z3390⟩,⟨Z882,(R Z1655 u94 94),(R u121 Z2525 121),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,Z891,Z1723,Z2547⟩,⟨⟨(R u7 Z343 7),Z4038,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1050,(R u101 Z1937 101),(R Z2776 u56 56)⟩,⟨Z555,Z1225,Z2227,(R u121 Z3040 121)⟩,⟨(R u71 Z749 71),(R u93 Z1485 93),Z2370,Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3959,(R u65 Z67 65),(R u65 Z67 65)⟩,Z913,Z1756,Z2600⟩,⟨⟨(R Z410 u137 137),Z4105,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1103,Z2064,(R (R Z2855 u103 103) u120 120)⟩,⟨(R Z595 u74 74),(R u121 (R u93 Z1279 93) 121),(R u60 Z2243 60),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z778,(R u62 (R u30 Z1519 30) 62),Z2401,Z3545⟩⟩,⟨⟨⟨Z179,Z3982,Z179,Z179⟩,Z952,Z1822,Z2650⟩,⟨⟨Z459,(R (R Z4143 u56 56) u120 120),Z459,Z459⟩,(R u7 Z1137 7),Z2126,(R u121 Z2932 121)⟩,⟨(R u30 Z655 30),Z1358,(R u37 Z2278 37),Z3262⟩,⟨Z802,(R u93 Z1583 93),Z2450,Z3635⟩⟩,⟨⟨⟨Z293,Z4010,Z293,Z293⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1891 101),Z2700⟩,⟨Z520,(R u71 Z1175 71),(R Z2191 u171 171),(R u121 Z2982 121)⟩,⟨(R u7 Z710 7),Z1392,(R u62 Z2335 62),Z3351⟩,⟨Z864,(R u30 Z1609 30),Z2487,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3939,(R u65 Z22 65),(R u65 Z22 65)⟩,Z897,Z1728,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z363 71),Z4044,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1056,(R u101 Z1941 101),(R (R Z2801 u120 120) u126 126)⟩,⟨(R (R Z571 u28 28) u140 140),(R u57 Z1239 57),(R u60 Z2231 60),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z759,(R (R u93 Z1494 93) u94 94),(R Z2379 u126 126),Z3443⟩⟩,⟨⟨⟨Z141,Z3963,Z141,Z141⟩,Z922,(R Z1763 u97 97),(R Z2616 u179 179)⟩,⟨⟨Z441,Z4109,Z441,Z441⟩,Z1109,(R u57 Z2076 57),(R u57 Z2920 57)⟩,⟨Z599,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2254,Z3231⟩,⟨Z787,Z1558,Z2411,Z3599⟩⟩,⟨⟨⟨Z185,Z3991,Z185,Z185⟩,(R Z964 u67 67),(R Z1842 u164 164),Z2657⟩,⟨⟨Z465,(R (R Z4149 u56 56) u120 120),Z465,Z465⟩,(R u7 Z1146 7),(R (R Z2141 u58 58) u170 170),(R u121 Z2936 121)⟩,⟨(R u30 Z671 30),(R (R Z1365 u28 28) u155 155),(R u101 Z2307 101),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨Z811,Z1588,(R (R Z2461 u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4016,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R (R Z996 u28 28) u148 148),Z1905,(R Z2722 u181 181)⟩,⟨Z526,Z1187,Z2198,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 Z720 7),Z1423,Z2342,Z3372⟩,⟨Z873,Z1638,(R u57 Z2497 57),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3943,(R u1 Z37 1),(R u1 Z37 1)⟩,Z903,(R Z1735 u33 33),Z2579⟩,⟨⟨Z386,Z4067,Z386,Z386⟩,(R u93 Z1067 93),Z2026,Z2817⟩,⟨Z579,(R u57 Z1251 57),(R u60 Z2235 60),(R u121 Z3142 121)⟩,⟨Z768,(R (R u93 Z1498 93) u94 94),Z2383,Z3488⟩⟩,⟨⟨⟨Z158,Z3972,Z158,Z158⟩,Z935,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2641⟩,⟨⟨Z450,Z4133,Z450,Z450⟩,Z1121,(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨Z629,(R (R Z1337 u74 74) u94 94),Z2262,(R (R Z3235 u64 64) u191 191)⟩,⟨Z794,Z1563,(R Z2430 u103 103),Z3604⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z3995 u56 56) u120 120),(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z969 u67 67),Z1852,(R u60 Z2667 60)⟩,⟨⟨Z499,Z4157,Z499,Z499⟩,(R u71 Z1161 71),(R Z2165 u74 74),(R u121 Z2940 121)⟩,⟨Z687,Z1374,(R u101 Z2317 101),Z3319⟩,⟨(R Z833 u145 145),(R u93 Z1592 93),Z2468,Z3661⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4025,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1005,(R u37 Z1910 37),(R u101 Z2742 101)⟩,⟨Z535,(R Z1205 u56 56),Z2218,(R u57 Z3012 57)⟩,⟨(R Z728 u143 143),Z1431,(R u62 Z2346 62),Z3385⟩,⟨Z878,Z1651,(R u121 Z2516 121),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,Z907,Z1752,Z2591⟩,⟨⟨(R u1 Z396 1),Z4073,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u30 Z1090 30),Z2052,Z2843⟩,⟨Z591,(R u121 Z1271 121),(R u60 Z2239 60),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z774,(R u30 Z1514 30),Z2389,Z3505⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z3976 u56 56) u120 120),(R Z162 u3 3),(R Z162 u3 3)⟩,Z945,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2645⟩,⟨⟨Z454,Z4139,Z454,Z454⟩,(R Z1127 u94 94),(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨(R u93 Z637 93),Z1341,(R Z2272 u124 124),Z3258⟩,⟨Z798,(R Z1577 u29 29),Z2436,Z3611⟩⟩,⟨⟨⟨Z285,Z4002,Z285,Z285⟩,Z976,Z1861,Z2689⟩,⟨Z512,(R u71 Z1169 71),(R Z2169 u74 74),(R u121 Z2944 121)⟩,⟨(R Z702 u94 94),Z1388,Z2329,Z3324⟩,⟨(R u65 Z847 65),Z1598,Z2483,Z3668⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4029,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1020,(R Z1931 u166 166),(R u62 Z2758 62)⟩,⟨(R Z545 u67 67),Z1213,Z2222,(R u121 Z3036 121)⟩,⟨(R u71 Z742 71),(R Z1442 u124 124),Z2359,Z3412⟩,⟨Z884,(R Z1656 u94 94),(R u121 Z2529 121),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,Z892,Z1724,Z2554⟩,⟨⟨(R u7 Z344 7),Z4041,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u93 Z1051 93),(R u101 Z1938 101),Z2786⟩,⟨Z557,(R Z1231 u120 120),Z2228,(R u121 Z3041 121)⟩,⟨(R u71 Z751 71),(R u93 Z1487 93),Z2373,Z3425⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3960,(R u65 Z68 65),(R u65 Z68 65)⟩,Z914,Z1758,Z2606⟩,⟨⟨(R u65 Z424 65),Z4106,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1105,(R u57 Z2067 57),(R (R Z2856 u103 103) u120 120)⟩,⟨(R Z596 u74 74),(R u121 (R u93 Z1280 93) 121),Z2250,Z3211⟩,⟨Z779,(R u62 (R u30 Z1520 30) 62),(R Z2404 u39 39),Z3546⟩⟩,⟨⟨⟨Z181,Z3984,Z181,Z181⟩,Z954,Z1825,Z2651⟩,⟨⟨Z460,Z4146,Z460,Z460⟩,(R u7 Z1139 7),Z2135,(R u121 Z2933 121)⟩,⟨(R u30 Z658 30),(R (R Z1362 u28 28) u155 155),(R u37 Z2291 37),Z3263⟩,⟨Z803,Z1584,(R (R Z2456 u64 64) u176 176),Z3637⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4011,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1892 101),(R u37 Z2703 37)⟩,⟨Z522,Z1177,(R Z2193 u171 171),Z2999⟩,⟨(R u7 Z713 7),Z1393,(R u62 Z2339 62),Z3352⟩,⟨Z865,Z1614,Z2488,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,Z899,Z1729,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z365 71),Z4045,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u93 Z1058 93),Z1957,(R (R Z2803 u120 120) u126 126)⟩,⟨(R (R Z572 u28 28) u140 140),(R u57 Z1244 57),Z2232,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z762,(R (R u93 Z1495 93) u94 94),(R Z2380 u126 126),Z3469⟩⟩,⟨⟨⟨Z155,Z3965,Z155,Z155⟩,Z924,Z1765,(R Z2618 u179 179)⟩,⟨⟨Z443,(R (R Z4110 u56 56) u120 120),Z443,Z443⟩,Z1112,(R u57 Z2080 57),(R u57 Z2921 57)⟩,⟨(R (R Z625 u5 5) u29 29),Z1329,Z2256,(R (R Z3232 u64 64) u191 191)⟩,⟨Z788,Z1559,Z2414,Z3601⟩⟩,⟨⟨⟨Z186,Z3992,Z186,Z186⟩,(R Z966 u67 67),(R Z1843 u164 164),(R u60 Z2661 60)⟩,⟨⟨Z493,Z4152,Z493,Z493⟩,(R u7 Z1148 7),(R (R Z2143 u58 58) u170 170),(R u121 Z2937 121)⟩,⟨(R Z674 u142 142),(R (R Z1366 u28 28) u155 155),(R u101 Z2310 101),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨(R u1 Z814 1),Z1589,Z2462,Z3645⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4017,(R u71 Z320 71),(R u71 Z320 71)⟩,Z997,(R u37 Z1906 37),(R u101 Z2729 101)⟩,⟨Z529,Z1193,Z2201,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 Z722 7),Z1425,(R u62 Z2343 62),Z3373⟩,⟨Z875,Z1639,(R u57 Z2499 57),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3945,(R u1 Z38 1),(R u1 Z38 1)⟩,Z904,Z1749,Z2588⟩,⟨⟨Z387,Z4070,Z387,Z387⟩,(R Z1072 u69 69),Z2029,Z2824⟩,⟨Z580,(R u121 Z1265 121),Z2236,(R u121 Z3143 121)⟩,⟨Z769,(R u30 Z1511 30),Z2385,Z3495⟩⟩,⟨⟨⟨Z159,Z3973,Z159,Z159⟩,(R Z938 u3 3),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2642⟩,⟨⟨Z451,Z4134,Z451,Z451⟩,(R Z1123 u94 94),(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨(R u93 Z631 93),(R Z1338 u74 74),Z2264,(R (R Z3236 u64 64) u191 191)⟩,⟨Z795,Z1571,(R Z2432 u103 103),Z3606⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3998,(R Z270 u5 5),(R Z270 u5 5)⟩,Z970,Z1853,Z2676⟩,⟨⟨Z500,(R (R Z4158 u56 56) u120 120),Z500,Z500⟩,(R u71 Z1163 71),(R Z2166 u74 74),(R u121 Z2941 121)⟩,⟨(R (R Z699 u74 74) u94 94),Z1384,(R u101 Z2320 101),Z3321⟩,⟨(R u65 Z840 65),(R u93 Z1594 93),Z2469,Z3663⟩⟩,⟨⟨⟨Z334,Z4026,Z334,Z334⟩,Z1008,(R u37 Z1911 37),(R u101 Z2746 101)⟩,⟨Z538,(R Z1206 u56 56),Z2219,(R u57 Z3013 57)⟩,⟨(R u71 Z733 71),Z1432,(R u62 Z2348 62),Z3386⟩,⟨Z879,(R Z1653 u94 94),(R u121 Z2519 121),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,Z908,Z1753,Z2592⟩,⟨⟨(R u1 Z398 1),Z4074,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u30 Z1091 30),Z2055,Z2847⟩,⟨Z592,(R u121 (R u93 Z1274 93) 121),(R u60 Z2240 60),(R u62 Z3166 62)⟩,⟨Z775,(R u62 (R u30 Z1515 30) 62),Z2392,Z3506⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3979,(R Z163 u3 3),(R Z163 u3 3)⟩,Z947,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2646⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,(R Z1128 u94 94),(R u121 Z2109 121),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u93 Z644 93),Z1352,(R Z2273 u124 124),Z3259⟩,⟨Z799,(R u93 Z1580 93),Z2437,Z3613⟩⟩,⟨⟨⟨Z287,Z4005,Z287,Z287⟩,Z977,Z1866,(R (R Z2694 u120 120) u124 124)⟩,⟨(R Z514 u3 3),(R u71 Z1171 71),Z2170,(R u121 Z2945 121)⟩,⟨(R (R Z703 u74 74) u94 94),Z1389,Z2330,Z3325⟩,⟨(R u65 Z849 65),Z1604,Z2484,Z3670⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z4030 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1021,(R u101 Z1933 101),Z2760⟩,⟨Z546,Z1219,Z2223,(R u121 Z3037 121)⟩,⟨(R u71 Z745 71),(R Z1444 u124 124),Z2362,Z3413⟩,⟨Z885,Z1657,(R u121 Z2532 121),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3866,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z894,Z1726,Z2560⟩,⟨⟨(R Z360 u136 136),Z4042,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1053,(R u101 Z1939 101),Z2798⟩,⟨(R (R Z569 u28 28) u140 140),(R Z1233 u120 120),(R u60 Z2229 60),Z3105⟩,⟨Z754,(R u93 Z1490 93),(R Z2376 u126 126),Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3961,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,(R Z1760 u97 97),Z2613⟩,⟨⟨(R u65 Z431 65),Z4107,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1106,(R u57 Z2070 57),(R (R Z2857 u103 103) u120 120)⟩,⟨Z597,Z1288,Z2251,Z3225⟩,⟨Z782,(R u30 (R Z1521 u29 29) 30),(R Z2406 u39 39),Z3550⟩⟩,⟨⟨⟨Z182,Z3987,Z182,Z182⟩,Z958,Z1831,(R u60 Z2655 60)⟩,⟨⟨Z461,Z4147,Z461,Z461⟩,(R u7 Z1143 7),(R (R Z2138 u58 58) u170 170),(R u121 Z2934 121)⟩,⟨(R u30 Z664 30),(R (R Z1363 u28 28) u155 155),(R Z2299 u173 173),Z3300⟩,⟨Z804,Z1585,(R (R Z2458 u64 64) u176 176),Z3641⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4012,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1901 101),(R u37 Z2712 37)⟩,⟨Z523,Z1182,(R Z2194 u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z714 7),Z1421,Z2340,Z3353⟩,⟨Z866,(R u30 Z1620 30),(R u57 Z2490 57),Z3701⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3941,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z901,Z1732,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z366 71),(R (R Z4046 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u93 Z1060 93),Z2011,(R (R Z2805 u120 120) u126 126)⟩,⟨Z577,(R u57 Z1245 57),(R u60 Z2233 60),(R u57 Z3116 57)⟩,⟨Z764,(R (R u93 Z1496 93) u94 94),(R Z2381 u126 126),Z3471⟩⟩,⟨⟨⟨Z156,Z3968,Z156,Z156⟩,Z926,Z1773,(R Z2619 u179 179)⟩,⟨⟨Z444,Z4113,Z444,Z444⟩,Z1114,(R u57 Z2083 57),(R u57 Z2922 57)⟩,⟨Z626,(R (R Z1335 u74 74) u94 94),Z2258,(R (R Z3233 u64 64) u191 191)⟩,⟨Z790,Z1560,Z2418,Z3602⟩⟩,⟨⟨⟨Z187,Z3993,Z187,Z187⟩,(R Z967 u67 67),(R Z1844 u164 164),(R u60 Z2662 60)⟩,⟨⟨Z496,Z4153,Z496,Z496⟩,(R u7 Z1149 7),Z2154,(R u121 Z2938 121)⟩,⟨Z680,Z1372,(R u101 Z2311 101),Z3317⟩,⟨(R u1 Z827 1),(R u93 Z1590 93),Z2464,Z3647⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4019,(R u71 Z321 71),(R u71 Z321 71)⟩,Z999,(R u37 Z1907 37),(R u101 Z2734 101)⟩,⟨Z531,Z1194,Z2203,(R u57 Z3010 57)⟩,⟨(R u7 Z723 7),Z1426,Z2344,Z3382⟩,⟨Z876,Z1641,(R u57 Z2503 57),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3948,(R u1 Z39 1),(R u1 Z39 1)⟩,Z905,Z1750,Z2589⟩,⟨⟨(R u1 Z389 1),Z4071,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1076,(R (R Z2034 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩,⟨Z581,(R u121 (R u93 Z1268 93) 121),(R u60 Z2237 60),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z771,(R u30 Z1512 30),Z2386,Z3496⟩⟩,⟨⟨⟨Z160,Z3974,Z160,Z160⟩,(R Z940 u3 3),Z1799,Z2643⟩,⟨⟨Z452,Z4135,Z452,Z452⟩,(R Z1124 u94 94),(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨Z632,(R (R Z1339 u74 74) u94 94),Z2267,Z3246⟩,⟨Z796,Z1572,(R Z2434 u103 103),Z3608⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3999,(R Z272 u5 5),(R Z272 u5 5)⟩,Z971,Z1857,Z2677⟩,⟨⟨Z503,Z4161,Z503,Z503⟩,(R u71 Z1165 71),(R Z2167 u74 74),(R u121 Z2942 121)⟩,⟨(R Z700 u74 74),Z1386,(R u101 Z2322 101),Z3322⟩,⟨(R u65 Z843 65),(R u93 Z1595 93),Z2473,Z3665⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4027,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1017,(R u37 Z1912 37),Z2748⟩,⟨(R Z540 u67 67),Z1209,Z2220,(R u57 Z3014 57)⟩,⟨(R u71 Z736 71),Z1434,Z2351,Z3388⟩,⟨Z880,(R Z1654 u94 94),(R u121 Z2523 121),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,Z909,Z1754,Z2593⟩,⟨⟨(R u1 Z401 1),(R (R Z4075 u56 56) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u30 Z1094 30),(R (R Z2058 u103 103) u120 120),Z2850⟩,⟨(R Z593 u74 74),(R u121 Z1276 121),Z2241,(R u62 (R u30 Z3167 30) 62)⟩,⟨Z776,(R u62 (R u30 Z1516 30) 62),Z2394,Z3519⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3980,(R Z164 u3 3),(R Z164 u3 3)⟩,Z948,Z1818,Z2647⟩,⟨⟨Z456,Z4141,Z456,Z456⟩,Z1129,Z2117,(R u121 Z2930 121)⟩,⟨(R Z647 u69 69),Z1353,(R Z2274 u124 124),Z3260⟩,⟨Z800,(R u93 Z1581 93),Z2439,Z3632⟩⟩,⟨⟨⟨Z290,Z4008,Z290,Z290⟩,Z980,Z1870,(R (R Z2698 u120 120) u124 124)⟩,⟨(R Z515 u3 3),(R u71 Z1172 71),Z2185,(R u121 Z2980 121)⟩,⟨(R (R Z704 u74 74) u94 94),Z1390,(R u62 Z2332 62),Z3327⟩,⟨(R u65 Z851 65),Z1606,Z2485,Z3689⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4033,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1023,(R u101 Z1934 101),(R u62 Z2770 62)⟩,⟨Z547,Z1220,Z2224,(R u121 Z3038 121)⟩,⟨(R u71 Z746 71),(R Z1445 u124 124),Z2366,Z3415⟩,⟨Z887,(R Z1658 u94 94),Z2541,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
