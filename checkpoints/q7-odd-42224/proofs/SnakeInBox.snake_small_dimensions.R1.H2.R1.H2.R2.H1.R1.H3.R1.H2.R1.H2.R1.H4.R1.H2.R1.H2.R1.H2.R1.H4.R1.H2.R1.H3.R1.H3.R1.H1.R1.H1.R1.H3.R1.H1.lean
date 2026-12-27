import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2483619 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3424627) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894341157) (lf 106115557105825) (lf 130307766132901)) (node (node (lf 647215) (lf 13892812828) (lf 647215) (lf 647215)) (lf 8560118009301034107016) (lf 745551) (lf 7315742765)) (node (node (lf 7822122132367603810436) (lf 126456051843126) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282388643) (lf 121510330785989) (lf 8255266875)) (node (node (lf 85837127663781805736230924) (lf 117661971955796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 94905178124558541550665770) (lf 123709890977949) (lf 3359031))) (node (node (node (lf 4630814725) (lf 1572871) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 46734412161093) (lf 131407277777063)) (node (node (lf 14026940557) (lf 13892911144) (lf 14026940557) (lf 14026940557)) (lf 90673421238059478307651620) (lf 14027432077) (lf 7449927727)) (node (node (lf 118209782145171) (lf 1597632) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163571364) (lf 103367511405016791359471638) (lf 3187075)) (node (node (lf 12819112095) (lf 16913301604) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 123710025195735) (lf 3424585))) (node (node (node (lf 1237127) (lf 2064391) (lf 1237127) (lf 1237127)) (lf 100616656707747) (lf 8412634141899923931268) (lf 7047274569)) (node (node (lf 14161207443) (lf 116559775957036) (lf 14161207443) (lf 14161207443)) (lf 12819243183) (lf 5436448841) (lf 974947)) (node (node (lf 119307280507029) (lf 14362894422) (lf 119307280507029) (lf 119307280507029)) (lf 105015642742935) (lf 48934106505241) (lf 3162383)) (node (lf 123705863954585) (lf 7084401006900703232156) (lf 123710025113761) (lf 3408215))) (node (node (node (lf 110512261243017) (lf 117657945423896) (lf 110512261243017) (lf 110512261243017)) (lf 89464347826477860678582280) (lf 110514274869385) (lf 128108608659625)) (node (node (lf 99516071190675) (lf 117659824472116) (lf 99516071190675) (lf 99516071190675)) (lf 97318390276241) (lf 14295916691) (lf 135255098540210)) (node (node (lf 32437673631771) (lf 16913072200) (lf 32437673631771) (lf 32437673631771)) (lf 31339638497305) (lf 977398781112287384) (lf 3162407)) (node (lf 11208532131) (lf 105015911309487) (lf 15504023779) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 125905424130211) (lf 869299194305052832) (lf 1062977070778040484)) (node (node (lf 1433745) (lf 125354795368476) (lf 1433745) (lf 1433745)) (lf 58827831877675) (lf 1794253) (lf 59930162339885)) (node (node (lf 47830433718291) (lf 13087752250) (lf 47830433718291) (lf 47830433718291)) (lf 6863008549520194945170) (lf 121510599237781) (lf 16980476092)) (node (node (lf 6936696433977169445004) (lf 16913170516) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105016045559963) (lf 139103322218709) (lf 3506487))) (node (node (node (lf 10000375941) (lf 1105999) (lf 10000375941) (lf 10000375941)) (lf 8412490009117514285188) (lf 55531042021381) (lf 9076870068535266394310)) (node (node (lf 11879587985) (lf 125355600674856) (lf 11879587985) (lf 11879587985)) (lf 130304812916909) (lf 15906611405) (lf 140203773452463)) (node (node (lf 7896026205551489900678) (lf 14228652116) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 846777897163456660) (lf 122609976533143) (lf 3326211)) (node (node (lf 14966579355) (lf 2081020) (lf 14966579355) (lf 14966579355)) (lf 139100906021037) (lf 140202833862815) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 85772107743256) (lf 40134926082057) (lf 40134926082057)) (lf 127005875314855) (lf 98530627489893313900199942) (lf 57731273269289)) (node (node (lf 1220629) (lf 126455380754476) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 123709085556881) (lf 1007699)) (node (node (lf 88520954912905) (lf 15435874371) (lf 88520954912905) (lf 88520954912905)) (lf 9076653869361651925158) (lf 5973385241) (lf 3293455)) (node (lf 123705863938201) (lf 1564735) (lf 1013431976714764496) (lf 3539287))) (node (node (node (lf 1155085) (lf 16912678936) (lf 1155085) (lf 1155085)) (lf 128104447402149) (lf 128107132035269) (lf 128108541542568)) (node (node (lf 117110136283283) (lf 16912908340) (lf 117110136283283) (lf 117110136283283)) (lf 1466419) (lf 8043744303020015894674) (lf 974903)) (node (node (lf 102815008792731) (lf 14362001487) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719541) (lf 14967087323) (lf 3424553)) (node (lf 11476983971) (lf 140200551833775) (lf 15504007331) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 10469212167) (lf 1597587) (lf 1597587)) (lf 99517413531813) (lf 581699) (lf 1892455)) (node (node (lf 927837191354318982) (lf 94569274638376) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082649251) (lf 1925339) (lf 139104127590605)) (node (node (lf 47832447049751) (lf 116560715481146) (lf 47832447049751) (lf 47832447049751)) (lf 11363446580124630417428) (lf 990910679573217428) (lf 140204310388927)) (node (node (lf 8117414157133615890572) (lf 126458199326806) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 855786745484361882) (lf 139103322218653) (lf 3350935))) (node (node (node (lf 13221666949) (lf 14362001415) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 112713432342661) (lf 9076870068535266164902)) (node (node (lf 1204243) (lf 98967589650476) (lf 1204243) (lf 1204243)) (lf 8707655931444491223180) (lf 647239) (lf 7449976913)) (node (node (lf 31337759301641) (lf 15436611686) (lf 31337759301641) (lf 31337759301641)) (lf 93696104730989123407855654) (lf 9076770979996205891734) (lf 3514795)) (node (lf 8191210140627843104918) (lf 139101174472885) (lf 8265145767599913156766) (lf 3244369))) (node (node (node (lf 84122371432581) (lf 100065759117336) (lf 84122371432581) (lf 84122371432581)) (lf 8486285992611741450374) (lf 8486430125394151096454) (lf 7047258185)) (node (node (lf 29139004497941) (lf 102266661453876) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 1008921229322190992) (lf 679987)) (node (node (lf 119309428007061) (lf 2080835) (lf 119309428007061) (lf 119309428007061)) (lf 9076653868811560468630) (lf 119311441764505) (lf 3375385)) (node (lf 106113677861009) (lf 106115691405487) (lf 1013431976446263456) (lf 3342687))) (node (node (node (lf 9887797112474236461060) (lf 98966515908636) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 128104984289445) (lf 119311039013001) (lf 109412288176133265261609002)) (node (node (lf 99516071190661) (lf 13087719478) (lf 99516071190661) (lf 99516071190661)) (lf 3557187603) (lf 12544200349672429731908) (lf 17114783975)) (node (node (lf 981871590655615122) (lf 15301640271) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719513) (lf 14967070875) (lf 3457325)) (node (lf 1351717) (lf 9371806279240076607646) (lf 13134568226422340206660) (lf 3375473)))) (node (node (node (node (lf 1409359877) (lf 12080021511) (lf 1409359877) (lf 1409359877)) (lf 125906229469349) (lf 1630403) (lf 108203214755541699262988326)) (node (node (lf 3288473609) (lf 12886278184) (lf 3288473609) (lf 3288473609)) (lf 1053944579064430763) (lf 100344827939109294114897932) (lf 1067481769849749676)) (node (node (lf 100615985504407) (lf 126456320278586) (lf 100615985504407) (lf 100615985504407)) (lf 103915996995733) (lf 1761367) (lf 140204243271870)) (node (node (lf 4228112407) (lf 15436873830) (lf 4228112407) (lf 4228112407)) (lf 33539064438813) (lf 8265136760400524181660) (lf 3227975))) (node (node (node (lf 188423) (lf 15301640199) (lf 188423) (lf 188423)) (lf 56628540137507) (lf 125908377247941) (lf 7047274597)) (node (node (lf 12013707411) (lf 13087637548) (lf 12013707411) (lf 12013707411)) (lf 4228259887) (lf 1695943) (lf 893033)) (node (node (lf 84628054252200188107194376) (lf 1597519) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104730988573316399126) (lf 48934106603593) (lf 3211529)) (node (lf 1297054836638023696) (lf 103915996946589) (lf 123710025212113) (lf 3473749))) (node (node (node (lf 110512261111941) (lf 109961363914776) (lf 110512261111941) (lf 110512261111941)) (lf 22542605918217) (lf 99135754527523827993837576) (lf 860201)) (node (node (lf 46731190509573) (lf 109963242962996) (lf 46731190509573) (lf 46731190509573)) (lf 97318524526761) (lf 5704933395) (lf 2023603)) (node (node (lf 7969822190145161576596) (lf 117661166649416) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825655861) (lf 123709622493385) (lf 3522841)) (node (lf 7084274890716363292816) (lf 106115691372703) (lf 7181475939) (lf 3424613))) (node (node (node (lf 918828891648401540) (lf 10469531676) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118009301034123428) (lf 8560262138234951729288) (lf 16040943843)) (node (node (lf 117108525670533) (lf 116560447045686) (lf 117108525670533) (lf 117108525670533)) (lf 12550840499) (lf 12544200349672429617172) (lf 16577781943)) (node (node (lf 1286173) (lf 2064463) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 51133398294557) (lf 3424565)) (node (lf 55528357437477) (lf 106115691389105) (lf 130307766132963) (lf 3482023))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 55528357404677) (lf 7121298999747529801888) (lf 128108474179749)) (node (node (lf 9961593105864873607174) (lf 116558702215196) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1400875) (lf 876623) (lf 59930565189677)) (node (node (lf 7822230220957683957892) (lf 16912924726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282388627) (lf 121510330785941) (lf 8255135803)) (node (node (lf 103914654638235) (lf 15034122324) (lf 103914654638235) (lf 103914654638235)) (lf 94905178124558541550665754) (lf 139103053766869) (lf 3408183))) (node (node (node (lf 10000343173) (lf 1572999) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 55531042054213) (lf 128108608413863)) (node (node (lf 10805715081) (lf 116559507521576) (lf 10805715081) (lf 10805715081)) (lf 90673421238057828838834188) (lf 14832738501) (lf 140203773485287)) (node (node (lf 118209782210711) (lf 13423345736) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571348) (lf 103367511432038939215052822) (lf 3195139)) (node (node (lf 14966595743) (lf 17047519332) (lf 14966595743) (lf 14966595743)) (lf 139101174472891) (lf 140202833862875) (lf 3457353))) (node (node (node (lf 1368199) (lf 2064519) (lf 1368199) (lf 1368199)) (lf 127004935774371) (lf 8412670172895966150788) (lf 7047274537)) (node (node (lf 12013756563) (lf 117659287601196) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 12396576851988690042896) (lf 974931)) (node (node (lf 88520954929289) (lf 1835203) (lf 88520954929289) (lf 88520954929289)) (lf 135802505322663) (lf 5973401625) (lf 3211535)) (node (lf 123708011454623) (lf 9298023808194401632412) (lf 123709890961617) (lf 3424599))) (node (node (node (lf 6198790635083801870468) (lf 15033630744) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 89464347826477860678565896) (lf 119311039013063) (lf 128108608430249)) (node (node (lf 117108257235091) (lf 15033860148) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 14698602707) (lf 2023543)) (node (node (lf 32437539397651) (lf 17047289928) (lf 32437539397651) (lf 32437539397651)) (lf 3825639465) (lf 1794139) (lf 3309863)) (node (lf 11476967587) (lf 140200551866551) (lf 15772459235) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (lf 99517413499043) (lf 869299194036617376) (lf 1044961022799544484)) (node (node (lf 1302663) (lf 126454307012636) (lf 1302663) (lf 1302663)) (lf 102815948431523) (lf 1925325) (lf 139104127639781)) (node (node (lf 30238650343447) (lf 109963645616186) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 119311307415701) (lf 16980345020)) (node (node (lf 8117288054694580748428) (lf 17047388244) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 855787295844221098) (lf 123709890928797) (lf 3522871))) (node (node (node (lf 11074117765) (lf 1695879) (lf 11074117765) (lf 11074117765)) (lf 8412526037914533249156) (lf 97926681079912863791333380) (lf 9076870068535266394278)) (node (node (lf 14027071633) (lf 126455112319016) (lf 14027071633) (lf 14027071633)) (lf 130304812884133) (lf 14832738445) (lf 1076488969238724782)) (node (node (lf 7896026205551422750854) (lf 14362869846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 9076798002144061571270) (lf 3350935)) (node (lf 12819095703) (lf 139100906021021) (lf 140202699612375) (lf 3244363))) (node (node (node (lf 79790579942186610048679940) (lf 92369177608216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875298467) (lf 98531217785703672605851654) (lf 860261)) (node (node (lf 15944596496403) (lf 16912842796) (lf 15944596496403) (lf 15944596496403)) (lf 12819226791) (lf 123709085524113) (lf 1007667)) (node (node (lf 101715631349909) (lf 15436636262) (lf 101715631349909) (lf 101715631349909)) (lf 9076653869361651925142) (lf 5973286937) (lf 3326223)) (node (lf 106113677893777) (lf 34638576148527) (lf 8302034753247350751392) (lf 3473755))) (node (node (node (lf 24740957921293) (lf 17046896664) (lf 24740957921293) (lf 24740957921293)) (lf 97318121824393) (lf 114912455598217) (lf 128108541313192)) (node (node (lf 86321931657349) (lf 17047126068) (lf 86321931657349) (lf 86321931657349)) (lf 3691421747) (lf 1744981) (lf 7986798679)) (node (node (lf 120407194837147) (lf 14362992726) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974313) (lf 14832853203) (lf 3457321)) (node (lf 12013854883) (lf 140200551833759) (lf 15772442787) (lf 3539303)))) (node (node (node (node (lf 1597603) (lf 10470088732) (lf 1597603) (lf 1597603)) (lf 95119098552453) (lf 680003) (lf 57731273252903)) (node (node (lf 1187857) (lf 98967321215016) (lf 1187857) (lf 1187857)) (lf 129204361715875) (lf 1053962173398220994) (lf 139104127590573)) (node (node (lf 87421443301523) (lf 117660227125306) (lf 87421443301523) (lf 87421443301523)) (lf 11363464594523139899412) (lf 972894631594852500) (lf 140204310257855)) (node (node (lf 1302559) (lf 16913186902) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 139103053717709) (lf 3547567))) (node (node (node (lf 13221798021) (lf 14362402902) (lf 13221798021) (lf 13221798021)) (lf 30239321546787) (lf 125908377215173) (lf 9076870067985174806694)) (node (node (lf 82814444134824463330082835) (lf 100067101294636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488486540) (lf 778319) (lf 7449976881)) (node (node (lf 48929945346057) (lf 2064576) (lf 48929945346057) (lf 48929945346057)) (lf 93696104730989123407855638) (lf 9076798002144061472918) (lf 3547567)) (node (lf 1318945) (lf 106115557073053) (lf 9371954918371161129118) (lf 3375445))) (node (node (node (lf 92918464454789) (lf 102264782405656) (lf 92918464454789) (lf 92918464454789)) (lf 8486322024707362447494) (lf 8486466157489704943750) (lf 7047258153)) (node (node (lf 46731190542357) (lf 12886376500) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 1728595) (lf 13651140118577370775602)) (node (node (lf 119309428007049) (lf 2080963) (lf 119309428007049) (lf 119309428007049)) (lf 1515577) (lf 123709622509769) (lf 3408153)) (node (lf 123705863905425) (lf 106115691405471) (lf 1013430876934635680) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 128104447385737) (lf 8560262142083443769540) (lf 16040960235)) (node (node (lf 117108257235077) (lf 109963377180726) (lf 117108257235077) (lf 117108257235077)) (lf 3959873587) (lf 12544200349672429731860) (lf 17114783959)) (node (node (lf 981886983952629915) (lf 15302516836) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107875993) (lf 14698569883) (lf 3522861)) (node (lf 29139809902627) (lf 106115691421881) (lf 13134568226422340206628) (lf 3408241)))) (node (node (node (node (lf 2483101701) (lf 12080701492) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 1728707) (lf 108203214782563847118569510)) (node (node (lf 9731940489) (lf 13087604776) (lf 9731940489) (lf 9731940489)) (lf 1053944579064422562) (lf 14027432133) (lf 1135037413930401964)) (node (node (lf 118208171548823) (lf 16912957498) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447589) (lf 48934106488855) (lf 140204243140798)) (node (node (lf 6375596055) (lf 2064608) (lf 6375596055) (lf 6375596055)) (lf 33538661785629) (lf 9298154428528259072156) (lf 3342663))) (node (node (node (lf 319495) (lf 15301927012) (lf 319495) (lf 319495)) (lf 56628540203047) (lf 117111747289221) (lf 57731273498697)) (node (node (lf 14161191059) (lf 109962706092076) (lf 14161191059) (lf 14161191059)) (lf 4228243495) (lf 1827023) (lf 892977)) (node (node (lf 88520954929301) (lf 1695939) (lf 88520954929301) (lf 88520954929301)) (lf 105015777091751) (lf 5973401685) (lf 3227913)) (node (lf 106113677910173) (lf 139100905971885) (lf 123710025212065) (lf 3490133))) (node (node (node (lf 92919001391241) (lf 10201194520) (lf 92919001391241) (lf 92919001391241)) (lf 89462576903014139050622984) (lf 99135754527527676485877768) (lf 7047028777)) (node (node (lf 46732801187861) (lf 12080242740) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783085) (lf 5839151123) (lf 1859795)) (node (node (lf 7969822186296669536392) (lf 15034024008) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772715033) (lf 123709622493337) (lf 3490077)) (node (lf 8264866511433774596240) (lf 140200686117047) (lf 6778806307) (lf 3457381))) (node (node (node (lf 918828892453707908) (lf 13087506460) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 16040943787)) (node (node (lf 117110136348821) (lf 117659958689846) (lf 117110136348821) (lf 117110136348821)) (lf 12148170915) (lf 121510599237843) (lf 16577650871)) (node (node (lf 51129237020685) (lf 2064591) (lf 51129237020685) (lf 51129237020685)) (lf 106115288604825) (lf 51132995575837) (lf 3473717)) (node (lf 29139809902597) (lf 106115691389089) (lf 130307497681093) (lf 3539313))))) (node (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 95119098552483) (lf 869299194305118384) (lf 130307497435301)) (node (node (lf 1187975) (lf 117658213859356) (lf 1187975) (lf 1187975)) (lf 32438747504683) (lf 12175328519692063703106) (lf 7315693613)) (node (node (lf 1237015) (lf 17047142454) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 117112149942421) (lf 139104127525053)) (node (node (lf 103914654638229) (lf 125358553464916) (lf 103914654638229) (lf 103914654638229)) (lf 105016045559987) (lf 139103053766813) (lf 3424567))) (node (node (node (lf 11074084997) (lf 1597575) (lf 11074084997) (lf 11074084997)) (lf 6641602578041397330052) (lf 46734143692805) (lf 131407143526599)) (node (node (lf 11879456905) (lf 117659019165736) (lf 11879456905) (lf 11879456905)) (lf 90673421238059478307602444) (lf 15906480325) (lf 131407411994799)) (node (node (lf 6715326495144419672198) (lf 1572943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 828761849185206420) (lf 103367511432038389123694614) (lf 3227907)) (node (node (lf 10671579287) (lf 16913317990) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 140202833862871) (lf 3490121))) (node (node (node (lf 1630343) (lf 2080775) (lf 1630343) (lf 1630343)) (lf 100617059377319) (lf 1630279) (lf 7047274569)) (node (node (lf 14161240211) (lf 15033794604) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 123709085556937) (lf 974899)) (node (node (lf 119307817394327) (lf 15301640259) (lf 119307817394327) (lf 119307817394327)) (lf 135802505322647) (lf 5973385289) (lf 3244303)) (node (lf 88521223381137) (lf 9298010295745849426076) (lf 123709890961569) (lf 3473751))) (node (node (node (lf 7379382255801213173892) (lf 125354526933016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 97318121824421) (lf 128107132035271) (lf 128108474212521)) (node (node (lf 99516339626131) (lf 125356405981236) (lf 99516339626131) (lf 99516339626131)) (lf 106114751733905) (lf 14430134419) (lf 974951)) (node (node (lf 50031738724379) (lf 14227767375) (lf 50031738724379) (lf 50031738724379)) (lf 3825639449) (lf 6376087635) (lf 3375401)) (node (lf 12013838499) (lf 140200551866543) (lf 15369789603) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 125905692565667) (lf 869298094524989600) (lf 1062975421309026468)) (node (node (lf 1433735) (lf 16912711708) (lf 1433735) (lf 1433735)) (lf 129204227498147) (lf 1794243) (lf 130307900350637)) (node (node (lf 47832447000599) (lf 12482895930) (lf 47832447000599) (lf 47832447000599)) (lf 11363464596172608782372) (lf 121510330671253) (lf 139104060407996)) (node (node (lf 8117414157133615939732) (lf 15034138710) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844221082) (lf 139103322218701) (lf 3359035))) (node (node (node (lf 13221601413) (lf 14227767303) (lf 13221601413) (lf 13221601413)) (lf 8412526040113556504708) (lf 117111747322053) (lf 8781695141208057757862)) (node (node (lf 14027202705) (lf 16912810024) (lf 14027202705) (lf 14027202705)) (lf 6936768500368374268044) (lf 15906480269) (lf 1144045712696787118)) (node (node (lf 1253401) (lf 1835200) (lf 1253401) (lf 1253401)) (lf 31339772698647) (lf 8191327264458147414166) (lf 3449251)) (node (lf 14966579351) (lf 106115557138605) (lf 140202699612319) (lf 3342667))) (node (node (node (lf 79791760533807327459983364) (lf 94568200896536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005875364007) (lf 127008023060679) (lf 7047258185)) (node (node (lf 29139004465171) (lf 17047060524) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 1008921229322191048) (lf 811091)) (node (node (lf 119307817394325) (lf 2064451) (lf 119307817394325) (lf 119307817394325)) (lf 9076626847213796245654) (lf 123709622509781) (lf 3490067)) (node (lf 123705863938193) (lf 34638576148511) (lf 1013431976714764448) (lf 3277151))) (node (node (node (lf 24740957888517) (lf 92369446043676) (lf 24740957888517) (lf 24740957888517)) (lf 128104984289447) (lf 128106595131529) (lf 128108407095464)) (node (node (lf 99516339658901) (lf 102266795671606) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 46734814781461) (lf 7986798647)) (node (node (lf 120409073885339) (lf 1835087) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 14832853147) (lf 3522857)) (node (lf 15235080355) (lf 7084410014100092207262) (lf 8634112179769926238370) (lf 3441003)))) (node (node (node (node (lf 873787397950718084) (lf 11275395112) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692598437) (lf 811075) (lf 108203214782563847118798918)) (node (node (lf 1140957193) (lf 100066832859176) (lf 1140957193) (lf 1140957193)) (lf 837765199746654370) (lf 1679437) (lf 130307497500845)) (node (node (lf 100615582834835) (lf 15033909306) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608667668) (lf 990909030104334484) (lf 140203773386943)) (node (node (lf 2214846487) (lf 17047404630) (lf 2214846487) (lf 2214846487)) (lf 33539064504365) (lf 139103053717661) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 1835015) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239724216359) (lf 117111478853765) (lf 1908841)) (node (node (lf 10134659219) (lf 102266124582956) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488437388) (lf 909391) (lf 909393)) (node (node (lf 84628054252200188107210772) (lf 2080960) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93696104703966975552176150) (lf 9076798001593970114710) (lf 3383707)) (node (lf 18144022470681) (lf 139101174472877) (lf 9371950412022486253726) (lf 3391829))) (node (node (node (lf 92919001325701) (lf 12886147096) (lf 92919001325701) (lf 92919001325701)) (lf 8486322024707295297670) (lf 1646665) (lf 57731139051561)) (node (node (lf 46732801155093) (lf 12080144436) (lf 46732801155093) (lf 46732801155093)) (lf 26941055115281) (lf 5839167571) (lf 2023651)) (node (node (lf 6789122479188201341064) (lf 13422420040) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772813353) (lf 123709622509721) (lf 3473689)) (node (lf 123708011454617) (lf 140200686117051) (lf 1859683) (lf 3375461))) (node (node (node (lf 95118293049477) (lf 102265050841116) (lf 95118293049477) (lf 95118293049477)) (lf 128104984289417) (lf 7969930299079227113608) (lf 15906726115)) (node (node (lf 117110136316053) (lf 12214460470) (lf 117110136316053) (lf 117110136316053)) (lf 3959840787) (lf 12544182333624451366932) (lf 17114783927)) (node (node (lf 981886983818403986) (lf 15435874383) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288703145) (lf 999920078253867162) (lf 3375413)) (node (lf 55528357404707) (lf 106115691421873) (lf 13134550210374361710628) (lf 3441009)))) (node (node (node (node (lf 4630585349) (lf 12214919222) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 1859779) (lf 131407277777123)) (node (node (lf 10805715085) (lf 109962437656616) (lf 10805715085) (lf 10805715085)) (lf 1417261) (lf 14832771277) (lf 1957999)) (node (node (lf 118209782161559) (lf 17047175226) (lf 118209782161559) (lf 118209782161559)) (lf 103916265447573) (lf 103367511432038939215151174) (lf 140203706269886)) (node (node (lf 10805829787) (lf 2080992) (lf 10805829787) (lf 10805829787)) (lf 106115557187765) (lf 1826911) (lf 3375433))) (node (node (node (lf 581639) (lf 15435874311) (lf 581639) (lf 581639)) (lf 88859811084653856798556166) (lf 125908377182341) (lf 57731273498665)) (node (node (lf 10403111059) (lf 11543371820) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 1958095) (lf 860209)) (node (node (lf 84122774184073) (lf 14227767363) (lf 84122774184073) (lf 84122774184073)) (lf 105015642841255) (lf 48934106603545) (lf 3326217)) (node (lf 123705863954589) (lf 139100905971869) (lf 123710025179345) (lf 3539285))) (node (node (node (lf 110511187435657) (lf 13892780056) (lf 110511187435657) (lf 110511187435657)) (lf 89464347826477860678582308) (lf 114912455614661) (lf 7047028777)) (node (node (lf 46732801122309) (lf 13893009460) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783081) (lf 14430150867) (lf 1859763)) (node (node (lf 7969822190145161576584) (lf 125357748158536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825655849) (lf 119311307448473) (lf 3522845)) (node (lf 1335331) (lf 140200686117039) (lf 7181492323) (lf 3506533))) (node (node (node (lf 647185) (lf 109961632350236) (lf 647185) (lf 647185)) (lf 8560118005452542083208) (lf 8560262142083443753096) (lf 1071986469458690218)) (node (node (lf 117110136283269) (lf 15033876534) (lf 117110136283269) (lf 117110136283269)) (lf 12148170899) (lf 119311307530437) (lf 974953)) (node (node (lf 85837127663781805736280084) (lf 2080847) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 864792845495992488) (lf 123709890978005) (lf 3506485)) (node (lf 55528894308389) (lf 106115557171377) (lf 130307497681061) (lf 3359091))))) (node (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 99517145063587) (lf 869299194305118368) (lf 1062977070778040516)) (node (node (lf 1302673) (lf 15033663516) (lf 1302673) (lf 1302673)) (lf 32438613270563) (lf 1679555) (lf 7315497005)) (node (node (lf 17044108140563) (lf 12886425658) (lf 17044108140563) (lf 17044108140563)) (lf 12550824083) (lf 121510599237829) (lf 16980476124)) (node (node (lf 121508719730837) (lf 126458065109076) (lf 121508719730837) (lf 121508719730837)) (lf 105016045559979) (lf 123709890928845) (lf 3473719))) (node (node (node (lf 13221568645) (lf 13422878792) (lf 13221568645) (lf 13221568645)) (lf 8412526040113757855906) (lf 55531042086981) (lf 131407143297191)) (node (node (lf 14026940553) (lf 15033761832) (lf 14026940553) (lf 14026940553)) (lf 130304007577765) (lf 13758931085) (lf 140203773485231)) (node (node (lf 7895918115861830975622) (lf 1695936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846776247694688404) (lf 122610110881943) (lf 3252619)) (node (node (lf 12819095707) (lf 17047535718) (lf 12819095707) (lf 12819095707)) (lf 139100906021045) (lf 123710025162911) (lf 3162443))) (node (node (node (lf 1122313) (lf 2080903) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 56630687899719) (lf 7047274537)) (node (node (lf 7748434236364146507923) (lf 125355869110316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 114912724066449) (lf 1007715)) (node (node (lf 119307280507017) (lf 15302418532) (lf 119307280507017) (lf 119307280507017)) (lf 7010591510958326464662) (lf 48933972287513) (lf 3260687)) (node (lf 106113677893785) (lf 9298023808193998979228) (lf 123709890896033) (lf 3490135))) (node (node (node (lf 7379454313395251101828) (lf 126454038577176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 92919941079177) (lf 119311039013061) (lf 128108541542600)) (node (node (lf 117108525670547) (lf 126455917625396) (lf 117108525670547) (lf 117108525670547)) (lf 797232803100295312) (lf 14698569875) (lf 974935)) (node (node (lf 87421711769747) (lf 14228774996) (lf 87421711769747) (lf 87421711769747)) (lf 3825541145) (lf 104576584825608357357961242) (lf 3408169)) (node (lf 15235063971) (lf 140200551866527) (lf 15772475619) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 10201653272) (lf 1335443) (lf 1335443)) (lf 125906229436579) (lf 565315) (lf 1062977070777794724)) (node (node (lf 1433759) (lf 17046929436) (lf 1433759) (lf 1433759)) (lf 129205167038635) (lf 1925315) (lf 139104127639725)) (node (node (lf 47832446984211) (lf 13893058618) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608782356) (lf 990910679573217476) (lf 139104060407996)) (node (node (lf 8117414157133615939724) (lf 125358687682646) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 846779546229620890) (lf 123709890863261) (lf 3440955))) (node (node (node (lf 11074183301) (lf 14228185172) (lf 11074183301) (lf 11074183301)) (lf 8412526040113757855876) (lf 125907840344261) (lf 9076843046387410583718)) (node (node (lf 7674638256168252833928) (lf 17047027752) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486564) (lf 663631) (lf 1144045712428351662)) (node (node (lf 13745439023113) (lf 15302393956) (lf 13745439023113) (lf 13745439023113)) (lf 93694038668630720082395158) (lf 9076798002144061571222) (lf 3482023)) (node (lf 14966841503) (lf 106115557138589) (lf 140202699579551) (lf 3440973))) (node (node (node (lf 79791760605864921497911300) (lf 98966247473176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 6715398561535624495238) (lf 7896134315035445444742) (lf 7047258153)) (node (node (lf 46731190509587) (lf 100067638165556) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 941365585509941392) (lf 811059)) (node (node (lf 119307280490633) (lf 2064579) (lf 119307280490633) (lf 119307280490633)) (lf 9076653869361651826838) (lf 119311441764553) (lf 3522835)) (node (lf 123708011454621) (lf 106115691405495) (lf 1013431976714698912) (lf 3318163))) (node (node (node (lf 42334217805837) (lf 94568469331996) (lf 42334217805837) (lf 42334217805837)) (lf 97318121808009) (lf 128107668971721) (lf 1925227)) (node (node (lf 117108525703317) (lf 12886392886) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 48933972254741) (lf 7986667575)) (node (node (lf 837756402579759250) (lf 1835215) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719529) (lf 14967070931) (lf 3440941)) (node (lf 8338730055520019054755) (lf 9371810785588751483038) (lf 1876069) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 11543830572) (lf 1089541) (lf 1089541)) (lf 99517145063557) (lf 1614019) (lf 108203214782563847118798886)) (node (node (lf 2214731785) (lf 102265856147496) (lf 2214731785) (lf 2214731785)) (lf 1053937981860438178) (lf 6241755205) (lf 139104127393965)) (node (node (lf 118207768879251) (lf 125356808634426) (lf 118207768879251) (lf 118207768879251)) (lf 103915996995749) (lf 990910679573102740) (lf 140204243271902)) (node (node (lf 4228128799) (lf 15302656100) (lf 4228128799) (lf 4228128799)) (lf 33539064504349) (lf 139103053652125) (lf 3195205))) (node (node (node (lf 73735) (lf 1835143) (lf 73735) (lf 73735)) (lf 56628540153895) (lf 125907571875973) (lf 7047274597)) (node (node (lf 10403094675) (lf 12886310956) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 1712335) (lf 909361)) (node (node (lf 84628054252196339615170568) (lf 13423370312) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93696104730989123407757334) (lf 1777753) (lf 3178761)) (node (lf 18143888220177) (lf 139101174472861) (lf 123710025212121) (lf 3424597))) (node (node (node (lf 110511187370117) (lf 13087473688) (lf 110511187370117) (lf 110511187370117)) (lf 1384489) (lf 99135754527527676485877828) (lf 860233)) (node (node (lf 29139004465157) (lf 13087703092) (lf 29139004465157) (lf 29139004465157)) (lf 3288703017) (lf 6107603027) (lf 2023635)) (node (node (lf 7969714099905612644488) (lf 116561655005256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813337) (lf 119311441666201) (lf 3490073)) (node (lf 123708011454609) (lf 106115691372719) (lf 6913040483) (lf 3391845))) (node (node (node (lf 112711552966797) (lf 12886179868) (lf 112711552966797) (lf 112711552966797)) (lf 6789194545579406164104) (lf 8560226109437932765320) (lf 15906726059)) (node (node (lf 99516339626117) (lf 13893025846) (lf 99516339626117) (lf 99516339626117)) (lf 12282405043) (lf 12544200348022960848916) (lf 16577781975)) (node (node (lf 981886983952621714) (lf 15436734566) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288703129) (lf 1810525) (lf 3391797)) (node (lf 29140078370853) (lf 106115691421857) (lf 13134568226422339960868) (lf 3457393)))) (node (node (node (node (lf 2483200005) (lf 12483354682) (lf 2483200005) (lf 2483200005)) (lf 125906229502117) (lf 1613893) (lf 131407277777095)) (node (node (lf 11879456909) (lf 11274936360) (lf 11879456909) (lf 11879456909)) (lf 59926403915789) (lf 15906513101) (lf 7449960551)) (node (node (lf 100615985488019) (lf 1572931) (lf 100615985488019) (lf 100615985488019)) (lf 103915996881045) (lf 103367511432038939215151126) (lf 1148553160883421374)) (node (node (lf 10805829783) (lf 126459138850916) (lf 10805829783) (lf 10805829783)) (lf 106115557187757) (lf 1576312102422429726) (lf 3408201))) (node (node (node (lf 1122439) (lf 15436144742) (lf 1122439) (lf 1122439)) (lf 96218610196643) (lf 7822338331541218279556) (lf 860263)) (node (node (lf 12013723795) (lf 13892943916) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 1712209) (lf 13577299093589848621104)) (node (node (lf 101715094462613) (lf 14228676692) (lf 101715094462613) (lf 101715094462613)) (lf 105015642841239) (lf 5973401673) (lf 3195149)) (node (lf 106113677910169) (lf 139100905906333) (lf 123710025179297) (lf 3359063))) (node (node (node (lf 110512261177481) (lf 116558433779736) (lf 110512261177481) (lf 110512261177481)) (lf 89464347826474012186542088) (lf 119310502125765) (lf 128108608659657)) (node (node (lf 86321931657363) (lf 116560312827956) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 14698586323) (lf 1728691)) (node (node (lf 7969822190145161560200) (lf 126457259802696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655833) (lf 123709622395033) (lf 3277089)) (node (lf 2617548835) (lf 140200686117023) (lf 6913024035) (lf 3539301))) (node (node (node (lf 647199) (lf 10469629980) (lf 647199) (lf 647199)) (lf 8560118009301034123400) (lf 647245) (lf 1941613)) (node (node (lf 6641530511650192507012) (lf 125356540198966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550856883) (lf 119311307530389) (lf 64878166081592)) (node (node (lf 85837127663780156267462668) (lf 2080975) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 833265998702641304) (lf 139103322218715) (lf 3522869)) (node (lf 55528088969221) (lf 106115557171361) (lf 130307766132933) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2483619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71c38784ad03212c1e0a18276960b157c54e4b038d2e1c3a580c24106912bfe21c860c80ef01dc15a4afd846a0f2c198429b858a07a414d4afb834a05da3abc7d30ead2be621b860a95ef0e5417689e495eb26fc10d827d0c12182c2528027087d27a60e089e895e704741a649f787621c244fb857f0e152bc62f086f7089a197c3174aef8dda08dc1984aed8cc209e2575c63d046e0972574c6e10722137c0d28170959f160c5674ae781aa0c523dfc80d0f7d08be17f83cf0719089e1138007045d2b96254867709252b8e0e882e506f6102a570c21b04f92b7e0d18adb81520242567c4df0a29285e1d8870a8fb71784219865f0c15117e3ed845f0cae21f24dfc21b087a182a22fc88d0fb6221c56f85530c6a220443d8813137e2b3c22f84530bce192c444868b0c0d26fe443888110f626fc44787db142e192c4444a178fb6221c440887b10261c2c50b863f111621dc56d87170e361aa41ef83f70122132c2e74adf8fb6221c31a888110f6192c32c863f111221b44458adb10ee22344478add137e1c2c50b85cd07ee1c6a56ec5e10d461a2c31587190cfa1824121824707aa085414a4ad987ee1c2a567c7db159e1f6c31a85e715b218a456dc6f1111d2b66351888e95af168456ac4e30a552b4e08c809095a3137c2874acf8c7e222a566c5e30c0d2b260798512938b015c21a847890eb0f6c38c47db910e2b3444786ff0a6e2b2444285430a76221c42488830fb621d42c4888c90eb17340ea88768fb71bfc5648885110e16a42d1853b110614fc43e8543109214dc440887b102621dc44681d5138a162443785d30e0e1c2c50b84c5099619fc1c983a307622224249809110ea21c433983dd05da080438c830d0de21dec445872f0fb62b12564c8870de614dc44088130b4a21dc44687170e360b3c1ef809103ae17442e684cb0b122b22566c88f0dc61b9c374888510e6169443b8acb87b61c6a564c8830a8a21f23d3c0a905860242390c7210f4e1212563c11d089a14c2562c5d70be52b0e2298663089d2b060d3816e957f135428f4abd8d8e1b2c2fa8abb939a0c3255cc2cd058609fa3dbc8050f6d27161da89c4956f07542064ab5859609fa559c4330c0d2ac632586fe8f531ea4242475b889a1bdc31747318e621d6a557c21906492ab637a834a95570f941f38090955308c40f74aa78b4a1bcc38d43d381de165426e851087a30f441e94aa587561c2a551c55d01de055a550c6db0a212a7e0e381c912592a7626285d29537165454cc3b70e152a5e2038a9587ba0f7c0484a9384fe07841404a91879e0d2a547c24501212a364f784f49517082413e4a898bc2181a543c20b064d2a1634986089507082c53d4a818b92174c0d181d894ff1294251870694fb092413e4a7b87760c8253cc44d0dee14c253bc4e10a2529d64ea86188c4f189c38f4a73926229ac4974a718866182a537c24106020d32536c2eb06b20c42535c5d70c7217d2534c3db0dea1c62533c01514cb105c20c847894c70c44530c9cd0be90f4e1e9809094bf1f6c3fc87b894bb0914529ca5307ae296e36c834e94b30904180834694af0b0452ac1a10121294e1eb834694a30b74122827e949f1cbc3bd475d8e661d723dac7b510161fca3b8c7f90ee1293616e80908faf202c3eb4a4b850209fc0f0822c9493081c1904a4787aa0e32522c3991235290e17d83209483137c2884a3f88f611e424d8442947b07540ab4a278db6179451385129477135427a4a398de614ba519c44d0c5d1de65198778946f0bf451ac0e1064528ce402876e94630b7c108837504ed28be349870884f7199413d4a2d8aba038c0ad4a2b86f20dec469493f927e0052514c82f12ce0242513c0e30029289626a853b09e91f6640287d89213242440f80149447157c0ea815c944307542e94a1f86ee0de444c4a1d8c7e1bfa50dc66506f2086413e4a198de61c5a50bc5a30e0e27de34589f6942b274c3b24a138bd61b82508c1a902e1283e07a86d906451e063c0880d0ea1283604184850e8620243d44a0b86920d340d5812694131b6c27e860a938b1c24385868f1389281e2ca870a940b16242884a0389ba14c2500c2fd01d20c8a3f2c8050fc91e2e399878a93ff1784330862a93fb069405e812493f7137429749f98b2a1c323c2c8050f091f0e40287c293ef1a4424949f5897e1afa4f9c54312b11dfe399877e93e313742954777826e1d4e3bb880b0ea527be3dd877c93db038c270851093d714ec4ac49e983a602423fec7fd0da51d06041804f0e82201c39b49e78dda185c36783348e9701cc15a472b81061cac3a549e583ee0c324f1c201061927860f4825493bf070c0eb809093bb07f418647bb8e621eea4edc2ed061d27661ba840493af139c37049d58faa1f8640687e093a720343c049d1800a003c11447278002020c39188090e851c9600087270e49273e2f989cd8ef6272e3fc87da9393138c29a49c785d60c3a4e2c5830b26124a4e1c3db07c60f024e0c80b0f6926fe2bf858d092526f6043808907d926ee00084850e4a200c3d549b98b121c1a4dbc3b10e1126d6248859a8e5b1cb43bc47358e6a04443c083329367202c3bb41cd839a06f4048448f891e005211dc23b0d42185a4d8c98d0a7e256a4d7c537131a260c29f850f0866256a4d6c4330a1d26ae325863f133d) (ReplayFast.packedGroup 6 0x1e4220cc04508311ea602189e088a712e4229444f8972113a228c4b908a1112e41587a8882312c4208444989621122208c4110895112620884488927209424940138026124a004c009092500460088492802b250c00a4807929e0052402c8570029200e47880149003248400a47ff91ae00523fcc94100291fde4a580148fdb21ec00a47e7928e00523e9c95300291f3e44d80148f9722e400a47c7926e00523d4c93b00291e4649c8014891b123400a44198832005220dc41b0029121e2438014882f105c00a441d883a0052000c79100011cf63c8873c81071f3c041479990061e623cbc8090f511c8e40487228f2720243cb473f90121cfa3b0c8070ec102ce3c980b28edb1e4c3b647738f261dca369c8050da51e8640287a08e93202c3a447458fa61d123d7c7d30f8d1e963e987a48f471fe43fb474f8ff21f9a3a6c7f90f451b4e40086d28e931ffc36946718fda19c22b3c7cb0acd12663d7849881671d3c05947458e9a02ca041c74901051ca63a2808280031ca40004bd38ce61ab25d1c4bb174529360208a4c951f0dcc5474b7b8dd62dea57ac00915e92b763788adc8bbf10542ef4a658a762cd2513c41d144d28fe5328a3e935f2f4c4d74741806e1d02605c53d18152fc61f58bf09613165c5844c1985fe0e3211dc6ed04752e3e3788b8e96cf137c5b349c58aba2712562c63915892b0e20c8ac294a30dbc5284a1b80c2286a11ec03b047910ae207842a8b3f12cc2cf404f806e013a026c0370099012e01b804a889700f42254449807a1122261c4af0985134625b84d08f4f12f43d34adf89762b7a541c2fb150510fe20b843e80cf00fc0334063807e018a032c03f00c9133e25b84ce899b12dc26641278082049a095c0410255049602081248253010409449e1858a2782129c04304a5094602182508d5712f4355424f8086093a12ac04304a9305e5e989828b6712ec2d944e9883613a2220c41708811ab625e86ac8d5f12f435745ed883a17b22dac4bb0b6916c625d85b088a71064229444f8832113a228c41908a12e261648b8893fb01044fe4c1589960242609c5d70c2d30461ed840a981f16942e64c0d8dee11343144c0b89aa043428f4b59889a2d623a3c7470105302636a860c8e471c8c0004c0780a609da406c66908f91e36406878c94af02a452b4c0586c62262601c5e503dd300636785f297ff04841a546278c4e0d425fec65d0dfd1ff640687fc97f70414118833497f30a340f74bf780b62e4c0af84ab005201ea5fac53b0a9221825f9c6fb02460d2a5f8c6f50b521c6a5f7c5690e352fb6018810297d7002c0208003007e040c0aa4be986ca0d8c4254be7823a14b25f2c06102bd2f86339867717c21c625f1c6510dfd2f8636c838a97bf15144ad4bdd8ca222725edc6a30e312f6625d84b70ba12e5e020803f144514ce40f8b97122514b629686d70a651fbe37b844d0a651d1e3f7874689a312742684bd783fa231a5eac2eb15dd2f4e29d898c97a31b9c37488fa979f0d641b288508887105c2214bcd82f2166a5cbc553172d2f2e1bd840c97930d645e3c6e9178b194c37f4bc3952a024416d840897830c443b5825c89db1b3427685f4977f045c2974bbd89aa13ca547c34b069204645474bbb822a05525dcc36313c92ede0178102976b14840828154976718fc32b895e976306ac048456b8ad615a42954baf894612742394a4d880e10340d58a4c975b0d644e34bab87b20f5c0484b978de616942e884cb172d2ea61ac836311292e9e10081f711512e9617589e4974716ec2d4840b17430b945264b9f8dea1c6a5cec3e907d602425cdc4cb0ba12e6608e815c972f2a5438d4b958dd20d645894b9380b602ba4dac48b13692e4626a8520971f091c354862a95c301645704b8d8d8a1b0c5ba4b8b8df61b825c4c67b052d2e1e14581ee970b017c13f41c580e607140c84b8386b223ba5c0c24900c209fa5bfc1050a411cee401873a96fb1bc42f486e096f7190422384570a3a1efc3ce4ae588361c2c384856b15c929761b78a5c96f30b7c2024b778fc21d925bac30f13de13ca3d6c375065112163d6848496e707f432782629647175c31e8aeb164617ca09cc1390ea60c3a5b8c2eb06692dbe36b850e96db16542884b6b872e0c3a5b4c4dd0a9e14425b3c5830ae929561a6834b059629525b2c34704ce0c925b1c5130dbe0c9a5b0c32516bf1b7c2894b5d875e0ca25adc4d50a72108c27a8a5f0be12d6603084788bbf17742ef89ba96af07f45aac2eb06212c86118834c949f108c590476b949e1daa5a9c24114152d4608686ef06652d3e2238618969b0b8c16d80908eb30eb419047338e661d623a1c74301052d2e2eb861496930ec45a3c0f506452d164e68312968703ec1914b41835205da397c72f0ed501de34b8076967f09241a44b3d8c6a1bfa59dc6e915612ce63748b378a921bfa59ac6e70dfd27de4a9897f13ee26723b4c8050ed12cce10c837506412cc610f8326965f28541304b2d8dfe1b0436185f514be13d2595c12106992ca637489048f571eac2424b2786be2c9637486fe96471f5c3b34b218bae17c258fc11d0a612c76211864d0bed2bee05e8afa9637108c51d4b19823a0d2a58bc41f09f12c5637289a69627195c37f4b118cc21822587c0d509e92c3637285451617191437f4b09876e)) (q (ReplayFast.packedGroup 6 0x139409281ab0e3534e607785169a6f080445a4d358be2314662884569a6717842f282549a631b5c2894d2f938213c2696c1ad025534ae3a787b8995f16746574d2998020c32693c1a30e35315e2118c569a4b193c0fe825c9a47008c017827c9a431904223845a9a3f107c2f84d1d86021be412583509a37179430586090d2210fa66fc4dd0b12173428785110b4200c43838a7f19be110268cc5310a5606b405a81249a2f128c2214a7b842229ea680cd010c0d34560af80b50255344e07a851096430ba45904d1189aa1472687c10502b9343626e850e9a1704142964d098d9a1852683c5e70dc134162c185109a0710d45644c5383fa314a680c033087d277617589dc99ff160c3854cfd87ba1aaa67dc1cb19f30b942064781866a1e0409b4cf589aa13cc67a851c99ef13cc67ac9c10f8133ce175823706aa2f02678c941066933be16786aa99db03544a14ceb8be2297c2784ce98ed630ca673c7df0eda30ca62bc0d518ad3366384870b0d1e3362672c3b11665338e17d836b16a53366487858319b132be657871699c30834110848e99bf243c34586911839334e1928b6105fa0bec6694cdd8bc218ba66dc6df0a2133662c98c1c99af08643d64cd58aba144a669c43d082d2a361c8838b074205c251dc2cb059a1c6214bc2c5052d1d3600d801d15190a5e0f482968d63108c2eb85470dd6111c5ad8a3b0f661ee43f0874d0c2a1ac422b4cd1805e0402548c2ff1521315e1b081fd18ae1b3c3668a8d951a0c4262bc1fd18ad333e0cf8124999b08dc577861b19971d3c3c34cc98a22331e0188440817f02fc0954cbd86e2047465e8a22982b17342e985a9182933162c38b04998715f42d185cc96d703445b54ad386e22eac1a4834b049a2b4a660c2f706da0d3265fc3010606105a65ec37103aa01745d5840a997707e416b8685164532e62a186fe996710cc659860a996f1bcc2ad8cb58b4a27c2659c6db0a2532c63538718995f1a7430a4cad859a093a64fc3ad193d32ae43883b3116132a6191832905fa0bec10f8ca784461f2a652c12109ca29e251dc53d14752ef629e8bbc9947139c17e86e09943256c226898c8e970b8c3a54c9f880e10341718a9481ef03dc072880a993b17642f84afd85e62bf21e6c2f302160f3243cc6cd0c311eae3d585db0e4920464088879141932362d28c8c99371be42f4824b0c551d6610f875899330bcc5774c978a96255a556c3db155932561d783ad10dd324e44380e501ee0052209c2fd1005103e209840f09e132462f0865f0c1120e64b8894510722832647c3db154d32362a985cc9917138c3704c898d3e1852364c5e50c1901d636487010e06125c242403580ea00d21e6c3cd0665321e37a82f706d20f6c1a44c8592f6004c0048011100d20ae4b3882a99070ec442a4c818762241a63fc6e7157d31f6639870a98f70bb46164c798dd2233a63bc2d7116d31d617b8369064131ce1d883bd10ed31c617b8369064531be20d841d0dc131b61d883bb116d31ae16b8260892f13cc24b84f498d3104c20784f4987b1bdc32f8c3c98cf1a4c3864c639142318a632c21d0651318e004801300221f3a3a2c3b50e893186217865f0c0d317e2ea85f298bb17cc12e85d5046218aa62dc68b0e1920ae004882a98b30ef43854c578bea1f7c3ee877f0f760c443688b0e8e8b103420383d91699041e06a82ed050e0a1414487ab090a1c9439584d902c6041c3a24c2f924e30ba60dc00918352f5e0fb8bd698ab1d3c3bd4c538bae18f42f94c518fae1e7a627c6910d1630c646e8c30989b07e42f94c4b8ce61aaa624c349069a06ac623c0b5024d311647b80130012004440147518f7e1d42621c0c10dc131061658250987f18a431782cd0d5930f622685e115e218a416686ad049e19cc0f086088f330b0c35544118e521e6420842b181420ac261dc5d70c3130760048c1c98730ed43854c37834e06bc2ba4c358cfe1c3a619c0490cb6098a16ac2d500d60a92610c009184130c6009801100121ffa617c013002200244004c2d81aa0c3a615c685163930a617d820b0641309e17d8806984b0bf40728322984714b4297804509c61394009841a9843004400987ca983f1b6c2954c1d802600444844c1b802600443f6482b802620aa409cb5110260f242ce871a981707e45914add8f121ebc2904ac38c161824252843e93e7021c17349e18de21a8c3144953932e194c45340bd834a02f4095494f8d46179c33e428b879e0e7c1b8894f08060b6c5a681190515253e16f837b08050a2e17f834706961be41c5828b04a1252e40285430ff1251e4c6854310c5250e175882f061e25064d98782927f21ac2a58962927724ec4f98858927714fc2a588609273218c2a5895a926f14b429786f708a124862f186e091e30c1c182848c85df0bbc178872491af12a4252851491732c5412587d29137014c057487b82be05542a8812a90af1b7c28a482f85d60cca318c2eb066118b631686d50c6120ae008880a9053105c28a4533921e14ca412c66115b9204e3778c0a802b20dc00a48079086201a402c80f1009200e40e88029003208c40047ff90361ffa405c82f127d1fe641987f88fef20fc3fb47ed90261fb23f3c83b0fcd1f4e42387d28f9f20543e747cb902e1f2a3e3c8270f8d202625c8ac2892720ac24947919052) (ReplayFast.packedGroup 6 0x33763308cdc9b6b0d944494db38d161c226d7c6dd1b5d282e6c18a0a9b6318bc227c045089d36be5d58bf301210196662806504f90f8617f824507c20d226d6c3b5116136ae36f852a9b5308043428ac496f30ed45bc405385ca014c1404da786ca0d7c4674da5880a101c16e81ba85530aa4339869a9b47001c0118d2300620a0430582bf0bc209526d0c5e9048618aa61dc63b18752d4e0078b52969f18ec2eb8b4e9b3f0d340d583489b3b00c421f4d9b93aa18526ccc3e30e3119c634f82890ce1365e206840507ba06ea6cac39311a621dc1898201077e22da6b7c48b1add364e01382769b2313a43704d8f8f5e1f725a2c68504022d145624d8d8606049a6c5c7190e2e06bc2d84d358846175c52787d51a6a1f8435a86149b1313846c386df0649361e1038217083536162898511094611026c1c04100860d326c0c24507d20d226bfc1f1064935f613c802504fd35ee33c86e096a70c045a94b0186022c026bcc4e1016a145243cc8790a4135de124834c9aeb23a41ca88ca9ac7358c1a4827f00be2eaa6b5c2ff079e0e841a58349048a35ac1728091034a08ba6b9c21b050135c610382170fa5292617d8a489adf12442cc43a5874a0c8a6b6c4a5088535ae1d081bb080535a618083031001359e22684789acb144428780e9082d358e01f804304fd35861e78404823f0c0c5d5811f0121357e25e84bb0e2d349e0488a951a4e102a08fc11f0695357602f82809ab703bc2ae8516940b15345024d518b461c6a6a5c30104960d326a4c06702b935060ac802302b934de3118450980330041894cdf804e110a62bc301083119562a3865518ad08ae002800f0455331613c80a504f9306e06d80d110bd2cae1818b2a94b7178410d8209083218ba440c88118350d1e52d834695b7067456d4c8b8de6322a521c20f148528d617e8377146932f61cc8382939312343fc841900821bcc4e4430980260c2265bc4e7016e15d24b5c011001203fa184c0110012124c1848c6e91bb12f425d84b711ba23dc38b85cf0de21bcc2c4897712d6259c1ac863f14c930766a08334956f13d436685f08a6714cc48a490f8dd20d6437f490b846209da43ac14106991eae2ec87aa869f0dec17282dd1756024408c834e903f047437d8551140514ce48d89070a660d9442981d506b223b41a9887502f20c2c2f7890f103e1d1445a8ab70abe32dc328890a956f0754487881f156e30442058bab07b2307265bc201073614cc1b288530aaa157c2ad89131216244421180db1a921ef43dc877f1396352c1894c1d80b6057c0ae8341016a047413b802f020616242e985cd099613242da844115a12ade487881f05ca0b745d580910232355452c815900aa09ac48480b9068d14ce43a8907121e207c48d8cb70c961bfc55b82e505ba277c048891d0a66337c54a85a90b1a15fc38e867318392ade483891b196e192c37f853710ea243c40f8d5b1232175c662885306f6075466c8ab7081622d41c983c9040234dc48880db0a8a14ec485891300c232f40ae88ed020a250a69bc5370b1235442e684dd09be06bc2da83dd19bd3316483891b196e192c37f85370a92150c48889130b12331426e8c391a6e35426adccb70dfe356c29981d510a615244dc89108a6724744dc89110a8a14ec299890a9ab732dc37f890f103e24746ac89df19be16243828911081a15241bd885299bf207c48789df0a6e30546078cde9ab31bc46ad4cdf921614fc4894cd986f60ed416f8ab690eb241c44b865306c6245465b86ff112e194c1b181fd10ea214c48a891b02f20c2c29b854b0a92150c48589111226162466284dd1aa2144428785d7086a246407f80b514f132de37386e9122623b4647891c90eb225c43a890b19b224441b18653120e32dc48c891d1ab223b448d8bc90a6e14fc489891503aa337a6acc6f107b6356436f83010606242407989151236156c5024d5986e20d2c08e89130dce355e29f86fe95a71be45694cb7912e32dc48e4cd983fa0d8c32980db165b108c2a28b2c996f21d440f861108a2242c1b18653196e245243ac875122933161c9839b19b222d243ac90706c6194c43a8393073622d448d8cd9122207545328d5690eb21d448c891b0abe241c0ea81fd06c6194c487881f123a1bc4662877b139635642f986c10dfe14cc29d89110b1230546adc6a907ba1c626acc3630ca6241c33f89b9122229942994cc58de207540fe8363121e207c18a89dd061a032447682e906e22b4c60880a502bd21d648d855f120e07540fe83630ca6243c2eb8d59122233142c48d5118721b5c26f88b51372307465d867311da21d448e4d598dca241c0ea83630ca61bfc29d8d578a66247253ec37314f932d62268cb49aab0dcc08c815c9aa7057c0cf815a9aa316246a7c5110a1e032420f8a61062932de37286ff161a14fc4888cb7122535361a686df14710336066830e9a971b3c2fa4d4981b6351e2118a24839707f42fb41bb839606ec0484d458bc22bc46568c0c9797071c5e54d4387b61bd420384051a4e1e9a67ec56917de33f438b477795de08dc36786168e4f14f408682eb01aa1ddc6164235846a08cc3934d4184b204da69fc1ad024934f620f850e99971bb40868541088e34f429086d10d9a0cd466586189a7b1bb43e487c50f161d3c19a86cf0c3134ee2d2852b0a5a))) (q (q (ReplayFast.packedGroup 6 0x30c2ba4e4183c2093a25bc547096d38fe2c98c2e9c7b266c4628e3b876a1c2271cc6ed0dd623ea71bc6eb132538d65d38bd7112134fe69f852a9c1b0ed471a497b89ba25ea225c44b1c19381e2258e068e4b112c3924a33889628ca5d0c44b174137c62258df09bdf112c6f74d978896365a56dc44b15b50d3e225834e9b4b112c6d2496b889625aa184c44b061135ae2258d6a823f112c08f4d81889636020ddc44b0375327e2258c9e95a7112c569474588961d12004c44b001100462258010969b112c5a64c238896308a009c44b00250a2e225828a9757112c5d54a578896295a5cec44b17392f0e2258bc29557112c5554a9588962a52526c44b14992a3e2258a8e94ab112c52a4ae588962b924f4c44b13d1277e22589de952f112c54b43d188960f42048c44b0121073622581cc9c6b1b043628709145e19fc4d181fd0c9e273e4e7830c9acf01642188d668adb06240c8856d02ed38ce21d85169c63151c7188c2c95db296c5764dd78cc2375a718c9ef096d38561d58a069c27143c0188510998f143c2888a7f198d38464e585f09baf178452d8af500c92b6605380ad04fd298e005800301fd25fe36086c50a1e1444064841f14c525ee2a789ac92ef07dc1ca885d85ae21724b9c9ef1859249e360892692df193c2f94967886e2a22493c6850c9e313246ec0a300c521763628dd704c512f62888031197d12ee21985168973263c34988c2896f108c587444b9c2625bc225863f0c9625dc4b984b90de225fa225c4b712ce112c42e85490dfe0d7c708444b92f625fc4938e1503aa112c46e44b792de25ec25b84bb0b12173c4bf892715b212f270fc2f719c922861cd89c6897b12ec25e871c889722841bd897b0762382c51a844b1abf085c7144ced824a14d225cc8a1097212f42f086610c5123de0868cec914323dc4504bd9888e147247bc97b124e2f646af88f706ba196470f4bd9896e12ec29b8bd912dd357e6af86f512fd357e6af897e9c5f0dc40e3840285df0bbc18a4e2d841e088c715c4e1083538a6078832896bb03b45ae41e983d2093a713c2f706da0c92712c1150699388e0fb83149c430bdc1b6832296331bec58c473b874e0c8a394c04d0e761ca2197c237065d387e70986fe856f0adc12f4cd1876231d46688c709c3b0f3c2034e138dd238464bf8e1311ed2f662e48bd90b12384270dc5450dfd34ee3798d3a9c2b12ec25e8e1497b307545ec4e1983fa0d5412f4a758bae111c53a8a4e9c2f0d545ea4e1587b61c726f1cde30ef5384e37a8d5e9c23259c2a4885c974b0d545d24e0f83fa2aec6294e0d8b2e16140094e0b86ea2922704c209040a1a62703c3a119f60f446d24e0591ca194c4494e03833204d2700c98501aa219250ac2bf04a50cde50a8aea865f0cdc362832e9bff1be41258d1d027e0d226fec8a30ca626123a9c753026937ee54f81909bf31f5c6294df786c6234a5c3c243170d37d6232862b08a52bfe106869515fd37be3468dee9be70bac5a84df18d2e1a3c0094def8d2a004a321cdef0c9e190c4cf4def915218dc455465b8c9e196c4ae4ded8e1212a43854deb8b06164c62242ef81ae0bba6f4c0d509e5379e2c8870a9bcb10f442b4de393962b126f0c4230a8a2ada209c2fb08252efe1b38894976319dc1c54725807e103420382c1014a2ec21f7c4e5177d0e966cf834903de0b1c1f741fb81da0e920f9c1fb03e61c926efc371069537762d285550b992e1e18285e9040a2e1a6edc78b0fbd375633b83909b870dec02d81549b6f0d7c6664ced86ae33b2671c00d19c52b1e37d8ac693bb0d544ee4b6b86ca2daa502c4dd140930761ad8c1c9a4f357c6934d358c8234d26cacc731b2936d63758dd499fb124467e4235807608d23bbc6ed0eed33363778cb88e9b1bb466640dd81ba1d3260acbd9182928ce1b78a329ad70dbc6b5411f8016047a6c0c36f1b6d346e0038d1a99c7003c67146b18c821ac2408c87f102129566c18a5495eb2b8457a4ac78aae2b1a52dc66114b52d4e0068b528e4f0d5c3934d458cbe35125abc35516ad2dae1768b6a8c930d6c3244c0785c2301a527c63b149d32ae37a8d80963f1bec58f4c618bc231823a5c3b30e9531fe29d8c7e917322e45944b2b8df62caa64ac3671b69308664a8caa81ef03ec07b49e18bce278245fc8bf184134de0218d36901301144044453808a114a228c04508a1322636a82c7059e19f23cdc97f0012370a224c4d709b200043cd8485089232226ecc5690b69375e3b5830c9a57175c26a84470a72108c30c8d2b09e9375629c844709aa175c31d84230bea1f543ee87bf0f4a1eec290845909ea041402380c902b5374e36a8ac29ba303c4697c21706491e7e697879e9b9f354c095428f851e0e3a6e6c4330a25372e34787089b9308a41934649846e19226e3c08700b63716095815c8c93192466547d18fa2167a6e1c97f002600443e94dc18936133a546c5d70c7617ca0d2c391034a2a326dfc5290a4e11d2684c641088e1efc3f08d090a4136f636a86089b5f092437c8cdc9abb0b946ae4d63879e0bfc1a44c078426301a68fc67f1a3d28ce33186f904921134519862f05ca0b746d74a338492198c6b18a3295c319945704d638dba1b5412486631ac536ee33286069b7310cc566c665159936b63428dad11d136de6d28cfb1755) (ReplayFast.packedGroup 6 0x19541a64ea386e609241a34ac9887a2b22750c249069d3a7e392815e924f27344934e9d88161c6c0528e9b8b5e0242343c68700de0a9274cc249069e09fa74bc43d1d2b08843064e9383a206fc0484e918b621c72747c0271b093a3608e8a909d1716ac38b403581d600d2542c21515090f4e2a883d29d1310bc305480580222012743c15902be046c02d80909d0b002400880130fcd3a061d487089cab169438b857f0b1a1a8c1844e31918a1a3c7384de784920dcc6b380910dba1aa44044d398b2a34e26c0c9e91735359e6c18b9d151d2a2e1208a8a9a772484736405180a2057a652c05d0121325e02a837304920d1c1a68d7d1a46295c0aa49738cc22bd225bc0551a82056c52b802f04ed04e61b286e312e612dc37286e9194a04e472789010b4a2b2a09cc4b712e632943748139025a1b8c64b85a51596240c371812d027225cc25b86e9194a325c6b385a5159634ec479830b0d861b1472f8e6311f238c447f4d678b4a2b2c48185a515960e4c55383d511da379c1cb8872992f1b8c64b8bd0994b26a46b3898b1652329458a4d67827212dc594836f0dc62c541248d63123a04b43738995108e28cc6c08d671346258c36186c51c6136064238393072e36044474d6786de09245958a331bad34ee2a98d3a992f09241ed836f15960d1c1a485a91b1912de72a84b71d01307e2a48c96901318cc404862a896f24cc09c82491ace25cc36186c50dc624d47428e510b4a307c4948549185a1df43dd8b0f083e248c25b892f049219842f0860b0436296c6f4897e983f154c331844d183e18ba742c6e712e604b41858e5f12553a0e35185e70c6532963738995108e25cc09c86e30b12153426e84bd1a1a384c73b85e9082e32946634d679d0224cc1c98973126a394455383e31bce39fa4b9c6e5133224b437486e71ace267409c812d0dc6263447e824907b60dbc1a38b2b1d060104519895b1bae25ca741c39304920f6c1b783470082350a740c6e911dd39fe483839710ed39f61db8d809acf359c37289989ad70dbc6b580431ac539ee345860c9c9f1b9437389909acf24b44ce8139025a0c2c3718e4f0dd223f41248d6706de2cac6eb899b06de09241ed83470082048c5d08b011ace137454d8b791cc21c6c20581db0b56149c0518cc704ee164c004822c9afb1b74124862f1afa1952727c92d133a04e409686e317a209241ed836f06920d1c1818127035a1c6a6b3c24909ba153c652844d0cc6393c295862f13c216ac36e85e918de359c0044e778cc217844df8de90dc139d62c98e7086a30f8c17f83509c1b195c325895c9bd3092432a8cdc98af09140484c3f8b262e362c1879a92ff139437046558606315a09cc1390caa22bc37386e9114a22541ed8aa70caa229a42ec53716e91b062c38559153919565c6813910ba25fc37386e9187e1ba4096830b0d82169472f8aa707b60f7c1ee88ff11f2207432a89df012223cc26585530ba11b0637386c10d8a263c70681fd0ca616346f4898101aa0c443bd89cb124e17cc73a88c29bd31b043628a9b13721c2c442867f072603442f989cd061d34ee2268d3a92ff04e45c6885d0d861b0436289a913461b9c0fe8653132a25fc4c580d50a920c443be877b0f76272c6f489270be615dc73a88cc92ff162426e854d12fd217673b885c9cf30e5c4464e778dd21b9c61f8e638dd21b943718e3d191e38342d28aa70e2e0f6c1ef83d5120217843518c450afe138c6458575018605ba706c6e70dca1b8c5e8899107b629a46a886a31171323e2c68e62987f240c4b3cc8f132522e6004801100261fe242ec9a91c7a223c45c89630cba01244b38e0d119a07dc42e496787260e6c51788cc91732c542f086e7132a2ca437185530cbe2bc42268ca5187e22e43458966897b162426e854d0dc212f46864e3d876e379a5c6ce3d0a92035409c86c30d821b145c6899b132e254c0fe83110efa1dec3dd89cb1bd2249c2f98577118a39d633f8e73876a1c3a5c6c99d1c7a152406a86e90dce1b9409c86e31332263447e899b07b629a438d86a30b5639c46f6869107261c1c2bb8b8c9ce300440048013002939be00482249c7b38f44c14e6d887a10e4735c4931ccf004400984169c7b399c4cd81390d821b1454d8887132e254c06881fd06221dec4e589270be619fc71e4e698022004c00487f69ccf26744cd86e90dce1b9409c86e31cca26644c688fd0bc213741ed8a690dc21c6c3518303060216ac00480149ccb164c731c6910e0d39863518a68996b17943704ad788721a54307413991321b9c372892d126a1b8c09c85370a92152c498892b125232d44914139925a24d44998e6112520354373892b0b4a1ba447786e512621b1437187170e361a7435183e3120e196456b8923009219544978e63185a2e3409c877b0aee06cc3d187070b9e19fc34984bf18ee1afa731c393072e379c43b4ad7889a154c56b8c2f0b1a13142e44e618dce24ac096830b1266397e2d284dd0a9a16245028a391c261c2c2e680b5030a03fa72ec0b501fd396e1258a0a9cb310d428b4e5780261f1a72ac6e51261394e1df8c669ca31b9c4954e4f808201142984d439a8629a20e6c1cd182939360208043068d25ce36186c5130625cc4c184b7132d392e4c18591110539264ce8591111d391e2c2882a9c8b178410a860a9c87)) (q (ReplayFast.packedGroup 6 0x2c82788c2eb1859372614e80b78d3219dc17c838f1dba001400780b71b913c3e34888be9caf00440048e5696ef1634581403b8b222a9201bc03d006e00ec5bb82609e1b0bd43fe4f0b94fe110a784cd2300c93c1e02d815e98770184124866304fe1be44048c9b0dba10741a48d2305823c12590c7e10bae30ec59087fc9737157c5cd4f058abe27a40ac815f02323292781c5e91ba231ba75ac3a71d6a28dc7654f01840e201a77fc57b084e13c277ec4d50a722f62695c63b1a553bee43682170fd93b2e10c8eca9df3135429d84f2967f1be459f4ef79dee084410382170f953bde448821d04161f3a75ac2f91d69048627281210a5d3bc62cb8ef08ea32e443a881369deb0bf43e54a7b85ee0dac53d4ef38d2e30ba778c6910e193bbe1b288549ddb178c30447938f2610aa775c0f11dd3088c1944e2d86f2292451b8d711c521f4a5b1c43316c638b42894ee781e6289a19bc33715dd3b9617e80e106493b8e51b80149cf7178c73d4d0589be3412664c6610c152b56192821915a92d2e6648d0c847b18e45a541df83be08f2770c379149228dc4058e9b1c513b7e5248a371abe20020b6c3ab02d9394672883289d7f038c75f4edd87163b741c7479f886e183a39dcedf001e1cea326c64d08461e7c22b4edf85f20e9c39d832103ce078c370838b071e138c76ec1a702e131960788c649db7046c29649d7860e275a0fdc2f903f5342e11b86470c36279c2228d0a9d9b08dc6094e75810e01e20ffc1ff1d992f5610782230fed17d631e8bd50bae1e0c4d987d716ae13bc2fa403580ae00d26d5c6d91b5537a62c18e748e770be46f4873a9db3036c4e34ed7805a110276ac8990adb0d74477416d82da15b2769c62f0c5207846564ed18d263a02767c3310666043c11a4ecd885217d2765c223041e1f3a764c42314d53b1e6c280330a253b161008314806b10dc11080349d870bdc1b98ec51d823b0a762c06100aa00fc07a8325040e08647158d849d8703d40ad83251ba201041038d87082e144a760c0e1022a056a516ca2d01e6106275fc0f3100129f612486f90cc2296c53e4ebd80c23aee219866508f12db60778b6c951701841b98665151611ec23c843714ce32fc08a815d015629524e7c6cb0d8e273a5bbcb770c353ae62f1867c9d6f134c28e4e3f8b0638fa178c28303dd07ce2b984e8819b07cc17880cc9d6b0e9c1904eb38df6047473fc15b02b2028c52a49db920e39fc4ed42e18dbe195458f42d9840a09dc16c82e101213ac66d488cc9d57081c10b80149d4b03ac06f80149d3b081c10b88009d37081c10b880a9053106c4144c579c9a315c1a34c4198823302710c36d05ee0e9c1918321028233040f08e209d1b16147384e63888e21f2652c03f194915b62c2818c831315b40d381889cb7038407888009ca3087400a4e2186da0bdc6c183a71c4237a607080f118dd379e299891685df0efc50341f383e60bba208c4b1082100e601c803d172220c2177c2ef061916ce2d985349a971be46a54d81810e06840aa8d4d804a019a58ac9ef06292b5619282171b0925de012803308ed259e0078e5a8e3f03a407e8c6e8c4f23ac09cc6e302721b9437486271c9e2c544338901023a26642d285550a5a1144362c5a5023a155429680450e2e2a9c1678d811739189e374813906161b8c4bb86c512ce189c5e88851112a16942aa8ad50e3e075460785d1093a133c57183d51caa240a313c96712ee1b8c31382491bce16946f4811d06e615546a64de98dc625dc4b38de70b4a2b2c7524de78c4e25dc37381390dc621841b98e5107b63a8c5718e4d0232379a313c9670d8a25dc37381390dc6212c452811d0b4a15542968a390dbe189c1ed889892cf1ba44b388fc9a3b2b8c5ebce9b0e352b562ab844d00c2198c5ac89e108f6126c62289738b562b524b3c9770d8a04e4431892d1d560f6c08e8ea3114d249e10088c48dfb1b7412489731bd11b164bb86e70e3e1bf436289670d8a1ba448146c58e3e25dc37e86e902721b8c3628bd110a216942aa81d50e2e17442e686a3093a15fc62246c58e3e1bf44bb8e6306c61b9c09c86c507b62a9c430898f06e2075475381fd1c9a1d141c9830d124e230a37ec6e911fa1b9c5eb898d0272218c37e871f06c625dc18586c50dc60f6c1b88e4d023a3a346ef8d1d068e294c1818231049a101c2058e9d0e360b4c0aa85af01922d345e083c503ee03ac3e54eaf91960ecc4464bd78dd204e437e88631d5623f44bb871f1ab20d8c12b830b0d8a1b8c1ed837114d23a9c72683b5076e3a4c20582d305ce029408e8ddf068e05540ae86dd060608c431080c90aa22f0408181f117ae3ab6018860a9d571b9c4c64ea9876a28ba753c3db06e239346a148058012004c402471f82721c7c728892d0aaa215238fc9770dd21b9c3718ea5125a24ac47785a5023a1c7c4998c238b4a1c5c3518c228e3f1aa41f4871e9847169451c852d09c601144f48ddd0b1a00246114ea5827221524bbc6e702722ca44358847132a04744bb893514a70dc4749824d14a525de09c886b0dce26544bb8555133925de594813910d624d41b886e7132a0474423815d12ee22bc751805b175525de49a813910d62ca41b886e7132a04740ae80470dc62a4448e884712ee23343a289a892ef19641b18976992f0dcc1248c9719ba) (ReplayFast.packedGroup 6 0x61444c8363005e24d425e80e301de20042f281e1041a078c0f283c707820d4447782eb0cb231dc5e082371cca24b449889b916fa1a2c26f8c2e897b215425e8f81030e03241c98f7d11a607c40c2889906c60c543bd872f027219647c186ff1246150c4bd892a897b3e047be8185005e03fc0078225045b0aac49989b9125906167c08f7d11a600bc0f8822d001e08240f0820503c6079c0f284bd125a1b2c42a80ff030a061c31a813906ca1bfc2a189351eb224aa365c8d3125e003c06480ef0ab60f1c1e089350b1218d41a8870711de19fc536890f0ef6272c56285f71262107c3318d0d124614fc495435186a21bd41f18ae8897b3df4469822d041224bc0f281e703c608140f08f81072604e401780c903e2208c496875b0faa1f7c3bf8a6d062a0c4c477835306ca1b2c368885501de156c1e38589097a24ac6d8893108a629cc4918cc70a7e1b5c5904a7383ca018423d84cb1ace24d23adc92d001e1d6c07783c714e60f026d8cdff138624d2539c5890ab603bc49787070cfe2b144988a73198e1b5c26e8db094e7003c4118a7313d22e3c49a4a739046174c2e684cb14220e4455589348eb7234c497813910aa03fc1b281871f12248c558854312563dec20f875b14e53e262a58be2845b3df4469802f1002038c42a83651efa234c017880101c6215405d813912663e241168f8b12463e362a58b129f1724b42c4855913593e264998f7d11a603247c0839303e20c543bd89cb01c6215405d80b5027208544978f75124624b449785890ab2143c20f8a7314f224ac7c3c54315613e1634a868d00211ace3598aea9f0700bc0f880ef01ce21544008c33041a31da7c0c9331f021c2a7becf7d12663e062c4892c9eff122424886989efb0c7c38589329ef715346864f7994be351a7bbc6d70b12143a79cc2d71e713dd63288f7386ca152c77e42d984820b62014c005005204ac6e14dcf9b9e056a7b8c92f116e07e444c4f6f84463dba73ac3e9067607bc33b829882ef06340c88177005639d27b7c20f08353db6329892b0dce32e2697c2f706d634ba7b5c19f024d3da644c836710a93d9e0f08a0a82ef138426f81769ecb07840f283488c331b9c22386450c313d5e17b836906911ec637286fe89871ec42614a398a9a169426e8a391eb217240cf8f569ec7092459f86dd0c5d3d860c58b410b993d7e3468eec97ff0c0c5ff4f5d8aee01a40c04f5b8b562d9a7acc54d181d3d5e05581d89eab082413c459f89521a6a2b2c5210a4615942cf47538ea6271a7a9cdef0c193d462b785b49e833d044c84477864a0d341348476962f15dc58b4f4f94ae028c13f4f4d8dea02445ce86a90e313d2e647868b06113d261008b1c91db0bac17688ec9e8f111c69a4f4583420fb27a1c5ad0e353d0647388f712013cfe2c686970e0d3cf653f86911511185e31f86168b3316643854f3b9bda1c243398f36859319ec16486aa9e6f124c79d4d919bda3cda0f6c00f03da1b842b784e897df07b40078d908b332a9c3798ded17de166279dc0111a153ce632781f904b93cde38486731889163e446858f13353cce30589a09c0712cc7994197832e380a79ac0d51e2214f43a9c10d0ea53cce2588d1112d128462b88a10852f19ec14b4f3180220402680cd010c113b861de8ee09e5f0bdc1b68b189cd7384c287842d1cd5018e219847908e6029c0318025004632ca6bfcc491afd0e3e33b838e9e5b0bcc5a84f2b860e1062794c09b03153c9e07e80e900293c962ee86149e4703444a14f1f9e3e1442790ce131ac93c7e2878e1301ce105a07bc32906420bec07b4ee7886619945388ee7196539660798e589e3b10f407985169e3700cc20b49ef81b627ba57fc4df1cda145c079841b15fe004a78cc2c50315014607980509e2f018402a8d849e2b03c411183249e03085c7804f03932604744344e9986d62cfa6bbc36b0df235da0f9c0c503e5342e004801318dd2a163308a848893135422446ed8dda342a73bc3791d31308e37b8c229c371be473b44bd8df612f264bc6511c351eae37287aa94eb1be464b46818dd629d2338c6810ce13b363768ecc9acf1bd46b349678df2259a5acc66316b1112636184489d9f1bbc7674d0b86ba342a61dc373187517d61aa85f49cab1bdc72a4d1d8de634721d2c30107493a6636a8f02984715546114e7786de3a623d5c63d0dfd105620a87aa9b0306ac6c044b7800612da684c6f91ced325e3308c9694eb18ec53a47018dd63422338c7010ce1368e10d8da2928704e44a14efd82721bfa76fc3791dbd3b3631e8ecc85b3003416c4d6786e6359a750c6f91d41259e18089668d8b1bd43624d7d8db235f25acc55716b123de37788f69a571bac6954df59bea113a5cdc1d3173533262f08cc89daf1bac77e4411807a1042681c55d1a052d3e3758b4e9d830db47604dd186f2374237ec6d90df939163308e449bff0c046ff4dc383a2370a57fc5e515fd20be09c882e8c6304e431841218df604826f4c5891bd13a2e3798e8a86a31bd41a84bdb8de22f6a741c6f11d05382e1d88e0a96bb0ddc5ae42c5894e3b5a0f4c2c503d1104e17b841297030dcc31a89ab17023832542c5e1150913de36684f69e2704140ab4b7f81e203844034b1b820a2e42579c6fb15e527be29c89c713de2c6a2f6c6750bd92c8622387bf16fe)))) (q (q (q (ReplayFast.packedGroup 6 0x20c223876303bd014e10d80528ef307dc16b83130ef20a92530c4e5022e14c2508c40d080a07441e849e99a8235224eacd850a2600145744829969e2754546480d85fa03a456a46c193be3052313cd7b0e3111b638d8cb10b72305218dc13b016a333a116c435085a399a0e6cee70cca3af44df82090831072673c88e88293369c0868f228047008c0a485890ab2144436b8517085a1b7c12c89b90ce61c6438b85a90e1619dc6828f3f086a10cc2708aa1140a072450b83a7077a073411689bd07da0234165882903de081c18d86271b9e11b423089e1125e3d444778899197624c2313ca8108ba3a0c7c9422d8ab2145c21a851109c21b7c55083e9045a0c6c73a8800845b156428b84350a22138436b86df064a360c7828f671051073636b86df06a607346c183e91b123c147b441cd86a615b44118d89113107262ac85890a221b5c28b842d0dbe09644dc86730e32341479f870b03920d4c0e68da706a6189c469822d109d189e1a9835911de08b45e741cd9386360c1f481cc839315642c48d050a2e10cc3138f3f140a1b041fb892b11a6208c51c854310aa07244f483e507811b062ac8517085a10d428884e10ba6132c23580790d822aac54a8f6107811b06020800d1036055c5398a388c4f20ec49783dd07ee3052177c1390dce23820a4c9b90ab216240118517086a144427087d3085a1b7c12c84330dae134c5508a050cfe1a3c33b8673126a23344d1841f19861c2c475862707260edc1d18201111e24741768149134e175c6d4863714c21f5406887fd10d62af40ea83530ba611ac0af4149919a268c47582010eb607bc32582310486092c2fb88af17521f7c3b68f38804716242ac80c905de2034011884711d61b044dc870b029219fc1c983a3076a3bcc48e88cd0cea1a2c33b867305da268c10083130ef61cbc4e58da9134e192c2fb841f1eee143c68686df09c228441b2835906c621ac4828c3b115d28464ca89a30c9623ac46681390dfe150c4358e590fa61d6c0f7823104863ce4457475b844e078440446c1901a0bbc01189348c3f1a2c200c6911de505262c4855914fe2a74262850f1a1a1d6a011c0c90b1215644dc870b1e7e008c07789ed08020f043608ef314fe2a742628f771a1a074c0a4847508fa0114229861f15561c62360ca110382074c0b886c09423174c2e684cb14221b06360882315551b0633987190db23752200c5890ab239644f689b91e7e1c2c1c9867f03aa0e8c3608ef30cea1a2c33b867314d208b41a983f306f62f6c38c82270c861b647bb841f14c638d4200831504621dec0f789cb0bee1f9a531c8e71162233c4728cbb1125100633f88ed1c6a0c543bd89cb0bee231c45482d7178108b62ac81d50b12303c2e685a913da29a409585d309962e5c0ae8a9508d63ddc38c40238b121c2c06485591e4a2a6c1168cf100463bcc6ed83dd07ee298c60a40239536397c2c4870b0ab229fc54e84c51eee143c20081d709c203fc00180231a4e11d46ac84529bb7162438583a31cbe26e479f83930ce62f6c53487191eee107c6ed884d109e214c4328867179e38466d489cd0979376e7278da71bb6239c47088e50c6e32e26edce4f0cfe23b47c78f9111920c3c31b85d71c221dea678c58913721c2c7928a9b045a0e8c72f85591e7e0e4c33f80c906a60ffc1fe83f30d823bcc33b867317b629a438c8e4f0dae3ddc709841f01fe002c60a82d10462376c42688c3116221bc45a88b311da2dac0868cf09bb7376c427886510ce23b431b82010bae29826edcf9111ce233c47088d111ca175c31b810d05e617c46ed83349f2323b47c7820113c61dec4e5864b0bed3e3e4c785431f0726ac37f4f819f020c040f74f7d939a314a79fc5891e7e1a3c7794f5199de22da792c5591cbe162449588d3030a21542a18365147224bc64784331cf63bca51cc64b1df92036177858901ea03ec07e80e91e4a26e43858a1707760e9c18e831f06323df440085590b1228e44dc8f8103de3e0c779868b0ce620342828b7d0dc21bd47c784cb1f223d447c9c92b11322154498892f0a860d9c3d54f918b8207640d0871c9f1f393c2e98a810112028c0548253050218d47c5c92b10aa23bc2a1896786be1bfa406c00d0ab2162451c8f7714761c6438b8c15035e0fb42e081d90482259c051880c9f0729fc54e84c51502028c23e84750c46114a7c0c6db0bd639aa7bec5890ab219dc14c8ef3011213145404f51801a16242ac8c150d8208fc77985eb0cee07ba792c5891987285c49a42ef8b12156426f89ad1c26124424489b90e161a641dd83a905de0ed449a85a319862d9c65b80ff038205ba779c4930026002400884170836143a12ccd050a221b5c79b41df84b2077a715c393061a0c5417680d1120e0eac43b4db1916e31dc6cdc1f704b933be3478ef29643150c5e3463d8272175c31e8d9b18a529865308312950f0bec5434ae9804e373a557c38b05921c62539c5370a22145c26e84e1086a252a4b5c5e10fb626b44df82091c551d6e2e481a31ea10f1e1e38cef1aa11b465f48efc8d970e8c384469f8d3e3c9225ec2ed04020e5418643c78b461c5a1a8c2f706d62aba116c4330b1215644dc89ad0a2e1a2c34884df12d5078e4a78bdb03c60e1c1638294830b3df47c0818506a208b4113435181923e047be88d303e2) (ReplayFast.packedGroup 6 0x30ec56589c31745042e4cc81070abe269c49881d5107e2c1448c86c102160f746588e6892330d6c47386f512311ae61ad88e71332041c49881d50ab626942c485d31356269c011870712be127c29f84cf1dfa243c056835318222402236c46d130e26940838999126207542c48ddd134d11b62b2899f020e26642aa835b11ce24c409c89a70d8a11b4480895f06b2325a2b2c999020e24c40ea86b9132215544d28f23134e2c5c6078aa707e615925bbc54517f92c5e08389990aaa24c40ea835b11ce20fc4d385a50d8a2a9c2e8890107922a541ac8943014e343a35cc6b9130e2694566c1071332156c49881d50b1226e42e686910d1639a42d189a69233243c48046b98a32114c27586b912be2464455835b11ce25d61b1853b129304e471a49199332041c2af893103aa0d6c1bd80610cca288c23c847b02be02d401884cb020629341db89a48d730a74498835b11ce20fc48c894906b224044d28e7d0d72269a4a4c35b11ce14e409c8b12923314e41ad88e7027222ac1b18bfc8d73041c498837b133207541ad883f18762b2c4e18c1117461ae2433c26b068d20f61b18a648d7b0dec1d18a11080e0b941e8441186e238721e3c0f31c65042e24883c6820f269408386bd130d041e4d2810710ce24c4782835b11ce042c79f8f231ea5042e4338931020e0d6c47389990b22222c5b589190746042c2a48f24821715944cc41079332219c2a4835b11ce035478281390efa1eec37f89ab0cb22ecc4558c8f020e15dc2bf856509f239a4382841f1599041e43385491e0a1df43ab810712620d6c47381390dfe1964455836f120203544cc89ab1c7a222c08589a71e462ecc32b87750f7e25d441e8e2f0e1624641ff8c8d13223d043938f35021a0f2c04b8410820f0d6c4738f0510ce04e408388ab129237144c349498d7a2692083c9a5020e1af61ad88e71e0a266409c89a70046397c49d8bb30dfd1ae64cc883f17420b741fa89a70e0e16a4625871c820f261c79f8867126215241ad88e701aa3c144cc81391eaa07c410a88c9134a3c8c37f8ae71c7a1ae435e8bb30efa1dec647888b0f761dc415082a500d601b403781071cd2178c3458707162e36ea083c93113320d6c4738975129220f42b1857f020e2dda7aac8670a920d6c4738f0502721bfc5d989a51e7e269c7918867126215241ad88e701aa3c144cc883f0cca357454a8aa7132213547aa85770aca2e8c5ba83a3159623b27aac99910ce24c471e888b134e323c1ad88e701aa38bc38389190d162dac734877d078e1eec36a8a25083e182a7a9cc7b16ef38bc48c45c593320ed46e58b770b893cfe433854906b6239c792cf0502723e0a2e2c5c50e153c8e4cc83930aca333a782c86706b60d944734ebd80c204745cc8a5d1d252b2e37a8aca9cf3141c286815e97c30f545f087089b970ed46e541459d26051452e4e758aba3af2733c06106f60a02717c3a30e152e662ab8b989ae7103420382e307a1333e1c9870a99870dec5084bd78de62a545eb4bcb876e2f2a620c3a31ac130761d083cf1c5d2f5602a8d72977709047aa47cd89ba1544288435b86b624c20edc089011e076a1adc99906b60dd445589a519862404374837710ce0d4c32c8c41183915962c6857f1b6639a2208c74708221f342b2410b821606d409a4ad587aa2a9a1adcbbb06b511b62d286f3107e07545cd8ddd0ba22a5467e849d08da39a23fbc6d50e3517162bf8e6886b7333c4cf835b148628045ea8ad486b717144c387f71156330c480835b0dd237162a48e348fef333c4cf8a430b8a330c4808b3319ae0bf43fb8da30c6a199460f8b269a933de46154ccf9332269466189010b8a0d7c3748c410c96307659b898695ab307419445c58b8a219a55ec087014a37122e2cad5157a28d46a488ab0b8a330c48086e906ba194c4cc81d5199e261c37f853b0a8a26444af81d5081a0b044f9883f01222e6c2d289a69abf14dc37f4d499492357c3fb4bc58dd20d745e24ccf9986352407a832906461b7c17d87f7004a340c6c0887a95ab333c4cf45c595aa267c2e28867199f28d466745c58b8a261c2038cc3120226642a4883f13be0d7c374840505ba22ac71ac6590dfd37ce17c8b3295ab2b5441f8407080a2e840e1899895ab101c6f9886703aa266255eca3518522af456a4df38b8a261c4558cc31202376e1ad86e91bab15245e24d858de61c626bdc65314c91716203883f140235ec19483230dbe0bec78d85150a2617144cc4d7b9a92280420380fd01f603d43fb8c29080a26940548c4103b6023c1734d49940229243fb821719e303f41944ccf97aa290c56a4cc392620da441f89a50762350c4d34c418b12285a61dc40d080e0f645d04c1d81fa1fda5ddc3b113492d060788f0b08e91b1608e85550b4a14b43628450962303845dd4a8189be14145404ae986da0bdc007811518820d2a56ac32901e21fda55ec21d04161fda200c50f0d9239ec26f8400953b16742088522951b37bc3644a818db613847a9841a94e70f244174a638cba152c37f4a2d80c2198c13e479f8bc22c423b1c0610aa20dcc37d811d103e29bc516815a8e6719943cf45718ae22d02016c02d094e110a0cbcbdf14f22662041c10d01aa0bac09c87b30f7a274c3df877f0e6637cc19a8b91062204dc09a81970576307400d80970e82)) (q (ReplayFast.packedGroup 6 0xc54041078006041a670c0031edd08b6001822c8d83000c3604cdd80063c6a0e6c003039928460018a1099a7000c7a74af180062bc2664c0031a1532fe0018f1e9943000c7734aff80062bfa64fc0031e412b360018acc8e77000c39d4b6380062d8a64dc0031b112a2e0018a8a9453000c5144c9180063a4a646c0031d0d270e00189c298df000c6a14c61800634724c3c003130d257e001895e8e3f000c38f4c5d8006381a480c00312012e860018ba09897000c6cb4adb80062b6a1a7c003069d30f60018da49847000c6c34c1580063592607c0031a4d06ee00181ba981b000c65f4beb800633825edc003193d2f0e0018c14904f000c4134bb38006334a5d5c00318dd1d16001874491e3000c4784b4d80062d3220bc003082d1076001841c891b000c2464a678006299a247c003091d106e001841a890f000c2434937800624da145c00305152e8e0018baa94af000c52b4b9d80062e725cdc00317852aae0018aaa952b000c54a4a8f80062a3a3d3c0030f4d2b7e0018ade93bf000c4ef4a9780062a5a1e8c00307a1289e0018a268123000c0484b978a7e2c2a5c7c35d192d2e1e170811d06e235025bec0030b4a2a9c5cd8a9496b30d544e34b3f8b123dea592c39b1c452c5e32e8f7295d30e9c38545b38df62c7c08e85550b651e6669f85308c2318443cc46c58c221b124b5c61115d10b2630882c8820f25ac083475b8eb6041a3cfc79f020d2abe3088aae945b28b408341e383c6041a582c61118952bc67a6810695db3d8c0834ad59e7a041a569cda1020d17b630885ec959b39dc0834ac79aee041a544ce99020d2a1659f810694fb36bc0834a79950a041a53accc9020d296e53e810694a73b4c0834a47987a041a51ecd4b020d28ce683810694533a840834a218c22393a4ffc9ff020d1bf637e8106942b39540834a059afa041a4f0cc23020d272675181069387294c08349ab97b6041a4d3ce61020d26967418106933f342408349999c8a041a4c8cb59020d261e70d810692bf29d408348099012041a4a7c6111429252e6ff81068fdf1fbc083493195da041a48ccdd7020d190e3088642920328cc08348e7970e041a464cac7020d22ae66e810690bb296c08348479ab2041a421c61119f920ee6068106906f2a2408348339a8a041a413cad3020d2096650810690473184083481b9922041a40bcc9b020d203e62e81068fb7253c08347a993c2041a37ccb8f020d1bde5be81068de31f6c08346af95e2041a355c825020d1aa653c8106849b09340834247848e041a311c623020d090e12181068497092c083444d889a041a310c621020d1a9635481068d471a8c08346258c4a041a335c6a5020d17a62f481068493092408346698de2041a333c6f7020d198633081068cc7198c083465f8df2041a319c65f020d18be30887a884a7184412942518c220942316c6110d55095630882548c5718cc08346298c5a041a30ec62b020d179e31781068bc318a408345c58c2226aa2b2c6110d5d124e30e810688a7179c08344518bc2041a1adc61108a5022e3088668808b184433340438c221142020c6110cd500fe1ea8d848007000c421400d85f20e74523400b85d60d644f182011bc5000e001800b001a15943f6835b008a010c045803f1046285c40d82eb06b21f4c741810700821a3c345881710760e6c236c9e3011b27346d440418e0e00fe001800b001a2004006800b000620dc2c4880b0aee022c2b287ed06b6011402180410fa63a0c083863f011a206c1758359007e29944198ad50b4a2424236852d072e2172046c08b008a010c006800300161f4c74181070c7e20dc2c4880b06b61ba41d889b70b8a19fc345853b107602341a9835f101e2e5c7a38826811b14ec046408b801a000c005808b002a15fc2c68492811b2c941ad408b908e208c50b88370aca022c005870b0e0e0e4c1d1816f011a0f241f983f71192124c455849f0e26173a464c81b0006002c00685650fda0d6c19585a313922d9c0a48beb101d22ae411870b011a0fdc38383a306b6285c40d8359106e0cac2498f4b093e20ec2e98537147102364118a17103620dc001800b001a15943f6803f06b60d643858393138e1dec4e583b5102e1c1c1d1832b154e02343788d5109263d2c24f883b147214dc510894a811b023408386ab1b521c7441d85a3191e124a2b2c00d0006002c00a85650b22210a445c35f1619159642185650e1520fe29d8a388acb1594421481d8c8e243a042c409080e0b7c1bf403f819202340458085007e010406d80d11452203c2ad8a3c902b0e5c76c46b98e3a1bc416445c590660034001800b0fa616942e244a18942133a236c0450082134c26a846d1065185e11b86168b8b20cc022800d0006010400587d30de6272429a87170dbe3cea2b2c00d0006002c1db880088db1bcc29a435b903a0d6c37a884686b70034001800b002a0034001800b0fa62074411835b07b6206c7268aa702720d4c1b78371129638d440a435b903a000c20983691b05042e32386fe820f24c408388c90b8a2692083c9a506b6239c083810b130e036c44589991c7a24c2085c107019226644d28acd140a1ae44c84107934a11b44c885650d72261c29d835b11ce267c100829d1332041c49881d5107e26ac4d38d4912be042c2c88a6506a60d641b189011156) (ReplayFast.packedGroup 6 0x2e8a0a7c14f0a1e08ae29b855d172a256a0a7c6d709c21b6c0a786570c96256c4cb81cd8aba07320a7c4dd09c21b6c4878537136234e40e68e59110e265c00a839b0d0a23dc005899d0d462b4a04dc92d118a053c36b84e109ba1c3404d8487078e03cc02a85370aba256c32b822b06f605142d8c155023216c435b409b89160dec43c89970c961a1404d88f711fa249e3a58b0091ef243c00586631361026e34288f7013623f4095800b011e06ac0d68ad30e361ab204dc37b04822c041a783d717462a4c648809b014e2e4a47bc37b14de23dc47e470d87260e6c3868887095a03bc6fd48f786b21a141bd8a39001614dc4d88ad300c22ae441acc9102b9053e1bd830b0a1e145429b855d0282038c0a780f3090e21e470688351496243c5d088fd07b2296243cc69104121b2241ac635008a28f4115481f8bd2204e32f83010dc11f6e038877993361de46f48c3912591de66e5892c8ec71d8c021881e8c270bb41cb830c8b5f1bd46cc45ad875627e2225c5371df908ae48788fc83b7194477e41bb820a1c0203bce15110d01c64968077114e01c41b28983027237120d9c3d1071901de0388365130604e44cd81b311fa0bac4ce807707920f540dd8f1111ee1dd44c689d306622cdc11886570c7e192c4ad86af132d06ee48a8365027221e42d6407785d60d942a480d5027220d44b6822b138e0e4c03b898d01062ef42bb870a80ef0d9406a813905d608ac4e3839314da07c409686f31b0a1c6c2d785ab174206ec20486a703b639c42258077124e265a115c22b131a2cdc37986350c7e192c38d89ab132e16ac68e41bb86ca04e41c984090376221c1cd88c51d5216b64cb82bd8c962cda115c10d0a921dd44e987bf10260cd45c88b370c2619a20d9c0711306266c0e2899d07b606cc16e822a83670dbc1b2854901aa04e4202840b072606cc616877d0eae04d459b81050c7e09241a3422b9a120dbc5d083d9133a2b2c0d683470b5a09220e2c36f05d20bb448a83a3079e0e2c11780031ac20af456d40719336218c03888a7038a0b7411588fd1a1228a44ce85ad94d218b45828d6f0e0d08ae0e28ba105ba0b9409c8359133a0f7c5eb8c170dfe18d431f864b0cd226ac4cb871b0b5a34720e2c37b130604e45e584c7110e245406d81c505da08ac47e83591db21dd43bd89d31396267439f8b790816231464888470c7e36a458686ff132e256c60b80610cca2ae46c2473f86b20dec09c83c912860cc4082823107ba2a54648805b02ba09fc29b86351df908ae263891505da0dec5e58887038a260c06d822b0e7e102c3a5c3db13391cfe1bd8139192229741228105023a050c13b898d03e2135418987750f7e147c2ce86b795962672263c3a319850c465d1840a84570dec60b8d0717bd07161c98397142224520cbc39b1d8905ae33f86ca80e3266c03881fd03ee265c75488c480e319641b1825710c6260c09c899b133a1bfc60b8bdf0de601c41ed8371023a2c641a386df060228ec12888c880e3260c09c865906c6218c37f8bdf182e23f4038888701b62d543bd872f02d6265c75488c51a9608c411b86ae82d70d8c32c898302d61f7c09c86ff0a8a14ec44380db16aa1dec39781c50eea274c60b86f317be14dc3f5830b0bde0c44423882519222f5c530805d032e1c6c2d58e71098e08ac01684a50862128c05781030e1e0ff40af419785d61bcc5ef853702720f24198882f046204140cb87ef0db61c54315431195d61adc766422b908e20945eb805d08e9071624584911ade02544cb816d118a38c4739416d9a9636a4118882513490256345870680e323f409c865906c6260c43186ff182e1bcc1db8a9f00e202546d98996812b23f4175853b0a8a0d8c09c80950eea1dec4e9872f17c20f242fa833108a61a8c41282310c550256248848b11fa0bac29d854502d61f7c1b1825702da29b4186891509de0e545358e3108a61a8c41287db03d218aa038c3b7027219641b1898310c605ac37f8c170fbe112c4cb822b16aa1dec3978983076e112c4cb865910c605ac3ef81c50d0a17dc21382d702720d8c37f8c17045605e417585450622098c3bc801d012a0134038873f0e71112e7788e8d0e150c4654f83b7130604e432c836302d61bfc5ef8c170a76151429b87df038a0b5c1ca8da90d0a098c48a8847104a17dc02383d517ae107c23a80ad081107161db81390cb20d8c37f8c17118a0714752844b0e1507161db86f3161239c42c285ab038a2a5438d422b8de614ec2a28537019213bc5848a6b1ce220944b9416b86c60c2c3bf876d02da24541768af706220c3446280c901b60e4c43c88871d4e265c54f8b0911fa08ac7388585031a07140b58b9a8457095c3478be1152a01cc3a5822b03112f8620489ab05a62baa0b6c3a31d4e23f453680c901b6221c54f8b0902da2f847384d4b85ae366a6a2c119068d350e1b98a849a7f0dcc1248a2c9a4f04640484d1d95aa39c2687c397062521e61c98395145e2312394c0f50f990d5622386eb1722363c52742b98f7e1f8443c4199880e0afc0cf80a90121026611b835505d604e419a8e1703322bac70c82b901321ca2685c2e517252d261bb8b489877137433386e08007000c61d4d09800639f235ec0030d79341e0018ebc828b000c0a24cfd800635ca661c00319852f5e0018bd69503))) (q (q (ReplayFast.packedGroup 6 0x260c50080151d5603f421a8b60811b01c4471837513360ec403bcc6f133901c64cd80710fb601dc24484910b06137c046835306b20d941b188fd10c6229c04d899f125a053421e8c0d125a26745348cab160a1c1a046c5830e0e0234496848909221a6426f858305a208bc29b89af16da27b44ce8e2f028d08be0468491114e122434c822f1df90d1654a8f4301210b46453848909221a6411782d112b63dcc43142d189be160c09c8d5f135908be26f86350c7e195c228895b137e29c42198209159e005405c86e10cd226720b6cefd0bee14dc69e408d89be160c2488489125a1964046809b133a38bc54d8efd0a6e26bc4f681478b563d6c3798ac10e3502362c18491091204e4115808d01371a64383408d89be160c09c89ad0a6e38d203bc7db118a01c409c899b0136218c1b2807711fa02344538147045e114c0b689970d1608ac3198ab28457256c49c8bfc82db2314453886306ca194c115841f05a21654443839b174a243c7ba877b0a86267439789cb02d908be04688a711fa218c1b281391bd239c4117899705a2107c11542d190c60d941688b21131a153c68642d192722f1a117c4390d2220dc411863512721bfa046c8fd125a2674431836502722a6c443839b01a2271c3bd89cb011a1bfc31a863f0c96265c56a86ab1ce1023643185371272251c2a5854309ba06bc0468da90a121c32046c663104a1ea203bc86306ca2314496813900ee229c04689470dfe18d41b7899d0c7e192c37a83db14d209245768997150a19543128af4838b0dbc1d18c41079e08bc20382dd15b5023637d851906de218c1b28139011a1bfc4ce86350c7e195c1ed882515d9023626e836f10c60d9429b8939035e24044ce81c51a1229a463788870ce60e4c0688db9061e02344cb407790c60d9409c80770dbe0bfc1808303122a005458b8e35128e256c21a8af70ef6272c39782570a32153c0d78513005e39ec4cb895302da267203bc92d0e9607dc43183650272196416b80770ef61cbc61986ff12b6267429b89470dea137431381af9bd239aa04dc7db133601c4168892d06e2026c4538363118a04e432c80770ef606bc39789cb1b52352c37f89970462267429b86f507b60d2436f830106062b2400a407795ee01dc48a82e907460f3c365870b176237a2168c7db118a266c038809b114e0d8c47e82eb00ee266c03887db0136229c0a3892d035f231409c88a706c606bc48a83950ef61dc439781f70616196416b8d4b0dfe098c118899d0a6e011c334884719220b4438487071bd21adc35189a507e6362c38b852902b90b46462867f05420a0c1688de91ce227b425283c71cca005428782270bd21b7c0f742d18cd2114c3458673134a362c38b861d0a521374354866c835f0e8c3858de9133a0f5435b414785d61f6c4628363133601c432382371a960d8c3b389b300ef2bdc4f28915073601da04dc8c5125a04e404d841f028e39c4736822d0876129c24d8997040206bc11588fc835f256c328841f181a06bc2eb8a6b0ec61f543ee898d13621f843d284470c2a1ad422b41af9452209c0e88b92828f026c20f892d06f623140d7845305a223f451482490cbe358c48a82ed072a0d144cb8b8104021a142fb87df0efe0c4c0648147102628cc1818c0d099b33746c9414786f61b7c27e81471e0e209a1a2c65f0492267c270893085a324b420f822b132e1aac4ce422b85d60d64100864b0d0a17dc3ef877f13c60e4c1cd8a07110d06be04d88c5045623f40d783930736221c2ca80ef07a62a7c0c8818d18b60b1405e8061154508ae49683450a1a141c28082d10e1208ac28085070bc62b2460686e10dea2672115c5010a0e14341bd8f171cf232441fb822b13390b461bd868b0ce619dc3828f170006354c6488ba107ae09141684345925a1c1c3398a69133906be46285090e0e231428484ff01361404283850d118a1424195892d06f606bc4ce822b1922318473c840b13aa09bc13a8eec8457023c3538d851d2106be1bd870907ee39e402d8a951339026e462892d013637a42ca888707360d1447e8359045613441e484cd0a12219c48784fb008626c426e85130192250c08286cb126e14c40d786f319120fc2433c6450c72256c386cdb9132d133646284d11bd216541a288fd0456164c1bd899d0d4619a454a8d8b05ca07444c884cd17ed13466f484d10d6f26ac4ce44d19bd21654443839b068a23f411584d1121e0d6428484ff1362137428980c901c603cc4e380150ef6272c2d88da9132d16c61048e7a8a1319fc345800b132d13fe2ca8887073637a427dcdb9132e1a1400544d18c6a195c4ad806108fa2b8c268434586f60d1428481450e96102c5d0811910ce05521a2c1771bd20dec28980e301e600542f583010dc213ec1eb8ba3068a324402d815c89f70dec52c811902762e84205417786f61b7c36b84fb0a06051c0af805b029f2e8c54741478dae1b7c64881d107ae2a3a04dc92d118a0dec04d8e71029e23f40a686d709c2051c2ae8e59124e00520a3c14d09c21b5c1bd84cd028e145c69c80f3002a1adc09d8a6e828f137426684e10dae0dec27f81450b62005435b8a6f04820edc6b58177028e0d3c13b45b186f601542d846b786f601ec00a8d0b17462c020a6c37b0a1e14542ae814d01c603cc0778141099a01ec00a8a591a16) (ReplayFast.packedGroup 6 0x249425a8955004625944be816b0272211c325881d0f42216a40ec9df004625944be84b309620dec2af806116fa1b040af89690aee032467a44b582d612c42578455103a227c00a8657124a12d44b2854510c6216c4bc8cd9117a219c43c89711e92108c6284879924a05ac00a897912fa12d44b28847103a227c431885b19b222f40ea86bd121a0e542a2845502720c2c71e887f01b621e42278e0314fa1f2447a877f175921e66ee89e1023a2852433c67f0d0a25c43308451191e3402431c4b512ca195c3f8c1390f430d9459b44b5924a195c00a881d113e05ac25a84af0272219c33f897d12f219a42c4884713be3d644b4853f0f421afc16987f110b61fee1b286fe8fe3277c7ac837b0ab627b46078c111b8d1e864be801512f21624492816b108e277c7ac89690a7e1c2c1d1890d153621fc32b84b1095e04e43f887fb0fea1efc3bf87a116d6115c42d841f10c5219e00a89b912f1207609c83630cba207437f4863896612c42ad8b3f0b1225a475b850e903b04e41b18a6310b614fc2a2801512ca25f44b4892512f2075443346c58ef61e8c35f463d93ba3154766463b8bae18ec409425b8d9a204a0b5c015124a05ac431885a80770e541cd8979121a00ec43f416b8c7e18f40b585d712e212d425881390d8a23d412d837b113e08dc30d87eb0eda352c45e8ea912f1096e36288f503aa25f431f863d02d6175c4b886cd04b6023c04385a907be1c742058407160a1c6c5538969103a21e4104821b04de3bf43c885370226057243cc4b3095e30246de841f0cca255429f8b7a903b0b9c1da897884b718fc31e816b0d9e096c205840717422d341c9889f117a1dae11b873f977214963b58d4a84b7096c082863d12fa05ac36686cf096612d4258813907920f743a6882f113e1e0c3c48ba113661ebc20685250dfe0e4c4b48537138e0324646425b8c7a25f40b586cf096a12c412d83c9152a1d3444f8ba11b8610340648393061e250439f425b8c7a102c20382d317422d341c9889f117a207411b81f70a6e096a362c1d512fa18fc31e816b0d9a1b3c25984b102720f6c1b88c11080e0b4c1c98887113e2fc45a688bd177207dc4bc87750ef61b143df872f12d214941318879020a011c5118954910f0f6c5cf85a9174118f64be835306c60d941ac889f10b623d449283db173e00540ea85a91742304227dc39b13c505ae09c816b12e218e440987e30fae1fac3b684b5096236a443188bd10b625e44be8925002a0ed466c8ea7113e2ea447a81fd0c7a1aec575416b924a04e431f88130fc21fc43f5877f096a12bc27d889f06c625e475488bd05ae2bdc35f816b121913ee431885b09f619944aa801512fa218c42d813903aa221c47a835910f225e2443c1d506f61bd4608826d069d21e65868b9712ca25a4433c5891eb1218e31f813906ca209459b8955002a2594011897889f704e431f88130fd61dfc1bd886311ea0d6417586ff12f200544be85371d52075445e86bd121a0e5418780c909f6057c54a8061154e25545cb896890c7218c5d0897d17e20052431c37b17762f543c8811506062ab44be48258a962c2a409c4b1096a18523edcded0e161a3c5c6446388c61174289477988661574513476386ee31923a5c4d517691c366488245160e297235bc2df075a276235ac19d1831189e333844d1a31189617f83e30dea2aba2d5c3031c4914c632f8d628a530bdc1b483248a1309441a4450785f6081c1ba832489ff090c51644fd8cca2be227dc1d11e0d134615f8e40894f0744413443b85ee0db452e8dc319222e8c5b2815484b705740ac80470192096c3b58314878f198c030898685a310cc0308ca11cea082410d835b14ce1374117c0e30a2508a62f2841c83f710cc6598a090a29062622886e0813f04644f4409b99ba144a046c50b064901de0fc8c2a80e3339c58e401580e2238c04688a7002a218c11489830cb2266c49683b1013623f41b4807681370d9c59c4015933601c4471892d07620ddc51a8015118a2a0c1e34015845e24b400a8997133601c447183b1146a0ddc1688229011a229c14e899d0e1231bc6f6869911fa35bc65d80ed153e07ec62589ab152e027c0c44015933601c447183b106ee28d4521801501363ba21e3c09b1ca10b46496807111c6285c4cd422f811a229c4cd807111c624b41d8835306ba01dc47e422b86ce2cda114c08d114e01c4471899b125a0ec41178c7111fa0d7438587091bda37a42c186750d16372c7188997197608ac1bb8a351692283c19486df05f6337411485131a061544227866d14a508ae4cd807111c624b41d887090e1637a4345808d1bda160c453822f18e223f44cb8e3106ba32ec33986750dd208ac4ce89ab0cd20f7c6c584dd0a9e1aa461d82fd024908be4cd807111c624b41d8808d114e03d4793886305f60d9c3bc88c50e161c246f485030d1619cc4cb899d14d21bdc65d88fc829b1134530414786da0bdc78a408d925a266c03888e307620dd4705814d011a026e03888e301e23b8a046c08d11fa1ba403888e313360ec41ba8e0b028e0534649817910c60d7c117899716660bf40808da30c6a026a117c07111c6266c1d883751c16023447e86e910c60d7c325809a829b01c4471837513360ec4191832905fa3aaa0a3ca01002a3aac678409b90c61bfc59b85371272)) (q (ReplayFast.packedGroup 6 0x5740af8105063e242c19c47358e6a24a41d889888e6b261449489d50e6a228c1ba898b11fb0f7c54a8ba103ae10323c2cba303ae000a3b4c0f7184a3a6a39ac9851252275439a835d11f20f6c4c547359362230416b81f913aa0f243258685105a24f44c583db152a23e404982f30dd232ec3348989136e25c44bc866f0ce61c5c2d289810e6a1da43c287d904c60ccc2fb801d022223f239ac39905e607e43c7876f054a0a84037806d050e0a144ec8cbd0d8e1c0c62688f70e6a1f524ecc16302ca24024eac9ab114627541a98367080e075442f49d59312262c4db89710a3a19cc53488f893570dd4202840703862e8228ec9b1118225c44d58cbb0a3a228a4ddc36918ea101420381cf038633445d089d08b37128c2cd49b9835a17324c3c5a50a550ad61dd8708855f0ad4157809d130d26c64d88988930f06844c349b187761c244c486970d1e20ac1dd89af8afe1c2a4d2c5f3158a175449c499d889a19b24cdc667089a15aa4cbc5530b911ae638d86b9071526360e181d7012125c63858ded12e1026632f8098930f0b1c04849838de6169438d43d1873e33f420281d707a125f62a1898092f3174438549738afe163461749718afe20aa12dc55f023a1abc226852d049a096a4b6c4330b16356a04fc087013d25a608e837103aa05745c3805d17462c624b2c0f506ee05624adc0f506ee3b1c0af8e8f16c1255626f857d1359254e3298efc8fd303443f44947835a16d249cc2f70cbe1b82490c6f312411eb61d887ac82cf044c0b381b0925b1f344f68dce924f39942ac80950b92168c7794925812a3cda48ac4d50a7213ca486c6070c12107c0f88b1509f1026608a8cc0807700ec04c40838076020a480c03b1375105601d841491fb00ec76744498076112211ac03b046901d601d807491ef00ec506472180761c823cbc03b0f2d121601d84848e5700ec395474780761d1a3a1c03b0e85177e01d85de8e8300ec3a048f583c20942471c005001e089246dca7d04922cac22748c58cae227245ec35f14c9229e1d88c74913f0d7437f488781b623e242dc08f13e520e659b8854902705e407f481186ca3bf23f4c36105ae07dc6748b248f5f2ea477e4791802639ba322c4cb08e918ee203840d07b22d322b7c56f0dc115ce2b986e08a47192c532451d86ea0ec44db8405080e0b7456f8b050e3900ee01d89788967070c04844b18aa601840ea815d0816046c5d044af8996075c00a44838aa614aa240c2f70cc208645998a8904920fd413c447f84323b9212dc5570b4e024465284cb08f505ae0ea8158826313745a540ab8c661144559407d8b9a02ac2e4403b924a00ec0b588db076201f44be89b70b4a1e443398a188103085c07887ac80ff156450b407d92d204c44aa807f00fa00ec0b588db0a7625942ac8a17124901f601d86eb096612c403e87e30fd21f5c3d78d110a3a259426986cd096a15644d687070a1e347c4b8407f8c7e00ea03ec03b0906120423f808100fe01f440985d71072249401d816b04b6236a098c03b12d21bac0b588db0906120423f808100fe01f409887c50e9e18ec41c892504b70ec440889b6826312bc01d864512d214fc258825b0f3a115c20f845b0dd612cc291888710b604c44114887807625a4375816b11b612cc25888671a22134c4b280f5110d096e37584b30f7e1f8412d8866910f156c28948118d161e4201dc9250076236c1d8887912ca0ec4241848108fe020403f807d096612c44be8709142e19a43c885770b2219cc4d589a710221c5c54a88f50b1216942dc86e912d214ec67a80d310b60ddc51a8abd08191e463858ded0afe1e4243fc5a50e2d21e62ac870a86af157c0ea85c681070d5c0414149861605223a9c3570ea517d60fe85f48e1b0dec38642d18aba0b420d7c4b5035d219e3758bd8820f198408348238dd62e5a35ac1a10d6905362ab814c903b074468547a986e2341a001c36f00051b061ab8f108ba7157472c45d18ab2392a00ac5d10029172e2e580148b9f173c00a45cd8b9a00522e4c5c90029171e2e9801483a7074c00a41d783ae00520dec1bd002907060e080148387070c00a45a18b4200522c0c581002915fe2bf80148afb15f400a41d583aa00522dfc5bf002915362a680148aab155400a45538aa600522afc55f002916f62de80148b87171c00a45c18b860052264c4c9002916ee2e080148997132c00a45b98b7600522dbc5b90029169e2d380148b5316a400a45a38b4600522d2c5a50029161e2c380148b1b163400a44c5898a00522c5c58b002916462c880148b1316dc00a455b8ab600522acc5890029073e0e78014896b156400a403b8d8200ec44f8363096a25540b58139002a24943d4863512fa19a442389df103a16342bf87910d46299438b85a512d11ea60b584b512aa0054360803b113e0d8c09c865912fa211c4ef881d0b1a29944b4857f0f2211343d4481d9abe2f0a360c4b512aa2594011c02300291aae3488822807705ac40e8a79117a12d44aa80150076219c492801512fa211c3558c8f0d8215fc3c8c013002200243c84867896a255425984b1027214dc2af85530ab2216c4b4896506ca03546888cf5124a1f242bb877f1c5e31ec486481d903a0052431c667089a179a40ec4b512aa25f40118965103a152429d885b12d22df4492481d92e2) (q (ReplayFast.packedGroup 6 0x2e84048827f06822b8a135c26b088613d40bb87a906b6157423a81d509962e8c1a7420586e6081227ac55d08d213d2109c2ed042513d61b981d51cf2171a221c373004209ac3d4866509ea0754502855f0b6604646068469005a110c40e84890946359c2da85ca8b670dcc0bb802104d61ea427a835b03aa28142af811508ea202c26581e51ace262a27ac02f03aa2a9a135c02102ee09ac2d984f5004205dc2fc880a8b670dcc1e3c303022a2ab44c5426b804209c41e385b304d61a863e983db16e117e610480448b6705dc01084f58436011222dc1d515f509ae010820904d50f1e08a80e3033509ae0228176840b297441a419b86e629746488154829f0bb4687407580420dcc133805b17460d1a010c0210b661c341b9826b02ba0f1c2aa8994804309ac1b985b3078e1c340ae855b131613541b985b30e1a2814135800302ee053c1e3875b02aa057429b855b040a0fd414080450c6a2e8c0498343079e0f2437580c9048208c41c9812d04ae1214422895112c623ac4f0891d088e0bb444789a90e8a23340cd87750f3a1ecc189891509ea125c01085770af2107c3838e7b0bf21a443cd856f0b9e12fc22d804b0e721cf43cb80750bba1b4c338419b888e1bac3c687bf0fc20ae443386190c36066c36386a107061cac0b287d0840b0324118840b069609b410289a3131634ac4b142058daa0812135c75b0b660dcc02d826b06212816030855f02b91c363ad82450e191d6e2d9800306e62d945d083f51a891c3608c834115c602422d9ca7b0e190d3e1b9834f08150f1e0a78d6707b62b8a1a7cd55174108167568dd2829f0dcc102814f04ee1c3419e840a842f26240798806829f1b645d083d9042e053a139c0311819085e5d085a90e35053e5d081bf040a0dcc08c815501921b641a7826d05be0bfc17b82e90dba05dc0a780310c1623ac48e89a3119a084e1ca8b44829f1b64172814e840b1b64102826b069d08161b98b4a82ef09245148b6514520dcc0bb805b04e6281441341778492197c1b98b7d011205dc17b8a890876081c10b8af307b62de20bbcb7d03a202244af82490cbe0dcc2d98d4315e60d341ed8115042608142f4875b0d5a124433983c702ee2e025c6c3c500052e06298837300060f140778afb8ab6057a0bbc65f146605dc38343c789d2207a109c24906e616cc5798d4307b6197c1a6811516fa0744044895f03e228a429883c716f200bc01582131136057c5c086ad09222bec2ad85c10316268c44788eb12c626544c588cd170f036c6a44b8183a20dcc0af895f0492197c404845309921a642e0870713512de6247841d0d5a20222d9cb7d03a2021c1b986df06060c045bc811d139205541ed802f0caa12342d94b7986020c0c36e8b7d03a20224124865f06e620245bc83db067e1ab40aa802f091d2df65d18b7896f707c4064802f06261ffa5bcca2916e30dcc0ea840a96cb0dcc13b8b4b8e1a2d2602d831081ff0d644a1405980b2018407f4b3f88a619cc61d8808967b14dc25a8e0d1df9261e2a684dd0de6261a0fdc66503f52c860e981c101212c761ad895e962f138420d4b15853a0f02585c4cb01212aae38b871b173a2aac1678f44960f169457a8b9d13052bd60e984cb00292bb626585c6921b04e459e890c95d7197477e4adf8b9a157c2674a6d8ab629b456dc4cf0b912b3e5558982886b138421a841a957317a412188629567218c3f78231020a283a4f6c55b0ab227b2557c35d08bd1fb61bb83b1146e21b470587ed1df603c43d64aa78abe2f92283c1d50ab603d464d815f0a0e292440680550fd92a8e26d810f0a3d29ee16e8c9094db15744d64a6b943e21541ba884a89fb086c27e4a6388a2182252dc3a71901296646f884f1126236473a88e4949301842ae815e944f085c3d64a2381d203f4243497f985225fa50cc86d06de31bc447478586de000c3c281c3174210124bfca010fda087467847378e421cda326c4d5088e1932298c36f049214c227bc2fd12fd07fe06c842909ee07fa50acc9102bd1f6e3ed8708942328dc6328c290fa5283e09c8b70941b1b7c17e879892a70d8c4a94a098792385a4f9c139166d26ee3328a7089db001400780e9193e145425a8440890b26a449a848509da27cc1d88e1f14f61e144dd49f386ea0ec44f94485890a262c49a837513e60ec44d449f3940229246b88cf10fa527a626e8994890b13b44358549090a268c49a89f7135125c62bf879a8bb70afc12a4485920a13b4435835f16522ac2000c5450ca2108c2f88de10bee327436685db003e033c27880010af215ec24244ed926a26a41d88e2c89b327043eb84f109f2135c26c80d909da07d448044158be2036406784148877038408a843a829f25c40a7447f86f211fa4f0c0eb01be1f4a4efc9950ab2137466349d58ab21c1a4b8c30106061f4a24dc47b093611e24afc95f022a296a0d4c1a9131224a41d889b70d1625c20f1c68b0e12078c40d49b1948628dc775880a92f30e9c38447358afe163441546b98386169c00a46b58b9a16be24e80148a3b163438341a9930a1cd448885af131623e44bc851d11460be4494800d07aa0dd435c840503522e8228ec35d1316262449483a707aa14722d7c735122226c449483cf06d2358420386b50f4e16bc4c549b18e6a24444bcc39d1251242e1e483f707ea) (ReplayFast.packedGroup 6 0xf742eb8e0f130622441ad89cd19621a640d7822d098a138428b805908e9273636b8b6f0a22107c06485f1139a271a524c98d0b9a171c2d48b0a9477232c4ea8955096d202e40588ba945313742a685109403132c5674955896a25524d7c9af096d278607a85169393164462c497781ea0de4524443b86f2018421d4107896a041a4a8c891019203bc07688b10bea231c27a88ca8beb0f84459835911822d5c5e487750a6e14ec2a285f513a6230c45d882f089a041429685a5119907961db80ed038e0ddc51a8b5d02aa0c8c01281e50f950c162f283050dc12426228869b0c19226e17d8ef4906b243c458480b87c222cc1ac810b0fff1ba4589410b88aa14dc29f854b1186213426e810b1196331c68684dd0872275425b85a100fa29b2085c5591195007e1ae810a8033006400f825e8c2f19940308a0517f609f2085c6e9021511be374861687c322dc2378369116204e41b8884d06de22441a98dc507c111be46687ff116211bc45d865712a11ffe45b86f507b60bdc7ab8aad101606623fcc3b118e117e66528b9888df22dc3fc846f13062332237c89b12121ffc2fc88c30dce0f8445b846f0dfe18d43e084d5106a233437a8acb1eca16742d4851f1a2204142228aad068e0c0c51d87cb0122132c4bb489b9392226a484c909109a17e441a81f1113626cc1f088b7072627242378ae69393272445b4909916e075448489e087b307542af8969080e10341ed83d9174602b457a8dd90b8d278645b87f9080d242645b890912a2272640588b092a317e445b846f1df9242645b8003121117e61f088b70a6e15242fc4835916e1fe441a49098cb2224241ac3e1106a22c444d895110de036c4844951916e0edc4654909906a22c409c88b708de226c1c98909116a0bb418786ff0efa1eec3ba87bf119a22dc565859d0c6a0f844c188c3144a31fc20f8105155a1b74305864b118d242645b83a3119523de1a581998332101244dc8b718de233241ac8b7114e232a1f0c3e1116222dc41a8c871199026e26e86fb17fe026a41ac8b707c222c440588c107c222c445b836918e231d40f0856490170ec446547ff916e1fe61ed88cc87c30f8446643438492198c1a147e7860232d21f0c8c107c222dc4658acb14d227542d184b70ce61a621f0c3e111811f465d083c687c322dc1ed846f0b0e232c53f8e6513aa21e4463849f0c961ea459e85c707fe07541f047a98272357c287475b8b221c1a39ec2311826092239bc54d1a191cae4f6855b0ab20dcc43c83c101de2db42218a9f0dbe15c40af8f291acd1c3626e84e10dae0bdc1b58c23064a03d45a9871e886b10d428b46d3841e329a350c663157117f62f289ba8bf314ec2a2884d118625a445d446f86c60d9423788908b6b165465f457385e622d22b2ca0101fa1f2a27ac3b70e121c2c2c284b78d163c3a259c58315a111be001884c82d7156c0b54443953e156c2c585cc8877199414043e18dbe1b5c27084dd1ed60d2a1e3c3830966102a1c1c1d708150d3e7098e5d0a21048e1b7865f04922e8416e83d91b3e0d1c36e81ad024620245658bd286870dbc1ec8ba317422e1219ec77d0ef61eec4e58ab6862315cc2ba42918d221a2c008426b8b4609962bf85ce840f156c4f6855919ba145a03ac36d05ee01d2102c091194a074c322815d088a2c6a0a1c34105960244652814283470db417b8e7e8097012c2bc873683431b7c36b8a8e82c305940b088f683371b3c363838282ef0bdc563414580b6050e0e9815c805700ac2aa800300560dcc37d811d14de050c400814500aa05740bb811d06e62c644e486df00862c7a0a2c37300aa2e642ab86fb023a066c58c83470dbe091429781a30289066e1b98177896e0684122814583a602420a1c02b0df604741b98303028601845cc81d314a9050e01583731656092427280430aaa2c7a03ac5551d6500ae001892a80430dcc0af802100b60242010c24106020dcc1f082910daa1b5c0f782091e2d000e010800304de0dcc03a81431691000e001811d0aaa0812001c26506e616cc5d0827f004205dc0a28209008a0dcc010802b03aa057c102811504d613ac0a28207176e0dcc0ea815f069e000c5d1818715d90516010802b06e607540af802f040a04540bb835b04ca16cc5d0826b03e233743fc81450fce36d43e3847509960c420a2c26b0a7600840178115020a09941b985b3174209fc27581770dca086410a86650ffe2edc3e587c7183a111c4848b9105da0e543e4877f16f500ae13283730b662e8413f81770042051419e802b08760c0c08a85ab14ba066c1a38aad0daa037c1e785650abe011410a8601052a19f427a8b8c867b0084104826506e616cc5d0827f02ee157c02242699d6223aa015c14504ca0dcc2d98ba104fe05dc01082690622086c015846f008909a613283730b662e84350426580420dcc1228265192209a41a0840a805700ac44d4269848a3244001802103360c7c1e38343067a0f3c1ed802f06e60994134824104d613ac2218a4b13c2008418f8bb701760f1437085fd0bc613d6383858d0afe0042221c24519220dcc3a289a8878f0dcc010824519220994205426b86e609ac2da84f508860f1c405444384d629440108373005e066c08c84428b6b00841b981e115262e842d9c3d91a8913d62ad8a5119220dcc1028d550887)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bbc3bd89cb1472192c2a1816d09ba24aa1c7c2ed07262ee444c88551dde12f4715892f03e207ea19bc8f30006227215ec64b016d08b610485fc82d3281c019410b979e369c42740f78ce618a2019c929006624a40108957004a03dc1db822d130a192c4c588470352237c09c85911abe292207bc929076e08b44c281a911be36a43ef877f097a244407b88a3197623e4312898a81ef24a40d488df076e08b44c28da90fbe1dfc25e89110c6e04e462e837b0dfe217c4c58543142a2602010c021125203dc0858169114606a457588de845b1c2c7788db31c8d05a629b853f0b22073c4c085cd0b4a262a085c0f712520edc08588df06ea1da2085c139076e042c1bd885f153216142cb882b1b663e244c2410b876e30f467d8a95131503de49480338066228c1db836306ba0d9c46f88f910be03b4638403386a624a41db803310be0d943b488de8067000c77088f906b2237a010ca9b02160d4c2ca84550042234c07d83bd168603dc01988568043042c0108eef0ab634e2010cc05004227b47774021804a0af44008eef01de0c2c1a98595066e0d644778c0d045a10e42f28209153e156c1d2802104b20eac2d68169071d0e962ad872b16da1b5c1d2422d88aa3854116433784822e0a15ec41f087a24bc0d987d50fc20af41188eef07a624ac5a7824917050af601380f906a60af477785950ab62db44968cdb02be1b5c52b8348857b001c266422d81de16542218a9f0ab627b42b88f191a71042e50383bd076e234c085885507a624ac0f2c1390a7e2c4a0d9c6510d0a02da085ca07076e0ef446981391f1902de10085f6806700cc4fc84a50c0a110202cc67f02d9009601283e111660d641af835d116221340d988ca804b02dc46080251176232c2a283e111661ba402c8be3118d02de01288bb02160f843ff88b2804b0094465405980b20e4c2b9402580b20e4c012864b0579009605b88c303ca230429d83e11166009441a41e580b20e4c43c4025916e00941bb884d045a26ba012c8b700b20e4c0f283290646226c01283371476213219bc1e500b20e4c65488b7066e2244463865307c222cc1ae80b7199a230a19bc25706ea1eb419182fd1ded079602c8393116e079412b8e0b06ea06cc2b289af1099079605b88c300b20e4c1f088b31122079442682bd0a862f120f2c3e111660d7405b88c300b20e4c45b80f5139a28d446086d31af6231a0f0c35d199906ce02c839303c222da05bc5531196292c46083e111661ba405b884d06be0cdc39d83f11122292c0f2886f016e0cdc2f78059072622dc1f08667089a198c25b88b1072e22d426886a90f3227f400283070366017c51f44d18dbe138c2728ae51db912de226866706ea283419083231dee139431343f19496230405b884d066e0f846ed88b2866f01641c982bd8ae6231a05bc1e510de016405b88b5072e22c445b839306ee0af40ea840c857b07944378059016e22d41cb88b1116e0e4c51a89cd1dee1b4c46383e111660d7412b81f105e60af452582d3066e12dc26883f0896f114c3848ded0d3102de15e8059072622dc27a81e5149601641c988b7016e1c2c38484b7133623343798842816f224443780590726231c2cc88b10e1237b47bf80b68b33230406d85f4857b079452582bc89eb330c277ca7b0d790af61e480590726166446641e580b20e4c45b84f503ca16147bf870e83cb0f844598a4b03ca22c41ac88b709ea231c46086e909de0af442644ef916e071c27788bf12a229561bd8a0492a322dc0e3805907262544584815700ba015c03c8591032122fe02c8393156e29b46f688be89df22dc52581e5116201641c98105023629541bd813f11222c2445f84ef14da2ade2c8870e94db0f243398d85119913be45b84f5118e194c1f088b306b20bac460805907261ba419985f50f061f5c37f84ef0b2230d40e54a55916e071c02c8393081a1c942038ba102be0f244a841e580b20e4c45b89af109a0ddc0e381e501da3a7a525c059072621e446541e1946a3bdc4e6405987c222cc0f088b106b20bac02c88c1116e1ba44668a4b118614ec26a88cb14aa22ec536886f01b62dd42bb86ff0c96231c383863f096e19a442383450b462634556c4cb0b9d29b60f088b100b2230452588c30a760f8445988cb116e13d446383591675295652588c300b2230429d83e1116607845ca88b0949723341f088b303c222c41ac805911821ba452588bb14a315145894a4b916e28562a985a5130612bc54a41e1919601640f089af918222dc1d88573118e0f84459864b0f970d7c59c473b8c722cda2b9c9af0e11079e374835f0c8e2cda0f0c8b7076201641f088b3109a0ddc51a89cd03e23bdc369835d118e292c07680f10f96079c0f081d5081a101c16983c907e22c8c33f86cb0ae60cda1f8c8c107c222cc37488b7076228d44e68ef70da6231c329835d06ee28540ea8407081a0b0437f853b1186157c12b8667089a216c173873b0c5612bc38a83f0949722dc1d8884d00b2230450a83770646226c02b8a3b8abe07540af4a15916e0ec451a89cd07c222cc77b835d0dd22ddc45d49cd916e0ddc1d88329064203c444d405980b222c411688ca90170ddc07a805d142908b603f88b680b322dc1f088b306160bac1ac88cd101628ec46388cb1536192c25a855913aa19fc7bf8a49108e) (ReplayFast.packedGroup 6 0x4344c747478c8e0d743748445166e1bfc4c289a30a86261c4c74743870621a215bc739009a1d0c15b8b728da32c5c18186e0870700fc641886b007e1e64384870b10f221943a3885f0ce621541c1884b14d613d647e89aa870729a442886e90c960d745c78859142a299443043138b42173201fc03f109d048e32586d0807f215401f8313179e1c1c09188650d221a2c402838310d50d0e1a185b48707168c56541218b42138c09085750b9a070c0b741238bde00fc383885506261da41da8bcf02460e0c34c867314d221aa1c1c85506261da41da8025040200fc3838be9179e3424424835314fe13d2091c85506261da41da8025007e1c1c5f48bcf038a214c1a98213024621ac56583db0b520e0c57844f58cfe032460d8a2911ae13d428b88610dae138425a8a0b10b208c44148248868b13242e34313807e1c1c01f885506260e8c42982ed10d61ea41a288648f53135c51c88470a6e263452485cd0b4a24ea1a2c03f0626215443581390d221a2c40285a3068a1bfc29b85cd0b9201f41fb84cf130619245fa885e868b168c31f8657108e19a442c898d155a0d12189c70b007f21542bb85910ab21d1c424885f1b96306c012839b06261c14345867310ca1da43d48a3910a62fd401f886a8627164442488550e8e372c012839b0ab2306c42f85770d96214c17687a9179e2fa43f6886117ea3be426a87b30f7a1efc3bf831303e2080443285e30f3e1824332885910d6219c2ce8aca8fdb2f3c43587ad8b4a2b2a3d4c2ed02720c3c3be87bb1df221843d48a5110b11ea650a886a8f331c2c6d987468ed32f3c3c28be88ebf0864744475b8492198c66247518e7a09da3a3c57f0b1a201210fc21f00491d16111863315f11cee25a89ac8e672a0c012472b98ce00922fec4dd09c22c5c227885d0bf91bf64c788e111f62f2445246f78abe12ba11ec6e50479085633282151ccd1b4e334818883731d1c3af81b88d7b15540ea84dd12b51aa622986670ce618ac4ce861c8d1319cc38446838afe3a122c0c5810b1d19c62a980148cd713540868b510a7a2b72324c4df1359083610680248c53373425d86df09c2137c2548cc88c4f004c0048011083117a608680d50a7a1d4220ec5e90839189610a80248c3f2a4c12a458f8c3e16342c7461f990a164444041138abe28544708625058629242ac858d11be187c29d863f022518962af81d50c4a1a9c31385590b8e173426285a31861189e31288470c7e285447088df0a76044a312c1d50c4a157c50a82ef11c229242ac858d11be187c29d8a1c8227157c50a82ef11c2075437f83530c4a0b0c52485770ab216342c8857f11be187c618835b0ce618a40438a97076a009442d8a05154e044c0648bb702063be439980311382239434286268c53157c0ea8091194a05743228a3b016a2fb2313c8eb142a0bbc470898d0d3a1f043f986ff06a6189416986bf097e189c427855f040a16a400a4627992a369c5d085a9159518961a9840b07b62a5438a8da7095e157c427461f931a19a43518c3104d6132c1a245dd8bba19c22dac6fd15090d3e472865111b109ce2ac8d0d16d213742958a031a3216841a78273035e284c2da46058ab2343437985a513e217fe22e85c88bf7152c46c854311c2234c50a88ea8beb19ac31545e5874621e22d6ce95004916663a280248b2f236c12489188acb39942ac89270aca133c2d1807c8b271bac22387bf0fc232bc76b45858b521f422b9cc9911a1159662789d4873f0e7c012450b9d02009227ac59310ad13361bd84cd19220f7416e840489b30ec41bb81d5080d135e1c983b508da0092268c3b5004911262eb8423084e1122221c443111912de1b283591092000c439444384ae110c43984b708bd1336203840d07be2e8225bc35f06b221243f688708887095c221887118e62862221c00310920d9422f440f96d6379a134c26913450fc61cf83b512350f862a689f087a71a2434189c10ca2108c20784d88783135c2bc84f0853f108c2a284f90f7a1ee43ae89cb1d92293c10181f50d120a7c4ec817e874b1a4c3ad88770e121c1c76880db072615dc2bf858d13b630bc3ba877d0bc6274c3dd890d1df20c7429b85491256248c42a86f31306169458383c90e2e23bc31882370d450e3e2c88e52863b0d8c0f2c13916ed05a64ea868b0d2230bc4aa868b0d2230bc26f87051246195c0b481e511a60d643d441e58e0a1a2c3488c2f09be0e3c1d284eb0d2600841d380f501d203f418c88010bca1b840f28c8b1269079642a835f1246195c49589350cd2168c665857504622b0460182c90e3905a6382868b0d2230bc26f838f074a248c32b86930a1600c42ff85fb07a605a418e80f506322154370835f126a1bcc4958649199622641188f0882d3137c275802111a60f041ac88f103ca05a437043d39246137c275802107a6234c1e0835911e2079461d892a87a7305418c86f712690e963458691185e290429b89230cae1ba42ad896710a90e3e0c286050a2905a649a86f3125500ce3bf87d7180100860128021006605a41db8923096a0edc2ca89d5071e24bc4aa861e871f275433f84b5076e0ef446983ab120e0bb41c98595074a145c20f82bd0fbe1dfc5dc838f097a226454f8353154d0e961db83bd11a608044ea867f0756241c176859502f203240778d9510aa)) (q (ReplayFast.packedGroup 6 0x19cc26580411a02257200fc9350032007c4d489f71345007e0998019046e0d7476687eb0eda0ddc79c89a9004a0ec450840198032003411b864706ba1ba4469801f0f0e1d3c30d86ff088a23ac4c387ed0a8a285446c401f8032234c006835d11d6260c1e483d50ae5006600c823706ba007c7668d250fc61aec6fc401f846e0d7432380191a960094175800d0266007c4998935125e09841d28928803f15540ea801f1352268437985a507de173400a8843093a32143468beb13061c5c54a82c9015a0ac200fc037145e268c4c186f3106a169454a83dd07f21c5c00a80a105922c14159401985d604cc0068555046e191c1ae876513a61f843768ecd0b4a16844d48935134600dc6d98ded0f35003609982370c8e0d7401e800d003e0064495837711c20bac01b81670eca1f84766898f0e1636cc6f6857f1171059e6a58d25097100de1da825f0a4a009201ac1d50ab615644ea88790b8e19fc12f84bf0d89006600f800d026600d41bb8629003215644ea8879076a00940b383bb11d6313c3248564803304cc323835d0dd200f401b812d10460df41f8801914ca26121f8c6f70fd90eee28d823706ba059c79c88e486fb04cc00f803506ee00341be8a2f0e1637b46d980250afe059c618437d8dd20d74323803510460fc40b387ed04bb14ec37f4035846e191c01e835d0a36097400f800d04ae0cac1be82b51ee200d4130c16910f1007e006803d026608dc323835d06560eec00f81d51256146c13080470b3624a42ad88791b9e0e4c0b480f5125e18f4469459b8266007c0ea86f71255007e1dd800d007a04cc11b864706ba0cac00f851b04c2011c2cd89350ece05742ad855f12522c3449147678256023c0d585a90e3a2c144ea874d94ca24a22cdc03d0c8e08dc1ae801f0a36098402383bb001a04cc12b832b0b361d340ae812b0356102c20383b510b51d36099835d0ab6157c31481a9161a258a2cdc03d0c8e08dc1ae801f0a36098402383bb001a04cc12b832b039204ac0ae855b0c5229940d4401f8776003401e8133046e191c1ae8257065624ac4ca859b04c2011c0e4812b02ba14dc00f41c9810e07241da8a968d9f0f2426c43bb8c8e0d74374803d026608dc1dd892b03aa166c1308047016a14dc2af8bfd12b1166e099892b03aa0034323835d0eca1d9c4e987e1136611bc3bb86cf07921364203825f11c10eee006864706ba1ba401e8037026604b411b859b0a3609840238629016a075449a88d31b62352c1dd8019125e0e944f689288c53146c006864706ba1ba401e8037026604b411b855f0fe6208c6a5801912460094754895c816b057405a815e8a3708dc323835d0dd21d9400f89d30fc2186c28d89e68b3700340998a3713da0ec401ac6f71251003601e8133046e191c1ae82570dd20cac4c989331352075401a802502ce23a41bb81c90b3618a408280bd02560034070891b02be0bcc0238b2f066918a61ae81331326166c4998035004a059c474837703aa056407a86f71311166e2ad855f13122c344b041c9811e0f7c42d83c682cf08dc323835d0dd2352c3b28805003d00d6099893303aa26a44c9864706ba1ba401e803706b604b412b829d0e9a23a44118829003225841f889a1006a166c204403583aa20d42af874d11d20cac4a782db169a0fe452485a90fee1c74164862d0e361b641c5891b039226d401a8167100e2fac5fc41c98abe0bac4b681c90c5120d6206840705c62a5201ec35d05ae00f41dd87ff9046264a3a6c37717b50eee012882312560ed443c87fe807b0b5c0128133025a191c1ae803d104224cc49a82b511a600644978693074a275449442b587760ad4385857f19dd00f616b802505a60d6c099864706ba07541f88409081a0f241bb859b145e21e401e88e111be1bde29d801e807b04cc096864706ba1ba4175874d007a006437f84b90a7626122cdc1d5025a21044b089a911d2157c54a83dd0032132c37b805d015e29244d085a308ea01cc219859a87e30094099812d0c8e0d741c983b5075a0fc4420899312c23abc47482f30abe00644d088291db226243bc8628905308dc323835d0dd21dd440286fe8c5310cc18689c703e203243068d310d1a18a225cc025132624ac25c8e3a900b274c3f08a0f0a36186a3bcc6db1a061de200cc2371d9a07f43f5877f0f161db400c8b568fff2c344c047f391c2208c46c47ed8352237a00cc01900751ea654680248f330ddc07a8b6119c2144a3a3c99312c225ec4c444319cc6221212fc393076a279401241e188623c2a099c7430266191c0f041338e86007c2a487470266097c60f898113162854494425f8a6e156412f893b0866255439d8b6f0dbe3994492425f8ab225ec0218987127d04ce3a1801f0a92152c3a382370c8e0d74374899312c22624219895512f613742c38c850f3204cc3f5861b135211144c341338bc61e2c3b683350266098412f82d703e20094346860c8f330ba449089a88ed3161c64247478e86191c1ae87471976007c66680250a9618144b08993126628544d446058a92152c29b8769125624d4491860512511da62a483b510f226044c58a15183d1d1e323835d0dd22684497874708de1fac3bf8b37130a1564666898f1452032450b88e5199e2d623a3c2370c8e0d7437486cf0e8e186c3a689a30fd60f243c58983066a) (ReplayFast.packedGroup 6 0x21da089c8770226223a284c369114e0f643ac8cd0888711444538c71127202ec67041138e16044c2bf858f134e110c4398aaf10d9044e0898876896f0db458844a7898a171a089c88d022621c4244c45f08e30d8c25b886c8227044c639870b1b6637b42bf88808227044c221886c8227044c5578872886300341ae86b31589044e444811310fa10c41eb884906ce2c32218c87d0a8a1b943428d35111e1eb4218411388e221241b8888f14d231bc22f83b106c6044a1ebc37109a2166464883d705b61012238c8890c72109e372822a877b0b3c590438985160bfc253428d98da1ccc72d832284ff08343d4427b81fa20a436e869a84d70bf4074869a84c320944b1408d811a182a11dc02b11f5052e0a585c68327187c13f4183801e0c0c284417f8bd60a3433e417d8a1a00c468b406b883e108c49180610abe191423a85c3140a16dc0c1806b1256046c0488dab04ae059c05a86e5098a18dc37f83591266234c2bf8e5b1d3a0a4c617406b926a24cc2c8887700d623bc5ce8b9e80d7192c2bb88bd10aa14641ad853b09aa175c374832b123e208437f835306b215b449988d3113215fc2c682b51dbe30bc342839314b619bc675841f084610a421381831246032472d8319063e157c0308ef903ba0a4c32287b30f7a276404887e10eba05f40bf8193047601ac0dc4183883e108c491855f00c22a9c2e18474807f00fc19589bd126a168c499857f092212240c185750db61b5c273871715563384167826b0b9a18b4267863308ce182a0c1c933126a0e1c1de86e9065600fc56080c50186069c36983ed0c7e0b3c745892b0a762c9c42a847f113e226201fc933126a15fc38385a309220e1c38d871d0dae1bd4334869d0aea23bc5828611001a0984044808f059a2264494803f11a60ef410c816f08fe21540ec888b04d61734491847104f500fe49a89330b461c6c37a88ef04c224a438e857f0e0e19a458280890dae15d436c83cf09120e1c1858359162a1be40c1803f15be09aa0f1c935126602543838691185e168c1c386cd1256078c1c4892914ca0d6447783e3173d0e260b48b6711de0e245cf41e3926624d41c3863f03c619a41c2871a8d9b168c2718983071215d21c3c70b1bda36cc2bf8c2e83c724cc36689350c6a195c32c863f15aa248c44c866908a21b4c0f184fd185e15fc2d184e7091a1c2c38d824304120e1c60146f981aa152449a8933120e0bb44f986350cae196431f8ad51246226422886d30d8a13f437c84d3072a078c5ba8299185e15dc273848d0e0e090c70481ee889310a4224488590ae0c9c28a420b843a082c58b43278e4e22141934435886a1442442c21d162d21fe1d687670e1637b44e4857f1e6121be36d80bb1d5a106a287c20b19b912a625284a90a1d219e3ac8ee4804b3aa401242b5856a0092302c6050049085610a8024853b0a747bf4021853a008242dc29d12110e3e1c7802484d30a741344853853a35d20f1c29d03c52136581802487a30f44012484392fe009241aca11004920a674b80248fb71f6c01242af855e0092402c29d10b51fde63280248ec71d8c012463b8c76009235bc6b700491e4614e87908fe70a7447147eb933200923f1ca8100491e1e61480248eef239c01247679b960092042c0850049167e14e859e8eb30a744e842d985b200923a0cf850049058e0b180248e4f2a1c01246f79ebe0092147c28f00490a5e14e82968ddb2bfc01246cd9da20092362ca7900491aee56b80248d372cc401246999be2009234bcdef00491a5660380248d272fac012468f8eb20092346c29d18ed19265a6802485170a2c012463d853a2e22314ca31004901ce039802485b70b6c012407b853a01ea146c28d0049186e14e869a854f0a9c01245fb8d1e00922cdc68d0049161614e8698877f0efc01242df85be0092112c29d044901e614e807885cf0a741734295853a0a5214cc29d053115ce34a80248acb1a5c0124227853a089a1e1c29d07850f1614e83c4879f1a4c01242ab855600921d4c3a90049082e1058024843b0874012422184420092108c21100490b8e171802487670ecc01243b9877200921d6c3ad004906661e78d6315220e740cc452593821f5c27986cd1899146e379887e89df133c00a44db84322eca263c5550b991276167862c836b135406982f306560e5c3a981490e4e06dc0da83cb01ba1d02237c36f07b632ac2c28b9e85eb1b7456641638bd62fe2065c2f502c6032c26d80b30f9214821f8c0150777173424e84ce876b28bc01243a585120a8a149c5eb047e0a4c0f7437d86f6023c0df8c8c865f13bc26342d184ee09e403080448567199416842ad855a0092158c667029a113403086630d422714533425f882e144a0b3c8ef00562262099c5fb109d00f61bb89b1146a290c3cc843d082d007e6828f50803328d4403400d826600342aa835d003e1bcc2d280191d9a1fac3c5803d05e6260c38b83c9059e0cbc5908105002a14b40218a151402241a01ecaef0792260a00cc00d003e169437981330aaa0d744c1871707920b3c590801500320cbc082852f0a5a2c1436d804308ca117450a8607125d0066099800d0aaa007c2d289830de61c5c1678b210b9a005424e8019046e191c1ae82570dd21e1c3a7846f0c361bfc2ea8445130e14b46d5856b0352046c79b85450122))) (q (q (ReplayFast.packedGroup 6 0x1d9c49a4269807626a40128934816f02dc4c5821d11d600ec4d482b1115e00d45e485370a76265449a84d103aa09a4354879a84d315fc189403b843a23ac4d4803b07360e54232891c80770c34134803b13450c361588659115d09a605b898b043a23ac15888af03ee00d41758359061a0c744b1877b0e5e0cac3d7853b132a291c0ffc2371a9500ee05b898b043a23ac15888af03ee00d41758359061a0c744b1877b13961cbc2f786531792157c29d8995126a075401d85cd0b8e09a42d385a1098a132c3428d4b12de199c22680910f3608c42ea85f4807702dc4c5821d11d60ac4457831d12c6157c329877b0f46272c397877d0f761dd44e981f7135204b401a8359108a15dc724857f0b1a07fc3cd803b0cce11342298685057a0b5c6a5841f16e608c4023862b08ea1a744fa405980b21c1a05bc21d11d600d41ac82b1115e14244d18653135213ac327802113ba24d43bd89cb0e5e2f2429b822703fa15644ea81d50cfe171c0b680b7093e1b6c36f84df083e1e6c28b867701e62c5c5548d4a8c9f26a43ed84d1126914264d4864f07261422327c9a9056222bc01a821d11d60d64327896315d614dc29f8559132a275449a87370d1607541898e6c8c9f0ac4457821d11d600d43278ba50ef61cbc4d4855d086612cc343868b0d221e6a343c035043a23ac1ac80ab046e191c6a5464f93520f3c4ea42b1856226a22fec4371321073621981cd01c6138466a42b18562262c32789a30c9600d410e88eb06b204e449a81d506f617f43ba89d314a21bfc4b1853b140a26540828a7309610ac632789a3006a0874475835905d615642ad868700c224d443c89d503aa0dec26884d7053a17340ae82b1128d1a1e4b189a30c9600d410e88eb06b204e437f853f13bd193e01a821d11d60d6409c864f0d0e1a2c348879b0d66156c4aa89630cae24d40ea86ff0b9a14fc2d089948d671a1c348864f006a08744758359065604e44c5893506f629444b180610cca157c51d8da30d651b0e1cd8ed88d67018410e89350d660dec51d870b076e040a359c93503aa0dec2e380b500b6018426746878c9e1c1a0a6c5570cce0532327c035043a23ac1ac85771c9215642bf858d13161e6c06d868b0bc6193c76c83931b65193e4c5877d0f763be44ca864f0cca13f430482090fa6045c49a81d514a9193e4c58035043a23ac1ac89631a022c3433045fd806a08744758359065e247425e82df17962054089402187360084089458b94fa198412484510cbe267c4df85fc88cb044c7248aa4883b162c0894261805614642af8061163a2a2a0e2cb2102be056402d8d26806b26a40e2891d006a22bc482821d11d624d468487850006044c268886b06ca2dac3bd89cb083a262c2ac89d50cfe09844d182011472192c0b6854313d1098610e88eb06ca00d4457890502721a2c348879b09be2554130899e883b241401a88af000621ac10e88eb06ca0dbc09c8549166e28e432b863f13460d0c4b141c5806a22bc48289a9038a24d201ac905126a00d44d4821d11d60d8c09c84d107ae009443c886b134637544c5412186c6252201ac035126a26a408983b71c921c2a01ac9350d0e21ac4d48179006a196420e898b0ab6048220ec21d11d60d8c09c841d0dfd048610e88eb06c615644ea89ed1e3a38bc348868b0fa6004c26f89550242207c4b18823132900d610e88eb06c6075416b839b03ee268c3278685147214dc20e898b0ab221e44ea85c707460a7424f891d0ba21e6c176877b0ce611b439789cb0cbe00d4407441d8a6e151429d896312d2265201ac537043a23ac4d1864f06e20d8c0ea8257011619b41ec89690746265448e853b05da262c01b80350ab227b4118869d0b8e174c20e84650c551a1e4d4861f843a23ac1b080d1164a1dec4e587e912c607dc09c86590dfe2cdc2a1898b132a15644ea897b09ba19fc0b689a2856f1c8c15b45098e1636cc61f448585ae07dc343421d843a26a21c7c38f0225087649a89f7135224d41d8821d0ece1c2c6f68970843b121445789a303f226a4284821d12c6151421189350762194c38587090aee19fc2fb87dd0f7613e427880c90d861fe45c789048a13262c28489a8843b26a410e898b0a1301fc49a421d926a08744d483b1120a1c2c2bf858d0c3e1e6a10ec4eb0d66268c10e8935090a26a41d885088d6727244d4421d926a26a435986cd06d2229c3fc8733043a1f4c074887e8d9b24d4359886b090a22bc1b3865316521b3459b898a8d9b24d44d483ad0fb51ace1d683771069073e0e781128d531634426461f8e16164438485fb1b66268c24288af06ba32ec374864f0916372448e82f3126a01fc4c58a65132a1aa41188f390dfe1d942a489d307061b3c198461390d2264c796891a8bd714cc44b837511a1174629981fd0c25117e1bd8a1f1125044e089845e8b871924204450785f632d2238c4330aba03d453b879888df14a428984e119c1044e43b847110e20d4c0898883111e170c436850710920d7c43982f708dd170e43b888f0b8611c443883530226220c12b836706ba212443980f503aa0f6c643845b08160afc05282e68b8721dc238887106a6044c4418c2110851666044880a8b1f0dcc43a44898ba228a2089c1131119085616f8214829b198c03086a1029a299a089c113091231cc43844898912) (ReplayFast.packedGroup 6 0x1cc08940eb81d6044a07cc0f90225061e0c38112838f071c08945958b2a044a1d5c3ab02250e861d08112876f0edc08943af875e044a06fc0df0225039e073811281cb039408940ed81da044a01ac71700691c4e38d80348e231c6401a46f58e3a00d22d4c5a900691a8e35180348d4f1a9c01a43e587ca00d21f3c3e700690f7e1ef803487bb0f7401a43e987d200d21f5c3eb00691a96352803487ab0f5401a43db87b600d2379c71300691bbe38880348dd71c5401a43e387c600d2334c669006919ae37980348a9f1bd401a453d8a9e27ea0b0c39902c106d629e81b48c0b0fcc48542b98a861812139c4b504e505261958148820f18fc08341098dd60ae2065c109019517a6377866a8b2f04e42f4433b9022165a0a1c33b0285193629c864c89630dec258422b8cba08aa446c6e9171d02a60548abc810714f40414029800600a2445c1eb17dd07b60f581ec8ddb138437641c586e60712221c3b1088512161cd848491130d8c77e43d986e20f6215ec6850579096e319825a89db138427643558a720d52406c4e110190ab610882ac91070d8c57b434386de0d0a0ccc36903311d1622887448877086421d48818dde2a8a43fc55f12d121f62af8af4855f295c157448186de120243bcb1718291ab62f186ac90eb15fc50b4873873a37ca2d9c3710b6521c607e8d2e8ec70eb43b146fb8df62ffa2a5c2f7151102562a5809489430284250475f8cca1d7a436c35f11dd21ae4698df706b2059a426ca2311ad212646985a71255142e383850b0b1a0c222c9c5590b251fee09c85c50a861fea423c68b1d7121162ad89e0817f04ac05f8c4280d7175c2bb806b19d5210e36c8a1f064920f638588790e1217ec2c94835925626dc47048258dae344a0e6c779039920460158a7d0a32113a117cb17045d168e2d18034901f15f4642480b86d20bdc47b8f568fb7129430d47d3820a03244a145a58b4a00d227ac4f50069133626680348f7b0ec419447ad89d61e6e3cd80348f5309744c7479b86ba19644c286e90dfe29443cd892e8df3239432c835d0b2215642c6857f022626147428ed914ca1dd44c789d31346260c50486f88a3724bc1d8851a8f37257429d8a15131d146e43c89850cb20d7413487091bda161433980350a3629944c742ad875a0b7c15643278a22336c193479989be156c2be851083a7157c0e941918322044a0e9c05d03a6057a3aec37114751cd61bb88668e670e745d846ad8b3620a2336c1e90cf9143e07a855b06ee2eca105c50f0416144a314c4df1271149e2938112853718a416f829b055917d62fa88d9066e1bfa2fac3b1146a17d4479889f113a382c3e380f1144d17d61d88a3500060bdc3fc8ea70cda209c07880890f8e1ab440b405193aa1a4434585f4804f03cc1b8805102be209c0138b5e866f0d641b18336812b248c04a80348e4b01f456d46d3849a187204ac54b0a6e02542d286d3183e261c02186f90e4a15f42c38e568e4b01f42e68a95131a1a9438e46f98d46146a369ca15012917962e484c51de620aa04ac5e50a8614dc09686b31276244c369813306ca0bb437c8a49132621e43028847072611b44c78e6512aa025445c46f98a861be435946d38a861acc36986f98ab2264a369c543142e264a2f2c54307aa260c35985e5132516b621b85ac820f19643258657115a26840838960898f168426346cf983e1bfa366c8e51bc22362359c54912f91aa606980d111bd0e962a48b371c0a194c091431b91be0c6c4c0417b8492197c50540d98a76135451284f101b205ec1d289008547135421185450bee1f7c3ee87730f76289477f84f101b2033c0bd82a3050e0a24480431b9bfa169a0cfc24303dd04a60cf831b145204a2000c54513821f5c00046879642155464641e5919e23e447981e5112918e631c88948d070d64586464f86c62baa31cc8cf11f220f447d428591f2299447d4161870232f414281608c3f20ac2a28e568beb15642ad8ef28b4f150c40845938e6a29942c0429f8726247c4108a5b053e24ba2c0c57f0b1a22e2293c1790b011426528896088cb057c0aa85271a590f4e09c8c7881f703ec089433d8b9e127c2c242b9888e0ae213fc43312aa09fa0f0c47308f6078466f420591320ec4456400187a600020e4c5d70c7200d437a8d470b261eca0a7cecb0649048e44c8123115a036c10081390c9628e41a98ba9006a075463781c907b629a43d6840b07460b0c45288971a92053c44e8775067a157c3df841f0409065e06d8196876702d455e43138e1615fc7a88708861b2a7c08942b18e4a0562134c4d10ece1aa4341870a843b016c05a8dc681df0b7c268840c816f03bc089403b8766044a01ac21d11d600d409c8359007621ac05b864b166e09a4327898a84d326a401d886b016e1a1410e88eb0402262c325803506b20bac2ac80211472278c2a1877b132a272c26e816c816f00ec01a821d11d60d6409c89a3135202dc4c589d50d161a443cd895512c624fc58940b7807621ac4d489a3043a23ac49a8025006a0d642a480b71c5e1c2c383891d07260edc34586910d82044c3cd87750c3e1fc44e986350c7e195c2288963036a26542a985a1156502de01d886b0a92087447580d51352268c49a8025006a0d642bb857f0b1a39243cd839b0d16178c486403b807626a413489a3016e)) (q (ReplayFast.packedGroup 6 0x3d5c6ef89930462041408a81090496201a07bc6e707b63cbc4c940dd92660e6c1cb8389123502e60038d230bb62f5204bc003042a0dec0e686650876086450d82bf1742324469982550ebe1824521861b075e12445e6855f1372281200dc8ad12c22684332801b012e01844af8a1b0171025e22888ad12c2199443189930dce013c434854312660d0c4b389028037268422888ad12c2199402782310486092448180dd1326041c09a886901ee26243788433137e025c10c826708fa2c5c47484630192006a09ac24912061ba4121804f039a232c4c4858f04b9041e2af82491206013c07b84b5131103de3e5886881bb268402785530492240c06e886906be1134374809701072cdc4c4404f8c6a192c31f86590cae268422888ad12c203dc43480830462090c1248903029a23a4027801b1326199c2a9844d01aa169429540d589ca13f420d40978de2099c75d401b86be1ba42a1801a809f053447480f710d2034406a8989083a041a00dc10d141e1e243ab8783138226cc175896113421e045aa813503e2006c04b8a71009e262439c84d5161e125c3c9414d8c7e196445680f70106090c32b89610c962684228863504321d14499880706ea0bf4192886f0cd21b8207bc65712c21964456864b134218fc07b8a1b0486232a07bc65712c2192c4d08659115a18fc030895f0c6a02e6474858f017224ca06ec5fd029902e6030895f1206157c1bd821503aa28ec50280b50192041405c82310486283c403878301d626cc45040b9945a348c1048806810718fc32589a108a218d432b896110c6264c32c88ad108221a407b88e912660d0c2988903010626240558433045a26fc25a81070fd6201c58b8dcd0b3e02e43348b3e81070d942a186e708a2135406a8083092e289406e84450cd2179a06ec0d509aa04342f48b910b2e1f2406e877f0f1610ac5aa83350f2a0aec3b081de81ef114410c875f0c16298c499837504f209f416f846101ee186a465c47f0e8a201a298c2ed05d6246c2988902918f0b1425445958b2a230e1d5870a877312d41bc80f500c227b46e7432781f60ee420e8326858b0b140c8450d8a1a3672460c5a5002908f634e823c8fb31bfc29d8992862b2ebc18a472d8e5a1f64694406380c6226245fc54f07d21c42092c0110c4e1694335852b0a6a155437a81ab185e0f6c09248bb8b4a19ac01a43e18b4a19ac1f0488f8a9e223a399c2f907aa1cca45bc2f7171522d660f854510b122ce3348710916322b44d0888d12c1097e2be855b01ea002400980110836097a457c8ad001a240a366c6cd1889229e2ad80f51765207e0e783af08191fbe1ef83dd01211f36002805504ee00bc3b8c15f02aa1554095474d90da2152366c3591861163e481835911d10d3e3ec87b7069e1b343f6453d828a315a297c451127112ce2a783db0e2511ee2398bbf10a111ce1ae835f10950f165d4889306ba233a18ac47319be11ea178c00311fd04f61bd81c7081901161b980f31d7e35a4120804505e2153c1a640459d7e0dcc0228923062a153c580404588aa3afc12080f31ad20dcc0c2854f069229bc2c78d9f07c60fa409d813d012209f413b80ad12660f14022881f0a06171a1e2c7e71806141473d8298862b03d44698ebf030a03241168d3f125e084c1e242f1823204f416c428389ba153433585a50a7a24da139c6831245078e37f864b03c624ba089c073022505b659b892880c7196412b816d04e624bc44488550a6e02542a485430c6624a4495844d00c509ce0b6885506c60c2c3298efd012a15242a189291256199c2268273126505fe2ad80b7083a14420b6c3630cb205b40bf892901b60c3449985911dfa072e29b853b0b9a1694495417f839624ca0b1c17f0c42058a0e5c55b02da032432c83631a0a156428885170dae107c0e5892f05061a1445382ed05d6275453f890711de30bc1f186730e210a0e2ac82279ea21c1a0e5c5590f9a24ac2ad84bb124614fc77e416d8cb20d8c09c830b04ae0a0c47789c70ef61cbc3b889cb12661bfc29b8315125215644ea88790cfe05a449781cb09663ce420f868d044e08c428b8ebf174e05b436d86df05e20a8218ac5370cd214ec18e892b1246169438987ef0792041407f42838cb20d8c09c865f050624ac08e86ff0b4a14dc29787ef09ba248c18e8928850719641b18139050607c40fe8d57125e248c378874c850719641b181390616095c18a877b0ee21bfc49985370a7614fc494892313aa15644f6867f0ba62004125881f09be3d44028868d044e0a841418f80914f07f455d81ca913f15f4520489b8b461162448c69d111f0f8c38844a9816e107428b413189ba12a409844b38cfe3d440e5841f09651c761df83ab097a241a1c6c6e103e60e3238dc05701d6057a38bc4530d4600d431585a5089d1ac61f187128a8f1a9c01a449d899602ba22cc035093a1c4a097c685149e1f743d284230c82151c22386b10e2e04bc22c47198b3a169476b892a8e2f1a141aa471587d202420dec5cd00fa06f404843c587c6241a0bcc17916290f0e0bc83c283b305e40ec418f82f20f12080c1790201040e0bc810280f705e403d417182f205c20b9c17902e505be0bc816e82eb05e40ba4113831e044a0c5c18b022506360c6811287730ee408943bf877e044a0dec1bd022516462c8811280e7) (q (ReplayFast.packedGroup 6 0x129424f814b0a2d005e00b892e806f17340e0816e802f1d7c13483a3076e13441c980370a36239400b8865036a261406888ff06de12cc29883db0b4a16a44c78ba10ff61a941e340d1922e0a7428d88e5061e1154068898f09ba22ec33981ae81a30d9409c840f0eea274c1e687bf01a20bb42a187fb021a2d443a9866907920f2c0db8a9d0e250c3e28d88e506ca04e470680950dfd06d600b8865006e146c47287f10b8a06d447f82f186de12cc29883db0b521a943e841b584d20edc00b88650a3623941d189170fe2171470686350272103c1b28a510eea274c3af84d1053a00dc12b81b50cae263c74286750bf5005e3af82690e0a00dc001837b03aa005c4c2855b13da17342d285a91b8e2e843f7840a802f00dc00188ff03aa0bc41bd851b11ca09a41d1891705da1d7c268829d076e0e4c09c894509d6036c32b8ed9061e3a143be85790af619bc33987bb0e4222ec5288795131e25745128061154e157c21580b5002e040a134c4210ebe09a414e851b11ca00dc266878511fe219443c89851c021b043be87bb093117ee2a984c18b4a2aca24cc70b1bda15dc7428ef90ce61d82210c2690a3623941cd84118b221c2a1ebc57b00de108424b84c10f6e12621b0c3d50e2100de28d88a911ca0f5c432803711fe04842a184b30b4a263a01bc8a90cb2146c47283d710ca0d8420882eb0f36243c2fd80950a8600dc4c782370c5711341f043d78c5623fc1eb88a90a36239437c83a3122e220c3bd87a306c6196477e85370ebe1c1433f81d50b8e12fc16b86bf0d3a14c2315c3d71152146c47286f90746245c441877b0f460d8c32c82ed1dfa14dc3af87050cfe07542e385cd053a12fc24f82d7006e1afc7428231046e169434e86750cd237d431546f9915210442fd88ff03aa0dc41ed84068bf7146c37c870a87af22a43af851b11ca04e426885fb0aca3a1467f898507ae21941b08dc487af13443af85fb0aca3a1467f83d6882322a428d88e502720d8c32c878900422cdc28d88e50f120e5448b839b004222a41c98865038e10443d688fe8f1322a432c851b11ca0d8c1c9875f027217ec2b28e8519fe26143c48b370ebe17ec2b28e8510ca131e2bf81d5098d1e261c9875f0bf615947428cff130a22a432c851b11ca0d8c09c87a88ed31fbc389475f93aa1d7a1ebc8a907ae1e6c47f475f930a1d7c28d88e50d961d9c3848707122e0e541db857705da036c187886506ca1fc42a485c516ea135435187619176263a187c9850a36239409c82f103aa0c3c3be87bb1df2263c528895d10fe23fc3cd88a909620f2407f837b020a2812178c51b11ca0d8c1ac82f11151195e2c6851b11ca13ac09c83590f36195c3f886ff10ca14dc2a281d5094e257232bc51b11ca0d647068657098a0d5c43281b5131e16944cb475f8ebe1474742475f8afe1c1a3aec5a30965146e28d88a9125e26843abc375076213d228dc75711fe146c4d04757934224bc1d8863c8da302946a642b183aa157c1588a3a8b3315742cc43278b4a1bd2164c6f507161c4c1648668858b03ec193841d110a12d4162463d87b6153c405463b83ae33e2172c2e50fdd17f607a8e2706da21142ad8cdd104a3d922f4c1d30121176e1f483488b2f0a5c1a444b786da16ac25b824d194909d62aa88c084df21ac77741ad8a7e14ec52c41a583aa016c3f7840b17420b7413a826f0b521bd45828dbd0e25023e46981d50a32000c1a980610abe28ec50280b5019218fc6e3812b0fde293404781ad08161bd42e6801505a60b7c34e82c9160a18b42bb8187097e124438986d9034a063c4ea88df02063be457087b911ca1e8c6d686be8a630f6c2a787108a03140421e8c0d1a7508fe2f1820d10521b44349402d81ea2624027802d012f29944c9402d9266038478080f501e2201c07685310aaa07541bc8061140a1a8408d809717420b4411f80910996207403d802d095636fc2e5453181ea26244b0854507121b9c374802b120513962aa85a91db5118e17e8c2688c31ba41c4c04f0dfd0cd648089d90e0632f2174c5a917410b1e2d28712857715f43b4429585f60be436c82950c7a0b1c388427d8cd21a8c336862a842f11443348a630c361a8c2f088bb089d03ae1b38f8881bb0f6c1b8802703a20b8c205405787b6000c45688e906c6009c0e88371025a077c0528a390a6e02d40af815d12963c0c29d8216804f209c36f802702fe009c133882705ee23a400188ad13120c041818807004e03ac17f891b05d20dc41ca8bb90ef61cbc13e4027904e0c04181880703aa015c2ad802680af209c17b88e91312036c06e83010606201c36f82e90dba000c4568363061e1df43dd831d12c2232402b89930a7628943ae888912a6107c01786351e6509f616b82f711d207dc0968363009e048413185370a76011c781815a84f31c4420586a505cd099e0e38371007618ea0efc3db081503de00188ad01ee0c7447440f7800622b407b810784ae13ac027894d10821bfc499835306ce0d74434890303aa153c1ed82f703323d5c405834b0816246c15f8393075a0ebc0828f03022a0b9c056813512c2041c0a689a1028e08a4403824b1eca0104561414d8d0a07e421183c10545041e3d987b9020e272c0a38077134104d626a855f03a621f42e380c90b3a15dc67b8c7e820f153c17b83db1e5e) (ReplayFast.packedGroup 6 0x6ce00b804d1266192c00f8685006e0d4c49482570396247c4108923039200ac0d9824511a60bdc76f8dd107260e9c52d82870a96092428b825f07d2026414c8e9d03de2002143c5451e8d09161008b86836700ac28c854f1252248c2a284230c96095c0e58591061a31f44698201036635243ea87dd01921efc3f087a5048a00d438985cf0d3a0fac1f484bf09421cf404884570316016c56c844703e60554249833f0dc1091601584d50a9e151412b81cb0b3a1c6428f8249020a16ac537815500aa20020e4c923002e0134499864b003e1a1401b83531252247c41088ef06b2234c76f839318e60e9c52d824512560724334825f04c607042d480350d4625cc19e870684c719a476f80bf04c61a943518b2101220a6402d81551cb60c7c18c819e84c719a4388880905960fb212fc4d50a8a108c2ea82f519d63b942bc81f10545091633585a50aaa0ef445d87130b1a0b3c7a289bd09dd089e2d2866b1176117438941c986aa0cb434040379252013412b81cb002e00dc015853b156100de4778929009a095c0e5801f002e24cc342864b0b8a2944491803711a628ac76f83a70286065e12e892a82fb1a8c01a415b89aa01842af859d1a22147c2228105140a056c2dd8b40828719ac2d288bb0e260b3c7a283ed0356281201bc39b0402065c487800b0eea1dec29d866313a6272c4958c5f0bf5007e0268933056a234c01b8b831dde050c49489d5008a156c00f414392660ad446980371706153c777826f06a6013400b8143124605f4389887d07d61c520bec933056a234c01b8eef002e01341a98b8304de050c491831301b614ec09c85a31ea21c1c2ce80610abe15dc2dc85b719ea2a9c222817d08e9050e15a88d30626036c2a78455039209242d5871712e6050c01a87130d4a0fac048805b0d2a0b6440041438b46089a01bc933056a234c09c80170c9609141df89d502863d442d18b67006e215412cc2b90dfd00de2ac855b13da00da122c933056a234c09c80170c9624a441c8017009a192c12b824514ca059a122c933056a234c1898139002e192c122892b0cd616942aa88bb0e260ef434e82cf12e61a8c2eb8c97124621f404884e507ce1114299861518aa2052122c523002d082e12b855b01ea3b94761884319363c5c2888dcf01d616942a38686840f03a440041d9848a176a0e5c6e70dd2059a0cdc0ed143e0ca20a6c257061a03b450f8aa6809b013444c41279af2049a0a1c3a910f103ae2c3825e819b153c01a871310fa1a941f5809080db0fa43228090809b01342b6854f002e03ac06682f71ed20d4c036855b01ea2d1c44f83250346046408a8171041601bc1e18559040e21142fe800714fe0fa42f4844080df153c44783e30b2e0e42036c01701d6033402683530ada3da4036892b0a9e0bdc329891f104224a429d8933051a219c0fc806f1c42157c4838923073201dc52f814c80df0bdc1468685125201b4495854f00de00d438982cf07d62c8404885cd002a21f42bb8973097e248c32686a280df24a4036892b0a761b9c2a782f70b3a168c27489a50faa1efc55f8105069a068c0f68e5a80db0bdc2d285550285013600b80eb019a24cc0ec892913aa1564026838300da16941f0854d0e6e17fc098406d9eda005a026c1d9125221e452d83930ab2275415a86850d1a07e4329891f104204b40e5855b01ea21144958cdb104a144420f8a7f0dce134c2fb82590faa1f7c33786730f1a1dcc3b6871105aa0a9415082630dfe0f24036806f050e14fc02689d90e72066c3cb87230e063c320ecc2b50d0a1a340fc830f0706152403887ab124619a46bd892b0b4a22ec22685530e261a8c296897303560762187c2b50d0a1a340fc8d7b125619ac2d2855511760ef43898973059e1a8c5908b0d1646248c477836d07d617e20ecc5cd00fa07620e5c0f50f320f3439483e111de161c313830f1175050e5798eb31e5e2f9c72d83eb0496050c02140cd91a637dc0fe8933019a0e0c0e5892913aa21e433f83931c563df403141cb8a92254a066c93311a607f46fb8653123e208431a81cb1252156c4ea88790cfe0e4c39680631dfa1fd43b785d71c1e314c6a782ed05d61f7c36b84dd09be14cc477877f12563d4444880cd0a7e1a3424282d509861afa0e5c63503fa194c06d8b2d1246072c477854f12a6157c29d892b077b169445d85cd077a1c4a0e5c1fd16aa2f243bd81cb0a761cbc4e58b21125610c435288ba8c6b194c2ac897312522994495866b0b4a155445d87130d3a1a8c353800d161a2c844778923002a0fac58540eb81d6226228dc6a7117d03ae0758df71266164463e40eb9132005c329851b10aa24cc2c88c7d11a604e442480eb0cd6169445d89230e26154c16781bc8a37226400b851b03f2194c499859118fa171449486850ab612a443c841f0bee1f7c469877f0e3917162c88c7d11a60c342c881cb1472005a2bdcb351176264a1dfc3bf10f1146e4998313877e0c4a28bc6690e2d13362e681570b4a02f224cc0170cb62f7222ec2cf07ce0242215c3db06de000c2a781c3131a091452e8349060612cc2d2812688431a9459043cd823a0a0a1e5c1cf07aa0e8420343c788ba172a187c69d001a1a8a134c40d080e06de1ef8648802f005c4d041b5883a156c05b88c6835f1c4c20485a90c91052e2c888c281a3))))) (q (q (q (ReplayFast.packedGroup 6 0x44c21880ea8227044c15d85cc822716942d189930a7e25846428587094d03ae33486a30e21037e5e4853b01b3264c067c66b058d03363a180c711d207f40ea865306ba253442086e907920f541ef87ef07ba246c2e8864901260e5c3ba877d0ef62f244e987310e5e2bf4318882f0466041405e89890506264c29f8111021e258415b81b90996329406b83571eba02ba05ec537063a14ec4b089930b4a12ba02cc017115a00140ea865306ba0cac02c803b131202f420486490b521bd434e800d009902f63f780bd0a4e033443e89610a8a2c34351857a819b169404b40c7875a07541bb82688183132c1ab40bd8076073c1ea83df0fde0f74324840d00e701cc0c8811301be05442b881bc8137153404d40bb83aa0dc41ed840b080e153c0c7880505fe2a44037875d022a05c2059c1d50ab6259404385990d7a04aa058c6690fde09e2050c5a9036102162a685a5050604a42e64079875e073c07683770652207c15884070eb23604368877080d702941d94059800a073c01d82c500b20dfc04281b70819016620e8005039e156c05b81b50952171c0c6846b099901363348712806f14e421184d513821f5c6a383c11dfe1052019c5a30b9d007e030855f1a2a2812002c0370a9e00cc00f804d000a13ac499855913aa0a7402c85a50a9a22ec035813080b3005c325855910aa2124438870d19c621342768800800b00dc2a7803310aa007c0268017125224cc32580050b4a22ec38982cf07d602443f888d306d601643838673160a1614124849f1656173c74e80a314ae09da02cc037009a005c00f803300f224a4499864b10aa153c00285a50e261fc4469836b05ee22ec16783eb01221a7406985490aee25cc2bf866f0d4619e479d86e5053e22dc27b892309a63a742a9805f099613cc00a87b314ae1f843a84005802e013400f8033006e01e449489330c961a1442a80d30a9e212449582f706d601640508707053a02c449180050e2600d41f58b050122198c12484cb19a6173a002c36b05ee01642a78ce3002e16742d4809100be132c059835b0bda1b842748005017603046b6847681670dac17b817702f61d6c08280c103e231fc6c789a481630dac17b812f1a9209246bf40a192561b9c42a864b10920dac17b854f0aee25cc77c87b30f7e1f8405080350d3a19e439e86e1069a030450540a18aee0dac17b805909aa1b9c32586850a9216742d4858918fe34440488105088a05dc2eb812f19d6248c20f805f0c8901e603c841d0066215400f80171266165463e890711a6192c7778f751c222124315892280f300cc42a8017125224cc2c88c7d0c96234c09c8eef166d01b61f58bf280b3153c0ec4037806e00cc00b89330ab2016425a806d0b4a0f842ff873680db192c47786e91f1501ae33985e480b3005c47786e900661d3442a8f89124500de494801700662154325874d167223ba019c04d0066156c01b854f06e601140e2808907d22a3c0d08f1719b6057c2dc8712806f00cc026801f002e00dc035851900b201b4030855b00f2234c07a83b912ee3b7c49683c3164203ac2dc83e50d4e1bd203cc39b126623bc1ac82eb00c2156c2ac89ed0ba624b4400846d030a13fa02cc0170c96005c1a9804d1456007c019803700d6146403688ef05d613ec3bd89cb073608042ad89330ab227544f680590ba603442c288010dbe1b5c2368243167d01b6030855b083a0c3405b84a90ba6055c21680bd031601e405085c680d700dc47780330ab6013400f8017125619ac2d283e107de01b40598257143e01aa036c55b083a0c341e384a8806f23bc019855b009a005c4918651006e14fc48788d3145620340584037802e23bc019855b003e24ac33585a507de00dc03680b380d602c6019804d1d3a082a035c92b050604142d2866b11a609bc175806a80db23bc01b80330506046c335855b0b4a0fbc026841d061a02dc25485cb10f6016c6e0403780660a0c08285a50cd6005c026801f06a628ac175803700d713ec3ba89d3105e0f24389403780660a0c09f84eb091224ca019c04d006e0d4c49981b30abe0184035854f0056146401988d305ee3b046e88e9d10023c2c69f824116020d6c6cf806c806724a4026806b005614ec26a854f0366005c325801f0d0a00dc1a9825703960804058839b01b600cc05980cd0e26084c1f18532816700ac2af859d0b52147c0828a050a7a0fa459040338f9200cc3e040b1809a01ac01585190a9e06cc030855f126600dc1a9801f002e1644186814b0e362a9c2e685c7016a241c6b480c90b4613142748213146630ba035c1b30abe005c02689330c96007c342803706a624a412b81cb123e2084477835911a6053476f8393074e296c0a182f31256135429d81c90bae0d6c0358707053a02cc0ad85c90b9a13140e08b21185e05cc3378673006a1bd436c86d707920b0416582d103e23a7418f8ac50162031c3ea87df0fba04144e987fd0ee61eec19c87031dfe08e4480842901b102ce2eb853b09aa0bcc32586850f921f043e189c10fae1d242ee8eff0be22b14381842903ea24044ec80cf021e02ca0e4c1b30abe24cc33481c9006a1a943518b2112e617320e4c929009a24cc0d9803706a623bc1ac88d31dbe0e9c0a1892b0a76005c325801f0d0a095c0e585a902b6098c3e085d505ea1f5c2f981f11dc9) (ReplayFast.packedGroup 6 0x1c2c3848593176202cc31c4073800a0ddc1a980110002035c0ea80270e220344039863881a3156c4ea855901a20366339858480e7005c000800500221c4403983a306ee0ff42d185a906a6035c0ea8027016603ac352859301221c1c18484ad099202bc0a985c680e700141bb835300220f4c00080d703aa009c00b887908120b0c17380ad00e602cc07585930182171c08785370bea243c446889280e71a243658ded0b09009e000800509a2102432485a90e2619ac3348643107900461a98001000a0f7c1f9887901ae009c1c1837f10ea26dc50b81a91bda299400885850ce622ec5e88b3680231d9c34c86270b020024008866b0b4a106c6764027800200141f9887907f61fbc1ea8353002e0ddc013807310fa0364263855511761ad40f280b30d46395c6318c310223187c32740d9800a1fbc039887d00020ddc06b83f310f20d4c06c4073800a0ddc1e9800101ae0fcc43c83f907f60f743f783df07aa0f241a980170b4a1c2c2c8817b00e618e2059c35301660d4c65d8e1108bd02ce65d8896804f00141bb800101ae0fcc1fc83fb07ba1fbc1ef83d506a6005c01380b310fa0444263866b0aaa1ad43b38308822321e406cc3d301b2043e3f6898112ae14fc3d740d98dfe29444f540b390f20f242d280b30509035e3258016816721e41e9817b00e701cc03cc2f3025a024c45187ed130220b449e85d1072e1dd43be8bc913a61cc429b853f06660cc457e8957021e04440dc8ca5099608d405785c701ae3d72039c3d304ba01a60bd83d3025a024c452883111c217440fe839701b61dd43be87af165a03fc4e987310a6e256457e8ca5099602bc2e380690aee06040ca81b8804f16440394001800a009c000804d86de10ac01dc1df174216a42594001802e001401389030316000401d804d10d20364374835f1f0d013648181d515c6102c20382d3174216a409f864b0d0a1bd44c9869d00f201344bb855f154e26242e68015019215dc25f8ef90f6a1afa026c6850dd225841f8855b13120a1c02640798726240c2c788e905d611b4026403b8002062c00b8005004e240c37482df0d6e01e41e8840b0c96163c47481d510d2103c3f8877513121f847c486ff12c2150c0d040018316005c002802712061ba41ea87ef123618ec179864b007605240b8866b0b4a0004434835f019900061d681d712061ba44a68841002e016c2aa83ef10fa18142e680b312c21e0c2bb8001131105c63f7863b075a00ec1c983df1742192c48183d51236075c37489931b6e1d0c02d801f023605c44b0898902ee06442648993129a21043428287031a1a8c6428563054607c413b8621050106460eb881d0b9e00a4255807a831b19a401a41779326262426a8537075a0f7c32587ef108216742d186f30b7a207401484630d0a00dc14387c10a3e04146e180e109d20bd43704149802e0014013818b00761fbc31d839307be192c1ee83c912061ba42c788e9029216940a280cd10d105162aa86870fa605120a4c1d71206264c0a48743003e05c44b089ef131100ee3f7863b07be2e8432581d707ba0f541e48903103e00ec2c788e9121e063429b811b0b4a05da0c5c017000a009c481835306ea0dec434818b032106864c983e10b4a1114226823d0de906460c8854301b1064651c88e8831b246c43484bd1eea1dd44b089d30996184c2d28670831700143f7802706f621a41a980170dd2192c6db8993030f1694066417b8a6623420bbc5550d0e061c0de417397422e4c01484ad00f505c60eb855b0235056e29b8aed0129055e0eb88610476238400f811b06b2256429b81da82a315f426f889f196e05bc2ba414d880e10140e187a682870e8438986d9059104fe0ea8ae30aaa1ae425883ba825f073c1d0840882370dec10e4027800a009c09780170966046a098cb351325046e456890302361bd434e88af009904be01388ad002e16944c981298dce194c1b38cb882371ba41b386530fde033602b86fe817b32e44c940598aa612ba02bc537095e0252013c005002e0164013874312060f6c1b881d50816153c4568685100a015c47482f71eae3cbc6ef82bf1326041404880ad014a033400a859d0179033629b855b0abe262407b8960817b194c2e3815f0aee032407a89890a7631fc29287c080af0dc4456830b06c602ec02b83cb1c22246a013c059000a1d0c48181d50a9e0f6c1b8840b05c6192416d8027023216cc12883011bbd01e60e7803b0811016605e80590e8600140ea8017115a194c1ae832b197603ac03c855b0226243c47483770e6a02cc0584079800a02f4456835d002e016465d80eb0e8601e40ea8989116235ec2af80df1326266c5e685a50b5d02f600283d512360bcc3f7809300b21d0c03c8a450792005c456865306ba2534420832b017a23a408d80cd1311046e00b88ad0e860d744588d7b10fa16944c940bd8d0a07e439689cf0f1e1dbc1c084850512058203cc017000a22b41958079017a07541ae86e9197603ac29380df116225844c48bfd0ab6044a06fc1d50abe0d5c2e684c50b46321205ec8e907aa1fbc48d88830ef62f244e58537017a2624254841f0579033639a80b280b3001400b88ad0e86075406388e900b2033406f89890ab6046c20486490b521bd42e6869d0b0e15f400680eb1909046e0fe8393179227743bd872f1396)) (q (ReplayFast.packedGroup 6 0x362003c02700220004002838300060754003855b13aa15642e3849f0b9a16a42d2801f0236133a003c005004e00041c18003002200e41d8801707a6035c19783b702f6075407786850726001c067840b17420b742d486f50e2619a42eb835b160a1c1c2bb800b0fda238429d84d5050e33ac46c841f0abe018423c826d011e2992005c6850016221c10940078002005c0028011004e035c1c181d5000600e41db83b107be0f741fa80690052131c33585a50aaa0fbc34388bb0d6a040c61880070f9a09543514029800a005c0008011004e035c03487ed00720ec41fa87ef07be0f241c1800307a60cbc1db817b03aa03bc342801f02ae2364143866900d600a40c8803509921a8c2c287068053005c3f686851032236401b87c10006075408d8537119e0bcc46a805b0b3a16f44408c7f015e04140148dc300f6032424a834f1a922d6c3c781f50406176419a406b8006075408d85c10b120642034c3dd0fde0f7c1c1832f00720ec41db817b03aa03bc0018069098e19ac2d285550d0e22ec35a80c9027e0c22034c1d50006046c00f81570a6e243c47c824511e500e631d87ef0285009e0088001000a00e41d88069019e009c2a784b30a6216a406b82ef00d60e0c0588c95059a01cc4c6809102b61bfa035c0050002009c25985a90a6200440ea81df05860244056806b0022009c00281d503be000425985a90a620b0c04880a5015a035c2ce875d00d2033c00b803907460ec41db817b09a20e4c059889311aa20646d688e10fda07e426a80d10182236403b82a3139615e438181650acd034606788e10a760bbc2c68589186205740758105050e04d446c40b3800a000403480cf00720edc268801701660d8c45188a50d0a14ec09140b3802e0004002803907460ec41db817b05da004401381df096616a429882c3012202b406b8069019e3bf429b85c70b26135c07540b1869236341a3406b8ab615642e34027800a0004034801700720e8c1d883b702f613441e2806b13aa156414e80270292263470880798d4a22ca013c001000a009c01c83b100d2033c00b889302522382035c027000a000401c83b1078a01a406780d0804f00140008069019e00e42688011070607542058805004e156c4ea855913da01ac2e3812b0122127c267815d058611ac5b78710804f0014008806900020e0c0ea840b05a600e41d883c501ae005c06784d1004e18e40588079112636b4605407987460ec41db817b05e6135a034c0170002001401c83b100220f241ed83df0fde0f741fb83f501ae0f4c1e28069030e035c059855902b61bf46db85a7119d01a61d883c507460e4c1c18069098e19ac2d28555117621f400a86b5077a1a74053855902ba057c0f28309020a032435180ff001a224a034c38300d2156c2ac89ed0b8e04ac053815c80d30ec41e280691126228c41f88a480d30e8c1d88069076d01c652888d880d318e41c183c507a605ec03c8d7b00d100e60088001000a005c43c814307b60f7c3f7810f03ae26dc50b81a9081a37b433f82e30b0a01c445d80d717a2053401c838308e62efa01cc8bb014a15dc51b806b025614dc2c48155006a032407886d90cd2123c19085d703ba07c42f987d50fba1efc3f087bb007231a4279844909f105365e8814d166e0e0a0a6cbd11abe01aa0a1c407029a1bd42dc870a821f00141ed83c5000a00043f781d70022103405683db10f2035c1e980270166169400a85530d9d02ce35986391b6e1bf2013c0ad000a075c000838304ea00041c180d7000a005c0eb80110c7201ac29b855f121e1bf40878d7b112500460008005002e0d4c008825706ea0dec1b7802701660edc1d183f307fe17ac0a189d50ab20a7406b83d3029204ce09986fe8293384451c866901d614dc184849f0b8d050e002800101660fcc067801700220dec1c1836f06ea0d4c06c40cd974216a438940b3800a000406680cf00220dd443c837b07060dbc1a980d7016504be0a182e9025d02ce1e980b2819b00143f7801106ea000443c837b07060dbc1a9801701b2169432583d3019904fe10986a281b3192c359808b9472233c6db88e0804f00040028011002e0dec1c1836f06ea0d4c32583d304b100461a98001000a00441ed83710a620da40678383004e022c1ff807301a227543398585093e171c29b84b509320bbc37f40d181ae0bbc059c6b30dfd01ce000855900e5022e0008005070621e41ed80cf004e1044039870f0cfe005c17783a5063501ce002800107b6033c03980eb01ae164a039c005096616dc2c483db019e190c0458a2106b60c54367407181b21c22013c00500020f6c06785310eba12cc268802701a2263438786a50d4e159461887fb1171004600080050022033c039813f00e202cc37a40d99bda0362038c13f0002001400880cf00e60e0c1a9801702921b8c334837f01160d6c1d889b7142e21e433f85b90b1216dc0d481e108120b4c0a981f9197601c44794153992e22720a4c13f0002001400880cf00e61c44059c0b30b1a0dfc06c89b6827f00040028011019e01cc1c184d110f202cc2bf858d01a21bd438986690ece3644321882b117a1602068c5a90b72170a059ca1706fd01ce00083530022001406b81d5004e005c05980730e2502ce1bb83530db219a406883b7074605ec0598e11119d03461bb835310f2) (ReplayFast.packedGroup 6 0x1fc178819a834f24cc03f83db05e21d7407581a7025e32120d3c06503370d9409c80ab012a09aa046c39300c501fe33482090432156443c89d50252054c03f830b02d238bc1db83090b4602343898b67034e066a03fc8790cd20824061807f02d1030e4ea887902be168c046871316ce0e140d380c311a605bc1db426b824e1bfa10cc06510d2086404a890306be118210cc8690cd2082422a81f903ea006c12b8a53089a264c2a18120837b1564055823d096a086c0a98ef282d305a4477419b818605ba0bfc221041a0a8c334820914a610640de811b030e1a8c336805a82c7156c10480b702fe10743cc86df162e066c103828502c5048e10982090416053433981230c35081e0a681b5030d049e32c88c480cb019449940b98cbe0dac135409b81fa081a032c06511d20bdc32f836907b63d5c1a5824b0136051c08a880681370bdc1b482790cbe0f6c7ab824b049a08641a580eb0eba2634642818703be288c2c388050a52026c093400181720002167cd33000106960d280008453140400041ad84520002057c0af0359035606a8000803702bc00d42cb8a5e0002164c8a7000108fe11f8000858f0e3c0004217842e0002162c50f000101460288000858316b400042bd908e000215dc811000100fe01f8000857321cc000414f829e000215bc58b000107360e68000856b110c00042b3870e0002158c46f000109861308000855f11c4000427f84fe0002156c507000108861108000854b136c00042a38c4a0002150c3430001085610a8000853f02bc25c429d8ef2000201ec03d00010a6e3498000852b0f3c00042918d8a0002146c3b5000100960128000851320a400042878d760002142c69700010836106800085071d1c00042818e76000213dc72b000109e6347800084eb3734000426d8fd60002135c33b000109a63a2800084c716d4000425f8522000212dc7e700010966182800084a3216c000422d845a0002122c6170001090e21d80008313062400040ab81560002120cdb3000105a60b48000847b2554000423b84b6000211cc9bb000107ee0fd8000846b11fc000423392be0002111c4fd0001087e2d88000843b0acc0004147828e000210dc6ab00010866240800084271984000421193fe0002107ca7d0001082e3cf8000841311440004203906e0002100cad5000107f640d800083f318cc00041f58de200020f8c8330001078625d800083bb1abc00041db980600020ecca750001072e20080008393338400041c386a200020dec7410001014e0298000837334ec00041b78d9200020dac6f7000106ce680800083633c7400041a19d6a00020cdc6ed00010656765800083272d8c000418d9cf600020c5cac90001061e7368000830336f4000417d948600020bdc85d000105de6d1800082e3346c000416b99ae00020b2cce50001057e627800082bb3024000415b966600020acc9bf0001055e2cd800082a71a2c000414d8c1600020a4c6010001050e1048000827f086c000413d8446000209ac20f000104ce21b8000825f15cc00041298d220002091c4390001047630180008237181c00041178c120002087c60d000103fe307800081f3178c00040ef84320002073c42f00010366219800081af1994000409f813e1922032c06510d224cc00088e908a213ac334855b0a1e088c107803d162e0c5c37040d1800207342288661137e05fc06886d7162e113c12188aa81a30004333855106f602dc0e3837d02b232345d08117048e24c2059c00108a218345318e6d04fa34dc28b4065926600044748903025a034403288ad0cb202cc111846301ad02ce000866908a2036436f8463087a03f430688570166144a06cc903025a0194456865901af00042288c3b1b6e264a046c5a30afa137c18840658002114433089bf04320dd430584630de2019421c8325011a090c282850d193d034600088e908a2087c1d6866901a203f43f184630dc10346000826b0e4e1a6c40386ad04f637942b9880e816716240be859e81630f5409740af8bde0002056c4cf0b9d02961a983c501de163a051c1d5112623a451580ee813b21dc07e8434811f038c08a816a8117039c07c880680eb0db417b807515e6092c72d4081800628d40408802810b201420540198ec60ddc1d68787003101de3f7840680e7084416f8375075a1adc20683d50fde0abc04e80a3055a19dc14d406987b62c0202dc66908a61a8c30e405987920f7c1ee882f194a3c4a02bc56908b100ee451800311f100a637f83650705005e00b81c706a60f141ed8028807317743f2869e806f0ebc0cd4029876e101a013c00303a2046a00bc1c706f60edc20382e50279004636e82950cf9002e55a8192800f19a427185a1089a14d2002c11d1a820b8458c806d07d217e2000c017000a0004008802700720ec41db800709a20e8c0bd812d0016263421583f7019e01e471c86371b4e3844099400b804e0044000800500162754014840b17420b742d486f50e262c143344029800a00040058007025a156400880270076021401c83b11b4e005c3f780d702b6022a005c00500020044013803b000e005c01c83b1076e1aa41d1817b09a2002c067840b17420b742d486f50e2619a46d38637160a084c41a8a650fd9002e01c83b10fde0f4c0058da70b4a015c51c87ed14a2016446c400b9b4e))) (q (q (ReplayFast.packedGroup 6 0x18f205cc2f70cbe092405c81c306d607746244005800a24ca032c2bb00c208ca002c065000e000c00280bb01b900160038065004200144c480ab92c202462a280f6800b01940e3800706e2000c010800505de264c4c488e9115a14ec1b18388800b155c002406580ca24ca03dc2230ca9019600383db00ca21a4474807b05e222b4010898912c21524575407b804226244348549054222b4027888880ef197c10486a50da50196003835304c6014e64a8be9109d00ce2d1887d0ed1001e01080070066014c49480650cd201dc05580910c4601ea056c6690afe168c2e68421006901de06688ef00ee30ba03dc6a300b607a415e4077807e01ec4bc4065800e00cc0298209052203bc03281d90252054c334807700f60a6406180e7082e09a4004857f0b461c4c4de8f450159039e651825e818703bc10482fb033d01ee17c8ae90afe069a029c0210762030c43a81a9019a0904313801318c631141ae86e90cd2066c0fc8a511cad00ce003803300a601ec469807101ab1644046870a80f719a414a81510e0e15fc285407191a60e6c031405380be0334334820900ee014c07683ed137a3d142d480350d460c242bf8c370b9e173427384cf0446119c246814303b1017e5c188d280a700841e98053024624a2029c3d311de03540a58291004224a446980db0d861df43dd892b0a763be42bb81e28067001c0108053078a00cc02f81e5019a03b41e48053024e0f1400c80250cd20f4c03880e70d861dd44e9863114a22cdc37f823110b214ec048807b12b1039e012801900a6033433480211146255c09087e90a7e1d0c4c084c711761a8c184407180a60f141e9802100e2237a066c1290a3901ee263830880bf0e8c6f6805e8067001c02983c50cd207e410d805f01da1fbc1ee81d7099601ec1278e4103d607f40d3857f006501ee07686690412024430e83090dd6099202fc3a307aa1c2c12080cf0afe164c32c8c6280a7006401286690042082410980770402263406680ed07be1fbc5d0805f01ce06cc0a983090afe168c38583f300a612342738e430311017e111807b00be1272076c6690e2603ac2d1830881ab1a8406a40cd87460f54066840881cf050c0b84097816a040a039c3a30d961c2c028c57f02bd00662c883b70e15001e0038019120601cc456835d00421ba44c48509120601cc456835d004226240278051012d037e1bb8a3502fa2dfc08940199266240c0038073115a0d743748021009e262400c8b370e8501ce499806504260824077814d094a0dd403982171aba055c30d40c186ee0ebc076401b875e03fa003c02104120f4c06088e900360f144c48903115a001c1cd8ba502421dd429b85450a76274c4b0899303f21302003c04f115a240c010898901be3b643ba89d30dfe14ec18e8993000e258206fc66912660e5c48d80df0d4a0d8206fc98d035d030649988e900360f1401083d30182039c4c440c1804208240fc8989009e1e8443480c10a4e1a8c41d87d88183037c06081578fde03aa0a8c2090d46055c336809081cf039c456401b80420f4c4c4858f14a2006a06ac6690412169422680d5090504ee33384e3031101460fc820903e220ec02881350d461f6c0a6412394a2248a08ec3ad04f21fdc2094107820e22b2076ca3501da05f4089c329027a201a07fc37502b605ac0be82fd02ee105a073c31d12c1001e0fc820903e220ec0ee820d0d4608c45078105000e04bc00980e701fd006e12b801a80ef19a4352807681a30ddc09e80f10f79030e1d8821306ea0594705816b01de0bf40bb841703b102ce102817d146a1f3c0ca8e2880cb03bc10540518cce08240fc844d14a607f2010c06500420824334855b00a208642d1818b0382054418640ab8412054c13e409f82a630ba03cc21900a101964998065056e00841b883db0ab61d740ea80eb0816061c2548079017603d4158407980420dc415b809f00420dc42ae80ab03ea083411082a705562c5c20182750276270a032c065126501de123821080cb01e403280b3061601dc01081d50ab62ea448188ad009e246c57b890f0ef6044c3978d4b0462024628b81f900b501de01081d501a20dec0c7863b00ed01e6032830b016624cc0618209004219a42ad818b03aa0f54075871300f2061c2d482510122161c1a240c38cd2082410981590186048c3518143162e1b844788307030e121c30d811a818708242f08021039a056456981bd089d02ce01082090ab6058c061893303aa08640978289016605fc106811d045e201a097c12f02ae32120c5c4df13ae09640c5848c82c700842ad8669041207341098159054608a4143820702c6137c2d1857d02a215d4043819d099e172a114c20904260564151826d0eee081c4eb84168433168c2be85cc835f0f541cf81ae837b3cac61d419b8412179c65685e0818719a401082090aba07e40fa817f14a6083411084df083201fe0718274804301fc0cd8383018600841ed80eb004a0adc43c89d50eba06f41db812918c61fa472b4021856e197c27580630726008413d82950b0638fc114823f0319030e03f819b0cbe082406189d505ee18a40d3c12902a63cda0cdc8691266069c032830b00fe0bc43ae83db01d6066c10c826a84a31e44128426b812a0d9409c826a843307d425a87f30f22167c0f0849f005e204c0e785c68337) (ReplayFast.packedGroup 6 0x6401283db0a9e14c40ef80290586060c1738ca503a619140998102803f00143728007002607540008019004a021c00f863f00620e6c01980470c721b0c3bd872f0dfe14ec0ff88a4808f001431f88f905d61dac4514033800a004c0ea855f000e000403d8018806300140008019000e007c31f801303aa021c37288df04ba2382014c1bf0109008e002849100ad004e0028001070600640668007002606a41d88875136e090412f800902021fe40b58c4503ce318a009c00500020e0c00380230c7e004c014804d00a6011c0024029800a1b9401488de8047001437280010706042c31f80130dfd007e2a9806480371c2c02887088027001c29b80650d65001e0118001800a1b940098007055e262401989930a76041c0028013000e0abc019835b01be0ddc0ea855f0006035c077823500c2090c5538001003e06b424d83f50b52045c15486f4800f0014009801b11d2001c2c78903009e26240198031132622b429d8062809f0014175821d115a191c11b804f07361cfa027c29d047a157c13f812f05122c5c03f88068063000c044401390d2004c4c4803110d2013c1af804d1205013e002863f10d2004c4c480478a921ec2009c005010621a437280d9047a12d4038804f06b6264c45680130a860d9c2c38c8501f201d406480fd01d2140c23188070dc204d42a7810f12061ccc33b8673046e043448d81db05e6094c3c083dd008e01da018c0311159020e00288690dca23a41b2863f0106001431f886911d20d9437280710179001e0ea800306e20f6c05d854f0eba077c14582db05c6192408f8006811300140ea855f003601ee06b837b00f500ce0ea855f0036169433585cd0d6a00cc5e64087800a0d4c2af83c501ae01ee0308aa70002025a03bc6f50b6e11d203ac0f901b209d40c98d310dbe13840e4810f064a19cc1f987108027013c25a823d01b20a045b781e1013a1b6c36f84e1039203f40db807500ee1314009407788ea23742e34075800a19dc33981ef0a621c441ee8252809f0dd40274071896a01962d2866b095e1da202cc63f0009013e077822d009e1b5436e871f0649013e07782388037006c060801b009e073c474898900ca01c4456805910fe25d44c94059800a22b416b81f706c618fc372855f120622bc11b82eb0d3a352c37f8bc10eca14ec06489d3132601641934071800a006c47480650dca157c0e7800301ae0dec0308aa70162163c481871b016a032448d88ed14ce214c0a189c712820912032c0050036013c4c48215115a191c1b18267115e1a7445d8a65053d013e2af80b7083a078200dc04f00ca006c43489890063001432384268037006c1d7836918ea00c40ca401b800a1b94032863f0036212c23d8b371145006e1d7801a80cb12d420e80fb03c1013e00286e510d223a41b2804f115a191c59b800508aa21a402788ad0c8e262420e82830a862222027c00510d20d94372863f01061074027822d0115018e32388888037035c077801b02b61b740a6405d8dca287202dc6dd01f23cda027c22d01b207ec28a813f162d012633981b280630bf4072832280430f8c0bc400782ea04640504005800e197c0108209000a00c4165805b0092051c066843f009e019417b82cb06da018c32f81c9063e052404c805d0e0e18842c4803480cb0ad403a836d059600847138ee51cb613a451e81410159012600380310092016c002812700420ad44948f6900ca25cc53286a3117624aa032c005041200c4010800700b6197c06682f70e0e069c09d856f0ac21c92031c321146e072202dc0070062012400282cb056a197c010805b0abe08ec02e80e1015a13a202ece27034604540e4405b804224a41c18f691132152432c86ff0dce24ac0ee844d019e16942a983410a59013e08d814d01ce0722024c065017100c6003804900ca00c402780710062001c0248065000a0354469404f8062001c0248065000a234c046828c8063001c0248065004200140438031019a013c29886a30eba318c0888e56809f033429886a30eba30c2018c37100ca00840fc8025009e07542af805b00ba132c0e9847d0062040a02dc65f04122e8c20582e7049a0b0c30e403b824200ea024c021009224a446981391dde048c002804911a601dc003865f03f2086c03d839b00c6092402d82b3185e05e42d186b080f7086c0fc865f04120a54148820303fa0b040318c0d041a33741c98397031203142738907051e30ba03bceef027200844948123000a001c32f820903f2086c16380770112241c1ca80630492083c111805b00f6189c14c818909ce106c0bd81ee811307e432f802104120bfc1f183ab071a0e2c41d829703b901260038005070600841788049024e0f6c075875d019a30c43f8882a8093001400382f1041207e410d8025009e0f6c075875d0091021e00c80048093004c0048048809f197c18187f3031207f4273825e8093089420b814c800b001c00280491266013c05580df073a0bdc41381d1010e0224195836d023a051c32f820903f212dc40381350496205c0f7867b0531013e18580210fd9012606e8007000a0bdc32f8021017226244998869115a0da413c83db0a92034c1b38349069608c4082804f12c2197402481370eaa1cbc635404f85ee197c1ed83690692092c13488070df6013c09840dd800e001449980c3875e)) (q (ReplayFast.packedGroup 6 0x6c00588d30dca0a5415182c701b600741a9826f00be14ec00f8923088e0334383857712e63be40c6851b0f6610fc2868b210f7e01543a5401f801e035c0c08260803b003c002801b00020a8c14a82570c7e1c1c4b98a65036a059c06b82728037006400089288033003c002855b003a03d43cc801b001627b42ac8019104a144466d8aa1008207240d381168037003c07a855b0035007600780050002156c469801d04ae191c00f80c901e6038c75f8185035a002c2ac81cb01b214140208117052a07dc16b800711de153c12d401f801e156c3cc800b0ab2144466d86d7034e275200ec00f00022264005801d008a05a443c401d801e00042ad855913da06c4400814303961e6466d818705261c2c0e2816880370de41524019801e15740f04017825a003e0008855002e3da4777886d11a6153c0e182f701de003c49980cd0026006461780d71b3a063200cc0cd0026069c02d8116802f0014000863f0dca2154499816d0002033415989d502d2054c2a78013185d003e00081c30e1a096c04d400b800224ca001c9230003000c0058001003a005c1ed84d9012206a2000c0050006002c17b83690e860f6c2a7801906960d2400f8199001e041411880cf108238dc4c9891b0c82111c2a0810901961ecc00081a901a613545c88a251df2125c3e284250af2177c3a786188003002c2a7801f00060da4000801b038601a40748806803f000c00582f7136e21d40d3401b8016006c001401d8006002c1b480f5058a156c04782b1026a3372000c0050002010c1f0800b0a9e000c17b836907b60d2c13c801d01d2311c7b5880503bd0076002800300160da417b854f07b60d242948135027a23d458b82bf059a077c37a85b90b7e144200dc13d01fa14a200cc00b0186000a00bc00b0006051c1b4800112c20ec451a817d0f8d004e00284911135003e001800112c20ec450b82411bda008c72b400b8006006c1bb800f000a000c00d801706ee0004006835d0d3a002c1d880d1048237b443a88bb146a05f43e3804d1171002e002801706ba000c00d82570032075400080430182002c009401983aa000c1bb800109d603d4162855b08b61e6409a813d007a1b4403380a7162e0c5c20580150a261bcc0dc400f801e240a00bc00300360ddc05980171206000c1d88e0b0101005e00280010086006c0018377016603bc01b801907620754164800b034a031c11a801f07be1fbc1ee83f5025609dc6e1862f04aa0b3c064802d002e18b437784911115005e002800306ee02cc0d280ef0032007c1fa8277006e000402183b103aa0b2400580c707be1fbc0358093046a0ae40b783c9123618fc37280171326111c01c81a909aa15144a68841025a009436b86f3032215d425f84c9190a19f433f83d7004e1e743d98d2108ae245400e804a804f0bcc3c680290d8e0582012c1ed0069007e002800306ee02cc07782c903aa00042058ba105ba16a437a8713160a18b4421815d0916367200dc0050dca000c000801b11e6214448183b1142e09046f68deb188a23e4011822b0db2059444a401b800a18fc3a1835f000200bc3d8401980060dd427a4017800600044b087571139003e1d880d1146a05f4401400b8b4a19ac2aa85cd0d6a15ac5e64003800a0004018800b000601040198017115a0d8c0074017800a07541b881df0eba153c00080cd00a214c402d80490c21003e002800107b6033c3ff89608017001401881d50002010c00583c50082003c00c801707c2169433585550a5636ac35a86db09c63cdc0d9867311750066000803103aa002c1e2890300a2079200bc00503aa0004009802500320e6c02880470d0625644ba889c802725840268992801f00141e288d9119e224c006869d1176013a005c00500620754000837b034a004c00d83d507be1fbc1ee8ba1001600ec2c780a5002e033400f802700d61c1c0a98173160a052436685bd001d00ee002837b00361fbc31d839307ba0f2431f81d5000200ec029890311e6007c41188fa80a70dec0a2844b004d00ee002837b0c760e4c000801912c2240c0a287fe803700141bd81a503aa00040218ae308162e8416e85a909ca1bd41f8869d0c222c1429b855b01f2122c26787130b9e15dc0d9827102ba36740aa81050036163c00b833706b223ec01d870101b61ecc48a401b80ba0012009c257006223a4051801b002501462ad80788037001400c801b00e60dec0d281d500020f7c3f783dd07ea007c005806b0e0e057c58281490b46003e01a82770dae09542ba800f02dd004e00280cd000223641bd81a504ae0754096804315c6033c20584cf11c22e8416e80af0b521bd438983f10b9e1a7458286d50ab615dc00988df04e213540ae841f1b3a13c40aa81bb0f65007e00280cd00860f842d2866b0aaa323403e845914c2007c286818c809f2384026c823000900c600286e5000200bc3a1803100660d9450e4033800a1d742a7800111d203340af804d00b6275402081b280630014000802f0dca042c50e402f800a010c49d83e1012a22d442f4029800a111c37287bf0fc214841968618802706cc251811a800f33cc0024001800a0004009855f03aa033400383b110ea0ddc06884d9146a0f64120840d02fa106c308812501521fba00fc02f0205001e00f8005002621fc1ad8371000607542af80070002) (q (ReplayFast.packedGroup 4 0x87c08b80d70031000e00580cd000e007c0778043002e012c0a7803f0dba0bec00980330012088c0a9801100061a9c026801b004500e601c801e8097001c0058c6d051900060008ed4801f1194007403f9086003a00dc687001d0036000803f003500160068004805700ac00740499642003a023c5f9001d011600780011cb5005e00b8a6a808708d40074041828e003a01ec00f12d6001201dc1a1001d00e60008edf001d00de000856c806b0004617403380022002018c53b003500be3728004805b0154007402981e2003a00cc019087d009e00c84e8804b05540074023800224aa010c0410009007e0008898803b0004477401586da003a003c001000a006c31f86e5003a22646fb819700360014000800b003a2264469863f003e036c00a868d03ee001c47782b30042033a00ac00f000a15542d2866b11760fbc22c86a705362c840c681b5002a11a4020401f801e15542c8801e803b000400c88d300160074011835304de017c28c80250a9e0acc066801302f2016c17f86e103e601ba012c0010b22153c06687070026027a011c0050036002c31f802314ca001400d8001001e234c00e800b04ae24ac0b3868312460acc2d2817910fa089a011c01b000a18fc372825d0002003c2c8892b0aaa007e33583bc803b00140008019001e) (ReplayFast.packedGroup 3 0x3800100820bdc00183530012001c0008041008600ac01985190a9e096c00980268003001c0018001001600dc1a9803b01de010c025801d019a003401a80f902a60634383811701ae143400c803f064a00b400886a70036012400780250e2606ac05f4003800e001400e804105ee005400182570013002c2a7803d17560ab40668013035a04d401a81a7004e045c28d806d0042012402340058006016401780050d3a22ec004802280070164017801f000600ac004c0310dfd000e003801f01de002c01c83a7003a00340668003006a00a402280f902a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483619 : (runProg 6 (evenMask 217) (s2483619,get4 s2483619 0) p2483619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h32 h56 h58 h60 h64 h122 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u56 Z3269 56) 60) 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2483619 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3837,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z882,Z1646,Z2580⟩,⟨⟨(R u7 Z316 7),Z3970,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1022,(R u37 Z1879 37),(R u56 Z2757 56)⟩,⟨⟨Z488,Z4045,Z488,Z488⟩,(R u121 Z1276 121),Z2148,(R u57 Z3123 57)⟩,⟨⟨Z678,Z4132,Z678,Z678⟩,Z1469,Z2359,Z3572⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3909 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,Z909,Z1723,Z2627⟩,⟨⟨(R u71 Z364 71),Z3989,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1098,(R u101 Z1935 101),(R u56 Z2813 56)⟩,⟨⟨Z535,(R Z4066 u32 32),Z535,Z535⟩,(R Z1336 u122 122),Z2194,Z3318⟩,⟨⟨(R u71 Z739 71),(R Z4156 u62 62),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1529,Z2409,Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3935 u62 62),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z945,Z1761,(R u56 Z2653 56)⟩,⟨⟨(R u65 Z428 65),Z4008,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1163 71),(R u56 Z2023 56),(R u57 Z2920 57)⟩,⟨⟨Z576,Z4088,Z576,Z576⟩,Z1384,Z2232,Z3382⟩,⟨Z791,Z1547,Z2470,Z3718⟩⟩,⟨⟨⟨Z187,Z3952,Z187,Z187⟩,Z995,Z1848,Z2677⟩,⟨⟨Z469,Z4026,Z469,Z469⟩,Z1220,(R u121 Z2100 121),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z602,(R Z4112 u62 62),Z602,Z602⟩,Z1408,(R Z2273 u124 124),Z3498⟩,⟨(R u65 Z840 65),Z1590,(R u121 Z2516 121),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,Z894,(R Z1656 u128 128),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z321 71),Z3974,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1032,(R u101 Z1891 101),Z2772⟩,⟨⟨Z497,Z4052,Z497,Z497⟩,Z1282,Z2156,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z699,(R Z4138 u62 62),Z699,Z699⟩,Z1476,Z2367,Z3578⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3919,(R u65 Z66 65),(R u65 Z66 65)⟩,Z913,Z1732,Z2641⟩,⟨⟨(R u71 Z368 71),Z3993,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1117,(R u101 Z1939 101),Z2850⟩,⟨⟨Z544,(R Z4070 u32 32),Z544,Z544⟩,(R Z1340 u122 122),Z2214,Z3327⟩,⟨⟨(R u71 Z746 71),(R (R Z4167 u62 62) u63 63),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1535,Z2418,Z3663⟩⟩,⟨⟨⟨Z161,Z3939,Z161,Z161⟩,Z952,Z1787,Z2657⟩,⟨⟨Z440,Z4012,Z440,Z440⟩,(R u71 Z1171 71),Z2052,(R u57 Z2924 57)⟩,⟨⟨Z583,Z4093,Z583,Z583⟩,Z1389,(R u60 Z2239 60),Z3388⟩,⟨Z797,Z1553,(R Z2482 u128 128),Z3724⟩⟩,⟨⟨⟨Z247,(R Z3958 u62 62),Z247,Z247⟩,Z1000,Z1856,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z476,(R Z4032 u62 62),Z476,Z476⟩,Z1235,Z2112,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z628,Z4116,Z628,Z628⟩,Z1421,(R u101 Z2304 101),Z3510⟩,⟨(R u65 Z849 65),Z1597,(R u121 Z2529 121),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3897,(R u65 Z32 65),(R u65 Z32 65)⟩,Z901,(R u37 (R u1 Z1672 1) 37),Z2594⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3980,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1060,(R u101 Z1901 101),Z2796⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,(R Z1312 u58 58),(R Z2166 u122 122),Z3255⟩,⟨⟨Z704,Z4142,Z704,Z704⟩,(R Z1499 u125 125),Z2371,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3923,(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,Z1751,Z2645⟩,⟨⟨Z387,Z3999,Z387,Z387⟩,Z1125,(R u37 (R u7 Z1971 7) 37),(R u56 Z2862 56)⟩,⟨⟨Z554,(R Z4074 u32 32),Z554,Z554⟩,Z1363,Z2220,Z3337⟩,⟨Z754,Z1539,Z2430,Z3691⟩⟩,⟨⟨⟨Z178,Z3943,Z178,Z178⟩,Z966,Z1814,(R u60 Z2661 60)⟩,⟨⟨Z452,Z4018,Z452,Z452⟩,Z1177,(R Z2061 u120 120),(R u57 Z2928 57)⟩,⟨⟨Z588,(R Z4101 u63 63),Z588,Z588⟩,Z1393,Z2253,Z3432⟩,⟨Z801,Z1581,(R Z2486 u128 128),Z3757⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3962,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1009,Z1862,Z2722⟩,⟨⟨Z480,Z4037,Z480,Z480⟩,(R u57 Z1245 57),(R Z2138 u58 58),(R u121 Z3036 121)⟩,⟨⟨(R Z647 u69 69),Z4120,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1426,(R u101 Z2317 101),Z3531⟩,⟨Z864,Z1605,(R Z2562 u58 58),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3903,(R u1 Z37 1),(R u1 Z37 1)⟩,Z905,(R u101 (R u65 Z1698 65) 101),Z2618⟩,⟨⟨(R u7 Z340 7),(R Z3984 u32 32),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1073 u69 69),Z1931,(R Z2802 u120 120)⟩,⟨⟨Z525,Z4060,Z525,Z525⟩,Z1320,Z2170,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z722 7),(R Z4148 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1508,Z2377,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3927,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z932,Z1755,(R u60 Z2649 60)⟩,⟨⟨(R u65 Z421 65),Z4004,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1997 71) 101),(R u64 (R u56 Z2870 56) 64)⟩,⟨⟨Z572,Z4083,Z572,Z572⟩,Z1367,Z2225,Z3352⟩,⟨(R (R Z783 u32 32) u48 48),Z1543,Z2463,Z3712⟩⟩,⟨⟨⟨Z183,Z3948,Z183,Z183⟩,Z973,Z1842,(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨Z458,Z4022,Z458,Z458⟩,Z1209,(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨⟨Z595,Z4106,Z595,Z595⟩,(R u60 Z1398 60),Z2260,Z3439⟩,⟨Z805,Z1585,(R u57 Z2493 57),Z3778⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3966,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1018,Z1868,(R u101 Z2738 101)⟩,⟨⟨Z484,Z4041,Z484,Z484⟩,(R u121 Z1268 121),(R Z2143 u58 58),(R u121 Z3040 121)⟩,⟨⟨Z652,(R Z4128 u62 62),Z652,Z652⟩,Z1434,Z2336,Z3566⟩,⟨Z877,Z1637,Z2568,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,Z1653,Z2583⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3971,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1023,(R u37 Z1880 37),Z2760⟩,⟨⟨Z491,(R Z4048 u62 62),Z491,Z491⟩,(R u121 Z1277 121),Z2150,(R u57 Z3124 57)⟩,⟨⟨Z681,(R Z4133 u48 48),Z681,Z681⟩,Z1470,Z2361,Z3574⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3910 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,Z910,Z1726,Z2630⟩,⟨⟨(R u71 Z365 71),Z3990,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1101,(R u101 Z1936 101),Z2843⟩,⟨⟨Z538,(R Z4067 u32 32),Z538,Z538⟩,(R Z1337 u122 122),Z2195,Z3319⟩,⟨⟨(R u71 Z740 71),(R Z4157 u63 63),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1530,Z2411,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3936 u62 62),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z947,Z1763,(R u56 Z2654 56)⟩,⟨⟨(R u65 Z430 65),Z4009,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1165 71),(R Z2033 u48 48),(R u57 Z2921 57)⟩,⟨⟨Z577,(R Z4090 u48 48),Z577,Z577⟩,Z1385,(R u60 Z2233 60),Z3384⟩,⟨Z794,Z1550,Z2472,Z3719⟩⟩,⟨⟨⟨Z188,(R Z3953 u48 48),Z188,Z188⟩,Z996,Z1849,Z2683⟩,⟨⟨Z470,(R Z4027 u48 48),Z470,Z470⟩,Z1222,(R u121 Z2102 121),Z2999⟩,⟨⟨Z605,(R Z4113 u63 63),Z605,Z605⟩,(R u60 Z1409 60),Z2276,Z3505⟩,⟨(R u65 Z843 65),Z1592,(R u121 Z2519 121),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,Z895,(R Z1657 u128 128),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z327 71),Z3975,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1054,(R u101 Z1892 101),Z2784⟩,⟨⟨Z499,Z4053,Z499,Z499⟩,Z1288,Z2158,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z700,(R Z4139 u63 63),Z700,Z700⟩,(R Z1495 u125 125),Z2368,Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3920,(R u65 Z67 65),(R u65 Z67 65)⟩,Z914,Z1735,Z2642⟩,⟨⟨(R u71 Z369 71),Z3994,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1120,(R u101 Z1940 101),(R Z2855 u120 120)⟩,⟨⟨Z545,(R Z4071 u32 32),Z545,Z545⟩,Z1341,Z2217,Z3328⟩,⟨(R u71 Z748 71),Z1536,Z2420,Z3665⟩⟩,⟨⟨⟨Z162,Z3940,Z162,Z162⟩,Z958,Z1788,(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨Z441,(R Z4015 u62 62),Z441,Z441⟩,(R u71 Z1172 71),Z2055,(R u57 Z2925 57)⟩,⟨⟨Z584,Z4094,Z584,Z584⟩,Z1390,(R u60 Z2243 60),Z3390⟩,⟨Z798,Z1564,Z2483,Z3738⟩⟩,⟨⟨⟨Z261,(R Z3959 u63 63),Z261,Z261⟩,Z1002,Z1857,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z477,(R Z4033 u63 63),Z477,Z477⟩,(R u57 Z1239 57),Z2117,(R u57 Z3013 57)⟩,⟨⟨Z629,Z4117,Z629,Z629⟩,Z1422,(R u101 Z2307 101),Z3512⟩,⟨(R u65 Z851 65),Z1598,(R u121 Z2532 121),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3898,(R u65 Z33 65),(R u65 Z33 65)⟩,Z902,(R u37 (R u1 Z1677 1) 37),Z2604⟩,⟨⟨Z334,Z3981,Z334,Z334⟩,Z1062,(R u101 (R Z1904 u69 69) 101),Z2797⟩,⟨⟨Z520,Z4057,Z520,Z520⟩,(R Z1313 u58 58),(R Z2167 u122 122),Z3256⟩,⟨⟨Z705,(R Z4145 u62 62),Z705,Z705⟩,Z1500,Z2372,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3924,(R u65 Z71 65),(R u65 Z71 65)⟩,Z919,Z1752,Z2646⟩,⟨⟨Z410,Z4000,Z410,Z410⟩,Z1126,(R u37 (R u7 Z1973 7) 37),(R u56 Z2863 56)⟩,⟨⟨Z555,(R (R Z4077 u32 32) u62 62),Z555,Z555⟩,Z1364,Z2221,Z3339⟩,⟨Z758,Z1540,Z2432,Z3707⟩⟩,⟨⟨⟨Z179,Z3944,Z179,Z179⟩,Z968,Z1817,(R u60 Z2662 60)⟩,⟨⟨Z453,(R Z4019 u32 32),Z453,Z453⟩,Z1182,Z2064,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z592,(R Z4102 u63 63),Z592,Z592⟩,Z1394,Z2254,Z3433⟩,⟨Z802,Z1582,(R Z2487 u128 128),Z3763⟩⟩,⟨⟨⟨Z287,Z3963,Z287,Z287⟩,Z1012,Z1865,(R u101 Z2729 101)⟩,⟨⟨Z481,Z4038,Z481,Z481⟩,(R u57 Z1248 57),(R Z2140 u58 58),(R u121 Z3037 121)⟩,⟨⟨(R Z649 u69 69),Z4121,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1428,(R u101 Z2320 101),Z3534⟩,⟨Z866,Z1633,(R Z2563 u58 58),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3904,(R u1 Z38 1),(R u1 Z38 1)⟩,Z906,(R u101 (R u65 Z1703 65) 101),Z2619⟩,⟨⟨(R u71 Z361 71),Z3986,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1075 u69 69),(R u101 Z1932 101),(R Z2803 u120 120)⟩,⟨⟨Z526,(R Z4063 u62 62),Z526,Z526⟩,Z1325,Z2179,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z723 7),(R (R Z4151 u48 48) u62 62),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1517,Z2380,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3928,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z935,Z1756,Z2650⟩,⟨⟨(R u65 Z422 65),Z4005,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1146 7),(R u101 (R u71 Z1999 71) 101),(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨Z573,Z4084,Z573,Z573⟩,Z1372,(R u60 Z2226 60),Z3353⟩,⟨Z787,Z1544,Z2465,Z3713⟩⟩,⟨⟨⟨Z184,Z3949,Z184,Z184⟩,Z991,Z1843,(R u56 Z2666 56)⟩,⟨⟨Z459,Z4023,Z459,Z459⟩,Z1210,(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨⟨Z596,(R Z4107 u48 48),Z596,Z596⟩,Z1402,Z2262,Z3456⟩,⟨Z806,Z1586,(R u57 Z2497 57),Z3780⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3967,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1019,Z1869,(R u101 Z2742 101)⟩,⟨⟨Z485,Z4042,Z485,Z485⟩,(R u121 Z1270 121),Z2144,(R u121 Z3041 121)⟩,⟨⟨Z670,(R Z4129 u62 62),Z670,Z670⟩,Z1437,Z2347,Z3568⟩,⟨Z878,Z1638,Z2573,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,Z891,(R Z1654 u128 128),Z2586⟩,⟨⟨(R u71 Z319 71),Z3972,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1025,(R u37 (R Z1888 u5 5) 37),(R u56 Z2766 56)⟩,⟨⟨Z493,(R Z4049 u63 63),Z493,Z493⟩,(R u121 Z1279 121),Z2152,Z3204⟩,⟨⟨Z690,Z4134,Z690,Z690⟩,Z1474,Z2365,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3914,(R u65 Z64 65),(R u65 Z64 65)⟩,Z911,Z1727,Z2632⟩,⟨⟨(R u71 Z366 71),Z3991,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1102,(R u101 Z1937 101),Z2845⟩,⟨⟨Z540,(R Z4068 u32 32),Z540,Z540⟩,(R Z1338 u122 122),Z2196,Z3321⟩,⟨⟨(R u71 Z742 71),(R Z4160 u62 62),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1532,Z2414,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3937 u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z948,Z1765,(R u60 Z2655 60)⟩,⟨⟨(R u65 Z431 65),(R Z4010 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1167 71),Z2048,(R u57 Z2922 57)⟩,⟨⟨Z579,Z4091,Z579,Z579⟩,Z1386,(R u60 Z2237 60),Z3385⟩,⟨Z795,Z1551,Z2474,Z3721⟩⟩,⟨⟨⟨Z189,Z3954,Z189,Z189⟩,Z997,Z1850,Z2689⟩,⟨⟨Z472,Z4028,Z472,Z472⟩,Z1225,(R u121 Z2106 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z609,Z4114,Z609,Z609⟩,(R u60 Z1410 60),(R u37 Z2287 37),Z3508⟩,⟨(R u65 Z845 65),Z1594,(R u121 Z2523 121),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,(R Z1658 u128 128),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z328 71),(R Z3978 u62 62),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1056,(R u101 Z1898 101),Z2786⟩,⟨⟨Z503,Z4054,Z503,Z503⟩,(R Z1310 u58 58),Z2161,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z701,(R Z4140 u48 48),Z701,Z701⟩,(R Z1496 u125 125),Z2369,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3921,(R u65 Z68 65),(R u65 Z68 65)⟩,Z915,Z1749,Z2643⟩,⟨⟨(R u71 Z370 71),(R Z3997 u62 62),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1123,(R u101 Z1941 101),(R Z2856 u120 120)⟩,⟨⟨Z546,(R (R Z4072 u32 32) u48 48),Z546,Z546⟩,Z1349,Z2218,Z3333⟩,⟨(R u71 Z749 71),Z1537,Z2424,Z3670⟩⟩,⟨⟨⟨Z163,Z3941,Z163,Z163⟩,Z961,Z1799,(R u56 Z2659 56)⟩,⟨⟨Z446,(R Z4016 u63 63),Z446,Z446⟩,(R u71 Z1174 71),(R Z2058 u120 120),(R u57 Z2926 57)⟩,⟨⟨Z585,(R Z4099 u62 62),Z585,Z585⟩,Z1391,Z2250,Z3408⟩,⟨Z799,Z1565,(R Z2484 u128 128),Z3754⟩⟩,⟨⟨⟨Z264,Z3960,Z264,Z264⟩,Z1003,Z1860,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z478,Z4034,Z478,Z478⟩,(R u57 Z1242 57),Z2126,(R u57 Z3014 57)⟩,⟨⟨Z635,(R Z4118 u48 48),Z635,Z635⟩,Z1423,(R u101 Z2311 101),Z3515⟩,⟨(R u65 Z853 65),Z1600,Z2537,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z903,(R u37 (R u1 Z1678 1) 37),Z2615⟩,⟨⟨(R u7 Z335 7),Z3982,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1070 u69 69),Z1905,Z2798⟩,⟨⟨Z522,(R Z4058 u48 48),Z522,Z522⟩,(R Z1314 u58 58),(R Z2168 u122 122),Z3257⟩,⟨⟨(R u7 Z710 7),(R Z4146 u63 63),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1505,Z2374,Z3632⟩⟩,⟨⟨⟨Z87,(R Z3925 u48 48),Z87,Z87⟩,Z922,Z1753,Z2647⟩,⟨⟨(R u65 Z415 65),Z4001,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1128,(R u37 (R u7 Z1974 7) 37),(R u64 (R u56 Z2867 56) 64)⟩,⟨⟨Z569,(R (R Z4078 u32 32) u63 63),Z569,Z569⟩,Z1365,Z2222,Z3341⟩,⟨Z759,Z1541,Z2434,Z3708⟩⟩,⟨⟨⟨Z181,(R Z3945 u32 32),Z181,Z181⟩,Z969,Z1818,Z2663⟩,⟨⟨Z456,Z4020,Z456,Z456⟩,Z1194,(R u57 Z2067 57),(R u121 Z2936 121)⟩,⟨⟨Z593,Z4103,Z593,Z593⟩,Z1396,Z2256,Z3436⟩,⟨Z803,Z1583,Z2488,Z3775⟩⟩,⟨⟨⟨Z290,Z3964,Z290,Z290⟩,Z1015,Z1866,(R u101 Z2732 101)⟩,⟨⟨Z482,Z4039,Z482,Z482⟩,(R u57 Z1254 57),(R Z2141 u58 58),(R u121 Z3038 121)⟩,⟨⟨(R Z650 u69 69),Z4122,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1431,(R Z2325 u125 125),Z3563⟩,⟨Z871,Z1634,(R Z2565 u58 58),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3906,(R u1 Z39 1),(R u1 Z39 1)⟩,Z907,(R u101 (R u65 Z1704 65) 101),Z2621⟩,⟨⟨(R u71 Z362 71),Z3987,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1076,(R u101 Z1933 101),Z2806⟩,⟨⟨Z529,(R Z4064 u63 63),Z529,Z529⟩,Z1326,Z2191,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z733 71),(R (R Z4152 u48 48) u63 63),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1527,Z2382,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3929,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z940,Z1758,Z2651⟩,⟨⟨(R u65 Z424 65),Z4006,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1158 71),(R u101 (R u71 Z2000 71) 101),(R u64 (R u56 Z2877 56) 64)⟩,⟨⟨Z574,Z4085,Z574,Z574⟩,Z1378,Z2227,Z3359⟩,⟨Z788,Z1545,Z2466,Z3715⟩⟩,⟨⟨⟨Z185,Z3950,Z185,Z185⟩,Z992,Z1845,(R u60 Z2667 60)⟩,⟨⟨Z460,Z4024,Z460,Z460⟩,Z1213,(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨⟨Z597,Z4108,Z597,Z597⟩,(R u60 Z1403 60),Z2264,Z3458⟩,⟨Z811,Z1588,(R u57 Z2499 57),Z3782⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3968,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1020,Z1870,(R Z2748 u125 125)⟩,⟨⟨Z486,(R Z4043 u48 48),Z486,Z486⟩,(R u121 Z1271 121),Z2145,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z675,(R Z4130 u63 63),Z675,Z675⟩,(R Z1442 u124 124),Z2356,Z3569⟩,⟨Z879,Z1643,Z2574,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,Z892,(R Z1655 u128 128),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z320 71),(R Z3973 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1028,(R u101 Z1890 101),(R u56 Z2769 56)⟩,⟨⟨Z494,(R Z4050 u32 32),Z494,Z494⟩,(R u121 Z1280 121),Z2154,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z697,Z4135,Z697,Z697⟩,Z1475,Z2366,Z3577⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3916,(R u65 Z65 65),(R u65 Z65 65)⟩,Z912,Z1729,Z2639⟩,⟨⟨(R u71 Z367 71),(R Z3992 u48 48),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1115,(R u101 Z1938 101),Z2847⟩,⟨⟨Z541,(R Z4069 u32 32),Z541,Z541⟩,(R Z1339 u122 122),Z2203,Z3322⟩,⟨⟨(R u71 Z745 71),(R Z4161 u63 63),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1533,Z2415,Z3661⟩⟩,⟨⟨⟨Z141,(R Z3938 u63 63),Z141,Z141⟩,Z950,Z1773,(R u60 Z2656 60)⟩,⟨⟨Z436,Z4011,Z436,Z436⟩,(R u71 Z1169 71),Z2050,(R u57 Z2923 57)⟩,⟨⟨Z581,Z4092,Z581,Z581⟩,Z1388,Z2238,Z3386⟩,⟨Z796,Z1552,Z2476,Z3722⟩⟩,⟨⟨⟨Z190,Z3955,Z190,Z190⟩,Z999,Z1855,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z473,Z4029,Z473,Z473⟩,(R Z1231 u120 120),(R u121 Z2109 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z626,Z4115,Z626,Z626⟩,(R u60 Z1414 60),Z2299,Z3509⟩,⟨(R u65 Z847 65),Z1595,(R u121 Z2525 121),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3896,(R u65 Z31 65),(R u65 Z31 65)⟩,Z899,(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z330 71),(R Z3979 u63 63),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1058,(R u101 Z1899 101),Z2788⟩,⟨⟨Z509,Z4055,Z509,Z509⟩,(R Z1311 u58 58),(R Z2164 u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z702,Z4141,Z702,Z702⟩,(R Z1498 u125 125),Z2370,Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3922,(R u65 Z69 65),(R u65 Z69 65)⟩,Z916,Z1750,Z2644⟩,⟨⟨Z386,(R Z3998 u63 63),Z386,Z386⟩,Z1124,(R u37 (R u7 Z1962 7) 37),(R Z2857 u120 120)⟩,⟨⟨Z548,(R Z4073 u32 32),Z548,Z548⟩,Z1362,Z2219,Z3335⟩,⟨(R u71 Z751 71),Z1538,Z2427,Z3674⟩⟩,⟨⟨⟨Z164,Z3942,Z164,Z164⟩,Z964,Z1813,(R u56 Z2660 56)⟩,⟨⟨Z447,Z4017,Z447,Z447⟩,(R u71 Z1175 71),(R Z2060 u120 120),(R u57 Z2927 57)⟩,⟨⟨Z587,(R Z4100 u62 62),Z587,Z587⟩,Z1392,Z2251,Z3410⟩,⟨Z800,Z1580,(R Z2485 u128 128),Z3756⟩⟩,⟨⟨⟨Z267,Z3961,Z267,Z267⟩,Z1008,Z1861,Z2700⟩,⟨⟨Z479,(R Z4035 u32 32),Z479,Z479⟩,(R u57 Z1244 57),Z2132,(R u57 Z3015 57)⟩,⟨⟨(R Z646 u69 69),(R Z4119 u48 48),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1425,(R u101 Z2313 101),Z3530⟩,⟨Z859,Z1603,Z2541,Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3902,Z35,Z35⟩,Z904,(R u101 (R u65 Z1692 65) 101),Z2616⟩,⟨⟨(R u7 Z339 7),Z3983,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1072 u69 69),(R u37 Z1910 37),Z2799⟩,⟨⟨Z523,Z4059,Z523,Z523⟩,Z1319,(R Z2169 u122 122),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z713 7),(R Z4147 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1506,Z2375,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3926 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z926,Z1754,(R u56 Z2648 56)⟩,⟨⟨(R u65 Z418 65),(R Z4002 u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1988 71) 101),(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨Z570,Z4080,Z570,Z570⟩,Z1366,Z2223,Z3351⟩,⟨Z769,Z1542,Z2462,Z3710⟩⟩,⟨⟨⟨Z182,Z3947,Z182,Z182⟩,Z970,Z1839,(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨Z457,Z4021,Z457,Z457⟩,(R u56 Z1195 56),(R u57 Z2070 57),(R u121 Z2937 121)⟩,⟨⟨Z594,Z4105,Z594,Z594⟩,Z1397,Z2258,Z3437⟩,⟨Z804,Z1584,(R u57 Z2490 57),Z3776⟩⟩,⟨⟨⟨Z293,(R Z3965 u32 32),Z293,Z293⟩,Z1017,Z1867,(R u101 Z2736 101)⟩,⟨⟨Z483,Z4040,Z483,Z483⟩,(R u121 Z1265 121),(R Z2142 u58 58),(R u121 Z3039 121)⟩,⟨⟨(R Z651 u69 69),Z4123,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1432,Z2329,Z3564⟩,⟨Z875,Z1635,(R Z2567 u58 58),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3908,(R u1 Z43 1),(R u1 Z43 1)⟩,Z908,Z1712,Z2626⟩,⟨⟨(R u71 Z363 71),Z3988,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1095,(R u101 Z1934 101),(R u56 Z2807 56)⟩,⟨⟨Z531,(R Z4065 u32 32),Z531,Z531⟩,Z1331,Z2193,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z736 71),Z4153,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1528,(R (R Z2406 u48 48) u63 63),Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3930,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z944,Z1760,(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨(R u65 Z427 65),Z4007,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1161 71),Z2011,(R u56 Z2882 56)⟩,⟨⟨Z575,Z4086,Z575,Z575⟩,Z1379,(R u60 Z2231 60),Z3373⟩,⟨Z790,Z1546,Z2468,Z3716⟩⟩,⟨⟨⟨Z186,Z3951,Z186,Z186⟩,Z994,Z1846,Z2676⟩,⟨⟨Z467,Z4025,Z467,Z467⟩,Z1219,(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨Z598,Z4109,Z598,Z598⟩,(R u60 Z1404 60),Z2267,Z3472⟩,⟨(R u1 Z814 1),Z1589,(R u57 Z2503 57),Z3783⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3969,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1021,(R u37 Z1873 37),Z2753⟩,⟨⟨Z487,Z4044,Z487,Z487⟩,(R u121 Z1274 121),Z2147,(R (R u60 (R Z3076 u58 58) 60) u188 188)⟩,⟨⟨Z677,(R Z4131 u63 63),Z677,Z677⟩,(R Z1444 u124 124),Z2358,Z3570⟩,⟨Z880,Z1644,Z2579,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483619 ok2483619)
