import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 56628540203047) (lf 62128917192781) (lf 1728691)) (node (lf 11879587985) (lf 16040583343) (lf 119311441764505) (lf 3244315)) (node (lf 819742003801809042) (lf 31339772813353) (lf 1843297) (lf 3490135)) (node (lf 35736342749209) (lf 12953575585) (lf 16040960235) (lf 105565196386356))) (node (node (lf 11074183301) (lf 1384489) (lf 1080978823225868432) (lf 17249050845)) (node (lf 15944596496403) (lf 91880723694654925561987088) (lf 14967087323) (lf 3309867)) (node (lf 119307817394325) (lf 16980123835) (lf 9445746396616225063072) (lf 3424615)) (node (lf 88521223381137) (lf 14295801989) (lf 16980484331) (lf 1736788))) (node (node (lf 92918464454789) (lf 1044928033423917192) (lf 990910679573217428) (lf 3252619)) (node (lf 99516339658901) (lf 12148170915) (lf 53332555702301) (lf 3506487)) (node (lf 981886983952621714) (lf 1135012671697289372) (lf 129757540286628) (lf 3252619)) (node (lf 12013854883) (lf 119310502125765) (lf 7449960495) (lf 12013854883))) (node (node (lf 86321394720901) (lf 59926672416805) (lf 972895731106496662) (lf 3326223)) (node (lf 47830836387863) (lf 34638441930775) (lf 139103053717661) (lf 3342663)) (node (lf 6375596059) (lf 106115691405495) (lf 62129454243881) (lf 3539327)) (node (lf 99517413531813) (lf 6241787981) (lf 141303419363565) (lf 99517413531813)))) (node (node (node (lf 10872832132) (lf 100616656707747) (lf 53331750363153) (lf 696373)) (node (lf 1204243) (lf 35737416622125) (lf 123709622493385) (lf 3440925)) (node (lf 84626873552489231146975240) (lf 31339772715033) (lf 12986944728738600452128) (lf 3277151)) (node (lf 53328528777241) (lf 1153027620231053472) (lf 16040943787) (lf 1490998))) (node (node (lf 1122313) (lf 89464347790445215167578120) (lf 14295916691) (lf 25636487262)) (node (lf 29139004497941) (lf 106114751766697) (lf 14967070875) (lf 3522861)) (node (lf 972861642219094152) (lf 16980074669) (lf 15772475619) (lf 3211631)) (node (lf 123708011454617) (lf 179226167279687) (lf 16175177901) (lf 1966192))) (node (node (lf 92919001391241) (lf 32438747504683) (lf 1761367) (lf 3350935)) (node (lf 117110136316053) (lf 12282388627) (lf 68725718491165) (lf 3391803)) (node (lf 51129237069845) (lf 35738356244511) (lf 1612349146718330918) (lf 3375485)) (node (lf 24741763391523) (lf 128106595147913) (lf 132507192090799) (lf 24741763391523))) (node (node (lf 1302673) (lf 11879686309) (lf 53332287348821) (lf 3490065)) (node (lf 10256632915856673923090) (lf 1396146674501730326) (lf 53332690034775) (lf 3195211)) (node (lf 12819112095) (lf 864796144299327662) (lf 15638257865) (lf 116558433779736)) (node (lf 12148088997) (lf 14027432133) (lf 132507057660081) (lf 12148088997)))) (node (node (node (lf 2483101701) (lf 127005875314855) (lf 12396716465226405969936) (lf 16846250171)) (node (lf 10134659219) (lf 26941055115281) (lf 1008925627905638600) (lf 3309863)) (node (lf 84628054252200188107210760) (lf 35737953443865) (lf 123709890961569) (lf 3375457)) (node (lf 35736342700049) (lf 46734143692805) (lf 62129722712109) (lf 1572928))) (node (node (lf 22541666164741) (lf 97318121824421) (lf 1744981) (lf 210014103650366)) (node (lf 46731190509573) (lf 132503030800529) (lf 1810525) (lf 3391797)) (node (lf 32437673631771) (lf 16980123829) (lf 15906660517) (lf 3342703)) (node (lf 1335331) (lf 15436792007) (lf 15906480301) (lf 1335331))) (node (node (lf 756688309946753156) (lf 102816082649251) (lf 1540279456911376406) (lf 3482023)) (node (lf 117110136283269) (lf 1482805) (lf 121510733455517) (lf 3350935)) (node (lf 10478164982626875818004) (lf 4362592287) (lf 128108608413863) (lf 3506557)) (node (lf 24741763391493) (lf 8560262142083443769480) (lf 131957436235950) (lf 24741763391493))) (node (node (lf 1187857) (lf 91277957943850287122169894) (lf 53332287348761) (lf 3293463)) (node (lf 100615582834835) (lf 105015642742935) (lf 6376087639) (lf 3457357)) (node (lf 14966579355) (lf 1581121) (lf 128108608430249) (lf 1277980)) (node (lf 12148056197) (lf 15906480325) (lf 9445818464107209818288) (lf 12148056197)))) (node (node (node (lf 78582687194285503361908741) (lf 127005875364007) (lf 123709085524113) (lf 17249050875)) (node (lf 12013723795) (lf 62125695672337) (lf 1008925627771322520) (lf 3506473)) (node (lf 119307280507029) (lf 172627486793754) (lf 8302034753247350751392) (lf 3490145)) (node (lf 123705863954589) (lf 14295834821) (lf 62129722466349) (lf 131954818023496))) (node (node (lf 40133852274697) (lf 128104984289447) (lf 121510599237829) (lf 141303419248833)) (node (lf 99516339626131) (lf 8855301943827497320592) (lf 51133398294557) (lf 3359031)) (node (lf 120407194820755) (lf 16980025517) (lf 15906414757) (lf 3457393)) (node (lf 11208532131) (lf 99135754527527676485877828) (lf 7584211047) (lf 11208532131))) (node (node (lf 24740957921293) (lf 1053944579064430763) (lf 118211661586583) (lf 3211535)) (node (lf 1237015) (lf 99517816152213) (lf 139103322218701) (lf 3473729)) (node (lf 2214846491) (lf 4228341807) (lf 1071984270166769830) (lf 3408255)) (node (lf 99517145063587) (lf 1925325) (lf 13577312605488510992432) (lf 99517145063587))) (node (node (lf 82209907429036952849055752) (lf 11745452199) (lf 48933972287513) (lf 3424537)) (node (lf 118209782161559) (lf 100617260679318) (lf 123710025195679) (lf 3391829)) (node (lf 8191210140627843104918) (lf 1441187619047604256) (lf 132506789159081) (lf 1376296)) (node (lf 30239724216359) (lf 1712209) (lf 2056403) (lf 30239724216359))))) (node (node (node (node (lf 1204357) (lf 10846928735012546469922) (lf 53331750395921) (lf 137454121795762)) (node (lf 14027071633) (lf 8781505959783715651750) (lf 123709622509769) (lf 3326235)) (node (lf 963857191877664914) (lf 31339772813337) (lf 53332690018385) (lf 3539287)) (node (lf 53330676293663) (lf 17248559295) (lf 16846266603) (lf 1474612))) (node (node (lf 13221666949) (lf 22542605918217) (lf 1080987069898653840) (lf 16980484317)) (node (lf 29138736029715) (lf 106114751783081) (lf 16846135515) (lf 3375405)) (node (lf 720660063086346376) (lf 12550840493) (lf 1892579) (lf 3457383)) (node (lf 123705863938193) (lf 954875284611965060) (lf 15906726061) (lf 1753174))) (node (node (lf 92919001325701) (lf 1044931881915957384) (lf 972894631594852500) (lf 3293443)) (node (lf 117108525703317) (lf 12148170899) (lf 68725987057693) (lf 3522871)) (node (lf 1286173) (lf 1135009372759752860) (lf 129757942939812) (lf 3449251)) (node (lf 15235080355) (lf 110514274869385) (lf 7449927727) (lf 15235080355))) (node (node (lf 918828891648401540) (lf 11068532859376786292748) (lf 999917878962077846) (lf 3408145)) (node (lf 47832447000599) (lf 34638307581975) (lf 9298167940976811278492) (lf 3375433)) (node (lf 6375596055) (lf 106115691372719) (lf 57731273269289) (lf 85772107743256)) (node (lf 95119098552453) (lf 7315529805) (lf 132507192107217) (lf 95119098552453)))) (node (node (node (lf 1089541) (lf 127004935774371) (lf 62127843385361) (lf 16980599019)) (node (lf 1543675923) (lf 62125695688749) (lf 123709622493337) (lf 3473693)) (node (lf 84628054144109948558278664) (lf 35737953542185) (lf 12986944728738332016672) (lf 3293535)) (node (lf 35736342732817) (lf 1613893) (lf 16846250155) (lf 109963645616186))) (node (node (lf 13745036271621) (lf 89464347826474012186542088) (lf 14698602707) (lf 25636487230)) (node (lf 46731190542357) (lf 97318390276241) (lf 14698569883) (lf 3522863)) (node (lf 972865490711134344) (lf 16980074653) (lf 15504007331) (lf 3244399)) (node (lf 123708011454609) (lf 127008023060679) (lf 139104396091597) (lf 2064508))) (node (node (lf 110511187435657) (lf 32438613270563) (lf 52232775720983) (lf 3391749)) (node (lf 99516339626117) (lf 12550824099) (lf 123709890978005) (lf 3440955)) (node (lf 51129237020685) (lf 4362592315) (lf 1612345848116068390) (lf 3391869)) (node (lf 29139809902627) (lf 8560262142083443769540) (lf 132507192058031) (lf 29139809902627))) (node (node (lf 1433745) (lf 15906250925) (lf 48934106603593) (lf 3211543)) (node (lf 10256777031044749778962) (lf 1396149973036613654) (lf 6510338139) (lf 3244363)) (node (lf 14966595743) (lf 864796144299327646) (lf 15638257833) (lf 1245208)) (node (lf 11342749829) (lf 14832771277) (lf 9445818464107210014928) (lf 11342749829)))) (node (node (node (lf 4630585349) (lf 100617059360931) (lf 132505178579145) (lf 16846119099)) (node (lf 12013707411) (lf 62125695672361) (lf 1008925627905638552) (lf 3375401)) (node (lf 84628054252200188107194376) (lf 11511025036863824265240) (lf 123709890896033) (lf 3408225)) (node (lf 53328528744465) (lf 46734412128261) (lf 68726792478765) (lf 138551351017536))) (node (node (lf 40133852209157) (lf 92919941079177) (lf 12544200349672429617172) (lf 141304224686305)) (node (lf 86321931657363) (lf 132504104607889) (lf 53332555817045) (lf 3473717)) (node (lf 32437539397651) (lf 16980123821) (lf 15235326117) (lf 3375473)) (node (lf 2617548835) (lf 1646665) (lf 9298240007368015970476) (lf 2617548835))) (node (node (lf 900803498022609028) (lf 129205167022243) (lf 12617996333166656798742) (lf 3547567)) (node (lf 6641530511650192507012) (lf 1387139475112755220) (lf 123709890928845) (lf 3375425)) (node (lf 10478164982626875768844) (lf 34638576148527) (lf 1071984270166999238) (lf 3539325)) (node (lf 29139809902597) (lf 8560262142083443753096) (lf 131407344877742) (lf 29139809902597))) (node (node (lf 2214731785) (lf 11879702695) (lf 48934106505241) (lf 3326231)) (node (lf 118207768879251) (lf 855784546461073558) (lf 6376054815) (lf 3178833)) (node (lf 12819095703) (lf 11806208975238511067168) (lf 16175145161) (lf 100066832859176)) (node (lf 6641602578041397330052) (lf 13758931085) (lf 9445818464106941382832) (lf 6641602578041397330052)))) (node (node (node (lf 10000343173) (lf 819750800968704162) (lf 132505178546321) (lf 16980599021)) (node (lf 14161207443) (lf 35737416572945) (lf 1794139) (lf 3522857)) (node (lf 88520954929289) (lf 12819325099) (lf 9445746397716005191840) (lf 3514795)) (node (lf 106113677910169) (lf 117111478853765) (lf 68726792233005) (lf 1638472))) (node (node (lf 40134926016521) (lf 128104447385737) (lf 119311307415701) (lf 141304157438144)) (node (lf 117108525670547) (lf 8855301943827363070096) (lf 53332555767885) (lf 3408183)) (node (lf 120409073868947) (lf 16980025501) (lf 129757943185604) (lf 3482023)) (node (lf 11476967587) (lf 99135164195684672269221896) (lf 62129856897071) (lf 11476967587))) (node (node (lf 42333143965709) (lf 1053944578930204834) (lf 122609976533143) (lf 3244303)) (node (lf 30238247673875) (lf 12148056213) (lf 139103322218653) (lf 3506497)) (node (lf 4228128799) (lf 4228341791) (lf 1071983720075411622) (lf 3441023)) (node (lf 11342749859) (lf 1925339) (lf 13577312605488510795824) (lf 11342749859))) (node (node (lf 10805715081) (lf 12819226795) (lf 53332287234073) (lf 3490073)) (node (lf 100615985488019) (lf 104465886920854) (lf 123710025162911) (lf 3424597)) (node (lf 1318945) (lf 11806208975238511067168) (lf 1080992019110232232) (lf 102266124582956)) (node (lf 56628003282983) (lf 53331750395977) (lf 2056371) (lf 56628003282983))))) (node (node (node (node (lf 1335429) (lf 10847144907794660253730) (lf 62127843418129) (lf 1024085)) (node (lf 14027202705) (lf 1450033) (lf 123709622509721) (lf 3375389)) (node (lf 963870386419851410) (lf 35737953558569) (lf 12986944728738600517712) (lf 3490139)) (node (lf 18143888220177) (lf 141300197744817) (lf 15906726059) (lf 105565330604086))) (node (node (lf 13221798021) (lf 89462576903014139050622984) (lf 14430150867) (lf 1153060609606910172)) (node (lf 29139004465171) (lf 132503030849705) (lf 14967070931) (lf 3391789)) (node (lf 7969714099905612644488) (lf 12550840477) (lf 1925347) (lf 3506535)) (node (lf 106113677861009) (lf 1630279) (lf 16980517101) (lf 1835104))) (node (node (lf 110511187370117) (lf 1044931881915941000) (lf 990909030104334484) (lf 3318163)) (node (lf 99516071190661) (lf 12550856883) (lf 51132995575837) (lf 3309881)) (node (lf 18143888236565) (lf 1564735) (lf 1892455) (lf 3187075)) (node (lf 8338730055520019054755) (lf 119311039013063) (lf 13503521126143666995246) (lf 8338730055520019054755))) (node (node (lf 918828892453707908) (lf 11068532859376786243596) (lf 999917328870719638) (lf 3440913)) (node (lf 47832446984211) (lf 1396149973103861798) (lf 9298154428528259072156) (lf 3424585)) (node (lf 6375858207) (lf 106115691372703) (lf 62129453998121) (lf 92369177608216)) (node (lf 11611218085) (lf 5167947789) (lf 132507192107185) (lf 11611218085)))) (node (node (node (lf 872488965) (lf 100617059377319) (lf 62128917192721) (lf 16980599003)) (node (lf 1812111379) (lf 62126769446959) (lf 119311307448473) (lf 3211559)) (node (lf 84628054252200188107210772) (lf 35737953542169) (lf 12986944727638820388896) (lf 3318163)) (node (lf 53328528777233) (lf 46734412161093) (lf 9224444023324234498218) (lf 1523770))) (node (node (lf 22541129293829) (lf 89464347826477860678582280) (lf 14430134419) (lf 25636356158)) (node (lf 29138736029701) (lf 106114751733905) (lf 16846119067) (lf 3178801)) (node (lf 972865490711117960) (lf 12953493677) (lf 15772442787) (lf 3285391)) (node (lf 8264866511433774596240) (lf 14362935495) (lf 16980484301) (lf 8264866511433774596240))) (node (node (lf 110512261177481) (lf 58827831877675) (lf 1540282755513507910) (lf 3416479)) (node (lf 117108525670533) (lf 12550824083) (lf 139103322218715) (lf 3506491)) (node (lf 10477894764999764770828) (lf 4362592311) (lf 13208364209916567142438) (lf 3416479)) (node (lf 29140078338083) (lf 8560226109437932765320) (lf 131957436268774) (lf 29140078338083))) (node (node (lf 1433759) (lf 3288719399) (lf 48934106603545) (lf 3227927)) (node (lf 10256777044239291965458) (lf 105015642841255) (lf 6510338135) (lf 3293515)) (node (lf 10671579287) (lf 864796144299262110) (lf 132506789404873) (lf 138548666662936)) (node (lf 12148121765) (lf 15906513101) (lf 9445818464107210014896) (lf 12148121765)))) (node (node (node (lf 1409392645) (lf 127005338427555) (lf 132506252353741) (lf 2072701)) (node (lf 14161191059) (lf 35737416605713) (lf 977398781112287384) (lf 3424553)) (node (lf 88520954929301) (lf 1531963) (lf 123709622460577) (lf 3440993)) (node (lf 53330676293657) (lf 117111747322053) (lf 68727060930637) (lf 116561655005256))) (node (node (lf 40134925950981) (lf 128104447402149) (lf 119311307530437) (lf 141304224686273)) (node (lf 99516071190675) (lf 7084346957107568115856) (lf 68725987057755) (lf 3506485)) (node (lf 50031738724379) (lf 16980123805) (lf 15906709669) (lf 3408241)) (node (lf 2885984291) (lf 44535120453641) (lf 1957999) (lf 2885984291))) (node (node (lf 900812294115631236) (lf 837765199746654370) (lf 1540282755446259734) (lf 3383707)) (node (lf 7822122132367603810436) (lf 12148170917) (lf 139103322218709) (lf 3408193)) (node (lf 14832378013) (lf 34638576148511) (lf 1071984270166999206) (lf 3359103)) (node (lf 29140078338053) (lf 181426532859980) (lf 1974385) (lf 29140078338053))) (node (node (lf 3288473609) (lf 12819243183) (lf 53332287332425) (lf 3375385)) (node (lf 100615985504407) (lf 104465887019174) (lf 12913153249393756520478) (lf 3211601)) (node (lf 14966579351) (lf 1441187619047669808) (lf 16175145129) (lf 105564391079976)) (node (lf 1368103) (lf 15906611405) (lf 9445818463007429755056) (lf 1368103)))) (node (node (node (lf 11074084997) (lf 1035923583082487970) (lf 132506252353681) (lf 16980599005)) (node (lf 7748434236364146507923) (lf 62126769446953) (lf 6376087579) (lf 3195179)) (node (lf 119307817394327) (lf 9224227823600260169882) (lf 9445746397716005126304) (lf 3539297)) (node (lf 123705863954585) (lf 13490495621) (lf 16175177963) (lf 117661971955796))) (node (node (lf 40134926082057) (lf 792726454291169416) (lf 121510330671253) (lf 3195139)) (node (lf 117110136283283) (lf 12282405043) (lf 53332555767837) (lf 3424567)) (node (lf 981871590655615122) (lf 16979959965) (lf 129757943185572) (lf 3506545)) (node (lf 12013838499) (lf 99135754527523827993837576) (lf 7584210991) (lf 12013838499))) (node (node (lf 24740957888517) (lf 1417261) (lf 999917878962176198) (lf 3260687)) (node (lf 47830433718291) (lf 99517749035156) (lf 139103053717709) (lf 3522881)) (node (lf 6375612447) (lf 4228309039) (lf 1908841) (lf 3473791)) (node (lf 11611185315) (lf 15705260236) (lf 13577312605488242360368) (lf 11611185315))) (node (node (lf 11879456905) (lf 12819226791) (lf 123709622509781) (lf 3522841)) (node (lf 118209782145171) (lf 855784546461073558) (lf 123160269373598) (lf 3359063)) (node (lf 35736342749213) (lf 1441187618644951072) (lf 1925227) (lf 1409068)) (node (lf 56628540153895) (lf 62127843418185) (lf 1859795) (lf 56628540153895))))) (node (node (node (node (lf 1335443) (lf 10847144912193109418018) (lf 62128917192777) (lf 1024053)) (node (lf 7674638256168252833928) (lf 26941189365801) (lf 119311441666201) (lf 3391773)) (node (lf 1253401) (lf 35737953558553) (lf 12986944728738600517664) (lf 3211615)) (node (lf 35736342732825) (lf 17248559265) (lf 16846282987) (lf 109963377180726))) (node (node (lf 7231862348606289805445) (lf 89464347826477860678582308) (lf 14698586323) (lf 7449862207)) (node (lf 15944596496389) (lf 132504104607919) (lf 16846151899) (lf 3457325)) (node (lf 972865490711134356) (lf 16980074677) (lf 1859747) (lf 3539303)) (node (lf 123705863905425) (lf 56630687899719) (lf 16175177933) (lf 1884262))) (node (node (lf 110512261111941) (lf 1400875) (lf 990910679573102740) (lf 3326211)) (node (lf 117108257235077) (lf 12282388643) (lf 68725718556701) (lf 3359035)) (node (lf 15944730714125) (lf 35738356244535) (lf 1612349146718330950) (lf 3219847)) (node (lf 1351717) (lf 128107668906183) (lf 132507192090855) (lf 1351717))) (node (node (lf 148437157003280) (lf 15906218155) (lf 1777753) (lf 3457297)) (node (lf 47832447049751) (lf 1396149973103861782) (lf 1826911) (lf 3457353)) (node (lf 10805829783) (lf 105015911309487) (lf 16175145191) (lf 109961363914776)) (node (lf 99517145063557) (lf 100344827939109294114897932) (lf 132507057856689) (lf 99517145063557)))) (node (node (node (lf 1409359877) (lf 127005338443943) (lf 12396644407632368042000) (lf 16980598971)) (node (lf 1812127763) (lf 35737416605737) (lf 123709622395033) (lf 3227943)) (node (lf 84628054252196339615170568) (lf 31339638497305) (lf 141302345474265) (lf 3342687)) (node (lf 53330676293661) (lf 42336097181701) (lf 1941613) (lf 116561118134336))) (node (node (lf 40133315338245) (lf 89464347826477860678565896) (lf 14698569875) (lf 210014103650366)) (node (lf 29139004465157) (lf 132504104607913) (lf 9224371956933029675162) (lf 3375413)) (node (lf 1269787) (lf 12953493661) (lf 15906709731) (lf 3309935)) (node (lf 8265006124671624773776) (lf 15436677319) (lf 16980484269) (lf 8265006124671624773776))) (node (node (lf 110512261243017) (lf 10994736874783114616866) (lf 1540282755513507862) (lf 3449251)) (node (lf 117110136348821) (lf 6863008549520194945170) (lf 139103053766869) (lf 3522875)) (node (lf 85837127537679366701088780) (lf 4362592303) (lf 1612349146650951718) (lf 3473789)) (node (lf 29140078370853) (lf 8560262138234951729288) (lf 131957436268718) (lf 29140078370853))) (node (node (lf 11678236816) (lf 7449468971) (lf 53332287348809) (lf 3277079)) (node (lf 87421443301523) (lf 100617327796375) (lf 6510338079) (lf 3342667)) (node (lf 12819095707) (lf 860289795624386718) (lf 132506789404841) (lf 123155772080156)) (node (lf 11611185285) (lf 14832738501) (lf 8892402629997261095088) (lf 11611185285)))) (node (node (node (lf 2483200005) (lf 127005875298467) (lf 132506252353737) (lf 208915598770268)) (node (lf 10403111059) (lf 62126769446957) (lf 1008925627905540248) (lf 3457321)) (node (lf 84122774184073) (lf 172627486793770) (lf 9445746397716005191888) (lf 3473761)) (node (lf 53330676293649) (lf 13758963909) (lf 68727060930605) (lf 117661166649416))) (node (node (lf 22541666230281) (lf 97318121824393) (lf 121510330785989) (lf 141304224555201)) (node (lf 117108257235091) (lf 8855301943827497320616) (lf 53332555816989) (lf 3522869)) (node (lf 10404368998033204142098) (lf 12148121757) (lf 15637979301) (lf 3441009)) (node (lf 2886000675) (lf 44535120437257) (lf 7584211051) (lf 2886000675))) (node (node (lf 900812294652502148) (lf 1053937981860438178) (lf 119311441649815) (lf 3162383)) (node (lf 7822230220957683957892) (lf 12148170901) (lf 123709890928797) (lf 3440961)) (node (lf 8117288054694580748428) (lf 4228341815) (lf 1044962122311188646) (lf 3383707)) (node (lf 95119098552483) (lf 1794253) (lf 13577312605488510992464) (lf 95119098552483))) (node (node (lf 5435957257) (lf 16040468655) (lf 53332287332377) (lf 3408153)) (node (lf 118208171548823) (lf 104465887019158) (lf 123710025195735) (lf 3342673)) (node (lf 14966841503) (lf 1441187619047669792) (lf 15638012073) (lf 109962437656616)) (node (lf 30239321546787) (lf 15906480269) (lf 2056419) (lf 30239321546787)))) (node (node (node (lf 13221568645) (lf 1035927981531652258) (lf 1008921229187940496) (lf 17249050861)) (node (lf 1220629) (lf 62125695639569) (lf 1558297154291458074) (lf 3244331)) (node (lf 119307280507017) (lf 12953542837) (lf 9445746397715736690848) (lf 3359079)) (node (lf 123708011454623) (lf 14295867589) (lf 139104396091627) (lf 123159530176596))) (node (node (lf 84122371432581) (lf 1044931881915957412) (lf 990910679573217476) (lf 3227907)) (node (lf 86321931657349) (lf 12550840499) (lf 68725987057741) (lf 3473719)) (node (lf 981886983952629915) (lf 864793395117523100) (lf 127558517031076) (lf 3539313)) (node (lf 11476983971) (lf 99135754527527676485877768) (lf 7449960551) (lf 11476983971))) (node (node (lf 42334217805837) (lf 26941055131685) (lf 999917878962176150) (lf 3293455)) (node (lf 30238650343447) (lf 1499191) (lf 121510330736797) (lf 3547567)) (node (lf 2080595991) (lf 4228309023) (lf 62129454243913) (lf 3506559)) (node (lf 12148056227) (lf 5436448837) (lf 13577312604388730732592) (lf 12148056227))) (node (node (lf 14026940553) (lf 16040452263) (lf 119311441764553) (lf 3195163)) (node (lf 118209782210711) (lf 35737953558581) (lf 122610177982622) (lf 3424599)) (node (lf 53328528793629) (lf 12953575601) (lf 7449960491) (lf 100067638165556)) (node (lf 56628540137507) (lf 44535388905489) (lf 1859763) (lf 56628540137507))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x117237dc0f500dd1a261a683748d0f109c21f464f83b614f2326c2a500dd131e2ce84a98a4a14ea1dcc0c708850b8615982a700dd07861d88571075905c60b884a909f9053e1de8077077100b61ab82e6801700b40058778829b0e6429d402b8b72175a005c02b00161daa03ac5270a7901ce37483d4805f21641be401383d20b72007c0c309c21094220400d89da18b2005c1e101b201d4039802f00e2003c009800d0052002c428889701b205343cd877105a2214c3c8857706621eac263814f0d1207a432782450df60a8c42b8876829b1dc43ed8803029a1a1c32686d501b21da41bc834505c20bdc3c347db81b21dc41688853029a1a2432786fb10ae04a405a87db0011215e233848f086612f43d247db81b205343b486870c9a1b541bc834505c21f6a428c02f0f36214406c802911262232428c02f0f3601c4014800b10a203644468431091a04ac3c88857033601bc151857710dd21463b881e101b201d4039800f001a00a4005814d0ed21a1c32686d506f20d14170888d0862215c3edc8710f111da63ed814c83c300b40f087788ec70e6422341e183c204bc06c802b0016224444c87690ec51db62fe84408ed3200c4288769067618143b64851819e214244cc89103c2036401780290ee2225e06081290f36212c417c60506761eaa38fc82f0e3d2256106806e912300bc3cd802b11221daa449c48d018604a2448c1e101b200a4446848d0252223e0618770911b21943c1488b83b60902444c5b90a91078601681e10ef1221e291853a910b16bc29e48838e9a1a1a0f0c02b03c21daa440c5a50a7921b61f883ef0c491a9e108824083c300bc3cd857700161a9c0f048658c121e823edc7db06f907860f088650c12212a432c2d10016050c06c80290252035c003860910ad214644082dc8f1f0eac23046a7891a0e6443681db001202dc345c42908850786017884d025e0364014800b0d161e0c0f0824510ca09ac29e468b805e1e6c01488830d1608c4428468b801600a4006800f00e201cc06c812f0f1e220c1b880750022090413982b90efa1e0c42988650a7a163c2d282650f561a9c26386510d16054a441c24503d21e0a3c7c02b0f1e1daa440c7bd05b6211a3c7c78f0f2121fe1cc853e90f7082416382f88f1f00bc3c7879a90af215c3d0478f80521e3c2bb82a903ca09123c7c78f10f521f6106836305f521ee017879a90e3082416382f28f271c6c3a8478f8aee002c014800d001e0044038807300ea0364097879310e21e3a43cc27510d305a4037478f8f0221a4304878e90e315dc4384877825621d60cd806e90e300a406c800b001a003c008807100e601d4097879310e121ce151820d04851ace32886b290e31e0c304884b0256066c3d0806f10aa0a8c004886f83b609123c9c7930ef921b61cc88610a7d21ae151806e90d312341cc812910c214fc05b879f83b600223c9c1e90aee219429e858f0f26099435386510d16054c26384c30f3d1e4e420857703d2091413987930572219e19887aa8f270abc2d287928ce3109c22046458c8a19c2432c5fd0bfe149c00480b50139218e327871490c317f429388490885217e1d5855690bb19ac33fc7470cfd1a963a686a490b702f4423485985a6068c36a4855891a215242bc48d0012215605b81288d3b1d1c34e47db8fb61a1a429c783108a1e82428c8410f05213e20b83d0909b15dc3cd484b891a1e82424c0b70011211e214809c8f3f21143cf878f091e06a40954845819212340944843890e1e8a420c57703d2090241fc48d0f651f9e3f3837490330d2c40c483d8eaa0de241dc3470fa920e63148837901e1c4241ac4ed089d20ce3e6869290631ff433a46c38d86113c3298702905f1d5c399482d86ae18b235cc10d0d721d5c33a482b8c361502414c06707aa19643a386e8904f0f6c271482585ea0be40b98102886b17f421a853e89af135c220482389aa11023e8c34d0fa20dd2410c6db0e331c6c38c474b8e961d34389481f884a11823fcc55d0ff11cd63ec8734903b1764314881b901e1cca40cc5b906f21f9e31587558fce1d5240bc3770feb13b436ec6dd0fea18b2390c7430e41205632986c2902712f40c7850690230e842a0480f8eae1d52406c31106f51fb63f6862a90171c843a1875a90130af417b48078c1e180a402c5230ad61552401c2c310030b0400447ff82da025c08047fd89da1fee32a86fd089d1fe62dc85d88fef13b428347f58ca61d823f8c4ed0fe11fce183834d0fe3038c31682e70fdf1d6c35ec7430d791fb622787eb8eb61fa63a186fe8fcf1d5c36946b78ca61ada3f2c42508b91ac6358874d0ced1f8e05b842908811f8629f853d07e20e8a370c1a700dd1986370864980ce192433047df8986141a3b3c0490ecd1f762d481ed0a791f6e3a686d48fb31d343a547d78eae1c7a3eac305051e1f4e0fe83730fa30b943e7c6d30f9b1d5c35c47cb8e861b5a3e4c15302a2017409981310f8f0004033863d0e8e1962320c0010c7f190431f47c58ca61b7237cc74d0df11f0e26684d907b91bae00083d50c7e1d0437547c189aa18923dfc6b905cd068e3a686b08333068c0cc806e8f7b07640f380088f7715bc10882428f7307f42a447b78802130428647b5896e13a428347b3873210fa3d8c78d0efa1ea41a387af852e0dd23d6c2ff0f05) (ReplayFast.packedGroup 6 0xce43be89610dae19e404d833b0ee2061c05588bd0c321e6a04dc7a10ed6026c0e3829d0622187c4b2853c81370c4414e89610dae1a543a6879b013618662b4896281370c4414e89610dae1a543a6879b0cf21b5437c86d30d8e186430f833b0ee2061c49e87a70a46026a49ec29d1279026e05582bd0a7a14ec30181f103be0e2c1cb8009085a026c21787a305ee0f7423683450afa04340898433062e038401b84b9098a092441449658a46258e49987a692c30c444afc34b123525761a588c092b70d14495495983ea036417e4941928211824abc3a50b6a154a492c591124925560e7802e92a70d3c1a8864292a31b4c4078948929f0934414494d8b5a252e2d083dc92930d2c0064935853a24d24a3c1f5128b0bd417c81730122040a3b7c195030e1dba4a1c6f90865250607f84fd08b924fe13e821c927b16e41a5862b0eaa0c441ba493b84fe173a49cc629126f1fac226493586960dd2499c34b12630dd4497c755125524b620483fb124524ae2dc862a8197032c3d547378d921cda492c5991245032e065892492530cc444649278b5a0f72492c7a10c1220ee41d8790924713ac2778828923300dc0c981128e9b00f42b2822e8e830a4402c82648e77206c2ef472383f216f41a3c2e50fde18aa065c7a10c121e341a3876b0f421eac3a6878312321df448d86d30dae1f3440786790f2622643d187a706761cec3b8818701561c8c3a0810d075603643b284628173032c05c80088fff1ffc22f4921880220a248fc0010d42093a48ec3ab0aa617f422e491b851e0dd238dc35706121c6c01649198f56227619c8782872300f423d889c803302c402e8391006a074400c4917849a1ba248ac0e30fa11cee1848467051e1e343b883470156061c39d8374919f09243e3483b86621e0a3e8c10f0cea1f34016478b8526177a3bdc1f7039208aa391c28f030e0df4369880f0f9a11b423c834710761e6c3d187a707561d9439184628ecb139c316474d860a0c1c3b2474784960c5a3a2c249062d1d063a083470ef61e2c147803d06fa1d0e45181128e830ddc39dc6d30dae1f3433c810d022600c401b871b8e361acc0fb82e48e73016420486568e470364016471b83f20b92387c5f908811c36324870e83af0b140eb820905f20bd407a836700de0124155823c8e1714943014705859a0b2c0044701816e233a378c3f507e21112376c2cd108d1b9e2fc84428dcb1804222413b82760022368c2ff0fa1191e36886468d071b4434146738da219ca1eac70d07a9019e386806680031c3400046df8e1a1c2a347c7410d1d19b63a0866c80e71d1c039463d8e8e18f2325c7450c9509c636f82708d371b7c34d46a98dbe1aa2364c7430dc900663a680188d571d34364449f8e36127a32bc71b0cad19a638d870087cf1cec1f3465b8e76196a333c73b0e71199639d87228cc71cec373449f8e0a127a1f3c6f107cd0f5637683d484e31aac13840798cca01e232fc66300f1196e33380788caf19a403c40678cbe019a325c65700cd190e32d80668033192c00c40018c860002323c6470001244e2918602917711d445d4841809e2102488c3ab0aa5197632e80668c7b18f4000490f808208f2486c1fd04551d5e2b385528d9f1b7c36746c78eae1b1a43cc08110f11a0629381c48c7f03f417b436b826e000431f868086d30dac03683688dd30f542e286e90e8e1ca2485c0ff05ed242607c8462920f16a42a1490589e613c441449038a46156a480c5b50ab50dbe035806906dd23fe0fa82e48e5b0eac231465d8e5a197247ec0f308bd23ee07c845e91f3093418b48f7803e14fa44ac2f705ea03d444a48f58b6a18aa479c0d9089d23c61b2836300dd21ae156886a91df101c2ef48ed8ae614ea448c047112123ae06c88e989ce117a274c4e90899239e06c845090c7141c37fc8630dfd23962d5862491c71184231842b09f923862228447084a125a377c6ef07a9237e08888a306f92376270844090d30be417b827d10d10bce179823305b9236e16e88d98c02110a3e7c307068e0dcc3e787928d67037c06d87c68d2f1acc34b48d7841220923c9c0e305cd19f60c4850c8cf71e4c33d46798e8619e2329c6530cf9196632c80668d630b4c35881128f7f0e9c2a346558caa038c3df48d58dae1af444c46518ca21a5a469c0670de61d1432b48d18f8a0de2467c0f30139229e10888a6919b084417a46958e861a52465c3f30a8123262b3853c917702ac45d47cb8f961b92463c4070a1923162588432918703f417c48c1830e0dda45fc5f901f211820a0c477032a043204bc097028122ee0c488ba917b11e445dc03d022522e607c82f6916f15ac29e48b5823608f2459c5790be922c610482f4915f0e7c2a048ad83a208ba1a9c1f906a60b920a0c16d028122ae38d867a8f8717dc29287c30c4922a61ce853e914f0be417a80d9068a2296086837311471f2c33c464f8a4615ac327489f8fb607ac44f48a1857a0be244fc2410a7a14fc1f8801f07451b860ce86e0913b159420383be9137148c1d585690aad22660fe82e4827b180c18e842702da04f244bc1fd0ac608aa429c4cf10a51bf63ab86fc912706941568388912307ac120487782d602040374857873e10fa429c4270889214629183990ad214fa3edc1eb074214fa3c3c5c70a52154a3b4c4f70856)) (q (ReplayFast.packedGroup 6 0x295e295820b0aa9235e00388d68e9b0e9c3a64a558dfa11320b7c16f06d9294e21680fd08c9294620481970a19293e204850a949b03444c0417385f205cc17a4a4b82e21192522c01f04791d2e23d84070e95137e3ed83a1148a1494268c4df09a20f723a5c189098614343a58616949308fc00e824291af0b1c46b4a47855601040f1824491630b1c4584a458fb603342fe8444948710a40488444808f011c1ce83cc94830fe401483cc947f0bd4121804d11e128f61a785c30c5528ee0238a3983d609121f6c3ed084527b64f68710946f0d5c0064a3583d221fa519c3270f1a25241a5883c94630d2c193878c910307a44404809868a1c444048a2f8dfa23ca516c357125528ae2208a29817a00223f7c0e306ae0bac3f7800c944b0b244788a2500dd19ee33d810a944f16042e942eb86ae0baa512c0fb05ed288e026824494430c9c198878d06961e4250fc1950622232a50ec0ad0066044a411c47d1045286e163821705f12866093801b02551dd62a883ae8ee71e143ba82ff0ee51e1618583010f0901f611f807d0481285e186837691870b244614a1583d61e7a509c1e91301284614e830b06e926de1d3846f09da26da2d5c5ab0b3e0f72507c57107561562465c03d08f6044a1fbc3f71195283625b84eb0a0d1416203850494170ab415188f100de282607a82fa940f03c442a4a0581f2120440f4a03896e13ac2824a0181ea04aa4ffc12d02ce04a24fec567110d1ca62b3872893f70abc11f45298b8e14a42aa40ef81de048a488c5231136261448849f9832a0df24fbc5bf10511f1e3aa896a83f307e40fb87c693eb071c29f49f38f8a1c0a4f8c62d106e141a26bc0cf09ad186630c862a868f155c2a981f50b6a0d1a4f7c0c3088d27b62dc880f130d27ae407892a936713c42dc89b293d30d4441445bd8b7a16dc41449e786ee228c08849e58036008412049e3803e009412049e1880e157c01549df83121f7a4eec28106d9276e21287b28e6f00ec20589db0e6e1772405c5b9069e07ec495880b0a99276e2af83a7077d1bfe37f844c93b3117c17c817784fa05dc1b649d784fa0db24eac0c903da26824e9c75b0c5927464c387eb08a5273e293853f0a7a16b41d149cd880e142a35cc6b905cd0406230845d02ea024408049cb9042142a471c46308c2238c300817712151fb617a82f9068a03643f649c9869a0b924e3c425087d271606c82e69387133c22049c18e421d6c31449bf87360ee2490c40d12411fee238896b0ff61b4a4dec71f0bb926ee20385650bb926e620384750a1920360ca880c8e3f1c7c2a349b78a8e1c943a6c66908991a5e34b874c936b0a7434449b3874e24e24d8c52703be21fa4d7c2c111ad26b60c4810c931b0e9c4c649ab8cd21c923eec305069a1f72331c6630e2d26a6188829d0e99268616e88db05860b044d049a78a46155a4d2c5751101268e246844293430e84004418383060dda3a1c0ad005e0df400887428c9b09e40df825685630ac4326499f869a0b9a1dac6d30dae1b643eb86790cce151c08983b50bb9267615e82f4911316e42a346618fae22221d4c5490a8e07ec33083a89337105c1e949998cca1afa04cc099020900c601880a70225265e47882f505ee086437d499581f2207a129c2530389264e1638991859200224c7c0e101ba1f1a4c6c56303fa0c142a58727102a22624c5c3990a7e26262fe84428baf18a440d85d68e6b1cd42ec47158cf21c524c3c4ed0c51255e37e880f089a255c314498584fe086a483c1ed120d22f618880ab030e22f24c1c6690d8120e641c850493030af416e497f86ae1fc23eec8990fde24aa217c42f0586180a394c5230fb90d262e485f082b30d240ac837686ab1ca42e2415982b20c6206fc0df06a925f629582170aa925ee273851892f316d410b855a92ef0d5c31545c18b8218aa4bac6fd08a122b64b98641006222b24b9c1c903ee089a4b8c1910c85234e469811092df149c2a0496d8ae60e8a0d9c22f036608b24acc2070459234e4ac822c86ab0d54173440f91a6103a4b5c19506ed25a601b81850225259e0c78376896712cc28343df87c20f7c21943c58c7a1a320aec1630789056e0ad815d0c59258e27783c492c30d642de862a8137026c3bc490183ea240248cc34b1255026e04d87aa91df0d2c4a4875506ed032e2b288ee8137032c04d888c91db16e431443c586b618b204dc76b0f42026c1e287a906620ce419d87910efa1dc4188828f030e02ac1be86d70cf222f43cd88bb0bee182c306861b07ba0e5e1cb88ec9177169431243c581361e343b587a1078a17dc305860d07ba0cc419d861b0f221dc4188829d069624cc0c380ab11821e9c36b8679117a20743cd43c58f120af4198833b0ee21e4414e8187062202ac31285ad0b420f744b1879106220a741be86d70cf222f43cd86d3101e148c2b48603085612943d1834b129218ac3d285b50a3614741e285528137026c1988790903b0e5c2b4853a828315842dc881c81371e343b587a101361ea431987a506721df44b086d30daa1b5c36d880f110619e438c894902821bde19d8770828311dc0ca8311015612f445d8141123205440a9850d026204cc02f841101da19cc37b409b81361e2247ac8f50aa9259609784e7095d24f62dc892b0c33206c2ec409b853a1dac188878d0f42) (ReplayFast.packedGroup 6 0x1e5a3cac79d08de1e5201fc03f02592b6e0258ada95bb012c0374adb834204b24f2c04304220bec17c8a4913ca21e409148918ad6224250cc043143204a443c802104792b66305860d159d2ae6195833d0f1a257c3be4a79932618fc00446ad84220bd416488b10d5a2ae20f0c55b03c2155205dc0bb14f12ac60af8ab095af16842a04a49842229244c94ad58ad6148c3ed89930c052b4e567853e95a311f456789c6955f1354212847d0c062abc4e34acf873e0f72566c4630f452b2e293860293b7120c26a89da840f1a441034ac98122034a412c21710492b1e1cd8446958b15a4291814d129a109c26787b2958706e410d4ac1852e27e255fc1351051272e0ca89cb06ed162e2c581c4956b109455a4abd8a460e7c30186110c260f7255cc56b157110ae215894c95770ca43be4a6794ce1ad2489c2c50c1e244a55cc523142a22445344ab780fe021412144a7894e180a55ac47f0f652ace305860d07b92ac6047813710ba03b24e7c39d001125063d387a30f12124c3d0879b0756273c3f28941094e1284301843f155f1104556c0231325226e3d387a311361e6a555c7a10ee213843d543e18a0e0f842854aa9899e13741ee4aa786960dda552c2c505f1273e29585fd075611fc3c787e5128212844e746c389da1b0a551c2c511712a562408a948b2b165426486169543077c0f88a9f8852002254ec31f0f192a6e18587e6953303c417c4a97839e0b4a4f9c9f308992a5606489a093930bfc4e44a93868a00324fdc57503d227ea548c0db05d12a1e17f8a8686cf05cc1b3806e8f0b085c17a478186021e223bfc7850f020c143bf4a8f8f9a203c4cf88eb91d618b2546c2770b9d2a2e3d588af8c0e1e0a2d8c1dd0b6222ba544c5a30b620f7240dc92b103600aa017c0a9030e00ba543c34d0fcd2a161ab82e4904f0f644134a83926e0032540c3a10dc929de22288e10ae629da53fc193006e04424b6c5410a7a0fbc4b64a7d8b3a14f247ec42d11f929ee32e866f01d91b7636e896a84f7130c0c784ed08de27c20e9c17305ea071413d836c8397074c0e5864094ef17f429d4a63931214ea51ac14d073212344c44935899e189239bc04902450a7e14f873690470c2c49a42bb884a208a129c52d04a50ade15b806b05750ed62af83b4915b0c2445647378aca1cda3fdc4ed0ff51ae618186b88e870c343a147d3860a1f4a1f6c1eb07d9273e2fe8a62935f00144e7489f800e26ba04dc22101351ce60c687389123224444f49118aee28d2155c5691221078e15581e2808f15dc0234a3b8aee28ea464c5231191094e1658252903b148c40e43978b4e0e5a380c42d0e0129ce539877893fb16944fe41bf837e0872511c561053a089a4e8c0d90052027c0944995848a09cc10f4991818a079c16e490f80f6015246bc399088521ce0718471135904160348049020a04aa2e6c3a708e604344ba867487d30fa421044938f4210943d1425b88ce11ec23784750ed61e8c4ca87a080831e0c186879100821e34190885e80831e0c52e8a730ef20c343c885010baa041c020825b0f4611c42e6857713a21e9c1d885b911da1d7c38c88d703b607ac004890f10e601341e783cd09260fe421488390a1612c40c48445124b02ec3b8487383d6076c004830d10e61e42487c3991119235e2bb8107078e0fb446b800910e723c4356820d1449217e30387aa87db15dc1ce804707da150a356c89113220bd22e6c7a30f360eb452c85858f4e0a8610889a684b701043c18a5d14e61de418687910a021754083885f0f4e096c2dc88ed03ea0834104875d0cca0a842a7879b0abe15222a7c577078e289453580090bfe22a21e3c2ad14450a860f5800901fa22342a4854f0abe0e943cd847f11c501063c18a5d14e61de418687910baa041c27384ed0f46217c12d8209008207ac00480fd085a294c22f83af08fe2232020ca730ef229743c1830d0f2213b43d181070baa217c12d820d09ce010453585ff0c0229c4177845f075e0f041e3853e808329cc3bc8a5d0f060c343c884ed0f46041c2ea885f04b608240fa87a70b7213bc2738071055a0104122855d0aee1e6c20385490fae1c84399875b005617744b0864b0d5a24941504041809a01041d78a530011096e3d383150baa096c16388b103b6149c1a281c51256091c2c0c7610d9e0c5a12dc8c3001207ac13388f105f603fc17a806f0bfe160412d4267855a243a12dc1eb05460d8c141823d003e15042c2826704b516060f585d10b9a0a8c2c0823d003e150242fc2110a46217c2b58a77118621cc2aa8009142a173c4f185810a8529e6066800894db0d8416282f483c7078c48749d1842215c442f87a308e2274451fc8f1009a0ab412149d185f60bd406c85ff0aae15541d285b513a1217e2b882110756217c2ab82ad054629b242fc2110ae228fc42f4a779162076c03e88f0912315dc4484a3f8bfe08442b88a3e94eb15dc29d44a9873215dc25449a78ad6269a539c30f0f0529c630082ef08c929b62ff8a6a90e721cc10682a314da007411f4a6f83d60e842a14a6d80d6014c4394a6b91e2242c0374a6980fa014c1204367858a08341b382f494cf1c644e64a658a560022531c43f0882008c048800894c30e8421f445d8c02117252fc2ad0082091252ec78306061e2252dc2cd0f1929662af85b9136d))) (q (q (ReplayFast.packedGroup 6 0x60c3c843c987c21ed441443c381f2238c549812915f60eba0c1c15f0786060c3bc878d06961bfc06480c3018e1e0c3b883c9061625443d146ff8f1a0d2c2a2815f0dfe1e8c4a487610f8a1d4415e82dd13b227ce0f6877c93b30a3c1bc817b03e2077c09380f10011222619d8b108ea3057c2a284310f060c2c5098a8a879303e4212899313b20bda0c1c3c30306032406187790f061dc4185818f13e6217a0e1c2c501f2109455280090386201a0c1c2c5078615140af8a9307621e8c27681830f5622bc19283230ee21df40c784c30792096c3cd87510c2e163c2cb88890f511d463a48751101e1c6447685090f520fe441ec3990ae60f2a1e4c4c309da1f7c38887130dfa203c3ec844d11da185c1d387a90b1e22243cd418382be0b1454987a309da1de41e1832706561e0c3b8830b031e060c3ce879b0da6203c47687a9073216942b98a6287872c4c58e883d0f421e341e187a309da11a44a4875f0e32204c3b880c1127d0f0e58e883d0f4215140af80f911c60ebc49f82bd15fa0cec45082f7038606e40b4812b07920f0c29f4b1d96262c6e193888c907b20f4589cb0b0f4120f60af88650ef21e0c15e833b15261dc441e87a295ff13b44f84afb808a264a549c0f9025228d6093807b10d1284e3c6834b0f4209e44b386d3101e25243d186ff81f21bfa13cc7a10ee2003c13c87a293e71e0c04f89551575060e2378182911315cc51a479d96262aea37fc81f084a0ebc22f8441088612841e184fd02d60492259c4eb09650fb62af888884f71c0c3c6416982d21e741b6415f82be1e92013c39d004e0fb41588a3a82bf1e440af82bd0dfe2a4c13d473b8c0a1e8213dc15f057a1bfc13d873b009e15dc0f4806112732bf416e473b8f4e119c1d7879b12721dc40c7873b0f4613b41d3844d0dfa1fa4388875b0fbe00344f4ca210f5524e641787a10192284a39dc2bd10f62bf44f9873a82bf1e4449f815f0f0521761d384ed08a61fa43ad86fd0e22063c506818d07c2261c3168a3d0b7e27a20afc85f0f4212043d184ed04f61e9c425879b074e119c0af8771031e113449c86fd0fd216fc2e187110eb628340c683e113d218b2381c4ed074e2c720c1c4ed074e24dc27683a7089a063c27687030dfa1f143888377030628340c683e1069e20a42df898682bf13b423382df020e050c195878d069625243b0875f0d9e19a418c845309d2023c0af813710ba03a24f9c2c915f524fe218888c8dff1bfc3c848ef927e228237fc7a50ef223bc13d846713e62c6c57f84ed0f4e1eac425879b074e2c7c3b8818f0dfe1f7a58fc4ed064a1e3458ec93712912bfe4f98afe96370cec57f8b118ee220f60c7883c95ff1e8c24087a093e72c2c477827b06761dc40c784bd107a0cec3b8818f0f4e0af423387a3108603e43cd832711420bdc3c6827d068a0db410e8b1103620ce404f877d051e0de436986d50db6203c4418719147a29443e448ef8f221e943c1885f11de0c2c3bc48ef8ef209ec57f86090ee2063c42584670f4e1e843cd84810f460e9c4f98abb11de1e324f9c4ed031e0a3c4f9837c95ff2bfc3d18ab986561e3413cc9490ec21f1455c41bf84f206fa58cc5a50ae614f22d7c5af12dd2c5e10888a101e20af439d4b1585020782589c28f06f92c4658482dc949f051418c418d831a293a587c17d0316190a0c1c35103052c161f789fd0b4a0e8c01288c884f72c1415e827b04222284549c0f102321cee3de82dc84f72c1415e84670f4a1e4439d8771031e09ec421884b09da12f4517c5070e221bf4407844f01b22a4a13dcb050f4a1e4439d8771031e1de415e84670f362c3c3d084810f4613b441e87ab04f61f7c1a28711145e0bda41eca2106720c9c3be878d051e20f44a44b0f857a10c424880f911420bdc10c821715fa0b74584836d161b0c9c5854b0980d205a4091801d00a92bf605a80c5001123463d284bd0f22063c3d4829d118f231c468871c8e772c143bc879106761eac39d8afd0c0a212a57ec0c1057a2bf43d08481064a0b741d685230ace077c0f8855700120864078884702de0bda57ec431057a2bf4060849101f2228417b81230432030419282dd06da0074584473b86761eac3d287a9053a20bc42587a10f3612042038565064a1e8c19b878d0efa25242cb873a961718143d54b0980d20152582cb0504222234240848d075a269a549ca9305ed2bf608e8afc960b2bfc23387830f4a1e443bc87a306162c243b8888d0c0e12343d5879b16021df41948b0496131e8c3c1830b160e1e344a487610f8a2ae442f4b078656217a582c78d16070d2c4a8c95112cd2c060c784ed06160a3c1be86d30db61c6429189cd12ae159c3d44aff890222324aac28f12a92bf60d0886895f710b407e809d02e2294a57cc211057a14ac0ec81d295bf14ac56f4825800e209257bc0bd01a2002257ac0230a7d168e2d1854093cb08444f2899305f12bce10882fa87730e841dc4af18422282a577c59900be0992576c9930f0a0022575c3a103de150243ac1a510e92ba62d3859d07b92216079812883cb07944424ae7824e04b407b804900dd1eee15887ba95cb0be417d8a19132527be27089ee95c702142f64ae189a60f7256fc2170aad222e2468ac480c30824445402783d60184013479d80d606ba3cbc70b159d1e563ca846908ea) (ReplayFast.packedGroup 6 0x12f41a6818f13e213b427784eb020e1b1c4078319062e18ac09982470492092c12685b50ea207d417580eb0cd619bc039863d0cba017c1c980b100160a5420189430cbd1d4627687a309de13ac273875106f21b6c38c850d125a24843cd87a9009e15e41204751850a0a5c11e823f05061ea4024804f00de15bc40b44878f421e44432889d104e0d3423387290ea21eb43be833b0ee2063c25e885506761dc425e818f069a119c243879b104223fa421c24d1259208614b88c68ea3209c1a6886512021244421878309da0cec3b8896710421d42480c827069a219439484870f361e0c19d8771031e12f44b386db0e3226e447fc7a903d215d44d289af0bfe24e23bac0431322091411e845d0af21dd2394c7290f4923ee3e689c491d71d7c3cac6690f691416276846f0a091ca6394879087e70eb42ac406387e6018a3bfc8eb00591dce29582cb100d1ca601387730efe1de43dd87890f461e0c1a6800d0ec21f1440a834d12361df444c87290f4d1dfe3bc8795084a1dcc3bf80270f761e241a6878311ea1b4c48d877d066e259c3b848f58f9a203c47582e691e727143c748e3899e2b3a3b9c85f0ef2238c0138773004e1e241a687a3001a1d843e2891b06ee1df40c7833d0ee1238e42f80270ee61e543bf800f0f120d3421288dd8ee2063c1bb8a8f0da523461ce8542911307d447a46c38d860b9a43cc5bd0c55205e1d780f708c51fae40b8a848c5f1fac31747958f2a1e4243bc1fd15091e563bc8795004e1eec413834d0f42259c36986db0f9a203c38c88770c560b9444c85b503ea1e9c44d852308ea23442b3855490ef13b43a847958f2a1dc242ec33b1119065e0cb829506f5205e35e89d28e5b1f344e2872c8fa7139c2fe862f12020b9203bc0770a191dfe3d287910ef2009c3e984810efe1dc43c487bb069a063c40b87a28fa71e943c887d30ef11fd63fa89668fa72c4c3bf8467104e0d343d08771097a063c3e9885595fe1e8a3e9c77f0ee2063c3d0888d104e0d3401387bb08ce121c3cd88d10fa620be19c877c8fa70d34147837b0fa61f9c36987a70b6a1f342b3852311fe1552413c0270f111dfe3d287910f2a009c3bf87790f7612345458789069a209c3cd898d001a1e9c3b087c512361df4394c729136a1ea23bfc02706761de43bf87951572209e24087a28ffb183456784448fdb1de43ddc791060a1e223cac88d105e1e823b6c7a70e07158c3cd46a78aae154c0dc898487870afc403436783ea156213dc1f103be00220c1c42d149602720afc0d912e9009e3c88027057a060c1e18043009209e40af821111420d9c0788af9001109e6064801282bf060c1e18049004e0af40af8279016a03c4434812684f3057c0c183c3009e0ebc13c80270f4a013c0248043057a1e543d187a704f60024104836689bf07a42ba82dd018a1f821e1c15f0306009c0d082bd03d20b74062800903c3082445885270387074c18d81c4834302d40788128804f1e940138a8a8167215404a40278f2202cc0af8183004e070c3d18771031e22340d0846f11161e6a0d0c7a309da084457280f101b21ff436987110a0e12c40d082f515da180453041a18a0e12c41088ae501ea0d141bc82850342012408b806f0eda2c520d0c2110f76090c3d48571139a1e6a05fc56b142a1a9a059c15f0306009c0e182110c2a050c57287a301b203c407a80bf0f422aac06180b306561db430081e113ba0bd205fc4ed042211a422787e90eb625243c682c506ce1fb402481a10b6a04b40f080bf14c9070e10880f911862bcc43d8a19001105a602783990aee0f3a06bc577079e01844e740b38186237204ac0c70011009e0c1815f004e02cc04a83b1009e15dc03083d1079e0e74004899301e204ac0418868812b057c1e1804f01f204ac06b816910f2025451d88550385035e02780f902560bdc17d86011326083422f8877147502562bb804f01f204ac162860f154621a443c8083147609141e980d70a66025430140b382be0ebc13c87a3075e02cc3d3879b0f1a096c38140b389da0ebc16287a70f361dc412d83a710ba036417b83451505009e0c1815f09be013c059857700c2002441380bf076227fc01340b381e202cc0944827878602fc059800889bf057c0c183af04f2222441383af04f20cac47180c309c2137c220876d08521e7c4d248e38f4e1e8c3ca827b84f61e6a444c15f03060ebc13c8575104f1e8c3d387a914b21e6a409c5250b191ed61d3846f08991d4623488128dcf23cc17b4509853a24ca13cc0f911c5060e3d281830f21095e12381c48307060c0af87a70ef209e415e87510f461ed406482dd111218ec12b878d069600343b087c513b227543be42578ea21e8c15e80c911121eac16e84ed064a0c8c3b8877d031e130c147850906f20d1417b82f501e2086410b8009004a111c4c486e7104e095c09e45098da61b5436d880f0fb21c6431486170a1216d42c7859707f21ea42b385ea8f6b1d443d184ed057a1e844178771031e12f42348a2e8ea30af407c8a9314362bf213cc1830f4e1de40af87830616223421882790ee2063c30387ab0ea21e341a58aa70da6203c4a4862d0f46124c27388fa8ea310c43a8849312251d463c18ac50f3611bc5808aba84f310c43c1830b02be050c583878d04f2217a37fc30b039e216448d41838f4a)) (q (ReplayFast.packedGroup 6 0x2bf457682170a56070a03cc07901d30dc43d386050f562c5c1938af915f901e61d982bd06e218143d387ab01d20c9c16e827b01e2228403c82f681d3148c15e80b515fa09ec10b832703a501e6584821906d9012e3b584750046181403c804a8113062c074404b8a8a1eac3cd848f0096022402783b10342035a025c779057a0ce43be833b0ee21e6c2478501033a0b7413d80f10342049c0258868833b0a3c3cd80b515fa09ec293832716321e343d485b9125615843b0893d0b32103c0fd824904e105de31985170a3e136426686e107ba16ac2e485f104e609d417a414f83ea08a2074c29506f101e603c82210766181415e82d10ed60b7c23a802308621eac18983390d8a1df404487a308d612cc2af8297136624f42c8859907a9022615e848501f22a4c43d8afc80f315141d983af0c0a0af43b5847500460dc43d58029090a137a014c023053e1ea42d286330f860ecc21883710f4600a406280b5024209ec2a0896d07460f5c20a851700b714840ce84fe80530cec3b882bd06721df43bc828f09420ecc19382dd038e09ec0f8808901e2016c1b886930da60de40bd812300520154114806b00d207d41b682fa80b70e9c23582df0dfa203c52a84510c5628f427884f301d216fc335866f0cda01cc32e8b0f00b60ffc1c6803b029e1b2403c41218b4a18cc3e182bd018a02d408c812104f60c9c2a0896d0746105445082f702ee147214fc2bd06721df419d87710ef212842a283b3075e008c1b884bd053e1e8c26fc0f9064e242445082f709f6275a14fc5b9051e11ac14f44bd8b720a3c23384850f460a7e1d3829f136627ac369873306f217640be85990b22202c41444bb8af2213a259c1e905ba1ea457e852709bd12862b18778890f0cdc3b8440f8ec21d743e2866706f217740be818b081d11de2d287c3134911d6216893e88d30e9c1f6445d8ef20c2c3c1442d8c0a27a2200c46b074e11444d5854c834f225402481a702590f7e0c8865887931f344078889150901d60ef8074878318141a583b78f1a0c9c3d5402386e210c4011427d885a03f422f402380462c2a0f3c4f50dbe1a42011c0230f4901de38684f4804722341938339067611740ca847700161dc405584bd00ee0c1c188878914421df43bc89f109ce13ac27683b70f461ea40b782db004505be15e82dd03ce07643de8a7901fa10b4461809d04fa05ba03bc33b0ee2288425e80ab032a11dc03b43b788ee065425e829706f21b4c36a86db101e220c38c8153080201641e4407792ce01dc36d8719032a11dc1e083b680ef1b5c36d86790e3201dc08943b788ee143425986d30daa1b5c40786f90cf211dc089843307be0edc1e484110dea1bcc03985c10c950f0627789f0804716944648575134a150c2fe802301aa0244529845f07820eba22ec00b0ed50f2631583c90c59100e45d8b0513f9100625d84010a190fbe31583c989de16f215fc4eb0c5909e61cc885104db2a8422141e3818e21820d7c1fd1445065e01d81f882af17fc16e411b858602d416e40638a4a2b5a005c00b0f49009e21389c2801f15ac29f400b8f22002c3948027001e018c08d80c90f12055c0c7c1e91341055e1a680c908ce12343d1879b09da00340f4875f05ba19a42ff8803089a1f6c1d381258ad61e9a08dc0c909021094221844102ae0fbc0aa84e3094223f413c82bf0582117422f8341001203dc4df81af075e078c2a88a4680c71e0c42f800f80161ca40138063024a1e241a6800f064e0cec3d187710f1a13b40c7833912921df43b0875f0f8a2054367871906f20c5c18c8285052a0a5c144824d02621ea41e4846f0f36013c422857901b2090c0fa82ea801f0324212800f0882133c0ab819711fa09e4160845d08be002408d81e7137e11a411e83af0aa209120cbc16b09f9055e064812d024e010c13c80f31001018e031800b004e119c240848d0f120d343d184ed02ae063c3c1879b06720c9c3be878d129227c43b0875f098212dc3e286cf0e320de418c8317031a0a24098894e82af1dc419d812580c61e0a073c56f0805018e0058827069a0bfc0738063024a1e8c237879b0fea1dc41cc89ee824b039c41382ff069a065c005406381ce209c17f834d00161ca413687a30d8603643fa861508621dc455580c313de0cf4195878d12921d843e286cf06ee0c640bd812f024a055c021804900c509b617f834d032f109400788dc81cf209c17f834d00161ca41108467090212343d1879b09da1b0c073831d0ee200343b0875f067a1f1440a86cf0cd21df41958375032e2724226878d04da019c1d383170d22092c102431d85fe0d343fa400b80161e820b8c171063911a609689ff010206ba060c0c115b627fc037400b96161e8400587908807148c440400b890e209c3948027069a24fc19d8771064e0ce40c783690f1a1df4201846908ea1e8c3cd804f0a06197c1bc86d30f9a002a32fc285052e09142bc87a88a071ef416d88848017013c3d1818f069a041c363880f06320c5c4b1862d0c5604cc124824b09ce140c2da88fd0f7a197c0fa82eb01d619ac337863d0cba017400582950cae1b6c1bc465f941e09043d3857912561ea2201c4bd031e0d344f884e709da1e8c47e87bd0cbe1f34201465f8f7a1a143698379050a0a5414482970f521dd4401800905ba06c404f87c88807) (q (ReplayFast.packedGroup 6 0x1cc4262805f0c821924058818b02a5011601180190f520c9c3c683390efa004c022805b81321de2022c8d512bd00a63b5878300321ea401180e108620dc415e84b9008a2c2c31983f10052121402d8a9280531e9c00c87a9004602643b582bd00321ea401180130ef2246c369880f0c5a139c014879b082e123c0bb402980521daa022c2bd00321ea401183710a8a01e43cd856d091e070c45082f502e603c41b6828112fa2bf4004804505ba00944cd41c3842e086457e81c281c310b43c14019803224fa04dc7830ef20c2c3be401996161bdc111854503ca11240708789004614041a68019060e026c135878d11821b4c3e686c7101e037c18c89610c5a04d40f380e884d7088c0f2809b0ef22c2c291856b03d20f0c215853c84472c2c37b80e10f4e1e241a68019060e2c343c689190eaa23020f2c0e10f122c2c3d186f70032038c236834d060e0f5432a867481c30064585809b0ef20cec3b8818714620ce43be8297020e10c41b8801301c20dec3d186d3101e0664108826b064e05ba0ccc92b0f4d038600c846d1616026c3bc8a3106721df414b82bd030e02ac1bd86d3101e24ac45387a68137008c04d8b0b0f1203843d186f70fba1e9c1a6801906220a740c3837b0da61b5c3e6880f0cf222f43cd83ab09061cb43e988f281c32c2c00c829d0622026c3c4834d08da038c1da86f681372c2c37b83c104462c3404d878d0046006418888c101ee1b4c3cd880f090618b431584e70b6a15a448e409b80460064188829d1616185408384310f4603843b884db013605ec0cc837b04321b4c407862b0b6a148c2ad84150aa9038600c846d06220a740c388c10156229436986d50dae038440788830df219e4316862b12d213c40f285bd08660f940a9422380320c4414e87a7161a24cc3c6417985be0c4446982b90d1e0c4a00cc019081d0576016896101d2057434886450632023c07540e985622a1200cc3fd01d211d400987890f1a00640bc86d30daa1f34363880f11062a1401683170632258448c862b036e023c2bf8135040a1a34347869d0c7a01cc587824f00ba1314058815282f30ff407487890baa2c2c00984e50f6100661fe878d01d21e2423a8013053a12f41ba86d30daa1b643e686c7101e1a94542802d062e0c6431581f702ba023c2bf8135003202c40a3814503f2191c00086ef0d421014127865b0b32088c3a0401981d21e241fe878d08ea004c14e83750da6203c315893f0d8e0c6409a812f062e15fc12387cd005a023c54284bd0fba1dac1b883691616008c41786d3101e18ac2da862d09ce057406c81f703ea1b5437c82210baa097400c82b711360a0c22586e102f201bc03881f9120a07941c9843289732c2c1efc3270f05079625c84c510f106762b581e481d31dac1fe819d07be1b4c407878d123203a449f43df9616004c23a8375052e0f7a272c339127d06763bc8609002611d405c876b00460dc43c18079033907860ed81e086170c2c4aa402f861a00ba26fc1dd0b5d078616381e083a70b1c0e944bd86ba1c8a25dc3570fd512ce2b589e4860b0a3c54d41af860a06ba23bc2c71049003e291800e88d712344df445b858e1e1217fc2ff133d11660d287368833149c2d8440f881e2c2a20ac5690759103e218885d0ee1079629181e487fb2c2c2188b1a87e322743be43df88621df419c888c87ab061c055810c87a31e0c3be83b786461e321dac187015622920c0c18107bd0e362dc83b481ef22f4451895c80331b4c407862b0b6e1b542b280f70032166437543798fae152a189c18112e10ae60d9895885630c5c0db8204853f00f41164275832200e446f40b9853a24c2025c5f30bea167c2e9401380960c443bc830d0f062c2c011801301321ea2009c3110ef20c343c183070f120af400983110ef20c343c183070f12041c218837104d60c443bc830d0f060c1c3c483390efa0a5c30a8209042202e43d38771030e20641db426b857a0bd417c817301221ef4193833b06da035413a8121803608f2060c8b114f102660f4817c8113189428e860d09fd016e2d287c3057a031416d8b1912da15041d7812111760e8c45f860d082a016c0bb404b809602243b580c1053e0dc4011843101320ac4420409983d215ac291853d0fc20314021889113220914107826b0dc204b4091848501320eb403485530bca0ae2158c04f091e083c10586e115fa04b207bc6190da61b64363880f0cce0c6431685df026a058420583fd0b790226025847506261dac3d3808901831eb43c44089804602243d481e901ee1e6c247804f01820ec425d40f78f5215d421883b301ed05f6319847681ef07a425985ff0582200c29f8043132a278a060c579009e123c120824504e60ac437080f7025502261b8802308621754044879b091e013c42081e90aee091413986e1043e030409580070582149c03a853f07e209ac15c810508320f4422c845b0c06146430d84a309c902262dc855f0c0a1eac193833b0f1a1dc419c892b0efa1d843ae82970f8a1b3c33385d906f2022418b83190b2216640be8249157d0c4e025829f86e21fb2138c0490259012e025893e83f718cc2ba85a50f8614ea025c76b009601e40118371033b1e9c3cd819d057a070c16e8219153209ea0cec0b504f606720e1c48f0dc2049c09680f515b9067605a80c5057a) (ReplayFast.packedGroup 6 0x237c36986d70db6203c33c86950e32287c04f808b00be11242128a7b11a629443b684b1157a238202fc79b0f460eb4276805f130e27343d385b50f52148c3ab415386461df416283250ee2054c073c42501ce0254308870a81cf11f421289c70342039a0a9c28f0f36002c3d18473075a0d3c1a282c5007a0c440c388df06fa036436986d70dfa1f5c33c869502a61514291817905fa15742b281f50aa61ea411285c713ea2b3c2138abc82a71e6c3d3876d074e054a0cec95d0ee1039e073819c8397169c29d40618c26180a02fc4ed074e158c030805f136e0fec20489f6834f13b44c3883713bd067621287690e162b420bdc55f0ac21dda0a9c153089905de1a7830d131e17320aec30d030e02a442c837682b3203c3e6877e827b29845154117853a0e443e5880c80c313a425a886280bf142c33183be80530d3407187fa80170dc4014876b001605dc03087a90446135402f41158a4a29f204ac4cb15c1021605b809480c301840e3876b00520dc400581770916021411184d50fc605ec004811501d21de208ac783039e0e64075c4df0ef903a61cc857710fe078c4c540858ed600a41b8800b02ee122c3cd822309aa030c29381170ef204543c680e906961e243d68085033a1e9c19e891912661dc43b0875d051a1f1440a86cf0cca0ddc0ac802d06322c3c099866d08d203aa042c02902ee1e0c11181170ef21dac1b8800b091613540618527022a03a43c487ad0f1a0d2c0d885d500c21df43d881d5052e1b4c49987cd0d8e203c0ae802d12c2021208ac1170ef21dac0bb80290f060dc4005848b0446135406185270baa01840e3832905961df414b813d022a1e243d686d103ea094c0e282510b9e069c3d3856b14ad069e4978688822b135424580c30596149c3cd81e704121e8c1d681c5054209443d386e10b72157c1d389eb0e66045209ec1170ef21dac0bb83710016122c11184d501860d141a688b10f11045e3b5817700521e0c1b8800b0916088c26a80c3036201840e7877d06520cf43c687710696208c36986c7101e0c5c18c89610c5615fc127813303961a7a074c061038e0dc410481d2818707943f18008810b03a407283c480c30214014878300c21e243d6834d0ed605dc1b8800b0446135424587e303ca00240ed817d0f52030c3be819d06521e9c19e878d12321dc43b087c50d6e1b3c1bb8a4f05a5030e042822300521e0c1b8876b001605dc26a848b0fc6079400481db02fa1ea403087890f5a0d343d782970daa2a1c0d185b905a61e9c04f864f004e2532042c0610f1205dc1b8876b0016088c26a848b0ef2021444587b30f4e17e43ee826b0f510216030837100521de43c487ad02ee1e0c3b5800b04461354245879b010a1ea402fc26b0c1e017a042c34d053a159450886d30daa1b5c3e681a30d2a0bfc16989d1045d01863b5817706e2002c11184d509161f8c061808502f6013c004857700c10216061876b02ee0dc4005822309aa122c3f1879b03ce1e8c1d681e50542264c00487a70412076c29383a702fa07143d482470abe021408b878d0b02246208bc0c304460dc43b5800b02ee135424587e303ca00240ed817d0f521e6c0f387a3075a0a843d383a70abe264c1048527038a02144f587330b72075c128877d0dc20a5c08ac5dd06360fe4438851901b2139c3178454810b16e410481b10ed6088416f817706e2002c26a848b068a0d2c1a781a710e21e3407a8117022a094411e806f010a01c428c895309ce1a3c10189c10a99030e3b5817700521e0c1b8800b0446135424587e30ef2030c0bd899300120e643d9852713de137c22385f9084e1df404f894d0dfe15041a2813d067d070e10982fa82f7031c56340c3844605dc01483710ed6002c0bd80c300be070c3d4405f89aa122c3f181e500be00220e1c22302f6030c3c6876b02ee00a43c183710016135424587e303ca0024293845d0ef20a7428488230fce1e9c36a85b5042e068c2ad82d3075a027c15d40c38ed605dc01483710016135424587e303ca0024293845d0ef2183c0e1826b075a1ea414e80b90fce25e43d3405f80be09ac061833f0c16183420c83dc82f71dac0bb802906e2002c11184d509161f8c0f280090f3611743bc834506961e3430781c30f46116c3d3876d074e09ac3d4829d0b720fb44de87270e420fe43e2875b0f3a23b40bd897a84d718cc45d41e587420792111c029151504f60dc81bb027a0bf20f3ca0501f20ebc1088ae483cb031c22341a78916069a0e1c2c5084a28144e381a1957a0eba0cbc5230ace232429d8adf031700940044177805222320a9c6270a8d039e2fc86110c260386567843e818b00d40cb403f818e00fa058c5250b3a053202fc02709aa18cc2d5870f0f8100a63b582d100521e841b8800b0916032402f818f0ef1017e3b582d100521e84064837100be1e24005848b069a1eec4d089d504f61df4214891b08861b4c1cc85370f9a203c31585b511320b9447a87a703ea0fca03cc5970c2d017e168802906e21dac00587a1057a032416e848b04f603c451a81a0808b03140f882dc80531e0c07080290f1218143d5804500321ea4193878d06721df419d87710f4e017c073877880bf004c00c895f0da61b543e686c7101e220c0168a8506a60c5c18c862b0c5a058c0fb857f026604d42e286e90e56))))) (q (q (q (ReplayFast.packedGroup 6 0x54000844906e20c9c510833906761e343be877101ba109407b89670da61b5c3e6880f0cf204243bc80ad0f122a14016862d0c5607d406c84e70b6a01ca084c9670da61b1c08786d70cf21f3436d847b032a00f414788cb00621ce446f80a10e360422087c131063104263a28a7a81ef0dc418383110f121de40b781e115ed037602d80230f4102b60b7809f01a202f4086800901b221ea02dc01506761dc4193878d14420004224800b01ba2304369805b0f42124c26a847d027a022c2938aaf0159016e06e801506761dc4193878d0f36002c00c80f700b61ea206ec015064e00040058371060e0c443c48779002607843d08af702dd02b60ac87888003002c3d181090f1a043c03b80010f4901de1a58076800303743c1810f02121e3400a87a30f36002c000877d067a1dc40548187069611cc0ae88c10da61b5c363880f0cf20c5c3158a1d0226043413781b50072263a000c0dd021200541b8825d067e136c00a8001015a045c3d4826b15b207ea08bc00102121e34087834b075a1e8c00587af052e24cc36987a70caa0a843c440ad81ba2232000c1090f1a03743c1810f06960eb43d1879b00161de401e895f051e073c37f83050da61b5c05180ad0b6a1f34363869502a61e4c18b822f044a000412484a1040d037608781090f1a1e8c00a80dd0f4a2c0c37b40dd8016005419d8771030e0ce43be810f02121e341a583ad0f460ddc369880f01ba1de432a8099025d0376084878d0696002c0c3810f06ee1b4c407862b0b6a1b5c34a8679002a1e6c3d18473075a00f414788bd0062054c4f381130f9e1e8406e809f09aa000434881170f5209ac2fc860b0ff9045e49589610aca0ae2087c1090f1a00541d6800b060e0c4418680130f121de43c187a103d20a8415e833906760b743d3877d0ee2034405e81870012149c4d287a9052e2062084c10f0f4a002c0ca81090f361e8c1d68015064e0ca419587830efa1dc418e80a90f12026c15087a70fea11cc2768137074e02a40ca811705a607540e68176826f065401c8295081201640c6865b0e2d045e2768a550d5d043e0878109002a0ca41958771022e1e0c00580a9030e0eb43d180150136285c0ae86d3038e203c32a817d025f1e243d482a10331045e1a68789021e1e0c005801506561dc4054818706521df4084860f075a1e8c3cd809b05421e9c08b87a903f616940be863310da07ac3e083a2822f02a40c38473052e00bc1be8743039a1b6c0bb80390816016432b410f864e0052084c01500160c341ef40ed8f4a0c3420389ca80bf1dcc02f40e1861a1e0a046c80f0eca117a045c5f90c16183407040778f8e2522033c0a90d61017e40382cd0011005e35b82d2802b1eac45780150f12005c224805f16161e84249834d00160c1c03386d30f9a203c316862b09ce16d417382e501b207d4039c805075e1192033c0670015017e3d588af002a1e243bc8b0b0f42005c224849300160d34183805f0da6019e4b588c10f4a1dc423e84d680bf00543c4834d101e18ac2da87cd002e002c183879b11320b9447a87a703ea11f429189030aaa1e941d28567022e1ea200bc0150f120d3400583070f561e6c3d186070f06005c3be86550da60ddc0c38486802f002c1a6830701c6181c3c184730fe61e4c27986bb0d821f3435e86ab0cd21b4c3ad845106ee0dd431583a7030e064414b82890ee2019c192872f0f1a23e42e240158f5622bc3d5801506e207a415e82dd03c2181457b87a0802b0b7c3d5877900be1e345898015002e1df4045842508921eac1a5879b001600f4188818711821b4c36a86d70db61b1c40787d90cf218b43158319062e139c0998131026a09bc2bf807708ce11ec22f84f501b21c1c384810900e619740a383ff0536195a03bc1870622279c0898a7b01da05240a3829b0cae19ac30b83e300e5005e5898015084a11243d5805f0f1a0d2c3cd800b0ef200f418882df051e257c36986070d8e203c3c180170ee218b418c8317093a2ac40b0824900ee119c23d84d70f4901de4f38275032a01da00bc05f04ba0dc40a18340802b2c4c3d5805f0f1a1e6c0058779007a1e8c1d68473002a1df400b808b8ee20cdc45740178efa002c239834b007a0c440c388c113ce1b4c36b860701b20374363880f0cf21a543c1862b0062044c15e809f06320c5c097826f0afe211c48f81b1036a06dc00489a904560e843d4855d120d00561a58311051e257c36986d50dae1b1c40786a50fb219e434a862d0c5613cc27885b502a6052c18c8317049200540c0867f026e0374046810e802b279c08980dd026e0dac3418017002a05e4132405f8ef21eac02f8b13115e022c191877c8117002c3cd82c50366039c3d2847b05be0684005818706221eac48d86db0e321b5c33c86d50fb21b4c407842508921e6c01e89e702260364045862d09ce058c22f80ed08fa19cc3d284c3141a05e430b41b385a20c541e8879b00161e8c23983ad007a0c443d5828f12361b4c36a86d7101e1a943ec86790d2a18b431584f10b6a054c0a581a1864a1dc20a5c28f0622061c01888df0226037432381790c2e13240a586ef0afe098a0bcc59b0b261bba0a9c1c9036608942ae83670ed9017e3bc87ab162622bc1a78351068a0b143cd800b007a0c4416f87ab020e0c8c3be828f02a61e940ca847b13f2) (ReplayFast.packedGroup 6 0x40a047c1e90aea0912046c1b9037a0bd2044c16305cd02062ff82c90fb6002203bc2c90c7d01ce56781ca80a30fd42d9402f81c61ae2014c41b1165009602683cc803300e40198028802721b42d68886801707541694001801600040398615002610c400c8789069a0e64012877d06721e0c0178aa915560144031402f80321e240398013000200943be834d00160c1c55a83290f461e343c987cd0da60cf40ce4025802600041cc80190f120d34005830700e600942678aa909aa13844a6852500c612a43b7814d038e1de41bb85730ad21b5c3d487a70d2a06ba012c01300020e6400c8789069a01cc55a87a3005e1e9424480b10f66111c0128427013e1e0c4a686ff011d00be00c8789069a002c18387f080530b94173820103fe1aca012c0190f1201cc193878d069a002c18380130862000401287a5005225ac3d184930da611fc0ac40258002004c24480190f1201cc193878d06761dc41a6800b060e10c44ae86d30f9a203c01687930c5a03643d1849311d10066009807300020e6400c877d06721e0c0058107010203843d2833d06521dc43c6834b00ee05743d181c7156a018c5544019803209740058107000201cc00980810f4a06541cc802508fe109455a84431552188c04f84a90135009600c87830016041c000807300260204070825d0f4a06541cc83b30f4611c427680770f1a0cac3b880a9013615dc04487a90b4a150c0e3802f05a6057414a82890d6a0d44325871900490226054819507320a5c560802f0dae1b6c0e386790e322144089850b0762290200cc00b020e0004039801301020e6419d8771003216942b98543029a0b6c2928aa914ed02061cc84d513b6122405887b3088e18042148427129a1504010800903722512012c6f308e213b428583e10821008e23887f680331e943d4802500e60064005818705be004c218800107660c9c011878d10322502012c013000211fc3d180730032002c0c38023946601ca00cc297105d004e03980010766002c3d080190f5216942b980130f120c1c1a680230c66105c3e180250bea17ac58c8771050a09dc134818706e61df436987cd0c121e0c03a80990ef2086c3c987d51135004e00087a100321ea403980130ee2008c012c5a50c661f0c26d8397156609aa009c7a100461e8449f807300021e8400c87a90ae6169431987c30a760e2c58c8025082e17d413485eb04ee0a1400580ab030e004c1b88a2100ea02641938373056a1b5403480810df20db453c87a3011211b446240738002002c5898431012a1e940398789060e00a43d1849308fe0232047ca750ef101ce5458b1300020e643d580950f4a10c400580a300e61de4188808f12d61b4c36a880f0fb200343d18493156a110c25880d1017a185c13d80090b1e25ba047c00b00022c4c05180730ef20c441cc87ab012a1e941a5878d06461df414789f90daa1b643ec8667015a1ea42b983250ee2130c30b858f011e02f453140a3857a2c4c3d5800b012a1e940ca800108ce11fc3d184ed01461b744f8831109861de43b881e9019e0b72051c34b0f1a0c8c3be81a1012a1e94589800108fe1e8c276846707321eac005819506e218ec26187df034e1c4438985b50dfa1f64227861701b2163c2cb87a90ae6150c04780750a7617ac0f880bd0dda1494209813b07b9025642f878300022c4c244800b00e6028c3bc8311012a1ea405c80e78f4e214413c80dd817a09ea04ac0b10912105c2b9883d029a03742ce8094816312242fe8525012a1eca051c34b0f1a1eac0008b130912002c05183250efa1dc40c380730ef20c44147837d0daa1b643ec8667015a1ea420b8573107a0374058809481bb2ad43d983b1085209ec42840ad8b2e185c25887b30bfa10a413d885110fe1fe43d34073873215dc0f4853f00e6262a051c34b076d023e03a827b11a20022046c34d0dba25ac27386d311f6117a039c52715ed016e21f839507b901460e3815c802b0e641e783cb00fe014400e801b13150006005805b0f060c343cd801506e202b43c6834b00021e940ca847b12d61b4c36b86c7101e19e418c831712c618ac3168a1d0afe09bc2758073011a1df448f833d036a05743b8408d84ba092c19f814306d501ce051808f02190006056878d069600040398425002a002c02d8783061a041c26a847d0576298406e877d067a1dc4069895d0122023436940dd802a01cc26a800108fa022c13587a90576027c056878d06961094005805b0f060c3414b87af0dfe24cc36987790f4e056456a8788815b0054039800b00b61e0c18680010f360cac3b88187015202b406e87a508f6039c4b5815d0dae071c33c810d01b203b43d485750b4a26942a188c90bfe149c1d083af0012207c21d818281db1e6c005801506561dc40c3805b0f0602a418680dd0f4a11ec073896b0dae19e408980390db61c6450686d3101e03b43db83ee81cf03743d280ad00b61e0c005801506561dc4054818706521df4307800100e61094186879b068a0d343c482c515aa201c38587a7075e149c07387a90aea169407b80fd14de002207bc2c505fa1194326817081cf11ec560829707190376005801506560004039842500b6041c26a847d0576298406982cd01cd02b602d87830016005419587710152061c194809a80e7223402dc00b0f36016c3d2847b032a)) (q (ReplayFast.packedGroup 6 0x5c0ef8a28802f00643c18001002e1e42045c60d0c1617e401083dd09ba111200cc019109a182c3068acf07690066305860d159e17dc00c861b0a750066305860d159e17dc41581250c1607ac0ed823503d2006455480d28033182c55481c70c16183456785f9088a027c04584670c1e17ec3c180010f1a1e443b58009078a024417c8a5d0f120b4c1ab86af0f9a0e5400c87a302920d2a069c60b0c1a2b3c2fc88490889005e1e2860b0c1a2b3c1db801707860b44087814301a604643bc40d3862a034c18d808a8233182c3068acf0bf21dac1e387811552022c222811904c602121e3c60f0f1a182c3068acf0bf217dc554894d011611142a084810232027c04281c70f46098c16987890d5e203c51b43c382860b4408380d307861de2069c60b0c1a2b3c2fc85f7062a11141ee80d30b5a1504010833303e50f0e305860d159e17dc0c483c30a82071c03340178c16183456785f9002e2aa4222405b836e1e6a00bc09f0c1618341ee84dd01161e6c2fb860b0c1a2b3c16883c30a82071c2fc81b70aee15cc02d847f021e29cc3d487a30b72005a1e2c3350ee1005e4c380170ec10f0e306894c87830c3c1dfc293039e1a5c54b410f8c16183456783b70bee0efc2d285730a821dac305860d159e183c2fc85fb0666187404584450902046418d802103e606e417c87a30f121e343bc879b09da07f41808357021e0b921dfc76b0c16183456783b702fe17e4246861d0f650ede306860b076b17dc493853a8763129425343af895612b430143ab855a0f1c3b38244851716ec14585dc8747067c037426b857a04940f4826b03960dfc11f411b83d2046a1cbc1a9024d039e18680e6829b06dc0c9814c82d70da41b3816b03560c0e03782e103ae17ca033c30f00cd05e62b1817880e70f5c03940e9891a03a202dc30d00b502e618180b8872b0c0c3c943938c6a0c1a1c8c50109210e362808498835b14040d643858a02138a1bec501092d0dee280841e86ef140421143758a0213f21b9c51f0f490dc628c87a486db14743d2436b8a361e921b4c5170f490d9e29087a4835706ac3d2419f833e1e921a9c4f70f490d4626687a4869f132c3d2434d8a221e920d4c1a90f490d2e23e87a4868f12143d243418a261e9219fc5150f490cee20e87a48673105c3d2433789f61e92194c4f90f490c9e26987a4864b13643d243238c721e9218ec50f0f490c6e24587a4862b13543d243138c661e92188c6370f490c3624487a4861716840a6420b8b5a082a051c66901450c1e0008790860b0fec25f850c81370d5c04d427786ae09da17fc399091a2182069c007000a034a17ec875041a22d443e410183c20402116c0c905b906d64618363036900de456822d006e190a179c57310fd076616081d905b90b9e2bb88a884e30694138427384e62b0a0b4c2bd10fa116443a88f105e6048a074c39901d205a40ed81eb0322002421280b708850b36293800885970e644c5843508890b0e0c98602857715842cb829312790ae61848876856f10a413d8434856b10ec16e42b18b2e03da155c5a5042d011615e804480b72aa402d42a18732085214fc18b14890a762d084a882271d1c089429b8c420e22084c48d0211074e31a88e481b7074c14d402d950a00b410280db07890a6e1638602816702cc0c18a04852f23c41c440e18526038214ac385141221aa147c02101a50a36064815c85131d343924283884a180a0d3c1e7034d0a06277815b0a0d09e605489ac804b15e420d80248053151401441538a8a054a0a3c1470f4d004e00987a680bf017c3d3427787921e9a13ac7870f4d012e2a2804a832f065c3d3426f94ae1e9a135c8cd0f4d003e00787a684d3100c3d340bf817e1e9a132c6a70f4d098e50d87a684af2bc43d3425388ee1e9a128c6ad0f4d093e52487a684972bb43d3424795aa1e9a115cadf0f4d089e25987a6837f15140df4225934e1e9a111c3470f4d087e44387a6843b0aac3d342198a521e9a10bc8c90f4d08564fe87a68423255c3d3420f932e1e9a105c81d0f4d081e4be87a6840721443d342018f1e1e9a0ffc2150f4d07ee10c87a683db083c3d341e784161e9a0f1c2170f4d07861d587a683af172c3d341d58b8e1e9a0e9c52b0f4d072e10887a6839315c43d341b78ad21e9a0dac545043906ce2a2821e835f156c3d341a78ab21e9a0d0c5550f4d06762ab87a68333154c3d341958a8a17420c9c5230f4d06462a283b0830f15142e941838a8a0eba0c0c5670f4d05fe2a2857a82fb16742f54179807a24320bbc1ed0a4a168a0b8c1930a1905be21c843d0259058e2038a030a0a13b4260850b031a05fc0b1411d90ea047443e4169891a05a20b1c5bd0c5100a620d806b0af217cc513802882c3010c51c415d884a1204220406788f600f403341598586216a0abc5970f15054e15e800701e223bc17b414b951225ba0a4c18900cd051e29188b68167013c24080f910f602cc094413b8aee234209bc1eb14bd04be2618078822f0e840f881570a81044e18c8317026204cc467410f8f2a1b02086c9370c61042607485770fb61e7a081c60111ce0be207bc5b90e3e1762076c35702b103860e78226817302a443940b18f9a0ba2056c563053d02ae2518602814713b4229409b8d9e2054172831703ea095a04cc359062e09bc315409582ce) (q (ReplayFast.packedGroup 6 0x157411a85770f36060c52c84070f4603041d08063155218942c7852f0bae180c2738a70800f005c3b8876b008224fc3d085b90f0607d414d83890c3e001c2ae82350aee1e6c23d8a590f4603041d085410bfe152417b872701b2194c13c4007800e2854164860305ee14cc52140078a7a150c2ff83a107320bdc060837d000d035e1068311062a035c148834505da23c407c80170c4a253421386030a5e14c412240d78622047c1d18388800b001444680050ef20c1c0238019016a1dac06b87ab021a0bec09082f505920b1c4c9813101fe0a7c07a829b09c206b418a413193260b2430082fb012a0e2414d8311066a03d4003839b06f904863b5810d05ea0b244c98a1504cd047e0d58311071104363d588f1021a002c1c985750b4a2adc2fa400b8f061eac3d4804112b61d8435b86cf00160476199877c80170d843c688f100e20d143d583c50152002c089410d91e20d140d5831101f208f412180170a6a089a07cc31500fe01341b3836d0f36119c1a584e70f4603e414387a881f30e9c2dc810c81af001445740d5863a0d341c4400794c22b2422040058ef207a4183800500fa0472002c3070ef202d40028007057a29b44ce889f06c60cb4197868104b20b7405f842501a902fe296858b0c05011e18380f90f3600643bc82af10d60a8c156804701ae082411b8231047202fc5128008817f0d942a780bf002e0e7409d81eb03220f342d6894d0bfa0ddc19482f706a205b425740d78ef203e43cd811f10d5011e435804706ca02fc17b40478f560abc3d485b905521df42cb886b050a03ec07f87a30322047c10482370012035c02383f90bb61ccc4078987061a1cea08fc0bf02e503e600c80b50ef20c1c157886b055a0d9407c8783023e0f0417d80ff02ea059c0b987a30f520ecc2ff885f14b20c4450a812107d210842d6854082430db41b983150929047e15782ad10d607d41188239023e17fc300899305de217c1d9818302421e8c2308465066e1f6c1c6412188921ea41d98a590622067c29e853f0fb6188c1f4849506cd047e3d4855f06ca0ecc48587a310be29642dc8311033e047c1f484210b5a150a08fc90b0f460bdc06c817508020db418a87a081f300643bc8307055e1ea42af886b06ca0aa43be8285057a242c3d183a701f104761988b1281f3006419882b10f5501f657b898080330c1c3bc80b500fa00643cd40f593261b94010812080fb072c0e48a3f04a100663bc80b50766072c1288125003223c450a807c817f17fc0f58992816b021c3bc40b3875a06ba051c135026220a2043c00100521e42027c33b010d010e1b28a08805300a450a80430f36013c05a8a071119010e05f80a3016603e443e804310f621d412740a38052028c0788a14814721f443a80430256028c18d802903d22232051c02910fa21d4021812307660e440ed8084808700a4119804911e20bea014c0290f4603d414a83d5024609c410480bf0166047a014c3d5052a09c407a8123025600a418d8209023d00a605f80a3052a0474021802907120abc3d4402991e20dfc01487a88087112402180f5052a08ec1c8812b009223c444a4043808609c207ac271041a028c07a42718146282c1e7404381460a541068209010a09c4021812301eb03d4178889300dd09c608e829501461ea400480f1055e116414b411d852a028c08e838904e223c208ec29510d603d4051837f05f608dc0918a0110e21124042811d07210a5617382fc823b013c08e884b071221ac07a887102462bf449f4271817e29643cd81070aee0eaa051c0a3052a0824106827107be0cc43c1860907a10f7e3d580a3052a082410682710c0a0f42138c87504e21bec0934295852a08f41eac04911e208ec44a425786461ea2051c0a3009e095c14a823c84af028c246804f023a082412b80f101ea00244358a3a84af0824127c123023f2bf444640a38706095c11d80bf1172093c0fa83d501b203d408f879b08ce1e8c1d383df01461c921efc86b048a1e8c1d3855d0a950f5611d82f684af0c6c1888b12849f0a5417d811f047908ee2ff82c70476093c11e82fd05de0bb41c48123155a150412b83d1810a1e8212bc61f1615093e435819b047603d40918a0b047217fc57a899284770b241638043001102fe0e58257017e08f402180491326083a05fc257017e012411d824f041d0f3e11e82fd00920a5a165c57705950f2e214839b00110f26131836c878f0c6c18a87e28787064c0cc40e581ca113a173c2a310e9069e0c981250fb6069c00441eb83d60b9a17cc1930a790a9619181a9071109062bb887e82d30c8c17c416183d200140218161008a090415281b2816b02d40788168844f0c5431240bf844e03c405f43c186ca03ec17d40ef80aa03ba1dbc3250c490ed609981350dd50cfe38880228523067c0d5806e850f005c45d41d183fa00f40bc80ad0ef6074414382910d650c0e035837a85f30cec19f829685cb07f4184817910660b92168c4710172038c418407b80f601ba131c3230356067c181424b822a2b4a0f9c427069e1eca0a8c133014205420bec0a90781052615e8602823307540be410f8006001c0f940198b0a072c46183ac802f006416880171119034e17b80f10495022e19883068033000441d40178c1a182c2fb8acf1056182c3068acf0bf2022c55984dd088a) (ReplayFast.packedGroup 6 0x24e0de80bb0125029e03080010aba0e640c98203029a005c185894d155204c42138853107e180c049c09305b20a3a050c4c309da11c418480e3046a1fc44ef80a701420d7c388871d0f9a194c0b2407789da11c41084061825a0184457812880c31574381806105f2064c00087910442077c13d8af700ee033c1a780c103920eb419d819903ae01bc09c815901f703ec13240cf8646087c17c8193159e06cc0ea85ed03320b8413983ad066e093a03bc55d0e06018410f839f00ee033c08c8ace819f1c0c2ae806105f2077c57b821f07422a7c401827b0326033c0a483af0946056422080f101fa0df2067c55d0e06064c03082f903be2bdc10f83a1153e200c13d822102a901de381855d00c20be40ef8af7043e0e8454f880304f6064c0008791044201dc06781558c060ebc13284a302b20eb422b8440819f2bdc54f880302920ebc251838302b2110453c80f106f901de17c827b043e0e7c56781b303aa09d41d680cf070601da067c273047a2b0a030c703032604a42ae858f15d2018413685e1038214fc0aa88af0476033c0e9c193075a0662067c4270f360a0c1d884a3051a1dac090803d019d070629c80ab915e109c0c981f103be200c57b80ab088906e60d5804e80c32ba4213858f0e06064c3cd80010f2204a42ae8061075a06e430183b109460704457828d0ed600f409e81210476033e220845f013e033c06c87710986062433d8616827b0f241a585e3027a0dac0d081ff0521070629c844501bb037445741b98e06064c094855d0bf6055429f88af085e09ea0aac1290742200c457406195d2109c0e981930c2a08840cc819d0bca070429c82650372018410a8993057a0bb40108389088a05540f74215884e180c251844515ee22ba0e0c1930332075c2da819d15d214fc1d081c1132608ac00488af017a0b720e0c42704421e2410d81c10c06184c3c6821501361d844bb42158f121e041848783045a1daa0bdc2210ac605ec3cc4129825204b63d485650f3504a6000855d0f221c0c3d58635047e08542d2817f073e04660ea81290231049e064831b134103ce079812680c30b14030403f929a089a00fc01f034a083c30083b8803f031c01f812d041e007c46c427d86a61ffc2574271864e215a136c323060d04ae1a9812a84d308fc5854267847e217a131c1d70bd908fe11f831306a20a1a11fc23f060d09761488341069108fe11f859f0c160cc4128888c847f0f741898325050d028e18b83190492028a00ec5ff003a23da0adc42508fe235a0a5c399016a052a082c27b05b90226044815b13990246546823e80930124048810482c71bf43f487110eb6058a123c1fd01c21a4c3eb87b882130e6408480b70852268a026c585024a064c12387db0099032e14985970195096614981cf15dd09562cb874a84a30c44113424f869609f20f9c399091a032434581f2848709b44c04241953e268a11ec3030bdd052e0d6814a84770ad429f4067839e062403342398006015404842378ac61efa08ac575022908d60c480230e2a21ca02cc059088108ce184891484632bac3be410f84ba043a028c25d00a1019612e8064843309742d9420d867a1df2104c25d04a9080612e825883df09741a1419b83de1df20bac32d0ef9059653f817482570d1c1b5406d80da066c573408982ca0222048c12b012204b20fcc5fd08d60bfa0a5c14b0ef907ce064827b11b5043614c810c83d7163c2cb89f30a8107860f881b71151077618687b282ef05dc3be404d884a10a454f83ad142a01320e9c5a90ef9072e2dc87d7101e18a42b085b9080e103427684ef075105fe10a828711c605fa0e4c32304c617d41b6832905c106ce574821f04322b3a0d6c1dd0ef9067e1bd8ab700d601fc43781b2832b0d5c18b417f802e09a20bac1f905d105ce26e81d2806f16e42b081fd0b2e0a4c15d85d906ba0d7c399873f0f9a1a6c548803682db0d2c3f24167869603b2094cae306f5049e093890f0251020e15e85fd084a10a4213827b0a7a15045678399074200241d6817f03c6020c340413b83b6013209bca5d0ed504c619a8790824311ec3b5411f800a1e22086c40b0bbd04061ab831912ca20b207cc4c30cf9011e2128101004e011a07ac39b01a2110a06bc42511e90306212834b088102d618681f2810716240d740818d1e190a03ec393050d01ee00b82c2808f109423f804680bb0b1c56540598796111a026c5270481012e19c830d01ce064441e404783c208043f2817506e901062678686804b0c6c1cb401980ba0164089400786ae2a72002c0070ef20014104830706621eac0f4807d0e75001e3bc8019008e0c1c002893f0f421e0c10680070aea0094020800b009a217c1c98287009613741bd404d8aea217c1c983890106012a020c93f0aea1e843c1820905da23c409b80090852217c1c98017050e1c2c55440258aea24fc3d08399008223c4026841b004a0f4c23f81908083082451d8009127e1e841cc820d018206440128a2480170c8c1488388800f1de405a8019008e0c1c00288af0f560ccc106893f115e1eac0ca87a90f421dac06b800b066a24fc3d082090642001c2fe8429084e002450a894d1021001e104820d04aa005c49f87a1041208340038387008201ec3128813155101ee00b80810c060bdc298816700f60912020c0170b72)))) (q (q (ReplayFast.packedGroup 6 0xaaa008c399029a080c4a6842710a6024c03d400f801a005c012878900020c1c3b5800f062a011412883c506621e6c4a68321026e1e0c09480310f1a1e8c1ab80e308e60e5401787d10d76061401986ab0225003e00683070662003418382050ed600043c48025002e064c09b8783008e1e6c0948011024a003c0e38a1505a61abc0e887a3050609dc52d40118ed606ac1e2400f800204a423d8307040a1ea4203801703260884092800f028e1f6c1c5894d099e00443d181d101c625fc33a8279037a1e32008c42703260a0c382878d06ae09dc11186af0dc60e9416983bb0022073401c805b032a04041248761102a00b202dc6cb0d561af43ac80df0101011e3c181370ed61e241cc814d0406011c4a681c70f46214c0e8809f0d5e0b4a022c14d016a082c4a54031884e0d2c13e4025804a099418340258c2a003200cc5750f51003642f83070f5600343c180ab057a00640648045041e260418f806903be2a7c0a48031027e0092018c045095a009600480f102b100660ba80ab04d61de4012876b00961ea42cb829300321e8c1298af71302071c0f88a9f029200c4073879b075a00f402d8537088a12c41a7832700f20f743a985870d36053c059405b832606740cc81fb03a500c603b874b00b5006615e81750326109400c81df03c6071405f80ff063e01ac100402581560af40c9818100e61dac012844904a62bdc4c0827b00ee039c1d682750062066203bc1930986062403b833e80630f740eb834f0762289419d8160804b060415e8175032610c424987a30032077c0f18207038a02fc18f81d70401006605582bd15ee260418f81f104f629e407e815906ca089a006c7ab060e1e0c01880610ed607cc064806f001a049c18d807d004a07c40ef8a9f063e1de416a8443012e002429b8701075a0f0c2da878902a2001c025859705261862006c783006201843b5806f019207cc3c4831f0f361de43c683570156130c00c812f0c2e1ea42c7859b0b26085c084827b01361c4406087a308de13b4006818d0ec21b3c05140c1890203ca04dc6c7101e091a00cc4c30f1a0d5c3a4874f0d8e203c3338019032a0c644bb8099105a0afc065824d02661ba449681190b360e3c1f3406f8192064c09287db0236076400440318f560c1c0a2878301561e24184804b0442064c2188175063e1e3401880e70f36044424987a30696030457b82db05ae01bc04d873f0ea61d840ab8079105a0fe425884e706d20e1c1b840c186961e2406081d50962041c03c81670e91041e0c987a902a206040ef824a80631e24025822101421e8c018879b036e26c410e4031898606241ab8309020e064c09089f109d600c413b818104aa1ea2018c03d0986062418486750d0a1a4c3888749006101be57b81df01ce064c3d482570302092c10b853f069e109c21d806f0bd205aa0a8c7a904ae06040d98ae9041a086a018c03102a21dec18286170b261baa0a2c10703261e0c3bc81250fb607a4401820305ba08f453440ff857a23c453582131339016607f80d100b104461ab8309007a11cc07182330f261aec36086ab11560c640a2811084d302dc078802484cb04743d540cd924a0332040ca8512c20202131c6af101e20b2127c00d106e1412123c82d032a25dc2758099122d046608c878c848b119c24088350f450336066800883571de43d4878302fa1e6a024c1ab0636012211ec1e715ed08d633389e0818b0314117412b86a206a4095422d8c1a24d2115c4370742264c3cb4227875e04fa10cc3570145085610a859d07ea0d3c1ee40538be6091419d80528293064c0a4421584d21e82108c78d0f461fbc3b5404788fe011a106c2a704c5081649482a10c6a004a0bfc1fb041104661ab86c7101e02640ca874712ee093431e8354802708fc00b817f0b4a0604009811883ff18d414341ef911e05720f0c3a708e60ef20eac34f0ce1074e2c385ce83a31bf407184ed08e2113a013c02706e9050e0a1838480cb050c032413f828604fa0e4c20d0ee103360668770838313843b841bd86561dc201bc309006d05e6180824682cb158c0e8416186460f2201fc017007d04f62ba816082730c240bc40ef861e03ba08bc52506150426068811681ff2a7c51540fb8c1603ea059c19301ce02ca07dc5a11025033e0fc8108813b03fc19b845e80eb02bc05286ea80df0e84136819300de2bdc21d843d00ea2ba40b585e303a60d4c09e406f90060b7413d819304da14e42f685f5019e075c19d834f00de030409c83ad01f602720aac875090202145734093837a10c41e8809280e70f64039408181020812098c0b5061a0e642b984c707ba01cc2fe8270825302a4098877081df02a454b40a785c20acc077407d884e0c6c1a7844080c300040ba8790809700043c8806106621eac025873a80c32234025c0010aba01843c880a70ac21ea41cc84c700961eac554807c809722bc1cc84c7044207cc19889b10ed61eac57b815b03221e8c0258015056e11142588129025b13443b8412988e213b40c480a113be27c4404878881bb133c03e40bb83e622ba055c32f0ee1029e05387ab00c202ec1cc8203029a02ac57440bb814e1eac0308203029a02ec2fc858301ba0f5c10c89f3115d03761ee80dd0de102ee03080a70f56080c0c980bb0c0610a413d88ae8177064c45781e11005) (ReplayFast.packedGroup 6 0x7fc2d286350052003c07d81bf00860b842f8837b00fe01ac0d2816f041206ec03140139516004416f800f0ed61e0c3cd8013023d00460008a8b00221e0c010800f0f361e243bc8781078a0c8408e878d039e0d5c43b86bb0d7e068c3558651152e225c057803b02250086000800f004216e43cd87a10f12157c52c8407023a1e8c03683210f1a0d5c012881b0ec21d742cc85910d9e199c10c82990bb90086000800f0f52006431a85a503fe0abc2fa83eb033d0046545800f00221e0c3b5879b0ef2004e1e280670239004600081371516003c00887830ed61e6c3d0878908f602a40c480130b72101c2af811d004200ac2ee828b0b32164414c82611246299c169402180021ccc39f87d7101e194c2a4862b05c609e2009c001001e1e6c23d801703061ea400c86350b4a07fc15780dd02e60c8401385f50f1a10e41bd835700d21ae4017837501b22b32008c3c51515003e00983310042004c198888d000200cc3d485b9007200142b08783001e004c1cc848d002200dc19087a30f1a13b44c387610ebe1d7436786a90cce00b414982590bb217742c8840d01460d6c1ac8829096e04d424f402d87321234020894d03f208c4075802c80671e0c019886480731e0c3c488650002003c009839901d212340fc80330ef201043d4804b129a16e42a08179033606b40164037911e0704223400f80260cc40078021911a004c188800d002e02d44a58250801f00840074035800206d453c40218662004a007c88d0002004c019800f00221ea43d1876b0f0600142768471078a0624010850b0396047435780ee804327b400040118732005c2128ab502b6133c26e801107ba180c03180211325003e0008033001e004c01a87a90b721e8c3b587830f121de40fe856102f219840e48675017100d60008033001e004c3d485b9006a15743c187890ef205e408e4035956a1374267811707b900ce1cc80130ae6009a007c013053a00cc11087a30ed61e0c08f82d1001d00ce14e8aa91569009e00b86350b4a05cc29d822d0021004e3d58027002500b604282408027004c39d401584fe061a009c001008e01140c88013061a22bc01680150aba04c405a8399006612c419387a90b7200d42cb8038806700040098047008a064418688af005a00542ae839903ba1d8c02c85fd0c02052c01981eb052616e42ec87330ed600dc3eb8789128e1522023c8af005a1de2022c00100260c3405a8399084a2ad40ad8271096222bc07a80bd059a24443bc80330b7215840f58035007301e41498734806b05dc1ee403382621ea2009c7ab0026009e05d873a80271eac0198a8b004e004c3d1876b0ef202843c482bd08e20624261802309da1c444f886fd068a1b9a019ca8b0e7600b60f4813b122217fc57b82dc804f1eac39d88af00260e642128ab502b611fc07a80bd059a2bdc13d82f312de0fd40a183db00a205d2012ca2d0001007e000830903fa02c43a4401381562a2a008c52507b9003e09d80cd025a0e64165844508522852006c0170b5a0eda000c00d060e0cc4000888c801b2c4c000c00d002e004c037894d000209441834001801a004c008879b006600b4012801700e60eb4037894d001e1ea420387a308de064c18384ed004e0004258822b155220e412785410b6a0d1404680768003003400b801300e61e8c008879b005a00cc01283ad00de253400787a9060e0f1401a80010c4a0e0c02280c7003e2a0417b80d9048900d62378162804f0c8400640138002003401a8027062a0c6c0f2805b0f06004c1e380250f120c1c18881a9007e04ac190836b03aa0eb43c684e7013e017c3bc830104c62a5a01ac08b0019009e02d879b001a1e0c00987a9080e00943c4830700720f14013877900960a4c01a87a300f626ec2ef85b70b32011c190878c808f13b41808357146e12ec127876103ee12dc03a4035804a003402d878300261ea41498301039e012c3cd800109021094023878d01da12f434986a30d5e1ccc4b9822f04b22a5c4dd803b006a02942db82190dd60ed449186cd096e127a013c00d060e25341e2805b00261ea43cd8025024a051c10f8a15159e009c2be87a3064213b4237878d06ae28dc12787610ebe13043678719031a028a01cc00d00b61e0c00987a9060e1e6c2038789004a126c02687a309da00e43bc804b06020a4c03d89bb0bbe16dc2cc83c506421e3451b84bb0ec207dc03ac6b700ea2a5a03dc2930602073c23784ed0e661cfc39e87cd0dfa203c34d871901ca022406280e08073016c1d683db060e00340098225127600e2026c00d099e0f6c1838789004a0004240804702ba01343c6809f0ef20d5c1808a9701ae1aba016c00d00de253401640778b1a05fc0d740738002064c240842505060ee44c9406f802e000421384cf01b601ec1648009018e2a02036c1c103dd017e09283db0012069c0f381db0121016e008800c809b0494000806f040a005c0c98283004e0b3c0ed804c804f000405b8481004d013613781e70121009e47e806d004d011e0008481084a0ee402340138726004a023c19300bd01164c980d28073049400080cf032606640d0826f075a07b40aa4033810e0002007c217021e065a000c00f05be003400b876b009a047c000830700220cc4102879b0f0629cc3d4811d02520efa016c017009a0524214808304f6)) (q (ReplayFast.packedGroup 5 0x1e84064898102a609ea006c00510ce0014055876b0312003c3cd84c3001a0014001876b063e1e34009898100221cea009c00305be047c110800503be07c401a827a802300042128003001e1e6c23d82df023e00f400280ab057a05d40c1809f15ee149c0d880ff00e201a400880d908ca0ec41ba40118986062408586750cee1b1c407888301321f22006c7a300460044388400987ee0192001c003000f219c00240038f12000c004800500c20004002800705750026000800304420024002800f001a06a43cd8789063e1ea40fe878d002607c416d827b014e0a941b7823900aa119c1a381230f4603641d3845113060baa009c005001a0024009400d80060014007879b0f121dac013831f0019000e004800500061de40f48013824e1cea001c001004200140078003063e1e343cd8789004a157c3b087590eba1b3c3ec8667032a16540ba8597049a043410c40038012001400787a906461de40f48019022a27ec157808f0026014c001801b003a0412009c0150001002600b800900261e241108005063e1e3400f873b0f46001400784310192124c2408a950772030413d401f800213b44758a368027000401084c30012005c01387890ed607f41848013027202b40b28261003e185a009c00108f6130c2b186930d321f5c407871905021ee400085bf0b86130c0c48013060a2834414400d80020c240fe878d05720d5c35d86bf05ca1aac328819504be02b2004c001002e00ac01084c3001a00040028779023607a400787a9003204f416687e1001203240c782c1047500ae00080170042130c015800d804e01e42cb800c8057008400b87a9004e1de43c4876b0002062409084c3000a003c0c1831f003227ec0fa878d04220d5c4f884e700560bac06c8463071a0adc232402b8312130c1ab89f10d761b0435e86ab0e321d6c0ca8099108603e2013c175000900860558004802f003c3cd4011800213b437e87b4801b08d43a740058f060044002800d10be2234188801706360c5401f80c3084e0172006c001001e1e6c3c18789004e16e42af802b02f200440028027115e1eac2ea8779111a0c4400681a9001e0c6c0108315009210841b3402b823a217a013c0110f06099c3d44005801e1e6c3c180110ed6009c00288af0f5608fc08e83c502fa1ea2013c0010ed61e0c007879b00221e2445787ab002e08fc3d483210b72157c3c68357111a0c54128894d00621e8c1d383951332151a010c311025600fa008c93f0021004e204817080231e840008a8b00220b7c0078183002628143cd811f0f46096c52c84ed0f5207fc190811d155200842da8289046d0086000801702e6) (q (ReplayFast.packedGroup 4 0x600b80210ed60004004847908e61e8400987a28003000400182df023e158c006800502ea003c0c1873b0f52165c14980f702820e9c27380108013005c010801500361cec0018005001207c4526400980021e8c1d3800500060b7c08f876b007a158c110800f00ae002c0fa80230dc607841c5801d05b62bdc05e852712de002429f80190bce007a00ec003000a2604550801c8047001400186fd0206007416d8af70a4e002400c815f05f50026002800902e9007e0018389012a0bea00ec00d000a000c0ba898104f60f04170801d042a0c9c1a7806507ba006412e8388803b000c0028981001a110422281690a6e14e42fa400b8002000c16f811f0442003c02b87a3001a00143b5803d0ac605d400e86930dc607841c5801f05b62bdc05e852712de14fc2d385e700ca00640058389012a070a00fc00d000a000c0ba89810486071c0ef8229153e0a14222832701aa019400c401d80020e9c00182df023e158c1bc401b8042004c39d4019801a000c478837f0702013a009c003000a004c4c082df023e08840068175001e10941a58af701a2027413880ff00ae0b8403281b8802b000400b800d000a000c0ba82df001e060c191811f0f5205ec149859701ee050430283a709ce1e84008c16d0f4500360038001000a000c00680290c0a) (ReplayFast.packedGroup 0 0x307000e000439d800d000a000c0648127063609a412181df0315))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h60 h63 h64 h92 h94 h114 h122 h123 h124
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z935,Z2025,(R u121 Z2944 121)⟩,⟨(R u71 Z368 71),(R u71 Z1175 71),Z2253,Z3445⟩,⟨(R Z540 u67 67),Z1396,Z2435,Z3722⟩,⟨Z764,(R u94 Z1635 94),(R u101 Z2729 101),Z4019⟩⟩,⟨⟨(R u65 Z69 65),Z970,(R Z2060 u103 103),(R u94 Z3200 94)⟩,⟨Z441,Z1203,(R u101 Z2304 101),Z3524⟩,⟨Z585,(R u94 Z1530 94),Z2487,Z3787⟩,⟨Z795,(R u114 Z1758 114),(R u114 Z2784 114),(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨Z179,(R Z1020 u92 92),(R Z2166 u122 122),Z3322⟩,⟨Z478,(R u121 Z1270 121),Z2344,Z3578⟩,⟨(R Z651 u69 69),(R u94 Z1550 94),(R (R u114 Z2592 114) u122 122),Z3854⟩,⟨(R u65 Z851 65),Z1846,(R u63 Z2821 63),(R u65 Z851 65)⟩⟩,⟨⟨Z284,Z1089,(R Z2220 u123 123),Z3390⟩,⟨Z500,Z1347,Z2374,Z3651⟩,⟨(R u7 Z720 7),Z1580,Z2654,Z3886⟩,⟨Z901,(R u37 Z1907 37),Z2887,Z901⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z945,Z2029,(R u58 (R u57 Z2956 57) 58)⟩,⟨Z387,Z1184,Z2260,Z3454⟩,⟨Z567,Z1402,(R Z2459 u64 64),Z3754⟩,⟨Z771,(R Z1657 u92 92),(R u101 Z2742 101),(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨Z141,Z993,(R u121 Z2100 121),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z452,Z1219,(R u101 Z2317 101),Z3534⟩,⟨(R Z596 u92 92),(R u94 Z1535 94),(R u121 Z2525 121),Z3820⟩,⟨Z803,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u114 Z2792 114),(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨Z184,Z1025,Z2170,Z3328⟩,⟨Z482,(R u121 Z1277 121),Z2349,Z3591⟩,⟨Z659,Z1556,(R (R Z2616 u49 49) u59 59),Z3873⟩,⟨Z865,Z1854,Z2836,Z865⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1113 94),Z2224,Z3397⟩,⟨(R Z514 u3 3),(R (R Z1365 u25 25) u59 59),Z2383,Z3663⟩,⟨(R u71 Z739 71),(R Z1601 u127 127),(R u114 Z2676 114),Z3951⟩,⟨(R u114 Z905 114),(R u101 Z1932 101),Z2901,(R u114 Z905 114)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z952,(R Z2034 u39 39),(R u121 Z3149 121)⟩,⟨(R u65 Z415 65),Z1194,(R Z2270 u124 124),Z3505⟩,⟨Z571,Z1411,Z2474,Z3758⟩,⟨Z775,Z1727,Z2757,(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z155,Z997,Z2117,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z458,Z1227,Z2329,Z3564⟩,⟨Z602,(R u94 Z1539 94),(R u114 Z2574 114),Z3825⟩,⟨Z811,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u114 Z2798 114),Z811⟩⟩,⟨⟨(R Z188 u67 67),Z1060,(R (R Z2194 u41 41) u59 59),Z3335⟩,⟨Z486,Z1288,Z2362,Z3613⟩,⟨(R Z675 u30 30),(R u63 Z1563 63),Z2630,Z3878⟩,⟨Z876,Z1869,(R (R Z2857 u103 103) u127 127),Z876⟩⟩,⟨⟨Z334,Z1151,Z2230,Z3428⟩,⟨Z522,Z1384,(R u63 Z2394 63),Z3675⟩,⟨(R u71 Z746 71),Z1606,Z2683,(R (R Z3977 u60 60) u124 124)⟩,⟨(R u114 Z910 114),(R u101 Z1937 101),Z2909,(R u114 Z910 114)⟩⟩⟩,⟨⟨⟨Z61,Z961,Z2055,(R u94 Z3188 94)⟩,⟨(R u65 Z427 65),Z1198,(R Z2275 u124 124),Z3514⟩,⟨Z576,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2483,Z3762⟩,⟨Z788,(R u114 Z1752 114),Z2769,Z4110⟩⟩,⟨⟨Z159,Z1003,Z2154,Z3310⟩,⟨Z472,Z1232,Z2336,Z3572⟩,⟨Z638,(R u94 Z1544 94),(R u114 Z2586 114),Z3829⟩,⟨(R u65 Z840 65),Z1839,(R u63 Z2811 63),(R u65 Z840 65)⟩⟩,⟨⟨Z261,(R Z1073 u69 69),Z2211,Z3384⟩,⟨Z493,Z1322,Z2369,Z3617⟩,⟨(R u7 Z707 7),(R u63 Z1568 63),(R Z2645 u123 123),Z3882⟩,⟨Z892,(R u101 Z1892 101),(R Z2881 u64 64),Z892⟩⟩,⟨⟨Z360,(R u71 Z1167 71),Z2238,Z3434⟩,⟨Z529,(R (R Z1391 u92 92) u123 123),Z2412,Z3708⟩,⟨Z754,(R (R Z1630 u30 30) u64 64),Z2692,(R (R Z3996 u60 60) u124 124)⟩,⟨Z922,Z2011,(R u121 Z2940 121),Z922⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z938 u3 3),Z2026,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u71 Z369 71),Z1177,Z2254,Z3449⟩,⟨(R Z541 u67 67),Z1397,Z2440,Z3724⟩,⟨Z768,(R u94 Z1636 94),(R u101 Z2734 101),(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z70 65),Z973,(R Z2061 u103 103),(R u94 Z3204 94)⟩,⟨Z443,Z1213,(R u101 Z2310 101),Z3527⟩,⟨(R Z593 u92 92),(R u94 Z1531 94),(R u121 (R u114 Z2516 114) 121),Z3789⟩,⟨Z799,(R Z1760 u97 97),(R u114 Z2786 114),(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨Z181,(R Z1021 u92 92),(R Z2167 u122 122),Z3325⟩,⟨Z479,(R u121 Z1271 121),Z2345,Z3579⟩,⟨Z652,(R u94 Z1551 94),(R (R u114 Z2593 114) u122 122),Z3861⟩,⟨(R u65 Z853 65),Z1848,(R u63 Z2824 63),(R u65 Z853 65)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1100 u30 30),(R Z2221 u123 123),Z3393⟩,⟨Z503,Z1358,Z2379,Z3652⟩,⟨(R u7 Z723 7),Z1584,Z2657,Z3939⟩,⟨Z902,(R u37 Z1908 37),Z2888,Z902⟩⟩⟩,⟨⟨⟨Z35,Z947,Z2030,(R u121 Z3136 121)⟩,⟨(R u1 Z389 1),Z1186,Z2262,Z3455⟩,⟨Z568,Z1405,(R Z2460 u64 64),Z3755⟩,⟨Z772,Z1712,(R u101 Z2746 101),Z4053⟩⟩,⟨⟨Z152,Z994,(R u121 Z2102 121),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z453,Z1220,(R u101 Z2320 101),Z3543⟩,⟨(R Z597 u92 92),(R u94 Z1536 94),(R u121 Z2529 121),Z3821⟩,⟨Z804,Z1799,Z2793,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z185,Z1028,Z2177,Z3330⟩,⟨Z483,(R u121 Z1279 121),Z2356,Z3593⟩,⟨Z670,(R u63 Z1557 63),(R (R Z2618 u49 49) u59 59),Z3874⟩,⟨Z866,Z1865,Z2839,Z866⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1117 94),Z2225,Z3424⟩,⟨(R Z515 u3 3),(R (R Z1367 u25 25) u59 59),(R u63 Z2385 63),Z3665⟩,⟨(R u71 Z740 71),(R Z1602 u127 127),(R u114 Z2677 114),(R (R Z3957 u60 60) u124 124)⟩,⟨(R u114 Z906 114),(R u101 Z1933 101),Z2906,(R u114 Z906 114)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z954,Z2049,(R u121 Z3150 121)⟩,⟨(R u65 Z421 65),Z1195,(R Z2272 u124 124),Z3508⟩,⟨Z572,(R Z1418 u60 60),Z2476,Z3759⟩,⟨Z776,Z1730,Z2762,Z4077⟩⟩,⟨⟨Z156,Z999,(R Z2139 u41 41),Z3304⟩,⟨Z467,Z1228,Z2330,Z3568⟩,⟨Z605,(R u94 Z1541 94),(R u114 Z2577 114),Z3826⟩,⟨(R u1 Z814 1),Z1818,Z2803,(R u1 Z814 1)⟩⟩,⟨⟨(R Z189 u67 67),Z1067,(R Z2195 u59 59),Z3339⟩,⟨Z487,(R (R Z1309 u25 25) u30 30),Z2366,Z3614⟩,⟨(R Z678 u30 30),Z1564,(R Z2641 u123 123),Z3879⟩,⟨Z878,Z1870,(R (R Z2858 u103 103) u127 127),Z878⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1161 71),Z2232,Z3430⟩,⟨Z523,(R Z1388 u92 92),(R u63 Z2401 63),Z3689⟩,⟨(R u71 Z748 71),(R Z1627 u30 30),(R u114 Z2685 114),Z3982⟩,⟨Z911,(R u101 Z1938 101),Z2910,Z911⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z964 u67 67),Z2056,(R u94 Z3193 94)⟩,⟨(R u65 Z428 65),Z1199,Z2276,Z3515⟩,⟨Z577,(R u94 Z1475 94),Z2484,Z3763⟩,⟨Z790,Z1753,Z2773,(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨Z160,Z1012,Z2158,(R (R Z3313 u124 124) u127 127)⟩,⟨Z473,Z1234,Z2340,Z3574⟩,⟨Z644,(R u94 Z1545 94),(R (R u114 Z2588 114) u122 122),Z3830⟩,⟨(R u65 Z843 65),Z1840,Z2813,(R u65 Z843 65)⟩⟩,⟨⟨Z262,(R Z1074 u69 69),Z2214,Z3385⟩,⟨Z496,(R u94 Z1331 94),Z2371,Z3618⟩,⟨(R u7 Z713 7),(R u63 Z1569 63),(R Z2646 u123 123),Z3883⟩,⟨(R u114 Z894 114),(R u101 Z1901 101),(R Z2883 u64 64),(R u114 Z894 114)⟩⟩,⟨⟨(R u71 Z365 71),(R u71 Z1169 71),Z2241,Z3437⟩,⟨Z531,(R (R Z1392 u92 92) u123 123),Z2415,Z3710⟩,⟨Z758,(R Z1631 u64 64),(R Z2698 u124 124),Z4001⟩,⟨Z924,Z2022,(R u121 Z2941 121),Z924⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z940 u3 3),Z2027,(R u58 (R u57 Z2952 57) 58)⟩,⟨(R u71 Z370 71),Z1182,Z2256,Z3451⟩,⟨(R Z545 u67 67),Z1399,(R Z2456 u64 64),Z3739⟩,⟨Z769,Z1641,(R u101 Z2736 101),Z4035⟩⟩,⟨⟨(R u65 Z71 65),Z991,(R u121 Z2093 121),(R Z3205 u122 122)⟩,⟨Z446,Z1215,(R u101 Z2313 101),Z3528⟩,⟨Z594,(R u94 Z1532 94),(R u121 (R u114 Z2519 114) 121),Z3791⟩,⟨Z801,Z1765,(R u114 Z2790 114),(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨Z182,(R Z1022 u92 92),(R Z2168 u122 122),Z3326⟩,⟨Z480,(R u121 Z1274 121),Z2347,Z3586⟩,⟨Z653,Z1553,Z2594,Z3866⟩,⟨Z859,Z1849,(R Z2829 u39 39),Z859⟩⟩,⟨⟨(R Z298 u69 69),(R Z1102 u30 30),(R Z2222 u123 123),Z3394⟩,⟨Z509,(R (R Z1363 u25 25) u59 59),Z2380,Z3654⟩,⟨(R u7 Z725 7),Z1585,Z2666,Z3940⟩,⟨(R u114 Z903 114),(R u37 Z1912 37),Z2889,(R u114 Z903 114)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z948,Z2031,(R u121 Z3137 121)⟩,⟨(R u1 Z392 1),Z1191,Z2264,Z3500⟩,⟨Z569,Z1406,(R Z2461 u64 64),Z3756⟩,⟨Z773,Z1723,Z2748,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨Z153,Z995,(R u121 Z2106 121),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z454,Z1225,(R u101 Z2322 101),Z3545⟩,⟨(R Z598 u92 92),(R u94 Z1537 94),(R u121 Z2532 121),Z3823⟩,⟨Z806,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u114 Z2796 114),Z806⟩⟩,⟨⟨Z186,Z1032,(R (R Z2191 u41 41) u59 59),Z3331⟩,⟨Z484,(R u121 Z1280 121),Z2358,Z3595⟩,⟨(R Z673 u30 30),(R u63 Z1560 63),(R Z2619 u59 59),Z3875⟩,⟨Z869,Z1867,(R (R Z2853 u103 103) u127 127),Z869⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1135 7),Z2227,Z3425⟩,⟨(R Z519 u3 3),Z1378,(R u63 Z2388 63),Z3668⟩,⟨(R u71 Z742 71),(R Z1603 u127 127),Z2679,Z3958⟩,⟨(R u114 Z908 114),(R u101 Z1934 101),Z2907,(R u114 Z908 114)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z956,Z2051,Z3158⟩,⟨(R u65 Z422 65),Z1196,(R Z2273 u124 124),Z3510⟩,⟨Z573,Z1447,Z2479,Z3760⟩,⟨Z777,Z1749,Z2767,Z4105⟩⟩,⟨⟨Z157,Z1000,Z2145,Z3305⟩,⟨Z469,Z1229,Z2332,Z3569⟩,⟨Z609,(R u94 Z1542 94),(R u114 Z2580 114),Z3827⟩,⟨(R u1 Z817 1),Z1825,Z2806,(R u1 Z817 1)⟩⟩,⟨⟨(R Z190 u67 67),(R Z1070 u69 69),(R (R Z2196 u41 41) u59 59),Z3341⟩,⟨Z488,(R u94 Z1319 94),Z2367,Z3615⟩,⟨(R u94 Z694 94),Z1565,(R Z2642 u123 123),Z3880⟩,⟨Z881,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2859,Z881⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z1163 71),Z2234,Z3432⟩,⟨Z525,(R (R Z1389 u92 92) u123 123),(R Z2404 u39 39),Z3690⟩,⟨(R u71 Z749 71),(R (R Z1628 u30 30) u64 64),(R u114 Z2686 114),Z3984⟩,⟨Z917,(R u101 Z1939 101),Z2911,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z966 u67 67),Z2057,(R u94 Z3194 94)⟩,⟨Z436,Z1200,(R u37 Z2291 37),Z3519⟩,⟨Z579,Z1499,Z2485,Z3764⟩,⟨Z791,(R u114 Z1754 114),(R u114 Z2780 114),Z4132⟩⟩,⟨⟨Z161,(R Z1017 u92 92),Z2161,Z3319⟩,⟨Z476,(R u121 Z1265 121),Z2342,Z3575⟩,⟨(R Z647 u69 69),(R u94 Z1546 94),(R (R u114 Z2589 114) u122 122),Z3831⟩,⟨(R u65 Z845 65),Z1842,(R u63 Z2815 63),(R u65 Z845 65)⟩⟩,⟨⟨Z264,Z1076,(R Z2217 u123 123),Z3386⟩,⟨Z497,(R (R Z1338 u92 92) u122 122),Z2372,Z3619⟩,⟨(R u7 Z714 7),(R u63 Z1571 63),Z2647,Z3884⟩,⟨(R u114 Z897 114),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2884 u64 64),(R u114 Z897 114)⟩⟩,⟨⟨(R u71 Z366 71),(R u71 Z1172 71),Z2250,Z3439⟩,⟨Z535,(R Z1393 u123 123),(R (R Z2432 u103 103) u127 127),Z3716⟩,⟨Z761,(R (R Z1632 u30 30) u64 64),Z2700,(R (R Z4014 u60 60) u124 124)⟩,⟨Z926,Z2023,(R u121 Z2942 121),Z926⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z943 u3 3),Z2028,(R u58 (R u57 Z2953 57) 58)⟩,⟨Z386,Z1183,Z2258,Z3452⟩,⟨Z546,Z1400,(R Z2458 u64 64),Z3752⟩,⟨Z770,(R u94 Z1648 94),(R u101 Z2740 101),Z4038⟩⟩,⟨⟨Z87,Z992,(R u121 Z2096 121),(R u63 Z3231 63)⟩,⟨Z451,Z1217,(R u101 Z2316 101),Z3531⟩,⟨(R Z595 u92 92),(R u94 Z1533 94),(R u121 (R u114 Z2523 114) 121),Z3792⟩,⟨Z802,Z1773,(R u114 Z2791 114),(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨Z183,Z1023,(R Z2169 u122 122),Z3327⟩,⟨Z481,(R u121 Z1276 121),Z2348,Z3589⟩,⟨Z657,Z1554,(R (R Z2615 u49 49) u59 59),Z3868⟩,⟨Z864,Z1852,Z2833,Z864⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u94 Z1111 94),Z2223,Z3395⟩,⟨Z512,(R (R Z1364 u25 25) u59 59),Z2382,Z3656⟩,⟨(R u71 Z736 71),Z1590,(R u114 Z2674 114),Z3948⟩,⟨Z904,Z1931,Z2898,Z904⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z950,(R Z2033 u39 39),(R u121 Z3138 121)⟩,⟨(R u1 Z398 1),Z1193,Z2267,Z3501⟩,⟨Z570,Z1408,Z2473,Z3757⟩,⟨Z774,Z1725,Z2753,Z4070⟩⟩,⟨⟨Z154,Z996,(R u121 Z2109 121),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z457,Z1226,Z2325,Z3563⟩,⟨Z599,(R u94 Z1538 94),(R u114 Z2568 114),Z3824⟩,⟨Z808,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u114 Z2797 114),Z808⟩⟩,⟨⟨Z187,(R Z1046 u5 5),(R (R Z2193 u41 41) u59 59),Z3333⟩,⟨Z485,Z1282,Z2361,Z3596⟩,⟨Z674,(R u63 Z1562 63),(R (R Z2620 u49 49) u59 59),Z3877⟩,⟨Z875,Z1868,(R (R Z2856 u103 103) u127 127),Z875⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1145 7),Z2228,Z3427⟩,⟨Z520,Z1381,(R u63 Z2392 63),Z3670⟩,⟨(R u71 Z745 71),(R Z1605 u127 127),Z2680,Z3973⟩,⟨(R u114 Z909 114),(R u101 Z1936 101),Z2908,(R u114 Z909 114)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z958,Z2054,(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨(R u65 Z424 65),Z1197,(R Z2274 u124 124),Z3512⟩,⟨Z574,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2482,Z3761⟩,⟨Z778,(R u114 Z1750 114),Z2768,Z4106⟩⟩,⟨⟨Z158,Z1002,Z2148,Z3306⟩,⟨Z470,Z1230,Z2333,Z3570⟩,⟨(R Z621 u5 5),(R u94 Z1543 94),(R u114 Z2583 114),Z3828⟩,⟨(R u1 Z823 1),Z1831,(R u63 Z2808 63),(R u1 Z823 1)⟩⟩,⟨⟨(R Z191 u67 67),(R Z1072 u69 69),Z2205,Z3382⟩,⟨Z491,(R u94 Z1320 94),Z2368,Z3616⟩,⟨Z700,(R u63 Z1566 63),(R Z2644 u123 123),Z3881⟩,⟨Z891,(R u101 Z1891 101),(R Z2880 u64 64),Z891⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1165 71),Z2236,Z3433⟩,⟨Z526,(R (R Z1390 u92 92) u123 123),Z2409,Z3696⟩,⟨(R u71 Z751 71),(R (R Z1629 u30 30) u64 64),(R u114 Z2689 114),Z3987⟩,⟨Z919,(R u101 Z1941 101),(R u121 Z2939 121),Z919⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z969 u67 67),(R Z2059 u103 103),(R u94 Z3199 94)⟩,⟨Z440,Z1201,(R (R Z2299 u41 41) u61 61),Z3521⟩,⟨Z581,(R u94 Z1527 94),Z2486,Z3784⟩,⟨Z794,(R u114 Z1755 114),Z2781,Z4133⟩⟩,⟨⟨Z178,(R Z1018 u92 92),(R Z2164 u122 122),Z3321⟩,⟨Z477,(R u121 Z1268 121),Z2343,Z3577⟩,⟨(R Z649 u69 69),(R u94 Z1547 94),(R (R u114 Z2591 114) u122 122),Z3832⟩,⟨(R u65 Z849 65),Z1843,(R u63 Z2817 63),(R u65 Z849 65)⟩⟩,⟨⟨Z267,Z1077,(R Z2219 u123 123),Z3388⟩,⟨Z499,Z1341,Z2373,Z3620⟩,⟨(R u7 Z716 7),(R u63 Z1572 63),Z2653,Z3885⟩,⟨(R u114 Z899 114),(R u37 Z1906 37),(R Z2885 u64 64),(R u114 Z899 114)⟩⟩,⟨⟨(R u71 Z367 71),(R u71 Z1174 71),Z2251,Z3443⟩,⟨Z538,Z1395,(R (R Z2434 u103 103) u127 127),Z3719⟩,⟨Z762,(R u94 Z1634 94),(R u37 Z2716 37),Z4017⟩,⟨Z932,Z2024,(R u121 Z2943 121),Z932⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
