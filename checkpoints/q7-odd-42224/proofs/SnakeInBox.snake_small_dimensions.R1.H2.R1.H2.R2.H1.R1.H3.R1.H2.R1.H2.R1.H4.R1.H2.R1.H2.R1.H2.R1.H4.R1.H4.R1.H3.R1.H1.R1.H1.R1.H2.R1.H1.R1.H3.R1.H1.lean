import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s829714 : Store4 := (node (node (node (node (node (lf 155653) (lf 32438613270563) (lf 14967070935) (lf 3391845)) (node (lf 1543675923) (lf 31339638464533) (lf 15906726117) (lf 1543675923)) (node (lf 87971199107220) (lf 516145) (lf 2056429) (lf 87971199107220)) (node (lf 24741763391493) (lf 1712329) (lf 3391789) (lf 24741763391493))) (node (node (lf 13221601413) (lf 11068532859376786243596) (lf 6913024035) (lf 3482023)) (node (lf 46732801122309) (lf 93696104730989123407855654) (lf 16040943791) (lf 46732801122309)) (node (lf 51129237020685) (lf 112713432342661) (lf 3252619) (lf 51129237020685)) (node (lf 125905424130181) (lf 1744981) (lf 3506487) (lf 125905424130181))) (node (node (lf 9740205143287027277828) (lf 16040583343) (lf 125909249589412) (lf 98966247473176)) (node (lf 30238247673875) (lf 3825639465) (lf 811091) (lf 30238247673875)) (node (lf 14966841503) (lf 1646665) (lf 3227913) (lf 14966841503)) (node (lf 10846928735012546469922) (lf 1108007568553951430) (lf 3227975) (lf 10846928735012546469922))) (node (node (lf 253969) (lf 3691421747) (lf 57731273498697) (lf 1638472)) (node (lf 118209782145171) (lf 1482909) (lf 974935) (lf 118209782145171)) (node (lf 725166411895472272) (lf 15705260236) (lf 3391773) (lf 725166411895472272)) (node (lf 89464347790445215167578120) (lf 1810525) (lf 3359063) (lf 89464347790445215167578120)))) (node (node (node (lf 1335443) (lf 96218878664867) (lf 14967087313) (lf 3539301)) (node (lf 12013707411) (lf 11363446580124630417428) (lf 1941709) (lf 12013707411)) (node (lf 1269787) (lf 1441185969377509408) (lf 1007727) (lf 1269787)) (node (lf 55528894341157) (lf 5839167571) (lf 3359023) (lf 55528894341157))) (node (node (lf 1122313) (lf 1433647) (lf 15369789603) (lf 3473779)) (node (lf 117108525670547) (lf 855784546461073558) (lf 15973843152) (lf 117108525670547)) (node (lf 10478164982626875768844) (lf 125908377247941) (lf 3350935) (lf 10478164982626875768844)) (node (lf 8412490009117514285188) (lf 12544200348022960848916) (lf 3391803) (lf 8412490009117514285188))) (node (node (lf 92919001391241) (lf 3288703017) (lf 61029808136231) (lf 98967321215016)) (node (lf 47832447000599) (lf 11511025036863824265240) (lf 2056439) (lf 47832447000599)) (node (lf 2214846493) (lf 99135754527527676485877828) (lf 3260687) (lf 2214846493)) (node (lf 100616656707747) (lf 1108007568553853078) (lf 3162443) (lf 100616656707747))) (node (node (lf 1433745) (lf 3959873587) (lf 1925227) (lf 1884262)) (node (lf 31337759301641) (lf 4228341815) (lf 7986667575) (lf 31337759301641)) (node (lf 6644129827) (lf 7315628109) (lf 3178785) (lf 6644129827)) (node (lf 97318121824421) (lf 14832853205) (lf 3342681) (lf 97318121824421)))) (node (node (node (lf 1409359877) (lf 1417261) (lf 122060556337312) (lf 3391851)) (node (lf 46731190509587) (lf 12148170901) (lf 15906676909) (lf 46731190509587)) (node (lf 10404368998033204142098) (lf 46734143692805) (lf 909375) (lf 10404368998033204142098)) (node (lf 99517145063587) (lf 5839151123) (lf 3424565) (lf 99517145063587))) (node (node (lf 22541666164741) (lf 91277957943850287122169894) (lf 1876069) (lf 3187075)) (node (lf 117108257235077) (lf 1107989974220062870) (lf 15973613744) (lf 117108257235077)) (node (lf 2214846487) (lf 1026937276964839556) (lf 3449251) (lf 2214846487)) (node (lf 30239321546787) (lf 117112082825364) (lf 3522875) (lf 30239321546787))) (node (node (lf 756688309946753156) (lf 11215841098488869093392) (lf 127008828350631) (lf 116559775957036)) (node (lf 10256777031044749778962) (lf 11585104751532957909034) (lf 2056419) (lf 10256777031044749778962)) (node (lf 2214797329) (lf 936859236700815496) (lf 3227927) (lf 2214797329)) (node (lf 127005875314855) (lf 48933972287513) (lf 3293515) (lf 127005875314855))) (node (node (lf 2214731785) (lf 12148170915) (lf 16040943843) (lf 2214731785)) (node (lf 84628054252196339615170568) (lf 516127) (lf 2056315) (lf 84628054252196339615170568)) (node (lf 11476983971) (lf 15906480325) (lf 3260711) (lf 11476983971)) (node (lf 792726454291169416) (lf 1810645) (lf 3211615) (lf 792726454291169416)))) (node (node (node (lf 10000343173) (lf 26941055082509) (lf 6913040483) (lf 3211631)) (node (lf 46730922074117) (lf 31339772698647) (lf 7449960495) (lf 46730922074117)) (node (lf 1286173) (lf 55531042021381) (lf 3187075) (lf 1286173)) (node (lf 99517413531813) (lf 14698602707) (lf 3359031) (lf 99517413531813))) (node (node (lf 40133852274697) (lf 16040468655) (lf 13134568224772871192612) (lf 3383707)) (node (lf 6641530511650192507012) (lf 31339772813337) (lf 974899) (lf 6641530511650192507012)) (node (lf 12819112095) (lf 127008023060679) (lf 3547567) (lf 12819112095)) (node (lf 56628540153895) (lf 52232775720983) (lf 3440961) (lf 56628540153895))) (node (node (lf 24740957888517) (lf 11879686313) (lf 1071983720075411622) (lf 125356405981236)) (node (lf 118207768879251) (lf 1532085) (lf 1728691) (lf 118207768879251)) (node (lf 10805829785) (lf 114362699776136) (lf 3424537) (lf 10805829785)) (node (lf 1035923583082487970) (lf 6241869851) (lf 3424597) (lf 1035923583082487970))) (node (node (lf 11879456905) (lf 12282388627) (lf 59930565189677) (lf 11879456905)) (node (lf 84122774184073) (lf 105015844192430) (lf 8255135803) (lf 84122774184073)) (node (lf 24741763391523) (lf 1712209) (lf 3457321) (lf 24741763391523)) (node (lf 96768366002312) (lf 1826911) (lf 3514795) (lf 96768366002312))))) (node (node (node (node (lf 286725) (lf 58827831877675) (lf 14967070879) (lf 3424613)) (node (lf 1812111379) (lf 11363446580124630417428) (lf 1941733) (lf 1812111379)) (node (lf 84122707067016) (lf 516129) (lf 2056413) (lf 84122707067016)) (node (lf 55528357437477) (lf 14027399313) (lf 3440941) (lf 55528357437477))) (node (node (lf 11074183301) (lf 11879686309) (lf 13060772241828668530722) (lf 3359091)) (node (lf 86321931657363) (lf 93696104730989123407855638) (lf 16040911023) (lf 86321931657363)) (node (lf 10477894764999764770828) (lf 125908377215173) (lf 3260675) (lf 10477894764999764770828)) (node (lf 125906229502117) (lf 12544200349672429731908) (lf 3178809) (lf 125906229502117))) (node (node (lf 9740205152083120300036) (lf 8781505959783715651750) (lf 1062975421309026468) (lf 1245208)) (node (lf 47830433718291) (lf 3825639449) (lf 811059) (lf 47830433718291)) (node (lf 8191210140627843104918) (lf 48933166964745) (lf 3162383) (lf 8191210140627843104918)) (node (lf 10847144907794660253730) (lf 999917328870719638) (lf 3375433) (lf 10847144907794660253730))) (node (node (lf 385041) (lf 3959857203) (lf 57731273498665) (lf 1736788)) (node (lf 118209782210711) (lf 1417373) (lf 974903) (lf 118209782210711)) (node (lf 1335331) (lf 1679437) (lf 3440925) (lf 1335331)) (node (lf 89464347826474012186542088) (lf 51133398294557) (lf 3408215) (lf 89464347826474012186542088)))) (node (node (node (lf 10872832132) (lf 129204361715875) (lf 14966988961) (lf 3359079)) (node (lf 14161191059) (lf 1387137825643986964) (lf 1941677) (lf 14161191059)) (node (lf 32437673631771) (lf 1613893) (lf 1007711) (lf 32437673631771)) (node (lf 55528357404677) (lf 6107603027) (lf 3178801) (lf 55528357404677))) (node (node (lf 13745036271621) (lf 3288719403) (lf 15772475619) (lf 3506547)) (node (lf 117110136283283) (lf 1107989974220161190) (lf 15973843120) (lf 117110136283283)) (node (lf 10805813397) (lf 125908377182341) (lf 3391749) (lf 10805813397)) (node (lf 8412526040113556504708) (lf 12544200349672429617172) (lf 3440955) (lf 8412526040113556504708))) (node (node (lf 110511187435657) (lf 26941055115281) (lf 108203214782563847118798918) (lf 116559507521576)) (node (lf 47832446984211) (lf 1531963) (lf 2023651) (lf 47832446984211)) (node (lf 2214846489) (lf 99135754491495030974873608) (lf 3293455) (lf 2214846489)) (node (lf 127004935774371) (lf 48934106603593) (lf 3195211) (lf 127004935774371))) (node (node (lf 1433759) (lf 3959840803) (lf 7315742763) (lf 1433759)) (node (lf 84626873552489231146975240) (lf 516155) (lf 16577781975) (lf 84626873552489231146975240)) (node (lf 87650737709102135901454371) (lf 14027432133) (lf 3359011) (lf 87650737709102135901454371)) (node (lf 92919941079177) (lf 1810651) (lf 3359067) (lf 92919941079177)))) (node (node (node (lf 2483101701) (lf 26941055131661) (lf 14899871904) (lf 3441003)) (node (lf 46732801122323) (lf 12148056213) (lf 130307497500845) (lf 46732801122323)) (node (lf 10404369013426501148690) (lf 55530236715013) (lf 778303) (lf 10404369013426501148690)) (node (lf 125905424130211) (lf 14430150867) (lf 3473717) (lf 125905424130211))) (node (node (lf 40133852209157) (lf 11879702699) (lf 13134568226422340206660) (lf 3219847)) (node (lf 117110136316053) (lf 9076653868811560468630) (lf 15839396016) (lf 117110136316053)) (node (lf 2080595991) (lf 1630279) (lf 3482023) (lf 2080595991)) (node (lf 56627600613411) (lf 990909030104334484) (lf 3350935) (lf 56627600613411))) (node (node (lf 900803498022609028) (lf 97318524526761) (lf 131407143297191) (lf 125355869110316)) (node (lf 10256777044239291965458) (lf 11585104751532957909018) (lf 2056403) (lf 10256777044239291965458)) (node (lf 10625473221738958618640) (lf 936859236700815496) (lf 3277079) (lf 10625473221738958618640)) (node (lf 100617059360931) (lf 1549287205854838808) (lf 3342667) (lf 100617059360931))) (node (node (lf 3288473609) (lf 12148170899) (lf 16040943787) (lf 3288473609)) (node (lf 84628054252200188107210760) (lf 34638576148527) (lf 1007723) (lf 84628054252200188107210760)) (node (lf 15235080355) (lf 13758931085) (lf 3309863) (lf 15235080355)) (node (lf 96768366002340) (lf 1810637) (lf 3277151) (lf 96768366002340)))) (node (node (node (lf 11074084997) (lf 59926403915789) (lf 7181475939) (lf 3285391)) (node (lf 46732801155093) (lf 30239992635415) (lf 7449927727) (lf 46732801155093)) (node (lf 18143888236565) (lf 11953940561512800755716) (lf 3195139) (lf 18143888236565)) (node (lf 125905692598437) (lf 14430134419) (lf 3408183) (lf 125905692598437))) (node (node (lf 40134926016521) (lf 12819226795) (lf 13134568226422339960868) (lf 3408255)) (node (lf 7822122132367603810436) (lf 3825655849) (lf 1007715) (lf 7822122132367603810436)) (node (lf 14966595743) (lf 14362935495) (lf 3383707) (lf 14966595743)) (node (lf 30239724199971) (lf 103367511432038939215151174) (lf 3522881) (lf 30239724199971))) (node (node (lf 42334217805837) (lf 11879686289) (lf 1108012517094375590) (lf 1474612)) (node (lf 100615985504407) (lf 1532077) (lf 1126035161941164210) (lf 100615985504407)) (node (lf 10805813401) (lf 876635) (lf 3490073) (lf 10805813401)) (node (lf 1384489) (lf 104576584825608357357961242) (lf 3473749) (lf 1384489))) (node (node (lf 11879587985) (lf 1482805) (lf 59930162339885) (lf 11879587985)) (node (lf 88520954912905) (lf 105015844192414) (lf 2056427) (lf 88520954912905)) (node (lf 55528357404707) (lf 14027432137) (lf 3522857) (lf 55528357404707)) (node (lf 96768365985928) (lf 6376087639) (lf 3195235) (lf 96768365985928))))) (node (node (node (node (lf 141839281831940) (lf 10994736874783114616866) (lf 14967038111) (lf 3457381)) (node (lf 1812127763) (lf 1387139475112869924) (lf 15906676941) (lf 1812127763)) (node (lf 87971199107208) (lf 466993) (lf 1941725) (lf 87971199107208)) (node (lf 55528894308389) (lf 1712273) (lf 3457325) (lf 55528894308389))) (node (node (lf 13221666949) (lf 11611185293) (lf 15504023779) (lf 3391859)) (node (lf 99516071190675) (lf 93696104703966975552176150) (lf 131407344877742) (lf 99516071190675)) (node (lf 10478164982626875818004) (lf 117111478853765) (lf 3285391) (lf 10478164982626875818004)) (node (lf 125906229436549) (lf 12544200349672429731860) (lf 3277113) (lf 125906229436549))) (node (node (lf 92919001325701) (lf 1450033) (lf 1892455) (lf 1277980)) (node (lf 30238650343447) (lf 31339638497305) (lf 679987) (lf 30238650343447)) (node (lf 1318945) (lf 48933166948361) (lf 3211535) (lf 1318945)) (node (lf 10847144912193109418018) (lf 1108007568553951382) (lf 3457353) (lf 10847144912193109418018))) (node (node (lf 148437157003280) (lf 3557187619) (lf 57731273269289) (lf 1753174)) (node (lf 963857191877664914) (lf 102266662387868) (lf 7986798679) (lf 963857191877664914)) (node (lf 2886000675) (lf 7315529805) (lf 3490077) (lf 2886000675)) (node (lf 89464347826477860678582280) (lf 51132995575837) (lf 3490135) (lf 89464347826477860678582280)))) (node (node (node (lf 1089541) (lf 1053944579064430763) (lf 14899970256) (lf 3408231)) (node (lf 7748434236364146507923) (lf 1387139475112755220) (lf 15906480301) (lf 7748434236364146507923)) (node (lf 32437539397651) (lf 46734412161093) (lf 1007679) (lf 32437539397651)) (node (lf 55528894275589) (lf 5704933395) (lf 3375413) (lf 55528894275589))) (node (node (lf 22541129293829) (lf 7449485359) (lf 15504007331) (lf 3252619)) (node (lf 117108525703317) (lf 1107989974220161174) (lf 130857723101360) (lf 117108525703317)) (node (lf 8117288054694580748428) (lf 954875284611965060) (lf 3416479) (lf 8117288054694580748428)) (node (lf 8412526040113757855876) (lf 120960574963908) (lf 3473723) (lf 8412526040113757855876))) (node (node (lf 110512261177481) (lf 3288702993) (lf 108203214782563847118798886) (lf 1376296)) (node (lf 47832447049751) (lf 34638576050203) (lf 2023635) (lf 47832447049751)) (node (lf 2214830105) (lf 99135754527523827993837576) (lf 3326223) (lf 2214830105)) (node (lf 100617059377319) (lf 48934106603545) (lf 3244363) (lf 100617059377319))) (node (node (lf 11678236816) (lf 3959840787) (lf 7181459499) (lf 11678236816)) (node (lf 84628054144109948558278664) (lf 516151) (lf 16577781943) (lf 84628054144109948558278664)) (node (lf 11208532131) (lf 15906513101) (lf 3211559) (lf 11208532131)) (node (lf 97318121824393) (lf 14832853205) (lf 3490139) (lf 97318121824393)))) (node (node (node (lf 4630585349) (lf 59926672416811) (lf 14765654176) (lf 3178861)) (node (lf 29139004497941) (lf 99517749035156) (lf 1957999) (lf 29139004497941)) (node (lf 981886983952629915) (lf 55531042086981) (lf 14093861976347205419070) (lf 981886983952629915)) (node (lf 125905692565667) (lf 14698586323) (lf 3506485) (lf 125905692565667))) (node (node (lf 40134925950981) (lf 11879702695) (lf 13134568226422340206628) (lf 3416479)) (node (lf 117108525670533) (lf 3825655861) (lf 974947) (lf 117108525670533)) (node (lf 6375596055) (lf 56630687899719) (lf 3514795) (lf 6375596055)) (node (lf 30239724216359) (lf 120960574849172) (lf 3375425) (lf 30239724216359))) (node (node (lf 900812294115631236) (lf 11879702701) (lf 1108016365720846534) (lf 1409068)) (node (lf 87421443301523) (lf 12819325099) (lf 1859795) (lf 87421443301523)) (node (lf 88521357631641) (lf 110514207752328) (lf 3375385) (lf 88521357631641)) (node (lf 127005875298467) (lf 1794139) (lf 3375445) (lf 127005875298467))) (node (node (lf 5435957257) (lf 12550856883) (lf 9224444023324234498218) (lf 5435957257)) (node (lf 84628054252200188107194376) (lf 4228341815) (lf 1007707) (lf 84628054252200188107194376)) (node (lf 8338730055520019054755) (lf 14832738445) (lf 3326247) (lf 8338730055520019054755)) (node (lf 792726454291169416) (lf 1810589) (lf 3318163) (lf 792726454291169416)))) (node (node (node (lf 13221568645) (lf 11068262641749675245580) (lf 6778806307) (lf 3309935)) (node (lf 46731190509573) (lf 34638307581975) (lf 1648378493627318318) (lf 46731190509573)) (node (lf 18143888236557) (lf 117111747322053) (lf 3219847) (lf 18143888236557)) (node (lf 99517145063557) (lf 14698569875) (lf 3424567) (lf 99517145063557))) (node (node (lf 40134926082057) (lf 12819226791) (lf 129757741859012) (lf 3539327)) (node (lf 7822230220957683957892) (lf 3825655833) (lf 1007699) (lf 7822230220957683957892)) (node (lf 12819095707) (lf 15436677319) (lf 3178761) (lf 12819095707)) (node (lf 56628540137507) (lf 103367511432038939215151126) (lf 3547567) (lf 56628540137507))) (node (node (lf 95117487743109) (lf 11879653521) (lf 1108016365720617126) (lf 1490998)) (node (lf 118208171548823) (lf 1532061) (lf 2023543) (lf 118208171548823)) (node (lf 10805813393) (lf 181426532859980) (lf 3195163) (lf 10805813393)) (node (lf 89462576903014139050622984) (lf 14832853147) (lf 3490133) (lf 89462576903014139050622984))) (node (node (lf 7674638256168252833928) (lf 31339638579237) (lf 1639370194860736556) (lf 7674638256168252833928)) (node (lf 720660063086346376) (lf 105015844126878) (lf 2056411) (lf 720660063086346376)) (node (lf 55528894275619) (lf 1712333) (lf 3162411) (lf 55528894275619)) (node (lf 1400875) (lf 6376054815) (lf 3228003) (lf 1400875))))) (node (node (node (node (lf 1335429) (lf 10994736881380318601250) (lf 122610177982622) (lf 3506533)) (node (lf 10134659219) (lf 1387139475112869908) (lf 15906676909) (lf 10134659219)) (node (lf 87971199090824) (lf 401441) (lf 16779149532) (lf 87971199090824)) (node (lf 55528088969221) (lf 1728595) (lf 3522861) (lf 55528088969221))) (node (node (lf 13221798021) (lf 8707655931444491223180) (lf 15772459235) (lf 3424627)) (node (lf 117108257235091) (lf 93696104730988573316399126) (lf 16040960209) (lf 117108257235091)) (node (lf 10478164980977407000588) (lf 125907571875973) (lf 3326211) (lf 10478164980977407000588)) (node (lf 8412526040113757855906) (lf 12544182333624451366932) (lf 3359035) (lf 8412526040113757855906))) (node (node (lf 110512261111941) (lf 3288719405) (lf 61029808365607) (lf 94569274638376)) (node (lf 47830836387863) (lf 3825541145) (lf 13651140118577370775602) (lf 47830836387863)) (node (lf 18144022470681) (lf 57729259970569) (lf 3244303) (lf 18144022470681)) (node (lf 96218610196643) (lf 1108003719927611542) (lf 3490121) (lf 96218610196643))) (node (node (lf 1302673) (lf 3557187603) (lf 57731139051561) (lf 1867876)) (node (lf 1253401) (lf 1564735) (lf 7986798647) (lf 1253401)) (node (lf 6644097059) (lf 6241755205) (lf 3522845) (lf 6644097059)) (node (lf 89464347826477860678565896) (lf 1567303803656044572) (lf 3227993) (lf 89464347826477860678565896)))) (node (node (node (lf 872488965) (lf 1053944578930204834) (lf 14899970208) (lf 3457383)) (node (lf 1220629) (lf 12148170917) (lf 15906676941) (lf 1220629)) (node (lf 50031738724379) (lf 55531042054213) (lf 909407) (lf 50031738724379)) (node (lf 95119098552483) (lf 6107619411) (lf 3391797) (lf 95119098552483))) (node (node (lf 40133315338245) (lf 7449468967) (lf 1053968771944571042) (lf 3449251)) (node (lf 99516071190661) (lf 1107986125593821334) (lf 130857723101360) (lf 99516071190661)) (node (lf 1302559) (lf 1026932878649892996) (lf 3424517) (lf 1302559)) (node (lf 1368103) (lf 120960574963860) (lf 3506491) (lf 1368103))) (node (node (lf 110512261243017) (lf 3288670225) (lf 108203214755541699262988326) (lf 98967589650476)) (node (lf 10256632915856673923090) (lf 67623924883483) (lf 2023603) (lf 10256632915856673923090)) (node (lf 2214830097) (lf 114362699792580) (lf 3211543) (lf 2214830097)) (node (lf 127005338443943) (lf 48934106505241) (lf 3260747) (lf 127005338443943))) (node (node (lf 1187857) (lf 12282405043) (lf 109412288176133265261609002) (lf 1187857)) (node (lf 84628054252200188107210772) (lf 516143) (lf 16577650871) (lf 84628054252200188107210772)) (node (lf 12013838499) (lf 14832738501) (lf 3227943) (lf 12013838499)) (node (lf 97318121808009) (lf 14832804045) (lf 3277149) (lf 97318121808009)))) (node (node (node (lf 78582687194285503361908741) (lf 59926403964965) (lf 1859683) (lf 3309933)) (node (lf 46731190542357) (lf 1499191) (lf 7449960551) (lf 46731190542357)) (node (lf 981886983818403986) (lf 46734412128261) (lf 3162371) (lf 981886983818403986)) (node (lf 125906229436579) (lf 14295916691) (lf 3522869) (lf 125906229436579))) (node (node (lf 22541666230281) (lf 12819243183) (lf 13134550210374361710628) (lf 3359103)) (node (lf 117110136283269) (lf 31339772813353) (lf 974931) (lf 117110136283269)) (node (lf 10805829783) (lf 179226167279687) (lf 3522821) (lf 10805829783)) (node (lf 56628003282983) (lf 1761367) (lf 3408193) (lf 56628003282983))) (node (node (lf 24740957921293) (lf 11879702697) (lf 1108016365720846502) (lf 116560312827956)) (node (lf 100615582834835) (lf 9224227823600260169882) (lf 1859763) (lf 100615582834835)) (node (lf 10805829789) (lf 114362699792520) (lf 3408153) (lf 10805829789)) (node (lf 127005875364007) (lf 6376104027) (lf 3391829) (lf 127005875364007))) (node (node (lf 10805715081) (lf 12282388643) (lf 1941613) (lf 10805715081)) (node (lf 88520954929301) (lf 105015911309487) (lf 1007675) (lf 88520954929301)) (node (lf 1351717) (lf 8707854109071898083468) (lf 3424553) (lf 1351717)) (node (lf 92919873962120) (lf 14832803997) (lf 3342687) (lf 92919873962120)))) (node (node (node (lf 10000375941) (lf 11068532859376786292772) (lf 7181492323) (lf 3342703)) (node (lf 46732801187861) (lf 65424633159703) (lf 16040943847) (lf 46732801187861)) (node (lf 51129505521691) (lf 125907840344261) (lf 3227907) (lf 51129505521691)) (node (lf 125906229469349) (lf 981902380739747986) (lf 3473719) (lf 125906229469349))) (node (node (lf 9740061028098951421956) (lf 16040452263) (lf 129757741858980) (lf 94568200896536)) (node (lf 1237015) (lf 31339772715033) (lf 1007667) (lf 1237015)) (node (lf 12819095703) (lf 15436792007) (lf 3211529) (lf 12819095703)) (node (lf 56628540203047) (lf 103367511405016791359471638) (lf 3178821) (lf 56628540203047))) (node (node (lf 918828892453707908) (lf 797232803100295312) (lf 9076870067985174806694) (lf 1523770)) (node (lf 118209782161559) (lf 1482925) (lf 974951) (lf 118209782161559)) (node (lf 10805780625) (lf 1925325) (lf 3277083) (lf 10805780625)) (node (lf 89464347826477860678582308) (lf 9224371956933029675162) (lf 3539285) (lf 89464347826477860678582308))) (node (node (lf 1204243) (lf 31339638579221) (lf 1941739) (lf 1204243)) (node (lf 720660063086346376) (lf 516153) (lf 2056379) (lf 720660063086346376)) (node (lf 29140078370853) (lf 14027432081) (lf 3195179) (lf 29140078370853)) (node (lf 32438747504683) (lf 1576312102422495262) (lf 3375461) (lf 32438747504683))))))
set_option maxRecDepth 524288 in
private def p829714 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x98c32e83b10cbe04e417b806c8113196c05e828b01120984131865d0cbe05640368453839a0bdc15443b1874216142af865c800300b4000864c86b708842bf85d885970fd40ad86be853b07e40b681fa84a7073403641558d3e0e9a000c02b0c86000405f806f005200343228103020a028c0aa800b00da071c12b81f8847f056c08241f5832607da0ccc4250879000601680010c9905be248843e822718d42b0400180560004321406187c2141a017c259091612ca00ac40d082a04ec0b0400386e20dbc2834001805e19840068029017e00041ad8015020a066413d806f02b201b40fa81c7035607dc11b816f0552197414e8654800300a405f806f020a0004001819b03ee07ec11a815900d9000e00080bf00520034082806f02b201b4129823f03f1000600a802b00c2000416586550226000a165c27b001a046405f8029020602f40048584853b0ad40014113856a044c2cc80ce847f0b2c1c0835906620d7c1b884ad047e114c252429b867213ac1e3419986460a6c0c9800b014e0e5c1d840158052005432d819904b207ea00ac02f0cc200a405f80150b1e196a00ac00d0052003c00a80bf021201cc0158061002600040fb829d0862195432d82710d660a5405282d90016197c0e5810f0cd2106435d847b08f20d742e5851d0a9e03441db857c853b199c32d829d0c7f120c21f41f5831e094c0e381f48c2b072413b82ae8c0b0a24300c685086d1666319854e8b0b0d6c33145838c0a18842ed42b1899e0ac22afc1c904ee0aa22aec237040f04e403641138aba01cc03880610026004400a800f0002157c1ec83e5040e044c10e82630b0a0a2c2b3c5330b25157e09485630a6216442ec828b098a0ea229cc5390acd14ee310858485370c8c14d8440859b18d4300429f8326002a001c00300e601c40158061002600440078001051a16342c8853b0a6216642b185830252088410e83d906d211ac1ae82070b9e1474292854f0abe033c068811309d20a7a0d5c1fb03f205b40d5429f84d20b34150400380060a7a2bec33f05970d5c1aa836b06610a7626a84d70852002c052808c8537135421486bd0761018e1c483a68007000c0308063005600b4357829905360a740d7807300e2004c008800f00521854141857d059618fa2bec011002601c4039806100c600ac01686af053a0a6c14c8283035e02fc014857c8c8f0ce422d46418c66157230ac309043a16dc2c0c6350b0115fe31785828007000c14fc02d0c99000e031802d053e018401586af05320a6c14e81af00e601c400980110052000c31f8283059719040cc81f68007018c016829f00c200ac357829905360a740d780bf00e601c400980110052003400182830afe0b2a2eec271052915fe0fb8199031e0d6c32b42cb8c9e1acc328400380c600b414f82cb00c200ac3578299053606bc05f8013002200a400182890afb07e412c86468007018c016864900c200ac0098011002a000c00085930b2a14cc29a86050bba10e423582050afa15fc28c851d0c2a153c068838907520f9423e46498006106420d81c3040a0b3c2b646478c9e07dc2c7c673014a040a165c011002601c4039806100c600ac01686af053a0a6c14c82cb05070c24141852d8b1616da1adc00b014e040a167c6330afd0b2e14f802d0596191c16f864885970a7c0d7802903ee0b2c32c819b0c9d0b2e1ad81990ca5081e03180030afe081c358429f817e06bc0308063005600b4357829d05360a6400086b701a21ad4108829f023201cc03880130022003c014800d00060c242da85b70a7614b431185610b02163c094822105060f6423586b106ba14742e7856d0a4a070c2af811305960b3c33684190d86190c32581f702060b940c880a500151b0e1c484c68cdb084433646c187020d5a325c64b0d661922336c1190c8619340fb81030cda0d6c172466d8cda196235fc38108291af6053800a8d77088421c85830c0718bc30146b987120ea235ac07300e2004c008800f0d6a15842c0812906d2088235bc0630006153c28e857f040e1ac40308063005600b43578299053a01cc0388011001e1adc09486b50ac11ade0308063005600b43578299053a01cc0388013001e0da411085810d6b14b42db83088d6702cc081435b833e07da103c35b021e081a358c5cb0aba0184000811304060d72357c0030002033c0e085530ae3186c2b8468f85d21a3a356c06506ba1514355c6330b951aa615582af027e0392353c3f1075d1a961c983c68c6f18e431b427389fe136a138c27304e2002a2cec62f0b39165e29c85968d47163c350c6350aad1a7e34985948d3b029c1cb83ae8d37110421f837106591a660af806c8d2f188c263454d80ca010c2a186310a7914a603285290a99121e18583a68347121c0d1843e8d2b061414246938a6a1772348c02900f9182e31c860a8d1f139c15d824903720c24150868d8b6a1a2e31c85988d1318bc2dc46878252049402c810d0216148600280650a3618cc2a2451f800a148428f46858b261a0e31086048d03098414345bb861214e42dd467f8c6a175a33ec3eb07e60d8233dc3150cf300141ae851f0c5a173233bc3f10a0d19d629885908b1718d42c7415d8a8618c42c5415782ba055c036467383220674005467183a207e2337c323075919b605280af0322002a335c2b50cb5) (q (ReplayFast.packedGroup 6 0x10ac26d46e18c16112a36fc4b3095208e4252462d830a18b236ec003004e0cb234ac2610d291b6e1c483a5077619fc2f145e78136179a2c1c5830745139e04d84e68db304ec20345d78bae03ba36bc2f90b191b562dc830887db0e541f683ae8d9713ec26d45bd8d3e0a1a144c18d05110ef634486d5077912fe12e84be8ac700cc290451d85da179a151c26105da0a8a11fc58b0cfe08fa273c2c5030a139c26184c102aa0a22273c1850b7912361c0835887231364267851c871f0eb41d7837f804a0cba15fc3ef06fa1052152c4790d95096e13782ae84970e3c1c8867883cb09dc13c800a8373031c061852082f3096c1bf848c81830afc01e846509ce06e42b18179054a07940c0824b0181173e1638097029a173a36ac5e50b411b4e070839b0535018e1e680628d7b0f3435e41478216051c09246d180b61ab2367c49509511b361c683a68d97106c315422d84d610742b5405f845a017a179c26905e5185e2e6841d0a3d0b3e167854486bb0d7430b46c9884a10fa363c031030e079a355c4830a0d1a5e1c084108d1f098c30c45ed806e054407a45bf8cb2195a18dc5d3089a149c2df826b0bda0c6a32cc3a506ce0e9a32bc5250bde0f9a1edc38b021e0f8c31c83da826b052c09a80ee8c730e2c1eb83a486930e241c6834901a518d62b781c4863f0c7c21e463389c219922dec4370c12181c2cb8693051213142e445678ace079a19bc5bd0be20cdc144844b0bd6164a317c2ef05e214ba316c41908c610d2247c609086d1206247848106c118ae0c184348c530aac157813f01cb021c07246278cae077a210c30f086d05ae100842102d518961258057044118861c683a48c370804168461981360a1a309c3c507320d82308c09d00b20c4401a81810a4515ee2bd863c82f306c40bc81e28c1f060c0f345fd89c60a822fdc4d3075d179e13085e7050e17e62c5859a8beb0f0c1e284eb067917c613282670a3d17b620e82f88bcf0984151445d84c20a8222cc459099611722d9c2690d1d0ef627483bc8a4f16cc29345758b6615d21aec5f506b901962fa8064800b186c00244238c5a108a2e0c62d0bcd15be316856e8aa318b42a845bd8c5a17022a3c6330a8d146e319851a802f16f400b457b8b7a15ea2c3c5bd0b0d162631785888a5718bc295456b8c6a15aa2a5c6350a95148e31a85228b5318d42d445378bf214da2f2c5f90bc9171e2fc85c68bd7188430745c58c4217121edc63907b508c631c823082d718e40b544c78c52131a2e8c62b098d162631384c68ad71894263446f8c2611ba2a5c61108dd108e2fe84228a8f17ec21143db8bd60f6a29bc5ed07b50d762e8835c84631624118416b8ad605aa032c54b00c914be2a38064802f14dc00b452b8a5e005a291c52b002d001629180048a4f149c00243bd879a0ef22e5c3ef0cb1114e13a8452802709a4009445589d60ce422a43bd871203241de45498a9201921a4c0050692153a2d8c3ff06ba1aac2f8451b8a3600122d3c5bd0b61157631c85a686eb01ec2ae42fb81c20ab217cc6390d2d095612d825500d901f617d806b05f1017e1ae849d0b9618cc30c401f809201f40838375003e017a2bcc579050d18c606f83c28ad31024257454380ca150c31885688793037420283c3878613341e445498c361522362c2610af9123624684ae8d8703641e246bd87120e9203ec04900f91ad635a84388abf0e241df4047808e157a35bc4b9096e1a8235ac30b06b11ace0d0843e8d63097402681f88a2f18c428b80048a8318b42a046af8992122428346a380ee006407d80528d430a1c34f83a48ba7174c1ae468d81ea1a8c1434207855e0ab411e820688670e241e5830f074e160c219441f883e108433c42e9857a0ba413483090d1a1a22062c4bd0749030606280c10a411a66161828c8c970c3c3254579898a0e922b3c5670af11a2606484e9054505760ae80648ab318bc2ac45458a8a0192336c6a301e91966269841506d60eb2299c5330af10836119820c8aef18bc2bb46578d1215da329c3e10755194607082ae8b9b17341ae464f88f219e22ebc6a10bad192e20c84328c4710641c484e5074e1b0c2ea86390c45192626984c90c8f037c1e345e1886e13041d345d9861e018a2e7c3d1007a03d22e4c09b074d16660e482aa8b230ca4221452586ba14942e7458f835e113a179c1b505e60a822adc5f90ab514c626884270cfa141a220c531034207dc21f844106e20074196458582b21a622bfc42509d6191a2bec4e703720a822b2c4630372077a2b1c1b908ca078a2b0c09b051906b631c85e0834f069c00381ac8abf06840fb4535827601ec036453183420cac220451d880a03741e24519880210321e0c40107320f0225fc25700d912b618e83ac889b14642e4835c8763098c14243498c66146a145c389077901d61a68075069108fe04d83d1050e13141d340bd835e0744334841909be1132044c4f705a101c625d84bf086e1a14142402d8cb60614333402b8c5e1762009c4e305ea0a8a000c02d00021932008c4ef0559000601580010c85003e214843e801b14d42b2400180de00a40068001017e041408180a502b219cc005806d038e07da000c029000202fc11f4001800202fc038806f002600440078029001a191409185630a62164432d810502060224145810504c2) (ReplayFast.packedGroup 6 0xa620aac4250e1104de0fc81f7097e0a4c09b40a181420c640aa828888fb024c23e428981420a22003c19f0c7e001c26b85788d53024c36646a7814a0e6c06c8103009e17d21b2c36506b919c61c4838d01a11886049862088fb0e343504187830e19c21aec35d08f91a9627e832907650086010832e87af0da41eb86168d37193415dc2bb0cb9119633484650cc119c618c84368c6b06940cb800a8b33067c14a80af0d350b560e48599085208ec16a81748c33029406b810286ab12fc12e80db040e1bea0fac66706aa07d436146058162002a2fec0d70146040a270c26309c112de13780df0b0612dc228458389de037c081810100ee081a2bfc4bf03f515e6228829484a7094c154453588320c3c2c1843689c31b5c1d844dd8b1619fc2bc42cf89da074412d80d704de19cc14a4205859e081225cc149029e14ba1b7c36f096912de27686fe896b17ac241832d004e1b2222ac067027203f400d805488a30294057800a886b059c0e2431d885a0c721a3c009068d01d605580b7001500fe1a68075007d10ae04f864482df066c0b74421897e19c21f7c3ef06c10c760ea845a83eb07240fa4199809601b2023c04709c61972023c04709ba066432184df09c219a433281d101be0bee15782a903ca0114328810306ea008c0f8419983321932142c55d01110666023864309c2199426f866905820a5c13d84b909ba0664333802d050a164c341831d0cc60bec210866085f712d417d4421867211541e086b70c920dee0018360863b138433284df09ba10d4233831c8333138433284df0cd21374218842503320dec1a084830bd61b24013832d07e60df42598415081a12a411c853486f70fc4215837b0dcd0bee2338420816b079417d800a815302a405a443587e20e4c228442b87e20e4c26d85fd0dcd0de61bc84ae86530ca41b043af87e21bb21a3c1d50d510c9619283b484f31a7c05cc3d10b2101461a38434808f12dc05c84dd00a2193426f866909c21994271865d04f219841e880e703a20a7c02386670b22177c2cb84b90586186213cc1d10da60ce41e0845b085610b41b08279001502e6271865d09be19a4028864d03a2138433280e704f613743318711063a0d041f883ad06fe0a7c0058277085a136c27d84fd06c20ca405c437f875a00941d741a1875a0ebc001837e808f10940d0804700a5114625a84b9075a11441d7431d87421c4432e86650cd219841f8831d07591146047830b0c090dee194832789f613f41b041998cce199433486610afe0ce40ea83c10da6002c2408327033109e6190837b069d069e16e865e817313e41c780250006172c09580b880a318d40ed84e109c6137c073827b09ba19a4332865d00a2198c38884f9075a0c740d3827901c20a7c2fa86a5055a075c228840504e60bf20d3c025001602e413b842d03aa136c27d84fd09fe0d8411d832905c6069a18ec4f9004a1b4c19c831d00160f041b08277085a1b2a162c02506a10146270866509be19a416281db01ce12dc25c84dd0c32165434986a7061617241e8866106720f0422a86fd07020d841ab84b306420142361c32700151a9e270866509be19a4353866709ce198419c86b787020d3a353c4df0bd619a231ac3e1058a0fcc1f583f109c2137c33486650cc60d8404d84550d6e0f4433045fd875e00940f2457f8cd21994330857f0ccd0fde33183f70c89164618785c88573032415c43bb866a0eea29ec54100810cde06b82ae85eb09a417a42b7856e1b1203cc261056a0a12028c07900a100de26f84190582079c3638037066e18ba28bc5170a79124e31a862e832b0654249859085eb0bd42fe469581360e921b6c4b106da12aa347c241095d150e1cd86c281a715242a980d2847704fc155817504760bf20a9c54302a5183e2bb86d48bcf119c30742a389c60a8a15cc2b90bcd110615a84408c970adc34a451d85861a3a27cc3930d4d0efe27283be8883138c28e43db89f20f6a003c0070dd5011e02384408bdb0b1c2f6416b84d605aa323c4610c950a9e27182a6890b13bc323431f890a0c7a14fc4ef053d17ae2418198889f10641c4833507960c3c22785eb074d0efe1e5833507121064230830f086e17fc30381ad0b8e1a4c1df834d074e02fc014808f02051c56057819d05291c4e2ff843686270c4c0c684368e23198c1c986648bcb10642308434816b02d400540538562014c0fb413d827a0bf214cc299089d04fe157813f055517461df85e50ba11c3e1cb867309b20a52386c437011e05dc14a459984ee166216bc47305ad1c2e0e882ae8e13067c31f470786e20cc2382c3af0156002a153c26905ea0a9a026c04d03f51c0e16c82eb0cbd1c06215849f08bd1bfe13b81d5055d194608080190209007600e833089cf0f4423384e6856307cc03c81f6853f09e432841a183420a7a154c2b105510e3e1c983f1071d1bf6244847f06c1185e20d86168df7036c0824137820e04dc08146f983a207e40838103026e12fa37bc3af075a023c18586010519115624f842b08a91bd624f842b08ad1bce12c84aa8a4301a402941b1836a06c429045eb8bd6176a336c2c3012a0534336869889cf0c3c27346f185de0bc435646ef8032008c0fb46ed872619ba040c081019d1bae214869a8dcb13cc37246e987120eea373c39307591b9627a86ac8dc7))) (q (ReplayFast.packedGroup 6 0xcf4003866703ea19941e484bf014a166c06d80f906de0a3c1cd86a701b2100408a808c81f30a5416281f081b706bc15380bf020601140f585dc814b0c3c20c85a9059a085c168401f8cd2002432e866b0d36190c16c865f04d20b7c32a807d05c216f417f83a1014a1144148829308fa199c0828661067a19440fa82890cca036c26584c9079212fc00f81c702ea07c410580f90786100437e80dd86c20fcc28340db87821bf408b80db04ae071c0f880f907860f1c1fc84d30a2a141c24a856881b7161400f80dd080a050a00fc585097e01b41c2801f0829002632182ff060a048416080090146036c02786f881b70b040e884ed05f6037c06b80db067605ba051c1d109da1bbc0f282af027e03e42104009860a0bfc09082c10c860e8400481970cc2028c3114197809e1b0408180df067d028e3348419060a0bfc090865b07420b0432183410ca20c3c0cb833d050209fc21b85ff0d0606b405186010cc9028e1c483bb0a16131a004c30505fe04841608643074206a42188615090611f401385310336064c0f2800b0116028c17284ff0006136c19684ef067e00220d4c08f060a0bfc09082c10c86199c0cb8661009e0e040d1c0250d8200bc0f2833f06aa06aa0cbc66908320c1417f81210cb60b0432183a10682194419e86010cca0cd413e83cb0bb2142437085d482c706b430583bb0a1e112a090c2970c8609ec16c865f0242076c16485a50b4615c40b18171832e0b3a0b1c5990cca0e240ed826f05be195417086450b7a0a5c1d086690af20d0432883cb0a7e199c20c830f02c60a540bb8535086e0f941f18603089a080c23c849708dd058e20c83cb066a023c22885d90706058c2ea81c10c1608bc225412185b209bc0b8801b89da065c14a801b066e18d406b81a3039d006e1378197052a13b416f81210cc20e040cc801b09460aac11b84b08243193413782df0caa199c0c183a1032e0a5427682d905c219141a0830f08ce12dc19d866507120f2c090801b83ae07542c281a90036041a090c25b055604fc06b82fd03b2128c22f841709a210dc283860708ee1a4c21986bb02420e8a0ecc3f307d6140c1b0839f0dc50696283841109fa101a0cbc4ed08a20a4c0ea842d0b7d05c616c826f02e201560b982950c6a01540258583067d01561378295034a065c0e781d900d2015430c41cf81ae09bc14a82e104b60aa426684c908aa023435583dd022905ce2418531052610fa0b8c6690c9a0b6432f826f05be195417086450b7a0e8433381cf0832118c0c18661070208cc1fc80af0b060664332806b0712101c1ea83eb09fa141c23b862b0bfe182431b82f90b0e1454135826d0442125c07dc05900b619e2057c29308a209bc1c0823305b202bc27780df080a096c2c782ac815f09bc22880af070208cc1fc864d05be195433381830cd2118c2de833f02e205cc265817503c21afc35780fb06620d420f0c3f307d614141b08407041611cc033825f095d05ce137825b027e03dc20383eb0d7d05c61c081af03a605cc0b885850d7e0fcc1f585030a0a0cc41b0835108ea00a424a81e10af614520e7c26f05be1954333818308c6106418784370bfe182c1df866509de037c29682d90b21072e02781cf03961614228810681ab03540e784a304ae090c255847f041d03562c281070202012406a806c846b1a6c16c865f046a13ac106829504e20e44022857e841b0b7c16c80a508a20a442e881cb02ea07cc37a820c846b0d0434d833b0cca026414a84d7099e09c411a845a81330f2c228842d01310b160228270846b01140e78585020d02660478451052217640e5817501321752082c04f07021b04246833f020a0674383833106be1b7a082c04f03ee07ec11a84bf0b0a03740824289861e106431e863b0b4e0b3404482178c8e085c21b41f587120f2c144416f89da108418e804500150026027866703ea002406b85fd02de0b1422982e48ca319a41a084610c47199c24186150a621acc196835f06fa1b7a30ac4830a6210f213ec3cb061e09f2300c4ef01be121417d86150736002c0e685850ca109f61df828104fa188a19bc4ed04de066414a81d7066e18d22dfc26f0b7d06662c28101020e036c0cc45d1885a1c5400541a383460ab22dfc2d90475068e22a81d705f9012e24183810a621b7c0d18357096612a402584a104bd16f627b82d90cbd08ce206841307e60fac2c283610dfa128427d84af046a08dc11982ab099611d22ccc26f09de037c2c1861508a116462c1825b055a1014228858f83a60bf22bcc26f0cc2013c1c0861906ae19cc19f81fb06ab13bc1aa453f833e0a5422884290b3114b627780df0c62096c199858e87770e241e583ba88fb120c298863e889f0aac09f84bf00da0904258438388c2113a162c5850582013c37d8107020a01b40438383058a002a160c64d0582196a1b7c6730c990a161a283a8804b0064012848c847b05442a2409983fa0a12007c197001d00c604c8030818b16fc062413d84de0a540ce81910ce602d4070839b053e023411e813c806300c407a42658d560dbc2f54251858609240bf83090a5a1a62088c38b071a04420aec15d04a1010e262826504ce164428d853f00850da6133847c86cf0d9c1b4843a8127024c2de86a88ad7180403c4299807606c2144c33508c210642b585d10c1a) (q (ReplayFast.packedGroup 6 0x5240a780fd036200a404e80590a5501561348655049219a400b866700aa16ac2d7855d0b521674015800d0b6a18ec00982f505e60c240a4814f0972152403285510be6187433885890836127428a806f021a0244065810302d60f8c1ff406f8ce206c4068809d06320ee41d340558caa199c0c182690492005c04482d303fe0804101810d0216043c02a84c100de053c25c811b023e0474356851f062e11ec1ad83a880df19540c1824903b60c242da85b70b721a2c08985810aee0bd40578661070202ec037862508ee12cc06a84a8817706c40b786ac815f179c308829880ab09a4169810b021a022410086670306092400b80550612053c0ca405584d216d42db868b05f2004c1c383890ce202fc332854f0536146c308866080370b64137801a8097111416f865505b2197c17086450b7a190c00b83a100aa1974134804b0c9a007c08286670cc21064230830f014a166c00982f5037e06f405785ab0c06162421b864707160e340c5847b0c9d02be05285b7002e0224169810d021602bc184814f097206a40c5851e815f106412682150a92191c2a985ff0ce20be2025c2d90cbe09a422282df0caa0b8432285bd0c86076c124857d0b66166c2cf8149029e16a433f853301120b4c0ff820104060434087811b023e12e435685c10a3e0c5c0c086110756159433083d30cce012c1db833e80ab11141d0826f00aa19342cc8579003e1994328866707960cd420c830f00d619fc166870d01b101ae30685e30896143c374405585be19541d0844503b60154333818308c61064124826f05b2197c00b80bb086e0a941878661070202bc0cc815f0466160c035826b04da101c1ea819a82bf0b7c32a844503b601543338463054a060c20c85bd02be16ac2bb858903be0e2c1c681b3033502ee16f8655049217fc30480bb0b75015613782d900a9057e13782df0caa0b6432f82e10c8a16f404482d30402080c084810d021e066c333817303560a540af863501ae02342668206833710642318183086e061c33d40bb85b2197c16f86550492066c2ae82e10c8a16f40a28149029e06ac333841908c6060c0ca84c504d609b405d41ab84de05cc14a863501ae04020d4c4190329066e0ff81b7093608c205dc1830a5e147c04e831900b2061c35d860708f611e434980bb0d59065604482d303fe0804101810d021e04742a2851b0d5a0c5c23d86ba832315d430f417b8e06196a0bac4ed0e1501f613484f700fa0bd20b7c05907ca0274094416b829212e42e0816b0dca1ab41c5853682d705bc29485f702d61ab20b7c38b07f618e41d4830f07a505ae1ff83150d7105960c98164828313b40a0403788c600da052c4610149021e0e8808682cb09dc16a415384ee08ea0a1c04709c102d627780b48127099c049414184ee0d1a09cc4e9057104de27283ba826b0ad4151413188520652093c04708b90486276831c80430dcc010411789da19a208ac0e300d9040e1f2805b024d01062b785410be2010417c843503b903ee0a6809701dd03e609a86390d59031627984f5097a0312076c3cb0d021a7c2ec40e987a2053404b85d70bb1036e0a5823c81b30f2c2ec40d58472097a05ec30f0492179c23d8309007604c40a986ad013e02ee1f183a881170fec068407d85a205940e14017800e0b0c16382bd0cb6193432e826f002e19841c082e10c8a0534001c00309da0744358844e80070b8432280970e060e04326801f0b7a09bc07383a100fa0a541b7819d010e1ac4227829f0992199419f8003079a0d4c01481ef096212cc04584950a0a01ac120825302c202fc34b80ed07f2155431b8514810f07340f4808a80fb007c333866908320b84322809705b2197c38183a1070216f416f865504de039c149804d00d6009405d807f010e01f426484ef0cca0cfc1c4808b00060d4c0f682a9028204e434b83e107e60fac28286bd06c212a42ea85df08d2125431b82f90a721454135812907f603ea001c0030661022e25884b308fe129203ec0670702021c04582ad040e050434b83f307d6140c282836109b611c42544017800e0b1c32682c30cb60af432e82df0caa09bc07383410b7a007c333870305c20b64322865f029a02f414a817706de067400b84ed03a20aac09f84210a420bf200bc097061e0f441d086690ca2106400b843700fa181c14f86930bb2199205ec0e7074202f427681d1003102f604b830f07a20b7c32a80e7074219a43288419002e01f400c84ef0cca0cd42ec85d50bb606b42e2855f01d20d3200bc059031600cc00b848e80fb0c3c0d7807d083203542ea85df0bb6182c29c8683017a191c21b849708f6086c094812307c6043433c40d5861e06bc03e83ab074e0f941f184c5071a0294293860d0ba6125c05e407d883205ec0b58712803309bc15582af027e021c33982d905c20bf405d8237003207c2026c4bf009a07340f9404d897e013403640098dde014a003c64300121a6c32e866b000e01f4330804f039604da03ec0090d36001c32e866b003e199c32182d90cbe09a403e82df05760bfc06c8235032203541b740d98cba19ac34d82d90cbe09a41498099041a13ac332400780121a6c32e866b003e190c1d08007020a198200fc19f08f9001e00f866900121974335869b0c860b6432f826905be195417085bd05760bfc1d083410ca2) (ReplayFast.packedGroup 6 0x12a425886fd097e0fac0ac86be8083004c32d8643004a19a4002864d0cce01040c48655091600bc379838506fa127c251806d06c216141f58403081d010632180130cb6011c3318025000a1934020865d05da199c330830f0cd2001c046858d0b2a1a2c31b8693024e06bc02284170976130402c84eb0dea115c24a84a300ba14542c2837d07f20d841f5840e80b31984332833b0796116422d83a300ba13241f084a70a0d0116009865b0c86011c3318007011a16343458025000a1934020865d026a02fc1768127035e164c34185950d2618dc13086670cc20c3c334843908ee016433284eb0dea01bc17c804509e2191404f8061075101be1c384bd0bea0fe420084050a2a0d8425f849506d9016632180130cb6011c3318025000a1934020865d0cce1984003838901da10ac022c0130cb6011c33180070122069a020c669022e028c0e886f905f6011406f80d7067604840054005804a19a433386630026196c02380070c860614046858d0b2619d4299853b0b720014330838100aa017425484770dfa122c1f586550d7e1034110814502b6161420083090c8a08a4332850d0c4a01641c4862f05da010202ec49f0946161433e841480ab0914124803f8966122c32a40058026196c0238663000e199c0c2808d0cea16e42c986830a661654349858d0aba1a2c233830f00e210ec04e84c30982106c20e80050cba0bb40938135036a02f432a82db0cbe0b4c1688085026601ba002c6670026196c32180470cc6001c2338185061e027420e841b0982130c04685930d0610ec23b80710cea16e429985950d26171c2c68637035a15740128669052e045c00280df00aa195416d865f05d60b4c01f8333015e106c260830f030a119c21d809f021e04341d4836506ce0d2c01a8616807f12143248631079200fc1cd8255035e07540eb85070016078c2c2806d081201743484055861e119c12485e703be00a401d80550612051407f808f07520f8420a840f070a0fe4202806d0a2a08a424e8191038901561778492807f19241e0870101b9001620e841b0982130c187843b008e190c33283cb01b2024c1d180a1013e147c00283e106ce0f5c32285cd0aa60a2c0ad83d50102103c0978406804b199c009865b0c86111420c8055007e197404c804f07021234017830b0caa062403c858d0b261a2c3418135087202fc23b84a90dbe0d7c25083310b0a009407f40998026196c32180470cc6001c222841900aa198419e8651061e02ec2b5866503120f2432a84bf01321634340809f015d0266331848b0026196c02382ed000e1a2c3058637024e04d405f83c307f2032c2258515097a13dc0458681013216543498343074d032e1e18401092a12bc1be840906c213ec28340998916011c34085950b8e032c224851509ee0262065c44b069612541bc40bb861e15ac0768189013e02ce32a80af85c6191201fc0130c86199c02a8445007e013c1c081a3032d00fe321805503b6111400986630cb6198419e8651061e180433283bf07960cd4057818d02fa170c2ea803f0d52145a057c3350832011c0b1409d886e1a1404640558026196c326809d0cba0bb402a409d8c86004c32d80470cc619340c2846308321114003808d0b1a164c33a855d0a661a0c2dc81870c5a10dc1858315061e198404e82cb0c86037c27786450026196c0238007015e084416d865f05d613dc13182d305a2043c235835c815f191432a82e5049209d40f381df035e06dc15982e70612053c29e84b8813b004c32d80470cc60e040038665067e0e241a8802903ce092432a809101330b6c32f409189ee050a046c3b1051a022e32f809f00ff0b74322407d86520eb2037c06f03ce0924127820480df00d414c406582860e1c37b40558c9617e415b404b891211fc1ca836080930084096401384f6004c32186630166006e1f883ed0bf61bf428340138026137c271865b0c8618cc33484b70cb9004e0bd865b009619a416f865505b2197c17086450b7a190c00b801b0c9a05c432e826900de09141268307048e01f42d5859d00260bd405f81af03e607e4149836f0092015409780cd00da199425184eb0962150c205810080ab152403285530ae6015203ec26901120b4c100820304260434085810f00ca14bc35685730a3e0f9403e809d0b36044c094406f85b2197c32186690c9a05c432e826902aa199c16f865505c219142de8017000216ac2d6855d0b52167429d85b50c76004c17a8309017e06bc0a2814900de07fc0dd822f0a2a022c03f80cb06de1994275820d0201022e05f8643011605dc0c581f70a36013c2a7866102020264068408b843a087c02d805908f2147c28d85cd0a9e022a037c149097215442b780558ce2070c0b38588800309a404482d303fe0804101810d0216043c0008309029e12e408e86ad0ade147c23d807d0316088429d859e800309a4044820103fe16d42dc868b002601f42b685730a36019404e805903160c64000852a803719a416f865505b2197c17086450b7a190c00b81db0492006c32e826900aa109424185eb001e10fc185845102ee18d4147807f00de022416981ff04020424046859b0d1616d418481450972046c08e851f0a4600a4083408d80260bd405f81af011a1334269839d0dea0dea037c2490b5615742ce85b500260bd418480bf028a)))) (q (q (ReplayFast.packedGroup 6 0x173c07a8663011e0fc433b84d309f61a9200bc02f0c66001415e82c70586005c32e864d0cb6198c0cf826f052a02dc055800b085218fa010c2d90cb618cc02284ff005e19840028665079e0b6c16e86550c8a053404a802109061aac33b83e10cc609941c484dd04a219a4350864d066a130c328806a80430b6432d800505ba191404a84ff005e198433283cf0c66144c24186ab0cee0f84331826500421b6a022c00505860b6432d402f800a19843328667009e196c028865f00aa198c1f884f705d60114024848b0cee13ec27e836106fa00ba024c6610cca199c32d865f00aa198c13182c306761954172818907621634345855d0d120b44169865d0406080408480590cd2045c0e8812108b2116c05484a309aa0ecc0ab804880b306241d885930d06106423085e502860c4c23d824a80ab0e2413c851c80a3199c027865b0cca015433184ff000a0b0c33083cf05b60b7432a86450312053404a866d051a16542c9855b0d0603bc064865d04ea19dc23b86fd0bca0e5408b8273082e014421c4055800a0b0c33083890172177c2cb85610312014e16d8654809f011433080050cca0f3c07382d90cbe0bac27b804f05be0b8432a8645029a014c32e82bd04d203241748689048e09342ce85a10b56156c04482d301e603bc100810b0106158a029c3f104de014c38782950766067419784890d5e0df404382ab027e12fc34782fc80a702dc055829300160724029404f808a199c33080050cca0f3c3198663002e0b84322809701d2036405f80c90cfe197413781750cd2194420c833500d5011633080050c9a00f416386670cca0f3c027865f05d6015432d802d008a19b412480b280ab00f416382df05c21954322814d0069013e330864d000a00f433283cf05b2196c016866d00fd012e26984fb09fa01f2022c18508ce159c0c283b0806b092430785e680430cd4334401383b6001416180170cb6137c319826f0cd205d40e8801301c2095c1b781f28027076c0ba81d101c204541b782b0800f0dfc38240058026196c3218005000e00d4333802d004206243268381007700bc32a403587e200ea010c01b006a02c41f881770cb6199c01680250312193426984fb09fa19541d6836104b2172c01082090b0901061f483ee804300841978371044d00d60538604800f190c00283f10d3a00d400380450082013c00586bf02b20172003c035000e190a022c0350026196c022865d04c20bb4321800507e21a7400d8025015a02c403c84d309fe1404005858d075a197c172818f0aba008412c808903fa089a01ac0050026196c1f880350c9a011432e82610cd60bb41c0801b0d7e023c0a28055050500ee35584ff00750116321800507e21a74022804b0082013c005805900bb12fc14e405982b21bea025c0450c86012c003c00507e21a74003800b032611f2025c045000a190c00983f10d3a006c01280ad0162134426484ff00160b940e4818f02a5011601a8643000a004c1f8869d0082002c1c0801b0d7e02b42c280f703a60aa417b837504820b9424584ae808302c4192403b87e21a740038041001500d6321800500260fc434e8035000e002c01d804180361aac05682e509f613f40988360807700141f8803509fe1aaa003c32b000d00d6330801305821934002865b0c860fc43338467007600d432f84f704c60ec4032858d0b26106c00d80250aba1a0c05682e509a613ec27e82d30c8a08441d68361021e0c2c1b1835d087500d601a800480770014175865f006b13fc012c3f10342012c33b400781620ed2002c005090614c400381770c7d001e00286630026196c0238643090614c4003808d0b1a165431b800d0d2600941a083810c7e10f425984a9061608e411184950b0a195435f841307c20fd41fc8645013e0ea41d584bd071214541e9830305e20bbc2f4812900ae14a2012c0050c86120c29880250c2a1acc196835f06fa12a402e86de804b004c32d8643008e198c003808d0b1a1a2c00284830c9a009401a865d056e19a425a837d00ba12a201ac0250cc2004c32d8643008e198c003808d0b1a18dc0d6855d000a120c2188297006a130c25d804107c2141c26984fb09fa13fc01d83610cbe19941b182d305a20f2c1ec846d02d217342928551084617bc09b833507ce0ff42af810d019d010626084bb0cc2164c29985950d26163431b8663008e0104332803b09a609943558669067a11941fa86310c8a0fe404f851507520e94223834503c5010626085950d2616340d683cb06d20e8c185830d062217ac334813707f6107a01ac0250026196c32180470cc6001c046858d0c6e0014241803507c2141c26984f109fe00ec32f86650712024201ac0250cc2004c32d8643008e198c003808d0b1a18dc00280350cca0104242803b067a13c413240418cc2004c32d80470cc6001c04685930a6616543498005070e134c04882650d56197c23283f505b6191432a809f04920ea41d2834503cd00ee06f84ef090612141e2833d07f212d428a837d0d9d00d6009865b008e198c003808d0b2a1a4c1c483cb0122022c1d240258cc2004c32d80470cc6001c04685930a661654349800505d6197c16d84ff05ba195413286ab0c8a0924334846507c2027c0f381df006a00ec0d9862f0a3e0e341428620800b190c0128669000a1934020838100ba) (q (ReplayFast.packedGroup 6 0x433184830a6210f4185863f004e0e042598223095208e41228005012e05340098703001e007c16c830904be16dc033807b0cfe0bf405a8665034a0f3432940038cc6000400280030cba0af41768381003a19141fa82e10cb6006409c80790cca19d42dc8415081a051420083090dfa00aa00ec0010cba138c1c082ed000a0af408c814d012e004432d801904c201e4141858d048a1a2c15081af007e0e0407382510056193437e86b107d60052008c005029a0004271838105da0af42de82d905be197c32a826900420ef4332800900560c242da86370d9e1452004c6fd0a0a1462001c6630002001400980110006196c023809b070200642b0858d0b2a19d431b86930b72002432283f5082a10340a283f90612091401586fd0962100424a86650a2a0f340624009800a198c001865b002600041c080190ac219d42dc85930d0616542ad809b0022199c0a68309003a199427780090cd2009407580bf070200ac37e848908fe10043094025883200a401584770d69007600283cd0039000e00182e10c89000e3318005012e053408c80110026000407383810b7a0b6416f865f0caa00940108003079a19940048669005a0f841f983eb0a0a0d840158469061216d42db8637022614540928129028e126c087802e8007001400086630026004416c865f05be19540108381004a16f404b814d0232199c07380030cca0024334802d07c20fcc1f5850506c211a401583090b6a16dc31b81130cfe1454094814707b6126c017c0570da100b62068415002a1004034807b0dfa12bc28384fb094900861c0814d07f2008420685b70a0a0c24015c2450965009626f8633001219a2010c67f0226025c1fc840d07c20fcc1f586bd028e04940948361021e016c23485b08023198c0098001000a1c0c32d83810032158400280010cc60b9c175865f0e06196c04d8381003209d416e86450a261444180814d0026199c1a085950b26156c299868300420f343328009002219a405f80e3083200dc075864d005212fc1ac84b3061611dc21c40218b2a1a4c2ad858d035a0064331865b0136011c33680fb005202fc008866500c61ba4185833306a100761c480050ac2165434985c906321a5404d86590cea16e42ad80010682053433680fb07c60c2406180c70c2e024432f805300e60944123854c800700041c08013000a09bc2de82d905be0b8432f86550c8a053400e80030c9900760028097029a0e24000834104920c242da85b70b7219fc1168559074e19641ed80fb0bda00c406181b90636185c0ff84790932152a00cc65b0cce00b40c4803b0c99005e26a8427008219ba009c005058e004c326400986721b4c090834f06ae002c190801c800300241f8800100961aaa000c009002e13e4047839307e20eb4000865b0032197c13184f705d60014161804701ce0e3c1b58287081a0afc2c683f9080a04ac0b086370a2a0b9424a81788033006427f800907e21aaa00cc4ff004a002600280010cb60b0c330866307a2026c00480190cbe0bac27b82630a3a16342ca85930cea157434986830b720b4c16880210caa0b8c322814d02161a34184803904560572010c65f0cb6198c04d866107a2084410182e502320084333861508fa0c2c01385c907560cb41c583630cad008604d83d103120c3c05c83ab09820e2c21c847b0cad006600480010cb6198c330800509fe0b6c16e86550c8a006433386150dba11f200cc14d01360f44161804703120c3c336828d047e00cc01c85950b26155c31d86930d0602e41d580430bc212f4260838b07ca118421c84790de20a0c123805f01f21452004c0010cb60014331809b0cc20f441618047002e0edc01e84e70012197c17584f704c61474346858d0b2a164c0a6814b02a21a2c2ae855b0a66191416882d301e20b8c0428655040607fc10080db01a60304320854702220be2004c2db05ba1954322817f0cd9000633080050e060b7c17086550c8a053400080210906007c3268249061216e42ac85cf0cc60fc40258676800300141708645029a0b7c32a8703002e19840738667001200bc326800107e213e41c782bf05260df4351801504ba07ea000c0050cc21c0c16c865f05be19541708645029a199c004802f0c9a13dc00b80e70cc60f4418780970002091c126801907c20eac2ea85df0aba14e4343826b0c35000604b830f07a2053401784f7061216d42db85b90aba19fc2ac83a701f603d4262803305a60294168810b000208041a440198cce198c18782d90cbe13dc170864505be19543818245006a141c23b86fd08fe0e6420083df0212006432e826905a616ac2d7802b0c0600341d381230982086421c401984de13bc09e84db003207440e4842e806b13ec27e850106c20df4259402f807a00d2010c2d9002e001415e82c70cba193400984ef02ca198c03a813c80130b6400b83b7000a039c15e82c70cba193400984ef0cc61c4409e83f10526001c0e48008802f00bc00b8655092214c402283f10cee13ec27e836106520df4221822506ed005e00b8021005e084417283f50d5613ec27e836106fa103436c8414808b005c32d80210cbe00bc33080050cca0f3c33183890a3a026c2ca86150d26121a00bc0170042197c175802f0cc2001433283cf05be0b8432a8645029a120c00f864d007a092418485b90ab2) (ReplayFast.packedGroup 3 0x122c09d8069072a19541d6837f06160794003865b00320b9434c85930d0610e420b8419022e09ca003c00501ce0394001800105261c0c16c8007009a0bf40a0864d055219a41638249030606bc2318627061100361f884d3095a0c9a001c001000a198c0018483001a197415e82ed070214c400784b30c7e19141228177029a0c242db858b0ac2004432d400d8002000c0068645001f120c29883f5063e0c9c355400d8cc6001404b814d0232004c000800309060e0429884b3095218fc18f843d048a05dc111802703ca003c32d82e50ac213fc2ca86750d5600342dc83e107d60c24092836105ce042416b400f8006))) (q (ReplayFast.packedGroup 2 0x2400a813b00ee002c332805d05d209243264007800a039c0008003000e0c8c1f883af002e19bc1da84d9099a0e5c1ca84810886008c005816d0c51001e00183a1000e0fdc322800f8002000c00d812b0d7d001e002814d0232199c001800101ce0fc4006801b0702023c33b86bf002a103400484770dfa) (q (ReplayFast.packedGroup 1 0x191404a84410192141c33283810011002e00183f1000a0b84322814d05b2197c16f8655000e1974001800101ce0034283801b07021afc05580b7081a) (ReplayFast.packedGroup 0 0x183f10016196c003865d00060004002800d001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok829714 : (runProg 5 (evenMask 217) (s829714,get4 s829714 0) p829714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h60 h63 h64 h92 h94 h96 h108 h116 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u124 := (R (R (R (R (R Z3104 u92 92) u108 108) u116 116) u122 122) u128 128)
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u32 := (R (R (R Z4076 u60 60) u96 96) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u56 := (R u64 (R u63 (R u32 Z3273 32) 63) 64)
  have u48 := (R u64 (R u63 (R u32 Z3274 32) 63) 64)
  have u112 := (R (R (R Z4150 u48 48) u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have u126 := (R (R (R Z4165 u60 60) u62 62) u124 124)
  have good : Claims4 f s829714 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1028,(R u112 Z2409 112),Z3776⟩,⟨(R u1 Z389 1),Z1302,(R u126 Z2784 126),(R u1 Z389 1)⟩,⟨(R (R Z595 u92 92) u108 108),(R u64 (R u32 Z1615 32) 64),(R u126 (R u94 Z3193 94) 126),(R (R Z595 u92 92) u108 108)⟩,⟨Z876,(R u120 (R u112 Z2054 112) 120),Z3528,Z876⟩⟩,⟨⟨(R u65 Z68 65),(R Z1102 u30 30),(R u57 Z2503 57),Z3830⟩,⟨Z460,Z1363,(R u120 Z2836 120),Z460⟩,⟨Z670,Z1751,Z3322,Z670⟩,⟨Z906,Z2117,Z3578,Z906⟩⟩,⟨⟨(R Z163 u3 3),(R u71 Z1175 71),(R (R Z2591 u116 116) u122 122),Z3942⟩,⟨Z496,(R u32 Z1405 32),(R u57 Z2926 57),Z496⟩,⟨(R u71 Z751 71),Z1818,Z3353,(R u71 Z751 71)⟩,⟨(R Z938 u3 3),(R Z2217 u108 108),Z3645,(R Z938 u3 3)⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1239 57),Z2650,(R (R Z4111 u60 60) u124 124)⟩,⟨Z535,(R u126 (R u94 Z1545 94) 126),(R u63 (R u57 Z3011 57) 63),Z535⟩,⟨(R Z805 u96 96),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3452,(R Z805 u96 96)⟩,⟨Z993,Z2329,Z3716,Z993⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1050,(R u112 Z2463 112),Z3783⟩,⟨(R u65 Z421 65),(R Z1312 u58 58),(R u126 (R u120 Z2793 120) 126),(R u65 Z421 65)⟩,⟨Z599,(R u32 (R Z1627 u30 30) 32),(R u64 (R u63 Z3213 63) 64),Z599⟩,⟨Z882,(R u57 Z2067 57),Z3536,Z882⟩⟩,⟨⟨Z141,Z1129,(R u121 Z2523 121),Z3839⟩,⟨Z473,(R Z1388 u92 92),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z473⟩,⟨(R Z678 u30 30),Z1755,Z3328,(R Z678 u30 30)⟩,⟨Z913,(R Z2142 u58 58),Z3591,Z913⟩⟩,⟨⟨Z184,(R u32 Z1193 32),Z2613,Z3981⟩,⟨Z503,(R Z1418 u60 60),(R u121 Z2935 121),Z503⟩,⟨(R u32 Z761 32),Z1839,Z3386,(R u32 Z761 32)⟩,⟨Z945,(R Z2221 u108 108),Z3661,Z945⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1248 57),Z2700,(R (R Z4159 u60 60) u124 124)⟩,⟨Z554,(R u32 Z1554 32),(R u57 Z3015 57),Z554⟩,⟨(R u1 Z830 1),(R u37 Z1913 37),Z3469,(R u1 Z830 1)⟩,⟨Z997,(R u112 Z2356 112),Z3732,Z997⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1076,(R (R u112 Z2485 112) u128 128),Z3803⟩,⟨Z447,(R u94 Z1320 94),(R u126 Z2797 126),Z447⟩,⟨(R Z621 u5 5),Z1727,(R u64 (R u63 Z3220 63) 64),(R Z621 u5 5)⟩,⟨Z892,(R u57 Z2080 57),Z3566,Z892⟩⟩,⟨⟨Z155,Z1151,Z2541,Z3866⟩,⟨Z481,(R Z1392 u92 92),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z481⟩,⟨(R u7 Z710 7),(R Z1763 u97 97),Z3333,(R u7 Z710 7)⟩,⟨Z919,(R (R Z2167 u108 108) u122 122),Z3596,Z919⟩⟩,⟨⟨(R Z188 u67 67),(R Z1205 u56 56),Z2636,Z4008⟩,⟨(R Z515 u3 3),(R Z1469 u30 30),(R u121 Z2939 121),(R Z515 u3 3)⟩,⟨(R u32 Z775 32),(R Z1866 u108 108),Z3425,(R u32 Z775 32)⟩,⟨Z952,Z2238,Z3668,Z952⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1270 121),(R u101 Z2738 101),(R u7 Z339 7)⟩,⟨Z570,(R u63 (R u32 Z1563 32) 63),Z3105,Z570⟩,⟨(R u65 Z849 65),(R u101 Z1937 101),Z3503,(R u65 Z849 65)⟩,⟨(R Z1017 u92 92),(R u126 (R u112 Z2367 112) 126),Z3752,(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1088,(R u57 Z2490 57),Z3820⟩,⟨Z455,Z1349,(R u63 Z2821 63),Z455⟩,⟨Z652,Z1732,Z3318,Z652⟩,⟨Z901,(R u121 Z2102 121),Z3572,Z901⟩⟩,⟨⟨Z159,(R u71 Z1165 71),(R Z2566 u58 58),Z3881⟩,⟨Z487,Z1397,(R u57 Z2922 57),Z487⟩,⟨(R u71 Z739 71),Z1799,Z3339,(R u71 Z739 71)⟩,⟨Z926,Z2177,Z3616,Z926⟩⟩,⟨⟨Z264,(R u120 Z1221 120),(R Z2643 u116 116),Z4028⟩,⟨Z523,(R u126 (R u94 Z1533 94) 126),(R u121 Z2944 121),Z523⟩,⟨(R u112 Z791 112),(R (R Z1870 u108 108) u116 116),Z3434,(R u112 Z791 112)⟩,⟨(R Z966 u67 67),(R u37 Z2285 37),Z3710,(R Z966 u67 67)⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1277 121),Z2760,(R u71 Z366 71)⟩,⟨Z574,(R (R Z1601 u96 96) u127 127),(R u57 Z3124 57),Z574⟩,⟨Z865,Z2011,Z3512,Z865⟩,⟨(R (R Z1021 u92 92) u116 116),Z2382,Z3763,(R (R Z1021 u92 92) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1032,(R u112 Z2412 112),Z3778⟩,⟨(R u1 Z392 1),(R Z1309 u30 30),(R u126 (R u120 Z2790 120) 126),(R u1 Z392 1)⟩,⟨(R (R Z596 u92 92) u108 108),(R u64 (R u32 Z1616 32) 64),(R u126 (R u94 Z3194 94) 126),(R (R Z596 u92 92) u108 108)⟩,⟨Z877,(R u112 Z2055 112),Z3530,Z877⟩⟩,⟨⟨(R u65 Z69 65),(R u94 Z1113 94),(R Z2511 u33 33),Z3833⟩,⟨Z467,Z1364,(R u120 Z2839 120),Z467⟩,⟨(R Z673 u30 30),Z1752,Z3323,(R Z673 u30 30)⟩,⟨Z908,(R Z2138 u58 58),Z3581,Z908⟩⟩,⟨⟨(R Z164 u3 3),Z1177,(R Z2592 u122 122),(R (R Z3957 u60 60) u124 124)⟩,⟨Z497,(R u32 Z1406 32),(R u57 Z2927 57),Z497⟩,⟨Z754,Z1827,Z3382,Z754⟩,⟨(R Z940 u3 3),(R Z2218 u108 108),Z3652,(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z305 7),(R u57 Z1242 57),Z2651,(R (R Z4137 u60 60) u124 124)⟩,⟨Z538,(R u126 (R u94 Z1546 94) 126),(R u63 (R u57 Z3012 57) 63),Z538⟩,⟨Z811,Z1905,Z3454,Z811⟩,⟨Z994,Z2336,Z3718,Z994⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1062,(R u112 Z2470 112),Z3784⟩,⟨(R u65 Z422 65),(R (R Z1313 u30 30) u58 58),(R u126 (R u120 Z2794 120) 126),(R u65 Z422 65)⟩,⟨Z602,Z1712,(R u64 (R u63 Z3214 63) 64),Z602⟩,⟨Z883,(R u57 Z2070 57),Z3545,Z883⟩⟩,⟨⟨Z152,(R u7 Z1132 7),(R u121 Z2525 121),Z3840⟩,⟨Z476,(R Z1389 u92 92),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z476⟩,⟨(R u94 Z690 94),Z1758,Z3330,(R u94 Z690 94)⟩,⟨Z915,(R Z2143 u58 58),Z3593,Z915⟩⟩,⟨⟨Z185,Z1194,Z2615,Z3990⟩,⟨Z509,Z1447,(R u121 Z2936 121),Z509⟩,⟨(R u32 Z764 32),Z1841,Z3388,(R u32 Z764 32)⟩,⟨Z947,Z2225,Z3663,Z947⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1253 57),(R u37 Z2710 37),(R u71 Z330 71)⟩,⟨Z567,(R u63 (R u32 Z1557 32) 63),(R u121 Z3039 121),Z567⟩,⟨Z833,(R u101 Z1932 101),Z3477,Z833⟩,⟨Z999,(R u126 (R u112 Z2358 112) 126),Z3733,Z999⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1079,(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3805⟩,⟨Z450,(R u94 Z1331 94),Z2798,Z450⟩,⟨(R Z625 u5 5),Z1728,(R u64 (R u63 Z3221 63) 64),(R Z625 u5 5)⟩,⟨Z894,(R u121 Z2093 121),Z3568,Z894⟩⟩,⟨⟨Z156,(R u71 Z1158 71),(R Z2562 u58 58),Z3868⟩,⟨Z482,Z1393,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z482⟩,⟨(R u7 Z716 7),Z1765,Z3335,(R u7 Z716 7)⟩,⟨Z921,(R Z2168 u122 122),Z3613,Z921⟩⟩,⟨⟨(R Z189 u67 67),Z1209,Z2639,Z4011⟩,⟨(R Z519 u3 3),(R Z1470 u30 30),(R u121 Z2940 121),(R Z519 u3 3)⟩,⟨(R Z780 u48 48),(R Z1867 u116 116),Z3427,(R Z780 u48 48)⟩,⟨Z954,(R (R Z2248 u48 48) u60 60),Z3670,Z954⟩⟩,⟨⟨(R u7 Z340 7),(R u121 Z1271 121),(R u101 Z2742 101),(R u7 Z340 7)⟩,⟨Z571,Z1564,(R u63 (R u57 Z3116 57) 63),Z571⟩,⟨(R u65 Z853 65),(R u101 Z1938 101),Z3505,(R u65 Z853 65)⟩,⟨(R (R Z1018 u92 92) u116 116),(R u126 (R u112 Z2369 112) 126),Z3754,(R (R Z1018 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1095,(R u57 Z2493 57),Z3823⟩,⟨Z456,Z1355,(R u63 Z2824 63),Z456⟩,⟨Z653,(R Z1735 u33 33),Z3319,Z653⟩,⟨Z903,(R u121 Z2106 121),Z3574,Z903⟩⟩,⟨⟨Z160,(R u71 Z1169 71),(R Z2567 u58 58),Z3882⟩,⟨Z488,(R u32 Z1399 32),(R u57 Z2923 57),Z488⟩,⟨(R u71 Z740 71),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3341,(R u71 Z740 71)⟩,⟨Z928,Z2191,Z3619,Z928⟩⟩,⟨⟨Z267,(R u120 Z1224 120),(R Z2644 u116 116),(R (R Z4031 u60 60) u124 124)⟩,⟨Z525,(R u126 (R u94 Z1535 94) 126),(R (R u121 Z2945 121) u122 122),Z525⟩,⟨(R u112 Z797 112),(R u37 Z1885 37),Z3437,(R u112 Z797 112)⟩,⟨Z970,Z2299,Z3712,Z970⟩⟩,⟨⟨(R u71 Z368 71),Z1288,Z2772,(R u71 Z368 71)⟩,⟨Z583,(R (R Z1602 u96 96) u127 127),(R u126 (R u121 Z3136 121) 126),Z583⟩,⟨Z871,(R u112 Z2048 112),Z3515,Z871⟩,⟨(R (R Z1022 u92 92) u116 116),(R u63 Z2394 63),Z3767,(R (R Z1022 u92 92) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1046 u5 5),(R u112 Z2415 112),Z3780⟩,⟨(R u1 Z398 1),(R (R Z1310 u30 30) u58 58),(R u120 Z2791 120),(R u1 Z398 1)⟩,⟨(R (R Z597 u92 92) u108 108),(R u64 (R u32 Z1624 32) 64),(R u126 (R u94 Z3204 94) 126),(R (R Z597 u92 92) u108 108)⟩,⟨Z879,(R u120 (R u112 Z2057 112) 120),Z3531,Z879⟩⟩,⟨⟨(R u65 Z70 65),(R u94 Z1119 94),(R u121 Z2516 121),Z3835⟩,⟨Z469,Z1365,(R (R Z2858 u103 103) u127 127),Z469⟩,⟨(R Z675 u30 30),Z1753,Z3324,(R Z675 u30 30)⟩,⟨Z910,(R Z2140 u58 58),Z3585,Z910⟩⟩,⟨⟨Z181,Z1182,Z2594,(R (R Z3977 u60 60) u124 124)⟩,⟨Z499,Z1408,(R u57 Z2928 57),Z499⟩,⟨Z758,Z1833,Z3384,Z758⟩,⟨(R Z943 u3 3),(R Z2219 u108 108),Z3656,(R Z943 u3 3)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z1244 57),Z2657,(R (R Z4144 u60 60) u124 124)⟩,⟨(R Z541 u67 67),(R (R u94 Z1547 94) u96 96),(R u57 Z3013 57),(R Z541 u67 67)⟩,⟨(R u1 Z823 1),(R u37 Z1908 37),Z3456,(R u1 Z823 1)⟩,⟨Z995,Z2347,Z3722,Z995⟩⟩⟩,⟨⟨⟨Z35,(R Z1073 u69 69),(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3786⟩,⟨Z436,(R (R Z1314 u30 30) u58 58),(R u120 Z2795 120),Z436⟩,⟨Z605,Z1723,(R u64 (R u63 Z3215 63) 64),Z605⟩,⟨Z884,(R u57 Z2074 57),Z3563,Z884⟩⟩,⟨⟨Z153,(R u7 Z1139 7),(R u121 Z2529 121),Z3854⟩,⟨Z479,(R Z1390 u92 92),(R u120 (R Z2908 u116 116) 120),Z479⟩,⟨Z700,(R Z1760 u97 97),Z3331,Z700⟩,⟨Z916,(R (R Z2164 u108 108) u122 122),Z3594,Z916⟩⟩,⟨⟨Z186,(R u32 Z1196 32),Z2616,(R (R Z3996 u60 60) u124 124)⟩,⟨Z512,Z1461,(R u121 Z2937 121),Z512⟩,⟨(R u32 Z770 32),Z1842,Z3390,(R u32 Z770 32)⟩,⟨Z948,Z2227,Z3665,Z948⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1254 57),(R u37 Z2719 37),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z568,(R u63 (R u32 Z1560 32) 63),(R u121 Z3040 121),Z568⟩,⟨(R u65 Z840 65),(R u101 Z1934 101),Z3500,(R u65 Z840 65)⟩,⟨Z1002,(R u126 Z2361 126),Z3739,Z1002⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1080,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3810⟩,⟨Z452,(R (R Z1338 u92 92) u122 122),Z2806,Z452⟩,⟨(R Z649 u69 69),Z1729,(R u63 Z3237 63),(R Z649 u69 69)⟩,⟨Z897,(R u121 Z2096 121),Z3569,Z897⟩⟩,⟨⟨Z157,(R u71 Z1161 71),(R Z2563 u58 58),Z3875⟩,⟨Z484,(R u32 Z1395 32),(R u57 Z2920 57),Z484⟩,⟨(R u7 Z723 7),Z1773,Z3337,(R u7 Z723 7)⟩,⟨Z922,(R (R Z2169 u108 108) u122 122),Z3614,Z922⟩⟩,⟨⟨(R Z190 u67 67),(R u120 Z1212 120),(R Z2641 u116 116),(R (R Z4014 u60 60) u124 124)⟩,⟨Z520,(R u94 Z1475 94),(R u121 Z2942 121),Z520⟩,⟨Z785,(R (R Z1868 u108 108) u116 116),Z3432,Z785⟩,⟨Z958,Z2276,Z3707,Z958⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z1274 121),Z2748,(R u7 Z341 7)⟩,⟨Z572,(R u63 Z1566 63),(R u63 (R u57 Z3117 57) 63),Z572⟩,⟨Z859,(R u101 Z1940 101),Z3506,Z859⟩,⟨(R Z1019 u116 116),(R u126 (R u112 Z2371 112) 126),Z3756,(R Z1019 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1097 u30 30),(R u57 Z2497 57),Z3824⟩,⟨Z458,Z1358,(R (R Z2829 u39 39) u56 56),Z458⟩,⟨Z654,Z1749,Z3320,Z654⟩,⟨Z904,(R u121 Z2109 121),Z3575,Z904⟩⟩,⟨⟨Z161,(R u71 Z1172 71),(R (R Z2588 u116 116) u122 122),Z3886⟩,⟨Z491,(R u32 Z1400 32),(R u57 Z2924 57),Z491⟩,⟨(R u71 Z745 71),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3351,(R u71 Z745 71)⟩,⟨Z932,Z2193,Z3620,Z932⟩⟩,⟨⟨Z285,(R u120 Z1227 120),(R Z2645 u116 116),(R (R Z4047 u60 60) u124 124)⟩,⟨Z526,(R u126 (R u94 Z1536 94) 126),Z2999,Z526⟩,⟨(R u112 Z799 112),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3443,(R u112 Z799 112)⟩,⟨Z991,(R u101 Z2311 101),Z3713,Z991⟩⟩,⟨⟨Z386,Z1290,(R (R Z2777 u56 56) u62 62),Z386⟩,⟨(R Z593 u92 92),(R (R Z1603 u96 96) u127 127),(R u126 (R u121 Z3137 121) 126),(R Z593 u92 92)⟩,⟨Z873,(R u120 (R u112 Z2051 112) 120),Z3517,Z873⟩,⟨Z1023,(R u63 Z2401 63),Z3769,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1049 u5 5),(R (R Z2434 u103 103) u127 127),Z3782⟩,⟨(R u65 Z415 65),(R (R Z1311 u30 30) u58 58),(R u120 Z2792 120),(R u65 Z415 65)⟩,⟨(R (R Z598 u92 92) u108 108),(R u64 (R u32 Z1626 32) 64),(R (R u126 (R Z3205 u122 122) 126) u128 128),(R (R Z598 u92 92) u108 108)⟩,⟨Z880,Z2064,Z3534,Z880⟩⟩,⟨⟨(R u65 Z71 65),Z1125,(R u121 Z2519 121),Z3837⟩,⟨Z470,Z1367,(R u120 Z2888 120),Z470⟩,⟨(R Z677 u30 30),Z1754,Z3327,(R Z677 u30 30)⟩,⟨Z912,(R Z2141 u58 58),Z3589,Z912⟩⟩,⟨⟨Z183,(R u32 Z1184 32),Z2607,Z3980⟩,⟨Z500,(R u32 Z1411 32),(R (R u57 Z2929 57) u58 58),Z500⟩,⟨Z759,Z1834,Z3385,Z759⟩,⟨Z944,(R Z2220 u108 108),Z3658,Z944⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1245 57),Z2663,(R (R Z4155 u60 60) u124 124)⟩,⟨Z546,Z1553,(R u57 Z3014 57),Z546⟩,⟨(R u1 Z827 1),(R u37 Z1910 37),Z3458,(R u1 Z827 1)⟩,⟨Z996,(R (R Z2353 u48 48) u62 62),Z3727,Z996⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1074 u69 69),(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3789⟩,⟨Z440,(R u94 Z1319 94),(R u126 Z2796 126),Z440⟩,⟨Z609,Z1726,(R u64 (R u63 Z3219 63) 64),Z609⟩,⟨Z891,(R u57 Z2076 57),Z3564,Z891⟩⟩,⟨⟨Z154,(R u7 Z1148 7),(R Z2537 u97 97),Z3861⟩,⟨Z480,(R Z1391 u92 92),(R (R u120 Z2909 120) u128 128),Z480⟩,⟨Z705,(R Z1761 u97 97),Z3332,Z705⟩,⟨Z917,(R (R Z2166 u108 108) u122 122),Z3595,Z917⟩⟩,⟨⟨Z187,(R u32 Z1199 32),Z2618,Z3999⟩,⟨(R Z514 u3 3),Z1467,(R u121 Z2938 121),(R Z514 u3 3)⟩,⟨(R u32 Z772 32),(R (R Z1865 u108 108) u116 116),Z3424,(R u32 Z772 32)⟩,⟨Z950,Z2232,Z3666,Z950⟩⟩,⟨⟨Z334,(R u121 Z1265 121),Z2722,Z334⟩,⟨Z569,(R u63 (R u32 Z1562 32) 63),(R u121 Z3041 121),Z569⟩,⟨(R u65 Z845 65),(R u101 Z1936 101),Z3501,(R u65 Z845 65)⟩,⟨Z1008,(R u112 Z2366 112),Z3746,Z1008⟩⟩⟩,⟨⟨⟨Z61,Z1083,Z2488,Z3816⟩,⟨Z453,Z1341,(R u63 Z2817 63),Z453⟩,⟨(R Z650 u69 69),Z1730,Z3317,(R Z650 u69 69)⟩,⟨Z899,(R u121 Z2100 121),Z3570,Z899⟩⟩,⟨⟨Z158,(R u71 Z1163 71),(R Z2565 u58 58),Z3880⟩,⟨Z486,Z1396,(R u57 Z2921 57),Z486⟩,⟨(R u71 Z736 71),(R (R (R Z1787 u3 3) u33 33) u39 39),Z3338,(R u71 Z736 71)⟩,⟨Z924,Z2170,Z3615,Z924⟩⟩,⟨⟨Z261,(R u120 Z1215 120),(R Z2642 u116 116),Z4025⟩,⟨Z522,Z1499,(R u121 Z2943 121),Z522⟩,⟨(R u112 Z788 112),(R (R Z1869 u108 108) u116 116),Z3433,(R u112 Z788 112)⟩,⟨Z961,(R u37 Z2278 37),Z3708,Z961⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1276 121),Z2753,(R u71 Z365 71)⟩,⟨Z573,Z1590,(R u63 (R u57 Z3118 57) 63),Z573⟩,⟨Z864,Z1957,Z3510,Z864⟩,⟨(R (R Z1020 u92 92) u116 116),(R u126 Z2374 126),Z3757,(R (R Z1020 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1098 u30 30),(R u57 Z2499 57),Z3825⟩,⟨Z459,Z1361,(R u120 Z2833 120),Z459⟩,⟨Z656,Z1750,Z3321,Z656⟩,⟨Z905,(R Z2112 u97 97),Z3577,Z905⟩⟩,⟨⟨(R Z162 u3 3),(R u71 Z1174 71),(R (R Z2589 u116 116) u122 122),Z3941⟩,⟨Z493,Z1402,(R u57 Z2925 57),Z493⟩,⟨(R u71 Z748 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3352,(R u71 Z748 71)⟩,⟨Z935,Z2194,Z3632,Z935⟩⟩,⟨⟨(R Z298 u69 69),(R Z1229 u96 96),Z2646,(R (R Z4062 u60 60) u124 124)⟩,⟨Z529,(R u126 (R u94 Z1544 94) 126),(R u63 (R u57 Z3010 57) 63),Z529⟩,⟨(R u112 Z802 112),(R u101 Z1892 101),Z3446,(R u112 Z802 112)⟩,⟨Z992,Z2325,Z3715,Z992⟩⟩,⟨⟨Z387,Z1291,(R u126 (R u120 Z2781 120) 126),Z387⟩,⟨(R Z594 u108 108),(R u64 (R u32 Z1613 32) 64),(R u126 (R u121 Z3138 121) 126),(R Z594 u108 108)⟩,⟨Z875,(R u120 Z2053 120),Z3519,Z875⟩,⟨Z1025,(R (R Z2404 u39 39) u48 48),Z3775,Z1025⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p829714 ok829714)
