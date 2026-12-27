import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2477559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967321215016) (lf 57349) (lf 57349)) (lf 127005338443943) (lf 7315497029) (lf 8523800679)) (node (node (lf 385041) (lf 13087752250) (lf 385041) (lf 385041)) (lf 62126769446953) (lf 6107586587) (lf 3195139)) (node (node (lf 6715326495144419672198) (lf 16912449615) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974297) (lf 15772475619) (lf 3547567)) (node (lf 53330676293649) (lf 140200551833759) (lf 1941613) (lf 12080701492))) (node (node (node (lf 1409359877) (lf 139649252048936) (lf 1409359877) (lf 1409359877)) (lf 101716705222823) (lf 1712335) (lf 8523833403)) (node (node (lf 3288473609) (lf 12885590080) (lf 3288473609) (lf 3288473609)) (lf 3557187619) (lf 68725718491165) (lf 3244303)) (node (node (lf 828746454143238280) (lf 139652339056726) (lf 828746454143238280) (lf 828746454143238280)) (lf 12953542829) (lf 9003074083391570215076) (lf 3277149)) (node (lf 7084274890716363292816) (lf 811075) (lf 69826572574767) (lf 15033491552))) (node (node (node (lf 319495) (lf 16912842876) (lf 319495) (lf 319495)) (lf 837765199746654370) (lf 14698602707) (lf 16980549853)) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (lf 169328347856916) (lf 140202833862875) (lf 3277089)) (node (lf 1286173) (lf 16980025501) (lf 9076843046387410583718) (lf 3309933)) (node (lf 29139809902597) (lf 98530627489893313900199942) (lf 974899) (lf 105563317338136))) (node (node (node (lf 110511187370117) (lf 139650057355316) (lf 110511187370117) (lf 110511187370117)) (lf 7449600047) (lf 1108003719927611542) (lf 140203773386943)) (node (node (lf 99516071190675) (lf 126457259802696) (lf 99516071190675) (lf 99516071190675)) (lf 93696104730988573316399126) (lf 141302345490653) (lf 3522869)) (node (lf 6375596059) (lf 69823216705567) (lf 7047028777) (lf 3441021)) (node (lf 125906229502117) (lf 647245) (lf 2056419) (lf 98966515908636)))) (node (node (node (node (lf 9518817198302440767492) (lf 11274838056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 15906513101) (lf 17114783959)) (node (node (lf 9961593105864873607174) (lf 12482936890) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783085) (lf 14832853147) (lf 3285391)) (node (node (lf 1677910037) (lf 14362001492) (lf 1677910037) (lf 1677910037)) (lf 106115288703145) (lf 59930430971973) (lf 3195211)) (node (lf 106113677910169) (lf 1441187619047604256) (lf 13429734148749317144652) (lf 12886007872))) (node (node (node (lf 2483200005) (lf 12886310976) (lf 2483200005) (lf 2483200005)) (lf 6789194545579406164104) (lf 1712209) (lf 16980598971)) (node (node (lf 82209907429036952849055752) (lf 126456722931776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550840499) (lf 139103053766813) (lf 3211543)) (node (node (lf 32437673631771) (lf 138553498501216) (lf 32437673631771) (lf 32437673631771)) (lf 16980074677) (lf 61029942616103) (lf 3342687)) (node (lf 2885984291) (lf 1859779) (lf 140203773452463) (lf 15436144742))) (node (node (node (lf 1630343) (lf 105565196386356) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 6241820755) (lf 14093884496544902529118)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 134702591025301) (lf 140202833862815) (lf 3260711)) (node (lf 10478164982626875768844) (lf 1135009372759752860) (lf 62129454243941) (lf 3457393)) (node (lf 99517145063587) (lf 8486466157489704943750) (lf 811059) (lf 10201194520))) (node (node (node (lf 110512261177481) (lf 109963377180726) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 794711) (lf 9445881521099197104318)) (node (node (lf 99516339626117) (lf 688207) (lf 99516339626117) (lf 99516339626117)) (lf 105015642841239) (lf 1153045214564942032) (lf 3473719)) (node (lf 12819112095) (lf 140200686117051) (lf 128108474212521) (lf 3383707)) (node (lf 8412526040113757855906) (lf 1695949) (lf 1859763) (lf 13087506460)))) (node (node (node (node (lf 1204359) (lf 13892911144) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 15906611405) (lf 16577650871)) (node (node (lf 1302663) (lf 126456320278586) (lf 1302663) (lf 1302663)) (lf 106114751766673) (lf 1810525) (lf 3449251)) (node (node (lf 88520954929301) (lf 917588) (lf 88520954929301) (lf 88520954929301)) (lf 864792845361676440) (lf 13134550210374361710628) (lf 3342667)) (node (lf 106113677893785) (lf 175926222913568) (lf 139104127590573) (lf 1695751))) (node (node (node (lf 13221568645) (lf 1409103) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034123400) (lf 114912724066449) (lf 2072701)) (node (node (lf 11879587985) (lf 13422362691) (lf 11879587985) (lf 11879587985)) (lf 12282388643) (lf 139103053652125) (lf 3326231)) (node (node (lf 10404368998033204142098) (lf 138553766936676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953493677) (lf 108203214782563847118569510) (lf 3375461)) (node (lf 12013838499) (lf 55531042021381) (lf 62129856913457) (lf 17046683655))) (node (node (node (lf 40133315338245) (lf 13893009460) (lf 40133315338245) (lf 40133315338245)) (lf 11611185293) (lf 1761367) (lf 14093884494345342271550)) (node (node (lf 29139004465171) (lf 17046683715) (lf 29139004465171) (lf 29139004465171)) (lf 30239992635415) (lf 9371950412022486253726) (lf 3195179)) (node (lf 14832345229) (lf 69823350956091) (lf 7047274537) (lf 3539315)) (node (lf 125906229436579) (lf 110514274869385) (lf 2056437) (lf 123155503644696))) (node (node (node (lf 95117487743109) (lf 117659958689846) (lf 95117487743109) (lf 95117487743109)) (lf 12819226791) (lf 696393) (lf 141304359002305)) (node (node (lf 84023517438318590189256710) (lf 15033172047) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7010591510958326464662) (lf 1153045214564843680) (lf 3440955)) (node (lf 14966841503) (lf 140200686117039) (lf 8255283307) (lf 3539327)) (node (lf 56628540153895) (lf 1794255) (lf 16980549813) (lf 10469670940)))) (node (node (node (node (lf 1597603) (lf 125355600674856) (lf 1597603) (lf 1597603)) (lf 10920940892388331913224) (lf 663631) (lf 8389615723)) (node (node (lf 1695919) (lf 13087801408) (lf 1695919) (lf 1695919)) (lf 864788446912512144) (lf 53332555767837) (lf 3383707)) (node (node (lf 88520954912905) (lf 125358687682646) (lf 88520954912905) (lf 88520954912905)) (lf 11585104749883086422042) (lf 9003074085041039229124) (lf 3342673)) (node (lf 106113677861009) (lf 141300197744825) (lf 1135037413930401964) (lf 1106004))) (node (node (node (lf 13221798021) (lf 15033794656) (lf 13221798021) (lf 13221798021)) (lf 96218878664867) (lf 941365585509941392) (lf 208915598770268)) (node (node (lf 1204243) (lf 1695939) (lf 1204243) (lf 1204243)) (lf 6863008549520194945170) (lf 1826911) (lf 3326235)) (node (node (lf 981871590655615122) (lf 139653412798566) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980123821) (lf 131407143297191) (lf 3539301)) (node (lf 8338730055520019054755) (lf 125907571875973) (lf 13577312605488242360368) (lf 11543969816))) (node (node (node (lf 84122371432581) (lf 125356405981236) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 118211661586583) (lf 141304358887615)) (node (node (lf 29139004465157) (lf 13422461000) (lf 29139004465157) (lf 29139004465157)) (lf 11437512784544503578662) (lf 6510338081) (lf 3391797)) (node (lf 2214846487) (lf 69823350956079) (lf 7047258153) (lf 3219847)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 2056439) (lf 138548666662936))) (node (node (node (lf 112711552966797) (lf 12214730806) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622121) (lf 598041) (lf 141304291885248)) (node (node (lf 118208171548823) (lf 15435874383) (lf 118208171548823) (lf 118208171548823)) (lf 9076653869361651826838) (lf 106993846205060452603936802) (lf 3408193)) (node (lf 53330676293663) (lf 140200551866551) (lf 16040943843) (lf 11274616839)) (node (lf 96218610196643) (lf 1925339) (lf 1040503) (lf 126454307012636))))) (node (node (node (node (node (lf 155653) (lf 100066832859176) (lf 155653) (lf 155653)) (lf 127005875314855) (lf 7315628109) (lf 8523800631)) (node (node (lf 647185) (lf 109963645616186) (lf 647185) (lf 647185)) (lf 62126769446929) (lf 14967087323) (lf 3219847)) (node (node (lf 7895918115861830975622) (lf 16913129596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719529) (lf 15504007331) (lf 3227973)) (node (lf 87046200935750735069642768) (lf 7084410014100092207262) (lf 68727060930667) (lf 12214255623))) (node (node (node (lf 2483101701) (lf 12081004596) (lf 2483101701) (lf 2483101701)) (lf 97318121824393) (lf 1695943) (lf 17114833147)) (node (node (lf 5435957257) (lf 117660629778496) (lf 5435957257) (lf 5435957257)) (lf 3557187603) (lf 105180088500219139439820828) (lf 3260687)) (node (node (lf 828750302635278472) (lf 125359358771296) (lf 828750302635278472) (lf 828750302635278472)) (lf 16980123835) (lf 9003074085041038983332) (lf 3211615)) (node (lf 8265006124671624773776) (lf 1614019) (lf 69826438291503) (lf 15301640199))) (node (node (node (lf 1122439) (lf 17047060606) (lf 1122439) (lf 1122439)) (lf 1053944579064422562) (lf 14430134419) (lf 16980484317)) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (lf 1387137825643986964) (lf 123710025195679) (lf 3178789)) (node (lf 51129505521691) (lf 16979959965) (lf 9076870068535266164902) (lf 3285391)) (node (lf 55528894308389) (lf 127008023060679) (lf 1007715) (lf 10201096216))) (node (node (node (lf 110512261111941) (lf 102266795671606) (lf 110512261111941) (lf 110512261111941)) (lf 11879702699) (lf 1108007568553853078) (lf 9445881521099734106334)) (node (node (lf 86321931657349) (lf 13422690376) (lf 86321931657349) (lf 86321931657349)) (lf 105015777091751) (lf 123710025113761) (lf 3359031)) (node (lf 6375596055) (lf 106115691405495) (lf 128108608659657) (lf 3473789)) (node (lf 125905692565637) (lf 745551) (lf 2056403) (lf 100066027552796)))) (node (node (node (node (lf 1106053) (lf 13087604776) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 14832738501) (lf 17114783927)) (node (node (lf 1187975) (lf 117660227125306) (lf 1187975) (lf 1187975)) (lf 106114751783081) (lf 14967070931) (lf 3318163)) (node (node (lf 2214797335) (lf 15033172052) (lf 2214797335) (lf 2214797335)) (lf 106115288703129) (lf 59930162274341) (lf 3244363)) (node (lf 123705863954585) (lf 175926223028272) (lf 139104127639781) (lf 1597575))) (node (node (node (lf 4630814725) (lf 1409091) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034123428) (lf 101553901350691461298487368) (lf 17114816747)) (node (node (lf 10805715081) (lf 12885819456) (lf 10805715081) (lf 10805715081)) (lf 12148170915) (lf 139103322218701) (lf 3227927)) (node (node (lf 32437539397651) (lf 139653010145376) (lf 32437539397651) (lf 32437539397651)) (lf 12550774941) (lf 108203214782563847118798918) (lf 3408225)) (node (lf 6644080675) (lf 1613893) (lf 1076488969238724782) (lf 917511))) (node (node (node (lf 1122313) (lf 13087703092) (lf 1122313) (lf 1122313)) (lf 15906218155) (lf 5704933397) (lf 14093884496544902529086)) (node (node (lf 12013723795) (lf 15436636262) (lf 12013723795) (lf 12013723795)) (lf 12148056213) (lf 140202699612375) (lf 3309863)) (node (lf 10805813403) (lf 1564735) (lf 7047274597) (lf 3482023)) (node (lf 125905424130211) (lf 1646665) (lf 679987) (lf 13892780056))) (node (node (node (lf 110512261243017) (lf 12214460470) (lf 110512261243017) (lf 110512261243017)) (lf 11745452199) (lf 712777) (lf 9445881518900173848766)) (node (node (lf 810733704834072708) (lf 1695828) (lf 810733704834072708) (lf 810733704834072708)) (lf 100617327796375) (lf 1013431976714698912) (lf 3522871)) (node (lf 14966595743) (lf 106115691372719) (lf 128108541542600) (lf 3408255)) (node (lf 8412526040113556504708) (lf 1679555) (lf 1728691) (lf 109961632350236)))) (node (node (node (node (lf 1335431) (lf 11274977320) (lf 1335431) (lf 1335431)) (lf 57727649128487) (lf 14832738445) (lf 966760)) (node (node (lf 1433735) (lf 12483166266) (lf 1433735) (lf 1433735)) (lf 106114751733905) (lf 68725987057755) (lf 3482023)) (node (node (lf 84122774184073) (lf 16912449620) (lf 84122774184073) (lf 84122774184073)) (lf 1531963) (lf 130307766132963) (lf 3178833)) (node (lf 123705863938201) (lf 12953575601) (lf 130307497500845) (lf 1105999))) (node (node (node (lf 11074117765) (lf 1695916) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034107016) (lf 123709085556881) (lf 1711436586065690716)) (node (node (lf 14027071633) (lf 13423370312) (lf 14027071633) (lf 14027071633)) (lf 12282388627) (lf 1135030266232520860) (lf 3195163)) (node (node (lf 10404369013426501148690) (lf 139653278580836) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953493661) (lf 131407277777123) (lf 3391845)) (node (lf 11476983971) (lf 97926090784102505085681668) (lf 62129722695729) (lf 17046757502))) (node (node (node (lf 40134926016521) (lf 12080283700) (lf 40134926016521) (lf 40134926016521)) (lf 8707655931444491223180) (lf 5839052823) (lf 141304358985967)) (node (node (lf 46732801122323) (lf 17047249022) (lf 46732801122323) (lf 46732801122323)) (lf 34638307581975) (lf 1843297) (lf 3244331)) (node (lf 8117288054694580748428) (lf 35738356211759) (lf 7584161893) (lf 3252619)) (node (lf 99517413531813) (lf 114912455614601) (lf 2007267) (lf 125354526933016))) (node (node (node (lf 112709673787525) (lf 123157516910646) (lf 112709673787525) (lf 112709673787525)) (lf 16040452263) (lf 696345) (lf 141304358772929)) (node (node (lf 100615582834835) (lf 15034081376) (lf 100615582834835) (lf 100615582834835)) (lf 9076653869361651925158) (lf 1153045214430625952) (lf 3522875)) (node (lf 8191210140627843104918) (lf 140200686117023) (lf 7315742763) (lf 10200743943)) (node (lf 56628540137507) (lf 1925327) (lf 16443547829) (lf 117658213859356)))) (node (node (node (node (lf 873787397950718084) (lf 126455112319016) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335525) (lf 647239) (lf 8389615707)) (node (node (lf 927837191354318982) (lf 109964048269376) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466419) (lf 68725987057693) (lf 3227913)) (node (node (lf 6789122479188201341064) (lf 126458199326806) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819325099) (lf 9003074085041039229092) (lf 3391829)) (node (lf 123705863905425) (lf 141300197744817) (lf 1957999) (lf 14362001415))) (node (node (node (lf 7231862348606289805445) (lf 15302230116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 102815948431523) (lf 1008921229322190992) (lf 141304224768237)) (node (node (lf 1543675923) (lf 688195) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 69825498701855) (lf 3391773)) (node (node (lf 981886983952629915) (lf 16912449648) (lf 981886983952629915) (lf 981886983952629915)) (lf 16980123805) (lf 9076870068535266394310) (lf 3359079)) (node (lf 1351717) (lf 918844288368394372) (lf 13577312604388730732592) (lf 98966247473176))) (node (node (node (lf 92918464454789) (lf 126455917625396) (lf 92918464454789) (lf 92918464454789)) (lf 3154468903) (lf 1108007568553951430) (lf 141304358756543)) (node (node (lf 46732801187861) (lf 117661166649416) (lf 46732801187861) (lf 46732801187861)) (lf 11437512784544503578646) (lf 6510321697) (lf 3424565)) (node (lf 4228128799) (lf 69823350956063) (lf 57731139051561) (lf 3375485)) (node (lf 125906229469349) (lf 1044945627757707400) (lf 2023651) (lf 139648178307096))) (node (node (node (lf 774704907479523460) (lf 138550679928886) (lf 774704907479523460) (lf 774704907479523460)) (lf 62125695688745) (lf 6376104027) (lf 141304157438144)) (node (node (lf 118209782161559) (lf 15436734566) (lf 118209782161559) (lf 118209782161559)) (lf 9076653868811560468630) (lf 15504023779) (lf 3440961)) (node (lf 35736342732825) (lf 140200551866543) (lf 16846282987) (lf 11275395112)) (node (lf 100616656707747) (lf 1053962173398220994) (lf 974951) (lf 10469900316))))) (node (node (node (node (node (lf 286725) (lf 102265856147496) (lf 286725) (lf 286725)) (lf 127005875298467) (lf 14027432133) (lf 7986798647)) (node (node (lf 647199) (lf 12482895930) (lf 647199) (lf 647199)) (lf 11216124826914795094032) (lf 14832853203) (lf 3227907)) (node (node (lf 7896026205551422750854) (lf 17046683727) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719513) (lf 1876069) (lf 3260743)) (node (lf 88521357631641) (lf 9371810785588751483038) (lf 68727060930661) (lf 12214919222))) (node (node (node (lf 4630585349) (lf 12215222326) (lf 4630585349) (lf 4630585349)) (lf 101716168335497) (lf 1827023) (lf 16980599019)) (node (node (lf 3288604689) (lf 123158187999296) (lf 3288604689) (lf 3288604689)) (lf 3959873587) (lf 139103322218715) (lf 3326223)) (node (node (lf 828750302635262088) (lf 126458870415456) (lf 828750302635262088) (lf 828750302635262088)) (lf 12550840493) (lf 1892455) (lf 3244383)) (node (lf 1335331) (lf 1630403) (lf 140203773485287) (lf 15301927012))) (node (node (node (lf 1237127) (lf 100067638165556) (lf 1237127) (lf 1237127)) (lf 11879686315) (lf 14698569875) (lf 9445872513900345131228)) (node (node (lf 12013707411) (lf 15301640259) (lf 12013707411) (lf 12013707411)) (lf 1387137825643986964) (lf 140202833862871) (lf 3211559)) (node (lf 51129237069837) (lf 1135012671697354908) (lf 9076870067985174806694) (lf 3375473)) (node (lf 10773348921001831055364) (lf 7896134315035445444742) (lf 1007699) (lf 13087473688))) (node (node (node (lf 92919001391241) (lf 105565330604086) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 9076798001593970114710) (lf 9445881521099734106302)) (node (node (lf 99516339658901) (lf 138551887888456) (lf 99516339658901) (lf 99516339658901)) (lf 101717107859607) (lf 141302345474257) (lf 3408183)) (node (lf 10805829787) (lf 106115691405487) (lf 128108608659625) (lf 3539325)) (node (lf 125906229436549) (lf 876623) (lf 2056371) (lf 102265050841116)))) (node (node (node (node (lf 1335429) (lf 109962437656616) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 15906480325) (lf 16577781975)) (node (node (lf 1302673) (lf 123157785346106) (lf 1302673) (lf 1302673)) (lf 106114751766697) (lf 16846151899) (lf 3350935)) (node (node (lf 2214797333) (lf 15301640276) (lf 2214797333) (lf 2214797333)) (lf 101716973658265) (lf 13134568226422340206660) (lf 3260747)) (node (lf 123708011454623) (lf 175926223028256) (lf 130307900350637) (lf 13422362631))) (node (node (node (lf 10000343173) (lf 1597612) (lf 10000343173) (lf 10000343173)) (lf 8560081976655523119240) (lf 101553310987325458780586000) (lf 17114816731)) (node (node (lf 11879456905) (lf 138551351017536) (lf 11879456905) (lf 11879456905)) (lf 12148170899) (lf 123709890863261) (lf 3277079)) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (lf 16980074669) (lf 108203214782563847118798886) (lf 3514795)) (node (lf 2886000675) (lf 55531042054213) (lf 1144045712696787118) (lf 1106032))) (node (node (node (lf 13745036271621) (lf 109963242962996) (lf 13745036271621) (lf 13745036271621)) (lf 11879686309) (lf 6241820693) (lf 14093884496544902398014)) (node (node (lf 7748434236364146507923) (lf 917571) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9002839869819446395028) (lf 140202699579551) (lf 3457321)) (node (lf 14832378013) (lf 35738356244535) (lf 7584161895) (lf 3359091)) (node (lf 99517413499043) (lf 114912455614661) (lf 13651140118577370775602) (lf 10201235480))) (node (node (node (lf 7379382255801213173892) (lf 13893025846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226795) (lf 712729) (lf 9408965512754617893054)) (node (node (lf 1237015) (lf 14362001487) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 1153045214564941984) (lf 3359035)) (node (lf 10671579287) (lf 106115691372703) (lf 7449976939) (lf 3441023)) (node (lf 8412526040113757855876) (lf 1794253) (lf 9224480056518695862450) (lf 10469629980)))) (node (node (node (node (lf 1335443) (lf 117659019165736) (lf 1335443) (lf 1335443)) (lf 10920940892388331929636) (lf 8707854109071898083468) (lf 2056315)) (node (node (lf 1433759) (lf 139650460008506) (lf 1433759) (lf 1433759)) (lf 797232803100295312) (lf 68725718605909) (lf 3514795)) (node (node (lf 88520954929289) (lf 17046683732) (lf 88520954929289) (lf 88520954929289)) (lf 11585104751532957909034) (lf 125909316706469) (lf 3211601)) (node (lf 123705863938193) (lf 12953575585) (lf 139104127393965) (lf 1695879))) (node (node (node (lf 11074183301) (lf 1409108) (lf 11074183301) (lf 11074183301)) (lf 1400875) (lf 123709085524113) (lf 208915598884972)) (node (node (lf 14027202705) (lf 1695811) (lf 14027202705) (lf 14027202705)) (lf 12550824099) (lf 1135028616763637916) (lf 3244315)) (node (node (lf 102814874558611) (lf 15435956326) (lf 102814874558611) (lf 102814874558611)) (lf 16980123829) (lf 131407277777095) (lf 3424613)) (node (lf 12013854883) (lf 125907840344261) (lf 13577312605488510992464) (lf 85772107743256))) (node (node (node (lf 40134926082057) (lf 117659824472116) (lf 40134926082057) (lf 40134926082057)) (lf 3288719403) (lf 122609976631495) (lf 141304358985919)) (node (node (lf 29139004497941) (lf 13422420040) (lf 29139004497941) (lf 29139004497941)) (lf 65424633159703) (lf 6510338141) (lf 3178801)) (node (lf 1302559) (lf 35738356211743) (lf 62129454227497) (lf 3449251)) (node (lf 95119098552453) (lf 1044949476249747652) (lf 2007251) (lf 126454038577176))) (node (node (node (lf 95118293082253) (lf 125356540198966) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 794697) (lf 141304224555201)) (node (node (lf 118207768879251) (lf 15301640271) (lf 118207768879251) (lf 118207768879251)) (lf 9076653869361651925142) (lf 1859683) (lf 3350935)) (node (lf 1318945) (lf 105015911309487) (lf 7449960491) (lf 10201653272)) (node (lf 88858040197222780681601030) (lf 1794243) (lf 138554908639412) (lf 123155772080156)))) (node (node (node (node (lf 1089541) (lf 11275206696) (lf 1089541) (lf 1089541)) (lf 92919941079177) (lf 778319) (lf 8389615675)) (node (node (lf 1187857) (lf 12885549120) (lf 1187857) (lf 1187857)) (lf 3691421747) (lf 68725718556749) (lf 3162383)) (node (node (lf 720660063086346376) (lf 14362214486) (lf 720660063086346376) (lf 720660063086346376)) (lf 9224227823600260169882) (lf 8707908163813707907236) (lf 3424597)) (node (lf 123708011454617) (lf 9445602264933327044768) (lf 69826572574827) (lf 14362402902))) (node (node (node (lf 73735) (lf 15436447846) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 1728595) (lf 17249050875)) (node (node (lf 1812111379) (lf 1597524) (lf 1812111379) (lf 1812111379)) (lf 1387137825643986964) (lf 105784551419033653416149022) (lf 3440925)) (node (node (lf 981886983818403986) (lf 17046683760) (lf 981886983818403986) (lf 981886983818403986)) (lf 12148121757) (lf 9076870068535266394278) (lf 3457383)) (node (lf 29139809902627) (lf 1026932878448541828) (lf 1007735) (lf 100065759117336))) (node (node (node (lf 110510650499205) (lf 12080513076) (lf 110510650499205) (lf 110510650499205)) (lf 7449468971) (lf 999917328870719638) (lf 140204578824415)) (node (node (lf 46732801122309) (lf 123158724870216) (lf 46732801122309) (lf 46732801122309)) (lf 11437512780695877238806) (lf 12986944728738600452128) (lf 3473717)) (node (lf 6375612447) (lf 69823216705591) (lf 7584161865) (lf 3391869)) (node (lf 125905424130181) (lf 1044949476249747592) (lf 2023635) (lf 92369446043676))) (node (node (node (lf 918820095555379332) (lf 139650191573046) (lf 918820095555379332) (lf 918820095555379332)) (lf 62126769446959) (lf 6241869851) (lf 3162371)) (node (node (lf 118209782145171) (lf 917583) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719541) (lf 15772459235) (lf 3506497)) (node (lf 35736342732817) (lf 140200551866527) (lf 16040943787) (lf 1409031)) (node (lf 127004935774371) (lf 1679437) (lf 974935) (lf 139648446742556))))) (node (node (node (node (node (lf 548869) (lf 105564391079976) (lf 548869) (lf 548869)) (lf 127005875364007) (lf 14832771277) (lf 17114783975)) (node (node (lf 647215) (lf 13893058618) (lf 647215) (lf 647215)) (lf 97318524526761) (lf 16846135515) (lf 3252619)) (node (node (lf 1253401) (lf 17047347326) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 59930430972003) (lf 3162443)) (node (lf 123705863954589) (lf 1581121) (lf 68727060930637) (lf 12483354682))) (node (node (node (lf 2483134469) (lf 12483657786) (lf 2483134469) (lf 2483134469)) (lf 128104447385737) (lf 1958095) (lf 16980599003)) (node (node (lf 5436088337) (lf 125357211287616) (lf 5436088337) (lf 5436088337)) (lf 12282405043) (lf 123709890977949) (lf 3490065)) (node (node (lf 1269787) (lf 15033303136) (lf 1269787) (lf 1269787)) (lf 12550840477) (lf 61029942616163) (lf 3318163)) (node (lf 2617548835) (lf 1728707) (lf 131407411994799) (lf 15435874311))) (node (node (node (lf 1368199) (lf 102266661453876) (lf 1368199) (lf 1368199)) (lf 130304007577771) (lf 981902380672499858) (lf 2089087)) (node (node (lf 14161191059) (lf 15302418532) (lf 14161191059) (lf 14161191059)) (lf 169328347742228) (lf 123710025162911) (lf 3227943)) (node (lf 10477894764999764770828) (lf 1135012671697289372) (lf 1908841) (lf 3408241)) (node (lf 95119098552483) (lf 8486430125394151096454) (lf 1007667) (lf 109961363914776))) (node (node (node (lf 110511187435657) (lf 13087719478) (lf 110511187435657) (lf 110511187435657)) (lf 12819243183) (lf 712789) (lf 9445881521099733975230)) (node (node (lf 99516071190661) (lf 139651399532616) (lf 99516071190661) (lf 99516071190661)) (lf 105015642841255) (lf 141302345474209) (lf 3424567)) (node (lf 10805829783) (lf 106115691405471) (lf 128108608430249) (lf 3359103)) (node (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 1859795) (lf 105563585773596)))) (node (node (node (node (lf 1597573) (lf 11274936360) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 13758931085) (lf 16577781943)) (node (node (lf 1433745) (lf 125356808634426) (lf 1433745) (lf 1433745)) (lf 97318390276241) (lf 9224371956933029675162) (lf 3416479)) (node (node (lf 2214797321) (lf 15435874388) (lf 2214797321) (lf 2214797321)) (lf 106115288604825) (lf 13134568226422340206628) (lf 3293515)) (node (lf 88521223381137) (lf 1441187619047604256) (lf 139104127590605) (lf 13422878792))) (node (node (node (lf 11074084997) (lf 13423181896) (lf 11074084997) (lf 11074084997)) (lf 8560118005452542083208) (lf 123709085556937) (lf 17114816699)) (node (node (lf 14026940553) (lf 139650862661696) (lf 14026940553) (lf 14026940553)) (lf 12550856883) (lf 139103322218653) (lf 3293463)) (node (node (lf 10404224882845128286226) (lf 15301738596) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16980074653) (lf 108203214755541699262988326) (lf 3309923)) (node (lf 11208532131) (lf 55531042086981) (lf 62129856946281) (lf 16912539772))) (node (node (node (lf 22541129293829) (lf 12080242740) (lf 22541129293829) (lf 22541129293829)) (lf 15906250925) (lf 12544200348022960848916) (lf 14093884496544365527102)) (node (node (lf 1220629) (lf 1597552) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 9371954918371161129118) (lf 3522857)) (node (lf 14832345237) (lf 35738356244511) (lf 7047274569) (lf 3424627)) (node (lf 125905692565667) (lf 128106595147973) (lf 2023669) (lf 117657945423896))) (node (node (node (lf 86321394720901) (lf 12214501430) (lf 86321394720901) (lf 86321394720901)) (lf 16040452267) (lf 794709) (lf 141304359002337)) (node (node (lf 84022336846697872777953286) (lf 14362992726) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 135802505322663) (lf 9445746397716005126304) (lf 3391803)) (node (lf 12819095703) (lf 140200686117047) (lf 7315742819) (lf 3473791)) (node (lf 1368103) (lf 1925325) (lf 16980549861) (lf 13892812828)))) (node (node (node (node (lf 1597587) (lf 123156577386536) (lf 1597587) (lf 1597587)) (lf 10920940892388331929608) (lf 1695823) (lf 8523849851)) (node (node (lf 1695903) (lf 12885450816) (lf 1695903) (lf 1695903)) (lf 864788446912544912) (lf 68725718605853) (lf 3547567)) (node (node (lf 101715631349911) (lf 123159664394326) (lf 101715631349911) (lf 101715631349911)) (lf 11585104751532957909018) (lf 134705543946405) (lf 3244369)) (node (lf 123708011454621) (lf 106115691389105) (lf 1135037413930598604) (lf 688135))) (node (node (node (lf 13221666949) (lf 14362706006) (lf 13221666949) (lf 13221666949)) (lf 1342130966160039970) (lf 1008921229322191048) (lf 208915598884956)) (node (node (lf 7674638256168252833928) (lf 1597519) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 1135030266232406172) (lf 3293467)) (node (node (lf 120407060603027) (lf 138553901154406) (lf 120407060603027) (lf 120407060603027)) (lf 12953428125) (lf 131407277777063) (lf 3457381)) (node (lf 12013887651) (lf 112713432342661) (lf 13577312605488510992432) (lf 92369177608216))) (node (node (node (lf 79791760533807327459983364) (lf 123157382692916) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719399) (lf 122609976631447) (lf 141304358887647)) (node (node (lf 46732801155093) (lf 13893173320) (lf 46732801155093) (lf 46732801155093)) (lf 11437260579116744491030) (lf 53332690051105) (lf 3375413)) (node (lf 2214846491) (lf 69823350956087) (lf 7047258185) (lf 3187075)) (node (lf 125905692598437) (lf 936859236700815496) (lf 2007219) (lf 10201464856))) (node (node (node (lf 95118293049477) (lf 126456051843126) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 794649) (lf 141304291885280)) (node (node (lf 100615985504407) (lf 15302516836) (lf 100615985504407) (lf 100615985504407)) (lf 9076626847213796245654) (lf 6913040483) (lf 3375425)) (node (lf 35736342749213) (lf 105015911309471) (lf 16040960235) (lf 10470088732)) (node (lf 88859811084653856798556166) (lf 1925315) (lf 2023543) (lf 125354795368476)))) (node (node (node (node (lf 872488965) (lf 138549740404776) (lf 872488965) (lf 872488965)) (lf 128104447402149) (lf 909391) (lf 8523833435)) (node (node (lf 2214731785) (lf 13893107776) (lf 2214731785) (lf 2214731785)) (lf 3959857203) (lf 68725718556701) (lf 3211535)) (node (node (lf 828750302635278484) (lf 138552827412566) (lf 828750302635278484) (lf 828750302635278484)) (lf 12953542837) (lf 9003056068993060733092) (lf 3490133)) (node (lf 123708011454609) (lf 565315) (lf 69826572574823) (lf 15033171975))) (node (node (node (lf 188423) (lf 1409136) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 5839167571) (lf 16980599021)) (node (node (lf 1812127763) (lf 14362001475) (lf 1812127763) (lf 1812127763)) (lf 169328347856932) (lf 123710025195735) (lf 3178785)) (node (node (lf 981886983952621714) (lf 139654889193596) (lf 981886983952621714) (lf 981886983952621714)) (lf 16980025517) (lf 8781695141208057757862) (lf 3178861)) (node (lf 55528894275619) (lf 1630279) (lf 974947) (lf 102264782405656))) (node (node (node (lf 92919001325701) (lf 138550545711156) (lf 92919001325701) (lf 92919001325701)) (lf 4228243495) (lf 1108007568553951382) (lf 140204578693311)) (node (node (lf 86321931657363) (lf 125357748158536) (lf 86321931657363) (lf 86321931657363)) (lf 11437512784544503480342) (lf 123710025212113) (lf 3506485)) (node (lf 2080595991) (lf 69823216705583) (lf 7584161833) (lf 3416479)) (node (lf 99517413499013) (lf 1044949476249731208) (lf 2023603) (lf 11544002588))) (node (node (node (lf 253969) (lf 105565599039546) (lf 253969) (lf 253969)) (lf 35737416572945) (lf 6376087579) (lf 3187075)) (node (node (lf 118209782210711) (lf 1695856) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974313) (lf 15369789603) (lf 3522881)) (node (lf 53330676293661) (lf 140200551833775) (lf 9224444023324234498218) (lf 1409159)) (node (lf 100617059377319) (lf 5436448837) (lf 974903) (lf 11544100904))))))
set_option maxRecDepth 524288 in
private def p2477559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9944f449b981da014402589b914222362510c5ff0c252846187846f136a2372502c29d0585273e27b854b0a2126e64fc80ed013e014404e80230042009400f804b003a285c4dc8567140a266c3d689fb0f51266e2b38569144e0c3c4da828d133628440fd88bd1386006c0c4836d05660e7417a83390c1619da4cdc30f051a273c11488bd1442270c4cd836d05e1289e1878a07142328844864a05861e26d419c8a1093b711bc3d049b9861e0a341198231008e26e44ed8a05140608045104a258036288e1d183a507b52886437890f143f0a7427b854b0586258c28849b9851a0c3c11880470466075c4dc8a04943b17fc50dc29d05b128661f488b90842108c1de83d893730c3c11889b514060804237892510e60a7416186dd0e9626e427b854b0e6e144250bc30f136a0cc450ac857142711bc4294499813e008c0108025003e12621b3c3670135284624c89fd093e24a2503c1ff140e0dac507c5df05f128361338a0b82d2026a504c3a3074a0fac45c843b07ad281e1b582f0940b048c0c489ff0135280e14581ff0461280634986dc93ff108421183dc893312644fec1490d7a1a4436d871d058a172c22749f981da012c4fc49fb8bf627124fcc9b11051278e145809a93630c3c4da875d90721abe2378834849b1d1c3af8732800b0934002468b8d161aba364c3dd07b610141de42d58bce17a427f801b01c20332002c04f102601fc040804d009e07d416a80050006000440e86130a9a07dc36486890d5a0e2623380f085a726bc4dd82d188de204a126c07f0102013402781f505a20b5416981ef0142027c02880230042012c126838913c627943dd87b903a61f1c3e985690be61f5c1c786f90d1e1d74309854d0faa13ec28d85810b221f644d889f5893e18e24f1c0210046027c050807f0102013402781f505a60b441c482d503de03b4028804b13ea278c4f088e293c7278c2b389e112a624d24f1c9e3061a27de4f0885c93d7182422f49e3845e27844f5882d0efe278c41149f5809607bc0108023013e028403f8081009a013c0fa82d305a20e2416a8051000a000c0008613138e07dc36486890d5a03c423389b0849b012c0268051009e07bc03f808103ea0b5412687c70f721f0414689df13e727943e949f188d203c24f2c9e10fad27462a385670a2213dc3ea424d80960274026804f01da07bc03f808103ea0b5400e89e513a2093418789ef915627862a9861293ab0f0c2a0424d849a274e2a38612849b0aec117823113a6093441449d3851a27824e8c04b0042008c04e804d00a2013c07681ef00fe02040fa82d113ca0b0c36d86910d7a2754261c04b013a014407689cf024e027c010801f13a215a44e9830f113e1e2441481d7045a0a1c04d84c3029127b635487590d65274e2b4822f0462075c3bf883313a620a24f2c9e50f721f044f787ba93cb27944f649ef851a074c184822893db272c41a88a1051a08a40e9885293d7074c42e49e18a0a050441489e103d60054075812093cb272c4f289eb03a621242378123033a215a4f5c229051a0a1c44f878913d3026c4f3c46f0246062c45249e5939620a4411882d0efe27844f1c4b101c204824f0c8330efe274c11449df83ae15a4116438987120af44eec6d50df1273e4ea89cf13b724344ecc1d71069273e4e78569045e275e18788a093ab226c46f882f061e0a340eb822893a70a2c04d818902452746453830f08de26e2368c7590da1130e44f88990922127c24c88ad114a17bc2c8851b0a4617842f384fd076a0fec261848e939f229c41d830f139d26c63e688d91362214a4e7c28d045125de4bb86ba938f27444e789c693a3151c117830d0a9a21724e7c9cf10b2075c41149cf935a27360e9883a93970c341878848939322f400d49c7909a076c46f49c58a9a184a4e1c79911d6026a4e0c7550e6926fe4408787003526f618789b4937726cc09149b9824626de453819d124526d60ce81229367201c0ce8816936324344d68812935f0c2c1868806935b15a418681db045d07d60028003000203bc0fa86ad0e861b224d5c7670c951d163b487448d3f02241f3869f0eb21c224d4c9730721269e4b88746932b26943a246eb932a1d9a34bc6970dd526963b48766934713ec2b2853c93430ab4155801a933f05ec1c8499d897219224cdc1b113330acc00d49978eda1b9e3aa86e6932b1da437b4993895a129c1fd499188da236a4c7c6970dc126362e686370e9a262e3b4875a9313127c31b498788ce23624c2c19b0135260e3a685cc9303181429685c905b91a96044868d0d4925fe0c6819f013525f64ab876092f70a7c160497992e60e324bbc75f0df125d631b89738df225c63af875c92df17ec309496d8e621da439d496b8dee25a63b486e292cf002404486810eb21a7a342c0090d0e1a124b2c50f12c71b744b0c74b0e6d257e14e82c08dff1a5c37f495d894a12ac1fd495b80120f9c34287530e1525661fc84b492af1a4436d49558c3a18d24a9c54b0c251b563af86d8850b0224142869d0eae1b524a8c62b0c5a0fea0c3c195030e026a258c1c903b2006a1fbc3f7003512a625484b107f525364a6894f88d211d446d494d922e11ac46e494b921211a4485494990ee153443c4947928a24b42a6892e928b154c2a58934928721d42a988789283038407381c90035) (q (ReplayFast.packedGroup 6 0x3b402581230242001404e801d144627fc2b587810fc2037c0c2801b0136130c4114389825e1acc34186a9071128b64d2875a94570dc41b9809a8e8b08c40d782328e771d1439d4a2786c60bd250fc191114128660ff809a9367064c0914977839608ba169c4c508c50016027804d000a1edc076804b12ee0b4c002804f003a012c0768051101a01343db8977136620724fec4fb0a3126ce4038141102611bc4d989bb023a0c140758803018e17fc309854d103626e44fcc467102927de4f0881893e707844f2c5910a3525de02780050ad6200402780050042027c40980a1003e25da4d0c5fb0bfa206c1e1881492ef1cc440f88bd867e1ffa398c49f072225dc0a446ad8ebe1aea099c60b07020bd2002c005009a008404f81330f9a1ab43dd80a1003e1cc43dc475d8bf617f43ea83c30f9d1cce101822e8e630e4437c868f0d76052424f8705867e1f62356c56b0265001609980050ad7028404f8023004214be163896d0db1138e311864488a724ec49e86230b2217bc32243c18c0e199a093c977072100160028051009a020c03f8023004a001c0018001024e151c271884d0ace15a442d88590bf613dc28887310d321cec297845301e20f0435687430e09138e093854700a2138c3c7856712de1ea2271c12701da014404e804b003a138c45988d711b211bc46e826393420c3409181210316038404d801b096207e41148263037213fc281856a89c7012c076830d024e15a42b38547013a007409187330eba0e8c1d283a7117a28241eb84e308ba119c460475d861a048c09080e103a6006c16a875d13ca11bc4b7890e93cb25bc492475d8316289c04d4733905a03b4025830d02460094011809f014204cc09385690eba062c09080e10a8e027400e89a1003612c441d82d5013607e41148263037213d4288873312db1a3c37c839085ab0fa42108423077a0f5a093c05100960074093878b008e01243c0878f135a1b22093c0ed00a20274025801d024e213410dc30d11ae22cc091812101c2006c25888d9045e11bc0fc89e511b9049e00280ed00a2027401180250096007410d812712da0b524e3c62f063925b6183884512da17fc4fb496d860e21142ff885102822164429846f10ae25b411082870136062c08e80eb018e119c3098855138e26e442d496d90a621142ff885113be21744b6809b0316047407580c7002a08344dc89ef88ce21524dcc3c30c1a11824b6c201138a216a03ec07d04a50b5609182d510b2214442588530d9211bc1df88570316026c143823103fe080442289b910b50b5642881d70466214c143846f0136062c42b4127824e0b5224cc5fd0c250b5618681d30466288c4b682d50931086e10d830d1045086e00e804b004a008c04e80ed000a086c411896d8a0a2864091812101c2288c258801b045e07e44b689e58316026a4b6c50500361b240fd81fd077e2794237890f0bf625b24f2c873124a26e62ff896d8a9613dc4e7896d0a5d086e09980ed013a012c4118387043612644d68265052d126647b890d08de248c09181210316126404d8265045d250630e863685ab17cc16a824f0a35171622785c50c6d14b629c866c893321644638940843708c402382330242038451184b0826700140768051009a008c0108025003a086c3e387c50eea1f044dc81330a8e159c2b487d70faa1f4c2fd84f7139e1cc439b86990d261cec36e852d140a167c3de87db06060dbc30582f905ea07ec4cc4133809a086c3e089ef02660c0c3de85ff0932075c4f94499809a086c3e6804b009a086c3e089ef051a08b409983030f7a17fc002802100460274076812713720a7450286d70d321b8c16c834b0f961dd424c87d10fae279404d818d02e6131c4fc49e5840227143ea4133809a086c3e089ef051a012c0128021004626e41188233035e075c3e989fd13ca1ef4101813293cb17fc4f24133809a1dd404f807f00460084012801f000600043ea820d139e0b3c39a873701de1a4434986a90d7a1b743418149058a1acc23e829f026527f650182010f7a287c3ea49f988ce1f3a4f7c04d04361ee24dcc7c10f760cc43dc4309861226e24f3c74b0ec526e63dc828d03a608ca10dc00501da014404e802300420094025801d13f226e444d80c5060e272c4328a050dba1a4c39b821b0ace15a445489cf114d086e4dc821b1141130e0e3828703f208b210dc01d009600940108023013a03b409389f91372014444d8005018a0c1c43285ff13960a7450286d70d321b8c16c834b0f12227c23788a50436026c0c58173098e103e23388a284370074025801f004a0084011809d013e03b44fc89b900a2226c00280c51396050414384c3043628ac13588a713fa127c45685ef0b22094c291840f00f9130e4fc80511372226c0128021003a012c011809d01da001406289cb060e219450286db0d221af42ff89ef0985031651489e70a8e159c2b488ab1152229c27b85fb139e1cc439b86990d261cec36e852d0b3e22bc5028865018a22824f4c1fb05620bda062c2bb0f12227c0a0846f114a048c090818b01d6031404d8a2b06fe0bc24f3c8a114521e2444f89e903ae229c4f3809b050e08c4515c20103fe22a450f886494531e2444f8899109222840e9846f114a048c090818b01c2026c00d8a27850e28460fc822893d31e2444f822f0466) (ReplayFast.packedGroup 6 0x110c22d456b81ee026a297c3570715130e4c586ec86cf0d9c3fc437d88ce1fc21b3c54d0ff50d96294864a8633080c2a042d585aa09343fa42d58c260af43fe85f70bf617f42ff87f90fe61f8c26282d50f6a03ec23183c306131fc423887ea85ab11cc3f842bd8bf2184a131c0b104d2026a126c46f0fe1051e14f82be824f0f242b383c481df185c31a40a38eaa1d82050c3c31372179c2a040518ca216f4327404f8c420c52026c5c10b8e1932025c51112c60afa011c19103262292010c7550e39007e36d86df0d221a543b0871f0b890016301835d05b50006050809f009e0134010801f009603b400280010f6e008c028881f024e26bc07780a30fb9049e409846f102e26ec4d987310fb9028e072811d03260092028c04f000222f4011c0210002013c400801f0046027c00281270fba02842978807066e1ffa012c2d1102d00762e386368003028c0508051009a008c012804b00021f1c00e87c1049a1f640a38309009a000400e87c10f76098c26187b484c70134000801f0042008c04f801d0f8200141b287bf06421ee2126c04d000200743e08335009a000400f80210046027c00e87c1000a1eec191833b0f7e0d943da421b878611920c2c4ff0a35051e2a385690fae1f4c2c289d1049a16ea00ec04d0002007c0108023013e0284002801d028e1ed4297872b0f7504be38483e680ff0a941a68316803b1aec34786f9013e02841c8400181da0274025801d000201fc097846f11420cc44d8412f825e0c3415d89b5145220a2097c2bb114a285c4d8407f800203b4028809d0096007403f88d90f1e235c459846f11ba098c10d407f80020c34076804b0d6a01fa040c46f107101fe0258001000a027c0118021004a007c00e807f0f16011c0248777135a051c3d286c90d7a159c34887a90e6a273a03fc0050142027c010801f00fe03bc3f8407f803a012c076800101020014050809f013a008400f807e810322e416a407f861a0484070812301de1fa4258801b00fe026c0c5846f0fe901fe18681f904520a1c3ef4001800a03b4050809f00a202740118021003e012c00e800111661e3c426852f11360c3c03f87eb0322046c06f801b105e0a340e387450452151c0fd8a2110d101fe44d830f0f1e235c09181890136281c15e8868800303b402580810fc200044e5868710910006076804b00021e24187868680070dec1be809a8003012c04e80ed000601fc187889f00020cac414407f809603b44d98123025e0644003c46f1149000e44c89bd1411000600280ed009a020c03f80230042012c0038003000206144d9899b060e0c3c45082c710ca21fc36b86db053a187434c86910dda1d8418c86350c6e119c2b9849d092a15aa0c2c14101da012c0c2830f06ce22920c2c0ed013a012c00e8123030a0644414456b8ad603c24cdc0ed009626cc18788ad068620a24ccc66f12db1314304866689bb0ac44cc4185824604840c280df09b91f860108023013e0284040852f0fc2211c19588228fc3020402580210046027c05080ed0a5e00143f0885f0c3a25b44d98a1492db0c1c1c888450dee0a941a686990dda0c5a3f0c08100960084011809f014203b42978005142a064c4d984af060e214c1c888450dee0a941a686990dda0c5c233862110aa2184262866f09d91c6e2a38a208d63278443c468d832604721c7c46f0f310b564ff856905a9020600280ed0142027c0118021003e012c38d8081071d15ae35883e70d1a1c421c7c7e7061e15ac1b3c46f071d020600f80210046027c05080050e360204183830f1396219415ec29d05790206025801f0042008c04f80a101da001438d80811092285c41140818096007c0108023013e028407680050e3602043c489b513b61e621b2c29f057907d6479846f11d503161b2836681030074025801f004a0084011809d00a2027c05080ed000a1c6c027804d010201fc0a386bd0d221b6c50282c503ea0a6c14f87e102460314419889f13fe26d44cd846f11e50e264128a271051031606288250712026c0c48828818b0c8406247e190fe26d4446846f11111c6e077852f0fc1137604d801b050e071c5084127828e049c163448186f20bd21c4c1ff06ea0bc215ec147057a049e4ab86bc81df049c0a3400581da013c026804b000a0e243ee87b701de200424080e5100e26bc0c8811a8903013c1c4871b102503be027838901de1b7c34a871f0902204a1c4c04d09ba0e2400287b50e570cf43dc471b8142027c240896d0e3513761c480ed00960c3426e86b581ca048226ec00507120c343f884810e361a3c39586f9000a03b405180a1013e013403f804b09ba0e442b546b3885e13ca341c6250c4e0fea1c4c389009a1eec07786df0d2a1c7c24087cc89bb000c00084dd02621acc34186a913e1137623f847d09b9130e19b87b887130014076804b0712130c42487e113961a1e0c881228ad71f9c4da87f489870014076804b01de1b7c34a871f09020e3e4eb87f1025f287c09140ef800a013403f80230042000c0008a05058603bc14f86ab025e1a1c35a438989860c1c2b5884510a60014050809f009a01fc240871b0d1e1be40018001071e0d341c44481800a013403f8021004a000c000846701e21aa434186b30262120423e844e89870144261856b1099130e26185470ace15ac4b7885a8987))) (q (ReplayFast.packedGroup 6 0x13c253dc045008626d253cc6311496124419b83990642119c53c8a73149229bc3c3888094df25043b287010dc20934534c0db12f522064408a2f1115292614e846714d229bc5244a798c62292c15d830f00d604944da80c101d607544e9823294ef28544104a758ff624f406d8617140d29ce43c8a71942a200a537c75b0ed21b8c3b38613142a151c2a9854d102a2014410881b1032187400280ed148129264498a4906ba24f222ec45d0bba118a062c631073228ac0628a690eca1c04370824d01b60b044bd829d10c529a62488941112a296630b86368e4318343904a49853a119c24886311126296448e861d128224f43ad87650ed21c0437187670dc20b6c3268a4901da12e4209c60d0786118a1ccc3e907e212d2038ca4b086a019c05b841300ea01c424184f1073226d409280c101d5020653480808e8717fc50a46a38e861a8a536c46f10e529a63188a690b4d29ae33685a9013529a619b84b294cf285449347f78bf21fda532c46f08e61f42531c46f08ce245a051c0a3128129862fe85ff10e1297e23987db0f7a185c14e8a06882702dc209807509690ef61d183bc94bb119c41b4777808a010c3bb868d0ee9296e233887094b31eb446788ff08ce11cc48e87d7149628ba2d3c5a7100e219452bca2114ab157c4554a538786116a528ca151155293e16186cd0429169e432843f1441149e07a845e8a3b075c27d851c887f151c3c4889f113211bc2338473114a228c3e0806b0b4e22a42a688aa887b193432584b90a4e173421e843f114603ec22f4a1985ea0bcc07b8a18949b07fc1794a4b832206742594a49926a11bc2338927123a06743098551103a0c3c0358123024a03ec067895f1291291e2a6855d11c11a663068698890b1214241845a948b080c34887d28fd317e43f44a3180d6048a2d3c60d078612fc52183dd0e420fec26f84350b4e28c42314a438816101c1ea4a418c1a0f0c27d853b08c626762cd899c947f0db41b5809a945f19cc30484c509e2101c21a8951145d28f62f1866285a7182416949e38526278a51dc37f0702026a51cc43509e128de3c4889f060e182c23884671136228c03584c501f6048c22f819b0bd6262a51ac0fb024528ce1838789113217f42fd88a311521a661018698946303e404d4a2f9456199a1e0c3c10b5528a623384f1084a1314264879d013519ae03280b68cd319ac2ec866892b30fbc4ac4a1f8faa28443e345238a46174c28e4a17840216a429e4a158abe184a25bc4fb0a7512ce25b83ed09650c2603183089423080c3484a07940e0b02505c0ed08bd28263c3809a940f1b6c0518636847708ec0dc4a0180d208c218cc5cf0ba60c624f8c6170c991c0e3a9870293cf080c4edc06b0461275e2e785d30ac614ea4e8c3d7024e0f7a34dc7530d35273e30385030bd9272e1818a06899f11842318441099d26f630e849b0c6d1c4638883e6937725ac1c649b18386155410c49af83de0bea4cdc29d05b9262e17b82f504e2282a4c2c2f105ea08742e782cc92bb1764179473780d60644092874501c6037c00d463f8c7e143a39ac06b07b51c861e184bf0a7614041fd46cd94021b32359c6350d27269c2dd468385220a2404d463f93ce1cda31ec5850c6912a6311891500f701ec25444b18d261b3203dc6230bc601ec39a861280f7188c03d882108e2239c46989070d0617842e885470ab224cc2c787208953188c20ac467124101ee31188d3120e1a0c254847111ce1ecc31486270c4a17942f185d90ba211bc239846712561f6c490895d085e01ac18683410c7a18fc19f86b303161ad40cd813b09620b3407080e70222006c03d846103f210541e7822e896317942f184b1059603d4066496384060bca45ec0fd05ed1fde2ff887c8e171c2c1f347ef82f60e32398c33f10851cae07d8460827f032409f468f81f60bd231dc34b05e512a6398862311a61894483868f0952119c49086830bc617842e8846f08e61cd449587db085e064c279863b0e551fa62fd89388fc303ec18382f48e63188c38ec47111cd1b662b2851a8d1f188c43087fd0c52188c44a80db053e119c49082c10db21a3c37c88d3120e1a0c31285e50bc6176439887e108de11cc238892b0fb6239c4ae871d0d66184c4578175071a0d2c1a6887d01f60bd44dc83071272154441047e18c46178c233873512411cc631184671242178c398873588e611c43ed871311cd1cc6311863b11a6241c34185e10ba211c4473872b8c2624f42a3855312661c861da85188e3f0454114471d92ba067435947138bf617fc49c887d0e1b03ec4dc470983f60bca344c72107ce1a24386413f82da04fa36fc5ef0bc213f44ae86448d7b0ee428f46bb83ba08bc28d851f081a00c41dd46b58316261234cc0fb05ee047c091802d09b91a5607d82f68d2313ec30683c30ac61502343c61d069a18d44b9838a8cff00fc02082dc8ca3183c30885c5921e0df6233891a83db143c2e1863483d307a400681ec86cf122409c40a783320a4c187839c80ab029c10a821904be022434e867f0d7e1c4c0c1805508590c260ee822e85ab05ac058809a849b0c2416a824d0fea0d9c1be87f30b8a1fea25fc4bf0c9f110422d45c58c1a0f0c2a387ef0fd21ddc2a9855f0fee1f7427d854103fa08043f884730f6a01ac1ee83db086a0ee404d801b098e) (q (ReplayFast.packedGroup 6 0x11c444d861d0bfe11344bd86db0eaa1d843098a150c6a151c2a9854d100e160445388a9051e14741da813e816f1da44c140798aba288203ac29d0bfe0cac43f846f114a01d445580b700f211c4233889b114604fc4a0875b0eca1da438086e30dc2184c50a897b0aa6153440380cf114e22a4035868d0d2203b40f782dc827f119c4518471113611bc452861d053a17fc3c4889f11321134224897b0dae1b6c3b487550e9a1d842e68613142a18d427a85070a8e15344038581114e22a40eb87210d220f0c306851b04e6175453f809a816f21fc455846f004622942ff807108e2119c44d88a3016e25043b287010dc2184c50a897b0a9a201c06788a900d6054c34683c30c1a12fc09f40b788ce228c238889b10fe187414e85ff089a11244bd86d70db61da43aa874d0ec217343098a150c6a13d428385470a9a201c2c088a71152075c28d86910786094c4eb820103fa15f4121407588de008c452807508e2226c21a8067016d0d2623884f3086a226a0b9c43509d5045623780228103295c403407180e211cc3dc808100e220a408a863105760d2452e82af10520c14167861101f60e2208ac1150f0d053621e883e822b18c45258305029e047c07d8a5c80e30204248814d022a01c44e8413d88ce11cc3e740c38c2203fc17a407180e20a441448631073212cc15d8a4b060a13741cb809b01ee0c8434c84e1023e05cc24480c302791a6615d8631096601c4146828914960a441cb8399060a137404d832101ee28bc2488698945f182c26481330bca199a243c00d01d5120e24384830ccd01c6038849113a30c844daca6f02a1139623987da88c7011402387b30c160bea038c631073212cc2488a4b060a01c41ce83210ce6139427084630d331a642fc876794de184c449855f10091a66537889488c70c1415d84dd08e2119c231806b136a049407d80f31182274401b80ea88c722cc46d86110d3203ec1e38462887f11c44714071857618c4525830509ba0e64259849106c628fc038843e89bb0044022800b008603ac08d443f94de28ba08ac345022a1244040814d149210fc31884b309ba201c13388af0ece0a641348a6f10fe119c31788a3146713143364767892202040a684dd100e099c4578a49087e18c41cc89590966023c537887f08e2119c317889b1146131407d866d08c60f0c2d544dd822a02040a68a49087e1e2444c8631073212cc143828f060e1ad450c84dd00be28ca08ac115068b11cc3e04115822a201c2488081029a292421f8631073225642598267115e29bc43f847108ce0abc317889b1146131407d866d08c60bec1e182730b55099e30b85f90c6e119c3ad88a30ed203ec3b382670c261564453411581020534524843f0f1222643188399096611cc3e08307068a1ad40cd81ff14320be426e811503aa08a21a2c081029a292421f87890c620e6415d8307146e28641578344946f28dc0404a498c22103a51bc30700ca28ce233812301f6228a21fc14d0fce124421f887f053e187453d443f81020de44578a33087e201a519c5f914a110fe2fc861308e210fc44d414d866e0532504c4730fad26ce07d845c872f0e6c1cb89b314fa28fa4d9c045008611cc09187748b4f221c504443d8abe0af20a8c4730f7d0536524814d02a1099e2fc861308e2119c2a385511136228c52088a8829b227c5248789029a099c0c38081092210f414780ad1156201c2af85a710fe2504233876511461c04370897b019e11cc3e080fb0239169e1bc82bd115d10f61a58789113e02042488a3b013622bc1bb817102de185c2fc887f12820a7c3ad847108ce11cc3b4889b11461f043a687670c221174309843d0b4d264e035812492a311c4233889b114601ac07d89b2829b29240a6815191560544195887e82a3227c44c8993095a020424889410eca1c04370897b01ae1f040c98151115e182c4a88467146e228c40384c5142a19b42fd85a5115105463c48899010217e415e8a150a9a119c40388a911460c1c34c40a381461b6a0a6ca49113e22644c9808109220d2c455832b029a054443f829f0c3a25043ad87650ed21c0437686e1062a25ec15f823501ae06ec3e082530b1a229c2a981c30c26201c2fb8a3294bf1edc0e187d294930cdc00345a7878622a2040c0810b4e11c441741b5836a17b2517c471110528a623884730f8d1cde23888688b4f169c040849108e20c84441833714dd031606280888d7f11c423788dc8d3b166c2a245a7810211c444d40c58d3a1d5c35f40818b4e020406287370f0f11cc3dc473789220cdc53784730f7a0a743df846708e61f3c3da80db14f6297c30a867306d225b226fc4730f790f0623987ca818b12443188a4b07820314416877f1066209441f829d09be1f7c53d84670c2e20dc517884289bf137c3c3873691031694332478790661dfc1458293061e01ac04d89b501f2297226fc77f105a137c39bca150ffd137e18789d30e6d03163188a4b018a0f062ff8a610fee219c3c2886d145d03163188a4b092229e41468a83066e29bc0628a730f0e119c4408a48818b29e41488337018a18c44ac849114960a345418289078229d453943c18ce618bc51484df078219a253ac29d14ea29dc30b824d14f7036c50340c5872e29ec0624a8391fe28544084a8181f2131c22e4a7f898e116a53ec4250842) (ReplayFast.packedGroup 6 0x19bc49349c98b2224ba285c3a7075217b213dc27b04be098410a850b0b6d231e3068563118d058e31081631391285e0ad815d0c99283620f841d0c91280e31084bb139127b6310835f0b42192a4e8c81113a1275e2cd853c8d3b07bc34e49d1801e006400b8706919f0d4446746eb8dd60e324e4c3610c990a661da85630a31025604a808d0531271e4ee82be8e97003c3a547ef86a21fba4dfc34b136b166c33248b9913e22e24d5c97b06a226aa4d6c9dd071526ae4ee838c93231bdc4d2805086b70d641ad80889307163c2c5872d90a21cb24a8c5770b55252e4368019001e005c39a48d384e2082a467c6210b3d232e29d854104e61342463c3c309f61a4429d827309a208242bb81af0a35230e1d6851091830e2c375859f8c02167c32547c5801e1f12433c00f10cd1cb600c8017001e1cb245cc019002e003c39748b7932e192a44cc45d08c2195c44c48b38bce117a44cc5e70a75225e076800490ff117422f80490882110c00c83a690cf005c00c8700909704c44f680f0905b0f0c29d880b8bce116a3f3c3c307ad1f1600c8017137d1d2e00c874a8f4b147c28d840d07751e6630182d88f2b181c2d2853a8f27248c2ac88168f17203c4048966820b05b4064810485bb09f42c1869e844b07bc16e80ed023a089408f47298d4a1ca23c4c5a50a0215fa3bfc8f308ee1f2a3b4c75911e51d9e39e846d0e4d1d7e14e854305821b54372475988d223ba3abc75713221f1a3abc46b08f21f3a3aac45d08be18341e34753855e0de44e34751856e0ad41fa474f85420a8c342474d8bf21fa4102870e8a870a7416d453f8a7e176c2a1474b802e1d2202ac15b00a9006e3d6801a8e7f1e8439f473d8eea1cf239ac7850e691cbe3c4872e8e5b1e0439647498f322722393c79d0e4d1c863d487208e271e94389470f8f661c3a383c77b0e0d1c063bf87008deb1e3c37a41278846049a1fdc79507f51bbe3c986ee874b01241d243c988460f221e2c42307890f1e21183c68de71e5437943fb8f160fea00cc01907f5003e00783fa802f005c1fd401b919e006a39fc8c300351cf63e2801a8e6b219c00d472f9132006a396c84b00351c9e460801a8e43232c00d4713918e006a387c8d300351c1e405801a8e0320b400d46f59166006a379c8b900351bbe45b801a87eb0fd400d43a5874a006a1d3c3a700350fae1f5801a87470e8c00d43a98752006a35cc6f50d710f9e39383e68d6f1c9c35b46c78ea61b1a355c7530d5504be3ac812e80131d6400446cf8e021b3a350c7550d411bb63af86ee81531cb405446e38e961d22353c74b0e7917363a885cc8d431d3c2e643a18e5e0e821f3c70f07cd02a635380a881131a84044405588320152370c56314811b7e1838a188d77003c35d46db8bf21c4a364ca230d911b0e1d486de8143183405046a38bf6254a340c607142d14762b2851c824f0e940934005854a00122d6c303140513e603589ac83ef01040fb43a1874213e225ec41d09790ece1cf83b280af00f402b442d883210b2215c419085503c601f80f089bb0de426e4263884e098a16ac42505a90eee1d183ba80db010c0364439884210e221dc421087510de2108436820701140814105808a0412080c0450201082e023820a8b57109c2d54209808e0822106c047041915be531894a888f0e9c22344d1884e16b21e9c42509a10f261d283c8878b0e941e243c7874a0f1a1cbc42508420f4a011c02300e20e5c2b786808d3310d404d468188de119c126849f14de26d4443888d111619f444a86170bf2138414d829d10c6184418280fb05ea048c3b38065147d19f633985af898a13b22b7c321004514b630683c30a7514261e187348a0f1a8c04444e1893e29ea26ec60b0c5e19b2004c681001112ce30984898ed216bc4d5405b80b608a2243c6ef0ebe1daa1e9c4eb11e50e5e19b8022871315642af892e8693156451042678e021bca129c5590c25090e2a98a2084431b5c0e2c7690dd904fe0588a0c822b13fc0dc402380460d1203ac0fd05e9008e08a887f00ea11bc011813e82a700240e2867d0eae1b0a03ac11510fe01d409fc7e7093e29ba03ac11510fe11bc4528075027e08840a9894108ce1d94451870101f61b84309897b019e047c1838a55100d054e30e829f113a225c24a849d089a11244bd86d70db61da43aa874d0ec2173430986350ade141c1f387070eae1cfc2c48a1502a508862fb85f90bfa17ec45788a3115203ec26289eb08ba17ac2f181738a5a0bea09fc11508de229403a8789113e01c409f8a3b115e17e45288153900e0c1c4a8413f811e02341c284710692226c32d8172822b04fc03a82af0f12227c08a87e7093e29242378467114a228c0cd86b501f60dd44c582fb060e09cc4038267115e18bc519413f80ea0cac3f3849f14920abc3c480710c620aec238846f08ce226c45288a301f604fc17a82fb060e201c13388af0c5e1314275845f08ba19b422183c307a609cc1058487023904fe23788a50f12227c1bc837506ee19e41a4809a80eb219403a87e701b60a7416086db0eaa1d8424f85ff0c72007c30985810a120eac2a388a70a4622ac0eb8a15100d01d61a2886500ea0cac43f81150bfe11c4233889b114622ac09f89410eca1c043708613142a25ec2a9854d100e033c45388a900d604941108690827f)))) (q (q (ReplayFast.packedGroup 6 0x196244cc60711311e2e3bc878a8d772bc44c5430986121aea556c565155901b6181806c9573158c55c49d5851e2752573c56915cd2b763018adc8e571844395429989f60a623a6c74d0fed22f630888bc88cb184423247898c561e223cac5010f29219e41988668f8b221c3e241278092049a1e4c04907910f1e02483c6960f06cc10546cd8d9a0afa582c0e703b20b32581c34d0ebd26ee4dd8a1a92b3101421c41958b560f1c21a84f109d206544ac4ae18bb6173c28d443b8ad20ee4570843b0a450a4e101860f1531016e149805a96030d8c15782f293ab075402d46598ace183c10183c30cb21504149828b1601196610185670cb22752184c569061119662f485db0406159c32c45198ad2146254cc56515312c062f480c280db16b40ff828b00da00bc11543c580920f12036c08f00da16b2061ca3f0186026a57fcad500da08ba57ec2af03fe0dd41794afb8bd6116a57cc24f0aee166257bc50303fa14f2232c44301fa11920b7c2f702de0bca57ac7f3066e20da39dc73b0b692bce0e481d9074d2bc6022804705ed0a5e1158ad5052d2bbe0dd82cc95db08ac017823095d70754119470985621c22574c57d06392b8603183b907b1267610182f68cb32b84179823100d228fa300c2030a7a0bcc17b816f0cb1168e1e1852d133a116a1acc60106b2168c3254ae780c62b960ee82328877102421d4ae387860f6a570c043008e08c256fc427084a198a56ec2a506ba0b8256dc06b04652b66158820505ed00b608f802d02452b5e15883a495ab08ac056822e95a7036c06a87cc917b0acc45e4aad89f607740e583a50a81283e140838a85e3283c1784a578c5a182452b4a3d884610942138609147a119215cc019002e003c1fd82b90a152a960f7822885f30c3c149828b147e026c07b82f885a7181c1694497892e2ab22b5c60f0ad50b4e2d483710cc905460a886a3112105464448acb02a220142ac846f08ce11cc446888b0f7e0f0c510861310c617e407d82d31129054644481511596159c56985f70bfa17fc44588630786080c552854095a7184c2a988928e670c1c3994ad183de08b2567c30701ee048a566c12502ce0482565c88308e22222564c6c701112b1e101860f060e0bca562c5f70bfa17fc2fc888b10c62254101830701f61314561c2f70bd627aa560c5570c25034606882c0957f13ec2f785188ebb157c3ae820310092af610e83d895771a44445475d8aba154c3ae4ab989f61a44544852c956f03ec1694ab58bf62ace2a8861295630a7415f42dd8506161c16e43bb880a0eea557c4c508b611742f18443020205bc333489987862262108c29d0dfe263c34b8211071522de30185410a7607bc2cd88b714352ab630d863684230b6410882be8edb185c37286e712e21db431b84d713e11a4e34986388c330a042aa81c30429160e2c18618955709f416e869f0c33186431a4aa98b42167434f4aa7805a00d411746598cb209d41c2465b81f61cac22e85eb0cb60bd2552c5e70bb61caa551c0ef06ae25e2550c2b10c1e081417d4a9f88ba118426785eb02e2030a54ec0ed08b92a6e4ee82c08e771cec2954a9989f6150254bc5d508b52a5630180db06ae1d7a549c29d06ae0b6a513c2af144d1ba60b381008d331a9c37444f389da13cc26486989523171c325456b860a28fc17982f5040e15aa547c2a706020bda4d4c2b105660e8a4cac9a90c71192632489950b69269e4d385b6951b18d44d385b4951716140e1863512fa0afa544c27304111c4618b80bf0d730c5418b857302621ae43884a8783ca1c02542c0fd088626e24cfc281133d2a0e22282ad0bd929fe2ea8518821f043c2af8911021e157c5044a7591ba0f0c48b475d911e1a44441410f8eba043c23984771216184c23685f909da24242628914869f0d3c53a838c94f318744c44a7582ae0c5a535c8e3123a1a4449a410f821e0544444427984f20d641c549b18c1e140c102853c821f043c3aec7cd0f961dd4309847114ca04f42fb85f90bfe17ec3e387db0f7a1f543ae84c508b613ac22e85e3086a03fc51d8a6a821f26c453a847310a629e448888a108da242423c88d908ee242c318810f0cf2243450a85f70bf6243c26284fb0786158c27584bf0f2a10bc3a54a7594ea29ee23989108e830d7432545898b120f9c3a04a75936229d423988a114f30af423b89150ce6242a344c47911b1128e34484a294ef057c18b4633893a161c3194783855a1cd233fc67f0f0529d630e8631070e0a0433d867908e611e423688d91212131427584290d6616042c28835121a07842f98a73121e17ec50a4a7389f6158c28d4a6f91ea23143d1869e936326c45284a57888217b2528c81308e61eda10dc60d043526c64d88a49922611cc3ec4a4189fe148203bc0770075288e15382fd06de0bca4d8ca2311121f345208a550f9a244415e84a91496214c528810f121a17bc5248644821f070c14081470dba1b5425886f91362043c1c84a41948229562af891094a3228419c883494970cfc41a4a498b2220d2520ca41057a24523a5c8eb0e95290633784771215288e511847314920af452087da9493157c3eb4a4194ca16bc09e4a3791fe00640078017003527264e4883e946717fc42249af842a0d2c4d74a2388e6288c3eb4a2f82fe0e32511c43d0fb619bc5324a19927a) (q (ReplayFast.packedGroup 6 0x114437890d0bd617542f1844301fe158c3488795040e08143a589c3084a142a06ac47908e6236423985fd0bf6041c48880d5122624240c3890e89030abc24048118bfa24720f6c1ed057d12be2fe8908830f19bc311896d098a134c1e18413155e01141bf87f1095e061a3f0c4770f9711cc485461983de18623e2c491019e281a3c8c5610abe238a3bfc5f90edb11cc48a463d808a012423044f38b7a18f20c3c18709e51da6022804705e112be48584af0fe1065602484c512da198c0ca869a8eb315cc2c446f38dba255c37186fb0b7226fc1c54097812e277232cc0970cb11b7e04b89e28d9b025c58d42f9812e0be215cc0970571030e04b80c28d87025c54f456b812e15aa007c097001d005e04b80168d07025c34146bb812e21fa00cc09700311ad604b8a3e827f025c09f469b812e28ea001c09700051a1604b8a2a8cef025c36f45d3812e1aea267c097099d152604b86c289af025c35a44b7812e25fa04dc0970135061e04b8186891b259415f406380c60edc5714427900621e443a886f01ae0b0a212c05d076e10c41ef43198ace0f0c18c44238aca13ec556830915fd02d605780b50461108624685ec858716fc2e081c30aaa16144b282c2882f0ee455f43f387720e8a172c69105ca104a10cc5c10d9a086206ac5c101aa2a6c4cf43f1939224ea1f4c5c1138e0e421e0c5bd0b822a2a1ccc04914490e5e48c8591106d07d61a8838c82f30abc17b409793fe025c4818a3d0bf217fc483886d0cde1dfa074c34d0715026630882af0fc1025e0748907012e227c21181f50ce629f459b8099167903a604b889f0c621084212864701d219dc1e0819d02f22144475807109d506fe2ae861282f3025c44f83c10666191c31880e90cee0674269868481d3025c44f88eb078211bc53e88f28133114404b8769113d025e04b886d013223dc12188fe817b16cc1c54099813217dc4ff40998132025c4364099944223fc21184270a8e153425b88fa812f0fcc1f883e9012e1f1405e83251065025e05e82a70f96204417f8387062603a447b85f303b60b341e087cb10220bfc3188099012e039c07280e107321bcc0fd8179151e0bc4305838482f3044407d8759072d03a647f80e909ae23ea074c17911fe2ce42c286350eca1bfc05e82a70f96204417f86310846109c101860f1556151417b82f30ace140c060834b11ae1bcc1c6847501d22d0a0bcc8ff1672161431a8761138202f42a488fb0c1e0a9c3e5881105fe108c2138203155615142a384f50ba62bbc28740bd8f9620443b688fb017a21b41018aab0ace235c23888ea817b214447f8179110e187434d88f70b0a18d43b2898f0dfe1d6c0e2829f116a1e4420b834d0d0e257c558834f062e0a0c13e8029037e02f44b3469b8eda23ec42887cb1022108c213856509f62aac56f853b03de080c303886d120e0d5c34d89ba8edb27ec47f454991fe135e2a4896e82f32cd4483817906ae21b448384d711f623fc2a682bc82f3214459a89070c2e23fc3e5881102f21bac2cf88fb09ae21b43018aa3137616140f7898b11ed135e3e584d7102105e64288b350d3621b4483861711fe1f2c408876d0b0a05e447b8a590eb626942cf88fb0406262e2b28aaa8edb185c47f87cb102203bc3ad89a50b3e23ec26bc203155606062a382bc82f305d448388ff116a1e4420b85870eda05e40c084d709260b744c5899107151db61c3876c8d3705d41c3869b0edb23cc3188421084a19e4278469b920e180c3b6869a966b109421384dd10da17fc4ffc8ff0f96204430985470aba27fc46b469b943607bc47f86130a8e153434d48ef8b0e18e2250c587094218e206cc0d9058d1f2e5a3886d166a1f2c5a488ef08ce23aa5a4c423084a26ca5a3c5ff142a23fa5a2c1bd0e152d0e0ba8684841306cc1044b418aa22882599c0f305ed2b7e2fd8b330d372aac47d468f8c221a3a02bc0570d3602223bfcadf0efd2cfe4058544967707c416b4b19854a2c6256fc423084a2cea51ec423084a109c2fb85f90bf617fc2fe890711f621b4477866915be28f42f082ed0a892cf64778aaf8c122aba59bc425084e2cda3b4c46d0ed229f43e54b3b93661da253ec19d14f92ce61f883f3084a0fa4213861d0c2e1f1426e8906966f0dbc3344b338bf617fc59949ff93fe01ac1e04b3588e623aa56dc30d15b52cce47d820310d91e6614e83570f312cc627d88b695bf182c56f43c1878223aa57ec52f12e603ba4eec16f15fa026a4b0c38910390b7e4ee895e85af0b7c2e082d683db1b744ab89610ec207b2597c38914412cb6409855912192cae510886e965309a426847e788ce248423887e711cd2c9e2a982bc964b288443a4b238ab20af2590ca150c261564497423b83fa08ea58fc85d0502200258ec8170502249a58dc58d0b26006258cc35d0f31007636a8971003a0b0206cc0d90e9d1e0e1558782962f01c44374b1590e62c4e237886e96231ef4587c47310dd2c3626285278886149a342c399072d07060b782f3037209b41c241bd838206f43424b0b860a0bd2062c0c5030508ee15a8503038e08ea549c6031525275e0f789d694ff179c53f4b09861e019408d4195811e0652555c423084e14fa554c2831555065602481948b4718342d1427b8aaa09ea4c5c41f155113ce53e84f28877077421d46598606) (ReplayFast.packedGroup 6 0x259c14089108a2309341a18834895f12bc2ff8a6d095e298c28883108c3303ec1e1870d150a158c34884130f2a11040238207040a13341d3809b084a003a288c3bd08de1afc07d83c30e1a158c34884130f2a110402384cd113e27744f2405981c601640c7811c895f0c442ff84af10de242c28885d50e1a156a288c5ff10de0ef4288855b88ea2362288c3c30e1a158c3488795040a21fa188c0d50f9a03542df88fb0fa615641078a5f06221ce428887c10ee61f242ad83b100ae1f5a188c0d50bfe1ef410782bb06221f041de85f7131e1b3c0a387bf06f20abc17986190fad23ee51588ff01aa17fc3de85fd0f9e28fc51e80ff01fa01141e185630d2223ec103820507ba026c02e873c947f03542fe87cf077a23fc2628413147b11c43e34a2b81aa1f3247fc0d50fcf29943e643bd8bfa17e406a85f70fee1f6c3d9892101f60ef43f38821060e080c51d88bd05ee04fc158870f00be08a40ea88428fcf0ef42fc80d50fb617f449087f701f61ecc2fb8a2b09ae081c3f389330ab2070c0258915075a239c36d83c30bce17ac2a2827505f51f9e2fc80d50fb60ef451587f70f66135c10385fd12421a4450343bd877a17e448a83870f66210c19c8023127d0ef62fc83bd1279105e183820311fe28f21dec7e7082e17e451580d50fb617f449087f701f61ecc2fb891508e2239c36d83c3150a104c2f38171077a15143a682e300590ef613a809b09a2019c21a83ef023a0f5c01b83bc882f1f9c1a585f901aa1f6c2fe89210fee03ec2fb841710420c1c101802d147b28f454c44178bf222bc2de85c1082e24fc50786f90daa25c41608637089a245251ec18705ed28ae2fc8a2b12551f9e2fc80d50fb617f449087f701f628ec3f3882094770c1c10182f08fcf1fdc2fc80d50fb617f449080fb154222bc3d985c10bee0a042af87e71266070c48a847111ce1b6c54285eb074e0bec03081ef023a033c52747e78fee17e406a87db0bfa248407d8aa1145624ac50385f901aa1f6c2fe89210fee03ec3d986db150a104c1d38915098e0ee403088fb0fcd105e2fc8416945717e4513c46f1229105e20b8a078e3a2452099c0f7026527fe10182f893cb158c1e183b507b52206315888093c7080c17c823093bb13ec2b186910a5a019c139809a8c7f18fc31a49c98332062404d49c781f6289a03bc0e300ed22662f781d713c90fce2b283c300d61a4444c83db03fa03d41f94975802e1cf23e2c11f024a03e4032809a8d830d4c13e838a8cbf0ee422183a68a0f12444ba423d847a1e2213dc5e50bc60bd432f845e84bf080c18389a7013617a410cc5a9024d065629083cf0a35060e0c985bd0b8210d403384eb0f8a1a320adc0fb098a117422f85e30329027e26b8a3880af155414082190096170415f89570df61b7437184b101aa0fa4507809f02b609ec02b4053850203542de85c1057e08641f486dd12ae014c25886fb0ec2085450786350b06097c0ad85870a0e1a7c3608497030526fe1028540934f2bc434d867692ef07ec4bb406f83ba01bc01d49a1811e068a025c5bf0b82012a4c5c06713152646033809a9317063c092497f934e18d24b3c17f07d123fe02f830704060bc417b88eb154e04fc08d48c38aca0c2221cc05f005a048409f8035045102be2de8429015e1acc21c8581080a14822adc5bf0ab6230a06ac0d50bf613ba06ac0d50bfe2c3a3f0c6230cde198a3bfc13d1211049e2a281270a79035606a82030fc217dc3bf88ff098a2594344c4730d1125962b383c310161502481c5a50a02151247bc5fb0bfa246a475c5e90406150457681868aaf20cc497855711c522d61bc82af05f520ce2ae855311bd10ce10181871531109e0ff809a8587110c2f6418785662b5a06ac5f901aa0b0c41085fd0bfe2054401836f084e19cc262896d0bc620cc0c34427858611dc40b42c381aa22d421982c3070e01c42de85c1121a2a2c48842c381aa1dfc21988b505860dbc2ff8426858717ec16184ef88e6243a161c7e101aa1dfc33988b508660b0c4b685e5098a19a42ff85f90b52109c23184b70b5d0b0e2fe89191212035c1618810886722d43f080d5070e1dfc33985ff11d618ac31688f70cbe0dbc1b983710f0a252c04d84b7086621bc03884ee91ef1dfc475862d0c5617442f285ff0bf622d43f080d5070e17e42fb88ff120601c43a5890f10de118c33984c50cd216a425b88f709e1240e06a87e10efe23fc475862d0c5617442f285ff0bf617e42fb84731205241e00b801a920719cc2628669121e21bc3a585a908c623dc25b84ee91ff17f4239890891d703543f0877f08e623aa47dc691086a081c04d48b58fc222d406a48f3867220da45ac8b508e623ca47bc4330812101404d89fd01fe14dc17d44e38bde12ac27148f391d6188c48948eb8ce617fc257896d06de21ba46bc00f002e006439348b58bf224fc19c8842882f1fa427d85fd12421fdc2fb85630d220f0c54288cb0e9a162c20b489f802e003c00c873e910f15842ac88de83cf003c0f3487f8d22011c1e1856309f6110422183a70e960ee414c84090a3e00bc1ec44e38b1e138a436c4ff0bd9035606a885188e6204a419c5fd102a17dc4d0845a830f11e440640d588e6228423c847311b21dfc3f080d508e617fc2fd84af122217dc1e0890f098a0f0c209845b097e))) (q (ReplayFast.packedGroup 6 0x47c05585d2804f05fc1a5837706ea0e3404d86f70df202744d286ad0daa052416082c7004e171c026874f06b212ec044443b89b20e32219c5eb0853061c3954427838e08a41438405851e026a1f4c16913420e12037c3b900de10ea1ecc0e70599063e032818f02350f063b4842705e10ef64698a8e877709ac583427f87160e3413f80c48763010c4c84397875209d4093437f81c2039c397435b867e20e20a8c151111d0afe18382030c1e01ac2b38733046206ec13b82bf07160a6c31d431184fe0d6a0dec17702fa022206cc1bd01b20afa12fc60f15b107062a0853f0a022ca20cac0df01c61d220c1c60f040e0dd417d413794ee1c4206ac2ff04060a9c28181c9038102b628189be80af00bc01c83d8800f001c2fd8057124a1fa42fb80d50faa23dc2ff887701f6131422e8049078e027c49a893708be243c2f185d50bd6179c2de85c109c21fe40c1869b0cee19b417d881b04e60f042d5820b125a15dc0d78194813f131407d845f0bc61174024866f0fc225b413a809f0d35015e00385fb004b11bc48740078bfe00942fb83bd14c203543de800710060c441cb4025804a0ef42fb80ad0406015c262813701f60c1c561413781aa17dc0568203004a015c1de84c512ca043e3e384710f99015e0568025077a17f406a85f70f9e0c1c02b836f0ce628ec053876901ee097a02bc5fd015a228c06a87cf00ae0d2c01283bd06f22b1408788db026b11c448440ad804a001c1de85fd01aa1edc40a80fb098a104c4068471102500962ff80250761016e09a80cc804b0094101805b0bee23fc07d830706fe28ea02dc0ad000e0ef42fe80d50b7a17dc3e7891f102a0c1c101813706de28ec384876905e603cc07b825f13fe17a41d687270332016c47581271022246401985470b36161433584291519015e06a85fd00ae1f3a056c0ad0bfe0ec62fb83bd14c2001c40180d50f7a0c44434847510e50c461e1806b0ace14243ca83dd080a252c265864e815b0ef431180070bfa17dc47f83110ce20dbc18282d30ed20ce44e4839d13fe0a540568a3510290c4647f85f7026e03ec1888025060e080c1bfc8bd05ee0ac41018307077a0dfc1c083b104060ef439f800b0d36275441c43b188de1d244e189d510690eb62eb85e90406230c2194025800e0092188c8ff026e03ec0038a3b102e001c07d8a3b05a104de47f8007077a17f4451881500ae0d2c1bc888b129a043e101830700d6159c3998231037609dc4d6814680af17f4003881504060c1c1de85f714761da438480f301ee1c9c12f89d5106d015644c87b8800f043c02b8007077a01541c385ff01aa29843de887b033a2c5c33e410f80ae001c1de80550ce617f42fc80d50bee0dbc0878305026e03ec13d896c826f001c2fe80570b7a170448f890909c22bd2087c67306de0e1c10787cf0fb213144b686690bca18bc2d48463096e1f34038810e80af001c1de80550ce617fc06a85f700ae29843de84c5033a1f8427884ed0b4a101c252894a80af001c02a83bd0c4619cc2fe836f12da23ca02ac5ff162a23fc00383bd0bee0dbc2b780fb161617ac38686bf11b211d4485404b801e00644ba4007877a17fc2fe8311000e012c4518865098a03ec2098053913611c4450404b800e0c442ff804b00ae014c43d8875078221e2029c3bd00aa131426980fb13d6104c2f580530386243423888de80af17dc2ff83bd0622012c0038055041e015c4128137072f21a4238886e842b18ac3168018826f0f0c55c8137097e1b3209bc4c50786158c25f845b0f2a29fc1da894a80af13ec2fb83bd00aa2c3426284d301f618644f5845d0bd617542f1804900a606ec05784d702e60d2c02b8137141e10fa09bc5bd0b821be436a897105821134238863711c9015e3c882bb0b7a244c4888281141e141c02b40af8b520dfc336405780ae16f42758429015e1acc08e858101d600dc29040578b7a064c2758429015e1acc08e858101c60eec29040538b8217dc15f80530dba255c25886fb0f2211c44718281135e283a029c791122623a445d879711b2014c48840558bfa247c02a89190782247202ac5fd0b7a170448484e10fe60ef402a81bb106e1bcc53085fd00ae04dc25384ad11ad04de53080570ac613ec0c985fd0bee2474140855f042a29cc29185d5076a0ee446b84c109d60f342a082050ba2123c09b8726842b16f42c085930d66235c21484c109d5015e2b185a50f2a16344d8852307720f441d280f301be1a3202ac5bd0b82138426985fd0bee0afc36e895709621d8431b849d00aa1bcc27d856300ad01562e082bf12ae1bec36e86e3096217f43cd859b123a0a042af8a0f07d201542dc40578a7a07bc48e82810abe0852025c00706220ef42ff85f70c4619bc02584c50cc616942d48057008a03ec26b85af094a12ac4a54057898a19bc4f5845d0882012426b85af0956003c35d404b800e17f43cd88ed12120e5c48c85590386012c1d683b100ae20421cbc3bd0cde188c2fe85050bde138c48e851103760e5c53986f388e2236a288c55f05020ef42fe85c10bee0afc1f489570de605d437d8429141e13c41a584c11102235a257c46f1141001e25788a1000e12be28884af041e11bc3c988f10f3e248c0e1804b075a0ec402b89268a2312bc288890d12260f044884511895e242c48681c30a22) (q (ReplayFast.packedGroup 6 0x4860048a6481d707640e4801a817313ec1d6860080ef13f428d402788ee1f9a004c009122a01dc004c00901722294013887305a224a448583570d7e15bc03580eb10ae0c3409087f5093e052452c81750eca049437f80e101ce14bc510873f04ee151c3a241218c2e0d5c0728125024205d4076838d14421bdc1df8969134a24941b282d681d71afc30b8357037a26944f884b90b5e24940758a20837b1b5c3ad895f089a2962075c35712d226941b287988173002405c835b10ad02e6004890b114a009c4398357053a07d405c888d0c421c6c510856f037a1fd406d8a95058203b436b8969134a1e6432581ef0a5203aa0dec009068620e205cc00903ea009c439829d1216229416880b912460cbc3fa80db152a0b04076856f0dae25a43cc8a2103de151c2a580eb8142249205cc06b10e60a7415d890b114a0d5c3cf88f1020e15a4233832f0fea036c54a849b058203b40ba81770dae255c08e89690df61e641c581ef04ee095c11681bd03ba1aac07580b901e107d600486bf1215068e15680e105990356008847a8013009c004846f10de2284489861706ae035431b84d509b61bac4f8415581ca262c566809a81ab1d6c3b289a50dfe10ec4f840bb853a1382004c0d505a211bc450835708ea15bc46c800906820ca43f888890c4228bc37b8969134a2c6432681ef097213e42d7890d0d46243a004c2d108de11d446c806b08d2228406a835711761e5c083885300121fc419781f5111100261ab8107028205fc51789bb0dee1be40f789690daa2a4c558895f144203b405d81bb0052069c0678547023a002411686a9016203c40aa81a283eb19f436b86f71442051c0fa80e90a8e06ec26c827715a212ba33ec621053a0d5c4b481c5134a2a4c18b8a030c9a02fc23f884a8be3107c20e80508adb07540e3873488f70c34070844301ea0484035875485a30b44452802710e617c4485856f1252205c5a08925077e2c7429743bf86ae1bdc4d289f1097216bc35f42118c2e0d5c10883bf0eca1dc431b80ef08f6184c50a864b093a15b42ac85888be30b442f8856f0bde0b440138873102e242c5a08925118e1afa2f8c7930c2501364dc83c30099170e1dc85228a6303e422e44af8c422c644cb864c877f0d5c108877113e10b4616884ae83e307c42a8853113020efc54e44e384ae096454882d88963038407387068937036c16f838c85a3138c24d82d08537177c14d449b804e12c423785c3093617cc23a88c711b116be4d289690b5d170e55a890e85370a6c2f58a0b05b516e60e88a868b5f0f0c209804d81da0132267c1d103ca1c8225dca1b0d3a0142258c56f05a212c406a84bb08de126a25dcab506ae11bc23a88531226243c46c86170c1a0f0c2b18b3089630b44013846f08ea236455a890f0732126e5968612873317bc463404d8c1a0b5c16d81ef0b8e013432584b90b362cfa037c06100dd0e5e2ef8afa80b7037c02d42d58be2158c27d89f282d7036c4af414992f2296201fc03f00820b5a06ac0271625016e15b80f500b5031e2a0853b035e2a22055c35706a2218a02dc44300b5009e0138915004e01de237892a80df0ee40f18076804f009c1538149060e01bc021805f00ca02ac30784bb040619dc547816f012e03cc04d80d5072d02ae2d78149060e01bc03584ce80df009c03784bb0add01be2d78149060e009c037856f060e03ec055816b13d212c2037c0e101e60482013c149004e1e842dc802710ae22940a4856f018e01bc3fa40c78f420c1c485856f0d7e036c07d806b024605d44d5888d01320d2c09f838d0df21b5416386130376151c1194027804e12ba037c6110731009e0a483070b8601bc2b78149060e184407d80ab02d60e6428880cf078e01ac0918175004a11bc4298797117623a43f88913018e126c4d583e91112009c16a463b8406183c2b28aad0e6501be0a4806f060e170e30785110b7315bc101860f060e03ec0b588bd147627a421c83a480df01bc2f780c707d1138e23484e287330c1c05580df073101be03785af8c2215ba037c06f018f254c012406f82920c1c288806f0b72031c1e485af0b8301ac183856912ee0f741ed83b9144a26a407981230166174a063c3070156031c1f4c46f1219031e183806b01f6048c28882d5018e0fa216ac30700d603ec09182f505e217ac21981ff08be0b5457340c78ad20c1c03580fb02460abc31480990ba604fc0598ae704660f7c0758515018e17b22dcc149060e133e1e3816b129901be0a483070a22133c035850700de0e642d7c46912310e6618380fb015605ac4f480e3074901be183806b0a0e15a44bb8a250732038c1e4806e8a230114023809101261da40bc83848a0f03cc06f812089c711bc4844399815605ac07180df0731133e0a48307078e05ac4a7448d8b8e170c2464463865a208a0b5c0fb0d8505262318149124a242c30787a10d7e298c54283c30e1a03ec267845d02e205ac55083a700c2047401b89d307b512ee18082a70c1e03ec04486c304be12de07084b181ce0e9211ac235037112b602c809a81b31bfc4c780d8894f1f7419e87fe88c70b44237831194aa184a0a4c149156a205a06cc31101a3036415180d0862309e40de838d06220e42055c61101f61b0c044812101560f1a0a4c46f156a204a055c061030d022630880fb0242) (ReplayFast.packedGroup 6 0x10e220bc565082d025e57880968cb7184432d46a9800e1d7a213c013084d1a7618389a68d2b183c4ff409f8c16027a300c5df11d509ee305827a8a8713ec46140638ace018a26cc0071605135e0cd8a38896f0c3458243ad8bbe0eb2259c305138d02be30580ae895b1824586448183322c2223dc0070a850fc60038a1483eb18440fa402789a6009a0c2c5f30309060e157818286eb182c45a42c78c16120215fc60711010a1e3038902815b183c056426b8a0a0fc2104c26b04110526153878280ab184c2a382af008202ac090828700aa0c1c2a68553042e036c23d838b0df2052432886d506ee0dd457882c70136135c0dd8065057e2b5223dc55d0a9a151c19682e488c70c1c2a3894713ce155a172c277060e20f44f3882e857f0bb409142a389f6226202ac5470a9a154c3ea87d309f60152143c55f065a1ffa13fc55f0f6d085e1948462808302ac1a883570082085c431832f0fc5085e10b83510281085e10b8041069602ac15786130a9a09fc1838365065e1fe213fc32f0f6909e6196832f0fbd085e1a88141015601040dec6130abe0cbc3ee40d381a60a8c160404186ae01043de81bd01d71e14090861308ce151c2ae8943129221c40758868837b0d5c538404186a201040a0c61308ce1534445875d1121010602d834b055e0104183809906ca184c233854d123501060a0834b037900f601e80410ef20a042af8216837b0abc05586290242191c30984670a8e157c2a685530aba205440d865110322034347870d09f60b941e18a850a5a110426388cb02722ba202dca150f6e184c2a6855300b503fe02280ff013503560be8390815711cc010c0ab127600843ec8121138a24dc06a887b08ce247c3d786130486151c2ae893111ca03ae035869107860f741008a8105ad03564e289370c26119c2a9855d123e24c450888e4817b119c48f40ab88e602ac05e885d01d62964248861713121fec0108647070e19e409087d703260354309854708e2113427688e3097201ac4f88771134a1bfc4c781bd07160b1c43c827703760c1c11940d581561f5c01080d50b4103ae05588fd0f56185c010820f0eb61d944d286ff08e6119c3eb891d01aa192c1c5838d04b2029450b828481ab0d2c1a883571126026443c40bd8156282409080ab0c2e02f44c487fb00420c3425b806b087d02f6010830d017a02ac3ad8765134a1bfc4f886130972151c2338471123a238c06a806b01d608cc13b838a817b02ac504802101560d5c43c82ff0c8e0e1c21d85a08157185c05580bc84430a1c04d40ab88e60d5c1a880ab0c2e0084110886304f226243f1832b104909e61ab8021015608843de86170eb6269430984670a8e15744a1894910e221a428486910dc20ee40fe80f50e6908861a8834b044203bc2c289c504f21efc448888f060e183c1d6836484f30d2c1a88221138a03bc2c2814884431d9437f898f0c2615342a9855d0292016c44882bf110502ae2398617015602f630982210c6a12cc05e42218eb61d944d286ff0c9616c41c542118b62184a055c02102420d2c1a883570156184c2a685530422218c3f1832710890846238814900b6211c3f28883060e01ac25b40ab80420d5c1a8834b0c2e2624233875b134a184c2a3854d0aa6084444880ab0eba222a108c47108ce191c0a4887710ea1ef43c2884510e221a430683c30be613ec34886e105520c3407a88cb160a07f41fb414988ce0abc328805b060e026417982031235016e23887d5027a29143e340218c0211cc0a4847b0042233447e881d0f56136409084d304f2016c52c86131126127424a844d0ab20a7c4bd822104fd052623d802106a2224c239805b88f6008447e88cd103a084443c87ab09b21fec09087d70c2625842a887910ac2119c49a891d14d6016c1e180fb008e0814103801b150212b2010c12109a61a5450a8779101e008434e847302911a7630b80ef09660e2c2d98612896712cc37b469588e60d4450a880506ae200c3db87ff0c2615342a9855d10362064406869506561f7234ac6171312119c3ad89a5102a1a3607d86e088f711ec300c81f142a24ea23dc60108f6217449a84730fae207459085f30d1a13ec30b81210d2a262407787fb0b02039430985470f22119c28d818513fa1ddc48e81e515722a141d146958c2e1d6c4d2864b0c26119c2cd85470f2214b448e468d86960d441ab889310f20aa4180860f05ea19f607d85a088f711cc3008647142a20043db881b13ee17cc2338471102a2034463830108f518064e285488b97184434a45a188ce24722a4cab5103914462c88549113113f62c7886682bb057406242798eb61d944d286ff04f227c2227c315054306b40fb41498c2e1d6c3b289a50dfe192c4f8838b071a16840ae82830189008630b80db093e13844c48149003a172c15082a30eca1d840be81770df2263c010838b058e113c13e802b0f1509fe30b83150eb203ba13cc279071a057413f44d98c2e03643b2898889ab0a0446044b78326039409244b18c1a20b2257c06502490df61c3864708760df223dc2a701f6022412f84b088770a9c30880fb011210ec4f484b688770a9c30880fb01121cac28889e901ce03841d343bf892a18da1b2c60f12c50b5e21a809a8243191c1c3812085a325a44d28b1913ae192a0c2c1d1030907d622180fd08bd))))) (q (q (q (ReplayFast.packedGroup 6 0x110c07a846086c31b0425080d506aa0c6a06ac583092e128434f8aa901a9044608880c10dd10d7e00385fd10a907a60f481af024d07b60f6848d0b9218fa141c6210e810916122831c84fb1c0c38b427984f21f3211ac2a504ce1a5c16c831503de08d20b0c361062e058432640c5850609f4062431b892e0e2c1c68177155109b63a983bb06e9090618d826d048109761af831504ba192a271c8490977001c129446383ae20a2213c0070c250b7e0fd84268433080410c40c78c0e031a086c5150bd9042e0cd89c900110426084810b021a1aa2084c463071a042416f40778b1a01da03ac2b300e912762c2890c84432b54110822a890f0d344de8973145d11fe4a0897d12f5069e0d3815288c70e344b5847a889f001c4f0443b89fe295c3664399898a0e621fdc1d315e6004400580130e010efe22084cb08bd0e662ea85cf08bd0df62ea85cf14a50d062c28994865f0a7414f886282d305a41c142d792f218d2137c57d04de16aa02ac3fb002e01520fcc8ed03f10856315862d001e085448341f9917e1e6c34f4183893a23ba0b1c61b077d05465068617120104860fc81b8804317e40b1802106810366238884c8043008402080d910ba010419740d9807e058c0208121112618841a888fd0f5623340a885f9156a036449a87710ac6119c325864d06fa2472090c0410c8e048401f82790042058c2fc83cb041e184c55a854708ce24d4535891d07320f0c023820715020b5c0c14359865e21720b1c1510042010401f87ab11fa20741ac889306a2188441f82a3067e24d442e80db12f626ac36b895702fa05dc4d286fb02c60e2a1acc04100420cb441f43418f22184a10bc47111c900fe01f8216838303cc3a4403f808224bc01f8151804201043fd8343107d00fe01081c102a22c8c020883f067e217406d895f0dae255c4b489a50df617c401f85f907160e340be817709c60a120e0c2d10382010449741c184f217e4020864703810cbe19f883e8383184c2a584670ca2151c4b089470aae2474231820307860702172c01100161cf20a8c151042f24342fc821682a30d5c0a882d1808221e20a8c35102a209e4020834b05a1060e0c1843a85a30abc2fc861312c22b1c4a3427980821f5a090c5f90c8e0e1c00481210f99060e07d84c70786060c1d883dc842f184c2a9891084230a9c180868e82c7167c1ac828482bb180c168413183162b3a01cc039074503ae07381e5059900862fc8020817303342ee85d2808311cc02040ab85fe0d9202dc2ff0c1e267202ac00f0032142a026c5f9015501062fc80ab0082013450a805b00aa1bdc4b481c5134a093423386130172090c238854d068204c43cc81ef01d622444478abb1105015602d804d00aa04842698041015609341a1838b071a20c4413877d104a0a0c13e82a50c420314108815c80b702ac197824d009b010402d80b9142a085c37b8969038a2694233824308e22714075888b111e220c448804d0c1a13ec2d783c3108e12e425d40eb854a188400289ed0282058c365868b062e02fc078404d8f7e2014445888f1106224427c804d0a12011c0754217942a02e402d804101560e2c1c686c1042e201441382e50c25085e0bb8a1501720104152862108ce184c2a685b10c961dc434b8267000a0c5c0a080bf03531b2c34580f082830a94310844f1631016e02080ab00b61bdc37c8969134a1b54233861308e2157c2a6855301720ca40b581318f761e0442c8855109a200442d8691009a1424075c1fd0cbd02e6309855f00aa03aa02dc0550082016c06d838b071a283c0bb80b90ee2263c4af80eb8f7a03ac40140b984fa0a0c06d80550242134c02085f10c2616c4028864b0b8e187c16086d708ce25a425e867f0e51016e10b80aa80ab010402d805504f202e437b86f90df607144d286d5090e034c0a086130c420a7c0a388cf12f6112c2a9864d0c960c5418b86a10b3a06a40b0847f02621adc1d04487815609340a084670682188446784710c9a12e434642a38aca0a8a172c5470a9a154c44882a3111d02e6020805b01720c1c055838b04ee184c2a3854d0aba118c17281d7113208cc27d860482bb17c4413877d0c42057432642798156015413c41bd81c61c8205cc041017206f437b89a50282119c15e8621119e11c42a3855f0c9a192c40d880d102a0df625c859b096106f605c80550242134c02081bd07160e34507828304fa203c3bc8805018a0574310829f0c9a0846243834e837b015402080ab07160a0458f83410fb902e602a81bd0155015602d804100aa084405c86f70df2269436a82bd08ce05042a685530aba188432684b906fa29a4346c85510b6213421dc0fb08250df61838647070e10ec1be88db1232080c27c40b980b6084418380ab00aa01040908387071609dc30985470a9a157423182e503ae144411980b90c0b01ac523421180b60154020821107161bdc4d2861308ce0504238855f0a9a154c40a8621101a206c3468818842302ac1408605100a1b5c31089a50422192a302c281100a1ffc19f8a69163d05761c6838b014a05720f8c60503e102e630780b88d5b183c35644178c1e105a04bc2af012d1a76305869c8a13159c28444b38c2212ca2d7c6030b5d02e62b280b88d67175443f41738c1605ca0adc60b02b51ab618189e288770c0421d44398016) (q (ReplayFast.packedGroup 6 0x72256c5090039128e356801c882f105c00e449b8a860072093c1270039018e031801c86330c6400e441388260072211c4230039123632c801c8437086c00e423b84760072243c5a3003910ae386801c880b2a6400e43e7955a0072169c2d300390f6645b801c879f14b400e43c9919600721e3cabf00390f0e55c801c877b15ac00e43a1950a00721ccca7500390a6614c801c872329cc00e438f8f1200721c2c79500390d8e340801c86c3147400e43538dc200721a3c9cf00390286050801c85fb1a4400e4207840e0072100c20100390b9629c801c83fb07f400e4205840a007214dc3c30039094629b801c845f16a400e420d8b4a0072105c5030039080e101801c83ef14d400e41cd8c0e00720dec60d003905fe2b2801c82f3159c00e415b8ac600720a2c5250415026629285aa8127149410640918a8a0072045c53f003901be29e801c8093150400e40478a760072022c525128d010e299801c804b140400e402189f60072009c5250791004629283c6801700842ff8013001600443a486130a8e011c022846708e21e743c780a1003a15343d640218f0a024c01283130092182c0488043070a0082021c06f01161e14024861100861e72045c7850092184404c406f8f0a01243088013001600441828766809301243c280470026002c02280110e9201bc17b85eb0c7a119c3ce406f80260c1423982e48093004c00580110e5e04c4009800b00221c3c3c28049071e1e843a484730eea119c55b879c8087010c0228469024606743d040258f0a024c048808b0b4e009403741318a2a1d22037c01301260244045806f05ca11cc4e1406f808a011c1ba87b302f20c1c3bd843d0f5900963c28045008e024404580930b4e0dd4012836300dd0266009800b00221d9a037c7b300260044005872f0026002c008874900821eb2012c785004318443ce846d0ed2183c00e85f70eea0c1c559877a803b00744548021067220f2010c90f126e20f40a2885b004a2494277801d115206743d48022803b24d40a2885b04a2056c00e889103ee24dc010892d00de21dc41e81d709de009449287a9013204c20adc01d112207dc49b806f10ee13bc08381cd053504c61838131045e08cc1328404813305142be885a8043141441e81f7126e0074448861d028a216c14f84ef020e243c01084e112721fe4037887702fe009449284ef03260c1c0e685070262049416f81bc803b20f4195801d05fa1fe200ec935028a216c128801d10ee13bc04c85c4803b07dc49b81450ff2216c47c88c90f4e0d1c487849f01b605ac24d801d12ae05dc37c876102b50d1e0a2885b06a61be436a834686a70d4c1aa81f7126e051442d88f911921e9c06a8765131e0d1e0b5890e85fb07dc49b814510b613bc08388f911921e9c4878021093e036c49c801d06f21be449a887706c225f40b5429b853624e20fbc1f712720094492866f107a051442d8427126a00944928547128e157c288881a82ff05fc40d426780d603ec51a89cb139109461f8881a83c7078c29041cd80ca0734159869c83d70644187899282870a040a141cd8c160c1c3d4805f00ca1c8434d8708831f01ac187823282ff0514246403384a200cc0f5417b80be2b920a2c17b0289056e36080d4828b22440ad88a9028a21dc03781cd126d05162e2890f028a16ba0adc3311079051648781450f520a9c17e868f0d6a066407d812300ce056a0a2c025124a099c48784730faa05142e280fb0731056e23888e0828b243c23987d504ce009449281450b8a03ec262845d013e0f1a0a2c90f08e61f5418082670c160a9c0ad80e5059a05fc0c7814482b7056c0bdc3251079056e3fc8347121e24dc45484730faa0c04133860b004a249415383911036063c0bd84cf07b21c8423384ff1236295c0ad865b097e1b341e383cf03090e4648784730faa0c0413382a70d3a12dc0e9808d00ca068c16f8720853700844874267927222a40fbc515121d073619f883c831f0c04153801501e60ef417a417f81ca04bc0e481d90e4105160e6883c828705fc1c8412f860e03cc159818f0d3901be2ff88f911921e9c1a6861d0c2602a40d2846f08e61d94492883d0faa262403787f8815318741a682a50bfe184c0d287650c6e18d420180010dca25a437686f7062e0c541c6847d0ae6136c0a184a2800318742ff8613034a1d9431a863708060d3415282db05b208d437b86fd038a0c5c18a815f017e11f412d81ad0ae61ae44ad812f0d3e121c0a181450d8a1c5400081f7142a1584109842b015108d61a682a50bfe0b6416d861d0c6a03a41c682570b66084c0528159050906961a682a50bfe1bfc34b826701d20e3416c8315069e095c052821315920a82037c107004224e42e1881b0c3a0a942ff88f91192184c23384711236238426284ad126a251c4a281d700de1c840d284ff07421a5c14d8234874318743b2894102c618cc2c1844907ce0e842e645c38bfe285449a45af88e61f520e6c1df039a1c82261c317098618d22bec00713a5145623980208a17001c0df44bf8d9a29020bdc4bf125a15643b286ff0c26288400388f710ee216c0bd8281126913be27787d482f70e441c5817b069608443ea44bf925a156448789890b7a184a246c92d0ab2109c42d446189f61b62004c0070882116c25f84cb00110eee2b485c281eb) (ReplayFast.packedGroup 6 0x21c04283e107c6119c0fc84c508e2235430c84730f92107c20d841903c206141dc806101d6148c28f83db003a160427a86010e7506162f983e50106021c04283e107c623a423381f90792182423987c908de131429385b50dde10ec0c243c98792025433c43c991d211bc23888d50c3211cc3e483e50106021c04283e107c6119c0fc80950ade241447e81510ede1b8c27b8a6f0792213c26183f1037a0bf42d3880f03fa12b41dc86ee87930f94041808707c20f8c04288e908de23f404a847111aa18642b7890502a21dbc37184f714de27142f988e908e2235423987c907ca020c043808507c20f8c23381f9037a0a6c0ad80210b4e0f241e78577030a146c0f286ee87e72a5c00ec60905360fcc0ad8021070a116c00e83c30a36147c220840d0031187e10184f88c3317ec1f28083010e02141f083e30bfa07e414d85ff10d623a42b2860f93661552306c0e70ddd181e2a581ec8b6b0ab415586ee89ef0254480841f083216142a985b483db13dc0f6456587ca0f8c1f08087010a020c2fc85fd0aca24120e8c1d10ddd14ae04a8901083e106c20c85850a5518062a6855d053623522e7c4ed016613a204ac0950986173c4274565898a07e22aac4730f91025604a82d78aaa235204ac565113a23a430085cf109e159447484730f920f940418087010a0f841f1846703f206f414d8009120a0254537815b07320e1416b40958b9e02544274605898a26ca301c8ed08ce23a2300c04111f917c623388ec8b9f0cfc418414186ba050212ec62104b90586310816089e30e1c01141a5861e0692257c30f095d0a0e301828280170c14005410b811e042a269c4d30cf510de269843680b713c402d44eb89d6016a276c4ed00b513a6274805a8337066c02d419f833e016a0c5c18b00b506360c6805a894b129402d44e789ce016a0cec19d00b510d621a805a898f131c02d44c98992016a260c4c100b51316262805a895712ac02d442f885e016a0c9c19300b51706337805a8adf19cc02d4197832e016a26bc67500b5094e14d8384812b001c04a8253101d0e662f7858f05310df628a88e8812b130c04a82a310610b5e00c8017001e1bba04ac399020e159404a410785ae1f2204ac89d012a041c01f409f837a0a6c02440958aaa235448286230cde23a423984670f9223b404a855511aa23a423987c900d624143378623098607340bc82bb053612b42628999013e00241c286c9076e135c1be80030571159619c88308aab11c4474441d883a107c20c86170c9114ae27b873a8987151447e439980b60d6e23788e885af11cc47441ed8836107c295415d86ba05720e1c5850aaa070c0f641838daa25c40698ab102c6060c2c18b4480b7016c40b892705ae223441c83f1064a215a16bc2d70aca215a16bc2d700b6205c493835b121611cc1cc87d110e6130c3fa8a790eca1bfc507834b042215ba261c33d10710e6602d85c0815302a421342d7914a0cc441c41a58a7e07fc38f89ca80b71f2c3e8805b0731055e30e868709860b5c0ab80c4815318740d2800101521d9437286370daa11344bd405b800e17ec2fe85ff10ae245c43982a701f6016a2e6c5f308c117261598b328b8f08d430943ff8ca22c021d9c1cd040a288a13ec3ff076609f421645c5840a06e22e1c5690d7912be0cc84ae8b83205c2ff8a6689030a9c18089cb090214fc29689850235128e0bc806b094516be2f28b0a880f102c20383de8b570c3c4ed45a9804217b214ac34b042109a613482948b4f0a6c07a435b8aca215c1ad892881d70c0415380ea8b4b14fc09145a38416194415885ec8acb15942d288168733242c23987d1124e168c4e2892308e20e622d2c90b124e11cc3e884270aba15342a983991245168e4f089268ad70c3c1a586a901da0dc428e853f00ca048a2b3c52d073915961f8892687370c3c1cd853b0ac703dc1784545800e27121ccc8dd1216119c2b78399037a12b417e80f5077207f439f42b5860e0d9211fc0f7013502c6058809a82430ad411f81208a87194417d4267856a0adc00d400b8016099a085c00b021500e600580388443002c1104155801605522a0c00b0b811406005850087e7002c1f9453f8016272229ec00b0f89128e00584a2882f002c20b448d8016123229dc00b0dbd0be600582f88187002c0614539801626a21dec00b077914de00587508a6b002c34143a380160e8a1d4c00b07510fd600583f48a67002c51243f780160fda1d3c00b074d0fae00583ea8047002c011452d80161ad209fc00b027d1496005869a8007002c001451d80161a12284c00b0ced098e00582628137002c04d4139886603ec182802c812b002c262899909ae1a1203ec0c704e60264284814507de0fe400681af0272023404a807c893b1274488451182620cd4397426f8e7a11cc3a440c78a4a09ba00ec0c70039086610c801c83d307a400e446188c20072136c52504d91426292895086fb0df400e415d82ba0072258c4b10039141e57b801c80b7016c00e40ab815600721b2c36500390a4e149801c85470a8c00e45038c76007216ac2d50039097e12f801c8a031a5400e43f387e6007227dc619003913be4d1801c875b0eb400e423d847a007226dc6010039133e51d801c897f1acc00e40af815e00720b9c17300390afe15f801c850f0a1c00e40ad815a))) (q (ReplayFast.packedGroup 6 0x24221f0c61d0c6a1d9437f843d05022ad4507891512fe19441a5862d136905762ff89d30bfe24440ae81bf11b105762ff82d71222164c2c6874b064a0f840ae87cd07c6060a0aec1e10be6222430e874310260fcc31a846d13f61d6c484802102ba295c48a43f38be617a415682ab0b861d221f0c3e1122a07341f2c9fb12210f8616b891107c21f341f1843d10250f8e0f0806b061a093c11943e18bfe27140de810685af0b5c1e6c33111410b5e488890d079a0c94444861d0c6a1d9437f890d07c20fbc20884091222154c121886f0932242404c802705ad026630582a70602172c04480fb042209c407080e704f60d2c3a483e3040a026433143e1864a222430e89110c6a1d9437f863107c224343a585770c56154c121886f0c16198c332834b07c6126448443e3854e131401383010112039451787f087c30fb41fc859687ab06f414d8484879b2c9c48a419f831a067c04d4397938a24421bec3570211096630b85f911421e5c3ad8765134a1bfc325838d0716184c50b80a504b229542d88284861300840ed85f302fe13e418487a486d718242628666819b1944066431b8d121f320c1ca151025014e3238052822f014c3ed8a2703060c6c08b85470aa21584473891508ce24841adc0fb05fa0a6c22e820707e50c6e4998559022f060c51380530fb6281c48a84671242184407d8613000e1b6c43085eb022e0c040cd85d280cf03ec182819d024604e4033852d0d1d060e3fb8a151279045e3fb82a70602172c07d8089005a03843a6405388e6014a088c2a70ca217b2083c46d1211014e488843d122900e60c18039022217bc31286270952045c083829900a5041e01c8183020e0c6c2318806863712a42a882bc830712a40838183041e06020c1c51513b2204a00ec01d030502a600e80a882af00740ab42dd803a171a000c01d000108d600e8234818b007406240d5803a0352162c01d06350a1600e8284826f007409b41f9803a1ae20fac01d0b1107c600e86a483db00743854101803a0b7203ac0d910a500e63128627020e0cd401c820f06720404254843d03a22ad41cc4039807201d20f3c19d09d901d619c87fe80730cd401c81110bc217bc03a81bb876a146203ac33910460ce419d8107037612a431486150bb2178403a81e711b21fac434888311c6036c5028a210a8a1b5c2a3815c83cf0af42ae883e80eb041c0ee81cb07d601d40e8c8e3027711c448840958526080c45e83c480eb12a419d81070376188c31386250c5218542ec85e30bca01d414f8aca80eb0c0c03a834b0a5a0db41b5813b09a20254066c20309dd02562cf8771131e0b1406780cd095e03f43ab407580ea0bd407987568073044408386270c4a17842f7874b002e006400789d10072146404a41318aba2032083c131020e214c31386250e5a17bc2f089830a420ed406c41078c4e18942f085ef03a2005c00c800f0746041c29041d18bc217bc2c7857d0a35060628a881302ab10f4488415188f21f32098c5ef095204c42c785e10302146a098c4a90c4e189400b8019001e144208bc8b9002e006400781308223189c312858f020f164443341018032079a04ac4710de9024e21a83d6810f122c2104085898a116a041c1db139900761ad88e90be2041c2fd8095003a131448281510ed625c4041837d1139020e08384c3109e23a404a8901063e07b4442401d91d2007423888d4803b0f941f183e1010e0214041809314de044400e40938d46041a00ec1d1113a0df448281070986213c47484730f92203c186806b022e040400e80950be6076c2b484f9046609940498155055613fc52b851f076a0f3425a84e883db29e419987ec83a3041c261884f066220c20c2c06b033a048c1ce80f90a75045e47481f50222203c08b855482cf10d40cf805a822f041c261884f05fe184415380fb011227a43064111956a041a080c8e902020444307886a8223117407681070986213c2fd801d012a04440a889050c12116c2f1844307f6199c0e8880f069623d42ac81ed0d322cea088c1070986213c2fd83e507c60f8404380850106107c3b8876f0d2e1a9c0f88607101e076c5374101820e17ec04a890107ca0f8c1f08087010a020c20f811710d6040422d8609120a185c0a887710ed61dbc34b89710d4e07c4303880f14de15a457085810c69040608b839708ba041c261884f003a025447485d50882110c080805b09da10bc25a84730f920394166830d030904060b381110201045e30788e8820f23f408388f511d20f941f183e1010e0214041846708e611c40fc87c911aa0a6c1ea89b3048621aa088c11702220b321eac3e50106021c04283e107c623a423381f908de041c47a88fd0aa6025448085850aca131420e890485af1314274427385360f520e8c1e503a1041e16b810704e6180a1edc1db034509ce0ad829b05fa00841e7827307b60d6c1f9c4c701360ec421a83dc87b70a6c474841301f2026c1d883dd079311bc21a401d91d20f941f183e1010e0214041846708de11cc23881f90f9223541e484c50c120f6c537801d109e130c14d84fb07e50f6e474846f079223f41f28083010e02141f083e308ce07e4262847111aa186423987c90aa614ac14d8a21136621aa00ec8e908e22354418801d0ad2056c0c2cab5101d00762f988e908de0f2447e83e50106) (q (ReplayFast.packedGroup 6 0x80c09382b3056201f40cc808f04b214042518307014e00cc3358125006a0fdc1f584d1086e15ba03ec4a3060e0ef429682b30562133c07d807d024a00d4063c6f508d61c9a03ec0fb0946253c0ce4061860e08a40d280650acd00a6014891080b3001c59040518336062c04d402980520144026893d08ce11bc262891c80530164014887908e619f43eb405980b2224c0148879107e0144026893d08e61f5c1c385a1058e0c1c1ba84dd0c5e0abc1bc860b0a4e26cc0b9826d065601f202cc051009a24f401488790c1611cc3eb846f08ce247426280fb08be178c23987d7005221e4233891d01f60144026893d0c1624ec23784c508be17ac4d980d3053e187427087fb0326031c00d80e3023a01640308525002205ca069c29f00a224ec30e84e10ff6013449e860b08e61f5c06f812f103a109c2a887910b4e1682063c05108de013449e802910f2182c23987d708ce11c448e88e3098a03ec2098ab5103a0c1c4f44051818e014428a846f1431031e239807b007200fa028c51508de24f423987d708ce11c448e88e300a200a443c405b8cc6199c292800304ea05a2028c4c500a214941b54051833610d402d4029919a1eac41f8051018e1414488816b0ff6053c449897b028e034c0148343127500a60148427053a17fc054861d0aa2054c0d5844d089626320a7c051122205ac3fd832b107d031e2ff8613018e0c7c48e413b94f61f5a063c547008a25842ab80c7013e179c2208443074e0f3c488806308e6003c01f820d1279031e0228557053606f422d891108de11cc262803f1279027e10581fd013d014602880a188de2442028c5ff0c260c7c48e86d7134a25a441f80c706ae2a4c3cc80ed03de02840a7864b00a2185c25c893b04d604ea0a7c1ef0a8e166c29481bd05c104ee2a3891d027620740eb889915c222ca063c5ff0c260c7c48e86d712d220fc49e8609098a031c0b1814f1276286422941638a8e01142ab829b101603220a7c7ab12ae1d8437d85ff0c261b5c4b488cd046a224c41f85051222058c195824d0176127c4fa80db0ae207d4200801e8193032404f413b923a15441c485610f2229ac064c41303de03b416b40c7863e247449e84c50bfe184c4ab87610df61b5c4b4883f119a1eac167849104262864273893b046a18e431b88930b0218542b8861b018e20744b085510ab21e4411e81f507860f541fe8018818f24743048547053a17fc0a780ed05ae0b6c0f7834b0cda031c0228557041a0f5414d8a43146d031e063813b14d5031e0eb854f018e238c1dd8267063a0cac064816d06cd053e3048547077e244423984710fae238c0358407023a053c25a421389220c7c48e893d098a18242ff861312ae1d8437d86d712d220fc3d58351127608d431b88930c2a0dac1a5800308f628741c5838d013a084c12b815905090d4649e8547095212ac2528663146e08342bc8ab5008a226440e40a18a8e01140508556863f119c488428b851614fa0eec1dd0b850b0e181820307fd0ab615682c2822f045c41042e1804201ba16bc00713350aa6308852d149a030a14bc76d0fb5048648a84e502420a5c309424f81ca093a085ca3501f6042c2e94121824224cc2a9893c852f0c342fd85fd0fee080c49082a70b95048648a826503b617cc18682d70e6224fc49e812101d61c3c27f897700d61e92090c30d0fee0b5c13281db0be60b8444a82a9064a0c7c25b870f09fe04844e281fd052d0b8642187f710fa23443d8833d06621ff44578a790eb625a44e2800085af15a438e42cb81c203cc24042658be60c341ed417b87e2214a084c0871112214c003817b1222060c043885302121f3448880070f2e22ec30985470aba154c46c890d00d600841324109810e214c165886f069a0422165c911010e214c101844f0d1211b448682fd1211099612c886f0152244c44c883484b3105c079850284ab0954142417b810e214c00383968163041c3e640318be600840bf81db0a3e00c401b830d02f60c240928acd04ca02c2127c193024904ce1538132810f021c41a422b86960e541c98123024a03b41658aa505c1021e115833d010d02661e28046810f0f9404c8581010e12740aac5f303c20e42043c3e502aa0a9c31880990b022364488849d049e17cc0f0802108c21484409843d122a11d404384991212131452b85cf0443102c25a40878042194429282bf12b2021c20584e9098a13241e2809b040e08bc04840878be60a9c3a58483010e13a20aec34d0bfe0a9430e86f70df207144b88315092e18dc4e28a210ae6100c2a581f482ab21bc2ff8613013216041278910813305741928889067e244c30e80990662228431a87650dfe24441278a2110de27ec0aa8221122a204c50783e106960afc3a5415591420d4412c409981320cf43f84099879a0c94444833f1226187448886350eca1bfc0ae824f07de28844378099102627ec1104099944221bc3098155133e17f448a87cd01322422110c651054e074c17f820302de08840bc88d908d61a2448485cb0f99093e2af85530a9a204c48681d30b9905760ae822b867e244a0aec32511120b5c2f985930b1a24443a5815d10de0a9c19888a107c608ac409855f07c108ae0f0891105fe093c11589fb04050f8e30e86350eb626942a3851307c2204c2b4817f11b2233c235891514ae) (ReplayFast.packedGroup 6 0x184c50a81390a8e15743ff806f105e06ec1068866827f07340638139877e04ce41b84671069044e06f88250bfe044a097c5ff069a0a9437b896905b61be44b881c50c3a000418b86350c6e057c05f815d08fa100c0fc40b9827e20d423388370f0e1454421860908de13142938471105e04cc411812f04ee16e405c87ff050220fa05cc30d00d602e2099c0df104a04cc420882b0efa02a4213854d107d04ce3578133094a12ac43388350a2a210c09c813f907620fc06f8243104904e62e0862501be20942ff858b0bde044c00a4133826620fa09ac473007d04ce0998843008220d2099c8350b82037c412834d071a05d427684c514b904be06f80e91049049e44b8826823f08343364119823220ba085c7ff01be20942ff810a823717fc560411988e220d2071c0df104a17fc2ae854d0aa620bc1a9883a810717cc041846081a700e406940df906a038c239846f01bd042e50a883e814f080c0bc80a681a3128424b80d10b0607b2071c83f02160fc40714097860e19440bf82030b92025c1f38ad48227271441f410d88d600ca085c7ff106a1e1c07ac4670065038e071883481e705e404f40e3904611bc1538787060220a42338471106e00cc41780e18d1e172c016c02d00c1037e23384710f7220dc033882e81a717bc2d440c78b1613f200ac645002a12942558866802b190c31283f9039a0afc106838f0cc609040db8015068e06cc1438455088d02e62b48232816715bc0cf839c814f0c0c1b6852d0a762802030c2ed04e2026c1d880c6805b06041808133122a0c04099802d04221052016c30102660a9c01685cb082900b61808133005a0bbc0b880f708be1052016c061060204cc07b808d054e17740b785d3014e208401683a7156a0812053c0f7054e0c042ee82f506ee0d2c04685d302de018401683a7040a145444488130c4213544884061860203dc15380e1023e02340b280b8806b080c328803308a20c1c34e85250bd20bc410c823e80670c1c019861101f627a401a80610e5603d41d34061806a00cc18380df0b96080c069861101f6174c05980890232018409f89e900220e9422185fb12de042c13d80a7008900d603080d3027e0c1c01980df0112046401a82330a8e172c4b7820281bf018401980fb060e0b9c21c843281a7018401980fb060e048c016806b00ca10cc2e581ff0406037c04d40ab80c200cc30880fb060e02ac21985cb03fe080c06985d3013628c406fc171002226ca069c065018f066c09140ab8066018430880fb060e00b421c819b05ce174a030c0330c2203ec183868f0bd60184219845f005a131c0cd83c080c300cc07d84cf0d46018401983070d1e175c2f4843303ba0fa2030c03301f60c1c34784cf0bd60182053c56904660f7c28b810c80c300443954033923a20dc030860b060e27ec10185c9006617a415882190e4e2754292809b01ee133a019c061060e182c2e480330d3a05bc4ea82df0e4d004e035825900261502030c00b11460184490407d889e00a2030c515121100ce02f80650e4e0ac434e402f80be2baa005c00b006600bc0d881c7106a119c23880de805f00cc005806101f603cc017806b018d002e00580fb00f9002e005846f0066029c0e3883708ce002a053c033060e0674092803500fa03cc00584670e4d002e183800b0b5a14fc05380ab0e9203cc09140ab815600ca053c033060e06bc0538744811f0db42b1407d860e023a005c07d001624242348307006601f4055819d146203cc07140ab83aa20d203ec033043e23640698113006a01f407d80aa822700cc071c749038e20d2069c307117a02ae2358908811f272c2d2407d860e272c29f811a80c300cc183821d00ca14b41784033860e01f4047812300c201f4019830700ca088c2b3408f80c207fc019808e80c300cc1838061014f14ec1c98562811f03dc17680a7013501f614581a4806701f4235808f03fe02ac069811301ee026c079803300fa114400981fb08ce23643a4803707ae11a421a40d380fa023c0ff853f060e048c035898708d601f6069808f03fe02ac29f81fb00fa00cc18380df02462b3c07980fb0136004c46d8727006e24241e483d681bf0c1c03580650552236a069c08f03fe14fc03e830701a6048c03282a90269034e07d8134815714fc18384af047e047a047c07d060e0e6c2e5822900be0194296850905e2176c07980f70136023c39381b9047220da047c07d060e0e6c114806b00be019429685090bb60bc407980f7013611ac37a81b9047220ba03ec30700fa023c11481a505d6048a047c07d0a760624567407d8bbe01f411182f880fb0694159806b0562017c37a846b02721c9a019c3070946080c28080330452017c03283bd0a5a0acc15884cf07ee1bd41fa83eb01f611ac46b40338a020c1c0198065044e136c1de403384061944183807d011e00cc15380ab059607240ec85cb06de034a019c07d033202340478259040619441838033056a172c17b836f01e6037c0e3820b03d213441fc857b07a6128c22385a30bea19044a784d709d9037e10183070066172c15a836f0ca20bdc079807d0332023c06980350249034e1fb83a909a2049a019c07d03320c1c2f5803301f6046c01a842880670ac415985e900fa066404782030ca20c1c093803306de0ba4268811b006a0fda019c6510bd2)))) (q (q (ReplayFast.packedGroup 6 0x1ec093856f08e2238c04f85a082cb15bc262809f0bc2174410a81bb085e1044274410f9276049c2b78911070e052c42e847300e2119c3eb891d033a043a0a5c0b9024d05264888879024e002c504413f83a60052093c911024e22ac0148358824f22ac23987d71126083c46687ab1276010c07a8878821f1314276401b8276006c186830f01cb217401488aa8037006c072885d005222ac0c88911021e04cc49d410f8036039442e8029067622aa00dc10f125e049c42e826503b617cc16689110556006c237805f049d049e01488ab0322049c092413389e20052093c06b03a1043e282810f0326264c2ab8427021e064c092806500be14144c9855710ba244419988ab026a288449e887902921a72091c02910b9043e087812500d611d4471410f832222ac014885d01fb0cf400a40e980662054259880481a30c9400a40c7824e1eea060c12301820492043c08710a502d62398912815b25c406840a7866e0052052c42d03e21c62039c00d0c25017601d846f0f9900ee00a805d067e00ea02ec5c109ae1f6c02dc2790f8100ee3dd803b0bde1f4c22787d68097029c099403b816e1f5c3e082790fb612a401d87cd027a182426286630a8a083201dc7c104f212a401d864500761f0413c84a90fb6016c260816f0095016e3e082790fb613b427485cf0812012c02d85dd091e05940a581a080af04f43e64043854a0d3430e812f071a03a40528043062a0d3c12a40438bfe1bc40e286e70eb60b7201dc4a50956012a006c7d7021e17ec2fe87cf00e617dc2fc87db0086003401d8057004e081c14d841305da03fc336805d086a09441ee40738bf21f6c2fe80730f9d022e0f2815b0d79015e2fd8043001a00ec10385f90fb617f43e7829b0bc618ac316800f076e015c266809b00ba10c41eb40578bee17ec2fe87cf0536116a021c5f70bf6001c3dd85f90fb617f43e780570f6e0a6c0b883a10e7a04fc1d980ad040a02443e0815b0b360a043e98015011616dc02187468117161438240438bf6001c3dd85fd0f9e0e8439e829b015a056c3e9801512e213cc382403b8086001c3dd873d016a00ea021c5fb0bfa0e843e7403b8bf21f6c2fe87cf0bf617dc14d803b01221784021866d00e7009c26240438bee17ec2fe87cf053600ec04885e70bf21f6c143852500e6012c265845a8077022c2fb85fb0bf21f6c2fe87cf05360a1c021822f0076149433080730c9e012a039c05d0bf617f43e7829b00e500ee00387bb054e17dc17982fb01fe017401d8a9714ae012c039c431076e0f5a01dc05d0cba132c22b804b0bda01cc1db82c90075022e2fb85fb000e1eec2fc87db0bfa1f3c14d8287054e012404585e7045e031c39e80fd05f603fc0b984cb084a012a0b9c5fb053617dc22d40fd8536198422d40c781fa11943308542816b077c00a405785360a9c17f820301e605e406380b5117a2b5402b873c82e317f43e785fb0fae154c13f855d143e1f4a0b7c595002905b61a1801482d30a8c00a4167867e00520b1c5370bd9057e2b481d7031d05760f0801482ab0b5400a415382aa00520a7c1cf0029051e00c800f002e0e92051c0a3028d053623987d2828315845358388827f082c1d4413983ae005206fc40b080e07dc1eb40b38ade02cc06f866682670eb41b2404f854a0d74027412788e6214a08cc1e30029044e04a82030845042e23987ba81c70c8400a40df899214ea06bc32d0029031e29282f281730cc400a40b786720052041c28d002900c62c8801581be20942ff88350062208c14e8083002a21042388617105e119c41b80b912be288436b89570a8e25a44d2876114b2112405b883f09ea1534071848708ae032205cc83508e220bc05c810a802b037c4128031104620d400a8829018e05ac19d87de818f020c36b8969018e05343ff40c7802a20a441a846f08e61ee40ce8471105e020c06f8825061e0c8c0938a30810704cc42188350106210403d8119002a20a404188410ce220d4237809e817300c44118835002a20a406780db01ae1f7c0f587b8813f13141b581670a39020e0188823106a0054414807108de11cc2b784c503ce1ee2018c835002a20a4238846f105e11cc23387b9106e0c2c0ce8031108615bc26281670a3a06141ce82690cd100c641f883508ce20dc23987b908e220bc15e89fb0a8e154c2af81bd0b4e20ec3ff8031013e1c0200ac0df104a005441d8243107d0056041801501be20942ff883508e2119c4178837107e013442180b9018e219a05cc83508ce20dc357883f08e220bc06f88250bfe10bc1da89d30171031e06389c504a5031e06f871b104902e606f88250bfe27141394083907e005406f8825070e17fc0418613138a157441788350f0e01342338843106e073414d800881070fe41f680150b32141406f88250bfe208c4e28a1501061ffa00ac015106a20fc02088430172209c06f88250bfe090c4e28a1508ce11c441d87ff106e20bc2f78021018e077429b8a56802b20d441f8041108602e4413862901be20942ff86af0b82090c4e2883b0bde005205cc0df104a02e41a682a50bfe1bdc4b482d9134a0714089883f0272210c141825d009e16740d682370da61b1c50a81408273044c06f8825017220fc121883b00421df4415812f108217bc1a682a50bfe1bdc4b482d903de0b6c07681cd027e) (q (ReplayFast.packedGroup 6 0x4c0ad8053004200fc05581cd070e0a6c1e78911070a0fc440981dd01e61d2425f85ed056e032c0c086570435004e1c381990026204c0bd88d9070e00fc055802b00a606642ae8a2110de01f41e28021039a0ab408884590d121f3418080eb04be1d2203ec8d90ab60e1c0cc855d007e02ac23c846b0f9a24243028b2a8027004c43785ff11b20e1c0df8198802700ac2ad88d900260542029c03f015600ac315862d0e96174402988d900d3019c14c4053870e00fc055862f030206643298655005617442f281cd0aba288443780cd10260fc44298151060203ac17982f5040a0702016c143015a1be2015c02d165a00ac525805280570e1c0cc802d1026243401587cd122612740e1824310a621bc03480d1111101a64aa89e10eca17f437f8909052a283a029c42710a500b648686a300561f34486803f015600d4437802d0236236201ac1cd060e080c01a85c9011a019408f812b0e9100b601f80ab00d605e4029886f060e080c01a802d0461014e1c38243033100ae486802b122600fc0558387033211dc2e0844f010d00ae486803f01560e1c318807d010e066424e84d30aa6014c4448955144227844fd87610ec621bc2fb85bf08f21a2408389c10dc6143c286829b098a104c01583ab08b6178c05780ff013a024c13e80690b760a04409405380fa0344429403f870e191c01f863100a6243403e80ee80a7048c04b810900a617e44e2837d08da04043444109870e00fc318864701df19e4043409784f20e1c0cc85f90c260e1c01f86310c8e19e408486170bf2157c2a68813012e21bc1ab81ab0b6216cc3258a2d01dd06ae1ab86170bf214bc57e84890ded00fe01f888901ae244a050c169122500fe4898911014210f4409803f122227ec0b440a1922624442fc80a1102606ac0d687710dfe1fbc0b641ad9222233c0b440a18bf2028430941ab93c224320d4c01b1111069626280aa8203204c484886f05360a4a062c61d0dee1d6c1c6838b0c6e25540628493020106862f2895c832f0fc4497405980b2216207dc0fb04bd064e104857e8143157c0c988ab0abe065c42e855f014224440c981a1016e24ea0d0c023033a2822050c55f0141066e23389188333000c07241978abe000a0c9c55f0247000c0914119877204620c8c61308da154c48c410788e6041a0c7c40f1141062e028853c8313229c09a890c830b296c4374181821222820bac217122505ce0038a3282c3090c00c414d90ca0b444374121956a27ec00c41179026129c0b3881f029a119c40a84730f6e1de440480d1100a29e43ad896908de11c440680e1100628840b0800081ab1bec3b086c1094203541aa82c4814f029c12640ab852e045c0908861041e001c00c80ab13c224ca055c20f003204844308007037e239c055891508ce24840b8c16f077212b2055c20f015505be0de80e6815702ac00c4013860e1944010820302fe126c00985c907ce1e92055c1210a8a2182009c0ab08a2004a056c6d5015905b60b6824c82cb065c1264125855621b200ac0830029039e0bc806b01e6169c299405f81ce017c09241618a9a010a070c2a7060200cc070415f839607f411641218242045a00cc0051039005e00c8016829b02e4403414b829a24320a4c15d027e206200bc017001e09ba0a0c2810681049e093851a802b057c00a402f805e005209dc245002904b611d801482570b7c00a407780ee0052094c56d0029049e3668014823f275400a410f8a6a0052011c023002903e64ef801481e3091c00a40df85120052059c24b002901ee2c6801480cf164c00a404f84920052016c28f002900a6148801480370cac00a4003800602e44554003800a207455a8a7b0fae24440b3846f08e2238c233891d005221e4026893d00361314002881d005a013c449800306f6014421a84eb07620c9c033401b8c12131400d829b0826116c07c85e3088219b408f8a37045e10bc02883b101be13aa033c29b07aa0884049404f870e0c4c5108ab5070609c40a0402d800a207407c8ab5082500a600282a70602084403385cb005a22aa00dc549000b04ec002801b01a2217200dc04f000a00a4455830f00f624ec00d862f06d202840e6856f05a602ca03dc02900f622aa00dc93d005222ac0058879053a006c3fd861709c22442027c005009e24ec078832910b903c601488ab009e24ec03dc3230009013e53d87d700f6013c42e407b81a20012027c01b0ff600a4455800b10f2109c022854f11c6244424f816b08ce11bc4ab891d0ec2059452c893c800b2444239891108de24442d087d701e224ec0a5885d1222224c0a482a500361fec06d82c10dae07144b4807b024e083c228810f127a18841ae8b19000a013c18b825b054204a409581a8821f135c311856b06d503c60a4814b10ba224c00d87fb1222187405d409f86c2005204ccaf9013101ee488846f013e0c7c449814900f624f41ae8621054a17fc488812700361fec26b893b14f21d6c4b481c5134a013c18b816104ba0a0c32684730aea04ac09684bd0e4a1c8c35586d101e22b740f98236813f24445048893029201ec49e835d1222049c00d87fb033a0c3c04f885d01b61aa40768a31087d027e18f891d024e0c3c4498149054a17fc488801b0ff60cd449d8a7908e21d6c471896900d608ac0c2407b922211bc4888647021e) (ReplayFast.packedGroup 6 0x42ac8b2f00a500260228085002200240cc8001007a059c02c403d88e2059c47240098002021400880090332127c2ac8471050216140a086130c721a4c0be81770b7a16fc3b2876112fe1bfc36789c1141e00f4286826100d1011600080850ab212ec2388613005717ec015817280230114042840f0002138c0d28b2f10ca0a9c18085cb011208444d9837f01c2081403080108013018c0048a5080c700240008063010900ee01d87d880c71564239834900a701cc5884045868a0212004c009008a05b440f4045810a014c0048045033205b4000885f042e0166121846710f602bc48f40538576001c50a80e4808b05b4456403f819e032c0484009810a0004004819900fe00d62278800801301fc0cc8009079600040e18559165e211430989fb005717f41af81a50d19002603f800103860362000c3e9125e034442c80010246002400587d30056001c2138045091a0642004c189001100ae000802b006a229c00586890fa500d601588df000200d408687d28057002407f88188013048c0008009114e0076181801d0106047200ec0d501de0c0c00580bf031a067c0ff89cb05e6068415980f9034a040a004c001024600d43e9803308ce2432000c87501a221640008123084e151c2ab80450296229c041830f136e16ac035802f018207f43894001921a034442c8009126200043d1803f125d0006486846f01a2216400e80010026223c0158875032e00d43e980f5103100ae00080d110b2002449888c50f46003c497401d914e059448688a7001224c4068813310b1003e1a680350c3a0a7c007805302ae00ac2c380dd12f6136423f86d7092a071409b400f941e007437c4009816e229c00d890d125e02dc4538093005a03442548859006a1f4c02c8819084e20cc2a68467019e246404d816f053603b40318009001d0166068805881930694064412381a2016440c40d181a202e445340d1925e052c09188c50f460344447812510ea2c941a6812f0a8e20cc2af838b1032052413b8ada824b048c068888f024a01fc1a5814b0002127c4a087650dfe03d45078818824b052c00082110335048e0b38930823f03c429840bd877a244c2f5847111ca10ac05e411d81aa03bc1ce4115903e239408a811b923e119c4894115926205c452441138baa110c0ee83a6822329242ae88e50aa624c42af881f122615340b880bc81ff221c15e40eb81fe201a073ca29063502ae23380848137069406280aa80b711cc02d406580ca03ac073809a821317cc010811081f302fc06a80f8820b082c0da4101834a13b207fc3f1115503f623780848123009407680ab012206941e240ab8cc602aa07cc667015503c626480aa81df15bc05540ed841a02aa075c3730155039e1b880aa81c30e0405540d7845e02aa06ac36f0155033e0e680aa819b18b405540cb8c5602aa062c609015502fe30580aa81630144089406185c60182057c45101c102b60a781268153056c1ad40a5861a0c22051c5f30249017e186805e80970c0c025408b8042022a036c00b00d9023e182808e814306f42d3409d8be603aa04bc00512c1024e09a8000811b145400040858002228203fc0fd049901f632280d709560ae2034c3af014900ae14e8035000e0d3430e802b0dee03141c6834f02b21bc437382da805718741a6829d000e25a40e2802b05b602fc03f40539562255c3b086d7038a25a414e8007069a1874051807f12aa0b6c23e8587026d0146019829308a20f12015c1a7005500fe24f80db02d6255c00f839f01a900d62398000805b1704055402b869a0b6200dc46f0001004e00d824c800300041c389fb033100061c3819900260934034802b000217cc42985ef122600fc05588bb0f2e0fc4409802d10de02a40d4402d806a0c64058401380d200ac00085f310a617bc48985d5007e02ac45d8797070e066401683f10026204c444807d0152041c43780350f99004e0168387033200ac034815b000217cc42980070bde244c2ea85d700a6008401f80ab11761e5c1f8881306c604b403e81070f9a00d4035805110de0a7406a80130dce047411280ed020a03e423d834b027501f60e6829b010900b61c3819900d200ac00085f310a617bc489803f0156073445d8797005a11dc40987cd08d2242425683b901cd01a61c388d9033200ac00085f30a16214a009c0cf032a257c126895701a90006034885301a201a44298013005600040aa891280030e1c0cc888900d200ac010801310a6022c02988bb0f2e01f43ad8969000221bc04681111212110c17e82050e9102362fe8a1508da204c30f87cc80fb187431a858102a501a61c38199000e060c015801302b6014c010803f015607340ee8069011a1d2c03e85070e9211140b18092811b00ac009815b027201da034c02b00d2004a03ec03f01560734015801300420774029807d0a6e17b4222812d0e9101f601f80ab039a00ac0468405002600840ee815b00fa24241c388890302024c1f3874908c2147c1e8815f012e21bc0c380f10229025e01f80ab11761e5c054891308d21702049c88900a600ac010803f0156073445d8797088a17b4159809310dd023601f80ab041a004c015802103ba014c0e688bb0f2e0b940fe82030e9221bc046874b088a17b415b8889012702a4050408d82b6008414c83b508122af428f407d8056))) (q (ReplayFast.packedGroup 6 0x4509800b08de0342002c08f13dd000e00180851452000c042810b0022009c0cc800507e22942002c085000a04f2001ca490002029c063800d000628a4068400d8096034424f8ad308fe119c23987bf001e0032008c00901ce000402580c701a211cc3db800f87e21f5a001c651040601c4034803500da0c0c1e285d7018601ec02c8ad4800300040b3806f0002000c04d802d019e00e401d8031004a1914252807c800b03cc06940038002026c05b8085029a066402080808003003c00080b9010a000c00280ab0e6d00160008005001e02e40428003019e00f4010806100220254066804914c2119c50a88148023021c022803d00c2008404e805300be022c06780470746051c0668a82801f00140678001007a01bc0108071027e019c01f8053081a003c186807f011207f41d1808b006e00bc0c58098801f01bc000800501720214033803d00e2008409f8053081a119c3bf800f00ae005a007c085019e0334220809f01a628a2002c0050002004400788028023000400280030e86045a007c43d00050016000808d000a119c23880b900b6228c054889a800b02e4042400180de05cc00780130002001405680d1002a05ac23386d712d2004200ac0d102d61b5c4b48467004228542388a21102a20342a380c88023008448e847111c6018406440058002004c007800500de004443780db002a0b04197846708e204b443880d310d10046008816b002b255c3b0849f01b6007c4fa83ab0b02025a008c085007e067c07780e3003a222456987cd08fe124408081068003004c0078001015e185c06880bb0159000600080059226085c10783cb00210006009808d001e185c000808501762192000c013001e0004002861701761cda000c013001e05cc30b8015000202ec26f400195a6185c038802110de03043e6895f025a041c36b8001134a02fa009c845002620043a180288027214c06c80c510a5003e037804301aa029c0cc800f016a21ea007c19902e628540cc8085100e20243bc8803001e004c4024025804203b40658057004903560218801014e05cc50a8198804b064c012404d809a02340754023870e008c068c81307e22442021c06f0086029c03c819901a2044421340d1833201e404281730026034423888690f1a220c458800e81a306fc44d407981b20212002c00510de01e446c4043841e01bc1e580a701a2004c02180a9033200440428a5b010a103c233879b117e003c445404396222924042820f08e61f043e187730f7e003c02140d3819e00840d2829b0002116a068c085018b11cc3dd80a913dd0136042804d10910306010891311121f3430b835d08da24240de829b07b102fe01084868093018414d8441009101be03780fc817b11bc2ad406f817211bc03781730622204a037c46f00dd00fe06780d7007d01be2ad8015004d019e01e813f00cd01260108049020a011a01fc20100dd009601f80610049011e01080491512011a057c0af127502d60888a20815b02b443c40b1800e006600c8612815702ac51040af82220af2056c3f1100500663c8801901571e44098400182260002054c171000100460088114814b0424000400f8022003a051c119000101460288000813f028c000404b8096000200ac015000100c60188000813b0574000409b82d2000204bc09f0001025605680008127053c000408b81160002048c0d3000100e601c8000811f02a4000408984ca0002043c1530001020e12c800080ff0294000407b812a000203bc09d000101ce1cc800080e305fc000406f89de0002034c2930001019e2308000804300840004065878e0002031c391000101860ad800080bf01dc000405987ce000202bc07b0001014e28f8000808b019c000403d8be6000201dc5ef000100d6000865100960c0c058401d800205fc09c8083061e08cc032839c80231414000400d81d20b0c3db400180220002004c05b0109000615e800d01720024000801d0976284a00ec001003a00642278852804b033c01280ed00dd00ce2398084803b11bc004400d81fa002600680b7001100460008553012d00360068009003a00340028009000202e401e400d801a02d40068851001a004453d402980062172008c00d001203bc0088473010d00460e18000801b004400480ef001a00cc01d887b033a02fc06a8305073a00a408780df017a03dc047814505622c2a006c0ef10061edc05f80d5060a0674006403380220024000803501721eec2278033001203bc05c87bb070e011402c87cc808b069402b40358012000405c8035008a2174022819d01de0e1c029891100b301c42764053833a03bc07881a5021e0e741828184808b02e40ce80ef03862114182811d0052043c4fd83bd01e2179407c403581aa05cc3584011801202e400080111002113c00c401180220002019c19d0fad00463a184bb10b9003608e810f01e203dc2d780f8801300240028011010a11cc0008009001a0214002847304861ef2008c001001200d4002808508e20694062852708a200cc121812910d227844fd8173061a004201ec17313c100d601a80ab0efd00d604280f5000a29844f04011834a01ac0bc816f053612c4119805f023e098a004c00914a20024403808500020044401801908e220344f080350bfa02bc40a401182c20002006c00d13c1002604284730012) (q (ReplayFast.packedGroup 3 0x63c04680ed009e15fa003c005000600cc02e4005816e000e0008003000a02e4003808500ee0c0401e809d034611c423386f501f6236a003c06100ee0c04153803d0042027404381a300a602cc2e283a2800b00040018005017202145148061010a00f404e805f010e011400b8467019a1dfc22080a4800b02e40044003801a00040018005010a003c07e8199000e002c00c800b011e0fc44fc400f810a21240cc80d90016200400d83cb00562852006c0010006002c002804c801701440358082800b000c0008005017a05d403a819d001500160008003001a0014047819d0236002e0058022800b0014429400d8006) (ReplayFast.packedGroup 1 0x242000c0b380050002001c0058003001202c403c4009806200e401d865100420184039806301460194049853907460244050844500aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477559 : (runProg 6 (evenMask 217) (s2477559,get4 s2477559 0) p2477559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h22 h28 h44 h58 h60 h64 h94 h106 h120 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3981,(R u1 Z3 1),(R u1 Z3 1)⟩,Z950,(R u37 Z1911 37),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z305 7),Z4052,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1200,(R u37 Z2294 37),Z3319⟩,⟨⟨Z540,Z4128,Z540,Z540⟩,Z1423,(R u121 Z2525 121),Z3620⟩,⟨Z778,Z1598,Z2753,Z3904⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3998,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1001,(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z340 7),(R Z4070 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1244 57),Z2349,Z3385⟩,⟨⟨(R Z596 u108 108),Z4146,(R Z596 u108 108),(R Z596 u108 108)⟩,(R u94 Z1528 94),Z2592,Z3746⟩,⟨Z805,(R u37 (R u1 Z1678 1) 37),Z2815,Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4015 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1070 u69 69),(R u121 Z2102 121),(R u94 Z3203 94)⟩,⟨⟨(R u65 Z415 65),Z4088,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2411,Z3472⟩,⟨Z652,(R u94 Z1545 94),Z2644,Z3816⟩,⟨Z878,Z1787,(R u57 Z2922 57),Z3945⟩⟩,⟨⟨⟨Z182,Z4033,Z182,Z182⟩,(R u7 Z1149 7),(R Z2220 u108 108),Z3257⟩,⟨⟨Z469,Z4109,Z469,Z469⟩,Z1367,Z2464,Z3570⟩,⟨(R u7 Z720 7),Z1569,(R u60 Z2667 60),Z3876⟩,⟨Z908,(R u37 Z1873 37),(R u121 Z2939 121),Z3962⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3985,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z964,(R u101 Z1934 101),(R u121 Z3037 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4056 u106 106),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1210,(R u101 Z2311 101),Z3324⟩,⟨⟨(R u44 Z550 44),(R Z4132 u106 106),(R u44 Z550 44),(R u44 Z550 44)⟩,Z1431,Z2553,Z3663⟩,⟨Z790,(R (R Z1627 u28 28) u30 30),(R Z2776 u22 22),Z3910⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4002 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1017,Z2011,(R u121 Z3138 121)⟩,⟨⟨Z360,Z4074,Z360,Z360⟩,(R u121 Z1268 121),Z2365,Z3424⟩,⟨⟨Z602,Z4151,Z602,Z602⟩,(R u94 Z1533 94),Z2601,Z3757⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1704 65) 101),Z2850,Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4019,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u94 Z1107 94),(R u44 Z2118 44),(R Z3232 u64 64)⟩,⟨⟨(R u65 Z424 65),Z4093,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1330,Z2418,Z3503⟩,⟨(R Z678 u30 30),(R u94 Z1551 94),Z2648,Z3829⟩,⟨Z892,Z1817,(R u57 Z2927 57),Z3949⟩⟩,⟨⟨⟨Z186,Z4038,Z186,Z186⟩,(R u71 Z1165 71),(R u60 (R u44 Z2229 44) 60),Z3261⟩,⟨⟨Z483,(R Z4114 u106 106),Z483,Z483⟩,Z1379,(R Z2482 u108 108),Z3577⟩,⟨(R u71 Z739 71),Z1583,Z2689,Z3881⟩,⟨Z912,(R u101 Z1889 101),(R u121 Z2943 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,(R u101 Z1939 101),(R u121 Z3041 121)⟩,⟨⟨(R u71 Z327 71),Z4060,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1222,Z2329,Z3333⟩,⟨⟨Z573,(R (R Z4136 u106 106) u120 120),Z573,Z573⟩,(R Z1446 u124 124),(R Z2565 u58 58),Z3670⟩,⟨Z796,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2797,Z3918⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4006 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1021,Z2050,Z3158⟩,⟨⟨(R u71 Z368 71),Z4079,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1276 121),Z2375,Z3430⟩,⟨⟨(R Z621 u5 5),Z4156,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 Z1537 94),Z2619,Z3775⟩,⟨(R u65 Z845 65),Z1732,Z2866,Z3937⟩⟩,⟨⟨⟨Z154,Z4024,Z154,Z154⟩,(R u94 Z1119 94),Z2170,(R Z3236 u64 64)⟩,⟨⟨Z446,Z4101,Z446,Z446⟩,Z1355,Z2434,Z3519⟩,⟨(R u94 Z698 94),Z1557,(R u60 Z2656 60),Z3841⟩,⟨Z899,Z1848,(R u121 Z2931 121),Z3953⟩⟩,⟨⟨⟨Z285,Z4042,Z285,Z285⟩,(R u71 Z1172 71),(R u60 (R u44 Z2237 44) 60),Z3294⟩,⟨⟨Z515,Z4118,Z515,Z515⟩,Z1388,(R Z2486 u108 108),Z3593⟩,⟨(R u71 Z751 71),Z1588,(R u37 Z2708 37),Z3886⟩,⟨Z926,(R u101 Z1895 101),(R u121 Z2979 121),(R Z3971 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3993,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z996 u28 28),(R u37 (R u7 Z1962 7) 37),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z332 71),Z4066,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1233 u120 120),Z2342,Z3341⟩,⟨⟨Z583,Z4141,Z583,Z583⟩,(R Z1472 u30 30),Z2588,Z3696⟩,⟨Z801,Z1639,(R Z2803 u120 120),(R Z3922 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4010 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1050,(R Z2060 u120 120),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z387,Z4084,Z387,Z387⟩,Z1282,Z2382,Z3449⟩,⟨⟨(R Z647 u69 69),Z4161,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u94 Z1541 94),Z2639,Z3783⟩,⟨Z859,Z1754,(R Z2884 u64 64),(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z178,Z4028,Z178,Z178⟩,(R u7 Z1139 7),Z2211,Z3246⟩,⟨⟨Z457,(R Z4105 u106 106),Z457,Z457⟩,(R Z1363 u28 28),(R u44 Z2442 44),Z3564⟩,⟨(R u7 Z710 7),Z1562,(R u60 Z2662 60),Z3868⟩,⟨Z904,Z1867,(R u121 Z2935 121),Z3958⟩⟩,⟨⟨⟨Z293,(R Z4046 u120 120),Z293,Z293⟩,Z1187,(R u60 (R u44 Z2243 44) 60),(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z526,Z4122,Z526,Z526⟩,Z1392,Z2511,Z3615⟩,⟨Z768,Z1592,(R u101 Z2738 101),Z3899⟩,⟨Z944,(R u101 Z1901 101),(R u60 (R u57 Z3000 57) 60),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3982,(R u1 Z5 1),(R u1 Z5 1)⟩,Z952,(R u37 Z1913 37),(R u57 Z3012 57)⟩,⟨⟨(R u7 Z306 7),Z4053,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1202,(R u101 Z2304 101),Z3320⟩,⟨⟨Z541,Z4129,Z541,Z541⟩,Z1425,(R u121 Z2529 121),Z3635⟩,⟨Z780,Z1600,Z2755,Z3905⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3999 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1002,(R u101 (R u71 Z1997 71) 101),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z341 7),Z4071,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1245 57),Z2351,Z3386⟩,⟨⟨(R Z597 u108 108),Z4147,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u94 Z1530 94),Z2593,Z3752⟩,⟨Z808,(R u101 (R u65 Z1692 65) 101),Z2824,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4016 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1075 u69 69),(R u121 Z2106 121),(R u94 Z3204 94)⟩,⟨⟨(R u65 Z418 65),Z4090,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1312 u28 28) u58 58),Z2412,Z3488⟩,⟨Z656,(R u94 Z1546 94),Z2645,Z3823⟩,⟨Z879,Z1799,(R u57 Z2923 57),Z3946⟩⟩,⟨⟨⟨Z183,Z4034,Z183,Z183⟩,(R u71 Z1158 71),(R Z2221 u108 108),Z3258⟩,⟨⟨Z477,(R Z4110 u120 120),Z477,Z477⟩,Z1372,Z2470,Z3572⟩,⟨(R u7 Z723 7),Z1580,Z2676,Z3877⟩,⟨Z909,(R u37 Z1879 37),(R u121 Z2940 121),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3986,(R u65 Z19 65),(R u65 Z19 65)⟩,Z966,(R u101 Z1936 101),(R u121 Z3038 121)⟩,⟨⟨(R u71 Z319 71),Z4057,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1213,(R u101 Z2313 101),Z3326⟩,⟨⟨(R u44 Z553 44),(R Z4133 u106 106),(R u44 Z553 44),(R u44 Z553 44)⟩,Z1432,Z2560,Z3665⟩,⟨Z791,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2784,Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4003 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1018,Z2032,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z365 71),(R Z4075 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1270 121),Z2369,Z3425⟩,⟨⟨Z605,Z4152,Z605,Z605⟩,(R u94 Z1534 94),Z2615,Z3759⟩,⟨(R u1 Z821 1),Z1712,(R Z2855 u120 120),(R Z3931 u120 120)⟩⟩,⟨⟨⟨Z141,Z4021,Z141,Z141⟩,(R u94 Z1111 94),(R u44 Z2121 44),(R Z3233 u64 64)⟩,⟨⟨(R u65 Z427 65),Z4094,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u94 Z1331 94),Z2420,Z3505⟩,⟨(R u94 Z681 94),Z1553,(R u60 Z2649 60),Z3830⟩,⟨Z894,Z1818,(R u57 Z2928 57),Z3950⟩⟩,⟨⟨⟨Z187,Z4039,Z187,Z187⟩,(R u71 Z1167 71),(R u60 (R u44 Z2231 44) 60),Z3262⟩,⟨⟨(R Z491 u106 106),(R Z4115 u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,Z1381,(R Z2483 u108 108),Z3579⟩,⟨(R u71 Z740 71),Z1584,(R (R Z2694 u120 120) u124 124),Z3882⟩,⟨Z915,(R u101 Z1890 101),(R u121 Z2944 121),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3990 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,Z977,(R u101 Z1940 101),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u71 Z328 71),(R Z4061 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1225,Z2332,Z3335⟩,⟨⟨Z574,(R Z4138 u106 106),Z574,Z574⟩,Z1447,Z2568,Z3689⟩,⟨Z797,(R u94 Z1634 94),Z2798,Z3919⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4007 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,Z2052,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4080,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1277 121),(R Z2378 u106 106),Z3443⟩,⟨⟨(R Z625 u5 5),Z4157,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u94 Z1538 94),Z2621,Z3776⟩,⟨(R u65 Z849 65),Z1734,Z2872,Z3938⟩⟩,⟨⟨⟨Z160,(R Z4025 u106 106),Z160,Z160⟩,Z1125,(R u44 Z2179 44),Z3239⟩,⟨⟨Z450,Z4102,Z450,Z450⟩,Z1358,Z2435,Z3521⟩,⟨Z700,Z1558,(R u60 Z2658 60),Z3854⟩,⟨Z901,Z1851,(R u121 Z2932 121),Z3954⟩⟩,⟨⟨⟨Z286,Z4043,Z286,Z286⟩,(R u71 Z1174 71),(R u60 (R u44 Z2239 44) 60),Z3300⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,Z1389,(R Z2487 u108 108),Z3596⟩,⟨Z754,Z1589,(R u37 Z2710 37),Z3895⟩,⟨Z932,(R u101 Z1896 101),(R u121 Z2981 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3994,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z998,(R u37 (R u7 Z1971 7) 37),(R u57 Z3111 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4067,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1235,Z2345,Z3353⟩,⟨⟨Z593,Z4142,Z593,Z593⟩,(R u94 Z1475 94),Z2589,Z3708⟩,⟨Z802,Z1641,Z2806,Z3923⟩⟩,⟨⟨⟨Z87,(R Z4011 u22 22),Z87,Z87⟩,Z1054,(R Z2061 u120 120),Z3186⟩,⟨⟨(R u1 Z389 1),(R Z4085 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1288,Z2392,Z3452⟩,⟨⟨(R Z649 u69 69),(R Z4163 u120 120),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u94 Z1542 94),Z2641,Z3784⟩,⟨Z864,(R Z1760 u106 106),(R Z2885 u64 64),Z3942⟩⟩,⟨⟨⟨Z179,Z4029,Z179,Z179⟩,(R u7 Z1141 7),(R Z2217 u108 108),Z3247⟩,⟨⟨Z459,Z4106,Z459,Z459⟩,(R Z1364 u28 28),(R u44 Z2448 44),Z3566⟩,⟨(R u7 Z713 7),Z1563,Z2663,Z3873⟩,⟨Z905,(R Z1868 u108 108),(R u121 Z2936 121),Z3959⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4048,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1189,(R u37 Z2278 37),(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z529,Z4123,Z529,Z529⟩,Z1393,(R u121 Z2516 121),Z3616⟩,⟨Z770,Z1594,(R u101 Z2740 101),Z3900⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z3001 57) 60),(R Z3976 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3983,(R u1 Z6 1),(R u1 Z6 1)⟩,Z958,(R u101 Z1932 101),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z315 7),Z4054,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1205 u22 22),(R u101 Z2307 101),Z3321⟩,⟨⟨Z545,Z4130,Z545,Z545⟩,Z1426,Z2541,Z3647⟩,⟨Z785,Z1603,Z2764,Z3906⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4000 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1004,(R u101 (R u71 Z1999 71) 101),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z342 7),Z4072,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1248 57),Z2358,Z3390⟩,⟨⟨(R Z598 u108 108),Z4148,(R Z598 u108 108),(R Z598 u108 108)⟩,(R u94 Z1531 94),Z2594,Z3753⟩,⟨Z811,(R u101 (R u65 Z1698 65) 101),Z2843,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4017,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u94 Z1104 94),(R u121 Z2109 121),Z3205⟩,⟨⟨(R u65 Z421 65),Z4091,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1313 u30 30) u58 58),Z2414,Z3500⟩,⟨Z661,(R u94 Z1549 94),Z2646,Z3826⟩,⟨(R Z887 u22 22),Z1813,(R u57 Z2924 57),Z3947⟩⟩,⟨⟨⟨Z184,Z4035,Z184,Z184⟩,(R u71 Z1161 71),Z2222,Z3259⟩,⟨⟨Z478,Z4112,Z478,Z478⟩,Z1375,Z2475,Z3574⟩,⟨(R u71 Z733 71),Z1581,Z2677,Z3879⟩,⟨Z910,(R u37 Z1880 37),(R u121 Z2941 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,(R u101 Z1937 101),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z320 71),Z4058,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1219,(R u101 Z2316 101),Z3328⟩,⟨⟨(R u44 Z559 44),(R Z4134 u106 106),(R u44 Z559 44),(R u44 Z559 44)⟩,Z1434,(R Z2562 u58 58),Z3666⟩,⟨Z794,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2786,Z3915⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4004 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1019,Z2033,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z366 71),Z4077,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1271 121),Z2370,Z3427⟩,⟨⟨Z609,Z4153,Z609,Z609⟩,(R u94 Z1535 94),Z2616,Z3763⟩,⟨(R u1 Z823 1),Z1726,(R Z2856 u120 120),(R Z3932 u120 120)⟩⟩,⟨⟨⟨Z152,Z4022,Z152,Z152⟩,(R u94 Z1113 94),(R u44 Z2130 44),(R Z3234 u64 64)⟩,⟨⟨Z436,(R Z4095 u120 120),Z436,Z436⟩,Z1338,Z2427,Z3512⟩,⟨(R u94 Z694 94),Z1554,(R u60 Z2652 60),Z3833⟩,⟨Z895,Z1845,(R (R u57 Z2929 57) u58 58),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z189,Z4040,Z189,Z189⟩,(R u71 Z1169 71),(R u60 (R u44 Z2233 44) 60),Z3263⟩,⟨⟨Z493,Z4116,Z493,Z493⟩,Z1384,(R Z2484 u108 108),Z3589⟩,⟨(R u71 Z742 71),Z1585,(R u37 Z2703 37),Z3883⟩,⟨Z916,(R u101 Z1891 101),(R u121 Z2945 121),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z992 u28 28),Z1957,Z3105⟩,⟨⟨(R u71 Z330 71),Z4064,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1231 u120 120),Z2335,Z3337⟩,⟨⟨Z577,(R Z4139 u106 106),Z577,Z577⟩,(R Z1469 u30 30),Z2577,Z3690⟩,⟨Z799,(R u94 Z1635 94),Z2799,Z3920⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4008 u22 22) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,Z2055,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4082,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1279 121),(R Z2380 u106 106),Z3445⟩,⟨⟨Z631,(R Z4158 u120 120),Z631,Z631⟩,(R u94 Z1539 94),Z2626,Z3778⟩,⟨(R u65 Z851 65),Z1750,(R Z2880 u64 64),Z3939⟩⟩,⟨⟨⟨Z161,Z4026,Z161,Z161⟩,(R u7 Z1132 7),Z2207,Z3241⟩,⟨⟨Z452,Z4103,Z452,Z452⟩,Z1361,(R u44 Z2436 44),Z3545⟩,⟨Z705,Z1559,Z2660,Z3861⟩,⟨Z902,(R Z1865 u108 108),(R u121 Z2933 121),Z3955⟩⟩,⟨⟨⟨Z287,Z4044,Z287,Z287⟩,(R u71 Z1175 71),(R u60 (R u44 Z2240 44) 60),Z3306⟩,⟨⟨Z523,Z4120,Z523,Z523⟩,Z1390,Z2488,Z3613⟩,⟨Z758,Z1590,(R u37 Z2716 37),Z3896⟩,⟨Z938,(R u101 Z1898 101),(R (R Z2998 u106 106) u124 124),Z3973⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3995 u120 120),Z35,Z35⟩,Z999,(R u37 (R u7 Z1973 7) 37),(R u57 Z3112 57)⟩,⟨⟨Z334,Z4068,Z334,Z334⟩,(R u57 Z1239 57),Z2346,Z3382⟩,⟨⟨(R Z594 u108 108),(R Z4143 u120 120),(R Z594 u108 108),(R Z594 u108 108)⟩,Z1499,Z2590,Z3710⟩,⟨Z803,Z1657,Z2808,Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4012 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1058,Z2064,(R u94 Z3188 94)⟩,⟨⟨(R u1 Z392 1),(R Z4086 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1309 u28 28) u30 30),Z2404,Z3454⟩,⟨⟨(R Z650 u69 69),(R Z4164 u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,(R u94 Z1543 94),Z2642,Z3789⟩,⟨Z866,(R Z1763 u106 106),(R u57 Z2919 57),Z3943⟩⟩,⟨⟨⟨Z180,(R Z4030 u120 120),Z180,Z180⟩,(R u7 Z1145 7),(R Z2218 u108 108),Z3251⟩,⟨⟨Z460,Z4107,Z460,Z460⟩,(R Z1365 u28 28),(R Z2459 u64 64),Z3568⟩,⟨(R u7 Z714 7),Z1566,(R u60 Z2664 60),Z3874⟩,⟨Z906,(R Z1869 u108 108),(R u121 Z2937 121),Z3960⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4049,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1191,(R u37 Z2285 37),Z3317⟩,⟨⟨Z535,(R Z4124 u120 120),Z535,Z535⟩,Z1421,(R u121 Z2519 121),Z3618⟩,⟨Z772,Z1595,(R u101 Z2742 101),(R Z3901 u22 22)⟩,⟨Z947,Z1905,(R u60 (R u57 Z3002 57) 60),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3984,(R u1 Z7 1),(R u1 Z7 1)⟩,Z961,(R u101 Z1933 101),(R u121 Z3036 121)⟩,⟨⟨(R u7 Z316 7),Z4055,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1209,(R u101 Z2310 101),Z3322⟩,⟨⟨Z546,Z4131,Z546,Z546⟩,Z1428,Z2542,Z3661⟩,⟨Z788,Z1606,Z2767,Z3908⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4001 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1012,(R u101 (R u71 Z2000 71) 101),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z343 7),Z4073,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1265 121),Z2359,Z3397⟩,⟨⟨Z599,(R Z4149 u120 120),Z599,Z599⟩,(R u94 Z1532 94),Z2595,Z3756⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1703 65) 101),Z2845,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4018,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1106,(R Z2112 u106 106),Z3211⟩,⟨⟨(R u65 Z422 65),Z4092,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2415,Z3501⟩,⟨(R Z673 u30 30),(R u94 Z1550 94),Z2647,Z3827⟩,⟨Z891,Z1814,(R u57 Z2925 57),Z3948⟩⟩,⟨⟨⟨Z185,Z4037,Z185,Z185⟩,(R u71 Z1163 71),(R u60 (R u44 Z2226 44) 60),Z3260⟩,⟨⟨Z480,Z4113,Z480,Z480⟩,Z1378,Z2477,Z3575⟩,⟨(R u71 Z736 71),Z1582,Z2683,Z3880⟩,⟨Z911,(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R u101 Z1938 101),(R u121 Z3040 121)⟩,⟨⟨(R u71 Z321 71),Z4059,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1220,Z2325,Z3331⟩,⟨⟨(R u44 Z564 44),(R Z4135 u106 106),(R u44 Z564 44),(R u44 Z564 44)⟩,Z1437,(R Z2563 u58 58),Z3668⟩,⟨Z795,(R (R Z1631 u28 28) u64 64),Z2796,Z3916⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4005 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1020,Z2048,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z367 71),Z4078,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1274 121),Z2371,Z3428⟩,⟨⟨(R Z620 u5 5),(R Z4154 u120 120),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u94 Z1536 94),Z2618,Z3773⟩,⟨(R u65 Z840 65),Z1729,Z2860,Z3936⟩⟩,⟨⟨⟨Z153,Z4023,Z153,Z153⟩,(R u94 Z1117 94),(R Z2142 u58 58),(R Z3235 u64 64)⟩,⟨⟨Z440,(R Z4096 u120 120),Z440,Z440⟩,Z1341,Z2432,Z3515⟩,⟨(R u94 Z697 94),Z1556,(R u60 Z2655 60),Z3837⟩,⟨Z897,Z1847,(R u121 Z2930 121),Z3952⟩⟩,⟨⟨⟨Z284,(R Z4041 u106 106),Z284,Z284⟩,(R u71 Z1171 71),(R u60 (R u44 Z2235 44) 60),Z3293⟩,⟨⟨Z514,Z4117,Z514,Z514⟩,Z1385,Z2485,Z3591⟩,⟨(R u71 Z748 71),Z1586,(R u37 Z2706 37),Z3884⟩,⟨Z917,(R u101 Z1892 101),(R u121 Z2977 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z995 u28 28),Z1958,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z331 71),Z4065,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1232 u120 120),Z2339,Z3339⟩,⟨⟨Z578,Z4140,Z578,Z578⟩,(R Z1470 u30 30),Z2587,Z3691⟩,⟨Z800,Z1637,(R Z2800 u120 120),(R Z3921 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4009 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1046 u5 5) u22 22),(R Z2058 u120 120),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z386,Z4083,Z386,Z386⟩,(R u121 Z1280 121),(R Z2381 u106 106),Z3447⟩,⟨⟨Z632,Z4160,Z632,Z632⟩,(R u94 Z1540 94),Z2627,Z3780⟩,⟨(R u65 Z854 65),Z1751,(R Z2881 u64 64),Z3940⟩⟩,⟨⟨⟨Z163,Z4027,Z163,Z163⟩,(R u7 Z1135 7),Z2209,Z3245⟩,⟨⟨Z456,Z4104,Z456,Z456⟩,(R Z1362 u28 28),Z2439,Z3563⟩,⟨(R u7 Z707 7),Z1560,(R u60 Z2661 60),Z3866⟩,⟨Z903,(R Z1866 u108 108),(R u121 Z2934 121),(R Z3956 u120 120)⟩⟩,⟨⟨⟨Z290,Z4045,Z290,Z290⟩,Z1182,(R u60 (R u44 Z2242 44) 60),(R (R Z3311 u120 120) u124 124)⟩,⟨⟨Z525,Z4121,Z525,Z525⟩,Z1391,(R u57 Z2490 57),Z3614⟩,⟨Z761,Z1591,(R u101 Z2729 101),Z3898⟩,⟨Z940,(R u101 Z1899 101),Z2999,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3997,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1000,(R u37 (R u7 Z1974 7) 37),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z339 7),Z4069,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1242 57),Z2348,Z3384⟩,⟨⟨(R Z595 u108 108),Z4145,(R Z595 u108 108),(R Z595 u108 108)⟩,(R u94 Z1527 94),Z2591,Z3713⟩,⟨Z804,(R u37 (R u1 Z1666 1) 37),Z2811,Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4013 u22 22) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1060,(R u57 Z2067 57),(R u94 Z3193 94)⟩,⟨⟨(R u1 Z398 1),Z4087,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2409,Z3469⟩,⟨⟨(R Z651 u69 69),Z4167,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u94 Z1544 94),Z2643,Z3810⟩,⟨Z873,Z1765,(R u57 Z2920 57),Z3944⟩⟩,⟨⟨⟨Z181,Z4032,Z181,Z181⟩,(R u7 Z1146 7),(R Z2219 u108 108),Z3253⟩,⟨⟨Z467,Z4108,Z467,Z467⟩,(R Z1366 u28 28),Z2463,Z3569⟩,⟨(R u7 Z716 7),Z1568,(R u60 Z2665 60),Z3875⟩,⟨Z907,(R Z1870 u108 108),(R u121 Z2938 121),(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4050,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1199,(R u37 Z2291 37),Z3318⟩,⟨⟨Z538,(R Z4125 u120 120),Z538,Z538⟩,Z1422,(R u121 Z2523 121),Z3619⟩,⟨Z774,Z1597,Z2748,(R Z3902 u22 22)⟩,⟨Z948,(R u37 Z1906 37),(R u60 (R u57 Z3003 57) 60),(R Z3980 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477559 ok2477559)
