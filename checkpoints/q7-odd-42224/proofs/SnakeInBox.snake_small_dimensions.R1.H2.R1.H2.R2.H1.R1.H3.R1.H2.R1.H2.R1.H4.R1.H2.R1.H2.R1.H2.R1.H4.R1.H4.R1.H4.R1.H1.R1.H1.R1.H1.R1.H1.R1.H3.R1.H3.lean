import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2482506 : Store4 := (node (node (node (node (node (lf 1204357) (lf 101717107974313) (lf 15906726059) (lf 1204357)) (node (lf 118209782161559) (lf 17248559281) (lf 811059) (lf 118209782161559)) (node (lf 123705863905425) (lf 121510599237829) (lf 1277980) (lf 123705863905425)) (node (lf 1053944579064430763) (lf 69825498701911) (lf 102266661453876) (lf 1053944579064430763))) (node (node (lf 92919001391241) (lf 104466155389082) (lf 139104127639781) (lf 92919001391241)) (node (lf 6789122479188201341064) (lf 15436677319) (lf 2072701) (lf 6789122479188201341064)) (node (lf 99517413499043) (lf 119311441764505) (lf 85772107743256) (lf 99517413499043)) (node (lf 12819226795) (lf 123710025179297) (lf 131953610063926) (lf 12819226795))) (node (node (lf 14026940553) (lf 16980123805) (lf 140203907735783) (lf 14026940553)) (node (lf 10537361557) (lf 181426532859980) (lf 1153061708313116862) (lf 10537361557)) (node (lf 100617059377319) (lf 122060556427418) (lf 109961632350236) (lf 100617059377319)) (node (lf 132504104607917) (lf 59380406698052) (lf 139650862661696) (lf 132504104607917))) (node (node (lf 117108525670547) (lf 106115691372719) (lf 132507192107185) (lf 117108525670547)) (node (lf 53330676293657) (lf 62128917192777) (lf 3211553) (lf 53330676293657)) (node (lf 128104447402121) (lf 139103053766869) (lf 123156577386536) (lf 128104447402121)) (node (lf 3557064724) (lf 131407143297191) (lf 138553766936676) (lf 3557064724)))) (node (node (node (lf 10000343173) (lf 101717107875993) (lf 68726792478821) (lf 10000343173)) (node (lf 1253401) (lf 117111747322053) (lf 2089175) (lf 1253401)) (node (lf 11208532131) (lf 990910679573102740) (lf 1490998) (lf 11208532131)) (node (lf 26941055131685) (lf 123710025195679) (lf 117659824472116) (lf 26941055131685))) (node (node (lf 756688309946753156) (lf 16980123835) (lf 132507057823917) (lf 756688309946753156)) (node (lf 7969822190145161560200) (lf 598084) (lf 68727664902236) (lf 7969822190145161560200)) (node (lf 95119098552453) (lf 123709622493337) (lf 102264782405656) (lf 95119098552453)) (node (lf 8781505959783715651750) (lf 123709890896033) (lf 117660227125306) (lf 8781505959783715651750))) (node (node (lf 10134659219) (lf 16979959965) (lf 1080995317913796782) (lf 10134659219)) (node (lf 14832345229) (lf 15705260236) (lf 141304358904033) (lf 14832345229)) (node (lf 1035927981531652258) (lf 68725718605853) (lf 126454307012636) (lf 1035927981531652258)) (node (lf 132503030800529) (lf 130307766132901) (lf 138551887888456) (lf 132503030800529))) (node (node (lf 99516071190661) (lf 140200686117023) (lf 132507057660081) (lf 99516071190661)) (node (lf 106113677910173) (lf 132505178546321) (lf 3195211) (lf 106113677910173)) (node (lf 6789194545579406164104) (lf 139103322218701) (lf 98967589650476) (lf 6789194545579406164104)) (node (lf 101167217803412) (lf 128108608659625) (lf 139654889193596) (lf 101167217803412)))) (node (node (node (lf 11074117765) (lf 106115288604825) (lf 68727060930637) (lf 11074117765)) (node (lf 88520954929301) (lf 125907571875973) (lf 1761463) (lf 88520954929301)) (node (lf 1351717) (lf 1761367) (lf 1736788) (lf 1351717)) (node (lf 11879686309) (lf 1144037465621446814) (lf 131953475846196) (lf 11879686309))) (node (node (lf 918820095555379332) (lf 12550774941) (lf 139104127590573) (lf 918820095555379332)) (node (lf 120407194820755) (lf 128107132035269) (lf 16980484317) (lf 120407194820755)) (node (lf 125905424130181) (lf 1008925627905638552) (lf 131951596797976) (lf 125905424130181)) (node (lf 62126769446957) (lf 9445746397716005191840) (lf 139650460008506) (lf 62126769446957))) (node (node (lf 29139004497941) (lf 35738356244535) (lf 1974385) (lf 29139004497941)) (node (lf 10671579287) (lf 7315628109) (lf 141304224686273) (lf 10671579287)) (node (lf 393257) (lf 68725718556749) (lf 94569274638376) (lf 393257)) (node (lf 3959857203) (lf 129757741613220) (lf 131955623329876) (lf 3959857203))) (node (node (lf 117110136283269) (lf 7084410014100092207262) (lf 8892402629997261095088) (lf 117110136283269)) (node (lf 123708011454623) (lf 1080987069898653840) (lf 3195229) (lf 123708011454623)) (node (lf 8560118009301034123400) (lf 139103053717661) (lf 116559775957036) (lf 8560118009301034123400)) (node (lf 450610) (lf 132506789388457) (lf 450610) (lf 450610)))) (node (node (node (lf 13221798021) (lf 549473243359494170) (lf 68726792429613) (lf 13221798021)) (node (lf 119307280507017) (lf 1026932878649892996) (lf 8389615675) (lf 119307280507017)) (node (lf 55528894341157) (lf 770135) (lf 1884262) (lf 55528894341157)) (node (lf 11879702695) (lf 53332488618016) (lf 105565330604086) (lf 11879702695))) (node (node (lf 1433759) (lf 12953493661) (lf 69826572574823) (lf 1433759)) (node (lf 18143888236565) (lf 8560226109437932765320) (lf 69827176546398) (lf 18143888236565)) (node (lf 8412526040113556504708) (lf 6241869907) (lf 98966515908636) (lf 8412526040113556504708)) (node (lf 106114751783081) (lf 6913040483) (lf 125357211287616) (lf 106114751783081))) (node (node (lf 1243039678521868309) (lf 106115691405495) (lf 62129789599792) (lf 1243039678521868309)) (node (lf 1318945) (lf 13758931085) (lf 1157564759124213952) (lf 1318945)) (node (lf 128104447402149) (lf 105181121531399715726917660) (lf 105564391079976) (lf 128104447402149)) (node (lf 3557179428) (lf 7382818914) (lf 131955757547606) (lf 3557179428))) (node (node (lf 100615582834835) (lf 4362469408) (lf 1007715) (lf 100615582834835)) (node (lf 106113677893777) (lf 50583239802948) (lf 3309933) (lf 106113677893777)) (node (lf 129205167038635) (lf 9298154428528259072156) (lf 131952938975276) (lf 129205167038635)) (node (lf 12819292311) (lf 1049465172316979368) (lf 12819292311) (lf 12819292311))))) (node (node (node (node (lf 1335429) (lf 101717107974297) (lf 130857723322538) (lf 1335429)) (node (lf 100615985488019) (lf 9445602264933327044768) (lf 679987) (lf 100615985488019)) (node (lf 123708011454617) (lf 119311307415701) (lf 1376296) (lf 123708011454617)) (node (lf 1053944578930204834) (lf 1576312652513886294) (lf 105565196386356) (lf 1053944578930204834))) (node (node (lf 110511187435657) (lf 12953542837) (lf 130307900350637) (lf 110511187435657)) (node (lf 7969822190145161576596) (lf 15436792007) (lf 68727664902236) (lf 7969822190145161576596)) (node (lf 125905692565667) (lf 123709622509721) (lf 92369177608216) (lf 125905692565667)) (node (lf 12819226791) (lf 123709890961617) (lf 138550679928886) (lf 12819226791))) (node (node (lf 11879587985) (lf 12148121757) (lf 132507192058031) (lf 11879587985)) (node (lf 10805813397) (lf 1794253) (lf 141304359002353) (lf 10805813397)) (node (lf 127005338443943) (lf 1810525) (lf 117658213859356) (lf 127005338443943)) (node (lf 132503030833297) (lf 59380406698020) (lf 117661166649416) (lf 132503030833297))) (node (node (lf 117110136283283) (lf 106115691372703) (lf 141303419347177) (lf 117110136283283)) (node (lf 1297089471455658008) (lf 132506252353741) (lf 3326241) (lf 1297089471455658008)) (node (lf 101716705222821) (lf 123709890928845) (lf 125355600674856) (lf 101716705222821)) (node (lf 12416622757) (lf 1071984270166769830) (lf 139653278580836) (lf 12416622757)))) (node (node (node (lf 11074084997) (lf 106115288703145) (lf 68726792478765) (lf 11074084997)) (node (lf 204820) (lf 125907840344261) (lf 2089143) (lf 204820)) (node (lf 11476967587) (lf 120960776315028) (lf 1523770) (lf 11476967587)) (node (lf 26941055082509) (lf 140202833862871) (lf 123157382692916) (lf 26941055082509))) (node (node (lf 900803498022609028) (lf 12550840493) (lf 139104396091597) (lf 900803498022609028)) (node (lf 1269787) (lf 655433) (lf 8389492828) (lf 1269787)) (node (lf 125905692598437) (lf 119311307448473) (lf 116558433779736) (lf 125905692598437)) (node (lf 1450033) (lf 123709622460577) (lf 125356808634426) (lf 1450033))) (node (node (lf 10403094675) (lf 864793395117523100) (lf 1144046262788374702) (lf 10403094675)) (node (lf 10805829787) (lf 5436448837) (lf 141304358904001) (lf 10805829787)) (node (lf 1384489) (lf 68725987057749) (lf 131951865233436) (lf 1384489)) (node (lf 132504104607889) (lf 129757943210180) (lf 139651399532616) (lf 132504104607889))) (node (node (lf 117108257235077) (lf 105015911309487) (lf 141303419314385) (lf 117108257235077)) (node (lf 123705863954589) (lf 132506252353681) (lf 3260747) (lf 123705863954589)) (node (lf 8560118009301034123428) (lf 123709890863261) (lf 100067101294636) (lf 8560118009301034123428)) (node (lf 1499191) (lf 132506789404873) (lf 1499191) (lf 1499191)))) (node (node (node (lf 13221601413) (lf 864792845495992488) (lf 68727060930605) (lf 13221601413)) (node (lf 84122774184073) (lf 125908377247941) (lf 8523849851) (lf 84122774184073)) (node (lf 29140078370853) (lf 6308946002) (lf 1753174) (lf 29140078370853)) (node (lf 11611185293) (lf 1144036915530088606) (lf 138550545711156) (lf 11611185293))) (node (node (lf 918828892453707908) (lf 16980074669) (lf 130307497500845) (lf 918828892453707908)) (node (lf 837756402579759250) (lf 128107668971721) (lf 140754468831452) (lf 837756402579759250)) (node (lf 125906229502117) (lf 977398781112287384) (lf 138548666662936) (lf 125906229502117)) (node (lf 62126769446953) (lf 9445746397716005126304) (lf 109964048269376) (lf 62126769446953))) (node (node (lf 46731190542357) (lf 69823350956091) (lf 62129856946225) (lf 46731190542357)) (node (lf 12819095707) (lf 14832771277) (lf 141304224555201) (lf 12819095707)) (node (lf 3221561380) (lf 68725718556701) (lf 98967321215016) (lf 3221561380)) (node (lf 3959873587) (lf 1062977070777794724) (lf 138552693194836) (lf 3959873587))) (node (node (lf 6641530511650192507012) (lf 1581121) (lf 9445818464107209818288) (lf 6641530511650192507012)) (node (lf 88521223381137) (lf 5839167571) (lf 3277149) (lf 88521223381137)) (node (lf 8560118009301034107016) (lf 9298167940976811344076) (lf 117659287601196) (lf 8560118009301034107016)) (node (lf 507959) (lf 128108474212521) (lf 507959) (lf 507959)))) (node (node (node (lf 92918464454789) (lf 549473243359428634) (lf 110016382146554406048989228) (lf 92918464454789)) (node (lf 101715631349909) (lf 1026937276964839556) (lf 8523833451) (lf 101715631349909)) (node (lf 95119098552483) (lf 999917878962077846) (lf 1966192) (lf 95119098552483)) (node (lf 12819243183) (lf 123710025212121) (lf 116560447045686) (lf 12819243183))) (node (node (lf 11678236816) (lf 16980123829) (lf 1648379043718709350) (lf 11678236816)) (node (lf 51129505521685) (lf 8560262138234951729288) (lf 69827176546366) (lf 51129505521685)) (node (lf 96218610196643) (lf 14967087323) (lf 100066027552796) (lf 96218610196643)) (node (lf 132503030849705) (lf 7181492323) (lf 126456722931776) (lf 132503030849705))) (node (node (lf 86321931657363) (lf 106115691405487) (lf 62129655382064) (lf 86321931657363)) (node (lf 35736342732825) (lf 15906611405) (lf 3285391) (lf 35736342732825)) (node (lf 97318121824393) (lf 123709890978005) (lf 109962437656616) (lf 97318121824393)) (node (lf 3557179412) (lf 843874) (lf 138552827412566) (lf 3557179412))) (node (node (lf 118207768879251) (lf 12953575601) (lf 1007699) (lf 118207768879251)) (node (lf 123705863938193) (lf 50583239802900) (lf 3211631) (lf 123705863938193)) (node (lf 102816082649251) (lf 9298167940976408625308) (lf 138550008840236) (lf 102816082649251)) (node (lf 12282290327) (lf 1080992019110232232) (lf 12282290327) (lf 12282290327))))) (node (node (node (node (lf 1335443) (lf 106115288719529) (lf 1941613) (lf 1335443)) (node (lf 963870386017198226) (lf 1613893) (lf 67076786634802) (lf 963870386017198226)) (node (lf 123708011454609) (lf 121510330671253) (lf 1409068) (lf 123708011454609)) (node (lf 1053944579064422562) (lf 123710025195735) (lf 109963242962996) (lf 1053944579064422562))) (node (node (lf 110512261177481) (lf 12953542829) (lf 139104396091621) (lf 110512261177481)) (node (lf 7969822186296669536392) (lf 1646665) (lf 8389607532) (lf 7969822186296669536392)) (node (lf 125906229436579) (lf 119311441666201) (lf 98966247473176) (lf 125906229436579)) (node (lf 16040452263) (lf 123709890961569) (lf 105565599039546) (lf 16040452263))) (node (node (lf 14027202705) (lf 16980025517) (lf 140203907735727) (lf 14027202705)) (node (lf 10537312397) (lf 1925325) (lf 141304359002337) (lf 10537312397)) (node (lf 127005875314855) (lf 68725987057755) (lf 123155772080156) (lf 127005875314855)) (node (lf 106114751733905) (lf 55531914428452) (lf 125357748158536) (lf 106114751733905))) (node (node (lf 86321931657349) (lf 140200686117047) (lf 132507057856721) (lf 86321931657349)) (node (lf 1297089473536073756) (lf 132506252353737) (lf 3326257) (lf 1297089473536073756)) (node (lf 97318121808009) (lf 139103322218709) (lf 131952670539816) (lf 97318121808009)) (node (lf 12416622741) (lf 132506789404901) (lf 138554572243056) (lf 12416622741)))) (node (node (node (lf 13221568645) (lf 106115288703129) (lf 68727060930661) (lf 13221568645)) (node (lf 262169) (lf 125908377215173) (lf 1892567) (lf 262169)) (node (lf 11476983971) (lf 118761551593620) (lf 1572928) (lf 11476983971)) (node (lf 59926672416805) (lf 123710025162911) (lf 125356405981236) (lf 59926672416805))) (node (node (lf 900812294115631236) (lf 12550840477) (lf 139104396091565) (lf 900812294115631236)) (node (lf 87421711769747) (lf 114912455614661) (lf 17249050861) (lf 87421711769747)) (node (lf 99517145063557) (lf 123709622395033) (lf 117657945423896) (lf 99517145063557)) (node (lf 35737416605737) (lf 9445746397716005191888) (lf 131953878499386) (lf 35737416605737))) (node (node (lf 84672462880915) (lf 1135009372759752860) (lf 1144046262788341934) (lf 84672462880915)) (node (lf 12819112095) (lf 6241787981) (lf 141304358772929) (lf 12819112095)) (node (lf 3221561380) (lf 53332555767837) (lf 138548935098396) (lf 3221561380)) (node (lf 7084346957107568115856) (lf 129757943210148) (lf 117661971955796) (lf 7084346957107568115856))) (node (node (lf 117110136316053) (lf 140200551866543) (lf 9445818464107210014928) (lf 117110136316053)) (node (lf 106113677910169) (lf 1008921229187940496) (lf 3293515) (lf 106113677910169)) (node (lf 8560081976655523119240) (lf 139103322218653) (lf 102266124582956) (lf 8560081976655523119240)) (node (lf 4161200178) (lf 132506789404841) (lf 4161200178) (lf 4161200178)))) (node (node (node (lf 11074183301) (lf 864792845495992472) (lf 62129722466349) (lf 11074183301)) (node (lf 88520954929289) (lf 125908377182341) (lf 8389615723) (lf 88520954929289)) (node (lf 55528357437477) (lf 6308946002) (lf 1835104) (lf 55528357437477)) (node (lf 8707655931444491223180) (lf 1843297) (lf 139650057355316) (lf 8707655931444491223180))) (node (node (lf 1302673) (lf 16980074653) (lf 9298226494919463764140) (lf 1302673)) (node (lf 981871590655615122) (lf 8560262142083443769540) (lf 2089087) (lf 981871590655615122)) (node (lf 125905692565637) (lf 1008925627905540248) (lf 92369446043676) (lf 125905692565637)) (node (lf 1369155862660481064) (lf 9445746397715736690848) (lf 116561118134336) (lf 1369155862660481064))) (node (node (lf 46732801155093) (lf 69823350956087) (lf 62129789829200) (lf 46732801155093)) (node (lf 14966841503) (lf 14832738501) (lf 141303419248833) (lf 14966841503)) (node (lf 97318121824421) (lf 68725718491165) (lf 100066832859176) (lf 97318121824421)) (node (lf 1482805) (lf 1892455) (lf 139652204838996) (lf 1482805))) (node (node (lf 7822230220957683957892) (lf 4362584112) (lf 9445818464106941382832) (lf 7822230220957683957892)) (node (lf 106113677893785) (lf 6107619411) (lf 3211615) (lf 106113677893785)) (node (lf 1400875) (lf 9298167940976811344028) (lf 125355869110316) (lf 1400875)) (node (lf 105015642742935) (lf 132506789159081) (lf 105015642742935) (lf 105015642742935)))) (node (node (node (lf 92919001325701) (lf 12819325099) (lf 132507057873125) (lf 92919001325701)) (node (lf 101715094446217) (lf 127008023060679) (lf 8523833435) (lf 101715094446217)) (node (lf 99517145063587) (lf 123709622509781) (lf 2064508) (lf 99517145063587)) (node (lf 16040468655) (lf 123710025212113) (lf 117659958689846) (lf 16040468655))) (node (node (lf 10805715081) (lf 12953428125) (lf 132507192090855) (lf 10805715081)) (node (lf 414348759850450956) (lf 8560262142083443769480) (lf 69827176415294) (lf 414348759850450956)) (node (lf 100616656707747) (lf 14832853147) (lf 102265050841116) (lf 100616656707747)) (node (lf 132504104607919) (lf 1876069) (lf 131954281152576) (lf 132504104607919))) (node (node (lf 99516071190675) (lf 106115691405471) (lf 132507192107241) (lf 99516071190675)) (node (lf 53328528777241) (lf 14832738445) (lf 3350935) (lf 53328528777241)) (node (lf 128104984289447) (lf 139103322218715) (lf 116559507521576) (lf 128104984289447)) (node (lf 29140413874196) (lf 901223) (lf 139652339056726) (lf 29140413874196))) (node (node (lf 100615985504407) (lf 17248559295) (lf 1007667) (lf 100615985504407)) (node (lf 123708011454621) (lf 46734747664404) (lf 3219847) (lf 123708011454621)) (node (lf 837765199746654370) (lf 1826911) (lf 139649520484396) (lf 837765199746654370)) (node (lf 855785096552431766) (lf 7449976939) (lf 855785096552431766) (lf 855785096552431766))))) (node (node (node (node (lf 10872832132) (lf 106115288719513) (lf 68727060930667) (lf 10872832132)) (node (lf 963870386419851410) (lf 55531042054213) (lf 2089191) (lf 963870386419851410)) (node (lf 7084274890716363292816) (lf 120960776315076) (lf 1474612) (lf 7084274890716363292816)) (node (lf 1417261) (lf 140202833862875) (lf 116560312827956) (lf 1417261))) (node (node (lf 110512261243017) (lf 12953542813) (lf 132507057823949) (lf 110512261243017)) (node (lf 7969822190145161576584) (lf 5369307204) (lf 8389607516) (lf 7969822190145161576584)) (node (lf 99517413531813) (lf 123709622493385) (lf 100065759117336) (lf 99517413531813)) (node (lf 16040583343) (lf 141302345474257) (lf 116560715481146) (lf 16040583343))) (node (node (lf 7674638256168252833928) (lf 16980025501) (lf 1144046262788374758) (lf 7674638256168252833928)) (node (lf 14832345237) (lf 1925339) (lf 141304359002305) (lf 14832345237)) (node (lf 100617059360931) (lf 68725718605909) (lf 125354795368476) (lf 100617059360931)) (node (lf 132504104607913) (lf 59380406452260) (lf 131954818023496) (lf 132504104607913))) (node (node (lf 117108525703317) (lf 140200686117039) (lf 141303419347121) (lf 117108525703317)) (node (lf 88521357631641) (lf 123709085524113) (lf 3350935) (lf 88521357631641)) (node (lf 128104984289445) (lf 123709890928797) (lf 138549740404776) (lf 128104984289445)) (node (lf 12148056213) (lf 128108608659657) (lf 139654083887216) (lf 12148056213)))) (node (node (node (lf 10000375941) (lf 101716973658265) (lf 62129722662957) (lf 10000375941)) (node (lf 2147688468) (lf 117111478853765) (lf 1892535) (lf 2147688468)) (node (lf 93469629776035) (lf 120960574849172) (lf 1638472) (lf 93469629776035)) (node (lf 11879686315) (lf 140202833862815) (lf 126455917625396) (lf 11879686315))) (node (node (lf 86321394720901) (lf 16980074677) (lf 139104127590605) (lf 86321394720901)) (node (lf 102815008776339) (lf 119311039013063) (lf 17249050845) (lf 102815008776339)) (node (lf 125906229469349) (lf 1008925627905638600) (lf 125354526933016) (lf 125906229469349)) (node (lf 62125695672361) (lf 8302034753247350751392) (lf 138550948364346) (lf 62125695672361))) (node (node (lf 1220629) (lf 1564735) (lf 1144045712696983726) (lf 1220629)) (node (lf 14966595743) (lf 6241755205) (lf 141304224686305) (lf 14966595743)) (node (lf 335908) (lf 68725987057693) (lf 139648446742556) (lf 335908)) (node (lf 3691421747) (lf 127558718357668) (lf 125358553464916) (lf 3691421747))) (node (node (lf 117110136348821) (lf 140200551866527) (lf 9445818464107210014896) (lf 117110136348821)) (node (lf 123705863954585) (lf 1080978823225868432) (lf 3342667) (lf 123705863954585)) (node (lf 8560118005452542083208) (lf 139103053717709) (lf 105564659515436) (lf 8560118005452542083208)) (node (lf 4161200178) (lf 132506789388489) (lf 4161200178) (lf 4161200178)))) (node (node (node (lf 13221666949) (lf 549473243359494186) (lf 68726792429645) (lf 13221666949)) (node (lf 119307817394327) (lf 954875284611965060) (lf 8389615707) (lf 119307817394327)) (node (lf 55528894308389) (lf 712786) (lf 1867876) (lf 55528894308389)) (node (lf 11879702699) (lf 53332690051105) (lf 102266795671606) (lf 11879702699))) (node (node (lf 1433745) (lf 12953493677) (lf 1957999) (lf 1433745)) (node (lf 1286173) (lf 7969930299079227113608) (lf 69826438225983) (lf 1286173)) (node (lf 125906229436549) (lf 6376104027) (lf 94568469331996) (lf 125906229436549)) (node (lf 132503030849709) (lf 9445746396616225063072) (lf 117660629778496) (lf 132503030849709))) (node (node (lf 46732801187861) (lf 69823216705591) (lf 508967238280806448) (lf 46732801187861)) (node (lf 8191210140627843104918) (lf 15906480325) (lf 1157564759124345056) (lf 8191210140627843104918)) (node (lf 92919941079177) (lf 105180088500219139439820828) (lf 102265856147496) (lf 92919941079177)) (node (lf 29140480991253) (lf 7382818914) (lf 125358687682646) (lf 29140480991253))) (node (node (lf 87421443301523) (lf 4362584096) (lf 9445818463007429755056) (lf 87421443301523)) (node (lf 123705863938201) (lf 1744981) (lf 3318163) (lf 123705863938201)) (node (lf 96218878664867) (lf 9298167940976811278492) (lf 126455380754476) (lf 96218878664867)) (node (lf 12819292327) (lf 1080992019110461640) (lf 12819292327) (lf 12819292327)))) (node (node (node (lf 110512261111941) (lf 12819325083) (lf 139104396091627) (lf 110512261111941)) (node (lf 119307280490633) (lf 14362935495) (lf 8523833403) (lf 119307280490633)) (node (lf 125905424130211) (lf 119311441764553) (lf 2080894) (lf 125905424130211)) (node (lf 11745452199) (lf 123710025212065) (lf 125356540198966) (lf 11745452199))) (node (node (lf 11879456905) (lf 16980123821) (lf 140203907735787) (lf 11879456905)) (node (lf 10805813403) (lf 8560262142083443753096) (lf 69826371108926) (lf 10805813403)) (node (lf 127004935774371) (lf 14967070875) (lf 105563585773596) (lf 127004935774371)) (node (lf 132503030833321) (lf 59930162520101) (lf 138551351017536) (lf 132503030833321))) (node (node (lf 117108257235091) (lf 140200686117051) (lf 132507192107217) (lf 117108257235091)) (node (lf 53330676293661) (lf 1712209) (lf 3326229) (lf 53330676293661)) (node (lf 128105521160359) (lf 123709890977949) (lf 117659019165736) (lf 128105521160359)) (node (lf 29140413874196) (lf 16040911047) (lf 131956697071716) (lf 29140413874196))) (node (node (lf 118208171548823) (lf 141300197744817) (lf 811091) (lf 118208171548823)) (node (lf 106113677861009) (lf 50583239688212) (lf 1245208) (lf 106113677861009)) (node (lf 1053937981860438178) (lf 69825498701915) (lf 100067638165556) (lf 1053937981860438178)) (node (lf 106115288719541) (lf 16040960235) (lf 106115288719541) (lf 106115288719541))))))
set_option maxRecDepth 524288 in
private def p2482506 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x73c0e884a90b2e101412f846d073a13021bac4cd0c1a182c1cf8563083a0dd423643d3887e0f4c02b81e103b6044c33443d3873e044c35286cd0b2e0ea6113853a873f188429a437585d60e7432d84c086d7040c266832d0d3e0ed2177c48b010a156437e8598810b122c04241d5838a18f2064c081014d02160748343010a032426687128193021407486f706860bdc064871106861c4c1ce83a30752061c25081d506d60d0c250871304220bbc01a80210dd90bbe10882d307a60bbc32d81b9004e02a4063837486d70e8c1d4821106d6008434c80a904be031c126436b84220b4c1d483d305de06e4013863300fe00ea064c0850dee0d0c388808501d2061c1a18713020603240e281b906d60c8c1a1870f0e0e17621bac4c106ea121c224436b876a0e3c01d40c989420754064408581d21bdc0c384a103aa13241b581c70a420214064c10304220a0c12f824d01920f4c19ec021008d021629081c709920d0c17b84a10a4e073c297808504be14a424c839f08ee101425440858a4e073c0e384c9030e07540428037020a13041da8441087e0e7c23b82db059210d41af833d091209341998221004a05fc304811f02d914be264833b073e11dc23a840185b610fc164439f87e207640afc1190a5d02160e384c9010a0e7c19d838f050600ec222866d08e6057c20081a8810b13242608445087e00ec2648605076a071c244833307ea11dc16d82c906be0212290c1c709920d0c17583a905c60e741e9865b098210fc24482c90a5a0d7c29085f380ae1af21e9c2110cb60a0a1b5c599039e0dac29f837b80ae076a1bac2c50be90dae074836b06be0b240e786cd0c1604442dc837387e203e620e83cc81d31bdc1a186ff0e1a1c54074855907e21c043848111050a1b7c1e940e989420bdc1a186ff06ea03a407c83730dfe140a1b9c4cb038e0fc4108828304ca099c24385f281f3089c325852881d3132c1ba80f901d203d429181c700760dec1338445084e0dcc19d84c08e2b1c341a186f70e2e1c6438a852e8e33132c1a186ff09420bdc1ba80f50c9612ac20c85630b5608440e3825f05051c5e2dc871582321c02389c70f0b791c46298870f882612aa386c34309561c2e209851a8e13129c23d82f88e0f0bcc18b4705804200ea381c131000d1c0633381d88dff199c30646fd82261b321bdc03b088a11bc23983ef05a60bb21bac37b05860dd237dc493094d1be61a186ca8def0d0c37ac0550d951bce33381da8de304c41e646ef892612f2376c0a70152012404346eb804e05c2374c42b09651906102864080630b7401846e780ae1b2e36581da8dcb0d3c25346e380a2076a277c4ef05811b8602a81da8dbf101425546dd839e07c236dc36106811b660fe815703d11b5e1f885e28dab0194369c05b000d1b461a582fa8d9f11ec17d46cd839e07621e0c28707811b2e24182fa8d9306c413c46c7809e076a362c1ad04f11b0e12782828d830a1415446bf81aa0e4a35ec2f305f51aee1f283cc8d73036c13b43c187720f021e3c287078d1ade06e808e8d6b0fa41e646b380aa0bf2358c09502d11abe1fa84768d5b01e400344eb89e6136e16084db09d51aae0cf810d03091aa614883ce8d4f11e41e146a583a21832343c3e90d0d185e07786168d470b8415546a1878611e4252469f871e072a34ec361061d1a6e02a81e088030b6c20082c88d3303fc0e2821105051a5e20684a48d2b033c021803a8d270a341f383ce85270a4c16440d782620a541e74085870e03c413483b305060cf4245820b049a035c1108085000a05fa348c43f0d1f107c236468d80fa00ea345c0d904ed1a2608881d88d0f047c1e64685837600ea341c41d07951a06035830c8397072c0de803a8cff107c33ec42b059112fe21c8381097d19ee0e881d88cf30ee41e146778926129233ac1d103bd19ce179831481cf039c01d467180aa19be0ed848305f919b622281bb08e919ae12b81ee8cd3073c2aa466788fa129a332c28d0795198e21c84548cc313a4160426f825e07a2136c26d04de00ea32fc2570b81137603383710615097626e84ee84b7096c12e465d870212f232dc26704d200ea32cc171021205ca32bc1410075195621883cc8ca710941e6465185ae0b54259464f89261064252464d800e017c186464b8932129a324c28d079d191e0e781dc8c8b0ee41e2425d84ba00ea320c1410c81190e09e81fc8337066c066803a8c8309840fe463f837205040b8463d837200ea31dc17302e2042409c46398656017c052463785ca0af231ac05f000d18ce1968103014d15862ac81030ac118c60e384748c471084311462f89fa13a2316c063000d18ae31381e88c53036c13c4627824a04dc003462580c601c40034623885e0b22310c36b06be0b2230fc4050949187602f830a8c330f3c30c83cc8c370d4c253461985ae0a5a30bc101007503b60e380ed050518560e9825103dd184e1ec848103e118460e981f08c1f03b407f803a8c1b044c0ec460b82320762304c10d0291181e23c83d88c0b03c4082803a8c070ee41ec41ed839e07b22f9c21104d2071c01d80210be5180614282fc8bff045c0ec45fd83a2076a2fdc1cf03b517e61b0836f059117de01a803704e117d616383788be705c40b98109029117c624c84a48bdf0a3418345ed836209d22f5c11d000d) (q (ReplayFast.packedGroup 6 0x8405045f5840a17d2371c1d10dc5007e1f9801e8aeb10943a242fd85fa15d203bc05f00ed06860d081a708051e2e19d83928f130ee414383c48f0f01a409681e88f0b0a3418640d185c20a9a043c087014d02d611080d101691cae39583168c030a341f983ca80c30184003447f88fe18041e745f58bea05040dc8785001605aa3c2c037005617d23c1c40f0cf11b4621c86d08f030a64187477f881e1df608c86788ef7150c11e85728ef30c3418582d505311c6e0b5800b02e10a4638d8316803f007c14882b88eef104c33b4775826205ca22bc43708ad1dce16b829a8c5b18b41854771881a19e23b7c3ff089d1db601381728ed700940b9402d805a029a3b4c0a30012029a006c00d05351d9e1a986bc8ecb015c028852a8ec7124c37246d187020f5c23c84b889c31b4423d84e08097012c1a047618226155224ac495081212923afc1190ebb07643adc4810785182e0e7860a8c7301e431c473b80a21bca1a4c3490e751d6608c84190eaf076423e84a48eab103c2b64753869a1b9a3a8c20900fa029a3a7c04f03c11d3624085fe8e97009c15e474983b212041e24747885a092a3a2c3e50795082e0e3820b02d51d0e21b83dc8e83014c35e473f837e11ba205c4950816129239ec03700551cde0ed8737094d07c618b848303e10d161a2873b892e129a39cc05103c11cde02783430615101e203849509491cd6004801502dd1cce1a184a68e6301b40f446078c0e18ca0a9c11302a51cbe03480068e4f1c9c1e5472d80da0c2a395c47f07ad1ca61b0830a8d6f014435b472780320a5a392c0cf072518d603586348ca70fc4329472386560c32342c5970932168a05ac221044e02d20e4c1c90d091c8600b82988e3f03a4141471d870212e2388c413094917c61a986fa89f30d2c37d44e18696129a072c50b09fe144426a84ff0a22077424c84f90be2129c30d827306960d1c1a88711081613c427080e50119186e24c861a8e3711fc1ed44f983ba126425384f90a1a1c660d6815089f307741a982438a0a090c28044d589f6141a12bc2570975106e26a85148583106c16084f889d7145426a851a86af13ac1ab4711847208dc29b470d83e214220eec1dd0a051ace06d86c88c530fbc14b41dd8a3a0774288454586fa12f21c5c1b304e9077627f8545071607742d686610b5618a42c081170d35198621284b28c5308ec12282470b4a15b429e845b835a18a20eec45b0b0201540ed869b0906044408b81130d6616ac2b6828503ba0f4222dc23b048a091c2d287190c5214f21c5c45b071513ce164842b0b790e2e1c5808b00a6015428384f309650bf621682fc8aeb15e4212857489e7101412382450a9e152c21284870cc10e2e1c5845b81160154283805309e50e2e045805500a6116c2c58595071612ca2c5c2470a01116e22d853904821c342c1445b8e1a1c421c5c4fb0b16101438d8583047e15a40d7845b05be0e2c1d9471b89f606cc13a848b04a215fa1c5c37d0b160e2c33985888e3306bc0d9856e8a8b151428541dd880a10c42d5811703b915162a284fe8e2b074410c44db81be09da17dc2fb09b5151637b808b00a61c542a284f389e61c4438bc2530c4115161238545098a153a38ac71300a61c42389c0e101191c4611d82470a7d1c3607081b304f10b2e16682cb05fd13ce12282470a6d0bf621885de85f70bec16782fc89b7136c27983588e1306ac0a645c18dfe170426185bc8dff131c26885e68df3165426385828def141c02a808a8ddb10c4282469f84a612f2348c2530c7d19b621c84b88cd70a2c1f383ca8cd3094c35c43a982260ea2330c5370a9213f42a3465d893e197231fc49f0c6518f614282a68c6710e425d462f87720f6a06ac0d301aa0d02310c1ad04e913f608a867889ef06bc22d44e782da02740b542db80460ba402340af85b60b5c187401b8036011a03bc077015e0132272c4e709c9137e27384de858313dc16044f189fa1982276c4fd09e10b0627682c081db0844076460989861a42302c1d30cd517d6102863e88b30b7c22c456584ca132c14145618872180a297c6cf094d10d61a9843489f701542fe44e98dba1422224c383058218bc27a419b8086066a0eec3c3090207720e1c1c3036e00ea219c43308460b2221dc2c1087613a427e84fa810b021422485048a53008419e80a905ba003c0194449889214341a182250c9610d429e452181020c6a271c0270151112611e850c886b015c379425d85820974271440180ae17f21e9c64b0a150ea608b857486f302dc1bc439f839e17fa1b5c4990b590be617982f8810b021428683430df60daa1bac3430df50dae1a184a70c9611ec2d882fb00ae089c2a7425f85e6097a18ac47508ee0b6c1ff82c885df005403a425f87020c520bac2d505a60ad2074c26304c200ea042c343010a122c07481750dfa1c3c2b241758e1e1682074c0e905de133424580850dee0d0c0ba82e504be07640e781d10a4e165c081832d076a0e2c2ce86bd00ae0ea212fc2e5099a0e5408982170a4615841f7832d06d60ed423a8477067610020bac48702e9085e08c81130ac505d61e986f900ae0dd41fc8175039e10d20bac4cd0c1a0e7c20e840302ea1124260824f04be155c24c8216889313341ce838f039611ca21ac5550a761a94113859686eb13341a1837508fa) (ReplayFast.packedGroup 6 0xfc409783cc83c71f140d6c6f70aee08b20c8c51d02c712740b18191035a15dc26a85ad0a7a1604124869b0ada044408c86530b5506b62bb858a832308bc37b41638d9e0bdc0b18191030e09142bb853909f6092429e4191894202240c881ad0a6a155c1b682530d1607720d6c4a1035a094c38b82770ffa14da0d6c4a10a7a15b41b687990d89064606d866904f206b42ab41638aee0ea209dc025008d038e09d810e8047127428d80e302c609140c887bb0045058e14b81630d22141a0c8c7c502c71b3c11980e3052e20141a1822f0dce141a03fc7270799008e24e851b00460a5c05b80e304661b3c139807f0a061e5c1f88655049501fe402834306d208bc03f86e70aa501fe212823080470a5c07184ff093a08cc367851b065a02dc1398425099e0b941f7846d08ee0f341e5819d03220a1403f824b0f2e078c0f381cd0c2e008a03fc111099e0cb411784b306860be431b85530b12009c0b1807e852f038c24e851b04661b3c280836d100908c63eb83f1052d038e28e85f101c608c424786fa8463095407187070f9608c43f5448f86a20d1c249849d04660ef425d88070ced08c6118856a81c7147424786cf072a17c437d834706a209dc20580e2891f09542848491091e144c1ee8518846708cc28845398fce14e224dc58f053a1622119c49b046607ca31bc05703c111ee12285048467144412a850904a6142c28b86cf04a611ec27f86730cde08cc1d4c2350a0108ce24e874900ae146c31b81e104660ea23a4c2530ce6141a337c66f0f6e1d2408c87be8e931d2414382350a811ede11a85388cdf141c02b850f09e30a1c337447b88f61b3a118c2310a75128e28282310a0111ee28b847b0a210f1608b83c488f7147424e83950926125437d84a3068e13c427a862f08f61eda403c3fd05811fbe249869683df074c0f742cf8cee1bec1688337059d0f5e33b86fb08160b441ab43bb87fa0eec1eb406180c20c2a189c79f0c5901863cf806085eb0cdc17a831285af1fbc14c82d7032919261f98648828f051c0fe45bd80d616f2402c4cf0cc10a5614a806b061118de19680270922123c31b406980d204dc0f4422d845a1402400c62f0a2d1fd62ed80810a6515de06d808c893b15dc228849d100115de2bb849d03e515de2bb8451093a02b413a81b10ad61fd402b85770bf61422401c3e90ca915de228849d0aee20062f680ad0fab141412485008f7f08d43ea457788a21efc24e82750aee1a4602b87da8aef06c422880ad0aee091428345778ada1a4424785768863048c21842fb89260bea072c14b01c91d1607f874485fb0ef417e47ef85b21fba3dfc0ad093a09d40d887dc815b147428d80ad093b095424dc7bf0a1111ee3838382845708ac28240ad892612ec05684a485f7126c24e847b05f506ce0d9850289470d4420b84a28fff073c37047fd86da1e62056c45304e9020e04180ad00991dae1fa81c90ed600ea3fdc29b056d18de151863680ff072430b807f014d1fe601080a88faf0fc421283ca8c6f0fd431b44b7802a001a1eec319096e0f72367c4b504e61f3a25ec7d708e50bee17d86ce85ab198416a857486ff12741bf84bc8f9f1f3c28f46078872181a0b6c11b027e05b2378c05d03d10a5e3788296879f0fa41e745498a92150a3fbc12b07991fd6122857e8fe70064003429386c20a4a3e7c7cf0a191fc602b85fa8f9f1fb43e785088fdf004c14c47ed84aa07ca3f5c25504a6165a3bcc77900320c323c3c7890bc517ae38385dc814b08243c380a50bd51e1e013801d00da07a409787788bd701b40f487870bd51fa621c83d908f219b2052c05d00f2029215dc28d07e60aea2a4c5490da2152a272c3e709c91f9e12485688fcb0924282474d891e14621e2c74d078906b60d6856c8fc70a341f782b48fc31d8c2a147df8bfa16923eec2330a091f6e2fe850a8fb308c428247d785be0e623eac2330a6d1f4e2b386a50b5d1f462f3877f0af919ce117850a81cf19cc2db4065803a019407980e7014103ce01080f30141195e32b81fc8d3f127c34f47cf8a3e14543e6c7c10f97124428947bf89221efa3e4c7c10a251f1e3df85108f8b094c285443188620f423e1c6fb069e1402397c05d0e5d1f061c083188be70d342f940d181a216423dfc7070a25153627c854c8f7b037c36247b981be1e6c28542d585aa1ee21e1c74d07851eee31085048f7315d4212829700321aea3dbc43b09711ed6005801905711cfe00b83ce8d030a543404135852a04d41e84023804602a2382c3ed0e7d1956095865485170a2c1e7425d814602a403f8704808b011423740e384ba038a3d9c24f086e0df426047b1804600ea167c3fd08750a9e16782a689cb0a34332869d0c4506d627784e503691ebe14983ce8f5b1b8c28546c78d8e0c3a3d5c6a30a1d1ea61b7842f096506ce0d9815085570b7c15547a7822e19ea2dec28f061113ce2de841f09e51e9614482c88f4706ac16f84768aa3014404743a9842e0ea42a847a1881a0f0a3cfc307002e0c2a390c30706161944390457b863e17ba17ec2fd0af610a42f2479d851a0c223cdc25304ed0d56208835509551e6606c81dc8f2f04bc3294795840607a23c9c11303c11e4608b814e84170fc4097820a8f1f1574042855287670ecc28a462987a20f3416a86288f1b0d8425947458422))) (q (ReplayFast.packedGroup 6 0x12b41ee481f813207ec0b443dd8922122c1ca83290baa174c2e885cd09260f74319481d8bca17a434385da903320642a3481b857e0cb41fb481981920cb42f985d68eab163433a85aa8d4f12ec353849f0ea91e863d085e90fea174c2c985af090b127c17981d10909205e10481690d62008438f4815820203bc01d424b830e092a409c2e7076d20461d983b105ca0cca407c32705ca0eda35fc2c305c61afc1d9480d86520d9430e468b87e2152a271c32d09c50b3e12a82ce837306e430740d787d2035c34580068d5304c4354480b8452160a3fec22f047616923bac027065602a2189c4d10cc10afe20d810305050016000800500c60c4c18783270531066620d87fc82df06640a440f387ea0b9415f4069825e083c001801d0b1e01a40b781bb0291017602e80790405020e03c805b01e6020c01d46f1841e1bc217fc05705fd1b961b284b281f703ec01d45458926129c372834305d615141d9438d839609ec3ba40f181e20e341da4809832e100a18ac3f5038e0c520a2c3690965049e0938201028a0fb40df816a900f19e43a6480581e2041401d480385d60ed23fec2eb07561c7a3a4c3f50e911fe61ae836905911ebe1ae82c881f303e43d747e786b617ba3ebc28d0af61a0c1b1835b05911f3e1c382c88f7f0f2c14282fe8047008c2c385a70aba1a942b8453b8a76015c2cd47bb804614423dbc5a50c0a1662047c053011d1ece011850c80e702dc0394799815a13fa290c3230a411dd61c784c08de304bc378476f8206028a3b6c1cb06291d5e171836307591996175865a87cf0f9c332474985ca11da393c32d02060eda36cc40f0ebd1ac610886b08c930cac32440e5806a0392367c3f50d9d16f610886d8878f03fc1e340c9840e03221eac4cb07a9145619585bc89af13443934395872a135a26cc39509b10cbe1ca832e86630e541984377872a0dda19ac39506690bb61ca82ec85e30e541784391872a0e421dac3b50a290ebe1d7851487630ec428a43ad875a14521dbc3b70a2904060808514820b041428a40eb81d61452077c0ef0a2903c60788514870b0e1428a435f86be14521aec35d0a290d6e1ad8514874b0e9428a4103820614521d0c3a10a290c7618e851486470c8c28a432d865a14521d3c3a70a290e8e1d1851487570eac28a42eb85d61452173c2e70a290b961728514873b0e7428a438d871a14521c7c38f0a290e261c48514870f0e1c28a42e385c614521b1c3630a290da61b485148993132428a436786ce145207bc0f70a2903ee07d851486db0db428a439b87361452194c3290a290d961b28514899f133c28a44c5898a1452266c4cd0a2903f607e851489a7134c28a4327864e1452347c43d0d1d0f0e08b83c28e4f130c26787ce878712cc20283c28e2f10bc32a46cf838e1b3a382c2af055a0c3237bc005000601ca358c60f02821ac432046ab87ea1db20cac6ab03291bae10081e88d530fcc35446d981fe1fe2101c2030c821d1430780e90db20282324c28d0c92047c098864c8d9f084437546bb884a19aa034c20300d11ad621e84028d5f0fb426881c7083e10f423746a1895e0a0a34ec60f014d1a4e027869c8acb081c2b24691884212ca0a9c1af02a509fe108827f03aa11fe03e81fc83bf12040ef811108fd095e21c825689ef0b7c27b417b80da0c82071c17b01c50f1e0e2833c822b04541e3468b827e0f8a343c4390e5519ce02885fa87ab111413384c0834f0f540d3424587aa091228cc6b50a3114e61ea85388ce3200c28c43cf879e14620b6c16d0a310b5616a85188a930f542a4466f8e0a1462272c4e50a3119ae35d85188aeb15d428c46558cd61462329c6870a31194634985188287050c28c43e187c2146209fc13f0a310a7614e85188887110c28c443d887a14620a2c1450a31121e2438518891b123428c43ed87da14621f4c3e90a310fe61ea83f887cf0f9c28c43eb87d614620a4c3d502910f8e1f18518888f0f542234441888214621efc3df0a3111361ea844c85470f54151444f87aa113a1fbc3d507ed0a861ea82a087cb0f9428c43fb87aa0fea05dc0bb011918de24c8710834f069c22740c9804e020406486410c1d185e0d5815086030c0418280a8812f183c04b86408b77009c108817281930c94064424585d200dc1fa84750ede09122c7c01d0ee90be609e82f886430c84185456f898612ca27bc41309ed021e01a803f010d15b6320860f0141008e05680228ad710a412643bf88660f4219cc11308261d5a16cc4a505a20d5c1df83390909004e00982d9053514fe0e8849f090900b63b4802c8a7b08c40ec45398ab216ec27e85b88a6f07640f081d100a2169411a853e84af127c12b453583e61cac3d983188a5f0d4c297445385d211d21ddc253059f124c37784bb04ea19dc22982ce8583129425382d107760b0227dc20104dd106620c86a089ab16e42b781150ab1123e041800687fb19142d54351825e0fc40b94347884e11da17cc11f02d50a5e20c877c84e30a1c33840ad815a06d428f424980a61d9a122c2e90d5d08c60e781d10b2d078e0668270836b1c1c0d6c4890a2506460d8851a82c7194421783ca8277070c23940e5839204ea056c1910dee078c13b80d904ea06b40b180ad093a0bdc04484930df619dc25d8343068e0d4420283fd01ca06d432785170a06) (q (ReplayFast.packedGroup 6 0x1632050c74d0412040c05087510602019c1db83af006613341c983c7058e03a401d8447035102c605783f507e617442e7800f02221d3433c8771081e174c11f857080330a8c0968019002a04a405885d10b9e161c3bf857081630cac28a80a10b7a0adc16982f0815f003c0ac81670e9a082405780b102b604c400a801107ee019424580810baa17343e08103057e02a407481990679056e00781670e9a0824003811b023e12442b885cf07ee173424585d50f82193c08182bf0836174c074824105d607d41e340b18e9a082403c84910c8207f424585cd0c1e093c12c85d5014e169c3e0849f005e18cc2e840af80ee02bc2488513013e08243e083290142019c0588006818b040c15f841b100603a2058c103001e059c3a682090236047c1fb82bf083603a41758529076d02be248850f001e082409680150916028405785890f821652057c74d001e04c41fb848b08a204a400a87cd0bc615f405880af012e1de2058c6ff052e17a2057c00f0022059c104828301d20aac00d40a182060ca4054409f80f2017c03240838c821a72032c2090ad900be07481c5001e19043078209002e028400a841b03320cf40c980c503e9005e007820902ae008407481fc801f124404f80770e9a0194007802f015e08240ad80a1009e029c0b5813d002e122c2e185d90c6a0cb421c85cd09c2181c2ed824f04760a0c2c4815d0106077c1ec409f80ee1d34032800f041202bc017815b014205ac09e848b002e0a9424885d90c6a181c12782830106057405840778916147a032c209002e00bc0b581c703ee0a0a007c02f015e08240ad80a1014e05ac00b848b0e9a01dc04f832902ee09ec0b981b9001e179c31786d6801f003c017820902d602bc0ad80a1027a0504032400f82d61d3401780af0412056c050862f0372005c24580a700ee027c194817704f605cc007868b0a8d003e3a6862f0372146c0ad8209002e00bc3a6848b02d602bc05080a700ee027c194817704f605cc074824f062206641f88545067a1784007823f03eb00cc16e86be8373082401780af00ee027c0ad80170e9a122c0b580a1014e0ca40bb824f0c0e147a0bbc283038e057405881770c5e1a1c2f141778c5e177a0adc16b005e005c104802102b61c7a04fc027065a029a03bc74d015e05ac09e8017005e122c104809f02ee009c05380a1065606e414181c70bce174427c85e50daa08ec03b41b9849e03a412c827b048a179c32e85ac82ef0c44057802f041205dc0dc80e900420cbc05341b9815e05ac017801704121a64141865702b60cbc3a8417782ee02be0b58141002e02ba0bbc16b027a00bc00b820902ee0a0c07486350e8905de0ad8635014105ae00b8209102e05860ea827b08fd02be03e81f50d3200ea04fc02f0916005c3a68209015e205c141813d01d207d404f8744815f00bc245874d0412075413d807d0c8607f40ad80a1013f18d4035c6d10e5e1b542ea80af0b2900be0dc86b0803b0824141875103a9005e3a68291003a0504307813d005e08240b0801700d61da404f4161805e00740a0860f0412028c0fd80a68147009c24885c280d700bc00e81410062013c307813d04120a9400b80a70ed2058424880070b12017c30c85cd09e2175a00bc74d054a00bc00e81410062013c307813d0412022403c807d0102024c0ea803b000e1b540b9806b002e003c2a185cd003611ac1fb852f104612b41e840318c1e08242de868d01450076017874d0412022413f816b09221ac40b48027003a008424580e903fa01e403e809300760a041548031000e038c08785a902ee15cc32785d707e218dc2ec40318e9a0824248827f02d605a40138021091603a40fe86b10126022401782810552124c250874d0f82129c20d834300621a1c18585d085530a442ee428184e60a042e585e909a61a8c2e0428183d2080c3fa85890482134426986a1095a15241fb830b07a21734142834d05fd080e10187c108362072101c7c109a506563b3854f0c0e152a0c2c5d90bba18fc2d440b18e7e186204fc05d000d019603286d28107176404f85dc805f1d341048281092200bc195832d0b761aac1f9848b04e60e5411d824101061be42ee85d5015f17cc2a740838106176404fc5610bad020e1c087e90ba201de2a585f30b2100be104827d09220a0401782f7065e1334026c2bf09a600c6248874d103a17ac33b86fb06a61c1c2ec84130ef500be104827d09220a043a6809701120be4018807900fa02640b48173028204f440d83f700761594268846b067a001c0178823009a18bc3e085e2809b1f842ee403185f2082413e849105021d3404f8031065e0afc26983dc8063082413e86430c6a0ca413e820903fa122c321864105021d3404b820301421d1400e800700621a84268830f050a0aa42e385c50ac2172a018c03b00ee0824041824d00620c3c14c82d7058a0612018c209010600ec0268031058a065204fc27d0412190c32082f909220a043a684ad07ba0afc231832f02e60074010809f007602bc14c830f000e01361048083009a02c41bb42f985021d34104830302d60be40b9858f0282008404c809f0076080c30c83cd095a001c24783dd00ee15aa181c20904fa124404b874d07e2208440f81fd07ba0f440b084d301420c0c197481f84120a0440f482385221fd2410c3f10e9a) (ReplayFast.packedGroup 6 0x3be172832d099e0d94036880f075a1ca4077839282c306c436485ed01b2093c1d984c105be115a0aec3f100fd050613c81ab0281056e097828a82b3101420983d1026704cc2824157864e17ba0aac4cf0cc1052619b835682830d0c25784bc827310a428241318bae16242ce839f0abd04b619383650f0103ee17280fa82570b241b7856e82530fc43fb41238aea198414982d4823b0b94393411b82461412084c659029103fe17284c9075903ee40a83b481eb188c37240eb83821412072c2250a09032611f8504818f202c2c040c58922157a05cc0eb01f5011602282ec816b10e40bb40b1882a1152057c7c10b110296120850c81471834281409f863a0c2a04cc3270fcd008610780270041025e056823280d7126430f806a812b13143d4409389ae1982041c41b0e9101f626583d5100a0eca035c67b02220f42032c4c506da12ca02ec3610e41016e1b08306809b06ac361403186ca1c82017c3290edd00861f98172803b106c402828280370ba4072401987660ed41b28332802f0e241d9401586820b22008c79b001e02e42fe400f893e094c38a400b84121d340088027002e0204049800f02ca025401080e90506002c08d811f02ae028401d848b01321de400a810b035210dc088872b01461e242eb40158b9a173c2ea80af0ae1002e0078011002e01e40058006802312440078011010601e400e84b7003a00440418079001e1c0c0088209015203d400e8019002a020c03c801b0e9a003c08880310d9e122c003812d005d00c600885bd041202a407a80d90062003c0418079003a1fcc00c80150e9a0a8c00d80a103aa05c41fb82b705be0bc416280070252122c13084470352060c1cc8229069a02d200ec01500221d34151801b041202840ea817100320bdc00780030216047c00e83f5009a00c42de8261091606a422382c505360bc415b404d8036082405081d502e200741fa800f023a047c08d8019002a0044041807905ee1d34088809105de0134113824f04ca066403581b904be176200ec209001e047c3a6848b023a006400a8011010601e4088801d015203d4017c02f0b1217742a185d70b86015c04f828702b500be01787c10f0d00be2c285f30a81007608e811f05ee044402782ef09c209042f087890b910056008801b041202840ea8171001e1d340818015023e00741fb848b018a0afc20d8393067603a417583b6803b082400d80a103aa003c00881030152020c03c801905ee005408e82ef044e047c08d804f02e204443a683f5003a00bc3aa858902ba176200ec209020602a400e80e9018e204a017c01905e6006c10480a103aa05c41fa800f020602a4041807905ee04741778227023e046c027874d0222022426984cd0eaa0ee403587a10b2214fc2d64015801e004410481030152005435680828023006c10480a103aa05c400c874d001e01f400880790c8201940fe848b009e016c1278259005e113402e832d07ee04ac1e4817d0806025c40e81950309025e26980a480bb006c104807d002201e4050864100760174000809703aa05c400c82f7001e0cbc1f982b30272064c19e402f80fa004410480790916006c0fe801905ee1b3c197802e80fb006c10480a103aa05c400c82f7001e1d3408f807d0d9e122c197881b03f200ba03ec00f023a047c08d80970036082405081d502e200643a6811107ee0cb4026824f04ca09640cc818500d6197425f85ac80d71f442ca404d8506122c1ca807d009a097c0358594809b16240ae85d68023025c00d8209014207540b8801905ee1d340078111009a001c0988129002203a440d8283065e0fd403e80b1048201ac40c825f02b902c6245839480d7131c11482410a9e015c035407d8af217642ef841904be1bfc2f2401182620044159832f05d60fda026c007003600643a6800f022208240968131002a04a42c680650ad201f43c481d50b0a05c41fa87830b21006e0fd804c8023004400d404d83ee0132052c7f9096501ae33a85b0809b122c00780650282183c104815503ce0a0c09e80190e9a124405880a50b1201342ca82f709f201ac2c984d10b2102c610484910282183c0078155050604f417b874d01621b542a180b500d613442a540b58a9a153a058c00f02aa08240a0860f009a0a0a052c2090922003c03281410c1e05540f38283002a013c0ac8019009a0d340528395047e12b43df863a814b134428f809f869a1bec2f985da8033006428880a5001e082404f801500ca01f40ea81fb02e102be3278202814b003c104810902c21962050c26308fd027e04f800680331d340078209015e03241fa83f305460064058832b0c72028415b82df016a122c07f80070b7a013c052800f02221d3408d8167049e09640b58199038a103c0dc857c838b003c08885910cea16b20dcc4390d4d06662f185df0c7e16aa0b5c6790bc6198c2ef41678d320e54257830681ff0bc41698306816b1d3406482a306560adc08182e701d200741d383068107082404140a1841218e419583f307ea0324007815902ce0a143f982b10512042c08d80a10916082431c80c90e9a003c088816b01fe183c0748641035210dc22382c7016a19142f185d70b5605de24f871c82d70cac052874d001e04441048775009e019c01983c701d200741ca815b8452056a0aec77f0ae5056e32283fd0cea)))) (q (q (ReplayFast.packedGroup 6 0x8c044881501ee06dc0cb824b017e0ca4067c10904660a9c2da40bf899e01f41ae866104420cfc1d682e500ba04c2011c4cf00fa0d7433080150a3e13fc05f80230197032c06783408047010c0e481c3020e08d40618729004605c205fc04300fa0d741d0815d020e02fc1a041718b0607dc29b415d81960d02096c599015302a40f7407d825a133c03e80150a3e19841b281558f6614420a6c29b0a2104c600a851f02120a9c288412d80fa133c09682c90ff21ba2096c4cf083e1b9428884cf083e1b9400a829b0a3d04262dc80970b9d01f61208501045201f427f87ad011d041611880c1842e076203ec07d048208a420f82870182140411d84910a2204142bf853b046208ec0ed857e820b08ec3f88506818301f40648229083e08ec14380c100160414084812b8b0e042e35285a6821301f411d82410a02032406082290016041428380570f2504161208501083e0a1c11d85530aba10042ab40c184520904280841f050e08ec060857f0212166a060c0150a3e107c143823b0482140411480c9020a030408487070b11042602b80d38462076a060c4cf083e08ec14385870aba0304069860b0b9d041608081050dfa161a082c1050c0a1602082c0570226191a080c14b01ff15fc118876103b1034e20f82c502b903060e3874880fb023c064807d017308a4285407d8d4a01f2047c23b0a0d01f611d8507099e0b241b486610cfe0904280822901920b8c03e8557042e19ea03ec4cf002a071c23b847307da069c00c8211057d00663d684fe802b006405c842b0f9e030400a84cf00fa199404740c180321fe205cc0190ff215ba00ac4cf002a0da4374401580320b2400a835d0add00562158425002a006426780c105920d7402e80b8818300643e787f901fd005600c8015070e19f400a839b0add00fe0fb814c802b00fc17283a30916005419480b98a1e14442678661090e12cc20283c10a2d023e260808788be12ca00ac4cf007e0e8c33082eb05c60eac2438019017210dc24484c1102209b41328171080a11a4232801501a600ec04381a304960854060812d0e3604c415981f1011d02e6244803f05c6006416484cf0746198417583ab090e204413281710db6101422f846908ca130413680d30076068c043824b042a0304096871b0566184c047c4fd0b3d021e123808e807f006426780870982111401f803b01720e9406586e9002902e62678019025500fe2678019025600d404384cf098200fc22284370916121c00c83a501722054021803d0cc21ba4259850109fe0b240d8845d015a0d04288808f042a042415986130afe03360898738811f08bc00280b2807f10dc243803f0c0616e2043c4cf003212842288087006e042c3fc83b301b2040405c808f0b6a060c08280cc811f140404784fe8217021c2678019021602b427f810102571fe41d9410b8032133c085812b0a21042e043801908560b240668511020b087c36d40cd891617da043c019099e06d4288836504ca0ca41d9842b019a041c05f86db059100fe00c84cf02aa07f43d74019899e10fc20f8265007e130424581a1080612cc10e808707461824239838d031e17dc28881bf00320fd42874087887e133c01f84c1010e041432d4087899e00fc21f841f0982100c10e81a10916078c1da82e50556143a01fc41f087e100c16a839b099e10fc20f82a508e60e3c404803b007e1a540e481cb027618241328489058a122c24382a3021605f41178213010e122c1c784cf087e107c15284730396099416a848709120db4280834309fe061c0d685350b99042e001810b0c521fec1fc41ad8e8206b216ac41f0add0a9620f839d0add0066267841f08e620240d682a509121304245819b071a100c2598019043a063c0be834306da17dc085824b037e083c0f4804f0d790b4e30985a2859b147c15bc2330a190ace2aa85630c16154a037c06f0a010ac626787470dc90aa6243851e854f0ef428f82f70537025c2864087814e021a14cc3b70f160ed2033c0670a0101860308500831b0634280429786ce1402149c0510a0103f607e850085171e9c2854105820a200a143c4d30dc90a06146832b00da0c3213fc2f506ae0b341534265898a1b92126c1390cd505861c38160848b106c08e423f8a3e2004243423d85c60d1a00ec1c707e208142fa801c846f0c9c17283ef051a1f8c04c87d70d060b2415184270ca90896183879f05320b0c17187570e4a0eda104c7cb0b3904ae3c6812a82e306c43724109821205c2101c4ff0a121434005850283fb10bc0a241fb8456059c2d241878b32166c0568526824304843f9416b82d61412094c1290a0904ee09d8504826b04d42824127824e1412011c187004505b60b6850483f319bc28241f7830e13520fac6710a0907562188504839b10cc28241c3838614120e2c1870c75063e0c78504836f06dc2824033830e00ca0bcc1790a0907062118504837f061c0e6417f830e05fa0bec18702f906060c381808373061c12641b1885a1412090c1210a0906a60df8504831b08f42824151829e05440c684a483330c8c1d8419583a60dea02cc4df00b1064e21c8612830b013c2fd41838b7e13cc372417780da027a054c2510cbd029e0538049015105ce28285db047e16da0b5c16b046e161a0b5c28d01320efa0b3c2370a09059617283ef08ed) (q (ReplayFast.packedGroup 6 0x134428b809b0a160f0c0e8837b0ab9026e2c0865d0b1100c601d809b053a0f8406080a1004713fc0188023069a1af4365858881370034048860f064a03040748207050502462468330807f003c26884b2801f023c1f584d10962003c1b78361007e024434782c8807f06f401f4091801e0324114809102fa02b42fc40918122023c007836106de0fac164843d015a1d3408683e3055e0c340278509011e08ec00a85fb01350246007836109620324114808f07d613443d28305087a02b434780910e0a05f408683e2801f12341a180a904e6048c2e686e7001d048e288825f002903063e085cd0b3a16a40ca8588801b0ad400682bc8173030404d408f811e032409186a50171048e0c084d1008a060c2b14045802a048c21283e502c610f4022418389a21abc0918516830302a430582290f5a09cc101417f87d6114a0bcc0050a0d019e033832082ef019c14b830882e304f401d40b7816e06e203ac0b700e900ce05b8032816702dc059416986be14020b0c3710a01057625a84d882b712d41c84149896a113a0a3c4b508950506260851e827b0e3c28f4131899a147a094c2690a3d0486133851e823b111428f41078882147a07dc4c30a3d03de244851e81c3050400a40cb84fa032a00ec00b0039036e19680fa80d30fc40344021825e0082041c1c7010502f609c81288143081c05040ad883e1ad204ac05d0b7d01961f9815a80bb005428d400f8b6e08ec2c4400580ba1474032851b020e02b42888273000a003c04980e106860dc413c850100a202f40c581e080cb019402e85ed01ed019604680db0a02047409083a900ca1f1428f40658e2602b42888367020e131404a80650d220b2420281608243017428e411d80ba03de007851c80bb1c4c0568511020e01740568121026203dc09e8511023a1b04363413d880e11f433384a508220d5a02ec05d011504c6028808a82430484287412d870e147a090c0ad0a2204740ab8106823b0d0c1b382930de5041e083851704e61b6428d87130241041e08e85010a2e1f940834121800a041a08ec0db0aa1041e083851c801f1f943ee800e80331f743f280190a0104563cc8510821f13a42834109872e0522077c1790805017628d805d01de144c18b829109061a2412640ef80a202b408484870a3e0f5c37d833701dd042602e82910a25041e389810903b6041c149410983a204240f080510a021d643ec850a8213075c0454107816e02b40ec810708f2124c28f83db090d041e24a82d9094d03de24b80ad068a129c19b808b01df144418c805d0a25029602880a50a010116022846c81b30ca4067c35b0615004e00982b8819703a413d82eb08ed030e11c8500817f01b410681e88157089c28040a98482140204dc7c10935025e11c87c2812306f40cf8471055a0f8a03ec121061901c6249871c80bb013c0288297013d010e1c28198807f110c2374037811600c602980510b0d008e2c3875f0b9d005600282410a02001411d8507000a032400a8119045219ec285401580fa0d7400284cf002a19842e78401045216aa00ac005099e01f41ae8661002a0474194805c802b001411d84ff0a0e00141148241001f1eb42804005800a141c00a851f0a1a003c00bc50904aa07b2007c043099e01f41ae8661000a1b9420281b10046005428f8017065213fc03e84cf0dca06c4202835d0cc200143a6803104a6127c34f827506fa0d04055821b001e08640c4875b0b1900c604680db0a0208d42c0877d0b55005e267807d06ba198400282c7002e022402186e500ba0c2c20281b105ca203c1d680d901860e2419f824b0dee041c01b817f0442093c13b80238b721d7c2c14017802a133c03e835d0cc213fc00b84dd0599005e03e8023071213fc2488005002a133c1ae8661002e0b9414c8815059a1874158830b0f3e09ac048809b028e001a00bc51f0cc2005a011c0150a3e133c03e835d0cc20eb4172801780ba033a002c04300460224267807d06ba12cc20282470a0208bc23d8017002a1984161800500620b94407832701b20eb4185838903ca079c08380370ed6140c36287fd0a721d3409640318a3e00c42dc86690b5500c628f803101b609dc3f5862f0e9900c604487fd0152166440382c7022207dc10086eb00e2001c09e810f02d21cf40c04023899e01f41ae8661002a13fc011832902ee03bc112402380fa133c1ae80150a3e198415b4017802a147c267807d06ba1984011801708f612cc2028469076e0ecc1c481c90a0600c405f84fe8063133c03e835d002e008c259846907660e240e48503048e140423d81ab0cc2116c01f4017802a147c267807d06ba198401880cb002e1f9428087dd0a22025c02987df0b05005e00a851f099e01f41ae866101960424018802301ee160c2da82710b6605c41728017039103de28f80e7812e1442065c031099e01f41ae8661002a147c01181ab0dca06c423483b3071207240b8827901b6140413a823504a616042ab83c30b5500c601184cf00fa0d7433084ff00860ca440780308087133c03e835d0cc204c2011c04300fa0d74011824701ce032c08340e780fa133c1ae8023096611a4202847b002a147c3308089102a06ec28180f7075a0df41c2872d0466039c28840f7811202fe194832d021208cc28881150b65008e0cd80150a3e133c03e835d0cc2) (ReplayFast.packedGroup 6 0x201dc03b0a120b3c286404b800201b4107826e80770aa40008507007613fc106804b0e620ca409b812506ea18b2025c0970a0d00ee28e82a90096141c0bc8071007608b43db807d8fd61882038c001092601c4097861f0a3101c62ac82cf0aa9012e283804b0185016631b850a80970aa401dc08b0df5005e3bb8166800b0ef4000c001002e08fc00287630095000601d85110a1a0164038813d03d6022428b800101ca0a2c101407189d2016400b823f027a160c3e085b702f60d0c11f80010df6023a02cc05909fe005c35b800480b314340008135000a005c014c0dd0119001628b862f0e9a00043ea85170c5e08fc014807d0cee005c01480710a1a01f428b803b0002001402c80d5048615fa06ac7ed047d0016014807d0a2e105c204840d047e005c286849300020014121857f04aa048425d407180e200a4093807c80e300a403e823f002e057428b840d00e2146a03ec23f009616fa038c4e9080a140c11f8017000207e421b8071048601e62468588807708fc17b80e70a1a00ec00080c88077147408e801780fa00a400b851100f200ec27f407980fa00040b38078818310dc09d409b80ba164a03cc09b0a0e145c03c807c8137026c03e800101ca186c285409b80fa000406a800100fa13a400580c90acd01f611f814d002f026c00b82f7000208fc28b811b00fa0304194817704860a142518677078a1bec24a841702be056c08486ee818301f4000824300b605b203ec09b00fa0ca406084fe80fb08fc08d80170136045c1ba851700fa1e44283407d847e0004036861d00fa08ac3ca81430a121fac0f94117802e08fc27f8517022e141c000822b02da19a4285416d813614320a1c23f0002166430281fa8237046c04dc09b0279049e33b823e822f045c0f0805109fd026e28b801700f30004072828a80bf017c03c802e802f005c11f851701361fbc025409b8136143400080f38192147206ac0c90b25026e286800101ca035400bc0170a0500a6000818c802f146c0a18127002e0ca401380f305120fd4000823f035220040b6809b0c6a033c164401782fa049c194816f002e083c0144017847e005c283417d90021d320b7c1430a19049e11f814309fe0004093816f02f308ac0b5824282df08fc0b787ed020d05be2c186dd0b3105ae3db87eb0d71057e2c082530b05049e28d8143024e13fc002850c824f2004000812709fe05e42c1415b8b061e6c2c04143828608fc00080e50a16002c3028508828704f427f800101ca1eb40c6413d8002059c283413582ce149208ec4f9047d023e2df847b0b05000608e851d000208ec08d40018a0e023c00041298c0a1692091c23b0a3904861bf843a8003000408ec23f0c9e145a000c8010a3608fc08d80010a39046e11f804b0a1904660e9870c821b1574005859a820f149c002857e820b18d43914059822e1d7420484170bfe07841a2866709de0d3c02c40ef8cce1c32059c0b30a21035628b80d50a15003e08e800e81db01dc29340d589321a5a05dc34309ee1c9a045c0bb011503062bb850c81731b7428340b386a612aa050c6150a1500e601c80a0815f1f5428e40ad840e0afa050c13d01b5010e1ae81030085027621b8613020d026e286804b0a2e19dc202843d0c9e03bc1dd850a8123161c146809902d6046c0e681350c99021e081841b0769000e001873502de163a025c51d0096141c28b809b0122146c04383a901ce135c3ee811901be0274259836f06c20b24317843d01c10276202875c810f026c3dc80e70122146c043811909ae058425984050efa1d3429e409b802a146c28b80918db21f74043408f8db2145a043c7d50022142a02dc17909fd012e28e858b0096147423d84db04ea00540c8404b8a3a08bc3e24047807a179201fc0b70066096c17583c6806b005401a851c807b005428e403b80a6022a01ac3430dbd00a603687790e61004e09481210075003e1fa82e5083618c2006c0e904c209ec175814908e90006268800f000219fc25940018002003c189823b01520324114808f07d6134400981cb02fe11d401d874d006a00a41f18143091a003201ac015091a0302018c581004718142bf4013801e0354011801280530ab4157805a80471344076802280271234007831304760324114874d001b04140064001801e1344043843d001e0c4c11d80a9019208a404783eb002a00fc2158001006200f4014831f0e9a004a014c2c90e52016c1478073009612340ad803500520f7c15e403d8062000401f84610856110c21e800f062608ec05480c90452023c1f5801509a21454195860f00660b2439482db0e9a00ec06a8283013a0af4246800d046202e2018c001011e0fac1ef802306561d2a011c48d0e9a003c189823b015203241148013801a08c40ed853d00a2057a006c0af0029000611d80a90452023c00a874d00020a740604001811e000401f84610856003c189823b01920fac00a800d012216ec10880270f6a0712000c23b007e11842158405088610f421b800f062602a40648229011e0fac00a84d109420b2401880350046004c0ee803d05721dcc00080b306820df40238581093e12e2023c7650fb5004e01a860f0f62004c023402389a200540478229019202a411d800f0626110c01f840508c20a7406080230c1e081c141824f04760c4c0548229002a))) (q (q (ReplayFast.packedGroup 6 0x1014111836b0951004e01881b70132022c00c8013004a0d0c1b1803900d60ce43808111025d01ae2988051019a07840be811101b900e62c8864b020d009601881568027000c01c82a30062006402c81570686141c009873b0a45004e018836302620c9c04c808b011205dc15a8025073a004c0a082c907fe04ea02cc03109261ccc0ab403981ee0dd40a640318a3a0064018834f0df601da018c019069e03ba00cc0c30a3a01ac018832d01fa01640c680c70262006401c8507067201dc37e85a0807304c412282e5023a00e43b640c780b2045c06387770b21045e249832d048a0b9420d811d010e00d4236837d086e12e202cc18d022e146c0558058822f09cc0db824505ca106c0b483150f1d00c6061803081470c9c14b806f030500c628e806b0062052c0c685070672044c08b85310d36028c19382970e9e060a08bc113022e1a6c27f4117836e02ac095403180d6141c018818d0a0603f403b81170075011608e80448063063409280310a36046429187ff0aa900c620984a508fa00c208cc273010a03f404182e50836101408c4125824a15742aa808b064e0a5c0c28308824b03f4092851b0826129425580ab08fa12641a181db0b4e013c085412581060b9420d8405006a046609a811b07660b2433b812c822f000c10280890106106c0e38135001a0a0a035c0ab00d614741a583d280d71444061806a81af15fc308858080d71474045850700d6035a085c08b061d000e3a68002820f160438780e482031a942d640cf82160432011c61b0b01006609681690761000e15480cf0046000c00c823b0201008e01182a880ff045c0a2402380060064067801500fe008a080c015004501fe00c80cf020e000c03f8101015204941148119026504062aa8229020104962c380a78dfa157203fc019019e02a42698003031e058c092810304520844053807f024e04a42cd857f0592165c02b8043033212142ce4129815204a430281338fe21602094c0030c0a169a053c003033e0cb401384e300eb029c03a4125819e13fc00180370151041e00a80030192008a067c0cf055103ee1a9870f02cd035e055850a819f147400180cf01a717c428840cf8a12043c0618003045a1eec094403f8422106c0e381ad057e066c01f40c78672146a051c55d0672174203ec509039e028a022c41b05ca03ac06a847680631b8427f40198552006400181548047144428d849d0a19006600c823b021d006628e84f90a22000e3a68003055100460b080668007008c008800301f6041c246829f003200c4286822f00fa140a018c00301f6041c00a8023091a0a7c00c851b0a1a13a42bf855304aa0e2a00cc01906ca0ca40bc8015101a063c0188137031606243f981088063063c00c8329058e033c00380d7027e047c02240238552000c1398019006203ec19484d3047603d4067804f01a6008c06340fb891a1f22022c147033a139a018c229000500463a680030356068c07d8011008a049423d81a90a3613a42c1857f0aa61604128838a802303ec092800308f600c4285850d00221f52092c7dd000503ee0648002814b01b4099879480071d3400140798226053a00cc74d00320aa2022c0fb008900660018079014a006427f801502d6146a083c1a301320654068c1270591029627f80d10afe041c052859903b608a411840d183e6181412a80c7039e02940ed4079800601e4068818102b6006409281210f82123419a855f0c5a05843de823b0b6d060606885090f82044424686cd0b11056e0c081210c4a056a0c0c48d0346049c0ca808b02220b24349818103c215fa068c003030e1f043d58191091a176203cc00301a213fc046811100f215fc08380a503c101e608887c10d9a023403c41818f82056c0c2858881a313fc00181810322146c0c381bd09d203420dec1910a3600640b5c23b0b161acc28640d18b0a0b8431e401981a204cc08881a90032053c2a940d18356034427f87d5050e1f740b540d1835603740c881ab03460a1423d801901a216120dcc0970a3504be06e812f059100ee3858676800713a43a6803a8003000c0004045808a0002048c091000103d607a8000836f08dc00041b586e600020d8c62b000106b611e8000803b007400041ab8dda0002099c133000106a60fa8000817b02f4000416582ca0002032c065000105660ac800082af055c00041a78f0a0002049c09300010086010800083470f9c000406b80d60002034c0690001026604c800081af035c00040f981f200020d0c6f10001067e35480008337163c000419983be00020cbc6490001065638b800083231aec000418f87d200020c5c51900010626329800082c7058c00041878ca200020c1c79d000106061e7800082ff13ec000417d839a0002002c005058105ee1a8800080ff01fc0004179852a00020bbc2bb000105be313800082db1864000415f83aa00020aec6810001056e2728000829b15ec000414385fa000209ec20b000104ee3008000803f007c00041398f2e000209bc623000104d620e8000825f070400041278842000208fc11f0001049609b800082430494000411d87de000208dc4270001045e217800082130f2c00040e7879a000206ec3d10001035609c8000812f0fc4000408f884a0002046c12f0001022e146800081130fcc000403b8a3a00ec15440718502) (ReplayFast.packedGroup 6 0x140c0088009032e1eaa008c0110a36001c00f808f0126135c1a1850301be06e413c87a307310046004801f002202e40098208804b003c05740238a36007c0b08092803f003c28e401d80da140c00dc0090342083c0d84019829606cc00340178a0e004c3e584e8801f002c00487630df60d0c03387c88013001c08a84ff000e15dc004858b0a3a001c004801700320a5c11680a300de027c17b840b00361c64007864b0aad006e004858b002e006414b822d0146102c037809f05ee05fc287801b0d0a167413f84a680370284003401989fe1c4c003401784860022007c55b04fe157a004c05b000f1434000c01f003601dc000800701a6003a003c009000e006c0ff806d017e0ca402f830d02421fca000c00100ee006a000c0170a36006400381670002140c24981508033005c2758009803601dc003801902450006003801b03fe000404681b5027a071c04b817b02fe00740048475008200aa00dc5090c22006c285401f8246001a00bc4930e22005a00ec01f0005006e111800680331d8c007401782ce001a007c0c3000d003600980f70bb600542ec400b81ee004c2894007821e01dc0078007001a002c00b801d02a6000c00b80010542164c00c82290b02127c00186870cda006c2c4401d8006005c21c8001054209cc06482d301ca16bc24f8687097205cc00dc37d0a41005e04d80f3002e17941148100802f0054089814b0fa61bf42d182590e1202b2005c00d000e003c00587770016063400186870039002e00580790a0d002e283851b092603ac274800b0159003600680138522000a006c0070a0e01e4087850701ca063424880168017035420d824f04c603a425d82eb0181001e003800b0a36140c00781b9001a043a005c6870005001e001800f0a0e004c228801b000e082412b85a901ca00ec11485da800f008c281800b000e1ddc0128027021a168c02b82290bfa165a013c00304ae1fc42d382290ba5001e3bb80250922009c2d180070acd009e269804301e9001e108832302ba040c0e785fb03b2013c088825d013e00bc1b2807b016e038c0034025800602a42b3800b0b46095c0144023819214740c6801d8006124c3368349080e0d54224401b8a26000c00984390a0e003c00d801d09fe01440ed848107b10076054801d000610e43bb85330ba6015417d80270dea12e419b838306b213b427a401d81520c7414b830b009e1ddc018401b831a0324283801b0a3a124c25383530a561b8c01c401b831a0324009851d0006003c00082a10006124c18e84390972129c1be83430636027c3cf804900e5004e283800f0a36005420d80230026007428d80150646006c0128567005a17c42ae402d8926124401a8554804b00540dc803e80370c8c081851b083600540008273004a159c00d855d010a01f41db820701020bac01640258372071c019803c8027008c007851b08360054009801d8bb6157c0dc81c70049004e011851b0a0e004c281800f0372071c006800f002a007429986730b4500760078032801b106c000800d003900d60e787368067106c01240138046003c28d85070a0603f420d81b9002600ca006c003001a04d40654033838e06e420d8015004a14cc2e98055006317f4014c0ab0b5d009624984a70cee102c168840508de10dc25c83370891008e283851b017a0314274401b852e019a009c31d052e0ec40308385023e03e2007c00f00ee043a007c7cd021d0006007823b002600940118103065a003c26980a9019200040f5800b040e08a402e80770052033c02b87930006155c24f801b009a18ca014c5530b0206bc00dc003093e10e4336837d08b20ed2000c013004a003c05480c90a0e0004114801b0fe203fa00dc0a70b35000600180230026040c1968025001e00040544013802608ec0074013821e01dc0098023021e006c24887c68037003c283801b0452054c001800b0f9602d42ab401b801e022c0af81048027008c08780130016003c283801b01921d4c007855d045204aa009c0130a35008e007823b004613fc00780a9004a00da013c2cb0161009600784d300fe02640688286804713fc014801b8152003a00cc0350005004e045800f023a004a00bc52d0dc616a2009c08f0211003e28e800f0026005c001816700e203dc15180250a36104c0598018802f003c0098017000601c400d4013801e004c0118077004e00642888353086a1c3c07280d6800302241088000804f000c07b8032804701dc018832d036e146c17b81310046009c2748090804f00c405d870e8047065c2814013801e006400980590045000601384e3000201d2011c77701ca144421a8022806b064c2bf4013800600c4009801b803600ce151851b004b00c41968019048a0b9408e8175010e0cec1bc401b80620cb428d824505ca106c0124013836e146a007c0130036018c288800f01f60062007c0030a3603dc151800f023a00c417281310066148c076809d0c2e11d2019c0f7003214441a980530d7a144a007c031010600d4007402581e200d4012401f834a052200dc0630026006428884350a4a092407b8588801f00c41728045026200640078083003e201408d80330766006c0b840638df6004c00c83530a2100e607285a6804b072c0b24013806206dc193801302ae0d0c01283430116056425540258116069c031816f01ba)) (q (ReplayFast.packedGroup 3 0x12000c00102d9003e2708004801b0d4c002c5110003001c00b800503660002002c04b001100060048003001e005c03680d90022052c0008015101a0d9409b816f02160fec07340018002001438c8010800b0064007800d0012006400b80f7048608ac052834900261a1400240138c22004c2d44019801e006402340018002003c04a8001003203dc00985b680330024007801706521bec1a1872c8023002400e8016800b0014001400f8022007c23d800f000e037c3628009003a0042007c00f0a3a162c008c02300320042011c011000e00943de8022804b000c003851b001e050c01280df003e024c3a180e08023) (ReplayFast.packedGroup 2 0x1000e00140054001800e003438c85030a36005c04681b9036a000c00d804f02720004073851d00220194233800f0376072416483890011003600b847b0026005c115851d001a0f4a009c243002d002606d8008802300840044003801201a40014005893a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482506 : (runProg 6 (evenMask 217) (s2482506,get4 s2482506 0) p2482506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h28 h44 h52 h58 h64 h94 h123 h124
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482506 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1422,(R u101 Z2736 101),(R u65 Z21 65)⟩,⟨Z529,(R u94 Z1647 94),(R u57 Z2927 57),Z529⟩,⟨Z802,Z2154,(R u3 Z3897 3),Z802⟩,⟨(R Z1073 u69 69),Z2388,Z4018,(R Z1073 u69 69)⟩⟩,⟨⟨Z184,(R (R Z1499 u89 89) u125 125),Z2784,Z184⟩,⟨Z593,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3158,Z593⟩,⟨Z895,Z2253,Z3939,Z895⟩,⟨(R u71 Z1169 71),Z2468,Z4046,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z367 71),(R u94 Z1542 94),Z2837,(R u71 Z367 71)⟩,⟨(R u94 Z684 94),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z3261 u125 125),(R u94 Z684 94)⟩,⟨Z948,(R (R Z2325 u105 105) u125 125),Z3968,Z948⟩,⟨Z1223,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4078,Z1223⟩⟩,⟨⟨Z473,Z1584,Z2889,Z473⟩,⟨Z777,Z2028,Z3470,Z777⟩,⟨Z1006,Z2361,Z3992,Z1006⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2639,Z4156,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1428,Z2758,(R u65 Z63 65)⟩,⟨Z546,Z1749,(R u123 (R u121 Z3037 121) 123),Z546⟩,⟨(R u65 Z840 65),(R Z2165 u105 105),(R u3 Z3905 3),(R u65 Z840 65)⟩,⟨Z1077,Z2412,Z4026,Z1077⟩⟩,⟨⟨(R Z188 u67 67),(R u94 Z1530 94),Z2792,(R Z188 u67 67)⟩,⟨Z598,(R (R (R (R (R Z1842 u4 4) u35 35) u44 44) u52 52) u164 164),(R (R (R Z3183 u30 30) u58 58) u190 190),Z598⟩,⟨Z902,Z2262,Z3944,Z902⟩,⟨Z1177,Z2476,Z4057,Z1177⟩⟩,⟨⟨(R u65 Z415 65),(R u94 Z1546 94),(R Z2855 u103 103),(R u65 Z415 65)⟩,⟨(R u94 Z698 94),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3298,(R u94 Z698 94)⟩,⟨(R Z969 u67 67),Z2339,Z3975,(R Z969 u67 67)⟩,⟨Z1227,Z2580,Z4112,Z1227⟩⟩,⟨⟨Z480,Z1589,Z2901,Z480⟩,⟨Z787,Z2056,Z3663,Z787⟩,⟨Z1017,Z2369,Z3999,Z1017⟩,⟨(R (R Z1338 u89 89) u122 122),Z2677,Z4167,(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1437,Z2767,(R u65 Z67 65)⟩,⟨Z573,Z1754,(R u123 (R u121 Z3041 121) 123),Z573⟩,⟨Z864,Z2170,(R u3 Z3921 3),Z864⟩,⟨(R u94 Z1113 94),(R Z2433 u103 103),Z4030,(R u94 Z1113 94)⟩⟩,⟨⟨(R Z295 u69 69),(R u94 Z1534 94),Z2797,(R Z295 u69 69)⟩,⟨Z638,Z1856,(R u94 Z3204 94),Z638⟩,⟨Z906,(R Z2272 u124 124),Z3956,Z906⟩,⟨Z1197,Z2484,Z4064,Z1197⟩⟩,⟨⟨Z452,Z1554,Z2859,Z452⟩,⟨(R u71 Z742 71),(R u37 Z1913 37),Z3305,(R u71 Z742 71)⟩,⟨(R (R (R (R (R Z995 u4 4) u19 19) u28 28) u52 52) u148 148),Z2346,Z3980,(R (R (R (R (R Z995 u4 4) u19 19) u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1242 57),(R (R Z2592 u113 113) u122 122),Z4136,(R u57 Z1242 57)⟩⟩,⟨⟨Z486,Z1600,Z2908,Z486⟩,⟨Z794,(R Z2061 u103 103),Z3743,Z794⟩,⟨Z1021,Z2374,Z4008,Z1021⟩,⟨(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),Z2686,(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1470 u30 30) u157 157),Z2771,(R u65 Z71 65)⟩,⟨Z581,(R Z1761 u97 97),(R u57 Z3112 57),Z581⟩,⟨Z882,(R (R (R (R (R Z2195 u11 11) u35 35) u44 44) u59 59) u171 171),(R u3 Z3929 3),Z882⟩,⟨(R u71 Z1161 71),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4035,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u94 Z1538 94),Z2811,(R u71 Z330 71)⟩,⟨Z653,Z1867,(R (R (R Z3232 u59 59) u64 64) u191 191),Z653⟩,⟨Z915,(R u37 Z2281 37),Z3962,Z915⟩,⟨Z1213,(R u57 Z2490 57),Z4073,Z1213⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),Z1580,(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R Z462 u2 2) u9 9)⟩,⟨Z758,(R u101 Z1938 101),(R Z3313 u124 124),Z758⟩,⟨Z1000,Z2353,Z3984,Z1000⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z2616 u19 19) u52 52) u59 59) u179 179),Z4143,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z522,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2923 57),Z522⟩,⟨Z798,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3816,Z798⟩,⟨Z1058,Z2380,Z4013,Z1058⟩,⟨(R u123 Z1386 123),(R Z2697 u124 124),(R u123 Z1386 123),(R u123 Z1386 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1423,(R (R Z2748 u113 113) u125 125),(R u65 Z22 65)⟩,⟨Z531,Z1657,(R u57 Z2928 57),Z531⟩,⟨Z803,Z2158,(R u3 Z3899 3),Z803⟩,⟨(R Z1074 u69 69),(R (R Z2404 u15 15) u39 39),Z4019,(R Z1074 u69 69)⟩⟩,⟨⟨Z185,(R u94 Z1527 94),Z2786,Z185⟩,⟨Z595,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z3179 u58 58) u64 64) u190 190),Z595⟩,⟨Z897,Z2256,Z3940,Z897⟩,⟨(R u71 Z1172 71),Z2472,Z4048,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z368 71),(R u94 Z1543 94),Z2839,(R u71 Z368 71)⟩,⟨(R u94 Z690 94),(R u101 Z1891 101),Z3292,(R u94 Z690 94)⟩,⟨Z950,Z2329,Z3972,Z950⟩,⟨Z1224,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4106,Z1224⟩⟩,⟨⟨Z476,Z1585,Z2896,Z476⟩,⟨(R (R Z780 u8 8) u15 15),Z2051,Z3475,(R (R Z780 u8 8) u15 15)⟩,⟨Z1007,Z2366,Z3993,Z1007⟩,⟨(R u94 Z1325 94),(R Z2643 u113 113),Z4157,(R u94 Z1325 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1431,Z2762,(R u65 Z64 65)⟩,⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),Z1750,(R u123 (R u121 Z3038 121) 123),(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u65 Z843 65),(R (R Z2166 u105 105) u122 122),(R u3 Z3907 3),(R u65 Z843 65)⟩,⟨Z1088,Z2414,Z4027,Z1088⟩⟩,⟨⟨(R Z189 u67 67),(R u94 Z1531 94),Z2793,(R Z189 u67 67)⟩,⟨Z599,(R (R (R (R (R Z1843 u4 4) u35 35) u44 44) u52 52) u164 164),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z599⟩,⟨Z903,Z2264,Z3951,Z903⟩,⟨Z1182,Z2479,Z4059,Z1182⟩⟩,⟨⟨(R u65 Z418 65),(R u94 Z1547 94),(R Z2856 u103 103),(R u65 Z418 65)⟩,⟨(R u71 Z733 71),(R u37 Z1906 37),Z3299,(R u71 Z733 71)⟩,⟨Z970,Z2341,Z3976,Z970⟩,⟨Z1228,(R (R Z2588 u113 113) u122 122),Z4113,Z1228⟩⟩,⟨⟨Z481,Z1590,Z2902,Z481⟩,⟨Z788,Z2057,Z3666,Z788⟩,⟨Z1018,Z2370,Z4000,Z1018⟩,⟨Z1341,Z2679,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1442 u124 124),Z2768,(R u65 Z68 65)⟩,⟨Z574,Z1755,(R u57 Z3106 57),Z574⟩,⟨Z875,(R (R (R (R Z2191 u35 35) u44 44) u59 59) u171 171),(R u3 Z3923 3),Z875⟩,⟨(R u94 Z1119 94),(R Z2434 u103 103),Z4032,(R u94 Z1119 94)⟩⟩,⟨⟨(R Z298 u69 69),(R u94 Z1535 94),Z2798,(R Z298 u69 69)⟩,⟨(R Z646 u69 69),Z1861,(R (R Z3205 u122 122) u125 125),(R Z646 u69 69)⟩,⟨Z908,(R Z2273 u124 124),Z3958,Z908⟩,⟨Z1200,Z2485,Z4067,Z1200⟩⟩,⟨⟨Z453,Z1557,Z2863,Z453⟩,⟨(R u71 Z745 71),(R u101 Z1933 101),Z3306,(R u71 Z745 71)⟩,⟨(R (R (R (R Z996 u4 4) u28 28) u52 52) u148 148),Z2348,Z3981,(R (R (R (R Z996 u4 4) u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1248 57),(R Z2593 u122 122),Z4138,(R u57 Z1248 57)⟩⟩,⟨⟨Z487,Z1606,Z2909,Z487⟩,⟨Z795,(R u57 Z2067 57),Z3746,Z795⟩,⟨Z1022,Z2376,Z4009,Z1022⟩,⟨(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155),Z2689,(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155),(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z179,(R (R Z1471 u30 30) u157 157),Z2776,Z179⟩,⟨Z584,(R Z1763 u97 97),(R u57 Z3116 57),Z584⟩,⟨Z891,(R Z2218 u105 105),(R u3 Z3931 3),Z891⟩,⟨(R u71 Z1163 71),Z2462,Z4041,(R u71 Z1163 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u94 Z1539 94),(R (R Z2829 u23 23) u39 39),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z665,Z1868,(R (R (R Z3233 u59 59) u64 64) u191 191),Z665⟩,⟨Z944,(R u101 Z2304 101),Z3963,Z944⟩,⟨Z1215,(R u57 Z2499 57),Z4074,Z1215⟩⟩,⟨⟨Z467,Z1581,(R (R (R Z2885 u52 52) u64 64) u184 184),Z467⟩,⟨Z770,(R u101 Z1939 101),Z3324,Z770⟩,⟨Z1002,Z2356,Z3987,Z1002⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z2618 u19 19) u35 35) u52 52) u59 59) u179 179),Z4145,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z523,(R u94 Z1634 94),(R u57 Z2924 57),Z523⟩,⟨Z799,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3820,Z799⟩,⟨Z1060,Z2381,Z4015,Z1060⟩,⟨(R u123 Z1387 123),(R Z2698 u124 124),(R u123 Z1387 123),(R u123 Z1387 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1425,Z2753,(R u65 Z31 65)⟩,⟨(R Z543 u67 67),Z1712,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z543 u67 67)⟩,⟨Z804,Z2161,(R u3 Z3901 3),Z804⟩,⟨(R Z1075 u69 69),Z2409,Z4022,(R Z1075 u69 69)⟩⟩,⟨⟨Z186,(R u94 Z1528 94),Z2790,Z186⟩,⟨Z596,Z1818,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z596⟩,⟨Z899,Z2258,Z3942,Z899⟩,⟨(R u71 Z1174 71),Z2474,Z4050,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z370 71),(R u94 Z1544 94),Z2841,(R u71 Z370 71)⟩,⟨(R u94 Z695 94),(R u101 Z1892 101),Z3293,(R u94 Z695 94)⟩,⟨Z952,Z2332,Z3973,Z952⟩,⟨Z1225,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4108,Z1225⟩⟩,⟨⟨Z477,Z1586,Z2897,Z477⟩,⟨(R (R Z782 u8 8) u15 15),Z2054,Z3551,(R (R Z782 u8 8) u15 15)⟩,⟨Z1008,Z2367,Z3995,Z1008⟩,⟨(R u94 Z1326 94),Z2674,Z4163,(R u94 Z1326 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1432,Z2764,(R u65 Z65 65)⟩,⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),Z1752,(R u123 (R u121 Z3039 121) 123),(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u65 Z849 65),(R (R Z2167 u105 105) u122 122),(R u3 Z3909 3),(R u65 Z849 65)⟩,⟨Z1089,Z2415,Z4028,Z1089⟩⟩,⟨⟨(R Z190 u67 67),(R u94 Z1532 94),Z2794,(R Z190 u67 67)⟩,⟨Z626,Z1845,(R u94 Z3199 94),Z626⟩,⟨Z904,Z2267,Z3952,Z904⟩,⟨Z1193,Z2482,Z4061,Z1193⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R u94 Z1551 94),(R Z2857 u103 103),(R (R Z436 u89 89) u105 105)⟩,⟨(R u71 Z739 71),(R u37 Z1907 37),Z3300,(R u71 Z739 71)⟩,⟨(R (R (R (R Z992 u19 19) u28 28) u52 52) u148 148),Z2342,Z3978,(R (R (R (R Z992 u19 19) u28 28) u52 52) u148 148)⟩,⟨Z1229,(R (R Z2589 u113 113) u122 122),Z4132,Z1229⟩⟩,⟨⟨Z482,Z1594,Z2906,Z482⟩,⟨Z790,(R Z2059 u103 103),Z3668,Z790⟩,⟨Z1019,Z2371,Z4001,Z1019⟩,⟨(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155),Z2680,(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155),(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1443 u124 124),Z2769,(R u65 Z69 65)⟩,⟨Z577,Z1758,(R u57 Z3110 57),Z577⟩,⟨Z877,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R u3 Z3925 3),Z877⟩,⟨Z1125,Z2435,Z4033,Z1125⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1536 94),Z2804,(R u71 Z320 71)⟩,⟨(R Z647 u69 69),Z1865,Z3211,(R Z647 u69 69)⟩,⟨Z909,(R Z2274 u124 124),Z3960,Z909⟩,⟨(R (R Z1205 u8 8) u23 23),Z2486,Z4070,(R (R Z1205 u8 8) u23 23)⟩⟩,⟨⟨Z456,Z1560,(R (R (R Z2880 u52 52) u64 64) u184 184),Z456⟩,⟨(R u71 Z751 71),(R u101 Z1936 101),Z3310,(R u71 Z751 71)⟩,⟨Z997,Z2349,Z3982,Z997⟩,⟨Z1288,Z2594,Z4139,Z1288⟩⟩,⟨⟨Z491,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2910,Z491⟩,⟨Z796,(R u57 Z2076 57),Z3752,Z796⟩,⟨Z1023,Z2378,Z4011,Z1023⟩,⟨Z1384,Z2692,Z1384,Z1384⟩⟩⟩,⟨⟨⟨Z181,(R u94 Z1475 94),Z2780,Z181⟩,⟨Z586,Z1799,(R u57 Z3117 57),Z586⟩,⟨Z892,Z2250,(R u3 Z3935 3),Z892⟩,⟨(R u71 Z1165 71),Z2463,Z4042,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z365 71),(R u94 Z1540 94),Z2833,(R u71 Z365 71)⟩,⟨(R (R Z678 u30 30) u142 142),Z1869,(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z678 u30 30) u142 142)⟩,⟨Z945,(R u101 Z2311 101),Z3964,Z945⟩,⟨Z1217,Z2541,Z4075,Z1217⟩⟩,⟨⟨Z469,Z1582,Z2886,Z469⟩,⟨Z771,(R u101 Z1940 101),Z3328,Z771⟩,⟨Z1003,Z2358,Z3990,Z1003⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R (R Z2619 u19 19) u35 35) u52 52) u59 59) u179 179),Z4146,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z525,(R u94 Z1636 94),(R u57 Z2925 57),Z525⟩,⟨Z800,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3868,Z800⟩,⟨(R Z1070 u69 69),Z2382,Z4016,(R Z1070 u69 69)⟩,⟨(R Z1388 u89 89),(R u37 Z2703 37),(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1426,Z2755,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z545 u67 67),Z1726,(R u123 (R u121 Z3036 121) 123),(R Z545 u67 67)⟩,⟨Z805,(R (R Z2164 u105 105) u122 122),(R u3 Z3903 3),Z805⟩,⟨Z1076,Z2411,Z4025,Z1076⟩⟩,⟨⟨Z187,(R u94 Z1529 94),Z2791,Z187⟩,⟨Z597,(R (R (R (R Z1839 u35 35) u44 44) u52 52) u164 164),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z597⟩,⟨Z901,Z2260,Z3943,Z901⟩,⟨(R u71 Z1175 71),Z2475,Z4056,(R u71 Z1175 71)⟩⟩,⟨⟨Z386,(R u94 Z1545 94),(R Z2853 u103 103),Z386⟩,⟨(R u94 Z697 94),(R u101 Z1901 101),Z3294,(R u94 Z697 94)⟩,⟨Z954,Z2335,Z3974,Z954⟩,⟨Z1226,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4110,Z1226⟩⟩,⟨⟨Z479,Z1588,Z2900,Z479⟩,⟨Z785,Z2055,Z3613,Z785⟩,⟨Z1009,Z2368,Z3997,Z1009⟩,⟨(R u94 Z1331 94),Z2676,Z4164,(R u94 Z1331 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1434,Z2766,(R u65 Z66 65)⟩,⟨(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),Z1753,(R u123 (R u121 Z3040 121) 123),(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2168 u105 105) u122 122),(R u3 Z3915 3),(R (R Z859 u89 89) u113 113)⟩,⟨(R u94 Z1104 94),Z2418,Z4029,(R u94 Z1104 94)⟩⟩,⟨⟨Z284,(R u94 Z1533 94),Z2796,Z284⟩,⟨Z637,Z1849,(R u94 Z3200 94),Z637⟩,⟨Z905,(R Z2270 u124 124),Z3954,Z905⟩,⟨Z1195,Z2483,Z4063,Z1195⟩⟩,⟨⟨Z440,Z1553,(R Z2858 u103 103),Z440⟩,⟨(R u71 Z740 71),(R u37 Z1910 37),Z3304,(R u71 Z740 71)⟩,⟨(R (R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52) u148 148),Z2345,Z3979,(R (R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1239 57),(R (R Z2591 u113 113) u122 122),Z4134,(R u57 Z1239 57)⟩⟩,⟨⟨Z485,Z1595,Z2907,Z485⟩,⟨Z791,(R Z2060 u103 103),Z3670,Z791⟩,⟨Z1020,Z2372,Z4002,Z1020⟩,⟨(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),Z2685,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1469 u30 30) u157 157),Z2770,(R u65 Z70 65)⟩,⟨Z579,(R Z1760 u97 97),(R u57 Z3111 57),Z579⟩,⟨Z879,(R (R (R (R (R Z2194 u11 11) u35 35) u44 44) u59 59) u171 171),(R u3 Z3927 3),Z879⟩,⟨(R u71 Z1158 71),Z2439,Z4034,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1537 94),Z2806,(R u71 Z321 71)⟩,⟨Z652,Z1866,Z3231,Z652⟩,⟨Z910,(R u37 Z2278 37),Z3961,Z910⟩,⟨Z1212,Z2487,Z4071,Z1212⟩⟩,⟨⟨Z459,Z1566,(R (R Z2883 u64 64) u184 184),Z459⟩,⟨Z754,(R u101 Z1937 101),(R Z3311 u124 124),Z754⟩,⟨Z999,Z2351,Z3983,Z999⟩,⟨Z1296,(R (R (R (R Z2615 u35 35) u52 52) u59 59) u179 179),Z4141,Z1296⟩⟩,⟨⟨Z520,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2911,Z520⟩,⟨Z797,Z2117,Z3756,Z797⟩,⟨Z1050,Z2379,Z4012,Z1050⟩,⟨(R u123 Z1385 123),(R Z2694 u124 124),(R u123 Z1385 123),(R u123 Z1385 123)⟩⟩⟩,⟨⟨⟨Z183,(R u94 Z1476 94),Z2781,Z183⟩,⟨Z587,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z3118 57),Z587⟩,⟨Z894,Z2251,(R u3 Z3937 3),Z894⟩,⟨(R u71 Z1167 71),Z2465,Z4044,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z366 71),(R u94 Z1541 94),Z2834,(R u71 Z366 71)⟩,⟨(R u94 Z681 94),Z1870,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u94 Z681 94)⟩,⟨Z947,(R u101 Z2317 101),Z3965,Z947⟩,⟨Z1221,Z2548,Z4077,Z1221⟩⟩,⟨⟨Z470,Z1583,Z2888,Z470⟩,⟨Z774,Z2011,Z3420,Z774⟩,⟨Z1005,Z2359,Z3991,Z1005⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R u123 Z2637 123),Z4154,(R (R (R Z1313 u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z526,Z1641,(R u57 Z2926 57),Z526⟩,⟨Z801,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u3 Z3895 3),Z801⟩,⟨(R Z1072 u69 69),Z2385,Z4017,(R Z1072 u69 69)⟩,⟨Z1421,(R u101 Z2729 101),Z1421,Z1421⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482506 ok2482506)
