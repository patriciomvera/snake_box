import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2481049 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9224480056518695862450) (lf 155653) (lf 155653)) (lf 53330676293649) (lf 2287666513556575436826) (lf 123709622493337)) (node (node (lf 918828891648401540) (lf 3178773) (lf 918828891648401540) (lf 918828891648401540)) (lf 99517413531813) (lf 106115691405471) (lf 123710025195679)) (node (node (lf 117108257235091) (lf 3277151) (lf 117108257235091) (lf 117108257235091)) (lf 1053937981860438178) (lf 44535120453701) (lf 9003074085041039229124)) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (lf 106114751783081) (lf 15101206673) (lf 1639370194860736556))) (node (node (node (lf 2508919334607006007301) (lf 16846250171) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 106113677861009) (lf 9224227824150619963546) (lf 4501428942933745877018)) (node (node (lf 5436088337) (lf 3211559) (lf 5436088337) (lf 5436088337)) (lf 2751782947) (lf 292768064666468384) (lf 53332555735073)) (node (node (lf 1237015) (lf 92369177608216) (lf 1237015) (lf 1237015)) (lf 3984766962290204688396) (lf 119310502109321) (lf 135805726941351)) (node (lf 88521223348365) (lf 3557187619) (lf 981902380739747986) (lf 17114718443))) (node (node (node (lf 22541666230281) (lf 9445881521099734106302) (lf 22541666230281) (lf 22541666230281)) (lf 11208532131) (lf 11658617006051033448476) (lf 53332555767837)) (node (node (lf 3422740499) (lf 3244351) (lf 3422740499) (lf 3422740499)) (lf 1384489) (lf 46734412161093) (lf 9445746397716005191888)) (node (node (lf 18143619768341) (lf 117659019165736) (lf 18143619768341) (lf 18143619768341)) (lf 3288719399) (lf 1679437) (lf 7047258153)) (node (lf 6375596059) (lf 32988906012708) (lf 121510599237781) (lf 15906709681))) (node (node (node (lf 756688309946753156) (lf 3285391) (lf 756688309946753156) (lf 756688309946753156)) (lf 29139809902597) (lf 35738356244511) (lf 1008927826794610844)) (node (node (lf 46731190509587) (lf 3178833) (lf 46731190509587) (lf 46731190509587)) (lf 8560081976655523119240) (lf 125907840311429) (lf 15369789603)) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (lf 16040452263) (lf 15906611405) (lf 7315742763)) (node (lf 1318945) (lf 4161159206) (lf 51682885550102) (lf 67076786634802)))) (node (node (node (node (lf 1204357) (lf 17114783975) (lf 1204357) (lf 1204357)) (lf 88521357631641) (lf 4501275802401721630746) (lf 1008925627905638552)) (node (node (lf 148437157003280) (lf 3211543) (lf 148437157003280) (lf 148437157003280)) (lf 125906229469349) (lf 140200551866543) (lf 140202699612375)) (node (node (lf 86321931657349) (lf 3309933) (lf 86321931657349) (lf 86321931657349)) (lf 33538393350187) (lf 57729796874249) (lf 9003074083391570215076)) (node (node (lf 51129505521685) (lf 1835104) (lf 51129505521685) (lf 51129505521685)) (lf 97318390276241) (lf 6107603027) (lf 15906676941))) (node (node (node (lf 13221568645) (lf 69827243663455) (lf 13221568645) (lf 13221568645)) (lf 7084274890716363292816) (lf 35738222026805) (lf 14832853147)) (node (node (lf 11879456909) (lf 3309867) (lf 11879456909) (lf 11879456909)) (lf 6912548903) (lf 35738289045536) (lf 53332622835744)) (node (node (lf 47830836387863) (lf 117657945423896) (lf 47830836387863) (lf 47830836387863)) (lf 95119232770189) (lf 8560226109437932765320) (lf 8781695141208057757862)) (node (lf 8117288054694580748428) (lf 417811) (lf 46734814781461) (lf 17114718383))) (node (node (node (lf 9740061028098951421956) (lf 9408965512754617893054) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 15235113123) (lf 106115557187741) (lf 12839352759550854397980)) (node (node (lf 10134659219) (lf 3227973) (lf 10134659219) (lf 10134659219)) (lf 57727649128487) (lf 55530236715013) (lf 9445746397715736690848)) (node (node (lf 17593863946260) (lf 102266124582956) (lf 17593863946260) (lf 17593863946260)) (lf 7449468971) (lf 6241755205) (lf 128108608659657)) (node (lf 3468267126628559306774) (lf 12685058227) (lf 8117540287063797563540) (lf 1153052362330144976))) (node (node (node (lf 24740957888517) (lf 3178761) (lf 24740957888517) (lf 24740957888517)) (lf 55528894341157) (lf 8523358271) (lf 69825498701911)) (node (node (lf 46731190542357) (lf 3342673) (lf 46731190542357) (lf 46731190542357)) (lf 10994736874783114616866) (lf 1026932878649892996) (lf 1053968771944571042)) (node (node (lf 10404369013426501148690) (lf 126456320278586) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 26941189365801) (lf 1712209) (lf 4501501009324950700074)) (node (lf 35736342749209) (lf 12953493673) (lf 8191327264458147414166) (lf 2007251)))) (node (node (node (node (lf 1089541) (lf 8523833451) (lf 1089541) (lf 1089541)) (lf 123705863954585) (lf 103916399648923) (lf 1794139)) (node (node (lf 11678236816) (lf 3244315) (lf 11678236816) (lf 11678236816)) (lf 125905692565637) (lf 1144019871287689374) (lf 1008928926708973726)) (node (node (lf 117108257235077) (lf 3244399) (lf 117108257235077) (lf 117108257235077)) (lf 26941055082509) (lf 468418346611163144) (lf 61029808365639)) (node (lf 3394345040695296950284) (lf 11879686289) (lf 6107586579) (lf 1067481769849749676))) (node (node (node (lf 11074183301) (lf 69827176546366) (lf 11074183301) (lf 11074183301)) (lf 1335331) (lf 33539064504349) (lf 14698569883)) (node (node (lf 14027071633) (lf 3260721) (lf 14027071633) (lf 14027071633)) (lf 10847144907794660253730) (lf 12953575585) (lf 141302345490653)) (node (node (lf 10256777031044749778962) (lf 102265050841116) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 6936768500368374268044) (lf 745549) (lf 1908841)) (node (lf 8117414157133615890572) (lf 12148170915) (lf 46734747664404) (lf 17248936173))) (node (node (node (lf 92918464454789) (lf 17248821441) (lf 92918464454789) (lf 92918464454789)) (lf 29139809902627) (lf 106115557138605) (lf 123709890928845)) (node (node (lf 12013756563) (lf 3293511) (lf 12013756563) (lf 12013756563)) (lf 468396903785332744) (lf 11953940561512800755716) (lf 7181475939)) (node (node (lf 10805780631) (lf 125355869110316) (lf 10805780631) (lf 10805780631)) (lf 11879702699) (lf 3984911095072614285324) (lf 128108608430249)) (node (lf 14966595743) (lf 12148056213) (lf 9003002018649834291348) (lf 1153052362061512880))) (node (node (node (lf 95117487743109) (lf 3178765) (lf 95117487743109) (lf 95117487743109)) (lf 88255274378863047984037892) (lf 4228341791) (lf 52232909938719)) (node (node (lf 29139004465157) (lf 3178845) (lf 29139004465157) (lf 29139004465157)) (lf 129204361732267) (lf 179226167279687) (lf 486445941139456036)) (node (node (lf 102814874558611) (lf 117660629778496) (lf 102814874558611) (lf 102814874558611)) (lf 26941055115281) (lf 1513254010118275088) (lf 15906726059)) (node (lf 35736342732825) (lf 12886376616) (lf 9076798001593970114710) (lf 2023635)))) (node (node (node (node (lf 2483134469) (lf 8255135803) (lf 2483134469) (lf 2483134469)) (lf 123705863938201) (lf 102816351084699) (lf 6241869851)) (node (node (lf 2214731785) (lf 3277089) (lf 2214731785) (lf 2214731785)) (lf 8412490009117514285188) (lf 35738356260913) (lf 1843297)) (node (node (lf 117110136348821) (lf 3342703) (lf 117110136348821) (lf 117110136348821)) (lf 33538124849165) (lf 110514274869385) (lf 495453140528414758)) (node (lf 86322065875085) (lf 12953460881) (lf 14295916691) (lf 69826438291503))) (node (node (node (lf 1122313) (lf 141304358953151) (lf 1122313) (lf 1122313)) (lf 3422871587) (lf 35738221912093) (lf 53332555817045)) (node (node (lf 1543675923) (lf 3244349) (lf 1543675923) (lf 1543675923)) (lf 127005338427555) (lf 12953460897) (lf 141302345474265)) (node (node (lf 86871620378770) (lf 102265856147496) (lf 86871620378770) (lf 86871620378770)) (lf 8707709974640019669132) (lf 1794253) (lf 7047274569)) (node (lf 4228128799) (lf 837768498751226002) (lf 119311307530437) (lf 16040927409))) (node (node (node (lf 110512261111941) (lf 3195139) (lf 110512261111941) (lf 110512261111941)) (lf 55528894275619) (lf 864795044787617948) (lf 1008927827197329612)) (node (node (lf 15944596496403) (lf 3244363) (lf 15944596496403) (lf 15944596496403)) (lf 11879653541) (lf 117111478853765) (lf 7181459491)) (node (node (lf 10805780617) (lf 117659824472116) (lf 10805780617) (lf 10805780617)) (lf 11745452199) (lf 14027432077) (lf 15638012073)) (node (lf 12819095703) (lf 4228276263) (lf 52232641372183) (lf 1007667))) (node (node (node (lf 95118293049477) (lf 3244303) (lf 95118293049477) (lf 95118293049477)) (lf 125905424130211) (lf 8523341871) (lf 12913288357932669026334)) (node (node (lf 83417800140907063963435012) (lf 3342685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 102816082649251) (lf 14362935495) (lf 130307497681093)) (node (node (lf 120409073901723) (lf 116561655005256) (lf 120409073901723) (lf 120409073901723)) (lf 11215908654132681342992) (lf 14027432081) (lf 1941613)) (node (lf 53330676293661) (lf 1531963) (lf 123709622509769) (lf 2056371))))) (node (node (node (node (node (lf 286725) (lf 16443547861) (lf 286725) (lf 286725)) (lf 87045020344130017658339344) (lf 4501284810151336230954) (lf 119311307448473)) (node (node (lf 253969) (lf 3195157) (lf 253969) (lf 253969)) (lf 95119098552453) (lf 140200686117051) (lf 140202833862871)) (node (node (lf 99516339626131) (lf 3318163) (lf 99516339626131) (lf 99516339626131)) (lf 1053944579064422562) (lf 40136939708425) (lf 9003074085041039229092)) (node (node (lf 51131384569883) (lf 126458065109076) (lf 51131384569883) (lf 51131384569883)) (lf 11879702697) (lf 1008921229187940496) (lf 15906726117))) (node (node (node (lf 9463472261) (lf 16846119099) (lf 9463472261) (lf 9463472261)) (lf 123705863905425) (lf 9224218816401005428890) (lf 14967087323)) (node (node (lf 5436219409) (lf 3309863) (lf 5436219409) (lf 5436219409)) (lf 56627600613411) (lf 35738289143856) (lf 53332622934096)) (node (node (lf 1677910035) (lf 98966247473176) (lf 1677910035) (lf 1677910035)) (lf 3984766962290204639244) (lf 128107668906121) (lf 135805189808295)) (node (lf 121506840682637) (lf 3557187603) (lf 1744981) (lf 16040943791))) (node (node (node (lf 40133852274697) (lf 9445881521099733975230) (lf 40133852274697) (lf 40133852274697)) (lf 11476967587) (lf 11658630518499183001628) (lf 53332555702301)) (node (node (lf 5570224147) (lf 3277119) (lf 5570224147) (lf 5570224147)) (lf 26940786663461) (lf 55530505183301) (lf 8302034753247350751392)) (node (node (lf 13745439023113) (lf 125355600674856) (lf 13745439023113) (lf 13745439023113)) (lf 4228259887) (lf 5436448837) (lf 57731139051561)) (node (lf 4228112407) (lf 32988906012692) (lf 119311307415701) (lf 17248886993))) (node (node (node (lf 900803498022609028) (lf 3293443) (lf 900803498022609028) (lf 900803498022609028)) (lf 55528894308389) (lf 69823350956091) (lf 1826911)) (node (node (lf 46732801122323) (lf 3211601) (lf 46732801122323) (lf 46732801122323)) (lf 1400875) (lf 125908377182341) (lf 15772475619)) (node (node (lf 50031738724379) (lf 117660227125306) (lf 50031738724379) (lf 50031738724379)) (lf 16040583343) (lf 14832738445) (lf 7449960547)) (node (lf 18144022470681) (lf 4161159190) (lf 119311441748167) (lf 2023669)))) (node (node (node (node (lf 1335429) (lf 17114783959) (lf 1335429) (lf 1335429)) (lf 106113677910173) (lf 4501284809600976371738) (lf 977398781112287384)) (node (node (lf 1302673) (lf 3227927) (lf 1302673) (lf 1302673)) (lf 125905424130181) (lf 140200551866527) (lf 122610245099679)) (node (node (lf 99516339658901) (lf 3342701) (lf 99516339658901) (lf 99516339658901)) (lf 33538124898341) (lf 468418346611163204) (lf 9003074085041038983332)) (node (node (lf 51131384602653) (lf 1867876) (lf 51131384602653) (lf 51131384602653)) (lf 11879686313) (lf 5704933395) (lf 15906676909))) (node (node (node (lf 10000375941) (lf 69827243663423) (lf 10000375941) (lf 10000375941)) (lf 8264866511433774596240) (lf 35738222026797) (lf 14967070931)) (node (node (lf 14026940557) (lf 3178801) (lf 14026940557) (lf 14026940557)) (lf 3154436131) (lf 35738154827808) (lf 53332488618016)) (node (node (lf 5838675991) (lf 125354526933016) (lf 5838675991) (lf 5838675991)) (lf 130303739125925) (lf 8560262138234951729288) (lf 9076843046387410583718)) (node (lf 8117414157133615939732) (lf 3959840803) (lf 51132995510293) (lf 140203773485287))) (node (node (node (lf 9740205143287027277828) (lf 17249067233) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8338730055520019054755) (lf 103916399665325) (lf 123709890978005)) (node (node (lf 10403094675) (lf 3211591) (lf 10403094675) (lf 10403094675)) (lf 26940786647049) (lf 55531042086981) (lf 9445746396616225063072)) (node (node (lf 13745371906056) (lf 105564659515436) (lf 13745371906056) (lf 13745371906056)) (lf 4228243495) (lf 7315497029) (lf 128108608659625)) (node (lf 10805829787) (lf 12148170917) (lf 9003002018649834406036) (lf 1153052362330144944))) (node (node (node (lf 42334217805837) (lf 3211529) (lf 42334217805837) (lf 42334217805837)) (lf 55528357404677) (lf 69823350956079) (lf 53332690001951)) (node (node (lf 29138736029701) (lf 3227987) (lf 29138736029701) (lf 29138736029701)) (lf 10994736881380318601250) (lf 1026937276964839556) (lf 1876069)) (node (node (lf 87421711769747) (lf 1523770) (lf 87421711769747) (lf 87421711769747)) (lf 35737416622125) (lf 53331750395977) (lf 16040960235)) (node (lf 53328528793625) (lf 12953493657) (lf 9076798002144061571222) (lf 2007219)))) (node (node (node (node (lf 1409359877) (lf 8523833435) (lf 1409359877) (lf 1409359877)) (lf 123708011454623) (lf 105015911276699) (lf 6376104027)) (node (node (lf 1187857) (lf 3277083) (lf 1187857) (lf 1187857)) (lf 125906229436549) (lf 1144019871287591070) (lf 1144037465621479582)) (node (node (lf 117110136316053) (lf 3260783) (lf 117110136316053) (lf 117110136316053)) (lf 59926672416805) (lf 468418346611146760) (lf 61029808365607)) (node (lf 88521223397525) (lf 106114751733905) (lf 12470404365078758055954) (lf 1957999))) (node (node (node (lf 13221666949) (lf 69827176415294) (lf 13221666949) (lf 13221666949)) (lf 2617548835) (lf 33539064438813) (lf 16846119067)) (node (node (lf 14027202705) (lf 3309873) (lf 14027202705) (lf 14027202705)) (lf 96218610196643) (lf 17248559295) (lf 123710025212065)) (node (node (lf 87421443301523) (lf 105563585773596) (lf 87421443301523) (lf 87421443301523)) (lf 8707709976289488486564) (lf 876621) (lf 7047274597)) (node (lf 1302559) (lf 12148170899) (lf 414377900465750036) (lf 16040960209))) (node (node (node (lf 110510650499205) (lf 141304291655872) (lf 110510650499205) (lf 110510650499205)) (lf 55528088969251) (lf 106115557138589) (lf 123709890928797)) (node (node (lf 14161240211) (lf 3342663) (lf 14161240211) (lf 14161240211)) (lf 468400752277372936) (lf 117111747322053) (lf 6778806307)) (node (node (lf 10268893321) (lf 1409068) (lf 10268893321) (lf 10268893321)) (lf 11879702695) (lf 14027432133) (lf 15638241481)) (node (lf 10671579287) (lf 16443154597) (lf 1761367) (lf 1153051262549885104))) (node (node (node (lf 95118293082253) (lf 3195149) (lf 95118293082253) (lf 95118293082253)) (lf 88255274414894044026257412) (lf 8523341883) (lf 69825364451359)) (node (node (lf 46731190509573) (lf 3195229) (lf 46731190509573) (lf 46731190509573)) (lf 102815948431523) (lf 179227241021511) (lf 468429893160960036)) (node (node (lf 120407060603027) (lf 125357211287616) (lf 120407060603027) (lf 120407060603027)) (lf 35737416605713) (lf 1513262256791060496) (lf 16040943787)) (node (lf 53328528777241) (lf 12886376600) (lf 123709622509781) (lf 2023603)))) (node (node (node (node (lf 2483200005) (lf 17114816747) (lf 2483200005) (lf 2483200005)) (lf 106113677893777) (lf 7010609527555859234970) (lf 6376087635)) (node (node (lf 3288473609) (lf 3178789) (lf 3288473609) (lf 3288473609)) (lf 8412526037914533249156) (lf 35738356260897) (lf 53332690051153)) (node (node (lf 117110136283269) (lf 3252619) (lf 117110136283269) (lf 117110136283269)) (lf 59927477723173) (lf 119311039013063) (lf 468430992672604198)) (node (lf 121506572230805) (lf 1466419) (lf 14698602707) (lf 1648378493627318318))) (node (node (node (lf 22541666164741) (lf 141304358887647) (lf 22541666164741) (lf 22541666164741)) (lf 6644097059) (lf 33538661785629) (lf 53332555816989)) (node (node (lf 1812111379) (lf 3277117) (lf 1812111379) (lf 1812111379)) (lf 95668787273890) (lf 17248559265) (lf 123709890961569)) (node (node (lf 117658348617879) (lf 105564391079976) (lf 117658348617879) (lf 117658348617879)) (lf 8707709976289488437388) (lf 1925325) (lf 7047274537)) (node (lf 6375612447) (lf 1482805) (lf 121510330785989) (lf 17248936145))) (node (node (node (lf 110511187435657) (lf 3227907) (lf 110511187435657) (lf 110511187435657)) (lf 29140078370853) (lf 1564735) (lf 1008927827197329564)) (node (node (lf 29138736029715) (lf 3260747) (lf 29138736029715) (lf 29138736029715)) (lf 11342749833) (lf 125907571875973) (lf 13060772241828668530722)) (node (node (lf 14563942553) (lf 1474612) (lf 14563942553) (lf 14563942553)) (lf 12819226795) (lf 14832738501) (lf 1049465172316979368)) (node (lf 14966579351) (lf 4228276247) (lf 51682885648454) (lf 811091))) (node (node (node (lf 112710479093893) (lf 3260687) (lf 112710479093893) (lf 112710479093893)) (lf 99517413499043) (lf 8523341855) (lf 12913288357382577635358)) (node (node (lf 83418980732527781374738436) (lf 3162463) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 129205167055019) (lf 15436677319) (lf 134705812644005)) (node (node (lf 120409073868947) (lf 125357748158536) (lf 120409073868947) (lf 120409073868947)) (lf 97318524526761) (lf 15101206729) (lf 59930565189677)) (node (lf 35736342700049) (lf 34638710399019) (lf 123709622509721) (lf 1859795))))) (node (node (node (node (node (lf 286739) (lf 16443547829) (lf 286739) (lf 286739)) (lf 87046200935750735069642768) (lf 4501284810151336230938) (lf 123709622395033)) (node (node (lf 385041) (lf 3227925) (lf 385041) (lf 385041)) (lf 125905692598437) (lf 140200686117039) (lf 123710025162911)) (node (node (lf 117108525670547) (lf 3342687) (lf 117108525670547) (lf 117108525670547)) (lf 1417261) (lf 44535120453641) (lf 8707908163813707907236)) (node (node (lf 18143888187405) (lf 1736788) (lf 18143888187405) (lf 18143888187405)) (lf 12953460911) (lf 1728595) (lf 15906726061))) (node (node (node (lf 10000343173) (lf 1144052309766652090) (lf 10000343173) (lf 10000343173)) (lf 123708011454617) (lf 9224227823600260169882) (lf 14832853203)) (node (node (lf 2951695242168969035784) (lf 3195179) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3154452519) (lf 35738289143840) (lf 436900847076114464)) (node (node (lf 47830433718291) (lf 102264782405656) (lf 47830433718291) (lf 47830433718291)) (lf 97318390292645) (lf 8560262142083443769540) (lf 9076870068535266394310)) (node (lf 121508719763613) (lf 483379) (lf 51132995625029) (lf 17114718439))) (node (node (node (lf 40134926016521) (lf 9445881521099197104318) (lf 40134926016521) (lf 40134926016521)) (lf 11476983971) (lf 106115557187765) (lf 51132995575837)) (node (node (lf 5570256915) (lf 3350935) (lf 5570256915) (lf 5570256915)) (lf 22542605918217) (lf 55531042054213) (lf 9445746397716005191840)) (node (node (lf 18143619768329) (lf 126455112319016) (lf 18143619768329) (lf 18143619768329)) (lf 7449485359) (lf 6241787981) (lf 7047028777)) (node (lf 6375596055) (lf 29140413874196) (lf 121510330671253) (lf 17248886961))) (node (node (node (lf 900812294115631236) (lf 3326211) (lf 900812294115631236) (lf 900812294115631236)) (lf 55528088969221) (lf 4362592303) (lf 53332690034775)) (node (node (lf 15944596496389) (lf 3244369) (lf 15944596496389) (lf 15944596496389)) (lf 32438613270563) (lf 1026937276964864197) (lf 15504007331)) (node (node (lf 10404368998033204142098) (lf 123157785346106) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8781505959783715651750) (lf 15906480269) (lf 8255299691)) (node (lf 35736342749213) (lf 3355754518) (lf 122610110881991) (lf 2056437)))) (node (node (node (node (lf 1335443) (lf 16577781975) (lf 1335443) (lf 1335443)) (lf 123705863954589) (lf 105016045559987) (lf 1008925627905540248)) (node (node (lf 1433745) (lf 3277079) (lf 1433745) (lf 1433745)) (lf 99517413499013) (lf 864796144299262110) (lf 140202699579551)) (node (node (lf 117108525703317) (lf 3162479) (lf 117108525703317) (lf 117108525703317)) (lf 59927477723179) (lf 360328107062231048) (lf 1892455)) (node (node (lf 51131384569877) (lf 1884262) (lf 51131384569877) (lf 51131384569877)) (lf 106114751766673) (lf 6107619411) (lf 15906480301))) (node (node (node (lf 11074117765) (lf 69826438225983) (lf 11074117765) (lf 11074117765)) (lf 8265006124671624773776) (lf 35738222026781) (lf 16846151899)) (node (node (lf 14026940553) (lf 3211569) (lf 14026940553) (lf 14026940553)) (lf 6912532515) (lf 12953575613) (lf 123710025212121)) (node (node (lf 5838659603) (lf 1245208) (lf 5838659603) (lf 5838659603)) (lf 130303739125901) (lf 8560262142083443769480) (lf 9076870068535266164902)) (node (lf 8117414157133615939724) (lf 3959840787) (lf 50583239802948) (lf 1144045712696983726))) (node (node (node (lf 9740205152083120300036) (lf 17249067201) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1351717) (lf 103916399665309) (lf 123709890977949)) (node (node (lf 10403111059) (lf 3227975) (lf 10403111059) (lf 10403111059)) (lf 216195324652584968) (lf 55531042021381) (lf 1859683)) (node (node (lf 17593863946248) (lf 109962706092076) (lf 17593863946248) (lf 17593863946248)) (lf 7449468967) (lf 7315628109) (lf 15638257865)) (node (lf 10805829783) (lf 12148170901) (lf 9002984002601856041108) (lf 1071986469257216176))) (node (node (node (lf 9887797112474236461060) (lf 3227913) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 55528894275589) (lf 69823350956063) (lf 69825498701855)) (node (node (lf 46730922074117) (lf 3277139) (lf 46730922074117) (lf 46730922074117)) (lf 96218878664867) (lf 1630279) (lf 55531981545509)) (node (node (lf 102815008792731) (lf 109964048269376) (lf 102815008792731) (lf 102815008792731)) (lf 35737416622121) (lf 53331750395921) (lf 15906726115)) (node (lf 53330676293663) (lf 12148088985) (lf 9076770979996205891734) (lf 2056439)))) (node (node (node (node (lf 2483101701) (lf 8523833403) (lf 2483101701) (lf 2483101701)) (lf 88521223381137) (lf 105015911211163) (lf 6241869907)) (node (node (lf 2214731789) (lf 3326235) (lf 2214731789) (lf 2214731789)) (lf 6641602578041397330052) (lf 1144019321196232862) (lf 1144037465621446814)) (node (node (lf 99516339626117) (lf 3285391) (lf 99516339626117) (lf 99516339626117)) (lf 33538393350157) (lf 114912455614661) (lf 61029808136231)) (node (lf 88521223397517) (lf 12953460905) (lf 14430150867) (lf 69826438324327))) (node (node (node (lf 13221798021) (lf 69826371108926) (lf 13221798021) (lf 13221798021)) (lf 2885984291) (lf 35738221977645) (lf 9224371956933029675162)) (node (node (lf 7674638256168252833928) (lf 3178813) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 127004935774371) (lf 12953559217) (lf 123710025179345)) (node (node (lf 118207768879251) (lf 1277980) (lf 118207768879251) (lf 118207768879251)) (lf 8707655931444491223180) (lf 876635) (lf 57731273498697)) (node (lf 2214846491) (lf 12550824099) (lf 50583239688212) (lf 16040960177))) (node (node (node (lf 92919001325701) (lf 3162371) (lf 92919001325701) (lf 92919001325701)) (lf 29140078338083) (lf 106115557073053) (lf 123709890863261)) (node (node (lf 7748434236364146507923) (lf 3162443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 468400752277356552) (lf 125907840344261) (lf 7181492323)) (node (node (lf 14563877015) (lf 102266661453876) (lf 14563877015) (lf 14563877015)) (lf 12819243183) (lf 14832771277) (lf 15638241449)) (node (lf 12819095707) (lf 16443154581) (lf 52232641470487) (lf 1007715))) (node (node (node (lf 112710479126669) (lf 3162383) (lf 112710479126669) (lf 112710479126669)) (lf 95119098552483) (lf 69823216705583) (lf 69825364418591)) (node (node (lf 46732801187861) (lf 3244381) (lf 46732801187861) (lf 46732801187861)) (lf 129204227498147) (lf 179227241136199) (lf 486444291670442020)) (node (node (lf 120409073885339) (lf 126456722931776) (lf 120409073885339) (lf 120409073885339)) (lf 35737416572945) (lf 14027432137) (lf 15772442795)) (node (lf 35736342732817) (lf 12080971928) (lf 119311441764553) (lf 2056419)))) (node (node (node (node (lf 4630683653) (lf 17114816731) (lf 4630683653) (lf 4630683653)) (lf 123705863938193) (lf 9224227824150620029098) (lf 8255168603)) (node (node (lf 5435957257) (lf 3195173) (lf 5435957257) (lf 5435957257)) (lf 8412526040113757855876) (lf 35738356162593) (lf 53332690051105)) (node (node (lf 7822122132367603810436) (lf 3187075) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 2213825486369090469900) (lf 128107668906183) (lf 495453140528185382)) (node (lf 121506572230797) (lf 434227) (lf 14430134419) (lf 1648386740300103726))) (node (node (node (lf 40133852209157) (lf 140203773386943) (lf 40133852209157) (lf 40133852209157)) (lf 3422904355) (lf 11658630518499585720348) (lf 51133398294557)) (node (node (lf 5570207763) (lf 3326269) (lf 5570207763) (lf 5570207763)) (lf 126455515512999) (lf 9445602264933595480224) (lf 141302345474257)) (node (node (lf 117658348609682) (lf 109962437656616) (lf 117658348609682) (lf 117658348609682)) (lf 1433647) (lf 1925339) (lf 57731273269289)) (node (lf 2080595991) (lf 33538661834789) (lf 121510330785941) (lf 16040730801))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (lf 24741763391493) (lf 4362592315) (lf 1008927827197264028)) (node (node (lf 46730922074131) (lf 3293515) (lf 46730922074131) (lf 46730922074131)) (lf 15637749925) (lf 125908377247941) (lf 15504023779)) (node (node (lf 14563877001) (lf 105565599039546) (lf 14563877001) (lf 14563877001)) (lf 16040452267) (lf 15906480325) (lf 1925227)) (node (lf 14966841503) (lf 3422871575) (lf 51682885648406) (lf 811059))) (node (node (node (lf 112711552966797) (lf 3293455) (lf 112711552966797) (lf 112711552966797)) (lf 125905692565667) (lf 96114251527134608856825886) (lf 123710025195735)) (node (node (lf 86321931657363) (lf 3211615) (lf 86321931657363) (lf 86321931657363)) (lf 129205167022243) (lf 15436792007) (lf 128108474179749)) (node (node (lf 981871590655615122) (lf 126457259802696) (lf 981871590655615122) (lf 981871590655615122)) (lf 106114751783085) (lf 123709085524113) (lf 59930162339885)) (node (lf 53328528744465) (lf 67624059232299) (lf 119311441666201) (lf 1859763))))) (node (node (node (node (node (lf 141839281831940) (lf 16443416757) (lf 141839281831940) (lf 141839281831940)) (lf 87046201075363972919820304) (lf 4501284810151336165402) (lf 1008925627905638600)) (node (node (lf 385055) (lf 3326229) (lf 385055) (lf 385055)) (lf 99517145063557) (lf 140200686117023) (lf 140202833862815)) (node (node (lf 117110136283283) (lf 3342691) (lf 117110136283283) (lf 117110136283283)) (lf 26941055131685) (lf 44535120437257) (lf 9003056068993060733092)) (node (node (lf 33537319477269) (lf 1753174) (lf 33537319477269) (lf 33537319477269)) (lf 106114751766697) (lf 5839167571) (lf 130307900350637))) (node (node (node (lf 11074084997) (lf 2089087) (lf 11074084997) (lf 11074084997)) (lf 123708011454609) (lf 1548349) (lf 16846135515)) (node (node (lf 10805715085) (lf 3244331) (lf 10805715085) (lf 10805715085)) (lf 56628003282983) (lf 292768064666468384) (lf 53332622934048)) (node (node (lf 2080579607) (lf 116558433779736) (lf 2080579607) (lf 2080579607)) (lf 103915460059301) (lf 7969930299079227113608) (lf 9076870068535266394278)) (node (lf 6936696433977169445004) (lf 417827) (lf 51132995624981) (lf 16040911023))) (node (node (node (lf 40134926082057) (lf 9445881518900173848766) (lf 40134926082057) (lf 40134926082057)) (lf 12013854883) (lf 106115557187757) (lf 12839366271999406604316)) (node (node (lf 3025491222364862709779) (lf 3178821) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 26940786663433) (lf 46734143692805) (lf 9445746397716005126304)) (node (node (lf 18143619751945) (lf 1376296) (lf 18143619751945) (lf 18143619751945)) (lf 3154468903) (lf 7315529805) (lf 15638257893)) (node (lf 6375858207) (lf 32988905898004) (lf 9003002018649834406084) (lf 15638077617))) (node (node (node (lf 1155085) (lf 3350935) (lf 1155085) (lf 1155085)) (lf 29140078338053) (lf 4362592287) (lf 69825498701915)) (node (node (lf 29139004497941) (lf 3260753) (lf 29139004497941) (lf 29139004497941)) (lf 58827831877675) (lf 954875284611965060) (lf 15772442787)) (node (node (lf 10404369013426501156891) (lf 125356808634426) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1450033) (lf 8707854109071898083468) (lf 7449960491)) (node (lf 53328528793629) (lf 4161060886) (lf 9076798002144061571270) (lf 2007267)))) (node (node (node (node (lf 10872832132) (lf 2056315) (lf 10872832132) (lf 10872832132)) (lf 106113677910169) (lf 103916399648939) (lf 1008925627771322520)) (node (node (lf 1433759) (lf 3195163) (lf 1433759) (lf 1433759)) (lf 125906229502117) (lf 1144019871287689390) (lf 1144037465621479638)) (node (node (lf 99516071190661) (lf 3211631) (lf 99516071190661) (lf 99516071190661)) (lf 33538393350181) (lf 468414498119122952) (lf 61029942616135)) (node (node (lf 2213753419977885646860) (lf 2080894) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 12953460909) (lf 5839151123) (lf 130307497500845))) (node (node (node (lf 13221601413) (lf 69827176546398) (lf 13221601413) (lf 13221601413)) (lf 8265006124671624741008) (lf 33539064504365) (lf 14967070875)) (node (node (lf 11879587985) (lf 3244337) (lf 11879587985) (lf 11879587985)) (lf 6912598055) (lf 12953575601) (lf 123710025212113)) (node (node (lf 5838725143) (lf 98966515908636) (lf 5838725143) (lf 5838725143)) (lf 130303739076749) (lf 8560262142083443753096) (lf 9076870067985174806694)) (node (lf 8117414155484147122316) (lf 12550840499) (lf 50583239802900) (lf 16040960233))) (node (node (node (lf 84122371432581) (lf 141304358772929) (lf 84122371432581) (lf 84122371432581)) (lf 24741763391523) (lf 103916399599773) (lf 121510733455517)) (node (node (lf 12013723795) (lf 3260743) (lf 12013723795) (lf 12013723795)) (lf 468400752277372964) (lf 11953868503918762827780) (lf 6913040483)) (node (node (lf 17593863929864) (lf 116559775957036) (lf 17593863929864) (lf 17593863929864)) (lf 7449600047) (lf 6241755149) (lf 15638257833)) (node (lf 12819112095) (lf 16443220149) (lf 9003002017000365523092) (lf 1153052362329948336))) (node (node (node (lf 86321394720901) (lf 3326217) (lf 86321394720901) (lf 86321394720901)) (lf 88253503491431971867082756) (lf 4228341807) (lf 69825364451415)) (node (node (lf 46732801155093) (lf 3342675) (lf 46732801155093) (lf 46732801155093)) (lf 102816082665643) (lf 56630687899719) (lf 486445941139456068)) (node (node (lf 120407194837147) (lf 116561118134336) (lf 120407194837147) (lf 120407194837147)) (lf 35737416605737) (lf 53331750363153) (lf 16846266603)) (node (lf 18143888220177) (lf 12953395353) (lf 9076798002144061472918) (lf 2023651)))) (node (node (node (node (lf 4630585349) (lf 8255266875) (lf 4630585349) (lf 4630585349)) (lf 106113677893785) (lf 138001528610971) (lf 8255152219)) (node (node (lf 5435957261) (lf 3178785) (lf 5435957261) (lf 5435957261)) (lf 8412526040113757855906) (lf 1581121) (lf 1144036915530088606)) (node (node (lf 117108525670533) (lf 3309935) (lf 117108525670533) (lf 117108525670533)) (lf 59927477755949) (lf 119310502125765) (lf 495453140528414790)) (node (lf 121506840682651) (lf 11879653521) (lf 14698586323) (lf 69826438324271))) (node (node (node (lf 7231862348606289805445) (lf 572024230268092478) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2886000675) (lf 35738221977629) (lf 1810525)) (node (node (lf 1204243) (lf 3195197) (lf 1204243) (lf 1204243)) (lf 127005338443943) (lf 12953559201) (lf 123709890961617)) (node (node (lf 118208171548823) (lf 98967321215016) (lf 118208171548823) (lf 118208171548823)) (lf 8707709976289488486540) (lf 181426532859980) (lf 57731273498665)) (node (lf 2214846487) (lf 12550824083) (lf 121510599237843) (lf 17248936169))) (node (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (lf 55528357404707) (lf 103915996946589) (lf 121510330736797)) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (lf 11342766245) (lf 125908377215173) (lf 6913024035)) (node (node (lf 14563877013) (lf 105565196386356) (lf 14563877013) (lf 14563877013)) (lf 16040468655) (lf 15906513101) (lf 128108474212521)) (node (lf 14966579355) (lf 9002857884217955877012) (lf 47834326425623) (lf 1007699))) (node (node (node (lf 112711552868493) (lf 3211535) (lf 112711552868493) (lf 112711552868493)) (lf 99517145063587) (lf 69823216705567) (lf 12913153249393756520478)) (node (node (lf 46732801122309) (lf 3277149) (lf 46732801122309) (lf 46732801122309)) (lf 129205167038635) (lf 127008023060679) (lf 486445941139210276)) (node (node (lf 102815008776339) (lf 1572928) (lf 102815008776339) (lf 102815008776339)) (lf 11215841098488869093392) (lf 15101206733) (lf 9224444023324234498218)) (node (lf 53328528777233) (lf 12886278296) (lf 119311441764505) (lf 2056403)))) (node (node (node (node (lf 4630814725) (lf 17114816699) (lf 4630814725) (lf 4630814725)) (lf 123708011454621) (lf 9224227824150620029082) (lf 6376087579)) (node (node (lf 3288604689) (lf 3309861) (lf 3288604689) (lf 3288604689)) (lf 1368103) (lf 35738221944865) (lf 53332689952801)) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3984766962290204688420) (lf 114912455598217) (lf 135805324288167)) (node (lf 121508719730843) (lf 3959857203) (lf 14698569875) (lf 16040943847))) (node (node (node (lf 40134925950981) (lf 9445881521099734106334) (lf 40134925950981) (lf 40134925950981)) (lf 3615787041520735256611) (lf 11658630518499585654812) (lf 53332555767885)) (node (node (lf 1812127763) (lf 3211583) (lf 1812127763) (lf 1812127763)) (lf 126455515504802) (lf 1613893) (lf 123709890896033)) (node (node (lf 1253401) (lf 116559507521576) (lf 1253401) (lf 1253401)) (lf 3288719403) (lf 15705260236) (lf 7047258185)) (node (lf 4228112411) (lf 33538661720085) (lf 121510599237829) (lf 15906709713))) (node (node (node (lf 110512261243017) (lf 3260675) (lf 110512261243017) (lf 110512261243017)) (lf 55528357437477) (lf 35738356244527) (lf 995415378645057692)) (node (node (lf 29139004465171) (lf 3342667) (lf 29139004465171) (lf 29139004465171)) (lf 15637749897) (lf 117111747289221) (lf 15772459235)) (node (node (lf 7969714099905612644488) (lf 109963645616186) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819226791) (lf 13758931085) (lf 7449976939)) (node (lf 8191210140627843104918) (lf 4228177943) (lf 47834259308566) (lf 679987))) (node (node (node (lf 918820095555379332) (lf 3326223) (lf 918820095555379332) (lf 918820095555379332)) (lf 125906229436579) (lf 106115691405487) (lf 140202833862875)) (node (node (lf 99516071190675) (lf 3244383) (lf 99516071190675) (lf 99516071190675)) (lf 837765199746654370) (lf 1646665) (lf 130307497435301)) (node (node (lf 981886983952621714) (lf 1638472) (lf 981886983952621714) (lf 981886983952621714)) (lf 11879702701) (lf 14027399313) (lf 1639370194860933196)) (node (lf 53330676293657) (lf 67624059232283) (lf 123709622493385) (lf 1728691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf8a4c8c4d70b8d 0x119c4c9c5dd0fbe 0x177a4cac12f0cd6 0x1f741f049978256) (w 0x266e15487191333 0x259c4b084c50b59 0xa1c007499d92be 0x834048499f84ee)) (q (w 0x247445549a1843a 0x268e044837710ea 0x2696003886710c9 0x269e2c083970fa1) (w 0x23624d4c3670945 0x1c29b885b1236 0x12324d6c4cb1357 0xf0a4d7c08b011a))) (q (q (w 0x217442d49b1873a 0x21da42ec00710b7 0x1c0448859123e 0x2400682989367) (w 0x26de12f86f0936b 0x167c40049b98d9e 0x26f60fc84a49377 0x12924dfc5810d8d)) (q (w 0x90c18149c183fe 0xf0a4e1c33b066e 0x98c1e049c5873e 0x27263c58702938f) (w 0x272e3c5828f0e05 0xafa4e6c2a907c1 0x9a41e049cf848a 0x274e12d83c093a3)))) (q (q (q (w 0x219e044886710fd 0x1cc19d487f91a6 0x275e05682e093ab 0x276638c87dd07c9) (w 0x21a24edc11907ad 0x2240268875123a 0x277e01c814c93bb 0x172a4bec73b12f9)) (q (w 0x179a4f0c1010b32 0x193429f49e38b2a 0x2ac3e949e58caa 0x279e3c583910676) (w 0x17aa4f4c2a90e31 0x1b7439349eb8b2a 0x27be331882e93db 0x4e24f8c1f10955))) (q (q (w 0x3a4f9c1d3019a 0x1c9a4fac3b30762 0x1a9a4fbc6dd0e96 0x17b24fcc64103f2) (w 0x16e438349fb8b2a 0x14f432e45b98ff6 0x27fe48f88d693fb 0x2806044853710ee)) (q (w 0x5f2501c4731065 0xe543e84a0583ae 0x28264038984940f 0x352505c3950f95) (w 0x4040074a0d8b32 0x1b3c39986f2941f 0x229648f88a49423 0x19042da4a139112))))) (q (q (q (q (w 0xa143ab82e0942b 0xe2c1ca894a942f 0x28663f480d49297 0x17aa447c91f111d) (w 0x161c2d84a1b9016 0x1b8450785cc943b 0x172a507c8030ff6 0x10cc4b54a1f8b2e)) (q (w 0xe061c080908867 0x28861aa81cf0121 0xf82511c4810121 0xe741e24a25873a) (w 0x28a615982e0944f 0x28ae40184d70e0d 0x17b2516c7ed083d 0x233a517c4f7101a))) (q (q (w 0x9ec1eb48cf922a 0x28ce36e87009463 0x254a51ac35b0121 0xbcc1994a37886a) (w 0x121424380909473 0x28f63fd85ca9477 0xc74191876105d5 0x1d8636686f28647)) (q (w 0x28d251fc37b0121 0x28d620f8423039e 0x19a44194a418396 0x288e23f8a229487) (w 0x57a522c81f131d 0x291420f4a478432 0x108a524c45b08d2 0x202c4214a4b85e6)))) (q (q (q (w 0x122c0484a4d8d06 0x5b40ef4a4f8912 0x294e225841e94a3 0x14da52ac28907ad) (w 0x1b843814a5791ae 0x296e27b85f094b3 0x173a52ec4d70e01 0x18145234a5f8c6e)) (q (w 0x298623983e2948f 0x100a531c7d91065 0x1f7c2d84a65902a 0x2742854a678786) (w 0x161c2ee4a698a1e 0x75c317869294d7 0x1d7c3b186ee94db 0x26c04c84a894df))) (q (q (w 0x28bc3fd872a94e3 0x1b3c3784a7389ee 0xe7c21483c094eb 0x215c46a853694ef) (w 0xe641c2809090af 0x29e608885cc91ab 0x1e0c53dc6df0e01 0xe0e1c1809094fb)) (q (w 0xf0253fc2790e05 0x166c2f34a81849a 0x1b8c3924a838cfa 0x138c3834a858f3e) (w 0x1c1a543c8030516 0x2a2636e84d70e92 0x2202545c4dd0b8d 0x1c07d8855123a)))))) (q (q (q (q (q (w 0x21ec48a88c281f7 0x32c314817c9103 0xa5c005829c9187 0xa7607783c6852f) (w 0x2a36154873d05a1 0x1cdc547c2a9059d 0x13dc3a4872a9523 0x29fa549c6dd101a)) (q (w 0x274a53fc6dd0e96 0x1bc254ac42f073e 0x136c3834a978faa 0x2a6e023814a9533) (w 0xc0a54ec1d302fd 0x171a54fc359048a 0x1fdc3f284d30bea 0x2a8e03e833a9543))) (q (q (w 0x218629b886111b5 0xb5246dc42b0945 0x1d643e94aa584ba 0x2aa607785b0954f) (w 0x1c0a555c74b0e05 0x2ab63fa87e50eae 0x7cc557c047029d 0x2ace26285b49563)) (q (w 0x16c255ac6630d49 0x2aca55bc6f30fb6 0x2aee07a8ab98c82 0x52254ec0cd1539) (w 0xa7c1674abd83fe 0x2b0636786ee957f 0x1292561c5870b59 0x236429b4ac583e2)))) (q (q (q (w 0x2b1e2168ac491b3 0x1c0a564c0e91561 0xa3c1eb4acb8e8e 0x2b3e2c385ae959b) (w 0x352568c1f90955 0x75c0bf4ad3826a 0x2b5e25f850e95ab 0xdbc2554ad98b9e)) (q (w 0x2b76367871695b7 0x1aaa43bc8770111 0xdf40484adf83e6 0x13bc38d4ae1871a) (w 0x2b9609583e295c7 0x16ba573c2a30e35 0x2bae1e28ae98fbe 0x289a576c4c51581))) (q (q (w 0x48c4d94aef84c6 0x1f5c2d74af1824e 0x1b5436b89aa95e7 0x2bde26285b095eb) (w 0x4840a44af98b0e 0x17243f485d095f7 0x1746077814e8b93 0xf5a57ec7fb0e5d)) (q (w 0x2bfe40385cd0ffe 0x1442580c0d7029d 0x17d42e54b038ade 0xe741f24b058b2a) (w 0xe7c21483c2960f 0xebc22583d69613 0x2c363b587d09617 0x14da587c0e70785))))) (q (q (q (q (w 0x2ba41e148df91be 0x1c92588c0f515d3 0x21b2589c8090f4a 0x48c0a5486d9236) (w 0x1f9c3a48724962b 0x4ac0a54b178fc6 0x2c6e22d83e09633 0x176a464c91b1191)) (q (w 0x21540034b1d8fb6 0x8540d84b1f923a 0x19942ed4b2180e6 0x1e9c3934b238b1a) (w 0x2c963f187e7056e 0xcc2593c2f30495 0xc02594c27505e6 0x198c2f54b2b8ee6))) (q (q (w 0x4842f54b2d8242 0x198429c865a965f 0x19863a389ec8cb7 0x19624f6c7530e01) (w 0x161c2ef4b318a7a 0x1c2c3f387049667 0x2cd63eb85ac8e17 0x211642387ed1089)) (q (w 0x211e2c384ef0bbd 0x2b3a1c0c3930701 0xe741e04b3781ea 0x24f259dc25b1673) (w 0x1ce44a2497d92fa 0x14924bec97d0e8a 0x1e4c4f74b3d897e 0x156c2aa852493df)))) (q (q (q (w 0x189431185e6967f 0x2d0e3c988309683 0x89432d4b4588b6 0x1dac29f4b47842e) (w 0x1f443e98b498ac2 0xa1436e87049697 0x2c6e14f8b1a8e0b 0x1bca5a6c1350bd5)) (q (w 0x10722d4c7db0b52 0xe42964b4f88b6 0x2d4e1ce89c696a3 0x197a5aac0f51361) (w 0x78425e465f8302 0x27964f2893096af 0x111c5acc4830979 0x2d7622d84bc96b7))) (q (q (w 0x69a5afc78d0f9d 0x18a420f4b6180e6 0xe744e64b638c4e 0x2d9e2b0865896cb) (w 0x106e21087f90835 0x21ea210c5d90e35 0x2204044487b922a 0xe40af488188fa)) (q (w 0x17ba5b5c12116d3 0x22725b6c80d09ee 0x1fc42f7489d923e 0xa1438545e98bd2) (w 0x20344fb45ef8f16 0x21d448e889696df 0x80e0448203112f 0x176a458c9151161))))))) (q (q (q (q (q (q (w 0x2225b8c6a30a02 0x20343304897912e 0xed459588408cc3 0x5b420d841f0fe6) (w 0x11241c2884d11aa 0x16b25b9c81f0906 0x19bc5004b758b52 0x5f420f4b778cea)) (q (w 0x91e123880096f3 0x2d662248b7316b1 0x2baa5b9c78b0e15 0x15843e74b7b81de) (w 0xbdc20e4b7d8aaa 0x2e062278b7f9042 0x2e0e2b08563066d 0x2e16302857b0d85))) (q (q (w 0x1e6c46b891f121d 0x23c24748d78a6e 0x198c419448f8922 0x1c42d88908923) (w 0x12fc2d6485b82ca 0x2e26410841c970f 0x241a5c5c2f30839 0x1c36d8865118a)) (q (w 0xe441bf80908db7 0x1b1c3de884490cb 0xe2404847bd8d0e 0x15ec2fc86c0920f) (w 0x1f741e24b8d8d06 0x215448e889a971f 0x1bc2138c00704e2 0x1b8412548558fba)))) (q (q (q (w 0x2e4e07783c29723 0x1bda057c0af1441 0x198c4244a21898a 0xbd617a8332972b) (w 0x143a5cbc2a905a1 0x21640034b99898a 0x2e6e095896290b3 0x27fe29b89ff11f9)) (q (w 0x2e763f787e30e11 0x2d6a5cfc12b07c9 0x21ec0444b5b909a 0x2e8609585dc90f7) (w 0x13dc3924ba38b0e 0x1a0c3624ba5901a 0x1b3c38c4ba7909e 0x230e0cd88c29753))) (q (q (w 0x273a595c35d1655 0x200c54449cf86b2 0x2c963a78b249513 0x29824e5c8051395) (w 0x1ccc53a4a61874a 0x1c163a5870494eb 0x29ca5adc38f16b5 0x1cdc4dc4a73901a)) (q (w 0x2d665ad8b589373 0x1a42fc85f000d 0x21e4044400790c6 0x21d643a808890c7) (w 0x14da044c87d0111 0x23b42c9453791ba 0x21f6477859290f3 0x23ea2c9c8eb0b25))))) (q (q (q (q (w 0x247448648dd923a 0x21d648e887491d7 0x220a439c91f10e5 0x247c45b4883923e) (w 0x23b648f88f2916f 0x295a42cc91f10b1 0x246c46648ef923e 0x221648d8884919b)) (q (w 0x164a445c91b1115 0x245447345939236 0x23ce48a891291cf 0x234242fc91510bd) (w 0x240c00348d19206 0x2264818088800f 0x21ba29bc9030a6d 0x2314443486f918a))) (q (q (w 0x22564628894910f 0x2d6245ec8c51179 0x1e1429f48c5909a 0x240e1da800e91f7) (w 0x1cb2486c17b001d 0xf8a394c7290fde 0x1ffc2e7472d873a 0x1fdc2e649138fd6)) (q (w 0xed421149158fca 0x2440b6841a9237 0x5dc06a491d9446 0x4ce1db85990266) (w 0x1c2248fc3b71419 0x1b4c3f04a0d9006 0x237c4308879134a 0x28b252bc6670cd2)))) (q (q (q (w 0xe3448e4a2d8fe6 0x2d21bec44706fa 0x243420f4b5980a2 0xe8c42e4b5b9046) (w 0x200c4c84bab8742 0x16c2bf80b49323 0x240e1db8902975b 0x2ebe40186df1001)) (q (w 0x17a42f5880d09f5 0x5ec33e86349763 0x208c31a4bb39046 0x2ede3f2841e976b) (w 0x2dfe1db8b7f0a7d 0x2ee61798b890a7d 0x28f251fc389147d 0x219c4824a3d8fce))) (q (q (w 0x275622789d49777 0x2ef62c0884b0d95 0x2efe3f287f70b95 0x2f0622780730661) (w 0x3360e980cd0279 0xe945e1c2a507c1 0x2f1e12f82d4978b 0x1c1c381855d09cd)) (q (w 0x21fe43f84f49793 0x2f2e150824f05a1 0x2bc4152836905a5 0x2f3e26385b4979b) (w 0x2f125e8c2a115e1 0x198c4214bc588de 0x2f425e9cba308b6 0x9740104bd1854a)))))) (q (q (q (q (q (w 0x3cc03484c7007e 0x1a65e883e08043 0x53c0a4803b0082 0x1a45304bd581d2) (w 0x236a5ebc473074a 0x1fec2f348db86de 0x2f6e27b872517b3 0x1d9c00388a905d1)) (q (w 0x2e663a18b9897bb 0x2f7e04489170f35 0x20c420583490ece 0x22544824be1902a) (w 0x2f8e30f81650cee 0x21da5f2c8170805 0x7f42218be7916e 0x5925f4c1f303d6))) (q (q (w 0x162c2d74beb8c3e 0x2f560f98bd497db 0x31e2c58123018d 0x2bc25f7c03b05a1) (w 0x2fc60a781490082 0x2fce02081fd029d 0x2fd6333866d1401 0x2f5a5fbc0e91269)) (q (w 0xe945f983c504c2 0x2fee2628ab697f3 0x1b3c38d4bfd8e86 0x3006154873717ff) (w 0x300e43188cd09e5 0x30162b7856b17e9 0x301e31c863f11bd 0x1bca604c4c50de5)))) (q (q (q (w 0xa4c54c4c0b897e 0x303e40a8a42981b 0x3a4608c6410b5d 0x30564d288e89827) (w 0x215c4704c178ae6 0x1cdc3784c198ae2 0x11b44314c1b8d9e 0x96c1e34c1d88d6)) (q (w 0x30862c38c12983f 0x53a611c463158d 0xa7c3934c258072 0x309e37882cf0d9a) (w 0x20ca4f6c4d513d9 0x18e42d7447788ee 0x2c08f4c298b12 0x30ae370800e823f))) (q (q (w 0x20ca616c2c30de5 0x1e4c3934c2f88c6 0x1f8437685b09863 0x94c13288590b16) (w 0x16c426688589867 0x1b4c2d487e0986b 0x19b423b4c3784a6 0xeac61b4c39902a)) (q (w 0x81e44b8206986f 0x30ee0dc81bb1065 0x16bc2d8854909a1 0x21dc46388590b16) (w 0x71423b4c3d90ea 0x199c3104477902a 0x2c2261fc5890c72 0x184c2d74c4181de))))) (q (q (q (q (w 0x7140a44c438b12 0x7ec2544c4583d2 0x11dc0a44c4786ea 0x19da23bc8151876) (w 0x117c2514c4991fa 0x11842524c4b86da 0x19da626c1e908c3 0x2b944198c4f9886)) (q (w 0x1882628c81508e6 0x16240b1863d1886 0x18860c585ae82c7 0x314e23989cd17c1) (w 0x1f8426586d111dd 0x142c58c3d0b62 0x23f4628400590ee 0x228642c88a098ab))) (q (q (w 0x315e0a7803b17ad 0x31662318c4703fe 0x28742d785490c8d 0x23c448086770b0e) (w 0x19de621887510f6 0x23c643088f70c8d 0x316e2d785490b61 0x317601d801f05a9)) (q (w 0x1f8409283ab10b9 0x134435486d10cf6 0x16c462d88ef0ae2 0x11740344c5f9852) (w 0x205c47740698fbe 0x24040348c5b18be 0x21ec43188c711c2 0x7fc614887510ee)))) (q (q (q (w 0x2694172844280d3 0x150c2da4c5f917a 0x1b5c38d4c618a8a 0x319631c86a698c7) (w 0x20c2633c04705a1 0x118c46d4c69868a 0xb540a384a898d7 0xb3c00a82d298db)) (q (w 0x23c662d88f098df 0x26f2638cc430b5e 0x9341674c73885a 0x31de0fd814e98eb) (w 0x4540074c798082 0x31f612986f098f7 0xe9c1f2814305a5 0x11e443b4c7f8542))) (q (q (w 0x7fc2554c8188f6 0x32161cf8b929907 0x53a643c57b0d8d 0x1b1a644c04103de) (w 0xdc416a4c8b8aee 0x323e57883e2991b 0x25da648c47107c5 0xec0344c93909a)) (q (w 0x2abc0a7845f00d3 0x7fc62c8abd0952 0x11cc418445f97e6 0x206426588de992b) (w 0x94c61b86f3102e 0x219c431885d0da6 0x326624b83f6992f 0x52264dc34d05a5)))))))) (q (q (q (q (q (q (q (w 0x2fcc5eb4c9d83e6 0x16d434e8a02993f 0x327c01d8c5d029e 0x25dc426898f102a) (w 0x21441fb445f88be 0x24b422f8ca19312 0x1d9c2b688d888bf 0x217402081fd014a)) (q (w 0x31fc5eb88310816 0x205461f8473074a 0x32644bb884d131e 0x6ac0b080ed01ba) (w 0x3a449a81b100ce 0x117c65080d7125a 0x2abc034814e80cf 0x7fc55e836d18b2))) (q (q (w 0x19dc419406997e6 0x2054611846308bf 0x25dc4c78c7906da 0x308e4c488511096) (w 0x59261fc36f12a5 0x2f545eb8c530002 0xd1443d8893074a 0x263c40a84731062)) (q (w 0x2fcc0348977109a 0x325a5eacc231852 0xba262cc37506da 0xdc422184070ece) (w 0xd1445388b910c6 0x11cc61b883110ba 0x25dc426898f102a 0x110e0b083bb18b2)))) (q (q (q (w 0x198262cc28f12a5 0x261c4c68793053e 0x2b944e6883107c2 0x263c40a8473074a) (w 0x262c64c8977109a 0x3b449a81ab0886 0x2f5406b80e901ba 0x263a033c92d00ce)) (q (w 0x2144426898917f2 0x256c0778c4112ee 0x263a033c92d00ce 0x214442689891872) (w 0x25ac0338c9912ee 0x20144c54067930a 0x2624425898e8887 0x128c0ff84630cc3))) (q (q (w 0x1a46114bd58956 0xdbc4a9845717ee 0x109c642895b17aa 0x3a46448c5680d3) (w 0x26244c7893503e6 0x25dc428884d08a6 0x109c642895b00d2 0x78c093814880d3)) (q (w 0x114c49a80e903c7 0x2f562138c8512b6 0x25da5fbc1e90949 0x109c0348bd5189a) (w 0x24b44c2896b00ce 0x212c641898880cf 0x1a4635898e80d3 0x256a034c42b06de))))) (q (q (q (q (w 0x1a44a989cb1612 0x1cec4c686dd0e62 0x256c07787411316 0x1cc403489531396) (w 0x262c39d898d0dba 0x2e944c340698e82 0x20544188c0f0f26 0x1b74428898908e6)) (q (w 0x21344c7897f1316 0x1cec4c6806912ee 0x19c39887410e8a 0x19e496898512d6) (w 0x205c40c8c5b11bd 0x99416a40698fae 0x117446d4b098076 0x303e22e84a297f3))) (q (q (w 0x308e4a984571269 0x261a620c6e10e11 0x313633186831746 0xb4a62bc1fb10c5) (w 0xe941f14c83854a 0x321609381490372 0x325e1f08bd107c5 0x2ff4150800510b9)) (q (w 0x219c0348c33059e 0x325c237886310ee 0xb3a002c3a51612 0x30f2619c24f0542) (w 0x30cc61ecaf11536 0x11bc25e838f12a6 0x141d28c9708b6 0x1012002cc2917e6)))) (q (q (q (w 0x1f5c5f4888f02ca 0x28541ef825d10ee 0x52c16a8c830b62 0xec62e8c6f029e) (w 0x30a45f980050002 0x164bb83a50776 0x1ef625e87bd11a9 0x2b944df8683130d)) (q (w 0x1ef63de845b1476 0x59420283090815 0x22ac03481f306f2 0x21d4433814f111e) (w 0xd04163812310ee 0x12f422d83e107c6 0x30a45f9800506ce 0x25dc1d287bd1312))) (q (q (w 0x15c44738900800b 0x1aac3538c610cf6 0x19040f98ac90b0e 0x22ae6448c291826) (w 0x30cc42e803b1549 0x845e58af091cf 0x17e44bf80471536 0x19e45d18987174e)) (q (w 0x219c480806902c6 0x22ac4c48bc510f6 0x114449a89531912 0x263c4bb800508a6) (w 0xd9c63f885c800b 0x116c23784bd10c6 0x26320b1c3a5192e 0xaa442288ab8f4a)))))) (q (q (q (q (q (w 0x23544c382d30d1a 0x53425e812b06ce 0x24c02081fd1476 0xe943de898902c6) (w 0x374076893508a6 0x263c4bb800501d2 0x116c1d28c96800b 0x235464284bd01da)) (q (w 0x1404181b317aa 0x164bb892d07ea 0x53c0b281f318a1 0x21ec01d888f1202) (w 0x48c6298af110ee 0x20544198c4314c2 0x11cc1f082a50542 0x144c4bf4163874a))) (q (q (w 0x1b1c42c8c5d0af6 0x262462a809f0142 0x58c0208bf3029e 0xf8409186630542) (w 0xe942398a611066 0x24643cd4163902a 0x10140428c5f0ece 0x2f5c20589cd1062)) (q (w 0x6ac0b083a508e6 0x374076893508a6 0x20544bb80d701d2 0x11dc0b147bd8776) (w 0x58a23bc7bd02c7 0x1423b895b01de 0x24b44c2896b1932 0x161c4cb400580ce)))) (q (q (q (w 0x2c4c27684f7130e 0xa7c549898680cf 0xe9423983e115ca 0x1b74033898f02c7) (w 0x1cec4c5897f131a 0x1439887410e8a 0x164c2892d12d6 0x296a033ca7118ed)) (q (w 0x166c4004477901a 0x28ee00289468f7b 0x296e36e87490e05 0x3a552c6d318f9) (w 0x50c1684b138766 0x2f560238510974f 0x20c25f4c0470a1d 0x14dc4844c518f2e))) (q (q (w 0x314e45983788a6f 0x273262ac4730815 0x94442c4c5d874a 0xe9462a4c5f90ee) (w 0x13341328ab698ab 0xdb423584a298ef 0x31fe1ef82d298fb 0x320e46c86d310b9)) (q (w 0x32163d0881b107d 0x3242650c7db0e35 0x1bba648c3a5024e 0xd9c5ae4ca38da2) (w 0x329e1a288d6994b 0xb3a654c27305a1 0x1f82655c34d068a 0xeb61d68cad8b16))))) (q (q (q (q (w 0x32be0db81c50d4d 0x16c2658c6d1136d 0x1b744e54cb38b16 0x32de06b8a1c996b) (w 0x32e6238846f10c5 0xf5a65dc7630fc1 0x3a65ec4570206 0x7c45574cbf8526)) (q (w 0x330e37089ca9983 0x331637787db0b59 0xaea663c28f16e5 0xdc45784cc986c2) (w 0xf94169825d1997 0x1cf41548a8d1796 0x19a44174ccd808e 0x334622a84bc999f))) (q (q (w 0x11a44194cd3871e 0x335e15482d299ab 0x33663f387fb0b99 0x336e40184d70e0e) (w 0x337640381131615 0x2d7e1c8857916bd 0x216266fc12b07cd 0x218a670c3a70752)) (q (w 0x92a671c8d90ce2 0x163c4d54ce585fa 0x1dec6584ce78b1a 0x33a63ec88309963) (w 0x39c675c4310785 0xec072814e99db 0x24542ad8bbe99df 0x2efe21384bc922b)))) (q (q (q (w 0x13a2067c0cf0279 0x171c678c5cb0066 0x52459686a699e7 0x33de13186f299eb) (w 0x13c467cc8cd11b1 0x98c5c78cf699f7 0x317e1308c5e971f 0xf8a67bc4bf0a4d)) (q (w 0x25aa67ec39d08d2 0xe5c1c14cff902a 0x340612283008707 0x340e1db8171083d) (w 0x3c5c5c3b51715 0x9b41e24d059a06 0x34061ac8d009a0f 0x13c2684c5750acd))) (q (q (w 0x1c6c685c8591196 0x4c2686c5870b16 0xf8442f81c3111a 0x7b42524d0f87ca) (w 0x5f2689c4671a23 0x3456212841d0892 0x172a68bc6030b99 0x198c5d84d198ffe)) (q (w 0x156c3854d1b8242 0x347e41686a89a3b 0x26762c385a31339 0x12a25c7c0ef171d) (w 0x19a43514d2183fe 0x349627787169a47 0x1782693c03509cd 0x98c60d4d2989da))))))) (q (q (q (q (q (q (w 0x34ae0738ab09837 0x4ac57287df0bb9 0x34be26c8a789a5b 0x1c5a698c813105d) (w 0x4842f44d338fb6 0x1bcc01c8cf69a6b 0x34de4098a0099ef 0xf8269cc5950b8d)) (q (w 0x161c2ed4d3b94c6 0x34de4088d369a7b 0x34fe43a887100d9 0x1aa2693cd270e01) (w 0x96c16a4d418cc6 0x351621b84a49a87 0x179c0ed80c90271 0x9341eb4d478bda))) (q (q (w 0xcc43b883029a93 0xa0c03c8d4b8676 0x353e25f85ce9a9b 0x3546235846d1401) (w 0x1f826a9c2630ded 0x21541e04d559756 0x2eac06d83c29aaf 0x356643b886310b2)) (q (w 0x356e33586651401 0xdd46aec2010955 0x11941008a009abf 0x358625184ab1a26) (w 0x358e1f082c30781 0x359636e86e1057d 0x359e395829f1449 0x358e1ce8d630945)))) (q (q (q (w 0xf926b4c4691449 0x2bc443b8d6b99c2 0xb4c132825306ea 0x35b6233846505a2) (w 0x5326b7c0d910b9 0x3b442c4c7f98fe 0x35ce0a58d7181ba 0x177a423c12b108d)) (q (w 0x338443b4d758fbe 0x177c3ef83e49aef 0x17b26bcc12b09de 0xf9438d812109da) (w 0xa442a984e69af7 0x1e2c38087030fa6 0x76c09c4d7d871e 0xa9415089b29aff))) (q (q (w 0x360e47e86789b03 0x1f2a6c2c4ef0bc1 0x3a45674d878716 0x362e65085da9b13) (w 0x363604e80990d51 0x20fa52ec80314b9 0x36463418d8f9096 0xbc401855f09cd)) (q (w 0xa1438287030676 0x2e926c9c6dd0f16 0x365636e8a931992 0x6ac0d385630101) (w 0x366610580909b2f 0x34f26cdc38b1545 0x1b8c3934d9d89da 0x1b8c5d24d9f8f3e))))) (q (q (q (q (w 0x86c6cc4da18f3e 0x32d63a38cb49b33 0x21726d1c26906ed 0x98c6d14da584b2) (w 0xf043ee86f29b47 0x36a606f83c29b4f 0x1c626d5c7dd138d 0x299a6d6c3450682)) (q (w 0x71c4314daf898a 0xd0c35586a70146 0x1d6414f82e09b63 0x36d63208b109b67) (w 0x231c2674db7886e 0x17dc2e64db9963e 0x61c0c686aa9b77 0x320e3688c829b7b))) (q (q (w 0x21e46dfc8110fc1 0x199c353487991b2 0x10ec4e84dc18c76 0x16c43ed86ee9b87) (w 0xe8c06d83c49b8b 0x11441fb4dc784c6 0x136457f4dc987ae 0x372e3c282f495ff)) (q (w 0x1ef640e880b0f79 0x37361ad835f0495 0x18d26e7c8230a7d 0x12462c287d70922) (w 0x3a529c3af14a5 0x374e1458dd184f2 0x249a6eac43712ed 0xa6a6ebc0f501ce)))) (q (q (q (w 0x13aa14dc009001a 0x1e7c3974dd98052 0x20744214ddb8dc6 0xf40a74ddd8cfe) (w 0x180c2e44ddf81d6 0x14743974de1821a 0x7fc557451d8e4e 0x8d419f89b29bc7)) (q (w 0x8d6100849d0806 0x320443b866d1065 0x12143d48840867f 0x379e2b486a29bcb) (w 0x3a6f4c35b0601 0x13aa6f5c5cb020e 0x23842b844eb8aba 0x37be59588489bdb))) (q (q (w 0x37c623587991061 0x13dc5d289ef0bcd 0x37ce12a885c93df 0x37d64ad842f12a5) (w 0x173a650cca10bbd 0x173a064c5990192 0x37de54381170ff6 0x17342e5855b09d1)) (q (w 0x195c327853e9bf3 0x138c6fb86df1bf7 0x1bc0d34df7950e 0x37fe32686349bfb) (w 0x176a700ca6d0be1 0x380e3348a430fae 0x381626184c91355 0x2b8a703c56f0a25)))))) (q (q (q (q (q (w 0x6ba571c7350d9e 0x1aa2704c44f02e2 0x8043554e0b8ade 0x1cd45ff4e0d8ade) (w 0x1b9415a872697ff 0x3846082800e9c1f 0x1d5c53d4e13822e 0x199c67d4a7b89ae)) (q (w 0x1f8c3814cfb8cd2 0x34cc2ef4e158fde 0x2d6c6f484229a67 0xedc00680090a7a) (w 0x90c1804b5b82f6 0x1a4a6f4c47f0846 0x5f270bc1dd0c56 0x107c05a8567032e))) (q (q (w 0x9c19383250656 0xc960388009006a 0xc9e36787350de1 0xcae264826d0de5) (w 0x317270cc2a91af1 0x4ac64e4c5d88ba 0x387626b85cc9c37 0x302270fc2f70845)) (q (w 0x301a710c6cf0e6a 0xbbc20e4e2390ce 0x389e1ad84929c4b 0x1dda714c171001d) (w 0x1fb43f7835b06c6 0x102c17183369c57 0xbd2716c161033a 0x20846e742f584fa)))) (q (q (q (w 0x4ce08081329b9f 0x29026d0c74d1b41 0x16745d94a418116 0x27b63c489ec9767) (w 0x339265ec3b31979 0x1b745654ce5876a 0x36464058d909597 0x2bb26f2c84d1bc9)) (q (w 0x200c53d4aed8e6a 0x2d6e4118b5a94f7 0x31a17ac78705e9 0xe7c67640c78752) (w 0x36563a48d9499db 0x37da6cdc78d1b35 0xed45dc4df79006 0x2476224891c9773))) (q (q (w 0x1247dc78d11f5 0x113c68240058582 0x35360058d4c9a0b 0x37aa6c9c7471b25) (w 0x1f6c6864deb900e 0x27be40689ee9a1b 0x38be40d881d0a7d 0x31a672c6e719c9)) (q (w 0xe2c6c940c781ba 0x38c60218b029b27 0x297426b860319b1 0x200c66c87009c67) (w 0x38de0ba8bb49c6b 0xbdc3c2879f0eed 0x38ee0ba81ae9c73 0x2bc2618c29f1861))))) (q (q (q (q (w 0xe9c132837506da 0x27341f38a8d05a6 0x389a71ec2a9008e 0x373a713c42303ba) (w 0xaa41f24915922a 0x35b471e4e3f873a 0x2f1a6b6c2a9008e 0x37ec2e54bc78e86)) (q (w 0x1b9413a8b269c7b 0x298c4e64b27876a 0x9ec146800e9c83 0x225e44b82049c87) (w 0x1e24722c7830a7d 0x984128885c9c8f 0x392e023814c9c93 0x6c25a6c59d1699))) (q (q (w 0x2e22726c21b00de 0x5d420f4b898ee2 0xcc2728c8231c9f 0xb743e54e5385de) (w 0x395e3c187029cab 0x14fa48dc8211235 0x9346554e598caa 0x11fc17d841c9cb7)) (q (w 0x22448b4e5d9042 0x3986020814c9cbf 0xd3c4174e6383fa 0x1e419d4e659066) (w 0x39a613f83d69ccf 0x3712735c269078d 0x39be39f8e6d898a 0xcda738c2fd1235)))) (q (q (q (w 0x155c3e54e7391f6 0x207c6f24e758fa2 0x39e627189129cef 0x106a67dccfb0e2d) (w 0x12ec51d4e7b88fe 0x28ee06e8bec8977 0x16ba73ec0ed18ed 0x21541e24e7f81de)) (q (w 0x1c0c3ab84e69d03 0x1fec3f485970e12 0x208c4818a4a9d07 0x2eaa525c44f02ea) (w 0x14ec4fe4e8581e2 0x2cc629d8b3093fb 0x2c0a743c47307c1 0x66c2e64b03808a))) (q (q (w 0x1e3c29f4e898b8e 0xd8c19787769d17 0x20840ea84931b9a 0x288c52786e71236) (w 0xed403e80730a7e 0xbcc0058a4b089e 0x3a360ff892c865f 0x3a2a747c39d15c9)) (q (w 0x195c29f4e8b8f0e 0x292c22781ad1236 0x12a248dc2f30016 0x21947394e8d9d1a) (w 0xcbc0058a4b1d23 0x113c20e842303aa 0xce2749c3b505e6 0x39ca74ac27d1d16))))))))) (q (q (q (q (q (q (q (q (w 0x292c179832f015e 0x159a74bc44f0016 0x105c7494e998cae 0x105e1978e971236) (w 0xcc43bc824d0de1 0xbcc739491b866e 0x292c20b8bb900fa 0x5b4432844f0016)) (q (w 0xbcc22784170836 0x2c9e15a8b26882f 0x113c03e832f1771 0x262a197c00b1496) (w 0x6c25dcc95b15de 0x152446b4e738cae 0x2bc06b81a69d27 0x21940b6841b1772))) (q (q (w 0xcdc13d8275128e 0xbcc1978e950672 0x23ec227800b1496 0x216213ac00b1496) (w 0x2cb4419432f81c6 0x2cb6262897e9497 0x365a5dcc3530579 0x9d4005809102da)) (q (w 0x3a1e1d28e869d2f 0x3a6e1d4812307c9 0x21da74ec8270925 0x23bc1b58e9f86e6) (w 0x3a8e05c83e49d43 0x3a1a752c26305a1 0xc143c84ea78552 0x3aae2fb89e29d53)))) (q (q (q (w 0x399a756c5d70e35 0xaa41f34e678506 0x3ac610088669d5f 0x2c2a5eccbd90e5d) (w 0x3572759c805051e 0x21b44314d5d86e6 0x10dc4de4eb58096 0x31ce22e8c72937b)) (q (w 0x8fa122c2450575 0x16640074eb78da6 0x3aee13f82931d73 0x19da310c1870c41) (w 0x3a141e34ebd9ae2 0x3afe1318e809d0b 0x1a9a675c39f19d5 0x107a760c18d030e))) (q (q (w 0x201c4ed4de99bd2 0x3b0e6c083e493b7 0x6ba566c8051599 0x8cc4d94ec580f2) (w 0x3b2627785da9d8f 0x14a2765c43b1361 0x10ac6074529897e 0x118c21484a49d9b)) (q (w 0x37ee6fd89349d9f 0x15143544ed1930a 0x135c2e44ed38d4e 0x254c3718e389dab) (w 0x254a76bc821131a 0x14f47684ed98f16 0x3b7607783c49db7 0x3b7e326859b1c6d))))) (q (q (q (q (w 0x38e2770c5f51321 0x200271cc6e31042 0xcc2e54ee38c5a 0x942e44ee58b8e) (w 0x3b9e14182e10052 0x1c2a774cdd51269 0x3bae3c7829109c2 0x3a22776ca3712ed)) (q (w 0x1e2c52e4e898b2a 0x16547704eef8dba 0xa1436e89c89dc3 0x1aac309867a9393) (w 0x35fe6bf85e69de3 0x14fa779c9050cf5 0x1e943934ef59036 0x3be612082ba9def))) (q (q (w 0x172277dc1c30299 0x1e946c84efd89b2 0xe642bf8b4a9dff 0x13743c7870a9e03) (w 0x3c0e37088008f1f 0x25ea782c4dd0a7d 0x24d2783c7450e82 0x166c31a4f098862)) (q (w 0x734053822e9e17 0x1c1a0e6c1ab035e 0x1e844244f0d9e0a 0x25dc214896a9e1f) (w 0x3c4e02d80909e23 0x3c1211ac1ed0469 0x2cc3e54baf975e 0x24278bc7c91e2b)))) (q (q (q (w 0x1d3c6c34f19842a 0x3c6e2b485129b0f 0x83e110820f0121 0x3c7627182911419) (w 0x340a78fc55b0cb1 0x1a244244f21903e 0xe643e94f23903a 0x3c9e43f85109e4b)) (q (w 0x283253cc4e314f1 0x200c53c4f298f0e 0x13c10a815e94f3 0x3b645654f2b8212) (w 0x3cbe03a81b09e5b 0x24d2798c0330e0d 0x8d222ac95308aa 0x29a402440bb8176))) (q (q (w 0x5c406a42358a1e 0x41c08d800e9e67 0x3cde21b83c69e6b 0x38da79cc4e1006d) (w 0x4240074f3b8b2e 0x235c4174f3d81fa 0x3c444ad4f3f9cca 0x3d0e0f686a69e83)) (q (w 0x2aca263c4c70b59 0x262c5bac4c516ea 0x28de51b895a9e8b 0xb3a7a3cc3f128d) (w 0xdb42544f4986de 0x21727a5c863183a 0x2dd407080f304a6 0x2b6a55cc6411572)))))) (q (q (q (q (q (w 0x3a141e04f4d83f2 0x3d3e6db89349d0b 0x204c279854319f1 0x380c56186a31022) (w 0x34f27a8c6691486 0x11b46884f538cd2 0x1b443af86f09a23 0x3b4c31c88ee9eab)) (q (w 0x23444514f578d4e 0x36a61d18da891a3 0x218a742ce491d09 0x30727acc1e503ea) (w 0x12ac2528c1d86ea 0x14d43cd4f599eb2 0x23e647c89190c92 0x3ea705c1f71c15))) (q (q (w 0x19a44c34f5b8172 0x254a7afc8351ebb 0x31ae4a3896b18d6 0x43c0074f6188ae) (w 0x7e449a40ff81fe 0x9fc65f4f63894a 0x10d41b784a2997f 0x5c45b080909ecb)) (q (w 0x1aa41ba8c1896c3 0x235a7b3c4a91da6 0x3b4c7b3836d09de 0x10e47a64f678952) (w 0x12947428c1c9e9b 0x7e421b8da915a2 0x3da604c8896983b 0x2cda7b5c209034d)))) (q (q (q (w 0x363416a4f6d8c82 0x12941ba88969edf 0x2841014f718946 0x3dd6432833a9ee7) (w 0x115c61f4f778f16 0x190449a4f798946 0x3df602a800e9ef7 0x1c62617c815185d)) (q (w 0x2fd27bfc7d51052 0x3e064188df10f2a 0x3d8a7c1c46312d5 0x82478c4f859dd2) (w 0x3b3c05d84a29e33 0xe7c2318815080a 0xf0c1e0801b0852 0x24ca05dc39f0852))) (q (q (w 0x2e42ef49339822 0x2b6c4a34c118b1e 0x3e1e53b896a9d9f 0x3e1a7c4cdcf1469) (w 0x199c6324f8784c6 0x3e2e1ba886298cb 0x2da616a81e116d1 0x1aa270ec8031c39)) (q (w 0x10e456d4f8d8146 0x3e462a58db89f1f 0x1492719c7531c65 0x3dba7c9c4d70ea6) (w 0x31f47ac4f6f86e2 0x36a66d48e849eb3 0x3daa742c4371eb2 0x385c20f4f9582da))))) (q (q (q (q (w 0x307660e895a9c2f 0x25aa7cbc44b12a5 0x2dc456140bb8176 0x43449a4f998b0e) (w 0x18c631885a09f37 0x17727cecd8d05a5 0x15fc2964f9f8386 0x135c3ab852a9f43)) (q (w 0x4440074fa380be 0x3d3e7a789849f4b 0x317a230c1ed08c1 0xe8c07d4c4b9896) (w 0xd42e64c5f8742 0x16747994fa79bf2 0x167470080d49e67 0x3d261548f489c03))) (q (q (w 0x31ba700ce01001d 0x33847d4c87b06ea 0x19b40988889111a 0x266c1d48a630f32) (w 0x3eae15489cd1d5e 0x251c234813f0e7a 0x3ebe65f83d69f5b 0x3eb44bb4fb1900a)) (q (w 0x11a44be8faa9f5b 0x11a47d5493d927a 0x17f44a08fb38e76 0x25c249ec13f127a) (w 0x3eb449e896d0bfa 0x19a4720493d931a 0x3d4c38a883492db 0x11a466a87d907c2)))) (q (q (q (w 0x25b24b8c669127e 0x25c649e897108d2 0x5c468187f701a9 0x1f8441587189f5b) (w 0x3ec44b986cf1f6b 0xf6c22683af1f5a 0x3a1c535845b12ba 0xaa439d85871c82)) (q (w 0x55c4b8893b12de 0x24f433483f102aa 0x257615288d69277 0x204c31f883507c2) (w 0x33547a887d91022 0x25144ba898308d2 0x19a430384ff1276 0x21da49dc93d0ba6))) (q (q (w 0x23bc2548cab06ea 0x1b4431f869d1062 0x13143798b750faa 0x12a249ec66d0cce) (w 0x203470049458d3e 0x139c3a38a3292e3 0x18cc412853b0ede 0x3c4008f3301aa)) (q (w 0x203436e89710bc6 0x261c0aa81570bfa 0x109c1eb829304fe 0x128a319c80502ae) (w 0x18cc0ab8acd187e 0x2532319c6331ef2 0x25fa412c951098a 0xb40d886371e8a))))))) (q (q (q (q (q (q (w 0x25c61eb824d1e0e 0x24f437987d519a9 0x3c1c4a8894d104a 0x20042f1872e92a3) (w 0x335441a880f0f26 0x2e42d745e3901a 0x2164670858b07c6 0x5c55b897a92eb)) (q (w 0x21dc4ba803f0026 0x80415285e30d3a 0x12a416782d503da 0x1b94120895106de) (w 0x93478382990462 0x22ec479879a8bc7 0x204465584411307 0x30fe66a8835102a))) (q (q (w 0x3806126893d1315 0x4c43b38a1305d1 0x2f1420588310542 0xe9440a8e8714c2) (w 0x3ccc06a895f02c2 0x380400780b70b3a 0xc1413d8c3f0cda 0xeec0c089710bc6)) (q (w 0xf5c1268f070e1a 0x97c60445e3930a 0x1f544a9898b12fe 0x12a24b8cf0719aa) (w 0x142c287869f0596 0x3c1c4a6882512a2 0x25fc12f893c9427 0x17c42768a131316)))) (q (q (q (w 0x284e78389710cc6 0x69c01b86291e3d 0x3a604c0790362 0x25ac7998c3f84ea) (w 0x2dd2700ccd5102a 0x1a7c34d84a90596 0x3c7e262850b0a1e 0x13b47a2c98b12fe)) (q (w 0x302470086630be2 0x2824783880d1426 0x17f42f187e907a6 0x5740ad8157027e) (w 0x4c63b45e382aa 0x380626686f29427 0x2f7a2f1c5e3130d 0x3de666a88351022))) (q (q (w 0x804688887f1e8a 0x3c1c63e870d094a 0xb1c67083e09e8b 0x3de434f8511007e) (w 0x21fc7a2897910ee 0x12942518d110402 0x1c342fe8f0718fa 0x3d822f1c5e3130e)) (q (w 0x18cc2f18979889a 0x25aa2f1c93b07e2 0x3d164a986338856 0x3d147b0cc0913e9) (w 0xdbc7964fad875e 0x3cb63f58fad0946 0x3c46d8c09129d 0x55c796494f92c2))))) (q (q (q (q (w 0xf2c1e4815d02b6 0x33544a2851292c3 0x254440a82c50586 0x20944a6894907c2) (w 0xa947bc48259e0e 0x259c1f0825f127a 0x8040f68f0712be 0x236e46d836f0952)) (q (w 0x17f446d8f611049 0xe6c0ae815b02ae 0x20961e583af0792 0xa7c41887930a39) (w 0x181c4b183e1102a 0xe6c3fe870d104a 0x25844a783af0fe6 0xf240ae815b02ae))) (q (q (w 0xf2c1d883b3075e 0x11a449d83f10bc6 0x232c31f88ee8a3b 0x13cc40888131ea2) (w 0x1ca22f1cf531486 0xa7c27687930e9a 0x1f5c1f085db106a 0x20963348cd50fb2)) (q (w 0x236e3c9829f0e51 0xf841f1812d1b01 0x181c412893a927b 0x251c234851d0ba6) (w 0x2096152879a8a3b 0x25da49dc09f1f19 0x3ea442c451d8a3a 0x1e640988889111a)))) (q (q (q (w 0x266c1d383a9038a 0xaa44e68e411d5e 0x2664210494588d2 0xaa439d8e411d5e) (w 0x1c941208cc88843 0x13344d6494d8e56 0x20441f186f3025a 0x20c433787d90faa)) (q (w 0x153437b494f906a 0x26224a8c4cb1586 0x4098451d8a3a 0x21dc43189751116) (w 0x178a4afce0d195e 0x150c2d6496192da 0x73e0e7849292db 0x20ca4bac74512fd))) (q (q (w 0x15ac2548d370d3e 0x21fc287850b058e 0x3cca34fce0d195e 0x1a8a796c3b7026a) (w 0x13a2799c6a71ee6 0x3c142e74f51805e 0x3dce2fb89869ec3 0xa947bc82011ecd)) (q (w 0x204440983e11ecf 0x290c7018a63106a 0x11a42108f8d932a 0x251c7d4cf730cd2) (w 0x14764c489770a3a 0x262a59acb351061 0x3eac55c898d196a 0x261c2fe897f0e8a)))))) (q (q (q (q (q (w 0x27e433686691e96 0x10e41ba898512a6 0x307409f8f630952 0x147449a846903f2) (w 0x2ae60f68eb08a3b 0x257228ec51d128d 0x204440983e10ad6 0x390453188350d46)) (q (w 0x162c724495d9066 0x3ac607a8aeb0b5e 0x128a28ec51d12ed 0x12a27b1c36f0872) (w 0x26227d5c37503ea 0x14764a38fa90a3a 0x25da7d4c2a915c5 0xd347bc451d8a3a))) (q (q (w 0x147628e89889ef3 0x1e027d6c0fd1e59 0x284426585378a6e 0x4247624fb194ea) (w 0x29b43ff8e169d8b 0x2f6270bcb6d145e 0x298c41886630f26 0xf9c1f1829f0fb2)) (q (w 0x22240984bd9901a 0x3ee631f88d69f6f 0x25241eb836f18e9 0x11a41f08e870736) (w 0x33843ef84c69293 0x38344af887707c6 0xdd41638f26898f 0x131c34e869b0952)))) (q (q (q (w 0xf5a163c2a50542 0x4845ec44c7851a 0x13dc57e8a2e8d37 0x25a414f8121101a) (w 0x20541f083e30f26 0x11a466a8a63106a 0x13dc34d8b6c92bf 0x3eb41d78fae92d3)) (q (w 0x335257ec8050216 0xe6c5664b6d99fe 0x1d1416383e11292 0x19b44028fb308d2) (w 0x4fc57e8b6d12fe 0x25a24a4c5d30216 0x25244af898d0cc6 0x174c7d9846915fa))) (q (q (w 0x2e407c4949827e 0x301c2d88011110e 0x9d44ae84c5001e 0x48470b897112fe) (w 0x203c3eb881107c6 0x3354531898d1316 0x221e2e98fb308d2 0x2c0c1eb8e5b10f5)) (q (w 0x17ac44684ed0fd2 0x48441881310bd2 0xf841f387d90752 0x198c23485d3058e) (w 0x2634406897f0cda 0xb1e2e98fb31e0e 0x198c16389691319 0x11a47d683af110e))))) (q (q (q (q (w 0x174c7d9810b0776 0xf8a443c949027e 0x25761cd87ff165e 0x20344ae8969058d) (w 0x221c5b6898d0cc6 0x4fc7d989791292 0xfc408584690a3a 0x1d7c70242c78ba6)) (q (w 0xea442a88310de6 0x221e3ec87dd074e 0x3802163c2c71309 0x1fcc4ae494984ca) (w 0x20444148cfa92bb 0x25c61b984a892bf 0x1e547d889798402 0x132c4af88311f02))) (q (q (w 0x1ccc3338a11098a 0xb1c4a3495f8d9e 0x25847dc8f98858f 0x20d441988131022) (w 0x390453189871786 0xb1c4c28f5d08d2 0x3312163c935128e 0x25862b884cb0a8e)) (q (w 0x2582597cc1d058d 0x32d44c587411e3e 0x3ecc474898d10fe 0xdb4336866910ce) (w 0x12a44fc86ab12a6 0x7e43208f8f1f56 0x4fc597898508d2 0x9ec51c4961858e)))) (q (q (q (w 0x2cbe05189a29473 0xd145e1cce907c1 0x19b45978bd98682 0x12944fc86ab0872) (w 0x24fc23486410952 0x25dc16381f912c2 0x25861548ba8858f 0x5a435580970321)) (q (w 0x2244431858b03ee 0x190407a8eb10b5e 0x27642768d3482d3 0x646154873b0e3a) (w 0xedc0b88e1f0a7d 0x2ea61508f5a83ef 0x14fc4ddc3b71375 0x17a263ac00f1b9e))) (q (q (w 0x7540be45e9826e 0x2fb60718bec99f7 0x34d62c3858b0261 0x1a7a700c4db0e15) (w 0x1d1467e8d69054a 0x12fc26b846912fe 0x200c2e585cd0c6e 0x4347748d628d3f)) (q (w 0x11a409f8fb30d3e 0xa8400880fa8d3f 0x33f46b4800f0172 0x289c7a08fad082e) (w 0x254c4c582631672 0x3d941dd85a3027e 0x1a7c60e893508d2 0x251c2ca85d30776)))))))) (q (q (q (q (q (q (q (w 0x3eca20bc2c70a3a 0x3d7a34fc4690842 0x4bc6b485db1ece 0x1cb43eb88111026) (w 0x1a7c4c3866919aa 0x105c4a3813f08d2 0x30762a38536882f 0x358e09f869f1319)) (q (w 0x31aa57ec44d15f9 0x2bf66b18afd196a 0x1a6e51784f70d35 0x11344ed8fa7131a) (w 0x44c4038469075e 0x3dac3494d638b2a 0x1e44ed895d14da 0x201c2e5864f051a))) (q (q (w 0x31ac22b81130b2a 0x358c4c6869b1bf2 0x201c09f869f08d2 0x24d457e81130b2a) (w 0xb0c443445792b6 0xf8c254898b0d37 0x3e3c4a98cb507ce 0x13dc090897f0e8a)) (q (w 0x184431185e70bd6 0x17344fe855b0a7e 0x44c403880d0b96 0x6040fc895b131a) (w 0x4fc234869f08ae 0xb1c20b851d0b2a 0xa945ef42c7928e 0xf8c1f08fab025e)))) (q (q (q (w 0x24642b68866882f 0x1c5422bc79b11ae 0x176c41a86a9069a 0x204440983e1132a) (w 0x11a466a87d90fae 0x19a47c6451d8cd2 0x4fc34f898708d2 0x108a163c2c7128e)) (q (w 0x25da2adc41d19f6 0x346c41942c7858e 0x1a7e525872c8adb 0x221e39e84ef1b15) (w 0x11a439d84211289 0x97c5b484a8928b 0x346c66a49fd86de 0xf5a525c81514c2))) (q (q (w 0x2bf64ae87e91c86 0xf02163c2c71311 0x3dc1978bab04aa 0x34dc4194ae995d2) (w 0x21dc574863f0d3a 0x12941b5837310c6 0x2ba621a8d110946 0x2da60fc84390949)) (q (w 0x38521bdc37b1ca5 0xa0c1704c6b850a 0x38c6594cfb80aa 0xd3400e8b349967) (w 0x2234441887b01f2 0x220e05c81311112 0x20c4446834d10f5 0x220c2d787d71a6a))))) (q (q (q (q (w 0x298c38a83e09107 0x19a42f18f53106a 0x3dc68345e388d2 0x12a405186aa966b) (w 0x235c41a4d1b8402 0x13bc7bc4d638c7e 0x26547a988350402 0x11a4334851d0bc6)) (q (w 0x38561a08b2e9b17 0x12a43558345165d 0x385e3368f42965f 0x220e1f0888307c5) (w 0x11a43348d8b1a75 0x12a470a86aa9a77 0x385c1f0888303f2 0x220c5b484691a36))) (q (q (w 0x11a469d8e171a36 0x362e11982b09107 0x2b7270ac73f16e9 0xd9c7294add8e66) (w 0x78410484a90122 0x396e1418c089ca7 0x254a758cfad187d 0x3ac2574c46915d2)) (q (w 0x24d457480bb1cb6 0x13fc2f189869cb7 0x56c72d45e38c0e 0x2ec75880550212) (w 0x178e49a8ae90bc6 0x24d2303c3ed12b5 0x178c3034e5b8216 0x351430345e392ee)))) (q (q (q (w 0x178c4bb846903f2 0x351657486068bc7 0xa0c7958e531811 0x48402a810900f2) (w 0x3e1405d8cfd1d62 0x30266a2860708d2 0x178c6048d3b130d 0x2ea2f1c2c712ee)) (q (w 0x2ee7a78ae9089e 0x2db41d2869d1105 0x7e449a844d12d6 0x109c4ad8469094a) (w 0x25dc09f82c10176 0x2ee4c285e3058e 0x3de22f1c2f7066d 0x380c41a82010e2a))) (q (q (w 0x11a46b4851d132a 0x6c4d9451d8cd2 0x2e410083410466 0x344425284a31672) (w 0x11a41e18d6919fa 0x33c469c469d873a 0x2ba60e886929107 0x17dc28ec51d130d)) (q (w 0x3b6c0d74b6d92b6 0x57c5d88a6d15d2 0xdc26c8cfd0242 0x3c02a828300f2) (w 0x3c4408682751e5a 0x109c21b8ee91dda 0xb1c34e85950b46 0x2ee4ad80bb16da)))))) (q (q (q (q (q (w 0xfb405d851d12b5 0x269443e40bb858e 0x147639f8a6e858f 0x25da34ec2691671) (w 0x13ca05dc9890176 0x36a47c5487d9196 0xd047634a6d8956 0x128c2528a25013e)) (q (w 0x21646ae887695d3 0x1146c04b6d84aa 0x33c643e8b329813 0x2c2a688c111141d) (w 0x3aec2e64d3b849a 0x2ba26a2c4d71512 0x2ba600d872d0172 0x1fdc41188211ec1))) (q (q (w 0x2ee05d898e9abb 0x35866898ea11ac1 0x394e40986671065 0x23ba750c75f11b1) (w 0xd045784eb19022 0x11a44e04ec78466 0x3c9e59788309e3f 0x3cb642c886b0099)) (q (w 0x3b1a7a1c0ef144d 0x11a41f08e8d14e2 0x53c7a183bd002a 0x3bc4c481ff157a) (w 0x24b200ac0bb125a 0x2ec00a89891e3e 0x132c2da4015930a 0x217447a8646877b)))) (q (q (q (w 0x16242c581649d1b 0x3d3e01d814e9d8f 0xa7c7adc03905c1 0x2eac2c987e09ebf) (w 0x3d866c6814c8b27 0x10fa7b3c4cd1755 0x21bc4744f6b9172 0x31842838571009a)) (q (w 0x16d4355814f013a 0x3de63c987cc91d3 0x25da1a5c34b0e31 0x2341174015802a) (w 0x2cf659e85ac9f0b 0x1aa441a875f1839 0x319453a895f062e 0x5c474495f894a))) (q (q (w 0x2f427c5ca15029e 0x53c0a682d101da 0x35c43ed8ae69f1b 0x2b9e39d85b50b5a) (w 0xeb40b283a517c1 0x31945fa8f810ec6 0x7fc336887b1126 0xdbc5e343ad9062)) (q (w 0x21d44088c50978f 0x15c447188e111de 0x3e663a18b7497c3 0x204c22088bd11bd) (w 0x268a45ec8151022 0x8fa634c8bd18d2 0xc2442e8fb1855a 0xd14597886308ae))))) (q (q (q (q (w 0x1f7c3eb87db1062 0x150c63085ad01da 0x319451d8be10a66 0x12a44e086ab1c2e) (w 0x1f82184cd1b03fe 0x217443083a70db2 0x53a36cc8b91176 0x1bd42d584cd13ba)) (q (w 0x309661282e09477 0x25b63eb896d1179 0x150c22b84f115cd 0x14ce43b8be10a66) (w 0x14cc02387451f19 0x2cbc1a28f4b119a 0x12a4252896d1062 0x1aac70b8d1b18ca))) (q (q (w 0x14ce0ff86a70cd2 0x53c573c50717c1 0x346c0748a1518c2 0x31942998e170d56) (w 0x2fd46b1453383fe 0x1cfc51d4b2f8c7e 0x1b4441986f10cda 0x107251dcb2f1022)) (q (w 0x338464b4b2f875e 0x16d46308ae697c3 0x1f6419f4ae7829e 0x19da19fcc9717c2) (w 0x1cec5ef4c6194e2 0xb3616682d5069a 0x51c478c8f115e5 0x1f5c4088813059a)))) (q (q (q (w 0x270a0a3c833106a 0x385c79342cd86ba 0x14cc31f88bc9387 0x110431f83ac97bf) (w 0x19b443d88bb0a66 0xdd41b68bdf1066 0x14ca1d6c9c11a42 0xeb64a383ad0c82)) (q (w 0xeb44a3836f1a41 0xeb605d8015125a 0x358e023874505a9 0x1b6a1d6c4690759) (w 0x8ec57a87631906 0x11041d28e870fc2 0x3b406e85a70db2 0x19b4634809b029e))) (q (q (w 0x2f7c41888330952 0x1294320863f0c72 0x24b40ff82c10a66 0x262c4028a548477) (w 0x1aac5738e1501ae 0x109c16083091c2e 0xc260ff8c65094a 0x3e04299c2b51319)) (q (w 0xe469b82e11066 0x2af40a7800f024e 0xf5c06b8103022a 0x7fc40282890eaa) (w 0x262c4af8a3a8db7 0xc5c184863f0db6 0x31941d7836706d6 0x10ac4b589790952))))))) (q (q (q (q (q (q (w 0x2da449a84a5084e 0xb0411d892d03fe 0x544ad83ad08d2 0x1e2c3e9423b8176) (w 0xeb61488f768613 0xcfa215c0ed1e9d 0x272a19fc37506da 0x2bf236dcacd0ffa)) (q (w 0x168c11d495f8b3a 0x139a11dc827092e 0x1f7c2d64a3b805e 0x2ec4964a5587c2) (w 0x31ec49a4ae7892e 0x2f7e00f85b495fb 0xcfa573c82715cd 0x11a40ff8d210856))) (q (q (w 0x2bcc4e1433f95ce 0x20cc3368c689a43 0x3484320863f117a 0x7fc254814f14e2) (w 0x270c4b686aa98d3 0x1c4c3b188d692db 0x11041d28e870fc2 0x22f441883450db2)) (q (w 0x3b44b6863f0b4e 0xc3c63480e901ba 0x7fc25284a918ca 0x542348ae7067e) (w 0x8ec41384970b46 0x8ee434804c802b 0x20c219fc27f14b1 0x21da2d3ce871862)))) (q (q (q (w 0xd144d146d983f6 0x5600a89888e27 0x2de24b6cf9712d5 0x34ca4e1c53d1042) (w 0x161c7644a59905a 0x2de61b984a695cf 0x2de2618c09b0a21 0x16b25bcc43903ea)) (q (w 0x29d2634c6450996 0x2141024d218ef2 0x2f6e4068bda840b 0x2ba2793c6550361) (w 0x208429f4f4f836e 0x193432a81f783ee 0x28d441181f69f03 0x2eaa7c6c07d00e6))) (q (q (w 0x393c29f4fb3803e 0x11c1694e4f9b9e 0x5c47c081aa9f73 0x3ef64d081ac9f77) (w 0x2bf649a810315f9 0x25fa62bc1e918ad 0x10540d34fbf974a 0x3f0e1468b0a9f83)) (q (w 0x2d27e2c59f1c6d 0x97c548404f809e 0xe745c94fc786de 0x1b660f486d89f93) (w 0x261a7e5c76d0dd1 0x1f5c4784fcd9586 0x2802478c8111026 0x2ce27e7cc451886))))) (q (q (q (q (w 0x33f425289b11e9e 0x7c4074814899fb 0x3f4667083e29e9f 0x38c7e9c3a30785) (w 0x16ce3ed85b29fab 0x3d42122c3590489 0x168c76d4f518abe 0x3c8e4058f229db7)) (q (w 0xcfa7a0c4971e81 0x1d1c777433f900a 0x27263a389c89ddf 0x7da2dcc8030b71) (w 0x112c51c41f7889e 0x28e63018d2e8897 0x3a0a697c44f1f01 0x1cdc4b04e838a72))) (q (q (w 0x25862278fba8e6f 0x35125b0c44f16c1 0xb0425d4d459006 0x67e0cf8e2c8977) (w 0x35b2192c08b0649 0x10dc5364d6d8e86 0x2db621a8b6c94db 0xcba510c73f1441)) (q (w 0x14e4192432f81ee 0xefe1df8ae8864b 0xf8a574c26716d9 0x6f60e081bd14c6) (w 0x6dc61d87d907c5 0x2f225b6c8970383 0x18c2716c3d71e62 0x17e427d40d381a6)))) (q (q (q (w 0x33a66748ae48c63 0x132798c2811615 0x9243744f8190da 0x113449a4fbb8eea) (w 0x195c32781f69faf 0x1ddc1b082bc9fb3 0x302215ec2fd19ca 0xd40074c09807e)) (q (w 0x3bf60888efc806b 0x34465158d1119b5 0x395a7edc4d70eae 0x236c1f34e578dbe) (w 0x143a46dc12b19d2 0x3b947084ce98992 0x3f767728dea9c23 0x17226bacd7515c9))) (q (q (w 0x390c4a94fdf9ea2 0x20542b68a609fc3 0x3f8e3c687d28adb 0x2a8a7f2c1170361) (w 0x3f9e7288e4f11f6 0x35d2708ce110b95 0x208c7824d758256 0x3fae3c487009fd3)) (q (w 0x3fb643a88e10ae5 0x2f027f7c44d13b5 0x3ef27e0c0731f82 0x3fba7f8c2ef00fa) (w 0x1e243854fef875e 0x3fd61db800e9fe7 0x108a7fbc3a515c9 0x198c4ae4ff98ee2)))))) (q (q (q (q (q (w 0x36c05f81489ff7 0x1fec3728fdc9ffb 0x9c0128cda9fff 0x14ac29280ad00c2) (w 0x37b435440ad89ae 0x134c29f4ded9da6 0x34b63348d2ca003 0x1c1c66d86e11e69)) (q (w 0x135c40187570512 0x401614083f6a007 0xf8c15782ad15e1 0x312479f500787c2) (w 0x544934c4991de 0x249e41384970176 0x23ec43285e30a7d 0x6c40ba816d0caa))) (q (q (w 0x25840078079034e 0x86422782751e7a 0x178e7b2893512a6 0x16d2804c7590fa1) (w 0x128c25481870316 0x2be40c48ac28317 0x151c510500b898a 0x142c2878fed0596)) (q (w 0x794466900b09ea 0x3eac3a084a51eb2 0x3cda7acc36d098a 0x25147ac4f3781ea) (w 0x338449e4f598946 0x261c31b8acf01e6 0x1e6a805c9690d86 0x198c41988351022)))) (q (q (q (w 0x18142bd89172016 0x7944bf808910ee 0x31f42528f5903c2 0x25144c68fab0d32) (w 0xf8c34d83e69eb3 0x246443381c50ce6 0x20c44198a6f0f36 0x30b41f046738e82)) (q (w 0xdb433987d90faa 0x1d047d584c50316 0x21742668a6e8317 0x245c0968aa50f36) (w 0x1f340448b330ef2 0x23341b3836d09e6 0x19d43108f4b0952 0x198c5ed89870b0e))) (q (q (w 0x3eac41888330f26 0x26340c5897f0e9a 0x105c4a746738e82 0x12a453982c3130e) (w 0x1884090829f0542 0x1f5c40883e307c2 0x25fc3a686730fb2 0x15ec3a0898d0316)) (q (w 0x3d640c5897f0c0a 0x7047b8418b928a 0x12a220bcc7d094a 0x329c46b8899040a) (w 0x816337867510c2 0xb54254804516d9 0x1d0412f836f1956 0xf9c47988248ce7))))) (q (q (q (q (w 0x2ec422081211176 0x109c2fd895f1496 0x144c16289988d37 0x25442a685450dde) (w 0x20cc4a282051586 0x1d04262883114de 0x256c085869a8a8b 0x3e1a34dc953126a)) (q (w 0x15144c345e38bc6 0x105c33188290d36 0x29bc27f85e3128a 0x1a643a08673098a) (w 0x1bbc2a685ac8a8b 0x20cc3ea87d7117a 0x1d0420b86730a8a 0x151626285e30d32))) (q (q (w 0x16b412f854d1179 0x1f543eb86ef0de6 0x105c26285451062 0x15162f186990e82) (w 0x19ce2548a7116d9 0x97c1b78cab05aa 0x1d74102469b8e82 0x1954561853f0996)) (q (w 0x2e144c386370c9a 0x263434c866312d2 0x81630289350432 0xf8422082a51305) (w 0x20cc5318811102a 0x1a6420b869b040a 0x15144bf85e3128a 0x1a6e76b853e840b)))) (q (q (q (w 0x484326865513fa 0x198c1f1896b170a 0x20c441a87d9102a 0x15144bf8605040a) (w 0x8642f1895b0216 0x1d040c58945126a 0x181a0c5c92d124e 0x151621c820599fa)) (q (w 0x7d40f28bd91345 0x256a0f2c4a3094a 0x7941f681f5886e 0x251a0f2c9470a8a) (w 0xfb451b4545840a 0x258400745e3860a 0xfb47a082751e7a 0x1de4126833b00f2))) (q (q (w 0x8642138aed1c42 0x48479e8a46904b 0x256c7a0872d04ea 0x254c49a83ed00be) (w 0x258467d800e9053 0x35a413a829f1e7a 0x1d3c1f6895b1e82 0x20a44bf8825131a)) (q (w 0x8642f189530716 0x7942a28947126a 0x11a40c5892d124e 0x7967138e368317) (w 0x62e4c2818b1315 0x15162bd87590f99 0xf1a2f1c4d51fe5 0x812412c0f704ce)))))))))) (q (q (q (q (q (w 0x128a102c92d08d2 0x8144a3836f08d2 0x22662348f629053 0x249c34c8469082d) (w 0x263220bc205128e 0x105a45eccb5128a 0x254c45e895b1d0a 0x62c10289471052)) (q (w 0x105e6938702840b 0x2dcc2afc55f1475 0x1e2c142838b0676 0x109c4a38a370eaa) (w 0x22f61f689469053 0x125c46bc13f07ed 0x373a493c2c111e7 0x19da4a2c7f513da))) (q (q (w 0x12442d8494f869a 0x251425f864d02ea 0xcfc5e487071c8e 0x35c08a8afd0dc2) (w 0x1d5414483d708d2 0x542d18935128e 0x254621383af100a 0x109c6618afd0db5)) (q (w 0x1d544a346db9e8a 0xcca36dc9510db6 0xe2c65a82e1139e 0x254c01c87550512) (w 0x3a40a78ed9128e 0x249c36d81f10872 0x93451346db884e 0x18dc5d9492781de)))) (q (q (q (w 0x16d400781f7130e 0x12fc26d84d5143a 0x254613a875316e6 0x20c44198c9b0ced) (w 0x2abc23481e9093e 0x25444bf8745008e 0x3bc63c88f1124e 0x5434c893512b6)) (q (w 0x249e36d8a371e82 0x208c728859f03c9 0x7dc1db81711a5e 0x2dcc26d84d5001e) (w 0x79649782750ea6 0x79407789511dd1 0x249c4148947050a 0x1b6c7a08a3703ea))) (q (q (w 0x5441385a3092e 0xd6c7de41e5884e 0x16943af8c708b3f 0x2bac74088311066) (w 0x98c2348b8f11e2 0x262c4ad874101de 0x1b6e0f280150d32 0x2aa462d84cd1d19)) (q (w 0x2bac1e287df0742 0x3f1429f475f81de 0x9341998d9b05ee 0x3bc3318c430ebe) (w 0xe2c733800f016e 0x3fc45bf475f84ea 0x20cc22d8e510836 0xedc0b88d2f0ebe))))) (q (q (q (q (w 0x9d41c58e67001e 0x1d7e34c80ef11e2 0x191c3688d5511e9 0x39fc62d8c71099a) (w 0x3bc41984911552 0x5d441184690c22 0x23c43af88fb0c9a 0x256c0778ee91316)) (q (w 0x1a6424b8a37128e 0x1b6c0f28427002a 0x3dd2248c1f51e82 0x7da323c079051a) (w 0x3e2236dce0900fa 0x6bc0d5807d00e6 0x5c4323800e8ebf 0xebc57e875f02da))) (q (q (w 0x3e344b0464784ea 0x20a61d781031c12 0x191e24884270c8d 0x3c17b80790671) (w 0x249e13a853f1c86 0x191c32686551a5e 0x191e2488427002a 0x14fc32681750ebd)) (q (w 0x24be13a83af15fa 0x5432387850f1a 0x387a323c491084e 0x311438949519042) (w 0x191e32389348e27 0x14fc17c86551f79 0x257e7388e510836 0x6ac04586550101)))) (w 0x108c1ad81cf0926 0xebc1eb87e5083e 0x234045849292d3 0x9838102))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8117522257818525302825),(3,222653386473476),(10,123153825833025),(16,3136275280045185146885),(26,108312969625746),(39,62870636594534725597626501),(51,292768062317428753),(52,1837536273637007380),(68,222654191878160),(86,574473397201542202150809305240),(87,12819243169),(93,139653010686105),(99,46730989215763),(100,9003002016999425630355),(102,14362566807),(103,117659757953175),(105,117661972979867),(125,25388696716618210033680388),(127,99516675203221),(143,7822230224806176006290),(153,959369535638675603),(163,11601739810043865650508869130533966983889858797584),(177,8523427196877922590745),(180,1967616586453097127411857257381917),(197,1026937271796375576),(200,8191327264451435749417),(207,39216708723984610932953954258514305074),(222,69823149367323),(224,69823149383711),(230,4543804502870635766708869174321300),(231,1144019871287591073),(241,17044376592404),(242,8449180789645257449497),(250,98960409075741),(251,8043699253277296402579),(257,19344510362924130330935312),(258,954832944353476632),(259,29016581061176261829951504),(263,106114550341785),(282,653663775507530689626870317060),(285,14314997682363089100804),(290,11476992167),(291,75566940623001156505100451),(312,30224768984008544149979140),(314,102815948365981),(331,1026919682631073957),(333,1026919682362613907),(334,382838957232390169),(350,5071186779644338728026267014430883),(355,27204004159657835187290116),(358,4848080273700389191806966281101452),(378,8671001142324062691491),(388,9445777926760881848493),(401,6044306632224107511002792215199756),(402,340316931007193313763440874919893052563589),(403,486445391383437348),(405,3837377684774920298501),(407,1769961386357833749),(415,1062977070777671843),(421,4058752127208773902383),(445,56826413392396192471875724),(446,7121285482900595490973),(448,106114751733918),(449,11879653534),(470,8449455557607280443525),(478,454914145604182036),(479,2398355981898680090645),(523,604186074354943536047022768328),(525,855787295844155546),(528,572013783363862569),(533,382828510462550021),(537,102258675392541),(545,16443154532),(549,8707705475438841536675),(554,106115556016156),(555,274854729019146898384798203934),(559,21103969124767364490202929514598793232),(560,436884902009856031),(571,8523395679382683590806),(583,139650863194298),(584,6641399870421721391129),(605,77681601432501593035702313),(611,73751411787513495148462213),(629,1067478470241067140),(654,499958389288804420),(660,8560226109437932273733),(665,92919941062758),(667,490950639540076588),(674,8781713152306354454697),(685,619035913036677177452637946002),(687,116561655931021),(694,65289927305007551975243835),(713,8052418699641302172941567645597700),(719,557139515646002935214990639244),(723,609136625549358389139276808251),(724,3837377677628765667349),(729,445906946349367316),(732,8560320693827207323812),(740,990910679573102740),(744,382835107532316680),(753,1044961021390299300),(756,8191327264457341788313),(759,1044961020786090153),(771,11342651444),(784,382851052397142045),(792,1035951623917723847),(793,102258943959085),(803,463041865420286391952852877337),(813,123160135106716),(815,995415378645057565),(816,17248010336),(825,2576103723798637118055018379018249),(827,237713202667162534831567568912),(845,981896881502994476),(846,55529364168749),(847,609131789255712062669834403893),(876,1765446791144415257),(877,66498963701488990584733843),(898,8707903660212067082409),(901,1062977070777794724),(905,2251582694259652187147698866126864),(916,1071984270166769830),(918,4161183766),(923,60480052568105),(943,544750443698973227946163257492),(944,1022374296796299300),(967,8560320691627646886052),(990,9408938480160462266546),(1042,382838957232463877),(1044,4564086911265324832126876584722579),(1058,1153061708313116862),(1059,463918596079820825),(1066,486445941139071012),(1067,213862125879372),(1068,216056316706820),(1069,27202085455049552476389380),(1070,218255339962372),(1071,220454363217924),(1072,220459195646028),(1073,217706389553168),(1074,11879686302),(1075,224853215133712),(1078,3252489),(1079,3350793),(1081,3219725),(1082,213858098855952),(1083,215507366297616),(1084,66469431937915231688546673384946548754),(1085,220455168622608),(1086,215511124738119),(1087,3763523139640452431888),(1088,38083524784860919274651664),(1089,4949472510447811757483962417119432),(1090,3252501),(1091,3800452665382795550758),(1093,3252503),(1095,3219739),(1098,3350811),(1099,29015916919841163728584720),(1100,571992889824190493),(1102,3219749),(1104,162180246945796),(1106,3219755),(1109,17114718310),(1112,3285297),(1115,3219773),(1118,12147957800),(1121,121506639339669),(1122,1148524020402225309),(1124,3252549),(1126,3252551),(1127,3285319),(1128,2679079),(1130,12953460894),(1131,12886278169),(1132,217710416576588),(1133,70126220825193096992505881),(1134,3187039),(1135,224307486343244),(1139,119989724735716801053401106),(1140,240188176051341563911030865924),(1141,3187055),(1142,3219805),(1143,216061149134924),(1144,4686026990258655297556),(1145,11274821657),(1148,1010192623511919282263966466076),(1149,15906586797),(1153,12550824068),(1155,797232803167412382),(1158,986391133604241540),(1161,990909029164671124),(1162,1130522268021514388),(1165,465518653890705165458709717090),(1166,7121285481251126616208),(1167,7859155233203050152083),(1171,4787188469981076264241857754800274),(1175,4746640981934322918717811839967260),(1177,58034195162549096368570388),(1181,53332622581777),(1182,26296424198085847904550916),(1186,1130537662258159803),(1188,3837377684775725506565),(1189,97318120980524),(1190,74357498236005667501834405),(1191,2251585179208002548067779068723216),(1192,8670816494189718904986),(1198,999917878961922110),(1199,4564012634862967695794086197018764),(1200,68008977214817165452148883),(1204,23203847587831016968027387117506763423916470935684),(1206,103915996004396),(1208,292768063659704337),(1210,13422633001),(1212,436884902143959057),(1214,126457260343401),(1217,76774316681907169450369156),(1224,8449599696438547857609),(1225,51682885484566),(1226,53332152950815),(1227,47834259308569),(1228,6644285478),(1229,495453140528119849),(1230,68916151253383460843855930),(1231,99517145063570),(1232,123706736386205),(1233,1807988108998335512592),(1234,224852409729028),(1235,9445804950009054306449),(1236,97311141642300),(1237,3911115109376611991556),(1238,262473817026242664836754456580),(1239,105565935583377),(1240,4026966036),(1241,1697253593662491852804),(1242,1026915284316102803),(1243,3984965149814423920681),(1244,486445391383207977),(1245,75566940623001157109244051),(1246,436884902144024605),(1247,9445746397716004733073),(1248,436884902144081945),(1249,581889249377378466800635969682),(1250,32989308690452),(1251,454896551270432809),(1252,1099005318040756393),(1253,1044961022799421613),(1254,56629009989673),(1255,15436439719),(1256,454896551270432813),(1257,270245118056177705),(1258,71333523232275341860118673),(1259,70125409069397757016703121),(1260,495453140527923222),(1261,7859159751647963676829),(1262,21762362033678585266511876),(1263,75318694191126),(1264,9003002018649833939091),(1265,9076798002144061595846),(1266,8634089657920746111004),(1267,77379812776014148785176721),(1268,495453140528414761),(1269,9076798002144061595798),(1270,1099004218328064201),(1271,4706091024657616154098538686439546),(1272,292766964349378585),(1273,10403119255),(1274,12148170884),(1275,9076870067985375895718),(1276,436900846606229533),(1277,9076770979996407218326),(1279,192971404951628),(1280,3911115109377417396240),(1281,69827176415291),(1282,1004422574141300882),(1283,9445804950007913652393),(1284,16443154516),(1285,9445804952208547520681),(1286,8707894651364685938852),(1287,69219378967641615043338372),(1288,56631627382820),(1289,3837377677625946873861),(1290,436895897662758932),(1291,69218419556783805007446152),(1292,9039706321523815121043),(1293,9408839395470833500310),(1294,47834460618772),(1295,9003002020299303198868),(1296,486444290798067748),(1297,106115691405456),(1298,4161183782),(1299,3557064724),(1300,70124191579785292424700040),(1301,8560320698775009566884),(1302,1112493574183149722),(1303,8523368657784919367830),(1304,73751411787513495148585108),(1305,9003074085041173471428),(1306,75564800543957035869487248),(1307,98967589756989),(1308,9002970490153102155909),(1310,1022438076189417620),(1311,97318390276254),(1312,9224218816401005355167),(1313,572024229395619902),(1314,16845856894),(1316,6936818042711979860031),(1318,9445881521098324631742),(1319,140200551866512),(1320,67102393593621030745907350),(1321,9224227823600461521050),(1322,414377899526176806),(1323,172883715272957970601425180759861584084996),(1324,314468205850253739165141688342),(1325,9003074084491283210404),(1326,8707908163813708046537),(1327,9002970490152766570589),(1328,8523309078),(1329,69825297104947),(1330,4685752250888431747114),(1331,382843355748802580),(1332,468414498119122961),(1333,51682885672982),(1334,19647000130797662296588317),(1335,499958389490360388),(1336,35738288791561),(1338,59380540940324),(1339,35738087759908),(1340,8449581680390569140357),(1341,8707921674611717644457),(1342,1099007517265797316),(1343,9003074084491282948259),(1344,90713736257586),(1345,9076811514592278274246),(1346,1108014716520554694),(1347,8560320698775009304709),(1348,1040457422299799716),(1349,73752924596188818204934349),(1350,463910896545333256),(1351,468430989316923428),(1352,463926290177925156),(1353,1040457422434017446),(1354,32439150157865),(1355,554002134774620196),(1356,73753035317191153861034117),(1357,328785314464317460),(1358,119859250946199),(1359,128655344099495),(1360,9261256435132012273865),(1361,71334187369106840803901597),(1362,486445941138989091),(1363,9445795929614049476777),(1365,73753182900152593737392292),(1366,9261328500421825994916),(1368,3578997135614385790996),(1369,454914145604149268),(1370,1004356049392238624),(1371,3837377677627759034388),(1372,1842025578270933025),(1373,3726679198787327926301),(1374,436884899660742676),(1375,752158315597078564),(1376,486445941273698372),(1377,50583374045252),(1378,292768064666312729),(1379,292768064599203865),(1380,3579051196402905620505),(1381,1099008066954502308),(1382,8449455562006669402260),(1383,50583374045204),(1384,436884902009765917),(1385,64987511238522682488291475),(1386,1004422576154566802),(1387,887266306096152584),(1388,4949452701291341344343970848227336),(1389,292766964148150304),(1390,60480052568134),(1391,436899746758762521),(1392,106114751766686),(1393,463926292795432998),(1394,47832916967449),(1395,463922444504834121),(1396,240180014621494573192085487634),(1397,414377898519330836),(1398,486445391383535689),(1399,55528894308372),(1400,1697253590914048327684),(1401,67626139820052),(1402,3800475185030400983044),(1403,454910297112125460),(1404,454911396825079828),(1405,83015275585556),(1406,99516675170332),(1407,534854479687616651637969551493),(1408,81915763957768),(1409,3837359656632314044433),(1410,9003002018100078518420),(1411,3557081110),(1412,3837377657284981891077),(1413,9002853380617992962196),(1414,9445800448059164459184),(1415,270245118056046617),(1416,414377898989232157),(1417,99517816127620),(1418,13745237680136),(1419,9039976579837957054662),(1420,47830433693704),(1421,12819161138),(1422,54432134520902),(1423,213857293451268),(1424,66497856833785376866992273),(1425,53332421566534),(1426,134705677983913),(1427,1040434329870999715),(1428,56826413396899792099238028),(1429,131403183644834),(1430,109957941469253),(1431,9224227824150620053674),(1432,129207650459860),(1433,47834460635158),(1434,454910295165779973),(1435,414379000178581533),(1436,4026966052),(1437,32988905971753),(1438,574469467897426504574728577106),(1439,8560284664479895593158),(1440,9076793500193768792262),(1441,131400163344446),(1442,131404458352762),(1443,995412078834753689),(1444,131407546130650),(1445,9445777922363506688176),(1446,9076798002144061104275),(1447,9224218816401005428799),(1448,8560262142083443769353),(1449,55529364168745),(1450,46733271146525),(1451,9445602264933595480097),(1452,62870636635070970534658181),(1453,986391685037916307),(1454,9445602263833278414911),(1455,1153052360249286801),(1456,463042169349179571497212215443),(1457,8154447273364238590130),(1458,56629010014249),(1459,1067476271821963476),(1460,436884902143959069),(1461,7969714099905477402633),(1463,8781690636508180324518),(1464,29319919527919614859747397),(1465,1044961020786090148),(1466,3837377681477190885412),(1467,38387305910397901178519568),(1468,292768063659679761),(1469,414377898519330841),(1470,1153052361323290800),(1471,65893984296366659362726035),(1472,8670825501388973645981),(1473,8154384221869138354346),(1475,108308070047826),(1476,8744815141316982169778),(1477,9224227824150619988131),(1478,9445881507354093740233),(1479,31435797935126603150729241),(1480,8449410519962276364451),(1481,382838957232504857),(1482,9408965512754617630815),(1483,468430988847120392),(1484,3726625148994528288776),(1485,963872578731188247),(1486,1112518865702125732),(1487,47832111562777),(1488,51682885648409),(1489,51682885672985),(1490,8781695141208057897161),(1491,31433584114150981452881941),(1492,207986319528567087866688217092),(1493,218256615301124),(1494,7416383839136856023180),(1495,619044377030187124733630783666),(1496,8191327264458147430550),(1498,8191345281055680061594),(1499,9039760383413524512922),(1500,126455716839591),(1501,192967377928208),(1502,9408852908468805566609),(1503,9445602264932790042685),(1504,56523776100114064710279313),(1505,69826370846758),(1506,3959808041),(1507,3726571101399275610120),(1508,604184865318429938479321612420),(1509,468399103009906696),(1510,2109482025776053550564852486963204),(1511,414377899861377029),(1512,1512808668175089664004),(1513,633902378359595103555808649241),(1514,3837283095438648746009),(1515,4685738729641907191812),(1516,69823149514799),(1518,33549388792942766262992900),(1519,414377897445457925),(1520,14499420087654270763012),(1521,29017724939451167515303954),(1522,3947882487940049682474),(1523,174275680256016),(1524,3837251568591855493145),(1525,10404391516031340994578),(1526,50583239565331),(1527,3837107435809445978117),(1528,13904159711722260886880260),(1529,436871705521192977),(1530,38387305919409498479771664),(1531,292768064666329113),(1532,35738087694377),(1533,3837377677628094578708),(1534,3726625148992582090772),(1535,463926291855884326),(1536,56631627399209),(1537,3763460089245669244944),(1538,38387305919409498815537198),(1539,1837526928593756245),(1540,2693409303788806881289),(1541,887266307975430180),(1542,73753035317191153861173381),(1543,35738154917936),(1544,47833453600787),(1545,436895898602283033),(1546,185269991129092),(1547,29017208385583305726230532),(1548,3911115112128210075664),(1549,486445391383273513),(1550,490950639540117548),(1551,270245117720600596),(1552,436896998315237401),(1553,103915995889692),(1554,574457377200226675850953826324),(1555,40878588658345829868817308748528033828),(1556,53332421550100),(1557,125909316288644),(1559,69825297129531),(1560,3837283095438648811537),(1561,468400752545832995),(1562,118780688402291256329404434),(1563,302088805383567908729929359381),(1564,69825498406943),(1565,69827175915551),(1566,16617074066030635161703377755932065796),(1567,842268248611373188),(1568,9003074083389556687011),(1569,52232909922324),(1570,427877700808679444),(1571,292768063391211537),(1572,2576168109073645564602134200680478),(1573,1318505194875684202045080468602896),(1574,1148541615003574297),(1575,105784551419031454325391380),(1576,572024230066503727),(1577,14905257468874591666192),(1578,572024226845114394),(1579,1783461189653897241),(1580,125906229436460),(1581,46734747738132),(1582,56629211389993),(1583,25389397796478001650769924),(1584,15952662988800791394222791386573471753),(1585,468430990793293859),(1586,572010485097603104),(1587,3837251552646923583513),(1588,454910297112158237),(1589,9113754549483296104617),(1590,257511175503540295367609491477),(1591,468400752277372933),(1593,53330676506653),(1594,609140252437497739804618801284),(1595,3837377677625946963973),(1596,292756517445337105),(1597,815240603533222034),(1598,571992890830872617),(1599,31434395815928970195705864),(1600,215512802385936),(1601,3726688208735562776580),(1602,1153061708850094302),(1603,9445746397716005068960),(1604,184663529318678545),(1605,9445746397716005101728),(1606,3837125451857222836232),(1607,18740195085618399397675012),(1608,3959676953),(1609,17249067072),(1610,69827176546363),(1611,2287621467663019147268),(1612,11275534401),(1614,436865108451442708),(1615,38386973706849695631048708),(1616,3837386685926659637270),(1617,486447590608248900),(1618,9445602263832203878449),(1620,48518931464351934650942240337627774980),(1621,499956736397221924),(1622,549493036313624595),(1623,53332488216599),(1624,481942341511651369),(1625,46733808017427),(1626,127008962420909),(1627,81919455436868),(1628,217707530641424),(1629,549500184615862322),(1630,9002826354621578190995),(1631,125906229436562),(1632,2693517391279308349460),(1633,1044961019779457187),(1634,3984965149814021595204),(1635,1044961020786155693),(1636,131402915176610),(1637,121332028157284468087580712964),(1638,31132533304916735999418393),(1639,572024230268117079),(1640,77378373754329416902901917),(1641,9445602264932588716189),(1642,69827176415297),(1643,468430989316923400),(1644,1022435876964696212),(1645,70126147119328882098208916),(1646,7859155248048000762009),(1647,47832916869145),(1648,26374201348),(1649,119687567279481713177509904),(1650,1058448727910678691),(1651,3911101602428839280644),(1652,3837377671030823256069),(1653,32439150026772),(1654,32439150026777),(1655,184665178854596613),(1656,14462706768784740909078),(1657,604183656060523895077528502472),(1658,4990007617582793082266799927664660),(1659,4381515518200931344485162485579785),(1660,179777265418316),(1663,12483289211),(1664,128654404575399),(1665,9224227824150619857043),(1666,9224227823599924519044),(1667,454892702778163205),(1668,8707854107422362206348),(1669,3173164278886158188548),(1670,257522661147534504764931063812),(1671,25993749967277377359855620),(1672,574473397201542202150675054745),(1673,53330676514847),(1674,5071142201107727433211534411808914),(1675,73752334255334215747051668),(1676,9003002018649834152084),(1677,436899745752399889),(1678,8707908163813372436644),(1679,4685972947612547407904),(1680,130299040931876),(1681,572010485164728400),(1682,4058752127208774099017),(1684,109407715909654),(1685,3578997142212260896793),(1686,572010484828979225),(1687,8302030231502895423635),(1688,69826371108955),(1689,4058752127208035762198),(1690,10256772556582583205911),(1691,4686026979260921790480),(1692,9003002018649968648388),(1693,9002853380617992831013),(1694,51682885673030),(1695,22971287808256118655918084),(1696,122602056712224),(1697,3837161484503136673800),(1698,69823915664425224804671636),(1699,74356907868128918665101461),(1700,9002857884217955745829),(1701,465521676315952699018382164108),(1702,465521676315952699018717667461),(1703,9003002017000365129797),(1704,38387305887873854989656080),(1705,3984965149812410720297),(1707,3984965149811873849380),(1708,148568824678609120487421378564),(1709,32040113316027771239383056),(1710,75869098223371226216620180),(1711,436884902009708561),(1712,32040113293503725050495021),(1713,328789163828871193),(1714,125909316518055),(1715,74357498236005667500965941),(1716,69823350874150),(1717,216056585175044),(1718,3800484182883068878873),(1719,14646867932857311076356),(1720,1769961385082691605),(1721,14499523666597409636360),(1722,47833453936665),(1723,229708871776731140),(1724,463918595274227737),(1725,4990007617582793113798049062600742),(1726,5192901043400146058468975651070125),(1727,609131789255712101704511185042),(1728,1512808670923533189124),(1729,14462814860124271362078),(1730,463922444504735766),(1731,9445804952208480247977),(1732,414379000178384921),(1733,10847144907794660253733),(1734,53332622319625),(1735,9408965512754617917662),(1736,1148555359906701527),(1737,8523427196332261351593),(1738,8523427204579470934178),(1739,465517444485211665817465389188),(1740,106114550341789),(1741,7564011842069960360093),(1742,109407715909717),(1743,1108014716520554662),(1744,129208120172745),(1745,91882088771732427979923472),(1746,14647169687227289714692),(1747,3837377668281373466660),(1748,1787962040972025885),(1749,454917992216961065),(1750,468430992672432175),(1751,3726625148993857298452),(1752,14610258206123582955552),(1753,7416383844085396471847),(1754,436895897126084637),(1755,436895897461628957),(1756,25390246441303525124358148),(1757,73752408055826257269694612),(1758,436893148413927445),(1759,572015983125479474),(1760,572010485097168925),(1761,454892702778368029),(1762,3984965149813551693844),(1763,454892702174224403),(1764,604169449632423241467047379092),(1765,8670816488142069334179),(1766,8338788606713825362083),(1767,16845996219),(1768,1031417234474549380),(1769,125905424130194),(1770,105557210341405),(1771,954846687443263509),(1772,1026937276964839561),(1773,1108014716453175462),(1774,9445881518899301408958),(1775,328791912003870725),(1776,8117526769666905841817),(1777,3578997148809330630676),(1778,1148555360443310255),(1779,114905475432540),(1780,5071181815188910778404036479852698),(1781,66498890031626628634001540),(1782,14315110302044345597968),(1783,631424986976067842369496899746),(1784,572024229798092847),(1785,14646953510047129419780),(1786,98967589724219),(1787,8560320691625230835845),(1788,604183655912936430039030988932),(1789,128657693253660),(1790,56825417187140972093513861),(1791,75566165760667020611002522),(1792,8707908163812029923461),(1793,572010484829044798),(1794,32040260867454665727688722),(1795,3837359656632179630088),(1797,436900845800628241),(1798,436899746289295377),(1799,9076870068535265927331),(1800,73752592536779443454361757),(1801,117108861280405),(1802,454914145604149284),(1803,572010485164548127),(1804,463918595274252313),(1805,436896994557108244),(1806,8449581680390569533588),(1808,463926292661215268),(1809,32040113307019470459617296),(1810,75564874335441879278411949),(1812,842262201297494148),(1813,1112518866104737967),(1814,40546159957512831434937174097583816868),(1815,17114816716),(1816,3837359656632313913361),(1817,8707894644217054699668),(1818,71335183677956398759051412),(1819,8191345281055680061597),(1820,129208119943341),(1821,66499000599488434212601996),(1822,73753109045613507321766036),(1823,56628405936150),(1824,572013783833624617),(1825,99517413499026),(1826,130307497607372),(1827,15906676954),(1828,1787958191875989522),(1829,328785314934104086),(1830,66498041368780108037496965),(1831,70729687574825176061591709),(1832,8080529691580627828893),(1833,69825498669118),(1834,9445804952204789227685),(1835,1099007517265797284),(1836,1053966022695665821),(1837,99516071190556),(1838,8670839012738215592111),(1839,201763470950416),(1840,184665178586136593),(1841,436871705521209361),(1842,69827176415279),(1843,71333560125763489614766213),(1844,73752924452054386326397076),(1845,454896551270391828),(1846,3984965149813551734804),(1847,486444290798067732),(1848,1058449279075770522),(1849,64382863906313925882445964),(1850,1153052362061488304),(1851,1148553157863235759),(1852,8449599694786998206597),(1853,7121289991997915218074),(1854,3837377677625947004933),(1855,414377900465627161),(1857,71335072952453208495915140),(1859,8523309094),(1860,73752444958323253211013275),(1861,130307497607341),(1862,237712598388855278441920086020),(1863,47832916992025),(1864,8043627187986475761804),(1865,33551602663467881345884206),(1866,69219046800125506727731340),(1867,465521978473571079637641101456),(1868,71334482607099957166186636),(1869,2550341651),(1870,864796143493824639),(1871,14462540114705189806110),(1872,1783486482649661516),(1873,27490341003283),(1874,3837377660033761067016),(1875,69825901060137),(1876,1067481769849749549),(1877,9076798001594171441305),(1878,31435871780660140518457367),(1879,56629009915926),(1880,1769984480800096332),(1881,1031427131153162388),(1882,21762361988639290457923588),(1883,3726467505962992566307),(1884,117112149655684),(1885,1031441426817654949),(1886,65300272639490241651902877536354508816),(1887,3984965149811403989012),(1888,436900844995321877),(1889,15113085513316993524170756),(1890,66497856833785376934142085),(1891,10404346509172259651611),(1892,463922444504809545),(1893,29140078272532),(1894,35738087718957),(1895,756640475553046560),(1896,128657692196892),(1897,53332622811168),(1898,8449599696438547783828),(1899,129205166456876),(1900,15906676780),(1901,121510733455388),(1902,382835108740366361),(1903,8302034752697527656605),(1904,1031445275377049801),(1905,74357940935343790536409266),(1906,9003002018649834406021),(1907,4706063786954326470570747131904133),(1908,105563585749045),(1909,1044961021390069893),(1910,105564659490869),(1911,1040457422299799725),(1912,866596112242180292797012377630),(1913,15053110669932885622814),(1914,140204578652364),(1915,9408947490659057287334),(1916,95668787273893),(1917,283744370790965256),(1918,8117540287063193231493),(1919,1148555359436939479),(1920,77379812740001846319915153),(1921,75566940623002805772632227),(1922,1053968221517553861),(1923,125357748199465),(1924,85766001090613),(1925,9224371956933029716122),(1926,604185469892033728732838142116),(1927,9408965512754416566462),(1928,105565599014965),(1929,905319193217540233),(1930,9445804952208547651729),(1931,1153052362330144913),(1932,95668317429913),(1933,941309501624582152),(1934,8707894651364685750405),(1935,572010483352567833),(1936,9408695264887715373203),(1937,1148548761561784510),(1938,9445795942808658911377),(1939,68009641365157813406564492),(1940,71032841529075849917472932),(1941,7969700589106730508421),(1942,21762140645721505917902852),(1943,66498484090639526938181777),(1944,9002853380617993003156),(1945,240188780772613882345525837848),(1946,117110136389781),(1947,382841706011459613),(1948,69218567076679453313663109),(1949,8191345281055881388189),(1950,89070979195029),(1951,38387896255756103330775116),(1952,102266661511229),(1953,46732801245209),(1954,102266124640317),(1955,94569274810417),(1956,3837386673830354034724),(1958,436884901003075613),(1959,382841704400756758),(1960,125357748953229),(1961,572010484829167686),(1962,499958389490360356),(1963,14499618276828831719456),(1965,8560081976655523119113),(1966,117656267792479),(1967,8560081976655387877385),(1968,3579091706258489786385),(1969,292768063659778077),(1970,292768064196681769),(1971,14647169704821623529523),(1972,29015916919841163728584713),(1973,14610109570293113913372),(1974,436896998315434013),(1975,31435650401693764931584017),(1977,119311307055190),(1979,8449455557607683244172),(1980,1062977069368344687),(1981,85768417288277),(1982,761197407736316041),(1983,4686026994657910317094),(1984,14647039075689861029892),(1985,102263104741439),(1986,8265006132368407511192),(1988,61662153618388800360366224),(1989,240188176051341563911299342356),(1991,292758717542432797),(1992,32946327961800136819097604),(1993,8449581680390435315910),(1994,56826413320329801267052684),(1995,103916399665196),(1996,3726656680789190975524),(1997,117108257234972),(1998,31435650401695414199042065),(1999,423386199232077855),(2000,8560262138234951311496),(2001,69218973125754597615673497),(2002,959355791340642450),(2003,604183655912936430039031128212),(2004,463926292795433001),(2005,292768063391244305),(2006,968376734759198867),(2007,73752924452054386326274194),(2008,3800470659438259503139),(2009,1787966988774432805),(2010,314468205850267247214774861862),(2011,14462634679850527547410),(2012,3837251556495415623705),(2013,126459139874987),(2015,8781695141208057897032),(2016,31739131955413126791725489957255676049),(2017,9002853380617992831109),(2019,463926291318808617),(2020,46733271146521),(2021,1067479570826682530),(2022,117653918883908),(2023,2150170652287019151859979508678672),(2024,216058195787780),(2025,32988905766931),(2026,46733271146515),(2027,103916399665180),(2028,8154420250116200046739),(2029,69218973125754595669475481),(2030,73752592536779443454517410),(2031,68916889258320926084333709),(2032,99516876472364),(2033,9445777915215808430253),(2034,66498779238544706290942085),(2035,4746554321295832729616759357997213),(2036,9261319493223376789691),(2037,9003056068993060806852),(2038,3542139695506580029456),(2039,959369537115160733),(2042,102816351010948),(2043,47832917041177),(2044,75566608541054540822495386),(2045,972895729025278014),(2046,238708374248824851),(2047,73752998414692509659340981),(2048,1053962173867958469),(2049,8449581680389965389993),(2050,864790645868634264),(2051,3800308529850533150724),(2052,9445804936813304217769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481049,get4 s2481049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107a4fec8211ff1 0x373c046808b0926 0x28ee41384970102 0x116c14c82430835) (w 0x7843f284a907ae 0x195403a81ab146a 0x54160836f1476 0x79424883af084e)) (q (w 0x38844c6429992a6 0x15143e6897f0e9e 0x160405484230ee6 0x28ee0408dcf0a7e) (w 0xb742348b430f99 0x28d4106880f0706 0x19542bb80750356 0x2d6c12683af1476))) (q (q (w 0x544b48277001e 0x1e42407c497104e 0x251a2b2c9fd0aca 0x15944c58299101e) (w 0x109c0f28491075e 0x209c4c18e4e8533 0x253a407ce71075e 0x4840a483e703f6)) (q (w 0x3354418866303be 0xbe404881b308d2 0x1a6447884270836 0x4ac624494f802a) (w 0x1e641a6879707ce 0x19c33b47979062 0x3114621879700cf 0x1d44a7845b1066)))) (q (q (q (w 0x684478880f0a82 0x125c14c80d715fa 0x124432380150d32 0x132c4ff4299884e) (w 0x16d466a8c4f0b12 0x1a644788acf0b5e 0x28844bf4541802a 0xd9c18b830f0a8a)) (q (w 0x1f641a688308a8b 0xf8c1f38ce10db2 0x15042a284a90282 0xc0431b81b30eba) (w 0xd6c59581ab0122 0x107c2118a3508d2 0xfdc037807b1b9e 0xa640058011022a))) (q (q (w 0x5424b813f0aca 0x262c24883af084e 0xa66323895303ca 0x69c32a821d1f11) (w 0x19342cf4541835e 0x15166e7853f0846 0x26840a7833d18c1 0x151432a81ad03c2)) (q (w 0x257c22d8833188a 0x35c57e88f11ce2 0x5434c82990a82 0xa6624883af084e) (w 0x51c4188cab0ced 0x31b425488f103d2 0x97c16a804108d2 0x5434c874106de))))) (q (q (q (q (w 0x3a5c03a8e4e828f 0x150620e82f905fa 0x6c2249cdcd0925 0x393c32a89a10a82) (w 0x124c20e82f905fa 0xb843ac897e8927 0x26343bc835f15da 0xbec5928777083a)) (q (w 0x8c048853f0f46 0x1f9c1c1806f00f6 0x16045ac45418fca 0x12fc02c80368a8b) (w 0x1ccc57686ef12fe 0x1ddc4c687790d9e 0x2443d182fb164a 0x6c432a853f0a8a))) (q (q (w 0x15163f287e70706 0xc5c1878a751319 0x7844d084a9164a 0x124c00785410a8a) (w 0xf5c3f387e508d2 0x109c00a8827092e 0x124e4a3899f075e 0x1e5c4bf877d1cdd)) (q (w 0x160405a867700ba 0x310c34c88f10126 0x19dc0fd89708a8b 0x31142a28091067a) (w 0x664478846919aa 0xe0c24980d70326 0x262c4a98147128e 0xa640ba816d02e2)))) (q (q (q (w 0x12440f280150d32 0x92a0a3c9350c8e 0x24417682998566 0xf5c0d887e700e6) (w 0x2d2159c3b10502 0x286465e433d80ba 0x298400781210766 0x124e57e81a700f2)) (q (w 0x3114743834d00cd 0x14fc32681ab01ae 0x5434c84931b96 0x205423188331062) (w 0xa046cd838b12d6 0x3d14213849111e6 0x2f8c2054067828e 0xa7c091836505c6))) (q (q (w 0x2984648848f15ca 0x205441383a51d0e 0x124e4d0848f92d6 0x125c479838b00ce) (w 0x20cc7a280150d32 0x205423188310f26 0x242033c14712d6 0x352c007807302d6)) (q (w 0x123e1c5848f1a9a 0xcc417183a50815 0x19340b082b30332 0x123c6e5853f02de) (w 0x205441988310f26 0x1a64248896b08c6 0x366c1c58497002a 0x51c7a2842711e6)))))) (q (q (q (q (q (w 0x23cc1c5849300ce 0x3d1400a8699092e 0x118c41887931066 0x5be0a3896b102a) (w 0x2694265890b0f01 0xeac42a875d0de6 0x19540cf853f0fba 0x67e0b980b7060a)) (q (w 0x1f742bb8c0b0acd 0xb8c178840b0a7e 0x140ca89a1066e 0x21943a08e7d033e) (w 0x5cc0b5894711f6 0x5bc1268e430502 0x118c40a806702c2 0x4fc7a2898b12d6))) (q (q (w 0x79421380150b46 0x19e49a81470922 0x20c44198f551f9d 0x1d0455b84cb18f2) (w 0x204c29b86f0828f 0x132c0a387d51022 0x12a4165836d156e 0x3a40f8814f0872)) (q (w 0x794033898b0e82 0x20ca0a3c94708d2 0x8ea0b7c8310e26 0x316c42b84c5099a) (w 0x1f5c40888130b62 0x11a42548a7102de 0x3a40f8814f0582 0x19c21c81e51316)))) (q (q (q (w 0x23c422f4067828e 0xeac1728a64828f 0x79664186f2833f 0x174211dcfb30539) (w 0x356462b84ab0136 0x299c1d0801f0476 0x256c077829d1726 0x1e14493423b80ce)) (q (w 0x2bf449789610a7a 0x113414082751b36 0x5047e842b3926a 0xdac0a386d901da) (w 0x5434c82b312a6 0x7a40f084a3013e 0x19c23484a503e2 0x1b640768be08567))) (q (q (w 0xacc4a38c7d028e 0x128c04f80150d32 0x11a425281e903e2 0x23c40b742b380ce) (w 0x8ec077836d06d6 0x7c40f482b312b6 0x11a425184a5013e 0x5be03380150d32)) (q (w 0x2fac202423b9f06 0x3b442e888f0756 0x51c62b86d901ba 0x20544188833068a) (w 0x5bc00a869912d6 0x7a40f884a3013e 0x56033823b094a 0x3402033c6631745))))) (q (q (q (q (w 0x6403641478ee6 0x200200cc321063e 0x10742d08b2b0492 0x207c7288d031082) (w 0x5be4028bc880db 0x131a11dc29307ad 0x195479742b3822a 0xbf429f89a10122)) (q (w 0x18bc502431f85f2 0xcf61c1833c88bf 0x123e4d08655137d 0x211436387a91341) (w 0x1a0c248c5770caa 0xe447f144939096 0x18bc34844c78af2 0x207c4b5454583ae))) (q (q (w 0x212c52689868acb 0x2bec2f6459f8aca 0x1fec26a860f09f6 0x391c56587030e16) (w 0x4fc40282890eaa 0x1686405898b0a72 0x1e9437082bf1849 0x3c8c3de83670f52)) (q (w 0x395c22d853f0956 0xebc40282890eaa 0x7fc2d185a11316 0x142473645a19312) (w 0x1dec33d86a90ae2 0x28044d1890111c2 0x30a404d887b10ea 0x7fc00a84ab029e)))) (q (q (q (w 0xef631f83bc8a13 0x11944c485a10a12 0xfdc4ad82c108ce 0x167c4b58497027e) (w 0xab44c6450988b6 0x95c1808eb7164a 0x21dc42e8ce10462 0x254c4c5837310c6)) (q (w 0x267c1eb8d9b100a 0x21da2d0c53b05c6 0x198c1b985d19eae 0x1e8417b884912a6) (w 0x32642d0853f0eba 0x394479084ab083a 0x16861d78935089a 0x116c09f898903fe))) (q (q (w 0x256c23384651016 0x35c07480dd01da 0x261c2cf85650a12 0x142622e896b08b6) (w 0x24d4323c6551311 0x1c4e2c485ae8cef 0x210a3c0c2b31a09 0x15945e9479780ce)) (q (w 0x198c248480f88ba 0x242e4cf83f68923 0x339429f849114d5 0x273c48583d715fa) (w 0x11347908e51083a 0x116c24b813f0302 0x25ac1d785650256 0x1246407880908ba))))))) (q (q (q (q (q (q (w 0x1244407cf4f1269 0x3262248c12b1096 0x113479083d7133e 0x3d3c55e893501ae) (w 0x4ac22d813f1312 0x124422e896b075e 0x58406385a08923 0x4fc0c0844d083e)) (q (w 0x1594233846508b6 0x7fc22e896b075e 0x52406b80ed101e 0x1e5c425898903fe) (w 0x11742b2812b08b6 0x14244ad84910fc6 0x1ec7c281b0889b 0x9240078afd0602))) (q (q (w 0xebc3c044918302 0x168600b85b08a13 0x21642c28781829e 0x8c440080c701ae) (w 0x2cac248816107ae 0x3c84284841f1216 0x25ac43b83af083a 0x4fc22e846508ce)) (q (w 0x1a9c31b845b092e 0x1e84048853f0126 0x198c52689890f52 0x2104421868d0d12) (w 0x109c22d89871016 0x1e0442c44918936 0x1da411887d71ae2 0x1104182877b1656)))) (q (q (q (w 0x21dc50088b70da2 0x3b4c35380930c72 0xd740b08091018e 0x25ac20e841f05c6) (w 0x116c22e846508ce 0x262c3c9849b084e 0x1a3424887eb100a 0x210c42089890cc6)) (q (w 0x256c226845b149a 0x12460c089871016 0x24c2c285a115e1 0xbe412480911002) (w 0x2bf40a4814f0462 0x242c0b683d701ae 0xebc20e8f21083e 0x4fc22e846512d6))) (q (q (w 0x14260c0845b092e 0x1686405849b084e 0x1ccc39f8fbf1319 0x3f9c18047818e62) (w 0x24c0468a010eba 0x3c2a081b1045e 0x20144c5818115fa 0xe0c4cf87eb1ca2)) (q (w 0x1e5e13586f08a83 0x21dc368877b10b2 0x254c04880931402 0x203e11882f305f2) (w 0xfda45bcd81059d 0x18e43c0880f0a82 0x262476986a70c6e 0x4fc42486630d06))))) (q (q (q (q (w 0x20144c587e71016 0x31c0b68f21083a 0x1fac22d841f02c2 0x263423b897e8a83) (w 0x13340a78a11007a 0x8c442c8d7104d6 0x22d422083051656 0x244049887510ee)) (q (w 0x31c2a0883b06ba 0x107c0b0816d13e6 0x1194233896b083a 0x116c24b813f08ba) (w 0x1fac0c0849b084e 0x1684402898b0fd2 0x256c22689870922 0x19ec04e8bba8923))) (q (q (w 0x150661489f90d56 0x24d4216845b0b3d 0x53a2d0c44d0922 0x5423284670a82) (w 0x16844c4864101d2 0x113424d8491126a 0x150622e85648923 0x242c1eb44918922)) (q (w 0x25ac0a48f2101ae 0x142422e812b0fe6 0x109c22d8497027e 0x1ec79345098936) (w 0x1dcc00789a11c9e 0x21240b6831f06ba 0x107c7908e5101ae 0x25ac0a48663083a)))) (q (q (q (w 0x116c22e812b1746 0x109c28487eb0fc6 0x4ac7a745658936 0x24d22b2c565126a) (w 0x15944c48c130a12 0x211c4bf45098b0e 0x1edc3dd898d0a5a 0xe442188490f4a)) (q (w 0x265c0a6866309da 0x18242c3812b1746 0x1f8c2e985a3027e 0x126c22d85650a12) (w 0x1504248895b089a 0x124680283d6889b 0xfca284c9c91319 0x150624b83f3827e))) (q (q (w 0x113622685658776 0x21942bc83251545 0xbbc0488e5111f6 0xc9620f816d083a) (w 0x27722d0c2691aad 0x14a2304c09b06de 0x11344c745298072 0x167c4c4444d802a)) (q (w 0x167e22684a503fe 0x193424787a10a7d 0x322a247c9a1137e 0x123c41f480f8caa) (w 0x293c4058683091f 0x7fc24489871312 0x20ee49a844d094a 0x2622423c44d1381)))))) (q (q (q (q (q (w 0x12940ff890b9096 0x167e2cf844d1076 0x203c4f28f0b0a7d 0x1a0c41f89310f42) (w 0x26bc048483b9016 0x20ec526836303aa 0x12940f0884b1b22 0x125c4b1884712ca)) (q (w 0x203a2cfc59f089a 0x1a0c25281e11096 0x27044b1893112ca 0x11342cf881f1c5e) (w 0x20ee22684a48b3f 0x16ba423c59b1bfd 0x10140b28ec70c32 0x1b64433888f00d2))) (q (q (w 0x48c0a0834103f6 0xf8464884a50946 0x1a61d2844d07c6 0x29346ee84931de9) (w 0x211c29f44939016 0x12344d081d5101e 0x202c41f83630f42 0x167a246c4930d06)) (q (w 0x182c362406980d2 0x1d644d34493990e 0x7fc75e86d88b3f 0xe9c1a081e903f6) (w 0x2b941f384a50946 0x1a4095844d14d6 0x1e243a987c880d3 0x7ee6b88c3483d3)))) (q (q (q (w 0x258479084891341 0x9d4159800f0206 0x123c5274619875e 0x207c41f88430f52) (w 0x1b660e28678891f 0x203e0b88d2f1051 0x20a6021803d200d 0x2e32423c0ef1b5d)) (q (w 0x2c7e549279096 0x53a275c6f909d6 0x18c42f546f99052 0x286c2cd8b4a8c63) (w 0x25fc49385f90eb2 0x11347a781210df2 0x1be634180e903e2 0x1ce438c83dd1e9d))) (q (q (w 0x13ac3de48298fba 0x1743e98b4b0a5e 0x25fc49385f90eb2 0xe0c37c839b1052) (w 0x36443c9848b0b46 0x293c2c08eff131a 0x20ea275c81f149a 0x17c2034c06903e2)) (q (w 0x2bb44bf46318c62 0x94c75b46f99316 0x20a626686ee8f7b 0x18c63f487e30c61) (w 0x182a221c44312b5 0x20ee36386c50afa 0x263a493cc150ae1 0x1a6034892f802a))))) (q (q (q (q (w 0x24c60288283006d 0x340c06a848b0275 0x241c733494f82e2 0x107c00782ef02da) (w 0x241e13a8d03083a 0x145e50d85170be1 0x293a4afc683091d 0x1b424489a1177a)) (q (w 0x203c63d4961884e 0x18644b049659616 0x257c1d784270b46 0x34c400461980d2) (w 0x1f3a069c76d13fa 0x1a1c35780d30706 0x193429f8c850f42 0x167a069c4270caa))) (q (q (w 0x1b4527848f107a 0x1b64af83af084e 0x1b413a828112c9 0x257c06986190c16) (w 0x1a421385a3027e 0xd74424406d875e 0x1b2069c489083a 0x64c249406d9096)) (q (w 0x20ea247c80b145a 0x123c2448a4f1342 0x140c796448f9016 0x52c50e8093002e) (w 0xbe46ba80c70122 0x28b420e816102da 0x198c118848f1072 0x4fc06b8ba315fa)))) (q (q (q (w 0x604213844d0b46 0x202c4c3812b075e 0x29c527448f80d2 0x5c468181af0356) (w 0x109c24783d7133e 0x123e03482c1075e 0x66c57e8e710a7d 0x267a0cdc181084e)) (q (w 0x19340cd83d7129e 0x1fc4405848f0caa 0x1a4213813f00da 0x2bc2036c8f3075e) (w 0x16c400b895306d6 0x11342548abd029e 0x19ea0cdc98903fe 0x2d42b486a90256))) (q (q (w 0x293c0cc8193120a 0xd0420e842310ce 0x1f7c40083e10492 0x49c01c819b0b0a) (w 0x53c61483670136 0x2bf411884a9157a 0x109c226801501ae 0x26240ff83af0302)) (q (w 0x29c0d5419b80d2 0x2cc41804249835e 0x12245278249091f 0x267c0b88d030846) (w 0x168c0cd83d704ee 0xfdc03483af084e 0x35da0cdc497027e 0x12a40768a710682)))))))) (q (q (q (q (q (q (q (w 0x5344ca83e707c6 0x202c4c3812b157a 0x11344c481ff0336 0xa0465e800e8337) (w 0x1a421382b304ea 0x125c09f83f7075e 0x1b64ad806d0336 0x37bc20e419b87aa)) (q (w 0x261a159c7e30fd6 0x12fc2728ac30a2e 0x6c401b86370caa 0x293c09c806f00a2) (w 0x168c00782b30916 0x34c4d088050fd2 0x267c21387eb0fc6 0x1074728831e8927))) (q (q (w 0xc7c15a824a89cb 0x1fac3f38edf0c62 0xc7c3268248856b 0xf9c14f824b082a) (w 0x139415a89870256 0x124c74b808b0272 0x113409f899f0336 0x313406989a10fce)) (q (w 0x109c03687eb0fc6 0x2cac6c740d380d2 0x34c00681710846 0x1f8c3f58427189a) (w 0x30fa069c06900da 0x1a4213880f022a 0x1cc72c81b08337 0x1a421380911342)))) (q (q (q (w 0x39440b682ef05ee 0x109c3f58a53083a 0x1b4069819b00d2 0x26841c48fc0856b) (w 0xad4244848b0122 0xa0403484270336 0x1bc2069c8f301a6 0x18e4641830f062e)) (q (w 0x3b4c4a9898b0f02 0x4433186910d4e 0x1f9c00782b31656 0x109c20e898903fe) (w 0x383a0cdc7eb00d2 0x26344bf87510f4a 0xc3c18b8a751442 0x66c159c9531316))) (q (q (w 0x107c0b0816d018e 0x1fac2138d031ca2 0x12a403688050fc6 0x1a44c481ff089a) (w 0x1b4c647419b81a6 0xdac37a87dd056b 0x254c4c5830f062e 0x1bc0288037097e)) (q (w 0x267c0078011022a 0x7fc22684a9100a 0x14604980691312 0x354211848f0399) (w 0x4fc028810302e2 0x1a421385a3092e 0x293c15987e90fd6 0x20143f1819b0912))))) (q (q (q (q (w 0x7fc22684a900da 0x3d1c06980691312 0x11344c481ff0952 0x1574483405181a6) (w 0x14fc04880791262 0xbbc17b8d0515fa 0x294c20e8e5102da 0x1fac0c08069084e)) (q (w 0x337c33d419b84ea 0x18441bb80870682 0x12a431b8b670d4e 0x22c446e84150ebe) (w 0x24c1c489d51782 0x2440ff88bb116a 0x122c4c4844115fa 0xb04140819b0912))) (q (q (w 0x109c22680150b46 0x1fac1fc818100d2 0x9d418280d300da 0x125c09f83f700a2) (w 0x325a028c56512b6 0x1232036c44d188e 0x113457289871096 0x14424b896b074a)) (q (w 0x59440b840a81a7 0x217444788ef046e 0x19ec07688ff11fa 0x24ec31f8639029e) (w 0x12a400a8d1b14e2 0x268a00ac1ff089a 0xd0464883050582 0x66e4b583a507c2)))) (q (q (q (w 0x66c4a3842b00d9 0xf8c2548123002a 0x7fc6488ae507c2 0x25ac1d280d31312) (w 0x1447a28181089a 0x16ac0f2401580d2 0x13aa028c63f0c72 0x261c3418eff0c62)) (q (w 0x212c49a81210256 0x5449a8f4f002a 0x34e3208f8a80db 0x7c4160806d1312) (w 0xfdc00a893501d2 0x24d2036c497027e 0x54036896b085a 0xa046cd401580d2))) (q (q (w 0x109c24b813f07ee 0x14fc034842d126a 0x206c7a08f4512d6 0x1a400a881f103a) (w 0x1a61b58608802b 0x24ba036c7a10eed 0x9b46d24015802a 0x73613483268337)) (q (w 0x26c2159cf051fd5 0x3d6c0a6431f81ce 0xa1426b8b72864f 0x193c71d43778eb2) (w 0x102e09589868713 0x2612215c7890fa5 0x119c5fb4441802a 0x123672f879c889b)))))) (q (q (q (q (q (w 0x3bea247c54f0641 0x98c16a44938372 0x13bc39c871a89cb 0x145e3a98fa089d7) (w 0x80a2a7c1c50e59 0x17dc744459f8936 0x186665f8a888c13 0x358a318cf4512ed)) (q (w 0x1445ba465584be 0x1cfc55b80e301ee 0x1d5418446f5898a 0x201c0838b0a8613) (w 0x176c0978c028f03 0x14f43c847a58bba 0x29642f047918a72 0x20e64048ef6901f))) (q (q (w 0x11d420183491061 0xbf617e841c8693 0x11d60fc84390955 0x113c6cc82ef1cf5) (w 0x212e5118b889077 0xe7c134842f0781 0x1fac23f8e249163 0x208440048b58fca)) (q (w 0x241e2bf87d091e7 0x28c2497c8211fd1 0x1cf47dc49318762 0x257e0768bce929f) (w 0x3e645fe80dd00a1 0x3b0a3a1c7431cfa 0x232a4b0c3a51922 0x300c27980411ae6)))) (q (q (q (w 0xa8415482a5038e 0x177c5d183e515ca 0x1bca4b2c12b0b0e 0x179427c49699f22) (w 0x25c60738e1a8bcb 0x32524c1c6631b09 0x11cc2b64997902a 0x268645182b08adb)) (q (w 0x256a4d3c2c51b15 0x2a1c6e849bf9e12 0x2f724e4cfdb0eae 0x299441880b90466) (w 0x6c2398a611d0e 0x70c09843498692 0x1442098c3e507c2 0x21dc2b58859007e))) (q (q (w 0x17b24eacb031402 0x2b5209ac59d026a 0x1d5c70049dd8c5e 0x2a0c34480ba93cb) (w 0x2aaa05dc59b0bce 0x36c7e949ff8dba 0x28664018d5c940b 0xf941a7812d13a9)) (q (w 0x1f7436b86d51332 0x13ac591871d0cd6 0x1d1415484ef110e 0x195c2698de0910f) (w 0x1d343cf87ca89a7 0x1aac05182d493ab 0x2ada50dc1fd0082 0xc6c6b140ed81da))))) (q (q (q (q (w 0x3a2c6204a31862e 0x291e60185e09477 0x3f92525cbcb1799 0x10dc2554a4d80f2) (w 0x190456f4a5383f2 0x79e0f386a694b3 0x1b4c15082e5047d 0x2996405884085cb)) (q (w 0x215c33d847918a1 0x134446388dd10ea 0x27409380170a86 0x2bcc3538a590a0e) (w 0x53c0a48a151852 0x21fa268c64101d2 0x7bc730487f8682 0x231e40a8a0283df))) (q (q (w 0x2972013c0270169 0x43c1eb48dd8ea6 0x29ce1ce8a809407 0x3442540cd5f1895) (w 0x1022541c4d70c06 0x17dc2e54aa9873e 0x180c7ed4aab8b2a 0x64e0c9883a955f)) (q (w 0xf1a0f3c64103cd 0x299e07b8a67003e 0xd2255ec6031f45 0x117c20f4349902a) (w 0x117a56ac00d076a 0x2cac20e841b076e 0x207c420884315aa 0x32e06589dc88bf)))) (q (q (q (w 0x522102c0150409 0x210a56ac12703d6 0x3ac6834adf909a 0x29d400f86ee95db) (w 0x2bee0fe8f6095e7 0x234627988d10561 0xa3e14786df1e51 0x358c546887f05a1)) (q (w 0x11c5cb487f808e 0xb3c04d82d09663 0x2d660cb841a9687 0x12925b3c45b15c9) (w 0xe1c1fa4b6d836e 0x1d543e94b73897a 0x1e0c3e44b85872a 0x120c40f8a64971b))) (q (q (w 0x1d1e3a3898c972f 0x1eb227dc70d09f5 0x1c3427e47ad8e1a 0x1b7636e898c89fb) (w 0x1ba2371c6e31319 0x1c844c646e98e1a 0x1c96392898c8e43 0x2632395c72b1319)) (q (w 0x1ca44c647278e4e 0x1cbe397898c8e53 0x273a15fc70d057d 0x1d344c649cf8e1a) (w 0x1d263a4898c8e9b 0x26323adc70d0eb5 0x1d2c4c647518ea2 0x1d3e3a7898c8e97))))))) (q (q (q (q (q (q (w 0x2632406c80d1319 0x1c7c4c648099012 0x1c8e391898c8e3f 0x2632372c6e51319) (w 0x1eac4c6479f8f3e 0x1e9e3d3898c8f57 0x263227bc4f71319 0xae44c642b7856e)) (q (w 0x28be517898c8573 0x2632549ca931319 0x29fc4c64a899512 0x2c5e58b898c94ff) (w 0x25f2382c7051319 0x2c944c6497d8e1a 0x58e0b1898c964b 0x26325d9cc271319))) (q (q (w 0x2b2c4c64a5b94b6 0x2eee6cf898c9597 0x26325decda11319 0x2e944c64bc19b2a) (w 0x2f266b3898c974b 0x26325e6cd931319 0x376c4c64bcf996a 0x27be4f7898c97a7)) (q (w 0x2632593cb271319 0x38e44c6447788ee 0x2f76777898c97b7 0x26325dcc70d1771) (w 0x361c4c64a339466 0x27de4fb898c97c3 0x26324a6c94d1319 0x383c4c64be39a8a)))) (q (q (q (w 0xaf638682bc97d7 0x263246dc8db1319 0x3ffc4c64a85950a 0x169e2d3898c97ef) (w 0x26325b7cb6f1319 0x18644c648399072 0x27fe4ff898c8c33 0x3eea4c6c9d51319)) (q (w 0x1214422470d8e1a 0x35fc2f649d58f52 0x305639d8f489817 0x179a612c0e71939) (w 0x30ec3534c278bea 0x137c74c4c2d8cda 0x11c525814a986b 0x10ec60f4a4b9912))) (q (q (w 0x30ee2788c62983f 0xaea61fc25f1441 0x9a453a4c4386a6 0x16544068800988b) (w 0xbcc13a855a988f 0xc3c169455b801a 0xbe414c4c4985a2 0x26c75a4299876a)) (q (w 0x70c5488ea50686 0xaa41ce83e516ca 0x312e0898aaa8137 0x320a626c1250295) (w 0x2982628ccb301ee 0x2db41df4c618256 0x2db621d8e6a877f 0xf02631ca23083d))))) (q (q (q (q (w 0x2282636c39f0862 0x3a1c53082b10246 0x272630189c89143 0x28ba638c4690949) (w 0x1d3c3944c798bea 0x31f6455883e98f7 0x57a087c10f0475 0x13dc09a423b80b6)) (q (w 0x12a431084a2990b 0x280e1468a028c43 0x2f8a25dc3eb0975 0x2002643c619020e) (w 0x16e42e74c8b8dba 0x16e640184d719b6 0x3c2ca81010b99 0x2af413c828b09fa))) (q (q (w 0x2af626b88031fb6 0x2312647c34f0f39 0xd4c77c4c959b32 0x2f8e3018be29937) (w 0x1cba64ec7571531 0x12b41eb4ca78f26 0x32d63a98a2a895b 0x213473b8c9508bd)) (q (w 0xb4c020886288bf 0xefc1f148e791ce 0xefe1ce8b390786 0x9261248a350355) (w 0x100c14f82e306c9 0xcc264ac3a507c2 0x3f0a1bec44706fa 0x300265ec8070236)))) (q (q (q (w 0x283a546ca8d0a06 0x9465fc4d70c06 0x237429580ad1c6a 0x2842012c75309ae) (w 0x315c1bc40ad951a 0x169a295c09f115e 0x20b435345a788e6 0x195c26f85ce951b)) (q (w 0x315e08b87f71b9e 0x1caa5eac74517a9 0x12f266ac80d09ee 0x158468e4cdb872a) (w 0x1ea45cb854499f7 0x1fcc224821b18c6 0x36644ea881f1bca 0x1516462821f109a))) (q (q (w 0x2316047808b1239 0x26222ffc5ff1311 0x213c4c4421f843e 0x18063008988909f) (w 0x262235cc6b91311 0x1ab44c4485190a2 0x87610e89888d5b 0x262210cc2191311)) (q (w 0x19444c446538ca6 0x15de2bb89888ca3 0x2622358c6b11311 0x19fc4c446838d06) (w 0x1a0634089888cff 0x2622343c6871311 0x1abc4c446858d0a 0x1ace35989888d5f)))))) (q (q (q (q (q (w 0x26222bdc57b1311 0x16044c4457d8afa 0x1ade35b89888b03 0x262235fc6bf1311) (w 0x1af44c446b58d6a 0x181630289888d7b 0x26222fcc5f91311 0x17cc4c445fb8bf6)) (q (w 0x89611289888be7 0x262235dc6bb1311 0x19344c4464b8c96 0x19f633e89888c9b) (w 0x2622109c2131311 0x8344c442118422 0x89e1138988841b 0x2622111c2231311))) (q (q (w 0x1b044c446cb8d96 0x1b1636289888d83 0x2622363c6c71311 0x1b244c446c38d86) (w 0x196e34c865a8d93 0x1a52347c6990d1d 0x1a6434846958d32 0x1a4e34c86928d23)) (q (w 0x18322c1c6990b05 0x1a6432c460d8d32 0x197634c865c8cb3 0x8b2117c699045d) (w 0x1a64115422d8d32 0x183e34c860e8457 0x3bf234cc69910a5 0x1d542f748538c06)))) (q (q (q (w 0x193e3278f3a8bdf 0x7a24c4c4350d39 0x17f464241e98aea 0xcf6045833c93ab) (w 0x117a55ec6031579 0x14e4159445f8906 0xb9612b82e48567 0x70239ec73d1661)) (q (w 0x6e42cf41c18372 0x13460f984d08b3f 0x2cc630282250d95 0x24446a87a70fa1) (w 0x1b2c0e88227172f 0x15ec3e94c858d82 0x1b1405886c099fb 0x344627b8c269a0f))) (q (q (w 0x34763a486dd14b9 0x1b02693c5ff190d 0x220a697c5770ca2 0x400429248838b2a) (w 0x17fc33e84f7177a 0x1e7c5f54d458af6 0x16642cb800f2002 0x40026a6c4d90fe2)) (q (w 0x203427b8bbd1682 0x35562fa87e717ee 0x357627b85f90a49 0x3b8a661c7551985) (w 0x1a04361462b8c56 0x1f741ee84ea9acf 0x1f741ee871a9ae7 0xf945cd892487bb))))) (q (q (q (q (w 0x3414a49259d0e 0x15dc3654b9b8012 0x2a605487cc9aef 0x19446bfc64b0a7d) (w 0x361e08989309b0b 0x362e26788c911b1 0x344640685951a21 0x202463e4d8f8cc6)) (q (w 0x89c1cc84bc98fb 0x2e363cf8b8c9b23 0x3512467c8cf1201 0x203427b8c270e9a) (w 0x192c4c84c278b2a 0x395c7864d458b2e 0x84c5cb4d939006 0x37625cbc851044e))) (q (q (w 0x3574365852d167e 0x1d342fc84f7172e 0x18bc3494d958af6 0x2d041088d669b37) (w 0x135415c853f1e26 0x35745498bc10a5a 0x15ec5de880d09ee 0x14fa6aec74d0c0a)) (q (w 0x135c6a289ed14fa 0xd26b3c6dd1006 0x1ddc5ed8b9b0486 0x395c53e87831042) (w 0x9225edc6dd0f3e 0x1e6a124c82302ea 0xe0c3e84d9f9222 0x17602e82e09b43)))) (q (q (q (w 0x1f3a67ec75919f9 0x87c25e4da58b02 0x2342c14daf8892 0x9741b48cca9b97) (w 0x11c39e894f1796 0x16043644ccb8552 0x37462bd852c9b9b 0x376e10982270121)) (q (w 0x27626eec8650f9d 0x3786154873b0256 0x1b026f2c7e507ad 0x13dc5a04def8bf2) (w 0xb3419b4dff901a 0x380634185e6859b 0x2a9a6a0c5691a81 0x13e43924aa78716))) (q (q (w 0x383e09685de9c13 0x387e13584c90de5 0x401a712c4391589 0x33dc16a4e278126) (w 0x84c34286c899ef 0x306660c86aa9c5f 0x31f255fcabf17a5 0x16043e84c7d8cfe)) (q (w 0x38ee511841c9c73 0x154e38085530f91 0x128a692c7391a49 0x218c1b68e4388ca) (w 0xf1a6afcd131abe 0xf82728c01f003a 0x95c4d54e5988ba 0x162c07985a91cbf))))))))) (q (q (q (q (q (q (q (q (w 0x39862d685b50b12 0x269431e864511bd 0x1b4c00d80e10b5a 0x39b437b8ca30fb6) (w 0x399e39f84c50dde 0x397e3be877b1cbd 0x39ae3ac857b0a5d 0x7141a68a6f0919)) (q (w 0x2ccc571871714d2 0x13bc36784c515ce 0x29be1448e5694d3 0x3f742e785ff09d1) (w 0x201c004800d020e 0x39b63ab8a2a801b 0x39c610c86050d95 0xe747528b6b07c9))) (q (q (w 0x1ffc1d98c0a96d7 0x2fbe1328bee9cef 0x29e20cbc1971075 0x36041684e818bee) (w 0x13342d989489d0b 0x5dc04845b381e6 0x2162744c3b718c6 0x3f441f081230542)) (q (w 0x233461d4e8b99c2 0x4ac093886315e2 0x9840758a269877 0x3a962bb84e69d33) (w 0x335a505c8511415 0x11a41df4cd786ea 0x3e74334893a9d6b 0x31241bc4ebd8cd2)))) (q (q (q (w 0x3a4c2894ec385a6 0x13cc4668d9e9d27 0x20d43eb88110bb6 0x1a8a466c6691486) (w 0x25c3544ec78142 0x36347494095812a 0x13b43948731119a 0x115c351829f0f26)) (q (w 0xd343eb85db0e2a 0x264c0978a6307c2 0x290c40988351022 0xc15840978cd2) (w 0x15242898c090092 0x1e9469b88691146 0x1a8c04b88750112 0x1c5439484570e62))) (q (q (w 0x176c14f834d09da 0x204c408879307c2 0x298c097812d0fae 0x19a44c98a43106a) (w 0x22f451b40039a5a 0x1c446674097925a 0x3ab47da44578faa 0x1f6c22b85da8a93)) (q (w 0x15241f244578cd2 0x1f7c1ed85dc8a93 0x176e32486a687b7 0xde412e8bcb10b1) (w 0x34a439447118596 0xf0245ec29f07be 0x1a9a466ca271d82 0xa2c64e4a439d8e))))) (q (q (q (q (w 0x6ac01581ac993b 0x16b45b887a48057 0x26423d2ca430b0e 0xf6c2a44b718c06) (w 0x19a4154873b08ae 0x1d1c3e64d298006 0xfac5d0892c9a5b 0x19a466787d712ee)) (q (w 0x25da5d0c00308d2 0x3e9a749c00308d2 0xf942c288bd0e8e 0x3fbc0958d290bba) (w 0x4644b5892d128e 0x2e843c98473100e 0x3a4c1f5860d07d2 0xc1ed84ff0ba6))) (q (q (w 0x2e8c4964ba18cd2 0x24d45d089851d5b 0x2e86749866907d6 0x251c09581f31c95) (w 0x25dc1f583e9125a 0x2e865d0800308d2 0x1522725c5010d45 0x300c22b870f0e2a)) (q (w 0x19a41ed847908f6 0x34a457d8a468a93 0xfa449689470256 0x11a4334897707d6) (w 0x2e84001847908f6 0x15242f0470f92b6 0x1526334812b15f6 0x1d8e3b18cf909e5)))) (q (q (q (w 0x1cba523c3eb1259 0x172c51e8ba18fc6 0x3b443ae879a947b 0x289c4d3814a9807) (w 0x18346018a3d01ae 0x1e4c2a4871509fe 0x13b44518917199e 0x22414f85850fae)) (q (w 0x2c1c2ee85e1130a 0x4ac5d1897115f6 0x11ec33485d3125a 0x1526387800308f2) (w 0x20ac3f084570ec5 0x1d8e1f7894688af 0x11a44bb882b9a52 0x232a4d3c5490006))) (q (q (w 0x115c2798ccf1d62 0x204465d8cce88af 0x251c3a28ebc947b 0x115c5008afb87de) (w 0x19a469e863f0c72 0x269c3d28587147a 0x25dc4c28a6b07be 0x11e423d84690cd2)) (q (w 0x1524387839d0006 0x14d43cd8cce88af 0x245c76986491a6e 0x3204044820311da) (w 0x11a423d84791e66 0x3414040479b8cd2 0x180c2698853122a 0x1f9c5d044d3821a)))))) (q (q (q (q (q (w 0x1cc428984bf0b9e 0x1f5c6678793117a 0xa7c1ef85dd0b0a 0x13e44bf856f15f6) (w 0x1e6c0498d8d09a6 0x25dc2d1845b0ba6 0x18dc0d8847312d6 0x11e409f81811e66)) (q (w 0x19a4001846908f6 0x43622b8549021a 0x262c76c88031595 0xfbc4a3826304b6) (w 0x43449a88cd049a 0x1c3c1ce8669134e 0x11a44bb84570a92 0x3b64696410d8006))) (q (q (w 0x251c131825b1316 0x20ac1c287a707de 0x1aa449a8569119a 0x19a40f08217041e) (w 0x25dc2a4870f073a 0x25fa269c00308d2 0x251c4318aaf1c16 0x96c12a885d1316)) (q (w 0x37c078824d1b86 0xf0c1e08953126a 0x43421384470892 0x19a44bb896b09a6) (w 0x11e423d847308d2 0x1524387839d0006 0x4b42ee400388ae 0x15ec3e4410d8b1e)))) (q (q (q (w 0x105c3f1872488af 0x1f242bd857709f2 0x134e36e87470f16 0x1b1a0bcc1790835) (w 0x214466d479b972e 0x20ae2398ae48f4b 0x17fc45ec57b0d95 0x1b142bd860a934f)) (q (w 0x1e7c29f4a6b8d8e 0x3352557c6470c9a 0x2d8257dc6e50a66 0x293c244848b042a) (w 0x207c22780fd1a06 0xdcc1b5886296c3 0x88c2be86c89743 0x88c10880908afb))) (q (q (w 0x152c2a3850a9807 0x336e3ab85b8999f 0x17cc2ca880b1c01 0x340e7d2898499f3) (w 0x24d2694caf71309 0x158429f4d2d9e7a 0x3a4e1f789769c03 0x100620087d9080d)) (q (w 0x101e02f86051ba1 0x26126c1c8ef1b05 0x15ec3614dd1840a 0x1cc439d88388d87) (w 0x3af627c872e9d63 0x18d2203c759080d 0x17cc4fd41d383a6 0xcf62bf833c93f7))))) (q (q (q (q (w 0x80a479c6e311e5 0x31947328a43185a 0x14fa616c6671026 0x1b847364c658ca2) (w 0x2bee3a88afa9d83 0x11ac6f88f7f1069 0x3e42235c799054e 0x355c1d083a31ca2)) (q (w 0x1c2a6abc3c11b4e 0xd142514df19db2 0x17cc69c4e51869e 0x3946728879c9a73) (w 0x3b1e2a585470a25 0x33aa76fc85119f9 0x1d146334ceb81ea 0x3b8e46a84bc98cf))) (q (q (w 0x32b2777cc81192d 0x18143644cad8752 0x1cec4f44ef58af6 0x3bde46a8b5c93d3) (w 0x3a8a033c06714d5 0x6c1684a6b8752 0x1e9c1b24ea38026 0x8841cc80b486cb)) (q (w 0x2efe5df8b528443 0x346277dc6631d91 0x27cc5d84d198fd6 0x1b743a387069dfb) (w 0x1b841da88009dff 0xf40218af09e13 0x366e0eb8d9a807b 0x62a785c42716a5)))) (q (q (q (w 0x8cc53b4f0d802a 0x7405c885d01f2 0x222c69a85ad0b5e 0x346c6578863110a) (w 0x240bf40f9802a 0x346e08985c8910b 0x133c00e8017029d 0x6f433681c8802f)) (q (w 0x36f40a744cf824e 0x12a42528a710146 0x12741df40a383f2 0x119c1f14a71893e) (w 0xcbc5ef8a269e43 0x32ea197cbed10b2 0x116c20d47658eca 0x2f7e14f8d01144a))) (q (q (w 0x29425f6c5ff1a89 0x17cc2e54a51826e 0x203434f4cbb8b2a 0x21647774d458b2a) (w 0x252c3ac87ca9ddf 0x18bc0eb86909e4f 0x136408d85cc83af 0x33bc5f84691900e)) (q (w 0xf945a18c3a97e3 0x2164670834f04a6 0x3a6c27888cb1d16 0x1d0415487371802) (w 0x3ca60f98cef1803 0xf6e66f83db07c9 0x7ae0f5847b099d 0x107a267c2450839))))))) (q (q (q (q (q (q (w 0x6d40b34cdf88fe 0x31c44a83ff1ffa 0x23a20dac9ab11be 0xe742688aef15da) (w 0xffe0f9864101de 0xbf244ac92f175d 0x183217ec821076a 0x3bc73748e98b2a)) (q (w 0x271621789c4975f 0x1bda796c8150b4d 0xc3c4d84f2f84d2 0x23a42e44f3b944e) (w 0x6fc42d48e98b9e 0xb9c40b8aa90806 0x25620dfc39f0a6a 0x99c42d42e78e1e))) (q (q (w 0x30e41e080bf0c3e 0x2984202819f1066 0x2fe40a842f073a 0x3b020cfc5491251) (w 0x3c542c1440584f2 0x187e2bd8ea48a93 0x1c3e2c4863d0b59 0x3982494c5f30ad9)) (q (w 0x1df43bd873f098a 0xc6c18984aa9553 0x1b3c39f86ef0de6 0xd2e1a7834a9873) (w 0x8040f688770946 0x3fbc607896a9cc3 0x303e49a898512b6 0x303c752c6390b59)))) (q (q (q (w 0x398447788590b22 0x1dec3be8c3903f2 0x9ac12b83130636 0x1bcc377824d04d2) (w 0x354218dc6cf0e7e 0x192425385919c1a 0x243c47b8ab90f3a 0x129e477886111be)) (q (w 0x265425582011a7d 0x129c3bd87670642 0xc6c26484c3098a 0x13bc38b834d1646) (w 0xc8639f8ae30d9e 0x338461cc58f0ec9 0x358443b8d5190b2 0x1c5c1a68b23132a))) (q (q (w 0x2ae42ed4e6189de 0x218446f8d5b11ee 0x39841198a750ef6 0x130c262832106e6) (w 0xd34591831b0992 0x2b8c36784ef0e2e 0xc3c53a43218e7e 0x2a3470145db862e)) (q (w 0x23dc55c879d0c92 0x23bc43088df121e 0xf7c4bc8876951b 0x17842c78859132a) (w 0x21726adc4ef1d92 0x12a447a83d91872 0x21dc70682010c92 0x356c3358d51069a))))) (q (q (q (q (w 0x95c26483210bb6 0xd34546877b14ea 0x13bc38b8b2315c6 0x1b3c18d84c50986) (w 0x385c50043218e7e 0x23dc1b9879d0c92 0x23bc43084a7121e 0x129e0e384a487b3)) (q (w 0x23d62b78d8d0149 0x21dc04a83730402 0x25647e8d130cf6 0x33847e880c30ec9) (w 0x19ec353849d151b 0x21643ca8867120a 0x129c3534b239c1a 0x383400c8b2303da))) (q (q (w 0x25443988ed0c92 0xc842648a7504ae 0x130c1ec87670f2a 0xf643bd831b098a) (w 0x25618d84c3098a 0x12a40e388671de5 0x126c54643d98d4e 0x21643248e0d07b2)) (q (w 0x21da1ecc79511da 0x23d2253c1ed0402 0x12a423388770cf6 0xc641ec88fd094e) (w 0x1dec3ca8a7504ae 0x130c04a85db0992 0xf6618d84c50642 0x1e7425486490b21)))) (q (q (q (w 0x218448784a711ee 0x2542ed83d911de 0x25618d84c3098a 0x15bc1ecc6130d51) (w 0x11a424645919c1a 0x16462c8853508ce 0x164425485db0949 0x2ffc30a8e4a8c27)) (q (w 0xc7411e82370fc2 0x303a11bc6cf0646 0x118c11b824d04d2 0x204c419849b093a) (w 0x123469f88a50cce 0x184c0f68201094e 0x132426280950a6a 0x34c204ac31b0986))) (q (q (w 0x185c35142378cce 0x1854351423d8c3a 0x2ae4779431d8c36 0x192435586a303da) (w 0x23b411e88ef1022 0xc1c1268c0e847b 0x1da40e68a750616 0x1f8418e88ef0ef6)) (q (w 0x140411e84c919c2 0x130c19080950e2e 0x1cfc367831b098a 0xc1e1ec86aa847b) (w 0x129c2558d131d3d 0x29423388768617 0xc2c2ed83190952 0x23dc430877b14ea)))))) (q (q (q (q (q (w 0x129c35583070c92 0x1c5c2808503047a 0x1314367873f012a 0x3eda04ac31b0986) (w 0xf9c1f080c119c2 0x7fc04384c9055e 0xdac367834b0952 0x1cfc18d8321012a)) (q (w 0x3062808716812b 0x19ea11ec4750129 0x140430986a9105a 0xc6c5ff8ae30e32) (w 0x219c482809503f2 0x1cfc11e837306d6 0x3140c7430b8d9e 0x140438b8765017a))) (q (q (w 0x3984234867b0d52 0x29d412b831110ba 0x10e42618a010ef6 0xc2c6708867120a) (w 0x218c43b809503f2 0x132411e836b06e6 0x2f6367873f0636 0x1b3c18385910181)) (q (w 0x344c05e40c18e7e 0x10e40fc831b0182 0x2da411e836b012a 0x1cfc70f4095812a) (w 0x1dec3be88ee817b 0x316234898e8183 0x29a20c7c5f313c5 0x20ca11ec5a3040a)))) (q (q (q (w 0x1e74338881308da 0x29d47f6877b0182 0x13bc367873f0e2e 0x238447588e306d6) (w 0xc2e04a84c30ae6 0x304671858d1d91 0x1dec261886b10da 0x16340948a008623)) (q (w 0x4a62778ec90bc2 0x123448786710181 0x1240948b771ca2 0x176c288877b0622) (w 0x1b3c39f871714ea 0x130c1b5836f09de 0x4a6508830b0992 0x217402481250bbd))) (q (q (w 0x338c764404990da 0x130c2778ce70092 0x217409788628093 0x13bc76485e10b1e) (w 0xf8c23388628617 0x1f7c2c785d510ba 0x1d946b985de8623 0x1c5c024830b0622)) (q (w 0x12639f86cf09de 0x71c0e28fd111c5 0x14447f6830b0ae6 0x1cfc27784c30092) (w 0x9ac12b83130dde 0x1cfc1b7836b0252 0x532024c0950d9e 0x28602185110142))))) (q (q (q (q (w 0x2db2094c44712d5 0x33b44b5430b81ce 0xc4e2ca89288623 0x2cac17f83590e4d) (w 0xc866708c808637 0x254a191c4471169 0x122420e43d9898e 0x131e223895288db)) (q (w 0x2102280c38f12a5 0xf92288c81f0906 0xc866c083e70642 0x11ec6408d811ad5) (w 0x17561268df08b23 0x184e40f8a4f1091 0x264a30acc030d91 0x3e7a0dbc1bb036e))) (q (q (w 0x19dc29f41bb8cd6 0x186e2168ed08c2f 0xf1a142c28512a5 0x1b94007461d8026) (w 0x199e4e589528c93 0x19c64bf8a93130d 0x387476a85971c01 0x9f613e89528e2f)) (q (w 0x359a3b4c5971321 0x13e4394481f8bfe 0x21b65dd879f101a 0x1f4c363868111a9) (w 0x242439c851172e 0x15ec59848a58f4e 0x1b7466a8986916b 0x1d1414f873112fe)))) (q (q (q (w 0xe643e648eb8552 0x1d04475898a91db 0x365c13f8e2891d7 0x3d141d7810f07ae) (w 0x256c22189cb0216 0xeec1f848f5884e 0x70444b809311ea 0x188449a84a90432)) (q (w 0x25dc2c38469040a 0xc428881f130a 0xa94160892d131e 0x20e447587410592) (w 0xaa436e829f0e62 0x134c5578e708593 0x25dc1028eed1dd2 0x185a269c9850af6))) (q (q (w 0x1b2431b8623166e 0x174c2698b97116a 0x15ec5c689850c0a 0x22d431186c889a7) (w 0x18862bd8605172e 0x10e449a864d1ce1 0x14fc3108977040a 0x110c4e589ed12a6)) (q (w 0x26145c684d312b6 0x263c001881f0af6 0x1d0416486dd125a 0xa7c398883911d6) (w 0x19a164c2a90dba 0x19e4c2813f0ba6 0x24d4269c64d0c2d 0x18dc56780e911ef)))))))) (q (q (q (q (q (q (q (w 0x544bb8b9700ce 0x207c2bd8985171a 0x20e4475898f0006 0xaa436e829f0e62) (w 0x544bb40678592 0x214440f89851253 0xb24033898f0006 0x23ac398829f1072)) (q (w 0x1d144bf82a90dba 0xe3c22384bc80cf 0x4ac6b88cf08593 0x207e3a0898a888f) (w 0x7040e4406780ce 0x19b423d8caf037a 0x173c3fb8e3a837b 0x6541be80351226))) (q (q (w 0x64c19182ef02e2 0x65c10d8d991076 0x12040bc419384ea 0x65e3aa8c6a82f3) (w 0x10020e4c57b0c29 0xdf62378a25068e 0x2002200c9e712a5 0x3b643e9446f9206)) (q (w 0x2c0a30ac36706de 0xa3c4a9466d89de 0xa4c3a48a98851f 0x20ee4038c469073) (w 0x254a475c74d1749 0x1e242a9499196be 0x2e5a4e5c7470aa7 0x1f824f3c57b0e9a)))) (q (q (q (w 0x26b42d64a8d874a 0x3dc63b49ad985a 0x20c414f8ca69533 0x1e4c5e14aaf9d0e) (w 0x20343958ba5053e 0xec47344b2389ee 0x2d7e5358d0e9663 0x2db67518a6b01f5)) (q (w 0x3a8c63f834315e1 0x342a0a0c1430282 0x2fca5e1c94f18de 0x234c42c88671d46) (w 0x1cdc4c54bff9196 0x3b8453e8c64981f 0x261c3a984d717da 0x280261cc80312fe))) (q (q (w 0x32242d78c5b0c7a 0x114c1fa4c6581d2 0x319449a821f097a 0x49c5e183670686) (w 0x266c4ec871d08b6 0x1f6c36b86d51d36 0x544bb89e910a2 0xaa449682c1130a)) (q (w 0x2dfc4e14c658e76 0xb240c984dd1e0a 0x21443f98b9d0252 0x25dc2f689531db2) (w 0x48466586850cfa 0x27640c8845b08d2 0x1cec753896b1336 0x1cf41268c0f0552))))) (q (q (q (q (w 0x263c2f98595125a 0x261c27f84fb19f2 0x64e6078c651872 0x378c4e1c08918a5) (w 0x5061a181270282 0x183c3f485ed130d 0x12fc5ce8a0d0e12 0x93476c81411c0e)) (q (w 0x13fc023873d1996 0x2f0c1a18bff09e2 0x49c36686d709da 0x27a438e899b0242) (w 0xaa439d8e9b13b2 0x24b46f08193181e 0x64e1f5895a8283 0x2f0e4bb8b9d8282))) (q (q (w 0x2ffe4ad83eb12ed 0x26143858c07170d 0x3b644bf88dd0ea6 0x26944448131110e) (w 0x29ac751824d10b2 0x2f0c4d889d30782 0xaa439d8141027e 0x1b5c3ed87dd0d9a)) (q (w 0x2e1e60789e90daa 0x83c4df82ef12d5 0x373c68249bf842e 0x5a449a8aa300f2) (w 0x198c0c885f7130a 0x20bc23c898712d6 0x263c00182371d4e 0xccc4df84bd109a)))) (q (q (q (w 0x2e741c783bb0676 0x27640e1814112ee 0x116c4f487d50552 0x2e1c213873b1336) (w 0xe3e4a98c0f0f16 0xb3c5a183431385 0x1e2c126838e8f17 0x266c15489d90386)) (q (w 0x2e744ab438f8e76 0x255e1c7825b0f17 0x44c085893312dd 0x20141d883d707d6) (w 0x1f6c0a08957001e 0x9342138c0f13d2 0x276405c80b7170e 0x18c2499c2a90e76))) (q (q (w 0x201408783af07d6 0x303c0a0878b084e 0xe3c12d8b87060a 0x50409f8d0f1266) (w 0x27a436b87dd0552 0x12a3c5c38f04ba 0x176442c886b1b1a 0x9743c58887025a)) (q (w 0x276438e8141027e 0xe3c62489e90dae 0x1e2e39d82a9170e 0x70c4408a951785) (w 0xd0c5a1838f13b2 0x266c154878b059e 0x190c21e49338e76 0x30142818f3b0aa2)))))) (q (q (q (q (q (w 0x4c427888df0172 0xc11b8ea7105e 0x223445d88d31266 0xc5c18a887b10ce) (w 0x1e2c1678b430686 0x4fc5c3838f1892 0x27640e1871d0282 0x1f7439d899b0552)) (q (w 0xc564f486d50faa 0x621c7cef10d51 0x153424740198efe 0x64298867b0d46) (w 0x12c282838f0936 0x2424434887105d6 0x22443a89011152 0x233c278401990f6))) (q (q (w 0xbae04e8045071e 0x31bc16980190402 0x335a00cc36f08ea 0x1414654420185d6) (w 0xe3c09884f10002 0x2404446889f11a6 0x80443d808910ce 0x227413940018552)) (q (w 0x127425382cf18de 0x119423482a90002 0xf0c535885c8003 0x29c424d8c6f1abe) (w 0x26c424c82d284e7 0x4c427880b90a0a 0x240444688d3071e 0x9cc100887b10ce)))) (q (q (q (w 0x11a40e182a90e76 0x64000420188ca 0x1cdc0a0813f0402 0xaa44ec81c30e3a) (w 0x27a436a86d70fba 0xc54232845d08d2 0x218a000c73b1336 0x31bc169885d1b1a)) (q (w 0x127443a8dec8033 0x4b42ec801906ea 0xc542328001110e 0x1c744cd81c30dae) (w 0xaa439d89d913d2 0x25fc77089848003 0x1cec4cd4019930e 0x9ce51d89528403))) (q (q (w 0x26a175c80b131d 0x1c7204dc2631d46 0x314100431589de 0x254a062c0011216) (w 0x8067e38a111a76 0x22d43a986371679 0xc544bf86050af6 0x18521c7c8510b0e)) (q (w 0xe44bb82d3018a 0x1d4c4c2852d071e 0x15ec39b898b1f26 0x261c18a897f0c0a) (w 0x40a082a90e76 0x28e465f40c589fa 0x3c7218ac8030ff6 0xe3e032802919b2))))) (q (q (q (q (w 0x10f62bd87530fa5 0xf044d8826116bd 0x1e1c38b448f873a 0x26c412680d7141a) (w 0x126e18a84d70782 0x198c341882f131d 0x17ec4f481910faa 0x3160a08001018a)) (q (w 0xe7424782510781 0x646743898e8283 0x1232247cae119a1 0x213c4bb449d86e2) (w 0x14c662e8bfe8a0b 0x24c76c8025071d 0x36a43008cb902be 0x1a0c27e89851316))) (q (q (w 0x8944c78505108a 0x31b4131845b0582 0x10c45aa8a9512a6 0x10c44d880d712ee) (w 0x317406287930a62 0xf9409089cd1d0e 0x24d2012c2a9074a 0x2a543438953091e)) (q (w 0x116c2828531108a 0x27340128977044a 0x3143c98c5d074a 0x961548e87131e) (w 0x2114341840b1259 0x1e4c012898f0a0a 0xf947438c5d018a 0xe944e6845b0552)))) (q (q (q (w 0x6461548190804b 0x1f3c55087890eb5 0x19042b487d1130a 0x1aa446a853f0c6e) (w 0x198c346881b0d4e 0x3c8c426884514ca 0x24b409581f3130e 0x3143c982c10322)) (q (w 0x273422d82a907ca 0x31744bb8025074a 0x10449d8c7e871f 0x141662e8c92891f) (w 0x5940238ec30811 0x14d440b87670ae2 0x123445988e1111e 0x123c044887510ee))) (q (q (w 0x11c41d286a91da6 0x22cc38844098552 0x22443b82d305a2 0x198c20481fd028a) (w 0x1e4c74d8505108a 0x3a1c5e28c5d018a 0x2734238845b07ca 0x1cec1548025074a)) (q (w 0x27c1694089871e 0x24b20a2c2030132 0xaa4743898f0112 0x23fc33d8a428113) (w 0x34d4446888b10f6 0xe3e5678c290b5e 0x262c4bf86030935 0x254c0a08887130a))))))) (q (q (w 0x31b412d843104c6 0x22409f82a9074a 0x960448531004a 0x33ac4ad83eb0111) (w 0x9662e8977004a 0x334a204cc5d12ed 0x256c54a8953109a 0x102449a821707d6)) (w 0x116c0448191004a 0x12c3a5139a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,60480052535337),(1,8523620439),(2,8117522257818525302825),(3,222653386473476),(6,564567156693471053442960220256),(10,5704785945),(11,97926090784102505085403161),(12,1031445266718949448),(16,3136275280045185146885),(18,6912696361),(19,62870636617056572025176197),(21,8117414157133615939717),(26,108312969625746),(30,2693431819037829160969),(36,255046176679795873351557554192),(39,62870636594534725597626501),(40,2109620691987591973784272165289988),(46,70125113921492577663877265),(51,7046766631),(52,21763063050494030152540164),(54,9408965507256858460330),(74,3800484196077745479725),(75,774654874129596440),(77,2109625644955900027556466979438613),(80,3837251568588969656337),(81,3578961118362238918673),(84,8781713156155114659981),(86,463926291855646756),(87,12819243169),(93,74357018553099709329178777),(94,454917443333496837),(95,38386973720370391997063196),(96,1769974583719051309),(98,7382818857),(99,46730989215763),(100,9003002016999425630355),(101,122608030015637),(102,14362566807),(103,117659757953175),(105,29319587252308867337625620),(118,31435797935126602009747461),(124,16118755641045094923383051019341758487),(125,25388696716618210033680388),(127,99516675203221),(134,6308945939),(135,73752924452054386326315141),(143,7822230224806176006290),(148,106115557072954),(152,10256777042040805589010),(153,959369535638675603),(154,9076770979995400216723),(160,3173110225795495018520),(162,2109529069008961982502910709432344),(163,131403183644839),(177,8449514079109910061081),(180,1967616586453097127411857257381917),(183,574473397570472579474476269700),(188,8080543202379509874847),(197,1026937271796375576),(199,9076798001594171441248),(201,12953264180),(203,1112518865701937321),(205,1787984580960362514),(207,963853891664617496),(218,167436538621673211266466449266384853737476),(219,47832916828191),(221,436896998114189343),(222,69825498677279),(223,2170366398229054377863614130438148),(224,8523096095),(228,77379443782593026330927200),(230,3984960646213118894125),(231,1144019871287591073),(233,75566055071195379098968215),(235,122609909063777),(241,17044376592404),(242,257522056869060610790890029060),(243,436900846605951005),(244,1153052361860161737),(245,69825498177561),(247,184663529318694929),(250,98960409075741),(251,8043699253277296402579),(253,118780688402291256329445394),(256,4949370987575054353400021289279529),(257,19344510362924130330935312),(258,954832945695694908),(259,29016581061176261829951504),(262,88521357631584),(263,106114550341785),(264,88521357598816),(265,106113677910112),(268,88521223381088),(270,88521223315552),(271,106113677893728),(272,7674714813513627435144),(273,88520954880096),(274,106113677860960),(275,106113677795424),(277,5940563246247708852321),(278,7084274890716363227233),(279,7084274890716094791777),(282,653663775507530689626870317060),(283,69826371133531),(285,65289410570967669760229521),(286,257522661737848336671320842300),(290,11476992167),(291,75566940623001156505100451),(292,66499000599488435621961876),(312,30224768984008544149979140),(313,73752924587170620545196076),(314,102815948365981),(318,125905155678252),(322,125905424130092),(327,8671001156069300281388),(331,1026919682631073957),(332,8338770590665645785251),(333,1026919682362613907),(334,382838957232390169),(345,73753109117679898526916813),(346,250093811137303748013495287812),(347,96218610196582),(348,96218475946086),(350,5071186779644190978422846241661031),(351,95668720124007),(355,27204004159657835187290116),(356,9445602264933528346784),(358,591806674035692040015498813580),(370,3726508042758155214883),(371,963869284827406388),(373,16577650814),(378,8671001142324062691491),(382,1058450378654703779),(387,53332421509152),(388,9445764404414980137129),(389,454892702442692633),(392,102258138390553),(393,7933059328375423500347),(394,1031449123533430937),(397,609136625364710829159387250790),(398,53332421533776),(399,32988905840665),(400,38384907540898605137264644),(401,1103488024128643245),(402,5071110013759937861637120516661381),(403,574457377200226675850953826326),(405,3837377684774920298501),(407,1769965236796170274),(414,905316444572622988),(415,1062977070777671843),(420,38385608647793190201761813),(421,468430992672546863),(434,7010555477762724118630),(443,1031441426146500777),(445,56826413392396192471875724),(446,270248416792403994),(448,106114751733918),(449,11879653534),(452,66196547783655892404306060),(455,2555823798236161842001762878414868),(470,8449455557607280443525),(478,454916894383251476),(479,35738289143861),(492,1153049061714173996),(493,423386196278976534),(494,468430990793400343),(505,12886376473),(511,3579055706600408064025),(512,77379812776014148181041196),(514,1031441426146468003),(515,905332388095271008),(517,14361501719),(523,604186074354943536047022768328),(525,855787295844155546),(528,572013783363862569),(533,9445777926760882086064),(537,102258675392541),(542,9445795941158921568352),(544,14227611673),(545,16442490932),(547,30830818516487422443986965),(549,8707705475438841536675),(550,35738154688537),(554,106115556016156),(555,9445804952208547586144),(559,9408947469215694545068),(560,436884902009856031),(565,4685941425712683933737),(566,77078245219249010892988586),(567,75566940623001156505264260),(570,436884901204434973),(571,8191322758109136601190),(584,604172774547398097466649936020),(585,34636696854536),(590,311994441502340580534131171358),(595,1765464384605634593),(598,73751596299991878120800404),(605,77681601432501593035939881),(611,106115557187628),(615,75564874335441879278354599),(616,3689785711190469746713),(617,1053963819376443420),(626,3837377660034230853640),(629,463924643527991334),(635,118210990497894),(637,13423403111),(638,14362927207),(640,12953460780),(644,1099004214770999398),(648,9445881518900173611195),(651,8449581673792694001800),(654,499958389288804420),(660,8560226109437931724809),(661,14610042008051426533401),(665,92919941062758),(667,490950639540076588),(672,12080128025),(674,140200686084253),(676,633897239908289924001361887329),(679,52230963503135),(681,77380255538428507475165389),(685,75565907353110007013286051),(687,116561655931021),(690,4362510361),(694,7969961829224554684475),(699,14027432032),(701,14027399264),(702,77379443782593024921575520),(704,14026940512),(705,941364485729419361),(712,38385719247177444258611204),(713,8052418699641302172941567645597700),(719,19042832368891128747065360),(720,3984965149811873849389),(723,74357498213433238438592571),(724,3837377677628765667349),(729,31435797966661145585754117),(732,70126147137343280607690900),(740,990910679573102740),(744,262472608247996990152738324496),(746,1044961020785033253),(749,463926291050405933),(753,1044961021390299300),(754,122610110759111),(756,8191327264457341788313),(759,125907236135081),(761,119311441764448),(764,119311441666144),(765,119311441272928),(767,119311307448416),(768,119311307055200),(770,119310501748832),(771,11342651444),(772,73752408055818558071070873),(774,977398780306587745),(775,977397680794959969),(777,9408947493956987871376),(779,1053963823470084124),(780,8449568162992671047782),(781,8634071568197569978427),(782,270245117116358661),(783,954878033189175392),(784,633895425892231583163510210656),(789,9076897086833958805682),(792,105565599924285),(793,102258943959085),(803,121509793472608),(804,124804368728166),(805,121510733455456),(806,121510732996704),(807,999919528095211677),(808,121510330736736),(809,121510330343520),(810,3726571092053426774041),(812,995415378645057633),(813,121510263226465),(814,995415378107793505),(815,995415378645057565),(816,17248010336),(819,1044961022799421484),(822,31435871776156540220022801),(824,1031415580978757704),(825,2576103723798637118055018379018249),(827,121509792972828),(830,122610245099616),(831,140202699612256),(832,122610244640864),(833,140202699579488),(834,122609976205408),(835,140202699120736),(839,1144036915530088545),(840,7969952822025367494789),(841,1144036915529629793),(842,1144036915261194337),(844,141304291393633),(845,981896881502994476),(846,55529364168749),(847,609131789255712062669834403893),(854,122610379333728),(855,122610379268192),(856,141302211256416),(857,122610378874976),(858,122610110832736),(859,121510599204960),(860,141302077005920),(861,121510598811744),(862,141302076940384),(863,121510061940832),(864,9445732885817342951520),(865,8191345279405808418912),(866,9445732885817342558304),(867,9445732885816805687392),(868,9445732883617782431840),(869,9445723876418527690848),(876,12913288357932669026327),(877,66498963701488990584733843),(878,15369789542),(881,15772442726),(882,15235047526),(884,1053967672365301863),(890,3726679198787327926308),(892,1026930673451851861),(898,8707894634869326946406),(901,1062977070777794724),(902,125359560679527),(903,50033483874333),(905,50583642480660),(907,71637488919836350890975380),(911,135805323763814),(912,135805726416998),(913,135803042062438),(914,9076870068534930620518),(915,9076870068534930358374),(916,1071984267951915110),(917,9076843043636752203878),(918,4161183766),(919,9076870065234516426854),(926,463910896545333273),(929,30528955996465789567008793),(931,15638241382),(932,128108474212454),(933,128108473950310),(934,15638012006),(935,15637749862),(936,128106594902118),(941,1049464070926041191),(943,544750443698973227946163257492),(944,1022374296796299300),(945,12953264168),(946,61030076661810),(948,8449599698088016650441),(960,7859155248048000762003),(967,8560320691627646886052),(968,130307430506668),(971,3984965149814423920645),(973,633895426002997624247709122656),(975,16040943718),(978,7121298999746523037792),(979,16040452198),(981,140203773485158),(982,1144045712696524903),(990,3726467505963193909283),(1028,17114783846),(1030,16577650790),(1031,38387232159450402956763158),(1039,15301681193),(1042,382838957232463877),(1044,3984965149814424248325),(1045,572004985391693849),(1052,73752924623202167483834470),(1053,75566202622626670157643878),(1058,1153061708313116862),(1059,3726625148993857298457),(1061,71637525651179516816933008),(1063,141304358510688),(1064,17248559200),(1065,990909029500002437),(1066,486445941139071012),(1067,213862125879372),(1068,216056316706820),(1069,27202085455049552476389380),(1070,218255339962372),(1071,220454363217924),(1072,220459195646028),(1073,217706389553168),(1074,11879686302),(1075,224853215133712),(1078,1058473469204021350),(1079,3350793),(1081,584377824357790933357278576736),(1082,213858098855952),(1083,215507366297616),(1084,66469431937915231688546673384946548754),(1086,215511124738119),(1087,2109583546532046639790623922790416),(1088,38083524784860919274651664),(1089,604183656060523896177241456840),(1090,981886983952621701),(1098,609135718375319831090558361778),(1099,29015916919841163728584720),(1100,571992889824190493),(1104,314467599763809751141433155588),(1106,131402243899494),(1109,17114718310),(1112,55529297059885),(1114,9445723868171183792224),(1115,257506036793989632853765390340),(1118,9445723876418057928800),(1121,121506639339669),(1122,869297543829512349),(1123,8523595835),(1124,3252549),(1126,3579091717805039714333),(1128,30830265051100523125858338),(1130,12953460894),(1131,12886278169),(1132,217710416576588),(1133,70125003020314914723446809),(1134,1062975421309165769),(1139,2109489454927852437800251275026450),(1140,604181237950558181843465830497),(1141,1071980970558169190),(1142,8781713156155115053201),(1143,216061149134924),(1144,4686026990258655297556),(1145,74357940975869038209417318),(1146,315820090238230996004706116807904450814004),(1147,128657692295196),(1148,1010192623511919282263966466076),(1149,15906586797),(1153,12550824068),(1155,9445804950007443751057),(1157,17249067104),(1158,986391133604241540),(1161,990909029164671124),(1162,1130522268021514388),(1165,465518653890705165458709717090),(1166,7121285481251126616208),(1167,7859155233203050152083),(1170,7896044216649785950246),(1171,24483552076573310716084228),(1172,12885598233),(1175,1130529414847176891),(1176,9002857884217620324500),(1181,53332622581777),(1182,26296424198085847904550916),(1186,1130537662258159803),(1188,3837377684775725506565),(1189,97318120980524),(1190,74357498213472274188902502),(1191,3800358068347996520473),(1192,8670816494189718904986),(1198,999917878961922110),(1199,414377899861417989),(1200,17833168584931911030407172),(1202,3210116314379562852377),(1204,18112841063261768259643119004723331076),(1206,103915996004396),(1208,436896996167753753),(1210,13422633001),(1212,436884902143959057),(1214,109962437927015),(1217,1004359347591520278),(1220,55529699713069),(1222,9445795944457456451686),(1224,1153052360249057324),(1225,51682885484566),(1226,53332152950815),(1227,8523726907),(1228,6644285478),(1230,68916151253383460843855930),(1231,99517145063570),(1232,14905428604010761609250),(1233,1807988108998335512592),(1234,224852409729028),(1235,9445723874768790487136),(1236,97311141642300),(1237,3911115109376611991556),(1238,11601851323299759027968439224889079023714015789060),(1239,105565935583377),(1240,4026966036),(1241,1697253593662491852804),(1242,1026915284316102803),(1243,3984965149814423920681),(1244,486445391383207977),(1245,75566940623001157109244051),(1246,436884902144024605),(1248,436884902144081945),(1249,2361403943108284235792),(1250,32439150157844),(1251,454896551270432809),(1252,69219342060636069860417682),(1253,77380255538426858006224998),(1254,56629009989673),(1255,11476983911),(1256,454896551270432813),(1257,270245118056177705),(1258,9076766468696171503718),(1259,70125409069397757016703121),(1261,7859159751647963676829),(1262,122608030015634),(1263,75318694191126),(1264,9003002018649833939091),(1265,9076798002144061595846),(1266,8707894637617837539461),(1267,905329638778912864),(1269,9076798002144061595798),(1270,1099004218328064201),(1271,4706078642234871835248118434054246),(1272,292766964349378585),(1273,10403119255),(1274,12148170884),(1275,9076870066881837711462),(1276,436900846606229533),(1277,9076766475296261193824),(1278,8744815140217403359386),(1279,9003074083387744747622),(1280,3911115109377417396240),(1281,73751411787513495148503173),(1282,32988905807891),(1283,9445804950007913652393),(1284,16443154516),(1285,8781713156154108223584),(1286,8707894651364685938852),(1287,69219378967641615043338372),(1288,56631627382820),(1289,3837377677625946873861),(1290,436895897662758932),(1291,69218419556783805007446152),(1292,9261296970277437530260),(1293,31435650392684366317953041),(1294,47834460618772),(1295,9003002020299303198868),(1296,486444290798067748),(1297,106115691405456),(1298,4161183782),(1299,3557064724),(1300,70124191579785292424700040),(1301,8560320698775009566884),(1302,1112493574183149722),(1303,7969961829224621981798),(1304,4021719004379605180441),(1305,9003074085041038983270),(1306,75564800543957035869487248),(1307,98967589756989),(1308,9002970490153102155909),(1310,4685954933214507843634),(1311,97318390276254),(1312,9224218816401005355167),(1314,16845856894),(1315,12953493528),(1316,6936818042711979860031),(1317,257513592727958694324634550276),(1318,66498779238551853317988485),(1319,140200551866512),(1320,549710364216118137484901327001),(1321,436884901540003869),(1322,414377899526176806),(1323,172883715272957970601425180759861584084996),(1324,436895898468065305),(1325,9003074083389892231270),(1326,8707908163813708046537),(1327,9002970490152766570589),(1328,8523309078),(1329,69825297104947),(1331,46733271146501),(1332,38085000704554443385512009),(1333,2550308883),(1334,19647000130797662296588317),(1335,9003069581441411489961),(1337,11073454133),(1338,59380540940324),(1339,35738087759908),(1340,8449581680390569140357),(1341,8707921674611717644457),(1342,1099007517265797316),(1343,9003074083387744739430),(1344,1967554681895383379292078330855442),(1345,8560320691627378376857),(1346,1108014716520284262),(1347,8560320698775009304709),(1348,1031441426146426982),(1349,73752924596188818204934349),(1350,67076786634811),(1351,468430989316923428),(1352,463926290177925156),(1353,1031442525658071142),(1354,32439150157865),(1355,554002134774620196),(1356,3837377677626752442373),(1357,328785314464317460),(1358,119859250946199),(1359,128655344099495),(1362,486445941138989091),(1363,9445795929614049452201),(1364,32946955241179434201751581),(1365,9003002018100078125204),(1366,9261328500421825994916),(1367,609134810942697999217453416507),(1368,3578997135614385790996),(1369,454914145604149268),(1370,1004356049392238624),(1371,3837377677627759034388),(1372,1842025578270933025),(1373,3726679198787327926301),(1374,8449568162991865798759),(1375,609137531025688538342926655524),(1376,486445941273698372),(1377,50583374045252),(1378,292768064666312729),(1379,292768064599203865),(1380,3579051196402905620505),(1381,1099008066819752038),(1382,8449455562006669402260),(1383,50583374045204),(1384,436884902009765917),(1385,64987511238522682488291475),(1386,53328394526740),(1387,887266306096152584),(1388,4949452701291341344343970848227336),(1389,292766964148150304),(1390,60480052568134),(1391,9408965512753543913662),(1392,106114751766686),(1393,463926292795432998),(1394,47832916967449),(1395,463922444504834121),(1396,240180014621494573192085487634),(1397,414377898519330836),(1398,454892702778204165),(1399,55528894308372),(1400,1697253590914048327684),(1401,3984965150914137309189),(1402,3800475185030400983044),(1403,454910297112125460),(1404,454911396825079828),(1405,968384432145981542),(1406,99516675170332),(1407,534854479687616651637969551493),(1408,81915763957768),(1409,3837359656632314044433),(1410,9003002018100078518420),(1411,3557081110),(1412,3837377657284981891077),(1413,9002853380617992962196),(1414,9445800448059164459184),(1415,270245118056046617),(1416,414377898989232157),(1417,99517816127620),(1418,13745237680136),(1419,9039976578736566354022),(1420,47830433693704),(1421,12819161138),(1422,54432134520902),(1423,213857293451268),(1424,66497856833785376866992273),(1425,70126036434354238177198142),(1426,134701919838310),(1427,842268249416818790),(1428,56826413396899792099238028),(1429,131403183644834),(1430,109957941469253),(1431,9224227824150620053674),(1432,9003042535651170082964),(1433,47834460635158),(1434,454910295165779973),(1435,414379000178581533),(1436,4026966052),(1437,32988905971753),(1439,8560284664479895593158),(1440,9076793500193768792262),(1441,468396903785332753),(1442,131404458352762),(1443,995412078834753689),(1444,131407546130650),(1445,9445777922363506688176),(1446,9076798002144061104275),(1447,9224218816401005428799),(1448,8560262142083443769353),(1449,55529364168745),(1450,46733271146525),(1451,9445602264933595480097),(1452,66800162143235817224806557),(1453,986391685037916307),(1454,9445602263833278414911),(1456,9408681745840482754707),(1457,8154447273364238590130),(1458,56629010014249),(1459,105009199333401),(1460,436884902143959069),(1461,4381396661448205438195848098160678),(1462,257516917126375173915286896661),(1463,8781681621609257156710),(1464,8449599694789079015577),(1465,633883637795520630313264087192),(1466,3837377681477190885412),(1467,38387305910397901178519568),(1468,292768063659679761),(1469,414377898519330841),(1470,1153052361323290800),(1471,65893984296366659362726035),(1472,8670825501388973645981),(1473,8154384221869138354346),(1474,9445795941159391469737),(1476,8744815141316982169778),(1477,9224227824150619988131),(1478,9445791439210440949862),(1479,31435797935126603150729241),(1480,8449410519962276364451),(1481,382838957232504857),(1482,9408965512754617630815),(1483,8560226105037402456160),(1484,3726625148994528288776),(1485,810742502202318995),(1487,47832111562777),(1488,1783461189855322142),(1489,51682885672985),(1490,8781695138458540515430),(1491,31433584114150981452881941),(1492,207986319528567087866688217092),(1493,218256615301124),(1494,7416383839136856023180),(1495,3984951630217771130905),(1496,8191327264458147430550),(1497,40878588658308655252281199112474664996),(1498,8191345281055680061594),(1499,9039760383413524512922),(1500,97318054715495),(1501,1108014716520022118),(1502,129207046316134),(1503,633883637795466576117786648617),(1504,8449577170191053504614),(1506,3959808041),(1507,3726571101399275610120),(1508,74357498213472269758873653),(1509,468399103009906696),(1510,8449509609050152968294),(1511,125906229502054),(1512,1512808668175089664004),(1513,1108014714238320742),(1514,360328107062009881),(1515,4685738729641907191812),(1516,69823149514799),(1517,604185772123488610947104571494),(1518,1031441426146500710),(1519,70729097265495221038432309),(1520,9445804952204587901030),(1521,69218862391235961693569126),(1522,3947882487940049682474),(1523,174275680256016),(1524,3837251568591855493145),(1525,9076870068531105128550),(1526,1031444725486919776),(1527,3837377653436489867269),(1528,13904159711722261155356692),(1529,436871705521192977),(1530,38387305919409498479771664),(1531,73752850809212523366490214),(1532,35738087694377),(1533,3837377677628094578708),(1534,3726625148992582090772),(1536,31133566484728743702241284),(1537,95668317397088),(1538,38387305919409498815537198),(1539,1837526928593756245),(1540,2693409303788806881289),(1541,74356907868128918665101458),(1542,73753035317191153861173381),(1544,47833453600787),(1545,436895898602283033),(1546,463906498767298596),(1547,29017208385583305726230532),(1548,262472608174232548351395758096),(1549,486445391383273513),(1550,490950639540117548),(1551,238715522013962260),(1552,436896998315237401),(1553,103915995889692),(1554,436878302859436054),(1555,968391031362732128),(1556,53332421550100),(1557,125909316288644),(1558,314466089824223028444051767320),(1559,69825297129531),(1560,3837283095438648811537),(1561,468400752545832995),(1562,71334482607099954548801669),(1563,302088805383567908729929359381),(1565,2109625636190228537095781055856644),(1566,16617074066030635161703377755932065796),(1567,3984951630217771065385),(1568,9003074083389556687011),(1569,97318054715554),(1570,486445391383273517),(1571,75566866754954021261688934),(1572,3837197511650619736072),(1573,9003002018100078354585),(1574,391826912818913288),(1575,105784551419031454325391380),(1576,250093812170479058623748546581),(1578,572024226845114394),(1579,9261364520421812314245),(1580,125906229436460),(1581,46734747738132),(1582,56629211389993),(1583,25389397796478001650769924),(1584,69824827318297),(1585,75564985015906321535549584),(1587,328785315336847385),(1588,454910297112158237),(1590,32439150084125),(1592,69823350931488),(1593,53330676506653),(1594,609140252437497739804618801284),(1596,7933059333877948137574),(1597,1071965574308085862),(1598,9445881521097921052768),(1600,215512802385936),(1601,3726688208735562776580),(1602,633895425929192633554361434208),(1603,8449581680389965389926),(1604,184663529318678545),(1605,75566940623002805772632166),(1606,3837125451857222836232),(1607,1648386740300103743),(1608,3959676953),(1610,589316889170314816692704215099),(1611,2287621467663019147268),(1612,11275534401),(1613,97318054715557),(1614,9003042556543233237125),(1615,38386973706849695631048708),(1616,3837386685926659637270),(1617,486447590608248900),(1618,9445602263832203878449),(1621,499956736397221924),(1622,67076786659347),(1624,481942341511651369),(1625,46733808017427),(1626,1031448573777617060),(1627,81919455436868),(1628,217707530641424),(1629,9003002018100078084192),(1630,959369537115234437),(1632,2693517391279308349460),(1633,1031423832081375395),(1634,3984965149814021595204),(1635,1044961020786155693),(1636,131402915176610),(1637,31435871668047057271332887),(1638,31132533304916735999418393),(1639,490949539156009030),(1642,8560307181928007909478),(1643,3837386673830085402632),(1644,1022435876964696212),(1645,69219120699707185345888404),(1646,7859155248048000762009),(1647,75564985015906321535721626),(1648,26374201348),(1650,1058448727910678691),(1651,3911101602428839280644),(1652,3837377671030823256069),(1654,32439150026777),(1655,184665178854596613),(1657,604183656060523895077528502472),(1658,4990007617582793082266799927664660),(1659,35893375125102029574022451082675167268),(1661,1044961022464073892),(1662,9445795925764081000544),(1663,12483289211),(1664,128654404575399),(1665,729667262273962068),(1667,9445732885817342435424),(1668,8707854107422362206348),(1670,257522661147534504764931063812),(1672,999917329072070758),(1673,53330676514847),(1674,5071142201107727433211534411808914),(1675,73752334255334215747051668),(1676,990910679572963476),(1677,8117540287062857916569),(1678,1062975420436652134),(1679,4685972947612547407904),(1680,130299040931876),(1681,572010485164728400),(1682,495452590436966473),(1683,8449568162992670687328),(1684,954818651843272724),(1685,3578997142212260896793),(1686,89070710726684),(1687,9445732883618118344800),(1689,4058752127208035762198),(1691,4686026979260921790480),(1692,9003002018100078477408),(1694,51682885673030),(1696,122609573044256),(1697,3837161484503136673800),(1698,534855084592973564704562069557),(1699,74356907868128918665101461),(1700,9002857884217955745829),(1701,465521676315952699018382164108),(1702,70125556800993927917543526),(1703,9003002017000365129797),(1705,3984965149812410720297),(1706,68614473322459135542206566),(1707,31435797930625203016474660),(1708,148568824678609120487421378564),(1710,69218936178205109705818208),(1712,32040113293503725050495021),(1713,328789163828871193),(1714,125909316518055),(1716,69823350874150),(1717,216056585175044),(1718,3800484182883068878873),(1719,14646867932857311076356),(1721,463918595274334231),(1722,47833453936665),(1723,9445723876418326364256),(1724,463918595274227737),(1725,4990007617582793113798049062600742),(1726,5192901043400146058468975651070125),(1727,1053963823135424608),(1728,1512808670923533189124),(1729,38085074460002242498494494),(1730,128657693253728),(1731,73752334156244027285201049),(1732,414379000178384921),(1733,32039855012065095822385156),(1735,968391031362732127),(1736,9445602264933595226208),(1737,8560320698775345209508),(1738,633894216818887559941291032672),(1740,106114550341789),(1741,139652943274081),(1742,109407715909717),(1743,1783486482448433198),(1744,9445804950007913455774),(1745,91882088771732427979923472),(1746,9445804952204789031008),(1747,3837377668281373466660),(1748,1787962040972025885),(1749,454917992216961065),(1750,468430992672432175),(1751,77378373754335464418156640),(1752,14610258206123582955552),(1753,7416383844085396471847),(1754,436895897126084637),(1755,436895897461628957),(1756,25390246441303525124358148),(1757,73752408055826257269694612),(1758,436893148413927445),(1759,572015983125479474),(1760,572010485097168925),(1761,454892702778368029),(1762,3984965149813551693844),(1763,454892702174224403),(1764,604169449632423241467047379092),(1765,941364485729673313),(1766,9445732883614561083488),(1767,16845996219),(1768,116556755902524),(1769,125905424130194),(1770,105557210341405),(1771,954846687443263509),(1772,1026937276964839561),(1773,106114550341728),(1774,9445804952206936744094),(1775,328791912003870725),(1778,9261112301249889599636),(1779,114905475432540),(1780,5071181815188910778404036479852698),(1781,66498890031626628634001540),(1783,77379443800615123703898208),(1784,1044961020786016300),(1785,14646953510047129419780),(1786,98967589724219),(1787,8560320691625230835845),(1788,604183655912936430039030988932),(1789,128657693253660),(1790,56825417187140972093513861),(1791,8154447287659701805158),(1792,130307833176282),(1794,32040260867454665727688722),(1795,3837359656632179630088),(1796,74357719601438152717828198),(1797,436900845800628241),(1799,47834259308563),(1800,73752592536779443454361757),(1801,117108861280405),(1802,454914145604149284),(1804,463918595274252313),(1805,436896994557108244),(1806,8449581680390569533588),(1808,463926292661215268),(1809,32040113307019470459617296),(1810,292768063659679769),(1811,5350019686225605238788),(1813,1112518866104737967),(1814,40546159957512831434937174097583816868),(1815,77379222417164391754752096),(1816,3837359656632313913361),(1817,8707894644217054699668),(1818,71335183677956398759051412),(1819,8191345281055680061597),(1820,9445804950005765775456),(1821,75564985015906321535680656),(1822,73753109045613507321766036),(1823,56628405936150),(1824,572013783833624617),(1825,35738154827823),(1826,130307497607372),(1827,15906676954),(1828,1787958191875989522),(1830,66498041368780108037496965),(1831,70729687574825176061591709),(1833,69825498669118),(1834,9445804952204789227685),(1835,1099007517265797284),(1836,35738087735334),(1837,99516071190556),(1838,8670839012738215592111),(1839,32946955232150242298314756),(1841,436871705521209361),(1842,69827176415279),(1843,486444290798067741),(1845,7969898771131109802080),(1846,8449626716386238996644),(1847,486444290798067732),(1849,64382863906313925882445964),(1850,1153052362061488304),(1851,74356907868122320454705304),(1852,8449599694786998206597),(1853,7121289991997915218074),(1854,3837377677625947004933),(1855,414377900465627161),(1856,8449577176790941769861),(1857,71335072952453208495915140),(1858,257503920989310838320645865476),(1859,8523309094),(1860,75564985015906321267056784),(1861,1769948741168734212),(1862,237712598388855278441920086020),(1863,47832916992025),(1864,8043627187986475761804),(1865,11342651456),(1866,69219046800125506727731340),(1867,465521978473571079637641101456),(1868,29139809804293),(1869,2550341651),(1870,864796143493824639),(1872,1783486482649661516),(1874,436899197338927172),(1875,69825901060137),(1876,1067481769849749549),(1877,9076798001594171441305),(1878,83569192656981),(1879,56629009915926),(1880,1148542160934346793),(1881,1031427131153162388),(1882,69823350931509),(1883,3726467505962992566307),(1884,117112149655684),(1885,1031441426817654949),(1886,74357719574409956944035942),(1887,3984965149811403989012),(1890,66497856833785376934142085),(1891,490949539156008968),(1892,463922444504809545),(1893,29140078272532),(1894,35738087718957),(1895,756640475553046560),(1896,128657692196892),(1898,8449599696438547783828),(1899,129205166456876),(1900,15906676780),(1901,121510733455388),(1902,382835108740366361),(1903,8707768532430694457440),(1904,1031445275377049801),(1905,9445602264933595349150),(1906,9003002018649834406021),(1907,4706063786954326470570747131904133),(1909,1044961021390069893),(1910,105564659490869),(1911,314451883064017922865678647300),(1914,9445732875368223940704),(1915,9445602263832204656703),(1916,95668787273893),(1917,1004359347591594057),(1918,67103352950441143751106712),(1919,1099004216314462310),(1920,77379812740001846319915153),(1921,75566940623002805772632227),(1922,1053968221517553861),(1923,125357748199465),(1924,75566940623002805772705955),(1925,103910627254313),(1926,1026937271796539457),(1927,9408965512754416566462),(1928,105565599014965),(1929,905319193217540233),(1931,1153052362330144913),(1932,95668317429913),(1933,941309501624582152),(1934,8707894651364685750405),(1935,572010483352567833),(1936,35737483599894),(1938,9445795942808658911377),(1939,77380034168475377247715372),(1940,255046177048789305468658098201),(1941,7969700589106730508421),(1942,9076843043631986950203),(1943,3984965149812410720301),(1944,9002853380617993003156),(1945,240188780772613882345525837848),(1946,117110136389781),(1947,382841706011459613),(1948,69218567076679453313663109),(1950,89070979195029),(1951,38387896255756103330775116),(1952,102266661511229),(1953,46732801245209),(1958,436884901003075613),(1960,125357748953229),(1961,572010484829167686),(1963,14499618276828831719456),(1966,117656267792479),(1967,8560081976655387877385),(1969,292768063659778077),(1970,292768064196681769),(1971,14647169704821623529523),(1972,29015916919841163728584713),(1973,14610109570293113913372),(1974,436896998315434013),(1975,31435650401693764931584017),(1977,119311307055190),(1979,8449455557607683244172),(1980,1062977069368344687),(1981,85768417288277),(1982,761197407736316041),(1984,14647039075689861029892),(1991,292758717542432797),(1993,8449581680390435315910),(1994,56826413320329801267052684),(1995,103916399665196),(1996,3726656680789190975524),(1997,117108257234972),(2003,604183655912936430039031128212),(2004,463926292795433001),(2005,292768063391244305),(2006,968376734759198867),(2007,73752924452054386326274194),(2008,3800470659438259503139),(2019,463926291318808617),(2020,46733271146521),(2022,117653918883908),(2024,216058195787780),(2026,46733271146515),(2027,103916399665180),(2028,8154420250116200046739),(2031,68916889258320926084333709),(2032,99516876472364),(2042,102816351010948),(2043,47832917041177),(2045,972895729025278014),(2048,1053962173867958469),(2049,8449581680389965389993),(2051,3800308529850533150724),(2052,9445804936813304217769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198c3428ef71065 0xcc44a9408990a2 0xaa404d8aee8323 0xcc60e3854e8137) (w 0x10261a6834f1449 0x254a238c2f91c75 0x11cc05f42ef85de 0x45c03d8e72817f)) (q (w 0x316c00f81b4891b 0x3bc3eb88110b62 0x6d62fd86c4803f 0x288a1ffc00307fd) (w 0x254a247c45b1c4e 0x13b446d444b8896 0x84525449b9aea 0x2c6401d88588043))) (q (q (w 0xea427984471196 0x4ac4b28b33074e 0x141606e8b14888f 0xda442e849310c5) (w 0x2f2c12e8eaf06e2 0x11c39e8ccb129e 0x71c23e45318552 0x1c6c2788ba3105a)) (q (w 0x232c00a87dd074a 0x239a29ac34f117e 0xf940938af106e2 0x97442c834f0a6a) (w 0xd3e12782a91d36 0xf9c38d812b09e1 0x2164465834f1332 0xaa474d825d049e)))) (q (q (q (w 0xf946708534849f 0x32ac01d8c3b1d5e 0x14c412782d11686 0xaa439d8e9b018a) (w 0x9760208c8c849f 0x24f21a7c7930189 0x11444a94535932a 0x113e227895288a3)) (q (w 0x254a1c6c38d12a5 0xe2c4a942818502 0xa4614889528717 0x254a146c28d12a5) (w 0xa0c4a9427b84f6 0x153e3c689528507 0x116230ac78512a5 0xcec4a94459860a))) (q (q (w 0xcce19989528677 0x254a14bc305052d 0x1f44a9407780ee 0xcde19b895280fb) (w 0x254a19ac33512a5 0xc1417f43398672 0xc06182830085ff 0xa52040c3050101)) (q (w 0xe1c4a94295860a 0xbce1798952870f 0x254a03cc07912a5 0xbdc4a946858f0e) (w 0xdfe1bf895285ef 0x254a1c8c39112a5 0xca44a942ed85da 0xcb619689528653))))) (q (q (q (q (w 0x254a178c2f112a5 0x1cc4a9407180e2 0x1a8e50b895280e7 0x254a36acb0b12a5) (w 0x21944a946d79642 0x1c761828b2a8e23 0x254a39bcb2912a5 0x2b844a9477f9706)) (q (w 0x1e1e5bf89528f0b 0x254a3c4ccdd12a5 0xc14680478b998e 0x202e6be89528f1b) (w 0x2d6a40bcd4b12a5 0x3a544a94833860a 0x21c61828de890cb 0x254a43dcb8b12a5))) (q (q (w 0xbd44a948879236 0x222e47d895285eb 0x254a447ceeb12a5 0x2b344a9489d9dce) (w 0x22a67598952913f 0x254a13ac27512a5 0x1e3c4a945098a12 0x22ce1828eec8f1f)) (q (w 0x254a0fbc1f712a5 0x3b144a948bb9eee 0x233e1828a36917f 0x51a1d6c3ad12a5) (w 0x25444a94147860a 0x1d7e3af895291b7 0x254a1bbc37712a5 0x3f644a945ef8bde)))) (q (q (q (w 0xdee1bd895291bf 0x254a192c32512a5 0x24c44a944918922 0x1e063c0895291c3) (w 0x254a318c3050c61 0xc144da43098612 0x1e46182879091f7 0x254a191c32312a5)) (q (w 0x29344a94901979a 0x246e5b989529213 0x254a498cbe112a5 0x2f3c4a9493397ba) (w 0x25465938952927b 0x254a4abcb8112a5 0xc145cd47058e0a 0x265651f895292df))) (q (q (w 0x254a2adc55b12a5 0x32f44a9499b9986 0x26fe5018952936b 0x254a22fc30508bd) (w 0x361c4a949d99b92 0x1b6e36d895293d3 0x254a501cf1d12a5 0x2a9c4a942cd859a)) (q (w 0x28de5b08952942f 0x25a51dcddd12a5 0xc146fa4097860a 0x290e7988952947f) (w 0x254a526c30517bd 0xc1418d41298252 0xc6e7488952860b 0x254a164c2c912a5)))))) (q (q (q (q (q (w 0x15842e34197832e 0x92436d45c78aba 0xd6c1aa81908db7 0xd6e1468eb886ab) (w 0xa3413d8eb91f4d 0x38644bf495387a2 0xf5a532c92d130e 0x3ae21adc8e106b6)) (q (w 0x1fdc7cb89b50ab6 0xa3413d8eb894e3 0x46c1468afe9543 0x244c1ad85ce9547) (w 0x3b626680ec954f 0x2b362c580e10b5d 0x368a570c7551cad 0x128c2528dad013e))) (q (q (w 0x251a04fc7330d9e 0xc0c19a4aff93a6 0x11044964b0b8016 0x9d445f800e8883) (w 0x22fe0ba8a37089e 0x3c822bcc5790cb1 0xc4507412f825e 0x3b646f887011c6a)) (q (w 0x283e53289468063 0x376c4f184fb1649 0x19f444186c50fc6 0x278e42885f30c96) (w 0x36ba532c2ef0665 0x15dc2154b1591aa 0x1e9c15b89f68857 0x49406c814893ef)))) (q (q (q (w 0x30041548bee824b 0x41c44f4b218e82 0x1e7c5054b278766 0x1b2c25f8f1a9653) (w 0x9ca595c5f31a72 0x364626427384fa 0x2d6e6e587cc967b 0xde461d8d6b1159)) (q (w 0xb445a182cf0076 0xee39d82a91956 0x201c55083d10b99 0x22b63f58bb686f3) (w 0x17347d38f510675 0x4460888a791472 0x319c6b183411385 0x9445784aa18ade))) (q (q (w 0x11c282853096bf 0x2d8671788d48a63 0xf025b9c8511169 0x33f25bfc2510742) (w 0xff475b4b818716 0x100a1fecc370542 0xdf41a381651032 0x11741f082b1010e)) (q (w 0x15dc51d4087873e 0xac62ca8c7882cb 0x201c52189511e69 0xdf676c8aca868f) (w 0x1e1c4ca80770675 0xbbc0bd81770122 0x1de1db841d083e 0x5de4d882a916d9))))) (q (q (q (q (w 0x362a0bdc59714e1 0x1aac35385430cca 0x19961d88f028807 0xcca40cc6a10a25) (w 0xed44978e3b071a 0x131c4018c4105e6 0x29c63ac8906871b 0x2db64288ddb0591)) (q (w 0x2e0e4b5826318d9 0x24b44c38ff712d5 0x87e10f8934970f 0x2e2e2ff89e71179) (w 0x30a2598c8051661 0x3e541d64b9b81ea 0x194c49a4b9d80f2 0x28a613c8a289747))) (q (q (w 0x272408085991a2d 0x2c1a4e4c80309ae 0x9441508a27174e 0x2ede0ba8a4c974f) (w 0x38425e1cb5508a9 0x33a5e6c9351d72 0x334211841b03b2 0x2f3e10c8934819f)) (q (w 0x2dfc55283171865 0x16a44d64bdd8e82 0x2bbc59a80e300a2 0x1bac2d18f0d073a) (w 0x25dc4288bdd0302 0x3c3409f87411962 0x1d8c13486eb0b46 0x168c7868977131e)))) (q (q (q (w 0x21424d6c6eb131e 0x24d421d89771b6a 0x263c2d18f0d135a 0x39946cf49ad8dd6) (w 0x2506001894097bb 0x2b3a5efcc7d131d 0x2f8606b810b1ef6 0x9ca554caa91ccd)) (q (w 0x38725ffc4d717da 0x2a0a600c5950bea 0x2a0e0898e1d1d76 0x24d236dc8df0db5) (w 0x11c474b48df93b6 0x46608c893488e3 0x3c620d2c1a516b1 0xc4c347a38f46))) (q (q (w 0x262c622895a93b7 0x1de429e86151c8e 0xa0e141837a96b3 0x1ff43bb83af16b1) (w 0x3c6417d87a30ff2 0x113c03c828285f7 0xadc3a7872696b3 0x3b5a15bc7f30ffa)) (q (w 0xadc4bb88cf1d9e 0xebc3d182fb1dae 0xbee78c821703c2 0x14fc26f86571225) (w 0x38f42fb86950c9e 0x1fac09f898f0316 0x86410481090ffe 0xbbc18d421985f6))))))) (q (q (q (q (q (q (w 0x233c76747a3889e 0x1ec61bc7a3181f 0xbec0f083af0a7e 0x22fa61ccf190412) (w 0xebc0f08c39181e 0x188c61b48bf8432 0x1ea430988bf0346 0x3c640f083af0fe6)) (q (w 0x68e10c8209042a 0x86649f84691ec9 0x22fe4678aff12b5 0x22fc22780790759) (w 0x8241d7839b0346 0x3ce20d1c21712ee 0x2b9c4c343ad80f6 0x38dc331898512fe))) (q (q (w 0x273c1af80bb034a 0x13ec1708df702b6 0x1fcc4fb83830eaa 0x14fc64e8f190ffe) (w 0x42402a828b075a 0x1fac10b82fb0346 0xada0d2c2090ffa 0x22cc34e42b78f4e)) (q (w 0x6944c583af12b6 0x3c640d18b59042e 0x10647ca831a8347 0x68c0d881a70c52) (w 0x69622780790212 0x103417dc4131bf9 0x138420b43ad949e 0x10363f587fd0e02)))) (q (q (q (w 0x22fe0d884110351 0x194e32986011c21 0x69c4c3802f1b75 0x117c4c78d9b0006) (w 0x1ffc3f987eb130a 0x4240d18449034a 0xd2c41a445f92ee 0x3ccc73287990faa)) (q (w 0x188c03d86588fab 0x366a015c02b034e 0x117c2d1802b0a8a 0x4240d189770892) (w 0x3cac3568e4c8057 0x36bc28883570122 0x1a0c343884f027a 0x4241db87f3075a))) (q (q (w 0xac4bb84490346 0x3e54011815e827b 0x251a011c10903b6 0x1c9c398895b1a86) (w 0x36bc1ab835306ce 0x15c27d8a230122 0x57c2f68f2b0072 0x68c08487f30ffa)) (q (w 0x15e1d787ff034a 0x54c511806f0441 0x54e22488d5097a 0xbee22482fb1445) (w 0x8c34b815300ad 0x193435786ad0d62 0x4f401583ef0892 0x2c52011c1a312ee))))) (q (q (q (q (w 0x6ac0b6805790a2 0x112401582fb0046 0x8e0d1810912ee 0x263c24b88b31d69) (w 0xebc01181a512b6 0x1c1c3aa83f08057 0x1c2209ec02d005e 0x54e3f587fd14e6)) (q (w 0x54c270806d0a7d 0x6a4311806d9c8e 0x1fe43fe8411081e 0x188c20c806c82a7) (w 0x1ff40a981b1034e 0x1fac3fe813d0ff2 0xac45981a30212 0xebc011849712b6))) (q (q (w 0x26244c5402b834a 0x8c0d2895b0056 0x1e0c3844023875e 0x1ffc51c897e8057) (w 0x1ec61a406d8fd6 0x1ec43dd87a10a7e 0x1fcc1d688431092 0x257209ec64f0ff2)) (q (w 0xc23489870bee 0x68c084813d131e 0x22cc6e8413d8046 0x1c0c4c54153892e) (w 0x1ff44e883c1049a 0x125c45987eb0736 0x210c42487b70f62 0x4f40a9898f075a)))) (q (q (q (w 0xebc3fc87f312b6 0x8c0d281a30212 0x244c01788be827b 0x263c3d0861282a7) (w 0x14fc03787f30316 0x1ffc71b88bf00f6 0xb4017853f0056 0x4fc71b88bf00f6)) (q (w 0x8c0d181090ffa 0x1ffc1da813d0ca6 0xa2c570402b8fd6 0x125c45982050432) (w 0xeb448588428433 0x1fcc10c8353931e 0x8c0d181090ff2 0x1fac3ff83b50ca6))) (q (q (w 0x14fc1d781a512b6 0x4f4015864d0c8e 0xac0c583528057 0x1fac09f813d0ca6) (w 0xed43ff87f90fe6 0xae01181a30212 0x1fe43f983ad1e1d 0x15c0008946827b)) (q (w 0x23143c983ef0f3e 0x69438e802b12ee 0xac4bb82fb076a 0x2a3a0c5c1090346) (w 0x13e44bf872f0e8a 0x1fcc3fe85fb0c0a 0x2eec0908e3e8433 0x24420c87c703be)))))) (q (q (q (q (q (w 0xed462187f3123a 0xfbc4a383af12b6 0x12f401186c90166 0x68c224810905f6) (w 0x251c12d8219070a 0x310c1b3818b12b6 0x112417d84bd07de 0x694015810912ee)) (q (w 0x2ce1da81a3075e 0x19640d5816d11a9 0x112417d84bd0166 0xac29e853b12ee) (w 0x262a059c1090346 0x1e0c4ad8985135a 0x11240d584190eee 0x1fe43fe86590d32))) (q (q (w 0x8c09e853d0a76 0xebc08481a3034a 0x25da09ec0b30316 0x2cc015818b90a2) (w 0xc0446240b3827a 0x2cc0d28057070a 0x112408482fb097a 0x235202bc3b50346)) (q (w 0x8c001898714a2 0x263c08481a305f6 0x210c22484bd00ae 0x8c08481a305f6) (w 0xac4bb87f90fe6 0x22fc03d853e80af 0x134a09ec7ff1c6e 0x20b45b241df8302)))) (q (q (q (w 0x1d1c000c0010faa 0x210cc1bd0e62 0x2edc3934001837a 0x2f0420687b11c8e) (w 0xd4e1da87f30ffa 0x8641a9873b0001 0xc4c389ad1316 0x4fc4c2894703be)) (q (w 0x15c01581a50302 0x8c059813d0c6e 0x11244c781090346 0xfbc4ad802b12ee) (w 0x15e01583af12ee 0x15c0158adf12ed 0x15e3fc87f30046 0x42402b82fb12ed))) (q (q (w 0x276a02bc02b0346 0x263c01785cd0bee 0x1fac3ff83b50ca6 0x276a059c10900ae) (w 0x264101413d8c12 0x3ccc602850d0d56 0x1b41f181bd08f2 0x4840678eab09da)) (q (w 0x12fc01485bf02be 0x2cc0d38419027a 0xe6c0c0813f131e 0x123429f875d0ff2) (w 0x11240a986370c9e 0x1ffc1da865312ee 0x8c01580570fd6 0xa63f981090346))))) (q (q (q (q (w 0xbec3fc87f315bd 0x68c011802b12ee 0xed400780290212 0x13146d34023876e) (w 0xae0238b188053 0x15e368877b0de1 0x1f3c3e9875b0f3d 0x3882036c6b70c0a)) (q (w 0x1cec4a1409984be 0x3c344c040b38e66 0x9ac72f40cf92e6 0x54e40684f8827b) (w 0x37ba0d1c57b0fa1 0x1d6c3d341a58cfa 0x1f2a101c7d30f9e 0x19f40da42198f4e))) (q (q (w 0xbee1788776836b 0x261a1a9c4731929 0x25da1abc9851d5a 0x2e8c65d43ad8882) (w 0x246a206c0d701ce 0x2a2a207c2ef1bb6 0x18d2208c8030ca2 0x2aba22fc67d1dfa)) (q (w 0x12363f887fb102a 0x1cc44bf86dd1645 0x261c39d84690e8a 0x4841f344d3931e) (w 0x33c4bd859518f2 0x19c234898709a6 0x1d0439d8745092e 0x48411d40cf931e)))) (q (q (q (w 0xf9c0f088f50216 0x10e430284a9126a 0x81449e892d06de 0xeec6938985002a) (w 0x1cec36e87410e62 0xc4ba846900ce 0x42c6b4895a8217 0x207c067898f00ce)) (q (w 0x42e03e8d08819f 0x2c8c66a845b099d 0x14fa102c7e70fca 0x1b7440289ed0c42) (w 0x8ee428857b171a 0x1b2c0308dff1e01 0x13dc2fc8d5d0a5a 0x133e2bd89e710a2))) (q (q (w 0x8ec4968447130d 0x1cc41608839099e 0x201439d86dd0e8a 0x1d144bf8985103e) (w 0x1f3428a8728888f 0x23b21acc38506b2 0x111474444d38afe 0x134c3bb835905fe)) (q (w 0x12ec5c642ff8f3e 0x1fb44108a850a2a 0x28cc007853f05fe 0x27b441c8667067e) (w 0x196472286dd100a 0xbfe36e880513da 0x3c221accbc113b5 0x25ac406859b128a)))))))) (q (q (q (q (q (q (q (w 0x19c0018e87130e 0x201416083590e76 0x111c4bf82ff0e76 0x207c3a2898f0e62) (w 0x135408542ff8e76 0x2f04526887a8217 0xf844c3867108b6 0x5d41ce80670006)) (q (w 0x1cec160853d1046 0x19e3a2897f126a 0x391c76b810b0a7d 0x664238800e86b3) (w 0x21c40ca807500f6 0x159c3f587e512de 0x15d44f684d50bc6 0x3d4a03dce470a7e))) (q (q (w 0x2f6c4c38b1709da 0xd6403d8bbd0f3e 0x1cc4160807b80ce 0x190449a873b0dba) (w 0x6663a2863712fe 0x1d745de8f5d1e7d 0x28cc3f185a686b3 0x12223c8150dba)) (q (w 0x27bc3d385fd1b32 0x3cfa238cba50b36 0x261c3348587147a 0xd64085853f08e2) (w 0x20541cf8a951db2 0x6621acc6dd12d6 0x24d44bf83590892 0x18dc320863f0c72)))) (q (q (q (w 0x66639d87450e62 0x1cc4160844900f5 0x1d144bf873b0dba 0x19a46f3407b926a) (w 0x2ef43cf89870f9a 0x11c425f8fcc86b3 0x42c1ac853f088e 0x205454a85011db2)) (q (w 0x1cc449a807b12d6 0x25fc0cc873b0dba 0x12fc2ea407b8e8a 0x3d450a8c1f15d6) (w 0x24b44ea89da8217 0x9f41488b7b001e 0x28cc6f887e3049a 0x37fc2fe892c86b3))) (q (q (w 0x16d432c898701de 0x111e25f84d51586 0x22921acced906b1 0x3e5446a87cd175a) (w 0x196472385750ac6 0x35c2248067042e 0x2dec575896b125a 0x111c1ac825b152a)) (q (w 0x1cec3a2897f00f6 0x1cc40cc810b126a 0x26144c782ff103e 0x1402033c2ff12b6) (w 0x3d472387d3183e 0x15ec5c681df126a 0x2b3c4c3407b90a2 0x188c36485f90217))))) (q (q (q (q (w 0x77c49a80f500f6 0x25d44f3857b171a 0x214439d87310c6e 0x17e4331835680f7) (w 0x15ec45a86cb0d8e 0x1ec4bf885113ce 0x1cec40f8067130a 0x25dc17f895b0e8a)) (q (w 0x17d46ff4067819e 0x2fb400189870032 0x168c36e8a5d1c8e 0x207c033897f131e) (w 0x19e39887450e76 0x3be203dc2450eed 0xfd2067cc9b16b6 0x24434086c50c02))) (q (q (w 0x3c1432588730b02 0x28cc3d3879f1bb6 0x280a0ccc8511006 0x147c3e642ff8d0a) (w 0xd664288b8a86af 0x111e370827f1455 0x1b22238c57f1e49 0x1f4a25dc5f90cfa)) (q (w 0x21446ca44d38b02 0x1e9c1af872889c3 0x14460d889348a1b 0x172a28ac7f91bc9) (w 0x15162cb86010c96 0x201c2e58d1906b5 0xd6e3ff835a8acf 0x15243e4457f900e)))) (q (q (q (w 0x169e4288d908a93 0xe741e0825b1785 0x39245a145d5884e 0x11f623e88811182) (w 0x2d42304c683131d 0x484354814d0ad2 0x344427b8a2f0cc6 0x184e2fa85950e9a)) (q (w 0x14fc15987fb0821 0x17fc26b875314fa 0x1bda323c80317da 0xf5a327c5430a8e) (w 0x194e12682cb1602 0xf844cc879719c1 0xf1c62f83c08cd3 0x11b6177846c8ce3))) (q (q (w 0x2e82341c44f1269 0x273c19a46859be6 0x5d42bc804e8d5b 0x3e540d380910e22) (w 0x21a2bccf1900f2 0x22bc451845d013e 0x9640cd80071122 0x8cc72c40878852)) (q (w 0x390a043c08704e2 0x27e59c8ae90d0a 0x3c6403c85790361 0x291451b846d001e) (w 0x3cf42278023131e 0x3f5454041b184ea 0x25ac7a08a7708c2 0x10a62278b9c84e3)))))) (q (q (q (q (q (w 0x10a40078fad13b5 0x9d40d88f3d1e1a 0x544968db7126a 0x299c04341b1930a) (w 0x9c41cf8a771faa 0x36dc0d8896b1e82 0x27a043c98512b6 0x20947ea84351a26)) (q (w 0x26144ad8087086a 0x2adc7b388d8810f 0xf0204fcc29078a 0x9c64128fd51be6) (w 0xace401853b0565 0xc9619289571c9d 0x315a214c3b70db5 0xbdc0c8444f8fca))) (q (q (w 0xe261c4831a88c3 0x242403c81af0396 0x11047098429001e 0x125c7888275084e) (w 0x11b621b8935086a 0x113c20c84150649 0x9d47098429001e 0x3c03c81af08da)) (q (w 0x109c2208e130852 0x24d424b8f1104ea 0xe22192c435086e 0x384c214800f00f2) (w 0xbdc49a842704ea 0x168c21b83251da2 0x10d424b8f110882 0x69c52781ce8713)))) (q (q (q (w 0x23c045816d0836 0xc9476882f70712 0x384c214800f00f2 0x9d421384410b46) (w 0x24d421a84971e22 0x311c27c41cf886e 0x3c03c831a864b 0xbdc46d81f702da)) (q (w 0x9d4213853b0a7a 0x24d40e78023086a 0x7de24b8f11086e 0x5b403e87a30121) (w 0x92436b875f0a7e 0x8e01182751e7a 0x8c6fd81b103bd 0x10dc49a8435084e))) (q (q (w 0x7dc0e784971e22 0x7fc22e84a48047 0x73e33f898e8363 0x335a0efcb95131d) (w 0xc544e441f7808a 0x9d63008d1a8493 0x33ca18ac12b07b5 0x1fc43f186af0d6a)) (q (w 0xe2678689848637 0x27521edc28b13c9 0x3b640cb4419901a 0x10a64038c4a832f) (w 0x178a0bdc3af02f5 0x1b7c17f44358ea6 0x10de75c8dea85ff 0x2fda227c0231671))))) (q (q (q (q (w 0xe2c184446d8fce 0x43e402810e8613 0x29ba2bcc80713d1 0x1d1c5c645e38eaa) (w 0x15f6302857c8cff 0x3b7a033ceb100cd 0xed42ad46b1872a 0xe5e1cb8a708ab7)) (q (w 0x2ffa332c8050cc9 0x180c54146b59006 0x1b6e41189ba8daf 0x3532172c3ab05c9) (w 0x166400647518ea2 0x1d7e3f98e76801b 0x3a923cbc7ff1f5d 0x18140e447a38b12))) (q (q (w 0x1ede36e89ca8393 0xe323ddc807154d 0x309c270438d84fa 0x20961d28e588fab) (w 0x12241ac74717b5 0xf4c4a9404986e6 0xd161a2849c87a7 0x6da24ec8510c41)) (q (w 0x200c01841b78372 0x6e6428879a8063 0x38b215ec6e70579 0x11e45ec4621900a) (w 0x1e6e3678af28dcf 0x21fa036c6b900d9 0x25c1be46b98e8a 0x20e61ce88cc812f)))) (q (q (q (w 0x27aa1d5c3ab07f9 0x206c4c743fd8bea 0x207640e898e9037 0x263a404c809131d) (w 0x20f44c7484d909a 0x21ce455898e907b 0x263a3d0c7a1131d 0x120c4c747a98f52)) (q (w 0x1a36346898e8907 0x263a344c689131d 0x121c4c74485890a 0x122e245898e890f) (w 0x263a244c489131d 0x213c4c747ab8f56 0x1a1e343898e909f 0x263a422c845131d))) (q (q (w 0x210c4c748419082 0x20fe41f898e9087 0x1a5a424c849131d 0x209c3d64697904e) (w 0x1a5641386948f5b 0x1a4a347c8270d1d 0x209c24a4693904e 0x1a664138698892b)) (q (w 0x24d20b8c1711269 0x65449a417382e6 0x5ae0b58934832b 0x24d20b6c16d1269) (w 0x5d449a419d833a 0x195e32b893482eb 0x24d203ec07d1269 0x40c49a407580ea))))))) (q (q (q (q (q (q (w 0x41608289348207 0x24d207ec0fd1269 0x112449a445388a6 0x85e10b89348893) (w 0x24d210ac2151269 0x68449a421b8436 0x45608a89348343 0x24d208bc1171269)) (q (w 0x1bc49a41098212 0x1e603c893480df 0x24d2039c0731269 0x82449a420b8416) (w 0x193632689348413 0x24d210ec21d1269 0x6ac49a420d841a 0x6be0d789348357))) (q (q (w 0x24d20d4c1a91269 0x69c49a41ad835a 0x5f60c0817c834f 0x196a03fc18100fd) (w 0x60408e465b8302 0x8a60c08228823b 0x8b232ec1810cb9 0x604115422d8302)) (q (w 0x6060c084588457 0x73c1c18b0d2001 0x269c3ac86c103a2 0x1b3c69244598af6) (w 0x2102413c79310e6 0x185451d487f8f52 0x22461c190089103 0x228e10e864d0d8d)))) (q (q (q (w 0x1b14683820d0121 0x229614f8e9a841b 0x20fc397860909f1 0x236a455c6e30f56) (w 0x76c34948af82e2 0x220a2f6c5ed116b 0x108a2e3c5950b8e 0x1a0c179855b02ea)) (q (w 0x23063b8833a917f 0x23167cd8ba30b91 0x287a466cedb143d 0x122415d48db8c96) (w 0x23d67cd8aaa91db 0x3e6c484cba30b95 0x168c6ab490b8c02 0x115e3a68456923b))) (q (q (w 0x24d6331812108ed 0x2ec249fc0730359 0x17cc175860907fa 0x21cc63d43fd8b2a) (w 0x241e3a68906928b 0x21dc50080c11945 0x255e055858292a7 0x69c19d829b02fd)) (q (w 0xc0408f81aa82ff 0x20cc63184230436 0x154208fc53d02ea 0x1df4321806b0986) (w 0xac445a8d1080d7 0x1f9c3f1872a8537 0x12f410783f4916b 0x91e3728246841f))))) (q (q (q (q (w 0x14962928dd90a59 0x5e24b7c0ef1389 0x5e629e808f0602 0x74a10cc3850431) (w 0x97c55b41d383b6 0x16f425641db898a 0x12b61d88807048e 0xf841d2899d12c5)) (q (w 0x12b44c286590c12 0x12143118ef90576 0x210441f845b0906 0x21344048637053e) (w 0x16f63a6874710e6 0x258e40e881b0a7d 0x2f1447345bd8b7a 0x97c49589671d36))) (q (q (w 0xd9c1f58947059e 0x6cc2438841148a 0x16f45be850111aa 0x202414f87310e8e) (w 0x1f220d9c873109a 0x14fc27c85750ac2 0x1c9440e881b0d1a 0x121c3728841108a)) (q (w 0x213440488d51886 0x12b432c45bd90e6 0x188c3578ef90576 0x258c420883f090a) (w 0x6cc2de8b7d0fa2 0x6ce404884d10e6 0x1abc32c883b0d1d 0xf5a256c3b10dca)))) (q (q (q (w 0x114c46f468f8232 0x25fa46fc65d0cb2 0x161406b898b15ee 0x7640ea8bb1034e) (w 0x261432f8453097a 0x13e404880811076 0x15ec35f85810d6e 0x1e0c30a84ad11be)) (q (w 0xec4120853f0e4a 0x6cc00586e50572 0x12f20eac7d10f96 0x197c32c84530d7e) (w 0x78435586be895b 0x1f442b48637097a 0x1b8c1928a848b0b 0x19742bd83c90a7e))) (q (q (w 0x12b4403858508a6 0x1f440ea82bb06be 0x1b7428d894c83ab 0x8aa192cc871512) (w 0x3aa422884bd07d6 0x23c1af8583064a 0x192c12382bb011a 0x1f443e588071db6)) (q (w 0xc960ea86250a7a 0x18dc25e81e10d55 0x196c22987d10ad2 0x76423b89da895b) (w 0x12b4511835f092a 0x189431181b3120e 0x69c1ea8246895b 0x23405580b10576)))))) (q (q (q (q (q (w 0x196c22984ad0b06 0x75431286290fa2 0x17ac70440b1864a 0x125415d81d90dca) (w 0x1e420ecca2306be 0x11441e783c91916 0x160435b81d9097a 0x1894058857b0d7e)) (q (w 0x1f2c0d981d50c46 0x36244c340b18fa2 0x261a0ecc92d03ab 0xae496897f0056) (w 0x24b44b58c61130d 0x11141e4c3eb064b 0x38e21e7c80d0366 0x1c841228e3b0732))) (q (q (w 0x21443f687f30e3e 0x1e0c47d861487ab 0x182c5d1817d0a7e 0x1a5c46186c907ae) (w 0x22c2c082270c52 0x21442b08e3b0846 0x2cc475444ad888a 0x476007811d05e6)) (q (w 0x146e06a80d70215 0x14c180832d0169 0x182c28d811d0016 0x12042c086c90276) (w 0x261423f84af0962 0x19345b1842318c6 0x189c31486250c96 0xfac1d7853f0c46)))) (q (q (q (w 0x158431b844510a2 0x1f4429180b480a7 0x27f432f84af033a 0x14f43b58b891096) (w 0x214422283af00a6 0x182c35b86bb0ac2 0x12542d3411d87d6 0x1b2209dc08d0116)) (q (w 0x12042c08697023a 0x39745c4884b1bb6 0x11141d780530a7a 0x14ba08ec8510792) (w 0x2112196c57b0e9a 0x2f7c29f43c98f52 0x368223fc66112c6 0x20fc42086af03ba))) (q (q (w 0x281a28dc74f1012 0x148e3ac857b10a2 0x14be24384850121 0x376c2c0860b0d91) (w 0x20fc242852f05d6 0x25da2c2c851108a 0x3144a345a78712 0x14fc32583ac8c17)) (q (w 0x374234bc76b0ac2 0x15846bf46bb8872 0x1c86494892c8e3f 0xe246e884391db1) (w 0x182c32688730f23 0xfb46bf89770a7e 0x1dac3c985610d2e 0x262c5258ed88d2f))))) (q (q (q (q (w 0x25fc4ba8e6f12be 0x261408e80e90976 0x192c3268873172e 0x24b429f860b128e) (w 0x1e4c2b087790c6e 0x1ecc3b587b10f5e 0x1a5e34b83eb07d2 0x10cc4b5881506a5)) (q (w 0x23c5d187ff1a2a 0xebc49243538c96 0x1a5c1a988010736 0xfac09c89fb100e) (w 0xd4e14f808f06be 0x198c4968315130d 0x20ec2db83eb0d92 0x376c15d83b1048e))) (q (q (w 0x1d3c14f81b306a6 0x2a145e987c10f7e 0x18543b7880710a2 0x6ce38f87710eda) (w 0x251c4c5825f0ded 0x46c2e684bf06a7 0x165462383b1001e 0x1d343a784f90be6)) (q (w 0x1e0c40387790e62 0x1c7c3b686150ede 0x310c058435f8366 0x165412383e90b6f) (w 0x1ebe403885109f2 0xcb43d8c3eb00c1 0x3c0400582470b76 0x1ebc29185ff0b6e)))) (q (q (q (w 0x15840d9835f0e4e 0x201c32588510d2e 0x6ce38f876d0ede 0x17fc78087b10a59) (w 0xd7e32588510af6 0xfac06b802b128d 0xae3f888071bf2 0x17043e884b507ad)) (q (w 0x9041af802b0d6e 0x201c42886970016 0x20343f9871f0f06 0xf3c25e402b8e46) (w 0xaec3e8850d0d7e 0x1a5c391802b1886 0x19c37b402b90a2 0x12fc4a387791316))) (q (q (w 0x184125832d049a 0x3c0434883eb001e 0xac39484f90bfe 0x1e0c32588510d2e) (w 0x1fcc38f87710eda 0x1860d9880d0fe2 0x261c12f88551055 0x1de4496898b12d6)) (q (w 0xfac40384ad128e 0x184398874d00cf 0x1fcc406880907d2 0x18543b787830366) (w 0x19a030c71f0ee2 0x1e0c398874d0e9e 0x202441d87710c2a 0x1db440385991002))))))))) (q (q (q (q (q (q (q (q (w 0x1c7c3b780610766 0x12d40d184f880cf 0x23ec01583d70e52 0x18543c188510d2e) (w 0x1664400883b020e 0x1841d9876d100e 0xfa4033871f0ede 0x262c61f897e8057)) (q (w 0xfa42808061928e 0x19e3bc802b130a 0x47440680b10e4d 0x3aa43b7876d0b0a) (w 0xfac1f4802b0ac2 0x214403387d10d5e 0x13b45a040b18d2e 0x251c4bf8bd50a7e))) (q (q (w 0x14bc08e880d125a 0x2c430a8451097a 0x15a435f85810d6e 0x1a5c2b080670fa2) (w 0xfac1f488510056 0x189412385b680cf 0x2034393853f0c4e 0x201436e847f023a)) (q (w 0x1a5c2b080670f06 0x19e1f4802b10a2 0x2e94029823b0649 0x15843c186dd08fe) (w 0x2eea029c74d0d2e 0x3aa408e88090b7a 0x1f4428080530faa 0x15842bd85230e9a)))) (q (q (q (w 0x14e01588510d2e 0x262c4bf80e91cdd 0x1de432680b1925a 0x14c033874707d6) (w 0x158429f802b130a 0x68c03086148347 0x14c03387470e9e 0xae3bc802b130a)) (q (w 0x14e01587790df1 0x19e015873912fd 0x24b44bf8531128d 0x14c76c806707d2) (w 0x26e444540538056 0x1de472380679316 0x6ce1f489468347 0x14c4c2864b0346))) (q (q (w 0x26e44c540538056 0x8ee753896a8347 0x251a029c3eb00a5 0xc963bc82bb8346) (w 0x158419286150a7d 0x192c34b85230056 0x1de403343258c8e 0x4744a384bb00cf)) (q (w 0x148c2bd802b10a2 0x75208ec3250d2e 0x24b4033864d0976 0x26142bd802b0c6e) (w 0x19e1f58851064a 0xe943678829200d 0x19c49089391286 0x474241852f0126))))) (q (q (q (q (w 0xac3bc83eb0962 0x116c4c286970a46 0x148c01580b3064a 0x12bc3e840678d2e) (w 0x15ec34b80670ea6 0x2c444c2406790a2 0x2ce31b864b0c9a 0x214435983c91bb5)) (q (w 0x1824175818e823b 0x21742c78e0e831f 0xd343ce826b1222 0x13bc6928a750466) (w 0x1b3c0c7898715c6 0x25fc4a3851b09f6 0x1dbc3b586610ef2 0x262c2b08ea90eba))) (q (q (w 0x20fa1afc64b1116 0x2c721e4c60905d6 0xb444db86f70a06 0x22ac41f829f0cc6) (w 0xf244c389b91012 0x262c3b7876b04be 0x3c1c4bf853f1116 0x15843bc864b06be)) (q (w 0x1314662435f8cc2 0x25fc4c589850e7e 0x1de431b835f079f 0x193421d80b286bf) (w 0x3b6434b8e4712b6 0x192c4c240b386be 0x360a256c35f1c8e 0x34940e28d730eca)))) (q (q (q (w 0x3b242608af51666 0x2b0c277801d01c2 0x25fc4c38acf0b0e 0x189c3268bdf0792) (w 0x2cc33086370c22 0x1e0c2b0853f095a 0x158472240b386be 0x376c242811c86bf)) (q (w 0x1d343ac82ba823b 0x18541af80b30ef2 0x17fc1d642bb9c02 0x1a1c42280af0d92) (w 0x15ec33089471122 0x2bc2038946815f 0x15ec33087d109fa 0x146c4a340af8166))) (q (q (w 0xb3a057c661015e 0x207c30a898b04be 0x1db44048727053e 0x15ec33087d106ce) (w 0x1de405781a30166 0x2112057c6150ede 0xe6446a852f0d0e 0x380415d87d1015e)) (q (w 0xd7c059857b0cc2 0x68e0f88ba2815f 0x19c297857d07e9 0x198431188450a46) (w 0x149a033c0b3015e 0x15ec30286c902b2 0x261456184bf075a 0x2f7c27e898700ce)))))) (q (q (q (q (q (w 0x2bc31186270c96 0x19e05986610c6e 0x158403389630791 0x2be5a480678cc2) (w 0x24b40acc5871cfd 0x261431b898712b6 0x15ec4bb811d0976 0x188c0e4864b0d2e)) (q (w 0x19c3d480b3015e 0x192c0e484410cc2 0x19c3d480af0c46 0x42a033c6610166) (w 0x15ec057cddb0976 0x47631b864d01d2 0x48421287f30bd5 0x784676814912d6))) (q (q (w 0xd740ea85f90976 0x1a5c4ad811d06c6 0x189431486270c46 0x18dc32680e90af6) (w 0x16bc1628d0c823b 0x39f412981e1029e 0x262c0858a750976 0x13fc398874d0ea6)) (q (w 0x2ba0eac9470af6 0x148c0ea87d1070a 0x1de431b80e9023a 0x1c84496857b0c9a) (w 0x2c42057c64b130a 0x256c76c811d8876 0x26143908053079e 0x192c3bc8637015e)))) (q (q (q (w 0x4744ad40af8c9a 0x25dc76c863700a6 0x18dc1e78ed90d76 0x193432580670ef2) (w 0x4741128ef4823b 0x1e44311898512ee 0x2bc033864b0c9a 0x192c32687910316)) (q (w 0x22644bb40af80ce 0x1f746e1895b00a6 0x222c0338947136e 0x2e8c4c5897f0e7e) (w 0x1de40578e47079e 0x54c5dd411d8c6e 0x92a0a9c74f18f6 0x17340898f350ebe))) (q (q (w 0x62e40385f30b2a 0x3b24692882d0945 0x756367804919ce 0x7344c3818b12b5) (w 0x95c25f84c303aa 0x29d43cd86ef049a 0x1d740a984fb0d9e 0x21da0a9c97f0e7e)) (q (w 0x12945bc836b0382 0x10e423486690946 0x25dc21c8153053e 0x16820a9c97f0e7e) (w 0x54c029895b0876 0xf3c39f8ba3023a 0x19c3bc863712fe 0x1dac723898b1116))))) (q (q (q (q (w 0x2bc29f87710eda 0x13fc48e411d8ac2 0x391c4c5825f0e82 0x197c192895b0876) (w 0x47429189471116 0x1584057853f0ed6 0xac76e895a82a7 0x1d043bc89b910aa)) (q (w 0x474291894704be 0x262c2b0853f0ed6 0x2614057888b1c8e 0x261a015c1531746) (w 0x1d343ea85251b3a 0x26144c5857b1372 0x24b430286c90cc6 0x54c5d1821f0056))) (q (q (w 0x1de44288523128e 0x14fc3b58e471116 0x4742bd8561015e 0x4764c4895a8057) (w 0x22644a3815387da 0xac4bb83891746 0x2bc4458e471316 0x7c4638418b80ce)) (q (w 0x2e8c21c818b125a 0x222c01589770712 0xae03380af1c8e 0xac3e586bd0f99) (w 0x1d3c23489a9015f 0x1944325853f0f3e 0x62c44c89468317 0x2cec4ad418b9746)))) (q (q (q (w 0x2d4c0c941cd87d6 0x25fc6b181d5925a 0x2f540ea42bb84be 0x36020eac97f09da) (w 0x2cf40a684c9036e 0x4ac0238c670a26 0x20340e68987125a 0xc9612f874112fe)) (q (w 0xa7c63381cd1259 0x15a40ea832517a6 0xaec1b383710f9e 0x115c4bf8ba304be) (w 0x1e7c0c5897710a2 0xac328864b0a7e 0x251c3a78a0a839b 0xac0c58977039a))) (q (q (w 0x1944325853f0f3e 0x2a6c0c3814c8317 0x25fc0958947008e 0x24b44c3845707d2) (w 0x25dc1f5883b10a2 0x10e44ad8821075e 0xac0c5843b0866 0x14fc371879f1746)) (q (w 0x1f3a0c3c6510c96 0x1ec455418b96c2 0x202440d851b08ae 0x1e7c37181870cc2) (w 0xac328864b0a7e 0x206c5548616830f 0x2b0c4c383c9103a 0x198422b897f098a))))))) (q (q (q (q (q (q (w 0x61c4c2802b0c6e 0x162c09e85a8839b 0x13142d685b50b12 0x115c4bf83cf0e7e) (w 0x7341c4897710a2 0x2614375802b0c6e 0x291c4ad413d830e 0x2b3c59b80e9039b)) (q (w 0x2aa44bf87d5130e 0x1e7c1c4897711ee 0x61c4c2813d10e6 0x182a09ec6eb0c6e) (w 0xd9c54841878f26 0x251c12f81870f9e 0xaee42886b103ab 0x1bac015838912ee))) (q (q (w 0xc962d1857b027a 0x2b7430284ed19ed 0x243c074879d125a 0xa9c4d588590e26) (w 0x32c4167877d0546 0x251c12f89b90b66 0x1f243e7875906ce 0x2b34330857b0d9e)) (q (w 0xc9447b813d0e66 0x1492153c6370056 0x17e40ec4325967e 0x1d6430541d98c0a) (w 0x2b7427681d9064a 0x18dc47b82a70f26 0x168c2bd813d0dd6 0x15ec1b78cf683b3)))) (q (q (q (w 0x21440ea42a784be 0x1ccc153897703ab 0x1d644a3857b0d9e 0x198430486c8854f) (w 0x25dc1d68389179e 0xa9c27e81d506bf 0x168c2bd86eb0eb2 0x13f415d835e83ab)) (q (w 0x1bac01581d5064a 0x14f432f857b027a 0x7562d181d90a76 0x1ac40ecc24f128d) (w 0x75430283ad125a 0x75609e802b0b46 0xd9c153c1870f9d 0x1b3c399802b19ee))) (q (q (w 0x7544c285ff0af6 0x13f4428894704be 0xc964bf82bb827a 0x15ec15d85ff0315) (w 0x25fa0c5c8510056 0x182c3c9818b0e7a 0x24b409e894704be 0x25fc04c818b930a)) (q (w 0x62a15dc13d128e 0xa9a0c5c2bb03aa 0x18141928e2f11aa 0x214401584ff0af6) (w 0x2ec2153c13d0316 0x165435788d5026e 0x1e4c4c387c90f96 0x2144015860b1f52))))) (q (q (q (q (w 0x1bac3ad897f128e 0x2644c282bb8c02 0x251c09e82a712fe 0x5c40d5418b8316) (w 0x7c41f6892c854f 0x10e41a3896a864b 0xd7e1928c71085a 0x25ac3fe87f31e59)) (q (w 0x201c24b83470922 0xd344688d74870b 0x20c43318d11130e 0xf9c3ec823914c6) (w 0x5c406a812107c6 0x9dc143899f1d72 0xe1431983af07ae 0x201c21383ed125a))) (q (q (w 0x25fc1af811908d2 0x1d442e44239928e 0x7fc2ff8ba30b96 0x8e463883ed125a) (w 0x251c4bf835f0232 0x1cc439987410e7e 0xd7e4c58389100e 0x267c5c3853319c9)) (q (w 0x166480084d9001e 0x236c58285cb0b92 0x24b40ff85ff1746 0x129419283ed0232) (w 0xf5a1e7c80708d2 0x11a45c384ad9fae 0x1ffc2ca8599133e 0x32225ac119100e)))) (q (q (q (w 0x270425f80d51746 0x267c2348a1102e2 0xebc7eb83d7049a 0x1b0a064c119100e) (w 0x198c0f085ff1746 0x118c61784a51382 0x24b425a80c912d6 0x5a064c3ed079e)) (q (w 0xc9463840178efa 0x17d47fd40c98192 0x12444b58b87185e 0x35640384971486) (w 0x2340458e9d10f5 0x222c2a7807f1046 0x10b44b5844b0e6e 0x35408d8f350232))) (q (q (w 0x125c2ed849907da 0x17fc484408b884e 0xc940ff8119096a 0x8e206ac92d100e) (w 0x13fc16087590116 0x11a406a84a906ce 0x262c1c480c907da 0x215426482b48117)) (q (w 0xdcc18b86f70de2 0x10b408c40c9861e 0x1d3c1a3838512d6 0xf206ac3ed084e) (w 0x3cd40a781490462 0x1c54718403d81ae 0x3a1c4cb83131346 0x290c4b58b871922)))))) (q (q (q (q (q (w 0x1b9c06480d5007a 0x201c25283ed125a 0x2e1a064c97f0582 0x3d4428880d59fae) (w 0x46425a8cbb0b9e 0x24b44e081f11746 0x32424f81e1100e 0xe244c5835f0116)) (q (w 0x1442064c46907da 0x2e8c2e782399ea2 0x7fc0f88119096a 0x109c0f083ed125a) (w 0x32423484a30952 0x22e1c488070116 0x3f5a064c3af12d5 0xebc4da83d71ec6))) (q (q (w 0x37e42b68fa712d6 0xc4c385f70b2a 0x22c4a3880708d2 0x26d215ac3890226) (w 0x2e8c6fc896b1ec6 0x251c21485950626 0x44c30084690116 0xc9615a8389100e)) (q (w 0x11415281c1112d 0x2f1c12f82cf0952 0x706234836f1ec6 0x17642e68c0915ad) (w 0x3a1c2468675025a 0x1b544b58c2f14c2 0x13e47d481c107a6 0x18042348325130e)))) (q (q (q (w 0x201c09f8113056a 0x22c4a3898b0712 0x22c64c84ff06be 0x35c66081188383) (w 0x1b3c27e8cf6856b 0xe1643d8f34864b 0x4646118ba30acd 0x4645d18b04879f)) (q (w 0x22c64c43d3900e 0x80420c8fe08853 0x165468b84bf0f12 0x363a100c113100e) (w 0x8044b58c2f18ba 0xf4e1e984691ec6 0x222c3e684210e99 0x128c3c983670af6))) (q (q (w 0x118c40a842d1062 0x23cc3bc8e2a88c7 0x11a42108e9d0dee 0x35fc0998787097e) (w 0x9347f083790ca2 0xebc3c4817b0ace 0xf3c231896b12da 0x44c2a28603092e)) (q (w 0xde61e98987100e 0x11a41528f630ce5 0xdbc12f82d5059e 0x261a1bcc13f06f2) (w 0x23340018fc70536 0x180c403836f08ea 0x8ec14d43d38226 0x233400189870402))))) (q (q (q (q (w 0x10860898603100e 0x31cc4c3820112d5 0xf4c21083d30006 0x7044bf842906f2) (w 0x262c1af808b128e 0x37fc14d408b8712 0xec413b83d68383 0x10e405189a28403)) (q (w 0x290a051c1ff0952 0x18aa1afc807070a 0x106440689030c92 0x165451c829b1a22) (w 0xe162f985c686f3 0x3ad21e9c2391189 0x10864ad84198046 0x130c43c44298116))) (q (q (w 0x12667298e0708c7 0x12644fd87e30819 0x401c1f180430242 0x1b3c19584ff09f6) (w 0x144224cc5d3073a 0x17cc10f849f9fbe 0xc1c23144a39746 0x128c0fe856f1c0e)) (q (w 0x174c24c8c810086 0x35c1ce86cf09fe 0x284640430781ce 0x261c57284ef0256) (w 0x217c42c8455060e 0x25dc50280e70336 0x1b3c19589850852 0xf0412c89d11362)))) (q (q (q (w 0x24b2231c98b073a 0x25dc231849987de 0x10a474944638852 0x2c1c00389a0896b) (w 0x4ac576825908f2 0x28141ce8b3915ca 0x24b44c582c1130e 0x3812281c463096a)) (q (w 0x50c418850f1022 0x28941f18e53069a 0x38c40f58c811ab2 0x35c07384550946) (w 0x9a421489770786 0x269446984f510b2 0x12d44968a0504b2 0x262c13684ff130a))) (q (q (w 0xf0423185030ba6 0x211c24c4143873a 0x262c21489770286 0xd365c984988287) (w 0x1e4231c171001d 0x14440d58d19117e 0x17fc5d1821f122a 0x5c463144b588aa)) (q (w 0x288c43d800f076e 0x140e22a807300f2 0x6bc2e481752001 0x140c0c882f71da2) (w 0xc4c385f5122a 0x11541a4896b096a 0x2614749892d01ce 0x25fc1e180d7069a)))))))) (q (q (q (q (q (q (w 0x25dc1348387049a 0xa7424c4349873a 0x25dc0a183491aae 0x3a3a0a1c98b0852) (w 0x5c420f434988b6 0x1b7c6fd434d876e 0x107224cccdb1cda 0x42428844b585de)) (q (w 0x2134420410980f2 0x37ec288450d90e6 0x9c19d451b822e 0x9e03885610aaa) (w 0x1c639283c909f1 0x1eac40d807b0e5d 0x11744bb45259012 0x2102293cb8712d6))) (q (q (w 0x13c456e453190e6 0x7fc2f9898689e3 0x25ac22e84a515ca 0x1ffc3f58ee50736) (w 0xecc0078015130a 0xebc24b86310762 0x308c28845338a82 0xada2b0c1e103e2)) (q (w 0xcec40b87791582 0xade1c583b1075e 0x72c11789af1085 0x14440d785f313ba) (w 0x2b945638427130e 0x25ac045845d094a 0x1fcc1cd85330ac2 0x1fac77283af0ff2)))) (q (q (q (w 0x244c26c8f510ffe 0x4fc1d9800f1cf2 0x125c00a89851e6a 0x15020e5c5410762) (w 0xadc1fb40c98192 0xebc24b84270c66 0x22c0d88660845f 0xd47a884bf045e)) (q (w 0x39e448984d90192 0xecc00781cb1e6a 0x544c2813f0762 0x3c73c898b0a82) (w 0x544c28f350766 0x25fa045c5410762 0x39e4045898b0e7e 0x3c79a891309b2))) (q (q (w 0x26142a083b10766 0x2b145d1408b802a 0x22c00a89851382 0x26140ff81a28193) (w 0x11744b541a3802a 0x15041d780c90363 0xd9c46081908193 0x2b1c30d84a900f2)) (q (w 0x68c00a896b0362 0x32404583af084e 0xec41d9800f051a 0x6c425240c98a82) (w 0x68c06484970c62 0x22e2a083af0116 0x32e2064c6091085 0x9745f88c971ade))))) (q (q (q (q (w 0x68e12f8bc505ca 0x25fa035c56b00d5 0x261c15884f51606 0x25ac46980250397) (w 0x97c12986d5134a 0x251c3a08807049a 0x3a2c46581ca845f 0x4ac09083df0552)) (q (w 0x72c11782d08397 0x104090812b0246 0x8be4a387411cc6 0x26d45788bc512d5) (w 0x98c12f825312b6 0x2c8463c42b78022 0x261c2ca812112fe 0x33a46c042e58256))) (q (q (w 0x49c09582d10d72 0x462093c0470246 0x25b44ec865303e6 0x201c1698bc513ea) (w 0xadc4ad8bd115e2 0x98c12f826504a6 0xb940238127049a 0x21ea15bc947027e)) (q (w 0x116c0d88469148a 0x1d4c26b878a85a3 0xe6e011860685cb 0x1176255893b1345) (w 0x3c03c84610a35 0x7840fc868305a2 0x1a34126845d132a 0x3aac22781350cc6)))) (q (q (q (w 0xfb4043895b0bee 0x251c0d884670736 0x1186214898705d6 0xf943c480c31a51) (w 0x2174670895b14d6 0x934132825304c6 0x2b4154886310ee 0xd2c04a846703ee)) (q (w 0x262c4bf87350d9e 0x35b44c540c38362 0x7dc061892c83ef 0x15bc61840c392fe) (w 0x66c07d886315a2 0x163c227832b1362 0xe6c1f685df12b6 0x13bc23383df055a))) (q (q (w 0x4fc2308a6915c6 0x2543758429128e 0x1b3c1a584ff09f6 0x3e5c1af41f78e66) (w 0xd7e0d8834b948a 0x24b4220856512b6 0x251c22d809503ee 0x12aa0fbc6eb0852)) (q (w 0x534213801300d2 0x22c0a480d707ae 0x15944ad880703fe 0x7452f84028737) (w 0x28440a4877b097e 0xa24083898b14ea 0x4ac1cd824d133e 0x543f882eb130e)))))) (q (q (q (q (q (w 0x15944ad880703fe 0x173c32e8fd68737 0x12fc20e853b0a7a 0x2004508870d0dd2) (w 0xa242cc81071316 0x201c126899f04ee 0x29d400b8a1084ef 0x2bc4034814c802f)) (q (w 0x232400b825704d6 0x5e00a83731742 0x12ac23a84270d1d 0x201c0ff808b002e) (w 0x109438e8848802f 0x126432e86290c46 0x1d5c79a85b919f6 0x9dc00b898b080a))) (q (q (w 0x1194522834b0736 0x256c0d8846908ce 0x24b4220808b0aca 0x17a200bc97f08b6) (w 0x76a034c5fb0d0e 0x30344fa41db8e8a 0x1432135c8050ffa 0x9de404852f12c6)) (q (w 0xe6e11288510d91 0xf7e341816d083d 0x100e52284890969 0xf7e522848b07bd) (w 0x23342e690011bf1 0x5c448f88af02aa 0x11a41a541558012 0x86c048434b88b6)))) (q (q (q (w 0x39d42c0827688c3 0x24223ac8730fa2 0x69a24ccc6302da 0x1d3410244b582e2) (w 0x146e15089aa89b3 0x14ce32b807d0a21 0x211442082eb03ad 0x86c25e41d7948a)) (q (w 0x100c1ef87850122 0x8e22a0c453075e 0xf3c5d187bb0bfe 0xebc20142398232) (w 0x5b410f8ee28ac3 0x1e4c06288728ad7 0x1f3c1a7874c8b0b 0x1b9c4e1434f8fa6))) (q (q (w 0x16866c082d30b1f 0x25322dbc83d0d8d 0x24fc24c45b989f2 0x16ee3f5832302ea) (w 0x79e0b4833103cd 0x318a198c4831081 0x1fac0ba85bb0436 0x16f61da88be8b77)) (q (w 0x2e945e48147169d 0x20343f387eb116a 0x3c4342414789ee 0x26c4227846701be) (w 0x12f22e0c023077e 0x3e6c1e945d98a02 0x3a1e9cba30c02 0x34b40d345df85e6))))) (q (q (q (q (w 0x1dfc01385de8bd3 0x69c0ba81710cb2 0x11d2013c0730a22 0x11243d24475909e) (w 0x11d22efc21f0906 0x34ca23ac3950e9e 0x4ac57284ef191e 0x18ae34381c88c37)) (q (w 0x9da1bfc37f0e22 0x1d3448386499cea 0x122443f464d909a 0x18240664669948a) (w 0x2f7a066c6c502be 0xf7c048415f903a 0x14fa1efcc230ac2 0x3b5c1ef8bdf1322))) (q (q (w 0x21cc33083af148a 0x16041c887d08ce7 0xebc33983df0eb6 0x226c13746758cc2) (w 0x6c3698c5110ae 0x39bc37b86ef1946 0x28ea00dc4c50e7e 0x19dc015853f0f42)) (q (w 0x1b243658687039e 0x1a16330826f8af6 0x73c34188850351 0xf4c7a884e90d0e) (w 0x19844d38d770d8a 0x23147cd8ba3179e 0x206c45546838c02 0x1d04014468f9012)))) (w 0x2984c6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,21103604058729287194475188061309468696),(1,8523620439),(2,8117522257818525302825),(3,222653386473476),(6,68916889244805178124820576),(10,5704785945),(11,51082724152840583100506175),(12,1031445266718949448),(13,267425577183384189787259109416),(15,21103989392321687633586831061726494745),(16,257517220538453227335741284372),(17,4362575925),(18,6912696361),(19,35228355444348530478410571729640718364),(20,3726625148993857298473),(21,15906611296),(24,70126147119328881762574380),(26,108312969625746),(29,274853821217828898911188975641),(30,64381978286910166150676505),(36,31133566489232894696235053),(39,62870636594534725597626501),(40,2109620691987591973784272165289988),(41,8744752096420092616800),(43,481942341511651364),(46,70125113921492577663877265),(48,8412616109903254822957),(51,130306959982688),(52,7932991751842769649760),(53,3726679194389281349661),(54,4787230567197184505073083910135904),(55,79724056453148),(56,42540367076656659825509152104693678176),(57,79724055724060),(58,112709673787420),(59,5071186766042373555209215855976492),(60,77524495597596),(61,75566645439072129009385639),(62,112709404557340),(63,918813498284212253),(64,918813498284212269),(67,116560312934465),(68,552186244405373866074436485216),(69,12013019161),(74,3800484196077745479725),(75,604183956225429970747971141656),(76,3800484189480675549225),(77,31435871794162691050119192),(79,2150192940044204420503027293913108),(80,3837251568588969656337),(81,1967554682499920044549940139237401),(84,8781713156155114659981),(86,463926291855646756),(87,1071984269495500896),(88,8412616101107161800733),(89,1067474621144481888),(93,74357018553099709329178777),(94,454917443333496837),(95,4685909876325231206428),(96,1769974583719051309),(97,68916150879587439074598953),(98,7382818857),(99,46730989215763),(100,77380476935376840541847648),(101,122608030015637),(102,42539758530068571023663753213600841824),(103,4827797863492864970432059482087521),(105,29319587252308867337625620),(106,7896057743393264484380),(118,3837377677625611460613),(124,16118755641045094923383051019341758487),(125,25388696716618210033680388),(126,84122639949852),(127,99516675203221),(129,99515802738716),(130,117107988783132),(132,66497856775236381344890908),(133,117653918883860),(134,6308945939),(135,8449455562006669238405),(136,40546241054960875937444209105078100012),(138,99515802624028),(139,117107988668444),(140,117110136283164),(142,98962825027629),(143,22838416463389778345079114188217411891248295682076),(146,391830761713639443),(147,257522056241713668704883105808),(148,106115556130860),(151,47833118294047),(152,10256777042040805589010),(153,959369535638675603),(154,9076770979995400216723),(157,7121289991446145785952),(158,995351599520677933),(160,3173110225795495018520),(161,8412476475774549327925),(162,2109529069008961982502910709432344),(163,41543344633100681095156468754028077101),(169,761192456443666477),(170,2721001287134323078458166814857959412374798364),(172,414379000178581529),(175,1153041909586640992),(177,8449514079109910061081),(178,77380034168477575533035564),(180,1967616586453097127411857257381917),(181,87421577486364),(182,102815008776220),(183,574473397570472579474476269700),(184,102814740275228),(185,120406926319644),(186,120409073868828),(187,2109625639817522572336523689295896),(188,66195809913892944357875757),(189,959382731657486380),(190,981871590588432413),(191,176616994671336776666936687901183828524805379934486556),(192,864795044786577437),(195,16040394855),(197,8154330167673459834925),(199,968391031161602144),(200,6936768498718703976492),(201,12953264180),(202,88521089064988),(203,135805055344684),(204,39715473597214220587992941646297481312),(205,1787984580960362514),(206,121506437898268),(207,963853891664617496),(208,88520686411804),(209,17282012614665913035273997571519094788),(210,77379370009135229238321248),(211,6936696432327499284508),(212,8117288053044910587932),(213,8117414157133414563868),(214,8117414157133414498332),(215,8117414153834476961820),(216,12482781247),(217,12953493544),(218,77379370009135226016702560),(219,5838741535),(220,70125888882923499357519968),(221,436896998114189343),(222,69825498677279),(223,2170366398229054377863614130438148),(224,547234787291456600406026403937),(228,9445732875369163464800),(229,4320410766423941093720876118056964),(230,12952436760),(231,122610244370528),(233,9224362949183414722711),(234,8154366159636503633965),(235,77380033961302096868261985),(236,756661367951695897),(237,3726625148992850567188),(239,9224480053217744371807),(241,17044376592404),(242,257522056869060610790890029060),(243,240187571588512832936017731613),(244,1153052361860161737),(245,69825498177561),(247,184663529318694929),(250,98960409075741),(251,31133566534268890970054696),(253,118780688402291256329445394),(256,9002857884217351889044),(257,633896635150124120166683238568),(258,40712313422316068147184643018956202086),(259,29016581061176261829951504),(260,88521357598748),(261,106113677910044),(262,77379443800615671177150492),(263,633883637795520630313465528488),(264,88521357598816),(265,106113677910112),(266,88520954880028),(267,106113677860892),(268,9445795942807652130918),(269,106113677795356),(270,88520417607708),(271,106113677393948),(272,7674714813513627435144),(273,88520954880096),(274,106113677860960),(275,106113677795424),(276,7084274890716094791709),(277,5940563244048148340765),(278,7084274890715557535773),(279,4320601430652372222937411728056324),(282,653663775507530689626870317060),(283,69826371133531),(284,564565040150818895572272250908),(285,102263105052713),(286,257522661737848336671320842300),(290,11476992167),(291,75566940622992357526364262),(292,1031441426146467993),(295,463917493883576345),(302,3837125451857222901777),(309,1044961021121700019),(311,633890589524685653571080126492),(312,14647097633482616487981),(313,9003042552144851132460),(314,8117526766917120106592),(315,918840436520370278),(317,99516876611628),(318,125905155678252),(320,99517145063468),(321,56826413392393991502209068),(322,125905424130092),(326,99516876365868),(327,8671001156069300281388),(328,125905155432492),(330,6641584561993418833965),(331,1026919682362613805),(332,8338770590665645785251),(333,65894390228326215200850017),(334,382838957232390169),(339,66497856896837420582068252),(344,968391031363125350),(345,1044961022799683789),(346,64381978286910167425818649),(347,527413235457373495754307592208),(348,96218475946086),(349,4482939945317166916322217134170208),(350,619041354936859380714661240935),(351,95668720124007),(355,27204004159657835187290116),(356,9445602264933528240172),(358,591806674035692040015498543148),(360,846766344505909292),(370,1031441426146566188),(371,963869284827406388),(373,16577650814),(374,96218744381484),(375,102816082649132),(376,129204361715756),(377,102815814148140),(378,8671001142324062609452),(379,129205167022124),(381,75566645439072129009442860),(382,1058450378654703779),(383,1058471820808724524),(384,1053937981793255469),(386,609136625364710828609026965549),(387,1348160257995095628138983292538499137743804027811239836590001361166354),(388,1153047412648255532),(389,454892702442692633),(392,102258138390553),(393,7933059328375423500347),(394,51682885287961),(397,611611296406903128170872504416),(398,53332421533776),(399,32988905840665),(400,38384907540898605137264644),(401,1103488024128643116),(402,35893496836891718728414038435173834788),(403,574457377200226675850953826326),(404,94019318292524),(405,3837377684774920298501),(406,7969898771128894931040),(407,1769965236796170274),(408,77380476935389485127393406),(409,8707709976289287110700),(410,8707655929794820931628),(411,8707709976289286914092),(412,8707709972990349377580),(413,8707709976288884260908),(414,905316444572622988),(415,1062977070777671843),(418,38085258972453684080091166),(419,7859155248047731818540),(420,105009199357977),(421,64382199792007016574607404),(422,9224227824150619775004),(423,9445795929614049476649),(425,8412471961729561559085),(426,7047503009105268801580),(427,71939794175218854493814921),(428,8117526769666704064608),(429,73752334259830667542167596),(431,527419887390486224286303903788),(434,7010555477762724118630),(443,1031441426146467884),(444,4949440321890616624815222211526753),(445,56826413392393993112879148),(446,1099004214166470700),(447,77378668843675153561550892),(448,106114751733918),(449,11879653534),(450,604186376438783948670746820704),(451,106114751733804),(452,125358553686081),(453,11879653420),(454,71335072925421716334993452),(455,2555823798236161842001762878414868),(456,11879456812),(459,1153052359980818577),(461,8191327260608715497568),(469,2109620688359633806228826704076821),(470,14228652184),(478,454916894383251476),(479,35738289143861),(484,9445858996502446194784),(487,7969952806075401338908),(489,564565040593572278542518714396),(490,611600717014592298873141379168),(492,1153049061714173996),(493,1062975419631083653),(494,468430990793400343),(495,56523960590058503740424220),(505,12886376473),(510,968391027940376672),(511,4685909890618882236441),(512,77379812776014148181041196),(513,6936818042713389645868),(514,1031441426146468003),(515,905332388095271008),(516,7449518127),(517,14361501719),(518,73752408055763575509295125),(519,42539210840644854047173065300092125228),(520,8449581680390569566304),(523,604186074354943536047022768328),(524,8523358261),(525,855787295844155546),(528,12080635969),(532,15301861441),(533,9445777926760680521824),(537,102258675392541),(538,125907840344228),(539,8117540287061851127940),(542,9445795941158921568352),(544,14228324417),(545,16442490932),(547,8560320691627378516131),(548,106115557187612),(549,8707705475438841454636),(550,35738154688537),(551,4362510372),(552,106115557138476),(553,106115557138460),(554,106115556016156),(555,9445804952206466400352),(556,42540103340952280517857119597182828640),(558,1967626483928856067830908444737566),(559,5071147160726861759037940306215008),(560,869290396399943708),(561,842262201163087900),(565,4685941425712683933737),(566,8375812720143709413478),(567,75566940623001156505264260),(568,9445795942808189149329),(570,869287645271605344),(571,8191322758109136601190),(574,171519594190328402101925363156717838516242),(575,1053954471447281760),(577,106115691405438),(578,106115691307134),(579,106115691176062),(580,105015911243902),(581,105015911112830),(582,7785417781657484116027),(583,58337718294871773251051524),(584,604172774547398097465240617004),(585,34636696854536),(586,860289795087384703),(588,619028357250304586020564369436),(589,8559861263434839998489),(590,70125778116882415158607968),(591,4624934148539719896969594916732956),(593,4624921768232153031584759398793244),(595,1765464384605634593),(598,73751374894025347125379100),(602,56826413324828452689379356),(605,77379333097628834548940896),(611,106115557187628),(615,4706086069572359507212711395901536),(616,3689785711190469746713),(617,9445795942806511034464),(620,4969722727867011221063112137367654),(624,68916704772859192939429984),(626,3837377660034230853640),(629,463924643527991334),(632,12027772588649265938504),(635,118210990497894),(637,13423403111),(638,14362927207),(640,12953460780),(641,9224241334396658221084),(642,46730922057736),(644,1099004214502015020),(646,9224480028478732746854),(648,8117414157133011845148),(650,1130506872711053460),(651,8449581673792694001800),(653,32039854976017055134924804),(654,499958389288804420),(657,1071967225186164832),(658,71335294344900143509127270),(659,117660630597784),(660,8560226109437931724809),(661,14610042008051426533401),(663,106115691053182),(664,9445859000898814984294),(665,64382863906313925277614108),(666,240186664156296371764660928516),(667,490950639540076588),(672,633883637795516127260237463580),(674,9002997513396912554080),(676,77380034168492422027870305),(679,15906480172),(681,77380255538428507475165389),(685,9224353924940186279980),(687,116561655931021),(688,6936818044362657087532),(690,4362510361),(691,66498890031614534005981228),(693,633883637795520634160346300444),(694,7969961829224554684475),(699,14027432032),(700,7859159751646956953644),(701,14027399264),(702,9445732875367754113120),(703,7859263338287885090860),(704,14026940512),(705,941364485729419361),(706,16040050729),(711,4685761252039365738512),(712,38385719247177444258611204),(713,8052418699641302172941567645597700),(719,19042832368891128747065360),(720,21103603962153943981384595633776689156),(723,125358554218623),(724,3837377677628765667349),(729,31435797966661145585754117),(731,633897541549340921010334974048),(732,609136625364836945341915111526),(733,5071209058031168064328497510055964),(734,1126002722118926364),(736,292763116125921309),(739,604186376438783949220636958920),(740,990910679573102740),(744,262472608247996990152738324496),(746,869298637636018217),(748,9445602264933595349036),(749,463926291050405933),(751,7121285478499394256924),(753,1099007517064077481),(754,122610110759111),(756,56825490987628066149335068),(758,4990024949650259334720143267717217),(759,125907236102188),(761,119311441764448),(764,119311441666144),(765,119311441272928),(767,119311307448416),(768,119311307055200),(770,119310501748832),(771,11342651444),(772,122609975935072),(773,11275190375),(774,977398780306587745),(775,977397680794959969),(777,64987622022541325113753625),(778,15906725932),(779,1053963823470084124),(780,8449568162992671047782),(781,7423673907866782897467568540762137),(782,270245117116358661),(783,954878033189175392),(784,4706086072897311371058759033307300),(789,77378668830167655026507872),(792,105565599014957),(793,102258943959085),(803,125908377215072),(804,633897239760540312880249028710),(805,121510733455456),(806,8781555508725532311654),(807,468429892020183076),(808,121510330736736),(809,4949373463456239485577626353139737),(810,3726571092053426774041),(811,121510330736668),(812,995415378645057633),(813,121510262743069),(814,995415378107310109),(815,995415378645057565),(816,17248010336),(818,9224480048271284674723),(819,1044961022799421484),(820,1153056757087854718),(822,31435871776156540220022801),(824,25389656059906631154204676),(825,56523960355848231359709212),(826,39549157759223419474442042586131955740),(827,121509792972828),(830,122610245099616),(831,1153050712592744550),(832,122610244640864),(833,68916630720129281890287644),(834,65289410570952822728523804),(835,122606217838688),(836,122610245099646),(838,122609976205438),(839,77379923325862104066211936),(841,1004422574275289185),(842,1004420375252033633),(844,141300130111585),(845,981896881502994476),(846,55529364168749),(847,609131789255712062669834403893),(849,69218419556781605782618156),(854,71333117363368374190268460),(855,122610379268192),(856,1062960025931423840),(858,8449568162991462678572),(860,212947752272915700109789044752),(861,954832944353353757),(864,9445732885817342951520),(866,9445732885817342558304),(867,9445732885816805687392),(868,9445732883617782431840),(869,9445723876418527690848),(874,9002853380617388851244),(875,8560320691627378516121),(876,12913288357932669026327),(877,9076897086833690108051),(878,15369789542),(881,15772442726),(882,15235047526),(890,3726679198787327926308),(898,8707894634869057962028),(901,1062977070777794724),(903,50033483874333),(904,11879563308),(907,71637488919836350890975380),(910,131403116462125),(912,12886147157),(914,9076870068534930620518),(915,9076870068534930358374),(916,1071984267951915110),(917,9076843043636752203878),(918,4161183766),(919,9076870065234516426854),(923,56826413396897592673140780),(926,463910896545333273),(929,30528955996465789567008793),(931,15638241382),(932,128108474212454),(933,128108473950310),(934,15638012006),(935,15637749862),(941,1049464070926041191),(943,7969961822626210275480),(944,1022374296796299300),(945,12953264168),(946,61030076661810),(948,8449599698088016650441),(960,7859155248047396642860),(962,106114751643692),(963,65893984296366659362512940),(964,7859155248047396692012),(966,128654337433645),(967,8560320691627646812204),(971,73752924555641026247819410),(975,16040943718),(976,16040943742),(977,53332421550148),(978,7121298999746523037792),(979,16040452198),(980,16040452222),(981,131407411134566),(982,1076488965479981159),(987,9445831974905622143078),(989,66498779274588898083373100),(990,3726467505963193909283),(1002,8412683682045311631456),(1028,16576921702),(1029,5192901043400146058468975651069996),(1030,16577650790),(1031,38387232159450402956763158),(1035,465521676315952694070445441068),(1036,31435650397205560278917128),(1037,16846250110),(1038,16846119038),(1042,4362559526),(1043,1076429586952806473),(1045,572004985391693849),(1049,986391685037711405),(1050,73753145997634154232348774),(1052,436900844458508317),(1053,75566202622626670157643878),(1055,9445859000902036996222),(1056,9445859000902036734078),(1057,9445859000900962992254),(1058,1153052361390276734),(1059,3726625148993857298457),(1060,9224480053219892379774),(1062,17248559230),(1063,141300197212256),(1064,17248559200),(1065,990909029500002437),(1066,486445941139071012),(1068,216056316706820),(1069,27202085455049552476389380),(1070,218255339962372),(1071,220454363217924),(1072,220459195646028),(1073,217706389553168),(1074,69219046800123856990339116),(1075,224853215133712),(1078,1058473469204021350),(1079,3350793),(1080,5071181815188910778404036010000429),(1081,16040050790),(1082,213858098855952),(1083,215507366297616),(1084,66469431937915231688546673384946548754),(1086,215511124738119),(1088,9445804951657180807212),(1089,604183656060523896177241456840),(1091,465518653779889573236220641324),(1093,15906586668),(1095,1044961021389742124),(1096,9445804936813304160414),(1098,609135718375319831090558361778),(1102,4706063786954326470568547907051564),(1103,8449455562006669197356),(1104,314467599763809751141433155588),(1105,77379443796107671557111836),(1106,11207385107),(1108,1031427131152957484),(1109,5192915902912079095493477020778592),(1110,1103486374928408730),(1111,71031328720402175523913756),(1112,55529297059885),(1113,105557210341421),(1114,1103509465343508582),(1115,257506036793989632853765390340),(1117,8449455552659478118444),(1118,9445723876418057928800),(1122,7969952814325564178460),(1123,8523595835),(1126,9002997515050206527516),(1127,98960409075757),(1130,12953460894),(1131,12886278169),(1132,217710416576588),(1133,9002997515050206527584),(1134,1062975421309165769),(1136,9002857884216949112876),(1140,604181237950558181843465830497),(1141,1071980970558169190),(1142,7047498501657552240766),(1143,216061149134924),(1144,4686026990258655297556),(1145,74357940975869038209417318),(1146,9003002018100078125084),(1147,128657692295196),(1148,1010192623511919282263966466076),(1152,8449509609049883983916),(1153,12550824068),(1155,9445804932963335544934),(1157,9002970490149880463388),(1158,986391133604241540),(1162,1130522268021514388),(1165,633883637795520630312391606316),(1171,24483552076573310716084228),(1175,1130529414847176891),(1176,9445804952204318916652),(1177,1031441426145919020),(1178,7933045818124619472919),(1181,53332622581777),(1182,125906228920364),(1183,66497856775236931906011164),(1184,963862687757639720),(1186,891805646093008998),(1188,3837377684775725506565),(1189,97318120980524),(1190,74357498213472274188902502),(1191,3800358068347996520473),(1192,842266049990410284),(1193,2109620689871344523604470488350736),(1195,941364485729394785),(1198,999917878961922110),(1200,17833168584931911030407172),(1201,16845996158),(1202,3210116314379562852377),(1204,18112841063261768259643119004723331076),(1206,103915996004396),(1207,382838407476650009),(1208,436896996167753753),(1210,13422633001),(1212,436884902143959057),(1214,109962437927015),(1217,1004359347591520278),(1222,9445795944457456451686),(1225,51682885484566),(1227,8523726907),(1229,1031423831812890668),(1231,99517145063570),(1234,224852409729028),(1235,9445723874768790487136),(1237,3911115109376611991556),(1240,4026966036),(1241,1697253593662491852804),(1242,959369537114906668),(1243,3984965149814423920681),(1244,486445391383207977),(1246,436884902144024605),(1247,73751411787513493806161964),(1248,436884902144081945),(1249,2361403943108284235792),(1250,32439150157844),(1251,454896551270432809),(1254,56629009989673),(1255,11476983911),(1256,454896551270432813),(1257,270245118056177705),(1259,70125409069397757016703121),(1260,604169449632400721269081931820),(1261,14362337377),(1262,122608030015634),(1263,75318694191126),(1264,9003002018649833939091),(1265,4624931672357409889326385618821216),(1267,905329638778912864),(1270,1099004218328064201),(1272,292766964349378585),(1273,10403119255),(1274,12148170884),(1276,436900846606229533),(1279,9003074083387744747622),(1282,32988905807891),(1284,16443154516),(1286,8707894651364685938852),(1287,963880282695598183),(1288,56631627382820),(1289,3837377677625946873861),(1290,436895897662758932),(1291,9445795929614049419308),(1292,9261296970277437530260),(1293,31435650392684366317953041),(1294,47834460618772),(1295,9003002020299303198868),(1296,486444290798067748),(1297,106115691405456),(1298,4161183782),(1299,3557064724),(1300,70126146939164004134969480),(1302,1112493574183149722),(1303,7969961829224621981798),(1304,4021719004379605180441),(1306,75564800543957035869487248),(1308,9002970490153102155909),(1309,9445804952206936621100),(1311,98960140623917),(1312,9224218816401005355167),(1313,9002853380617724395564),(1314,16845856894),(1315,12953493528),(1316,6936818042711979860031),(1317,257513592727958694324634550276),(1321,436884901540003869),(1322,414377899526176806),(1323,172883715272957970601425180759861584084996),(1324,436895898468065305),(1325,9003074083389892231270),(1328,8523309078),(1329,69825297104947),(1330,71333560175304735185993772),(1333,2550308883),(1334,19647000130797662296588317),(1338,59380540940324),(1340,8449581680390569140357),(1341,8707921674611717644457),(1342,1099007517265797316),(1343,9003074083387744739430),(1346,1108014716520284262),(1347,8560320698775009304709),(1348,1031441426146426982),(1350,67076786634811),(1352,463926290177925156),(1353,1031442525658071142),(1354,32439150157865),(1355,554002134774620196),(1356,3837377677626752442373),(1357,328785314464317460),(1358,119859250946199),(1359,128655344099495),(1360,1967594299905833852116760302698521),(1361,65289853477492267045396524),(1362,486445941138989091),(1366,9261328500421825994916),(1368,3578997135614385790996),(1369,454914145604149268),(1370,1004356049392238624),(1371,3837377677627759034388),(1372,1842025578270933025),(1373,3726679198787327926301),(1374,8449568162991865798759),(1375,609137531025688538342926655524),(1377,50583374045252),(1379,292768064599203865),(1380,3579051196402905620505),(1381,1099008066819752038),(1382,50583239368723),(1384,436884902009765917),(1385,64987511238522682488291475),(1386,53328394526740),(1388,4949452701291341344343970848227336),(1389,292766964148150304),(1392,1099007517063979172),(1394,47832916967449),(1396,240180014621494573192085487634),(1397,414377898519330836),(1398,454892702778204165),(1399,55528894308372),(1400,1697253590914048327684),(1403,454910297112125460),(1404,454911396825079828),(1405,968384432145981542),(1406,99516675170332),(1407,756637726304256045),(1409,3837359656632314044433),(1410,9003002018100078518420),(1411,3557081110),(1412,3837377657284981891077),(1413,4787228078621724427730910991917100),(1415,270245118056046617),(1417,99517816127620),(1420,47830433693704),(1421,12819161138),(1423,213857293451268),(1424,3800484190030364221465),(1426,134701919838310),(1427,8449568155845845475372),(1428,71335294371918992561193056),(1429,42540245317819203847910484853735890952),(1430,109957941469253),(1431,9224227824150620053674),(1432,1031427680908894356),(1433,47834460635158),(1434,454910295165779973),(1436,4026966052),(1437,32988905971753),(1439,8560284664479895593158),(1440,9076793500193768792262),(1441,468396903785332753),(1442,131404458352762),(1443,995412078834753689),(1445,9445777922363506688176),(1446,9076798002144061104275),(1449,55529364168745),(1450,46733271146525),(1451,9445602264933595480097),(1454,9445602263833278414911),(1455,131235548323975538350651211780),(1458,56629010014249),(1459,105009199333401),(1460,436884902143959069),(1461,4381396661448205438195848098160678),(1462,7121298999197102243884),(1463,8781681621609257156710),(1464,8449599694789079015577),(1465,990902431893364832),(1466,3837377681477190885412),(1467,38387305910397901178519568),(1469,414377898519330841),(1471,32988905938979),(1472,9445795925763610640428),(1473,837725059585220637),(1474,9445795941159391469737),(1475,117660227665982),(1476,8744815141316982169778),(1479,31435797935126603150729241),(1480,8449410519962276364451),(1481,382838957232504857),(1484,3726625148994528288776),(1485,436899197338689565),(1487,47832111562777),(1488,1783461189855322142),(1489,121510329843740),(1490,8781695138458540515430),(1491,468403501056417817),(1492,207986319528567087866688217092),(1493,218256615301124),(1494,7416383839136856023180),(1495,3984951630217771130905),(1496,8191327264458147430550),(1497,40878588658308655252281199112474664996),(1498,8191345281055680061594),(1500,97318054715495),(1501,1108014716520022118),(1502,129207046316134),(1503,633883637795466576117786648617),(1504,8449577170191053504614),(1506,3959808041),(1509,468399103009906696),(1510,73752592536779440232890396),(1511,88520954478620),(1515,4685738729641907191812),(1518,119688342164343195070939230),(1519,9445858986051112845408),(1520,6678410487345971912789),(1521,69218862391235961693569126),(1522,3947882487940049682474),(1523,174275680256016),(1524,3837251568591855493145),(1525,9076870068531105128550),(1526,1031444725486919776),(1527,3837377653436489867269),(1529,436871705521192977),(1530,38387305919409498479771664),(1532,35738087694377),(1533,3837377677628094578708),(1534,3726625148992582090772),(1536,1031442526463664276),(1537,95668317397088),(1539,1837526928593756245),(1541,74356907868128918665101458),(1544,47833453600787),(1545,436895898602283033),(1546,463906498767298596),(1547,29017208385583305726230532),(1548,262472608174232548351395758096),(1549,486445391383273513),(1550,490950639540117548),(1551,238715522013962260),(1552,436896998315237401),(1553,103915995889692),(1554,436878302859436054),(1556,53332421550100),(1557,125909316288644),(1558,314466089824223028444051767320),(1561,468400752545832995),(1566,16617074066030635161703377755932065796),(1568,9003074083389556687011),(1569,97318054715554),(1571,75566866754954021261688934),(1572,3837197511650619736072),(1575,105784551419031454325391380),(1578,572024226845114394),(1580,125906229436460),(1582,56629211389993),(1584,69824827318297),(1585,75564985015906321535549584),(1587,328785315336847385),(1588,454910297112158237),(1593,53330676506653),(1594,609140252437497739804618801284),(1597,1071965574308085862),(1600,215512802385936),(1601,3726688208735562776580),(1602,633895425929192633554361434208),(1604,184663529318678545),(1608,3959676953),(1611,2287621467663019147268),(1614,9003042556543233237125),(1615,38386973706849695631048708),(1616,3837386685926659637270),(1618,9445602263832203878449),(1622,67076786659347),(1624,481942341511651369),(1625,46733808017427),(1626,1031448573777617060),(1627,81919455436868),(1628,217707530641424),(1629,9003002018100078084192),(1634,3984965149814021595204),(1636,131402915176610),(1638,31132533304916735999418393),(1639,490949539156009030),(1642,8560307181928007909478),(1644,1022435876964696212),(1645,69219120699707185345888404),(1647,75564985015906321535721626),(1648,26374201348),(1650,1058448727910678691),(1654,32439150026777),(1655,184665178854596613),(1658,4990007617582793082266799927664660),(1661,1044961022464073892),(1662,9445795925764081000544),(1663,12483289211),(1665,729667262273962068),(1667,9445732885817342435424),(1668,8707854107422362206348),(1670,257522661147534504764931063812),(1672,999917329072070758),(1673,53330676514847),(1675,73752334255334215747051668),(1676,990910679572963476),(1678,1062975420436652134),(1679,4685972947612547407904),(1680,130299040931876),(1681,572010485164728400),(1682,495452590436966473),(1683,8449568162992670687328),(1685,3578997142212260896793),(1687,9445732883618118344800),(1691,4686026979260921790480),(1692,9003002018100078477408),(1694,51682885673030),(1696,122609573044256),(1698,534855084592973564704562069557),(1699,74356907868128918665101461),(1700,9002857884217955745829),(1703,9003002017000365129797),(1705,3984965149812410720297),(1706,68614473322459135542206566),(1707,31435797930625203016474660),(1708,148568824678609120487421378564),(1712,32040113293503725050495021),(1713,328789163828871193),(1714,125909316518055),(1719,14646867932857311076356),(1722,47833453936665),(1723,9445723876418326364256),(1724,463918595274227737),(1725,4990007617582793113798049062600742),(1728,1512808670923533189124),(1730,128657693253728),(1733,32039855012065095822385156),(1737,8560320698775345209508),(1746,9445804952204789031008),(1747,3837377668281373466660),(1748,1787962040972025885),(1749,454917992216961065),(1750,468430992672432175),(1752,14610258206123582955552),(1753,7416383844085396471847),(1754,436895897126084637),(1756,25390246441303525124358148),(1758,436893148413927445),(1759,572015983125479474),(1760,572010485097168925),(1762,3984965149813551693844),(1763,454892702174224403),(1766,9445732883614561083488),(1767,16845996219),(1768,116556755902524),(1769,125905424130194),(1770,105557210341405),(1771,954846687443263509),(1773,106114550341728),(1775,328791912003870725),(1784,1044961020786016300),(1788,604183655912936430039030988932),(1789,128657693253660),(1794,32040260867454665727688722),(1795,3837359656632179630088),(1797,436900845800628241),(1802,454914145604149284),(1804,463918595274252313),(1805,436896994557108244),(1806,8449581680390569533588),(1808,463926292661215268),(1809,32040113307019470459617296),(1810,292768063659679769),(1811,5350019686225605238788),(1815,77379222417164391754752096),(1816,3837359656632313913361),(1817,8707894644217054699668),(1821,75564985015906321535680656),(1823,56628405936150),(1824,572013783833624617),(1827,15906676954),(1828,1787958191875989522),(1833,69825498669118),(1834,9445804952204789227685),(1835,1099007517265797284),(1837,99516071190556),(1838,8670839012738215592111),(1841,436871705521209361),(1845,7969898771131109802080),(1846,8449626716386238996644),(1847,486444290798067732),(1850,1153052362061488304),(1852,8449599694786998206597),(1853,7121289991997915218074),(1854,3837377677625947004933),(1856,8449577176790941769861),(1857,71335072952453208495915140),(1858,257503920989310838320645865476),(1859,8523309094),(1860,75564985015906321267056784),(1861,1769948741168734212),(1862,237712598388855278441920086020),(1865,11342651456),(1868,29139809804293),(1869,2550341651),(1872,1783486482649661516),(1876,1067481769849749549),(1879,56629009915926),(1882,69823350931509),(1883,3726467505962992566307),(1884,117112149655684),(1886,74357719574409956944035942),(1887,3984965149811403989012),(1891,490949539156008968),(1892,463922444504809545),(1893,29140078272532),(1894,35738087718957),(1895,756640475553046560),(1896,128657692196892),(1898,8449599696438547783828),(1899,129205166456876),(1900,15906676780),(1901,121510733455388),(1902,382835108740366361),(1904,1031445275377049801),(1906,9003002018649834406021),(1911,314451883064017922865678647300),(1916,95668787273893),(1917,1004359347591594057),(1919,1099004216314462310),(1922,1053968221517553861),(1924,75566940623002805772705955),(1925,103910627254313),(1929,905319193217540233),(1931,1153052362330144913),(1933,941309501624582152),(1935,572010483352567833),(1939,77380034168475377247715372),(1940,255046177048789305468658098201),(1942,9076843043631986950203),(1943,3984965149812410720301),(1945,240188780772613882345525837848),(1946,117110136389781),(1947,382841706011459613),(1953,46732801245209),(1958,436884901003075613),(1960,125357748953229),(1961,572010484829167686),(1963,14499618276828831719456),(1967,8560081976655387877385),(1969,292768063659778077),(1970,292768064196681769),(1972,29015916919841163728584713),(1973,14610109570293113913372),(1974,436896998315434013),(1975,31435650401693764931584017),(1977,119311307055190),(1980,1062977069368344687),(1982,761197407736316041),(1984,14647039075689861029892),(1991,292758717542432797),(1993,8449581680390435315910),(1995,103916399665196),(1996,3726656680789190975524),(1997,117108257234972),(2004,463926292795433001),(2005,292768063391244305),(2008,3800470659438259503139),(2019,463926291318808617),(2020,46733271146521),(2024,216058195787780),(2026,46733271146515),(2027,103916399665180),(2032,99516876472364),(2042,102816351010948),(2043,47832917041177),(2048,1053962173867958469),(2049,8449581680389965389993),(2051,3800308529850533150724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262c4bb802316a5 0x18041e7895a8d23 0x206c1e48986879f 0x1a5e31b88f71586) (w 0x1b34397829f1049 0x3342fd84f90de6 0x6ac039807900ca 0x19cc4b586970a22)) (q (w 0x2f3c710880910e6 0x308c72d86610e82 0x14fa032c97f098a 0x20245ef829f1156) (w 0x31741d283e100fa 0x1a5c4b581b10a22 0x93428a85850cea 0x2f3c4bf84c500ca))) (q (q (w 0x308c72d86611316 0x194302826e80cb 0xf3c4c2866112b6 0x251c5e789770d22) (w 0x13e455f853e80cb 0x1b146bb8609039e 0x1cba137c8090cc2 0x13e4167829f0ec2)) (q (w 0x2024439826f0bf6 0x25fc04c84c5027a 0x1b2a04cc25f0e82 0x264302857b03aa) (w 0x19a44ee40998cc2 0x13a40d480910012 0x3d442c086870636 0x269c36586c51aee)))) (q (q (q (w 0x2e8c7cd8601118a 0x25dc1b78099130a 0x1945e7898b0cc2 0x19a40484065928e) (w 0x1b142c086870636 0x7563308d770d96 0x2eca032c06507ed 0x181445e426f86ce)) (q (w 0x23e047862a879f 0xf22292c6e30a49 0x1abc440462b8fee 0xf22339c7a10d0e) (w 0x8a233ac81b0f42 0x192c0e986c51a0e 0x34bc33a853f103a 0x18241fe85950be6))) (q (q (w 0x26141318f368453 0x25dc4c5806512b6 0x115c2ae8ea88d23 0x21cc3a6832d1776) (w 0x634561432d9012 0x14fa2aec4c515f2 0x73c33980b50ac6 0x7241e780910e22)) (q (w 0x25fc2bd808f1e26 0x25ac2b08c030aba 0x7262138439085a 0x116c4208a450361) (w 0xb2c2b985128ac7 0x23942b184a106ea 0x6240f2825310ba 0x1c3c07080f31012))))) (q (q (q (q (w 0x2be411e88271586 0x7242c38c69098a 0x73c36040e18e82 0x726033888b01e7) (w 0xc9419642cb9476 0xb3c16a829f0072 0x1614165825f06de 0x25fc302857b011e)) (q (w 0x262c3a0898701c2 0x1e4c305887281c3 0xcb652283c9064b 0x222c29f813702c9) (w 0xf243fb881d0bd6 0x19d42fd860905d6 0x2640a885ea82cb 0xf240b287f706de))) (q (q (w 0xbac30485fb064a 0x25dc032898b01c2 0x24b43308691130a 0x2664bb8985002a) (w 0x1cbc3478d8508d9 0x38627c88090c02 0x7d44c58b5312b5 0x14fa0a8c97700ca)) (q (w 0x15dc27c875b0a4a 0x19843e787cb0af6 0x3ea44048a84864b 0x25fc27c853f0f8e) (w 0x1a1c0478d2f0d92 0x261c19287110422 0x18044c5888b02ca 0x198440381130a8a)))) (q (q (q (w 0x269c0ea42118b0a 0x202409e86691806 0x1984300898b1f8e 0xc963a6872683ab) (w 0xf5c01a824101c2 0x11b413a89e11a32 0xe944e68809027a 0x7544b581810362)) (q (w 0x198408988070c02 0x14fa070c98b0b0a 0x38430486751a5e 0x151430086610422) (w 0x2640a888070226 0x1e72032c06512ee 0x19442e440998ece 0x17fc46d853f2002))) (q (q (w 0x251c03283f681c3 0x5461d783de80cb 0x31ea0eac8731261 0x116c14f88451306) (w 0xe745728b9f0256 0x9d60e788428423 0x21cc5428e750a7d 0x22421e4c8090e9e)) (q (w 0xf7e2bd8873011e 0x222a236c2691e85 0x209c11e893102be 0x2f3c302868482bf) (w 0x25fc39f815e847b 0xfb44ad8023047a 0x15ec0e48cfc847b 0x57a292c38b0c0a)))))) (q (q (q (q (q (w 0x14944bf873f0aba 0x24b44c28987047a 0x57e3308985002a 0x1a2111c2231b99) (w 0x1ea4439809109f6 0x182429281650446 0x25dc0af86610bf6 0xefa034c98b00ca)) (q (w 0x1a4496415f8046 0x1a64bb8985002a 0x88e439874f0fa1 0x19211ec66107bd) (w 0x1a44c5897702a6 0x25dc4c28015125a 0x308c08c849080d3 0x13bc6ba43bf900e))) (q (q (w 0xf221efc3470696 0x1a0c03443c997be 0x172c35782ca8923 0x21143f187f10d0e) (w 0xb2a2b1c6611082 0x122424580910b02 0xb2e3308a450ac6 0x34943ce809917c9)) (q (w 0xa7c4a286cf055e 0xb2c4b581b1104a 0x35c06f89a51232 0x2ce412c826d0786) (w 0x8c4c384f9104e 0x21ca04cc97f073a 0x2640c7816509f6 0x256c24886610a4a)))) (q (q (q (w 0x18044bb80651316 0x25dc4c5811d00d2 0x2641f680648133 0x596458896a8133) (w 0x1b0204cc0991259 0x115c448802b0d0e 0xb2e2bd866110e6 0x8a44c383df0a4d)) (q (w 0x256c1df897f0cc2 0x122e09f808b0aca 0x2e021a5c34b0361 0x17fc330857b0392) (w 0x26403480650916 0x39d400641c992ee 0xf5c4cf82d905ba 0x261c41385271fae))) (q (q (w 0x201c08c8cbb0cc2 0x22c2b2895b1746 0x25dc0348099027e 0x1f22006c0651316) (w 0x15ec2e487a108b2 0x25fc2ff80e10eb2 0x2e8c08c8661001a 0x15944ad880700ca)) (q (w 0x3603489770132 0x19841b380490791 0x21144c188088093 0x124250845b1082) (w 0x13e44138527148a 0x4ac330813f12fe 0x277c2964049930e 0x1d642bd82cb09fa))))) (q (q (q (q (w 0x261c09580490bfe 0x10e40f886610452 0x1a403281c9001a 0x25dc04c813f1316) (w 0x1262418540801b 0x1b2c0d5851f0199 0x18047cd83d3118a 0x2e8c006821f109e)) (q (w 0x87c22a823907ea 0x29145974065801a 0x27741064069888a 0x144449f80fd02ae) (w 0x120c297848500e6 0x26622a821f109e 0x2b0a066c6511aed 0x261c05a805b165a))) (q (q (w 0x16e31b86090d5e 0x131471087ab0d2d 0x23dc02d857d12fe 0x14bc04c878500e6) (w 0x16e112884f090e 0x14fc0ab85590a21 0x23dc40e86c50d8e 0x31440487ab1086)) (q (w 0x1e1434388450f26 0x11544c2805b097a 0x98c112884f00ca 0x251c00683eb12b6) (w 0x120c5c1405b9316 0x19649683eb12b6 0x210204cc0f515dd 0x14fc404881b0f56)))) (q (q (q (w 0x1e4c328864b018a 0x1e1434388450d8a 0x26143008f0b097a 0x256c02d80650132) (w 0x251c496822507d6 0x16e006884f1316 0x120c4b58a3f16a5 0x23545df406592b6)) (q (w 0x1942c288450d0e 0x213c4c583eb12b6 0x24b40068225128e 0x115425e405b80b6) (w 0x11441fa4065843e 0x15841fa40e1897a 0x213c0708ddb098e 0x72608c8d4882af))) (q (q (w 0x7844b58cef12c1 0x194070815703de 0x4ac4c9810d08b6 0x1a1c3048785130e) (w 0x251c09f884f0cc6 0x4841fe898481c3 0x325c1f1826501da 0x24c1d28ae5130e)) (q (w 0x116c241852f12d6 0x161442240ed8e82 0x213c07080ed81da 0x16c4a3898b001a) (w 0x304702887c81c3 0x1f6c2c689b70de6 0x17842ee82a10552 0x97c095810d062a))))))) (q (q (q (q (q (q (w 0x261c086c7411962 0x251c4c586630c12 0x3b2070c0e100b6 0x16c0708947109e) (w 0x5f202dc00d1316 0x103c20e841b076e 0x3864278a45098e 0x3b610f84490979)) (q (w 0x1cc49f80cb0a21 0x1fcc13a80e08197 0x103c48d841d0426 0x386522884f098e) (w 0x19d41ec88a30a7d 0x2d44c382df0c12 0x213c039858115ca 0x256c1ce83ef125a))) (q (q (w 0x14bc22d805b07d2 0xc4400684af0962 0x256c4c5848302ca 0x16c1f7892d07d2) (w 0xe1c03240b5801a 0x12f4213869c82af 0xe544278157043e 0xbac064415792b6)) (q (w 0x256c07083108193 0xfbc49680b502ae 0x262c006805b07d2 0x2d40ab80e71d96) (w 0xfa41f7895b125a 0x364c5800d00b6 0x3402dc08712ed 0xe4457e8026816b)))) (q (q (q (w 0x308c52281510b7a 0xebc7eb841c81c3 0xb0c52a4157948a 0x249a0b2cf99098a) (w 0x5f66628aa50996 0x1d344718ce11399 0x1de42a387cd0ae2 0xd9c0b2897f02fa)) (q (w 0x2b340fc8fab0952 0x5962b486410b66 0x1b5425f83291a11 0x2f84561888b0f0e) (w 0x261c061800f121a 0x1f8c1758809137e 0xb44524841d1092 0x1aac331816508b6))) (q (q (w 0x196c32081f913f2 0x29141d78f9701c2 0x262c3a0800d0b0a 0x79405c8bfa8187) (w 0x206425440e1898a 0x144a0bec2c3058a 0x384368803f183a 0x13140be8a210de6)) (q (w 0x38631f86390e82 0x14fc3728173001d 0x25fc3a687271776 0x6ac03e807901c2) (w 0xa7c07c86370a22 0x308c72d83e31012 0xe9462e8825178a 0x30c0d8896b18e6))))) (q (q (q (q (w 0x30e4c5800d0b0a 0x301c7e880b9071d 0x7b455c84a71b02 0xa941b789790952) (w 0x301c70a804a8173 0x3dbc43a886710d2 0x116c23388490cc6 0xa945228a130172)) (q (w 0xb54167880912d6 0x97c7e38bf91962 0x1d042c280c306de 0x262c4c2800d075a) (w 0x12e05a8977128e 0x3e5c0a88a410459 0x216205aca45075e 0x36041718ce10f7a))) (q (q (w 0x71c232841d10ee 0x16cc355816508b6 0x8543208acd13f2 0xebc7cb80b50126) (w 0x16143a081e1148a 0x261c4a48534816b 0x1ca439384f70d9a 0x3e4070897f0e9a)) (q (w 0xdd41f18809053e 0xe9462e8825178a 0x6c44b584a918e6 0x21c1d68585016a) (w 0x2d64c2874103c2 0x21243318f6f0ba1 0x116c2328467148a 0x21cc25486331012)))) (q (q (q (w 0x97c56d8fc71962 0x25dc3a080b506de 0x7844c58985001a 0x2002025c9470096) (w 0x2d636686cf1012 0x3e5c2bc89b5001d 0x14442df80368173 0x144201bc15b02ba)) (q (w 0x173c3018f5102b6 0x44c403835b0ace 0x3dcc2e440c39846 0x36c453686370376) (w 0x7e452989bd06da 0x1f7c5d580d7097e 0x271c1e38da70ce2 0x1d046d58d570656))) (q (q (w 0x262c4ad802304c6 0x38649685a3001a 0xd6c1d781550171 0x3e608988071846) (w 0x2574088868d0e21 0x28e401b84f91116 0xecc4fa8fe100f2 0x1b8c14f88010e5e)) (q (w 0x9441288090f56 0x206c07c81b112d6 0x30c1ad8edb1bf6 0xde08988071846) (w 0x30e3fd85951d79 0x2d47688d4f0de5 0x291440485a311e6 0x1fec19280c281f3)))))) (q (q (q (q (q (w 0xa7c2c283af01f2 0x3b34167880912d6 0xdc1b7825f1f8e 0x262c3a08113100e) (w 0x19ac2838e84806f 0x1a9c35589870992 0x173c2fb897f0c6e 0x24c25f85cd1a2e)) (q (w 0x2dc09980910de6 0x2e42b080b5049a 0x29141d7817b0f12 0x31cc7c7896b12da) (w 0x44c403803703f2 0x3844c58741001a 0x251c4bb804b125a 0x11c093814c806f))) (q (q (w 0x235c01b404b8e82 0x3d43208aea806f 0x30e17588408173 0x3062070c8090a61) (w 0x7cc6448c2900ae 0x2adc26586411592 0x3e63a0825f01d2 0x4461008b1307ad)) (q (w 0x29ac14f8f7d05c1 0x20244398beb016e 0x341f680868267 0x54601b892d12ee) (w 0x3ea0aac2810f11 0x93413682590266 0x24b43a783c3089e 0x4ce1ce80230b46)))) (q (q (q (w 0x25fc535805f1b65 0x9b412c81f701f6 0x113c4d8815f049a 0xfb44ad80230266) (w 0xe2c2d1892d0582 0x29140ef845c81f7 0xd0c22d81b108ce 0x8c0fc8ad102be)) (q (w 0x21cc30388090582 0x175c3b2879c8267 0x2c1c098871b0e32 0x17c3ac82e1053e) (w 0x217c4bf8911111a 0x37c23281f710ba 0x57c126826d04b2 0x8c1ce844f1362))) (q (q (w 0x1ccc367892d0582 0x56c0aa895a82b7 0x3ec0998c7312d6 0x262c0a8838b125a) (w 0x3ee4bb8037001a 0x35c6d68ad50145 0x5ec36a80b50e66 0x12942548a45068e)) (q (w 0xb041a58ac712d6 0x201c14081ff0116 0x256c1df856512b6 0x159400a808b130a) (w 0x262c4bb80fb027e 0xf82051c037001a 0x964156823f07f6 0x284207dc6cf073a))))) (q (q (q (q (w 0x6a099c4cd04da 0x13143d18cc50c7e 0x12243ba83008037 0x5c4400841f0846) (w 0x54c4c54151948a 0x25dc0a9c0370146 0x23ac6aa85cc82ab 0x56e40385950bea)) (q (w 0xf5c5248171133d 0x5420b2c1b11fae 0x2024143899f1d72 0x18cc2ed820107ae) (w 0x59425284a9084e 0x5450481ff0116 0x5462b2895b0232 0x11020bec0170949))) (q (q (w 0x25dc0aa892d02a2 0x28c01b800d1316 0x28c08e898a82a3 0x141c578814c823b) (w 0x13fc0be415584ae 0x3e020bec43903f2 0x386c5d0814d01ca 0xdcc5b484670256)) (q (w 0x56c496898713e2 0x20244398beb1e6a 0xb04390898502fa 0x1d6427f843903f2) (w 0x544051803702a6 0x55201bc00d023a 0x35844a980570992 0x198c35386a90c76)))) (q (q (q (w 0x6c452284671092 0x1ac5b4845b125a 0x7e4568836b06e6 0x254404873f0872) (w 0x54c4bf809510e6 0x340a880a31316 0x1a9201bc977006e 0x23f4026867b013a)) (q (w 0xfbc01b406b90d6 0xc5c5488946812b 0x2761348a750782 0x272051c5951af5) (w 0x262c4ad809d873a 0x2544a3411d812a 0x4741f58036812b 0xbac2fb80a2823b))) (q (q (w 0x210c0e884608147 0x120c2248669097a 0x1c720a8c84d148a 0x10740eb849905f2) (w 0x12f43f98a2d0436 0x120c522844902a2 0xe5404e4153909a 0x22c44b5830b02a6)) (q (w 0xe540a9409d925a 0x262c04e895a82ab 0x27608e8037001a 0x56e1d28cb9200d) (w 0x14bc2b48ab51089 0x21343ac83970fa2 0x21740ad417d872a 0x71e0d980368377)))))))) (q (q (q (q (q (q (q (w 0x32444b541df813a 0x1dec1b3834502a6 0x1ccc49689b9059e 0x79615480c504be) (w 0x1ccc0d1c3a50345 0x75a0f6c1f319de 0x11141d7841f0b0a 0x7b44b58a450906)) (q (w 0x77c42681e5125a 0x344c5811d013a 0x2354324409d806e 0x21cc426820b0436) (w 0x2354326897e823b 0x21cc404850d090e 0x796522833083bf 0x25ac52284830a19))) (q (q (w 0x202401b88b103db 0x19320f7c98b013a 0x21cc4a3897f072a 0x806105846083ef) (w 0xda0f7c1ef12b5 0x261a106c1ef07d2 0x856090812b0562 0x1932106c20d128d)) (q (w 0x184114c74d04de 0x1d0412f82c11012 0x27443980371316 0x15d413b4061841a) (w 0x21343a684710f92 0xfac0f7422d90e6 0x1d0c4bf4257806e 0x340308779045a)))) (q (q (q (w 0x95c496898b04be 0x186106809d006e 0x21cc3a088090451 0x12c22d8b568453) (w 0xd9c1b88c9704df 0xb041a986550992 0x25fc3a08855109a 0x97c12b892d0452)) (q (w 0x27401b898b041a 0xd4c26481a284eb 0x24b44c587410582 0x9d422981f312fe) (w 0x262c12f81ef0452 0x213443981e512d6 0x95c496800d1012 0x8a6106809d006e))) (q (q (w 0xdc415b826f07c5 0xb041d2865506ce 0x68a137c74104be 0x114c0f9874119de) (w 0x1de4116897f04de 0x24b403089850452 0x21cc0f2896b04ae 0x202401b800d109a)) (q (w 0x262c10681ef013a 0x1e14039817e80c3 0x115424184870a5e 0x193204ec061006e) (w 0x26c0bfc8730a02 0x98c3a086f512fe 0x68e09f83ef128e 0x246c178820b0121))))) (q (q (q (q (w 0x1cc03e852f0a7e 0x1154445833b0666 0x116c713852e83df 0x1ea40618986841b) (w 0x86c0a480910256 0x83448d81e10416 0x93413681ef103a 0x24b407784551dba)) (q (w 0x30e4ad839d130a 0x7dc0ea8779175d 0x26144a383870186 0x3daa061c95b125a) (w 0x3b74266839f1756 0x98c114cb8f053a 0x68c49680c30e82 0x21344c2895b092e))) (q (q (w 0x18401b800d1316 0x1f741d089688187 0x3afc1e28cef1a56 0x98c05c41a39b8e) (w 0x95e4ad8763045b 0x53c0f18b9b00d5 0x3b742628259065e 0x5640f980f5142a)) (q (w 0x262c320839d166a 0x95c496822d001a 0x262c061895b130a 0x272035c037001a) (w 0x1cc2888edb1116 0x115428084bd0a5e 0x1ac7cd83ef042e 0x1cb204ec03700c2)))) (q (q (q (w 0x1c9a061ca251752 0x8b640486e30f56 0x27601b884d0139 0x68400782ed110d) (w 0x173a0d0c117020a 0x165c25f88410fc6 0x222c31b86ef103a 0x125c793817d0ef2)) (q (w 0x7bc4458e5482fb 0x13ec10889870d12 0x1ea4422817d12fe 0x82c04881a103c2) (w 0x2bb4106891b0436 0x1b3c399892d073a 0x5f64ad8455070e 0x160c76d80cb107d))) (q (q (w 0x155c445811d12c6 0x7543a7815109fe 0x11540fb88730446 0x5f44048947070e) (w 0x251c04e800d1316 0x32e01b806100d6 0x2c1a026c0830099 0x20e578814b1ebe)) (q (w 0x32e065884d006d 0xb04305873d0075 0x47616083f48077 0x24b204ec09d0196) (w 0x29c19d4095812a 0x744344822b1116 0x386c4c382eb1086 0x4fc4a38387097a)))))) (q (q (q (q (q (w 0x120c263884d01ce 0x289c188824d148a 0xdc006809501ce 0x25604e895b00c2) (w 0x261a053c7410135 0xaa40538fa90146 0xe7449687410d9e 0x291424180e08147)) (q (w 0x28c1e0843112d6 0x21344ad8263073a 0x7cc07381a28147 0x2543a082630146) (w 0x1ac2d1895b013a 0x1ae01b800d1316 0x291c0354095838e 0x2bc44b0409d806e))) (q (q (w 0x11c12985051c0e 0x39f45e284c50e86 0x2594590817e8147 0xe943a080a312fe) (w 0x21041aa8816814f 0x3f84007851500f2 0x144c264822e80f3 0x9346b18aa11386)) (q (w 0x11c03c83b313b2 0x125c404817f12fe 0x2f1409f87410582 0x23842c285011922) (w 0x282422889850232 0x1e6024896b014e 0x2fbc129822f0375 0x1e4154803b1d36)))) (q (q (q (w 0x125c05389850232 0x1244b587410582 0x8bc15b89608077 0xea024c7410582) (w 0x3ca40bf403b909a 0x1e65648c2112fe 0xb045f982b70291 0xe9c75b40a78e82)) (q (w 0x1bc42a58db90542 0x2d4171824d0de6 0x1a41d786d5008e 0x25ac0a68a450906) (w 0x15fc1178049056e 0x261405380d701b2 0x7cc67780791412 0x1d0416084510076))) (q (q (w 0x1a610d80268077 0x1ac04a803b0139 0x18401b800d1316 0xde3f981e4801b) (w 0x98c3a080ad0135 0x21043f984028077 0x21342808585041e 0x131c2418a450582)) (q (w 0x2074344884280c3 0x18bc0d5406b85d6 0x137c3dd40799db6 0x235204ac1190cae) (w 0x26e25e841f02da 0x8da04ec36701d9 0x320c52b885d17ba 0x344c586d10da6))))) (q (q (q (q (w 0x342148976815b 0x30b47d889aa816b 0x1a7407185ab061a 0x1dec3be839d144e) (w 0x284409986cf14ea 0x32e4c58269001a 0x32a099c7630169 0xe744c582691dba)) (q (w 0x217c42e83068197 0x36c7d88db910b2 0x32c4968987130a 0x744e88427061a) (w 0x29d45138a110efa 0x10a4134839d0006 0x344c587330d9e 0x24b4077809e8197))) (q (q (w 0x9a453a877d0ef6 0x32c05a409f8e66 0x123c3d240cb8266 0x2844213896b0992) (w 0x269c4bf83c11162 0xe7476e89851746 0x251c428821f04d2 0x262c065892d12ee)) (q (w 0x32e099800d0852 0x17d414d88331815 0x5462ca880d09ee 0x1bc479784c30159) (w 0x262c39f8269152e 0xaac7188d3682fb 0x232c2c9823f09ea 0x30446c89ab1906)))) (q (q (q (w 0x1df41ce8269001a 0x15a418e417f9316 0x2b43c987e10f9a 0xc340bf8813046e) (w 0x15c0be87790efa 0x36c0a8897f0e7e 0x2bb44c2842712d6 0x11b44e888b1144e)) (q (w 0x261c1ca874f03d6 0xc05a8947125a 0x344c58269073a 0x262a02bc0cb0266) (w 0x128c4c340db88da 0x116c5138ae501ae 0xd641e084270f4a 0x87c13480db130a))) (q (q (w 0x342148977073a 0x24b44a3898b027a 0x15e09980cb00ae 0x32e4c5813f0075) (w 0xb3c58482a31b71 0x1d041348d570bb6 0x36e6e38c1b0efa 0x2fd46ac849314c5)) (q (w 0x2f41b482a313a6 0x358c63380471462 0x27c496825d01b6 0x1df43a086cf1962) (w 0x9a40068a111836 0x2daa04fc0cb1316 0x16b42fe84cb0a36 0x16a4028897f185a))))))) (q (q (q (q (q (q (w 0x10a437a8a9901c6 0x35c09f898b0e82 0x2f60068003130e 0x32e14d80791a21) (w 0x1f0c24c804f001d 0xbf404d819d0f8a 0x2dc20f8bbb1cba 0x2b422d8ed10fd6)) (q (w 0x746a285c90b9a 0x354c54b84bf0986 0x24542ca880d136e 0x25fc2fb8b6b053e) (w 0x32c405e89850196 0xf1406b8003130e 0x11241348741073a 0x85c4c58a9512d6))) (q (q (w 0x7600680b5013e 0x34dc43388f9105d 0x2fd4061847b1e66 0xc5c2728045007e) (w 0x32c4bf801d0efa 0x26142fb8b6b054a 0x112406b8987017a 0x25ac4e983c50006)) (q (w 0x2a542148269073a 0x262c3a0800d1962 0x2d410b813f013e 0x2e9c74c8eee803b) (w 0x371c12e803f873a 0x262c3a08269125a 0x3a00ec01d001a 0x1b34511824b00de)))) (q (q (q (w 0x10540b88413053e 0x6ac16786f30ad6 0x35c18b851112d6 0x76c5108427147e) (w 0x1d0413484c50052 0x11642882c10316 0x13a40d4800913b9 0x1b146bb84491ea2)) (q (w 0x18047cd83d3118a 0x2dcc4bf8045130a 0xa5c4c5818b10a2 0x744bb8bcf0582) (w 0x76006842900ae 0x472022cf431259 0x13c200ec057003a 0x21644d588cb0f2a))) (q (q (w 0x744ad404f995a 0x10c2b780a4803b 0xc7c496405783fa 0x27e21d8b3a80df) (w 0x741f780a5928e 0x2b6006842912ee 0x74496830b1315 0x136200ec95b015a)) (q (w 0xfac05a40ad8fd6 0x31a061c92d003a 0x21844d5889302ce 0x2984246893481b7) (w 0x6ca099c473118e 0x93c0d9413d84be 0x30c00e80b502cf 0x261c4528cd482fb))))) (q (q (q (q (w 0x26ac46584f31ea6 0x1d346148cb111de 0x2adc4bf84cd0996 0x251c12f874103b6) (w 0x2bf411883e90dca 0x30c4c5801d01ae 0x5fe00680b502fa 0x5b40ba869308ed)) (q (w 0x1fd43fd887113e6 0xebc05683d7129a 0x1d3427b8bbd12d6 0x39f412e897f17ae) (w 0x6cc16087410e86 0x262c0018987101a 0x30c0068453027e 0x5fc05a817d003a))) (q (q (w 0x7405a898b027a 0x25fc39e81b282ff 0x284425f85cd0bea 0x262c00189870b2a) (w 0x1ae456c419d801a 0x23cc4bf8dfb008e 0x29844b583af02a2 0xb043a0825d056e)) (q (w 0x67440681eb0366 0xc4c38595027a 0x5fc50489850232 0x30c09f80b508a6) (w 0x4f6006898b003a 0x34a0a8c4f70265 0x169a069c0e903e6 0x720bfc00d0b46)))) (q (q (q (w 0x5fe496817f07d6 0x251a0cec2c101a5 0x4f40bf819d01f2 0x944b540f99316) (w 0x11140cec94702ff 0x68e40a8a8c8343 0x6a600e83e90169 0x319c55882a31add)) (q (w 0x28443be88d91b16 0x33bc3a08cb11372 0x97c0f9800d1b82 0x184c4bf41bb9316) (w 0x262c001804b130e 0x6ec3a0825d001a 0x6a44c2894704be 0x4f44c580c303e6))) (q (q (w 0x167456940f981f2 0x6ee09182c6827b 0x6e44c386630219 0x62c2bd87d50e9a) (w 0x251c006842912ee 0x30c4c580f90352 0x7ec471417d82fa 0x16a43be85730da6)) (q (w 0x288428986f301ba 0x25fc02384c503b6 0x97c061825d02fa 0x3e40d489470e82) (w 0x34843e7417d9316 0x262c12f80c50f26 0x15ec4d3821311aa 0x251c4c5818b10a2)))))) (q (q (q (q (q (w 0x25dc0be89850352 0x6e607c800d0852 0x34e43c98d25130d 0x1de425f83670f96) (w 0x1d6c53a8a110caa 0x214436781b912fe 0x251c12f80c30316 0x2614504898b0352)) (q (w 0x34214897702fa 0x15420dcc01d01f2 0x62406084c30c9e 0x81c3378b77030a) (w 0x261c0db810d10ee 0x49c0f0814b1656 0x11c12f84290096 0x32c432a837106d2))) (q (q (w 0x25fc4c58741001a 0x28244c281b906b2 0x6a40c5894702fa 0x25dc00e88510186) (w 0x344c580f90852 0x87c5d189a6803b 0x2354101404b90a2 0x35dc2bb82131bb6)) (q (w 0x17cc42885c71106 0x30e42a8edc8183 0x25ac2398313170d 0x4361ae87ac81f3) (w 0xfbc0bec5a70019 0x96400f804e830b 0x2e4c76e83bd1852 0x1b3c49680ef07fe)))) (q (q (q (w 0x262c0068b350006 0x32b40cd404f873a 0x36c00f88b90da2 0x30a40998259087e) (w 0x7ac27b8a27077a 0x25fc07783ff1726 0x614027892d130e 0x2cd4001801d0712)) (q (w 0x13e1ce898b001a 0x262c39f801d0035 0x10fc42d8c548037 0x24b442381eb003e) (w 0xccc42e82e31172 0x1de44bb8e9308aa 0x32cc12682590036 0x131455d86f50f46))) (q (q (w 0x262c1ce8b35009e 0x7400683891296 0xfa44ad401b928e 0xe2400d894712ee) (w 0x17b42f3401b801a 0x6c4c2404f9682 0x4ce1748c548037 0x1fc25b82db0321)) (q (w 0xd7427e889d0a5a 0x1eb4113867d06c2 0x18541ac86cb0d82 0x148c015888b0a9e) (w 0x12c2ff87590d62 0x2144280800d0af6 0xac1c24185803a 0x2db420783230666))))) (q (q (q (q (w 0xc44513848f049a 0x214400e850101ce 0x6261ce898b15da 0x1b14365831b1a8d) (w 0x2e8c10f84a3019a 0x17cc27d88510312 0xc7c22a41898b2a 0x20b42f0418b884e)) (q (w 0x4ac2778d2515ca 0xe743678189130e 0x24b4006897f0316 0x62600e898b12b6) (w 0x32120cdc9e30a7d 0x6a642886510aee 0x278c0cd888b1651 0x1d3c00e85f30352))) (q (q (w 0x2db420783648337 0x318422d829f12d6 0x66c4c38ae5173e 0xe740c2818b0312) (w 0x2144280800d125a 0xfbc00e83e912b6 0x342148977128e 0x18543cf8930830b)) (q (w 0x12541b18a3a8313 0x7400681dd0d5e 0x11545e783d28317 0x153c03f419b803a) (w 0x9ec17681910666 0x269c21b8ddb044e 0x2a8c02588510a02 0x3a025c4510bfe)))) (q (q (q (w 0x140a082c105022e 0x144429981919b9e 0x6de630896a8353 0x61416083bb07e9) (w 0x114410f82388373 0x112c00741c7803a 0x934060878100a6 0x52c58c8127130e)) (q (w 0x201c3a082c11912 0x262c0c28047038e 0x30600e8501136a 0x4ac42e852b0299) (w 0x319c4c383410542 0x37e412685f31ac6 0x35c06c80e507ae 0x5ec1d789b50182))) (q (q (w 0x71c00e8451100e 0x3060c2897f008e 0x256c06080f90019 0xd3a060c92d0372) (w 0x2144025857b0056 0x744ad80c10a02 0x1642025c1b9030a 0x3061f283e70752)) (q (w 0x11c54d81230b41 0x3400e858f1612 0x1762072c98b0e82 0x1a6a093c4551446) (w 0x1604365864b0576 0xb044c582c91446 0x89430080cd030a 0x2e0c00e88510096))))))))) (q (q (q (q (q (q (q (q (w 0x61402581931316 0x1f3c0c3898c8297 0x15ec325802b0a7e 0x2144066814b16e6) (w 0x614160801d0a02 0x33602582250c02 0x66a0a5ca230591 0x3340258ba316e6)) (q (w 0x118c51a404b816a 0x5ee025817c819b 0x2644c5417d8ec6 0xfac0be895b0133) (w 0x313c41b417d82f6 0x78c28e88ff08b6 0x162c4d5885d081e 0x964199896b0fae))) (q (q (w 0x16c43bc824d04da 0x2fec21384310aba 0x211c39f84c50162 0x256c4bf850110a2) (w 0x262c00e863d0c8a 0x24b4074817b001a 0x2acc4bf40b182fa 0x24b4074898b0162)) (q (w 0x20444d540b182fa 0x169437680c70fc2 0x9647e48dc50306 0x344c580c304da) (w 0xe74322863d01d2 0x246c5b389868187 0x30c39989e70faa 0x5f4496898b073a)))) (q (q (q (w 0x742bd8a170ef2 0x4a2061c17b10a2 0x256c4a380c319da 0x5ec0be80b1125a) (w 0x69408540c3803a 0x251c50b802b1116 0x2c406188510af6 0x24b4074817b003a)) (q (w 0x2bbc4ad40b182fa 0x24b4058898b01d2 0x2c60bd81b302fa 0x3b1c129858b182d) (w 0x2ff47378af70a26 0x39f44bf84c5008e 0x262c05887411912 0x30e0be892d01d2))) (q (q (w 0x1f4c3e781870e99 0x4ac1d48320818f 0x6944c3410b92ca 0x31c445810b0056) (w 0x1404428857b03c6 0x39f464480c309fe 0x3400e892d01d2 0x1d04160817d02f6)) (q (w 0x2612058c98b0162 0x2c605880c38096 0x12c1c481b312ed 0x162c74640c7801a) (w 0x16c412c826d0b12 0x25fc39f84c517f6 0x42e3bc854d0d62 0xd8c44586810929))))) (q (q (q (q (w 0x15ec29186b10d8e 0x18dc0858baf12fe 0x87c25e800d1316 0x14041f7892d01de) (w 0x74058845510a2 0x1b2c25d8b4a82fb 0x25fc2fc857b0eb2 0x3bc0ac8ab3130e)) (q (w 0x25fc039833c8307 0x42c0be8baf024e 0xfbc49680ef0306 0x256c2808851128e) (w 0x87c00e80c71316 0x12c1c489770162 0x1f40c840c7801a 0x1d0400e82288217))) (q (q (w 0x25fa093c98b04c6 0x232c02084f51732 0x3a2c5eb8ff709c2 0x19422d823b170e) (w 0x744b5850110a2 0x12c0068e7d0162 0x262c0638741125a 0x105457e81a68083)) (q (w 0x325c3ee888705e6 0x1940a5845b0126 0x1404428810b12b6 0x24b473e8041024e) (w 0x1d04006804b0712 0x7422a898b018e 0x4ca020c0b1043e 0x1bcc0b088a70da2)))) (q (q (q (w 0xeac0d5885d178a 0x2fec06b80e301ee 0x2dcc4bf84c50052 0x3440a821f0e82) (w 0x256c13180b108aa 0x31c020801d07d6 0x2dd44bf40299316 0x62c036839b0af6)) (q (w 0xa431b88f70056 0xfac032895b04c6 0x744b5850110a2 0x31c3a082c10162) (w 0x23da014c0411316 0x57471086cb1dae 0x16045d6822112fe 0x64c085814b04c6))) (q (q (w 0x104014850110a2 0x87c00e80c71316 0x4541eb40298162 0xa40bd4041851a) (w 0xc8c24c40298186 0x12e22a87eb0fca 0x2892032c58f116d 0xf12036cc81054a)) (q (w 0x36fa058c3a301c6 0x2bbc2d480bd0da2 0x6c3a08263073a 0x342d1898b0052) (w 0x2f64968193042e 0x740288a1b00c9 0x7ac3a08e7d0712 0x168c00d800d1316)))))) (q (q (q (q (q (w 0x12a028c0dd0052 0x14412686d500d2 0x74280845501ae 0xa400d812712b6) (w 0x14600685a30712 0x335469b86cd1959 0x1a614f82a51b02 0x221c36a82f315f9)) (q (w 0x3a6c1678c83049a 0x25fc056874d00d2 0x2fcc072858f1642 0x42c02883bd1852) (w 0xc4c384550582 0x1d0473e801d0a02 0x262c093895b03d6 0x168c1c480290036))) (q (q (w 0x5444bf4051801a 0x1444b5823b0146 0x262c3a08987017a 0x168c00d800d0006) (w 0x2640e640518052 0x1a601485a30036 0x15a427b874d0a51 0x3ca44bf814f142a)) (q (w 0x2b240f980e914b2 0x34001898700d2 0x262c014801b00a2 0x5c409e401b8b46) (w 0xe2400d897680a3 0x3200dc00d0b46 0x2f9a034c0290006 0x13b421f82a51606)))) (q (q (q (w 0x13c4e38b6b037a 0x25fc24f839d0c6e 0x2034065895b0ada 0xfac7cd85f70b2a) (w 0x6c10b8985130e 0x3400e8455092e 0x1a44c587410052 0x13e4968763125a)) (q (w 0x256a034c01b1309 0x13c4c583eb0076 0x3a027c92d0ec6 0x53204cc9510506) (w 0x381c28982b70d42 0x1eec4bf84bf008e 0x261c00e8637160a 0x201c00680290006))) (q (q (w 0x286a051c98b0e82 0x48c15b804904ca 0x1d04006802914c2 0x3b440d740499316) (w 0xebc0078171115e 0x1244b5810b136a 0xfa447081b30146 0x115400d88070232)) (q (w 0x2640484049803a 0x6bc105821b02e2 0x42c4a881050352 0x3b5c6fd409988aa) (w 0x26600e89470132 0x1bc42c98ccf1d41 0x1cfc369823309da 0x198c4bf88a10be2))))) (q (q (q (q (w 0x394c20481210246 0x3a1c53088c702a2 0x25ac40a8473132e 0x165400d880d0132) (w 0xe745768003130e 0x1244ad800d0052 0x266027898b00d2 0x41417782010351)) (q (w 0x262c0858737110e 0x28e00e838708aa 0x68c07d8e530375 0xa4006847314c2) (w 0x2f64c586cf0036 0x28c44382f71bf5 0x50c05e896b0216 0xe1c04c86cf0e66))) (q (q (w 0xc00e8455128e 0x34014839d15da 0x262c034804912b6 0x72c5a14099809e) (w 0x98c6e3803f1cc6 0xe7457680990e82 0x262c034804912b6 0x1260278029001a)) (q (w 0x2d2027cedb0a7d 0x2a8428940498092 0x360415b80c08133 0x29c06b80d9045e) (w 0x251c0f5874119de 0x25dc4ad81f307d2 0x12400d8985125a 0x28e014800d1316)))) (q (q (q (w 0x253c63383af0ca5 0x30742a686aa814f 0x346e0801d0a6e 0x2f6014804903e6) (w 0x1aaa060c55912ad 0x2f432186ef0a86 0x10c6408a24817b 0x854170897f053e)) (q (w 0x2f2061c0390e9e 0x1ccc3f088791022 0x2bbc4a380c30d9e 0xb1c42e824d029e) (w 0x216400d8dc112e2 0x2bb41e2825910be 0x524091898b073a 0x39c01481f3001a))) (q (q (w 0x2bbc4a383870092 0x262c024801d01ce 0x1ba05ec0a3125a 0x28c02480bd1baa) (w 0x64c00dc01b130a 0xde40a8896a8147 0x2d205ec029001a 0x1d8c00d40a38146)) (q (w 0x1cb422d88ac816b 0x344405e81210c5e 0xa400682b10536 0x6f42b78064817b) (w 0x262c3a0801d1b7a 0x1240c6800d0052 0x261c05e897e80cb 0x19400680290006))))))) (q (q (q (q (q (q (w 0x289c5a980f101be 0x131c00d813f0076 0x262c131801d1706 0x25dc02480a3016a) (w 0x10a4006401b80d2 0x6e375800d8036 0x3414d8edb1dc1 0x13e43448d92803b)) (q (w 0x2341cc89071df2 0x258c3938725107e 0x2024439884d04ee 0x3436e87470566) (w 0x14040cc87ca8053 0x3442887471db2 0x39e404a804e8077 0x2c9c598800f05fe))) (q (q (w 0x1260068119113e 0x13e3a484471781 0x1d2c54382890221 0x19600686dd1006) (w 0x1d1c1598a8508fd 0x1a600688090dba 0x256006893d12b5 0x3a1c5e281cb15e1)) (q (w 0x27d44b5801114c2 0x373c4b540a3875e 0x20ec3a382b31e5a 0x1d140238bcb0146) (w 0x39e44fa40a392fe 0x13c00640b5801a 0xc4c3880d0146 0x13e00689470dba)))) (q (q (q (w 0x261c1eb8445036d 0x344018cbb016a 0x343a38e568147 0x192c328853f016b) (w 0x28e00688030146 0x12fc2e18f1b1909 0x214456587070056 0x11c36e88030e8e)) (q (w 0x251c4ba80a3001a 0xfa40278d2712fe 0xf5443640a3801a 0x373c41988010a7e) (w 0x2f600687470dba 0x14fc10c8ef91775 0x17cc65d88db00a6 0x41c6938803101a))) (q (q (w 0x2144149827f001e 0x343a386dd0566 0x6dc22280bc8187 0x1d1c15980c3130e) (w 0x9fc4fa800f1d72 0x13c69380a30526 0x341f486dd1006 0x256c04a83e90052)) (q (w 0x25649e800c809f 0x20ec6e786311381 0x11a40458003130e 0x1d2c38384dd12ee) (w 0x3414488030dba 0x19465d80d48147 0x25dc234813f0232 0x200c4ff80a30056))))) (q (q (q (q (w 0x11a4712800d0512 0x25409f83f712ee 0x13e42cc861880cb 0x258c3928c471002) (w 0x200c3a388730566 0x28e00688090dba 0x13c4bb808b00ca 0x24cc006404f92b6)) (q (w 0xacc067872680cb 0x1d1c76c887306fa 0x3440486dd1006 0x1e7c62180ae817b) (w 0x9fc21b8d8510da 0x1b743a38d930526 0x1514693860107da 0x2be00681131006))) (q (q (w 0xec427c8e81001d 0x1b5c39287ff0766 0x1b743a388730146 0x2f8a051c00d1012) (w 0x25aa061c00d0226 0x27d444a40c79e5a 0x29e42e688cd12d6 0x16542fb880d0ada)) (q (w 0x28c0018f4d130e 0x44c401893d015e 0x341f689470186 0x256c496819312ee) (w 0x200c474404f809e 0x200c00640a3801a 0x30e3ab800c815f 0x32065c4d70019)))) (q (q (q (w 0x201400640cf89aa 0x366144800c81ab 0x3206ec4010019 0x3b6400640df8eaa) (w 0x396333800c81c7 0x32078c6df0019 0x1c2c00640fb8dc2 0x456384800c8223)) (q (w 0x32091c7030019 0x138c00641278e02 0x4f637e800c8267 0x320a1c6ff0019) (w 0x136c006414f89ba 0x5763a9800c82a3 0x320b0c6fb0019 0xa4c006417b84fe))) (q (q (w 0x60e145800c82fb 0x320c2c2790019 0x1e0c006418b8e0e 0x646351800c831b) (w 0x320c9caad0019 0x28340064199950e 0x68e6f8800c8337 0x320b1c1630019)) (q (w 0x202c00641a993da 0x6e66e9800c836f 0x320ddc2f50019 0x3a0c00641c79c8e) (w 0x73653d800c8397 0x320e8c88f0019 0x3b8400641d59152 0x776782800c83b7)))))) (q (q (q (q (q (w 0x320f1ca790019 0x22ec00641ef9c66 0x7f67c9800c83f7 0x32101c33f0019) (w 0x395c00642078c42 0x84620b800c841b 0x32109d0030019 0x17bc006421586ee)) (q (w 0x88e620800c8437 0x110a0f4c1e90019 0xc2400642278036 0x8ae497800c8453) (w 0x32117c3db0019 0x286400642338a2e 0x8e6565800c846f 0x3211fc9010019))) (q (q (w 0x2e44006424b84e6 0x95e3a3800c84a7 0x3212cca930019 0x2f04006425d9daa) (w 0x98e544800c84bf 0x32132c01b09a1 0x29fc006426994b6 0x9be36e800c84db)) (q (w 0x32139c9ff0019 0x33ec006427596de 0x9ee65a800c84f3 0x3213fc8dd0019) (w 0x29f4006410f821e 0xa0e55e800c8503 0x32143c99b0019 0x20d40064289993a)))) (q (q (q (w 0xa365b8800c8517 0x32149ccdb0019 0x19fc00642978bc6 0xa766c9800c8537) (w 0x32151ce6d0019 0x154c00642a597da 0x25e04b800c8557 0x32158cd1d0019)) (q (w 0x3bfc00642b7880a 0xb0e3cb800c8577 0x32162cf090019 0x387400642c78a12) (w 0x6600c800c8593 0x32147c28f0019 0x9f400642cb8e2e 0xb46432800c84fb))) (q (q (w 0x3216ac78f0019 0x10f400642d98f6e 0x65e0cb800c85b7 0x3216ec7050019) (w 0x227c00642df98b2 0xba63b4800c85c7 0x32142c2850019 0x28a400642918522)) (q (w 0xbd6332800c85e3 0x3217cc6b50019 0x10ac00642ff9802 0xc6018800c8603) (w 0x32124c2490019 0xdf400643079662 0xc2e570800c8613 0x32186cb850019))))) (q (q (q (q (w 0x111c0064311871a 0xc56267800c8627 0x3218bc6470019 0xacc006431b8822) (w 0xc7621a800c8567 0x3200dc01b1879 0x5bc00642e585ca 0x9ae135800c82df)) (q (w 0x3218fcc2b0019 0x153c0cd400d9aca 0x2620cdc1dd0a7e 0x251c3a2804703d6) (w 0xec25f892d12fe 0xc241638127049a 0x2bc12b806501c6 0x13c24b83bb04de))) (q (q (w 0xc2641182c48133 0x6b2190c4491065 0x11ba0d6c44902ea 0x261c4b5880d0456) (w 0x9bc0578003017e 0xc8e0998597009e 0x3e44c3834901d9 0xe7405783c3081a)) (q (w 0x1e45da40ed925a 0x1e62cb844902ea 0x274c4a3839501d9 0x214402780ed873a) (w 0x2bc0c582630646 0xc961378257053a 0x318c05585c31909 0x240c0ba81ad00f2)))) (q (q (q (w 0x109c217896b0456 0xc8c10f8851064a 0x2d402785a31da2 0x9bc0c58133053a) (w 0x2c3a03cc257015e 0x26403c80ab8876 0x1e6027839d125a 0xd41408ed10145)) (q (w 0x373c62382c5076e 0x3cb4513896b01ae 0x261c2ca880d003a 0xacc05785a30006) (w 0x76126825704de 0x2d618b885101d9 0x21b400788330a7d 0xfd416b8199030a))) (q (q (w 0x2d4213842f12d6 0xacc1dd801d062e 0x1e4055825704de 0x13c1ce892d0132) (w 0x24415c8728803b 0xea03cc68109f2 0x23d201dc0af058e 0xc4463a40998c6e)) (q (w 0x95c15980e31dae 0x15b44b5826f015e 0x16540f1880d00ca 0x2ae00189870bee) (w 0xc8c21d89d30ec5 0x9bc057829d0316 0x2d612b804f073a 0x373c16283ef0529)))))))) (q (q (q (q (q (w 0xeec057856d12d6 0x17dc2ca81e3101a 0x3b60558003130e 0x2d20e0c1c103b5) (w 0x9bc12b82b301da 0x17dc0e0804f0156 0xec055c003130e 0x340a01dc04f0776)) (q (w 0x1b142c087b300f2 0x151464289e1036a 0x214411c829d0056 0x9bc05785a304ae) (w 0x1e613182250c02 0x1fc412e813d0b71 0x242c5d188c511ea 0x180413780af07de))) (q (q (w 0x2d421d83c0816b 0x2d603c824d073a 0x10ec681818515fd 0x1e405a8f9b0202) (w 0x741ce80ab0076 0x25da00ec04f0b46 0x13c00e892d0aca 0x7420c89768077)) (q (w 0x1ec116401d809e 0x49c0ee881b0f56 0xa1413780af1116 0x11fc33a84f880f3) (w 0x9bc159866100d2 0x1ee3a28be880d3 0x2ae2cb85f308bd 0x25dc0e3881d03bd)))) (q (q (q (w 0x13fc158892d0aca 0x71c34484f8816b 0x258c2a4883f0e4a 0x2134439825705b2) (w 0x2d4076c80904de 0x15944bb803b015e 0xa205ac92d009e 0x15944bb80b508ea)) (q (w 0xee01d892d009e 0x2d609981170145 0x1ea08bc28b0a7d 0xacc08b407b89da) (w 0x45e057826f04ae 0x165c00781010591 0x98c03c827d0522 0x1e601d86030e9a))) (q (q (w 0x9bc3958cc90e49 0x7067fa8c46836b 0x2bc16380650179 0x1a612b806880cb) (w 0x1b6c18481e3001d 0x19205ec0af0b2e 0x1e40344065803a 0xa2032c01d00ca)) (q (w 0xa600e803b07de 0x6645f581c109f1 0x1c9401d80af0492 0x1794424406984de) (w 0xc2405e88ed0c06 0x1c9c03481170b2e 0x9bc43982570e4a 0x2914404803b015e))))) (q (q (q (w 0x14fc0a1877680d3 0x2d342e68689053a 0x91c18283b90202 0x13e42fb8595188e) (w 0xacc392872712c6 0x2bc137887304ae 0x1a203cc8090076 0x92403c40698776)) (q (w 0x1a40d88f65128e 0xa402783bb12ee 0x76032801d0076 0x6d2014c56d12a9) (w 0xee137872b048e 0x9a2027c28504e5 0x9bc3a684f7129a 0x95c1084065901a))) (q (w 0x1e6137801d00d3 0x9bc034c06500d1 0x2f6027801d0a72 0xe741e280ef1309) (w 0x1e400e8269049a 0x1e605e819f05ce 0x1018a72 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,21103604058729287194475188061309468696),(1,8523620439),(2,8117522257818525302825),(3,222653386473476),(6,15235137703),(10,5704785945),(11,51082724152840583100506175),(12,120952051105864),(13,1724118719186750405789502427758596),(14,1744998),(15,21103989392321687633586831061726494745),(16,257517220538453227335741284372),(17,4362575925),(18,6912696361),(19,35228355444348530478410571729640718364),(20,534855084482621898224709918772),(21,15906611296),(24,8560262144831886925868),(26,108312969625746),(27,9445804928566027509886),(29,619044377583652495689627533414),(30,64381978286910166150676505),(31,38387231934245129800531984),(32,73751411787513492463255580),(34,83568588398628),(36,959370086869991452),(37,9039773893659764031516),(38,9740205152084126932996),(39,1099008062792712236),(40,64986662688294741757550620),(41,8744752096420092616800),(43,3578997139462407987212),(45,116561118920801),(46,70125113921492577663877265),(48,7121285484546707783721),(50,9003074075693310869606),(51,130306959982688),(52,604186074133519549070606401638),(53,1153041915560050814),(54,14462819340081177108496),(55,83566910677021),(56,42540367076656659825509152104693678176),(57,79724055724060),(58,112709673787420),(59,5071186766042373555209215855976492),(60,40546241062385794983095556888213594156),(61,896256462584881177),(62,112709404557340),(63,918813498284212253),(64,918813498284212269),(65,315811282946671445613197789314009859751940),(67,116560312934465),(68,552186244405373866074436485216),(69,12013019161),(71,9445638276685834993760),(74,12147540012),(75,73750525987951456603668504),(76,9002979498998402621468),(77,5192915886892151724601359430058012),(78,77378373754335459048562716),(79,29140078370845),(80,3837251568588969656337),(81,66498779292607692693209185),(82,92362533871645),(83,40545267427489703024033666703724642329),(84,8781713156155114659981),(85,619036518643411237370250592352),(86,606655606429078518195509256294),(87,2007253),(88,46732801245203),(89,1067474621144481888),(90,66498779292583502161911836),(92,436895896656183325),(93,74357018553099709329178777),(94,9003074077893273108524),(95,4685909876325231206428),(96,114912388030561),(97,15638012073),(98,7382818857),(99,9076843043635946578022),(100,9445858983856384753760),(101,14295834821),(102,5071067922891538746515989394915356),(103,13758963909),(105,436895895783710745),(106,2007221),(108,12148088997),(109,17614096571487242375376374920693096452),(110,9445777904217940434988),(111,1908905),(112,1153058956312035430),(113,1941548),(114,127558516908076),(118,9002911934007063920737),(120,1925347),(121,77379370009135778993520736),(124,7859213797590526058592),(125,1859747),(126,84122639949852),(127,99516675203221),(128,4949492317184880419317333648744492),(129,99515802738716),(130,117108861214748),(132,66497856775236381344890908),(133,869297541882413084),(134,1076488965278654567),(135,846776247694598277),(136,129757942939812),(138,1099008066618687652),(140,117110136283164),(142,12080840745),(143,22838416463389778345079114188217411891248295682076),(145,1099008067021586596),(146,391830761713639443),(147,1099008067021586628),(148,106115556130860),(151,47833118294047),(152,10256777042040805589010),(153,14295801989),(154,9076770979995400216723),(157,7121289991446145785952),(158,15637979301),(160,3173110225795495018520),(162,2109529069008961982502910709432344),(163,41543344633100681095156468754028077101),(165,9445602263282448728108),(167,14295867589),(168,13490495621),(169,58337570671392235211563036),(170,58337570639867037819969564),(171,7010605020657159749660),(172,414379000178581529),(173,14610285209576854913028),(174,1908937),(175,4362584117),(176,16443580581),(177,905293350935420953),(178,604169449632405216066777112604),(179,7121258420614994436121),(180,1967616586453097127411857257381917),(181,87421577486364),(182,102815008776220),(183,70126036420842893163659396),(184,102814740275228),(185,120406926319644),(186,120409073868828),(187,2109625639817522572336523689295896),(188,66195809913892944357875757),(189,12148056227),(190,12148056197),(191,12483092521),(192,864795044786577437),(193,11342749829),(194,11342749859),(195,16040394855),(196,1153050708565344300),(197,1099005867595432100),(198,1941739),(199,968391031161602144),(200,7416383844085530689580),(201,1130533262332338340),(202,88521089064988),(203,16577273900),(205,8634094159872918847532),(206,12483625063),(207,963853891664617496),(208,869298644079411303),(209,127556503502892),(210,77379370009135229238321248),(211,6936696432327499284508),(212,134155586871497),(213,8117414157133414563868),(214,66499000622006432550715420),(215,8117414153834476961820),(216,12482781247),(217,12953493544),(219,633899053149418373406682259500),(220,11342749842),(221,1058449278337572908),(222,69825498677279),(223,2170366398229054377863614130438148),(227,1941722),(228,73752334156244027619713052),(229,8707849607119121973380),(230,1062978718971535529),(231,122610244370528),(232,127557107228716),(233,9224362949183414722711),(234,102816485113900),(235,77380033961302096868261985),(236,756661367951695897),(237,120960709206217),(238,128657491927237),(241,972894631594500229),(242,9445840982102460817534),(243,240187571588512832936017731613),(244,140753461944521),(245,69825498177561),(246,1107991619661774906),(247,1062966623537930388),(250,98960409075741),(251,869264004160749608),(253,846766900503478316),(254,972894631460675782),(256,106114550341660),(257,129757942816931),(258,40712313422316068147184643018956202086),(259,574472490359544984646129696932),(260,88521357598748),(261,106113677910044),(262,134156191072420),(263,633883637795520630313465528488),(264,73753182904654543158083784),(265,972894630990749865),(266,117111478624300),(267,106113677860892),(268,9445795942807652130918),(269,13154721836),(270,88520417607708),(271,106113677393948),(272,7674714813513627435144),(273,1099008064605159587),(274,106113677860960),(275,2007092),(276,140751448383532),(279,129755862343813),(281,972888033719361672),(282,653663775507530689626870317060),(283,1130524467044769940),(284,134156257624166),(285,102263105052713),(286,7416352310089361440864),(287,900823290909343788),(290,11476992167),(293,1098998169000501292),(295,463917493883576345),(297,801734203301724323),(299,1908838),(300,118210990227558),(302,990910679573143700),(303,968384432078864486),(306,436896448559423513),(309,127556839186611),(310,1099008062793212006),(311,1859686),(312,14647097633482616487981),(313,1099008062793220198),(314,1071974920156921958),(315,918840436520370278),(316,127558181560484),(317,124259109773476),(318,11074297900),(319,129757540425929),(320,134156191072452),(321,959377232891158631),(322,11342749740),(323,99517145047084),(324,1099002567382605957),(326,990909030104375449),(327,1058463023575244844),(328,11074052140),(329,8117526769665093959828),(330,6641584561993418833965),(331,134156190654633),(332,8338770590665645785251),(333,140753260642406),(334,1044959372995371172),(337,1017930627264356516),(338,120410819076192),(339,66497856896837420582068252),(341,9445831974905823641805),(346,64381978286910167425818649),(347,117111478624419),(349,134153573269606),(350,619041354936859380714661240935),(351,95668720124007),(353,9002961470857877291154),(354,9224480056517621932195),(357,8744810652012683796628),(358,591806674035692040015498543148),(360,8043627186336738410540),(362,1044952225296973868),(365,1153051260469248096),(366,1062957275541192748),(367,12148056108),(369,846776247694557228),(370,117111478722604),(371,963869284827406388),(372,990912329042010313),(373,16577650814),(374,96218744381484),(375,102816082649132),(376,8560081979954259320968),(377,102815814148140),(378,1126035160867184803),(379,129205167022124),(380,959377232488038444),(381,75566645439072129009442860),(382,1058450378654703779),(383,118211795820692),(384,1153049061714428000),(387,103366241050772),(389,134156190556324),(390,1153051260939149481),(392,8707822575626961051692),(393,1044952225028677795),(394,574469165407681138598492291168),(395,14295834720),(397,972894631594926176),(398,13758963876),(399,15234908292),(400,8080543201827068682268),(403,574457377200226675850953826326),(406,9445701342474787602528),(407,1769965236796170274),(409,8707709976289287110700),(410,8707655929794820931628),(411,8707709976289286914092),(412,8707709972990349377580),(413,8707709976288884260908),(420,105009199357977),(422,9224227824150619775004),(427,71939794175218854493814921),(431,527419887390486224286303903788),(445,56826413392393993112879148),(447,77378668843675153561550892),(448,106114751733918),(449,11879653534),(451,106114751733804),(453,11879653420),(461,8191327260608715497568),(470,14228652184),(487,9445723868168969199712),(490,611600717014592298873141379168),(494,468430990793400343),(495,4320616289862627261435764898365465),(505,12886376473),(515,905332388095271008),(516,7449518127),(517,14361501719),(528,12080635969),(537,102258675392541),(544,14228324417),(548,106115557187612),(549,8707705475438841454636),(550,35738154688537),(551,4362510372),(552,106115557138476),(553,106115557138460),(554,106115556016156),(555,9445804952206466400352),(559,5071147160726861759037940306215008),(565,4685941425712683933737),(568,9445795942808189149329),(571,8191322758109136601190),(574,171519594190328402101925363156717838516242),(575,1053954471447281760),(577,106115691405438),(578,106115691307134),(583,58337718294871773251051524),(588,619028357250304586020564369436),(589,8559861263434839998489),(590,70125778116882415158607968),(598,73751374894025347125379100),(602,56826413324828452689379356),(611,106115557187628),(617,9445795942806511034464),(629,463924643527991334),(635,118210990497894),(637,13423403111),(638,14362927207),(640,12953460780),(642,46730922057736),(648,8117414157133011845148),(657,1071967225186164832),(663,106115691053182),(674,9002997513396912554080),(679,15906480172),(685,9224353924940186279980),(687,116561655931021),(693,633883637795520634160346300444),(694,7969961829224554684475),(699,14027432032),(701,14027399264),(704,14026940512),(705,941364485729419361),(706,16040050729),(719,19042832368891128747065360),(731,633897541549340921010334974048),(733,5071209058031168064328497510055964),(734,1126002722118926364),(736,292763116125921309),(746,869298637636018217),(751,7121285478499394256924),(756,56825490987628066149335068),(761,119311441764448),(764,119311441666144),(765,119311441272928),(767,119311307448416),(768,119311307055200),(770,119310501748832),(772,122609975935072),(773,11275190375),(774,977398780306587745),(775,977397680794959969),(779,1053963823470084124),(781,7423673907866782897467568540762137),(782,270245117116358661),(783,954878033189175392),(789,9445804940662265593952),(792,105565599014957),(793,102258943959085),(806,8781555508725532311654),(812,995415378645057633),(813,121510262743069),(814,995415378107310109),(815,995415378645057565),(816,17248010336),(822,31435871776156540220022801),(826,1153050711652548704),(827,121509792972828),(830,122610245099616),(832,122610244640864),(835,122606217838688),(836,122610245099646),(842,1004420375252033633),(844,141300130111585),(847,609131789255712062669834403893),(854,71333117363368374190268460),(856,1062960025931423840),(861,954832944353353757),(864,9445732885817342951520),(866,9445732885817342558304),(867,9445732885816805687392),(876,12913288357932669026327),(910,131403116462125),(914,9076870068534930620518),(915,9076870068534930358374),(916,1071984267951915110),(918,4161183766),(923,56826413396897592673140780),(926,463910896545333273),(934,15638012006),(935,15637749862),(943,7969961822626210275480),(945,12953264168),(962,106114751643692),(966,128654337433645),(975,16040943718),(978,7121298999746523037792),(979,16040452198),(980,16040452222),(982,1076488965479981159),(1028,16576921702),(1030,16577650790),(1031,38387232159450402956763158),(1042,4362559526),(1045,572004985391693849),(1049,986391685037711405),(1052,436900844458508317),(1058,1153052361390276734),(1062,17248559230),(1063,141300197212256),(1064,17248559200),(1065,990909029500002437),(1068,216056316706820),(1070,218255339962372),(1073,217706389553168),(1075,224853215133712),(1079,3350793),(1080,5071181815188910778404036010000429),(1081,16040050790),(1093,15906586668),(1110,1103486374928408730),(1113,105557210341421),(1114,1103509465343508582),(1126,9002997515050206527516),(1127,98960409075757),(1130,12953460894),(1132,217710416576588),(1133,9002997515050206527584),(1142,7047498501657552240766),(1144,4686026990258655297556),(1146,9003002018100078125084),(1147,128657692295196),(1153,12550824068),(1158,986391133604241540),(1181,53332622581777),(1184,963862687757639720),(1190,74357498213472274188902502),(1191,3800358068347996520473),(1201,16845996158),(1207,382838407476650009),(1210,13422633001),(1214,109962437927015),(1237,3911115109376611991556),(1240,4026966036),(1241,1697253593662491852804),(1250,32439150157844),(1254,56629009989673),(1255,11476983911),(1257,270245118056177705),(1259,70125409069397757016703121),(1261,14362337377),(1262,122608030015634),(1282,32988905807891),(1287,963880282695598183),(1290,436895897662758932),(1294,47834460618772),(1295,9003002020299303198868),(1297,106115691405456),(1298,4161183782),(1299,3557064724),(1303,7969961829224621981798),(1309,9445804952206936621100),(1311,98960140623917),(1313,9002853380617724395564),(1314,16845856894),(1315,12953493528),(1317,257513592727958694324634550276),(1330,71333560175304735185993772),(1334,19647000130797662296588317),(1354,32439150157865),(1358,119859250946199),(1359,128655344099495),(1377,50583374045252),(1380,3579051196402905620505),(1384,436884902009765917),(1389,292766964148150304),(1394,47832916967449),(1396,240180014621494573192085487634),(1400,1697253590914048327684),(1405,968384432145981542),(1406,99516675170332),(1409,3837359656632314044433),(1411,3557081110),(1413,4787228078621724427730910991917100),(1421,12819161138),(1423,213857293451268),(1426,134701919838310),(1433,47834460635158),(1436,4026966052),(1437,32988905971753),(1439,8560284664479895593158),(1441,468396903785332753),(1442,131404458352762),(1443,995412078834753689),(1450,46733271146525),(1454,9445602263833278414911),(1455,131235548323975538350651211780),(1458,56629010014249),(1460,436884902143959069),(1465,990902431893364832),(1469,414377898519330841),(1471,32988905938979),(1476,8744815141316982169778),(1481,382838957232504857),(1485,436899197338689565),(1487,47832111562777),(1489,121510329843740),(1490,8781695138458540515430),(1491,468403501056417817),(1496,8191327264458147430550),(1500,97318054715495),(1501,1108014716520022118),(1506,3959808041),(1510,73752592536779440232890396),(1511,88520954478620),(1529,436871705521192977),(1539,1837526928593756245),(1541,74356907868128918665101458),(1544,47833453600787),(1545,436895898602283033),(1546,463906498767298596),(1551,238715522013962260),(1552,436896998315237401),(1553,103915995889692),(1554,436878302859436054),(1556,53332421550100),(1561,468400752545832995),(1572,3837197511650619736072),(1582,56629211389993),(1585,75564985015906321535549584),(1587,328785315336847385),(1600,215512802385936),(1602,633895425929192633554361434208),(1611,2287621467663019147268),(1615,38386973706849695631048708),(1616,3837386685926659637270),(1618,9445602263832203878449),(1625,46733808017427),(1627,81919455436868),(1628,217707530641424),(1629,9003002018100078084192),(1638,31132533304916735999418393),(1644,1022435876964696212),(1647,75564985015906321535721626),(1650,1058448727910678691),(1658,4990007617582793082266799927664660),(1663,12483289211),(1670,257522661147534504764931063812),(1673,53330676514847),(1679,4685972947612547407904),(1681,572010485164728400),(1682,495452590436966473),(1685,3578997142212260896793),(1694,51682885673030),(1696,122609573044256),(1722,47833453936665),(1724,463918595274227737),(1728,1512808670923533189124),(1746,9445804952204789031008),(1748,1787962040972025885),(1754,436895897126084637),(1767,16845996219),(1768,116556755902524),(1771,954846687443263509),(1773,106114550341728),(1775,328791912003870725),(1789,128657693253660),(1795,3837359656632179630088),(1797,436900845800628241),(1804,463918595274252313),(1809,32040113307019470459617296),(1810,292768063659679769),(1815,77379222417164391754752096),(1821,75564985015906321535680656),(1823,56628405936150),(1824,572013783833624617),(1828,1787958191875989522),(1837,99516071190556),(1838,8670839012738215592111),(1845,7969898771131109802080),(1850,1153052362061488304),(1853,7121289991997915218074),(1860,75564985015906321267056784),(1868,29139809804293),(1879,56629009915926),(1882,69823350931509),(1884,117112149655684),(1892,463922444504809545),(1893,29140078272532),(1895,756640475553046560),(1896,128657692196892),(1901,121510733455388),(1902,382835108740366361),(1906,9003002018649834406021),(1917,1004359347591594057),(1929,905319193217540233),(1931,1153052362330144913),(1935,572010483352567833),(1942,9076843043631986950203),(1946,117110136389781),(1953,46732801245209),(1958,436884901003075613),(1963,14499618276828831719456),(1969,292768063659778077),(1972,29015916919841163728584713),(1974,436896998315434013),(1980,1062977069368344687),(1991,292758717542432797),(1997,117108257234972),(2020,46733271146521),(2026,46733271146515),(2027,103916399665180),(2043,47832917041177),(2051,3800308529850533150724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481049 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc74484b301b9 0x89a06ec285098e 0x45e213845500de 0xd7454f80dd001d) (w 0xbc5d2825915f6 0xb7419d83330abe 0x9bc3a78285070e 0xcca06ec53d003a)) (q (w 0x9644a682450a02 0x50e137874d09ee 0x24b44a38ac912fd 0x742dd8143130a) (w 0xcea0ccc0dd0fc6 0x68e0d181b58abe 0xf144c280ef1259 0x95c28081a3049a))) (q (q (w 0x7061ce801d022e 0x74e34581d30bd5 0x50c30781c10051 0x1f8c06e81990053) (w 0x7408081170fd2 0x375c50a89848333 0x22d428c81908383 0x157c0e085bb153e)) (q (w 0xb7419d8333097e 0x743a78285070e 0x102c61241df8a7a 0x9140b08726844f) (w 0x65419d82cd066e 0x82c3c286950c6a 0x250411385bb000a 0x6640cf82e703be)))) (q (q (q (w 0x4043f187e9022e 0x1600e853d04de 0x14e400287e500f1 0x198c67f882e800b) (w 0x3443c980798c6a 0x60c0078ba51206 0x1d3c139826d0422 0x166c4008539003a)) (q (w 0x6ba068c80d04de 0x12fc2af80330382 0x9bc06880688067 0x2c1a068c01d0a72) (w 0x96423b829f0242 0x74137874f0422 0x344316895b00d2 0x7429c826f0b36))) (q (q (w 0x47c0ba8cde80d3 0x40621d806e81a3 0x256c080844901a1 0x10cc037411f803a) (w 0x3c0b980788243 0x2e941178afb0f26 0x1e63a7859b04de 0x1e4307856d12d5)) (q (w 0x166c08f895b0242 0x276c03487e50fd6 0xf12034c01d000a 0x3bc03cc39d04b6) (w 0x47e4c2892d128e 0x74002806912b6 0x109c0378454800b 0x16071800480d3))))) (q (q (q (q (w 0x240c15d82890065 0x208c06881750fd6 0x934063801d04de 0x2e4c06983c5084e) (w 0x2614496839d01de 0x95c4ad811f0582 0x9bc00289db101a 0x1cc0254005803a)) (q (w 0xa141c3804f0676 0x1432d83f508aa 0x3740144033803a 0x189c312880d017a) (w 0xcc002865b08aa 0x5644c34029803a 0xa40cf82e7130a 0xa60028637003a))) (q (q (w 0xce1178afb001d 0x84409c84811159 0x74137860f1762 0xcc056803a817b) (w 0x203412b80bd09ee 0x7432d844913b6 0x189432d85390642 0x1431486230c4e)) (q (w 0x31a019c01d0052 0x256c01dc11f0e9e 0xa44ed880d0066 0x2ec2014c01d04de) (w 0xc84240860f0272 0x95c4b588ad028e 0x12fc07189c50576 0x16d44c3824d084e)))) (q (q (q (w 0x3bc0ac8b7b1f92 0xa44ad8985125a 0x189431386230c52 0x7400286370cb6) (w 0x93405c8984800b 0x140410881a30b76 0x14e400e826f04ae 0x131c41180dd0286)) (q (w 0x3cb2014c95b101a 0x2554406826f04ae 0x3c4c11980908067 0x9645178361026e) (w 0x17f43a68ba509ee 0x95c06340ad84de 0x9a05ec80d04de 0x93402583c501ae))) (q (q (w 0x95c28081a30422 0x9e263801d04de 0x18a42de810b0bd1 0x131c0148b470cb6) (w 0x1400e80bd1046 0x10ec6da402993b6 0x4443f588708097 0x14e400e826f0422)) (q (w 0x157c12b88230a7a 0x96c51380d7034e 0x11240ba83ef128e 0x256c4c2804b042e) (w 0x31e2cd80ad003a 0x26144b5804b017d 0x31c068c01d0066 0x38c002802913b6)))))) (q (q (q (q (q (w 0x62c016800e8053 0x2892063c823058a 0x318c22d80931b02 0x6f406387eb115a) (w 0x6ac0d386370abe 0x289c05880d701ee 0x5d41f7894704b6 0x12c10b84490642)) (q (w 0x344411898512b6 0x203412b801d04de 0xa44ed859b015a 0x13c0324005800a) (w 0x33c17b853e8053 0xa141c382dd0666 0xa43f2855b04be 0x6d416e40ad898e))) (q (q (w 0x31e00e8285070e 0x1d145f98505007d 0x25fc4a380ef008e 0x31c4c2892d12b6) (w 0x7400284c7015a 0x33c3b9853e807f 0xa141c382dd0666 0x2e9401481170286)) (q (w 0x2034002826f0e9a 0x13c08b80c68053 0x3a640778c9e808f 0x2614496896b128e) (w 0xfc01480470066 0xa6002888b003a 0x289c00780d70969 0x68c03e824d04fa)))) (q (q (q (w 0x95c280802703a2 0x85c1ce84c7003a 0xcbc042806c804f 0x19045cd825103ce) (w 0x256c4a380270172 0x131c05680c7130a 0xa4002801d07f2 0x1444589db017a)) (q (w 0x1a7c02b8c80804f 0x32cc307897f10b2 0x1f943f484bf028e 0xc641398111003e) (w 0x93412a8267061e 0x11245138c290e9e 0x12c0778fc9023e 0x9c4c2892d12b6))) (q (q (w 0xca00fc01d101a 0x74137801f0076 0x81200fc80d004e 0x1d3412f8065076a) (w 0x38ec03a853e8053 0xa5412082431776 0x4443f587e5005a 0x74137855f024e)) (q (w 0xe4624402d8892 0x2c0c0488d810442 0x25343e684ed0f4e 0x5b40de827911aa) (w 0x69c31b86590aaa 0x74137802d0a22 0x25fc4a38449042e 0xa44bf874504ae))))) (q (q (q (q (w 0x289c05880d701ee 0xfbc4a3825b13a6 0x256c025839d0892 0x9c002801d130a) (w 0x9c068801f101a 0x9e25f8110803f 0x276c00281c7003d 0x3541f48064800b)) (q (w 0x12fc03d8946803f 0x8e409380d9129a 0x25fc06a826f04ae 0x14523880d003e) (w 0x208c1d78800803f 0x71c796859b12d6 0x203406a826f04ae 0x276c002801f0053))) (q (q (w 0x7e00e805a800b 0x14016c01d0759 0xd41e580508067 0x48c31886bb01fe) (w 0x3940148203024e 0x276c4bb8dd104ae 0x9bc00f80d50066 0x325a002c01d000a)) (q (w 0x2fcc128801b08f2 0x3bc0f58e99144e 0x2c6c070401b873a 0xe5473a896304ea) (w 0xe743a78873109a 0xb040fb402992b6 0x13e443987248067 0x2024137803309fe)))) (q (q (q (w 0xa600280290e9e 0x213407185010f95 0x9da019c87304ae 0x213432681e90732) (w 0x33c088403b90e6 0xcc54a81ec807f 0x14404895b128e 0x35407640298052)) (q (w 0xa601480050076 0xfb4016401f803e 0x7a019c01f0052 0xc1c4764047812a) (w 0x20944b58fd702ae 0x1c9a027c29f048a 0x2024137887304ae 0x141d68e5b009e))) (q (q (w 0xa44bb801f003a 0x3d344bb40058066 0xcc0148047128e 0x7e3588005800a) (w 0x17e44c383491259 0x2144015857b190a 0x256c1f7874f0f4a 0x1410f8449003e)) (q (w 0x24b4415896a803f 0xac64285f9130e 0x1d3c428857b0d62 0xfbc00f895b073a) (w 0x8c6e8401f800a 0xce4ad89770053 0xec00fc01d003e 0x11c11e802c808f))))))) (q (q (q (q (q (q (w 0x8fa00fc005003e 0x1024578402d8892 0x288c39688310126 0x99c12a87a508b6) (w 0x112410f8a2711e2 0x2614496804781de 0x7c016801d12b6 0x2562016c3ef000a)) (q (w 0x11cc24d8f2d101a 0x13e137892312aa 0x25ac4b78455047d 0x740278985125a) (w 0xfbc016801f0e9e 0x1c2016c01d0066 0x202413788730cc2 0x19841558962809f))) (q (q (w 0x13c3f2826f10e6 0x1d3c00f802d009f 0x38c3e9401f800a 0xb6428857b0a02) (w 0x3f400782f305a1 0x115408481ad0a22 0x1401640518216 0xa6c30b40658e9a)) (q (w 0x21445b9857b093a 0x2c18a406d8e9a 0x7408f407184be 0x1b44ad8065003e) (w 0x19600e8033000a 0x38c25e8b450f95 0x1b612b88510a02 0xa846198ca507c1)))) (q (q (q (w 0xf543944075874e 0x1ee12b826f0e4a 0x20542c08a2312d5 0x1b410c87d3041e) (w 0x95c428850101c6 0x1422a821f000a 0x2eec47b406d803e 0x2034044829f0d8a)) (q (w 0x87c4c381310bf6 0x1f64288257125a 0x23dc22d856b0355 0x1ec3c9879f1062) (w 0x87c03e85d309f2 0x71c269407b90a2 0x15ac0ba84af1446 0x13042d686370356))) (q (q (w 0x1f5c408881311b2 0x216442e888900f6 0x87c12b885100ea 0x2c41ce894712fe) (w 0x35c07b894704b6 0x3b7451f896b144e 0x1d1412d85d513a6 0x26144bf8947073a)) (q (w 0x74002895b00da 0x740198065003e 0x95c01d804e803f 0xee12b804e8067) (w 0xce00f80050065 0x19841e7806708ad 0x25dc00a892d10e6 0x2f3c01d801d130a))))) (q (q (q (q (w 0x26144bb8015125a 0x74002801f0066 0xb421d8fc8803f 0x26143a783ef125a) (w 0x131c5854033803a 0x8fc592855f09ce 0xc04071821b0312 0x741378851036e)) (q (w 0xcc1c382850e9e 0xce00e802912ee 0x3d4019843b0785 0x7c0028985073a) (w 0x25da019c01d12b6 0x1d3400e8029005a 0x1963a680708077 0xee4a3809f0075))) (q (q (w 0x1404033c0e30345 0xf14126801d04ae 0xe7401d85d5183e 0x26144bb894701ea) (w 0x7400280290066 0x11fa00fc95b003e 0x13c2bd81e90536 0xce43982570cc2)) (q (w 0x374200fc005003e 0xfa44bb8015012e 0x261406a80d90582 0x84200ac01f003a) (w 0x19dc015808108e2 0x7413781ab034e 0xa9a01dc851043e 0x32dc4c3404f8206)))) (q (q (q (w 0x2614135806507ae 0x62c25f8453003a 0x1b606a825704de 0x81c2af83cd0a21) (w 0x8e40c5802b00da 0x87c06a801d04de 0x242036c25708a6 0x5ac09d81c70432)) (q (w 0x3c01d817102e6 0x1b40bd817d15fa 0x114c06a825710a2 0x28744c3403b812a) (w 0x19600e898500ca 0x25d40b780111495 0x62c25f806512fe 0x2614074894701aa))) (q (q (w 0x9bc072892d003a 0x1114419406584ae 0xa6c29f816312d6 0x39406a81a90af6) (w 0x1b6428825704de 0x1b44bf89750041 0x1940bd817d001e 0x251c137825701ca)) (q (w 0x744c2803b01d2 0x2a2010c3eb125a 0x23dc040879f0b02 0x13c0d381c70cee) (w 0x43c00781711066 0x396c5e783af060e 0x95c07286bb0c66 0x25dc1d68dd1084e)))))) (q (q (q (q (q (w 0x7413780150042 0xb8a00ac01f000a 0xca00ec3b30206 0x442002c005002a) (w 0x2cca00ac1510522 0x37444bb401f8db2 0x173c0c18eb88043 0xadc06580af0526)) (q (w 0x3b6c0e381cc8067 0xadc08280331bf6 0xee078853e8067 0x1449b802512a9) (w 0x41403c824a80cb 0x6417f8edb01ae 0xe741548b9f130e 0x13fc496895b128e))) (q (q (w 0x1401980cb015e 0x2bc2cc82c28033 0x3c40e3827e8067 0xcc2e78edb1bf6) (w 0x2bc065811908a6 0x153c01f40198032 0x261201fc2850186 0x3a2400740198032)) (q (w 0xafc170805d00b2 0xfc39b837b1b9e 0x140618387050a 0x1b6224810b07ea) (w 0xe4c02e878d0845 0x3ec14c83b50932 0x208c29e80c30892 0x1e3473d405d82ea)))) (q (q (q (w 0xe0402c82e1057e 0x112402e8179001e 0x5d4190853d0186 0x16619081b9000a) (w 0x36c437804d0a09 0x13631f8c071356 0x4440c587eb1711 0x123c02685b5097e)) (q (w 0x289c614825504ce 0xe74077844907f2 0x136002875d01e2 0x256c026831d0a7d) (w 0x30c16084ff125a 0x3d0c4ad404d80b2 0x136026824d125a 0x1402681d91259))) (q (q (w 0xd5a026c06d0032 0x273c181819106ba 0x30c10d80e30666 0x16629e8005050a) (w 0x644048852103a5 0xbb403989870c6e 0x72c50e85b5139e 0x12fc0c983330676)) (q (w 0xa1410d80e3032e 0x115402c80050016 0x64202cc0ef070e 0x4443b989cf06ae) (w 0x164445853f0666 0xa1401f892d12b6 0x1422a80c3070e 0x140268019033a))))) (q (q (q (q (w 0x256c4b7896a80b3 0x13400c8059125a 0x80c00a800e809b 0x3a00ac0e302ba) (w 0x3543fe80fb0082 0x7400a4041803a 0x14496816708a6 0x291425c809a80b3)) (q (w 0x1760a9884d0906 0x6600c80590099 0x3e6c0f782810595 0x57405780cb0c06) (w 0x213202cc985009b 0x1f343e585691a3e 0x1e4c071850102ba 0x10240e1814500db))) (q (q (w 0x1cec1548b651c7e 0xfbc4ad89470c16 0x1400c813f092e 0x213401b805c80e3) (w 0xfbc00c40378892 0x1e547ab8c8080eb 0x273401b882d0b3e 0x10bc1b4837112d6)) (q (w 0xaa459d8793059e 0x251c305873b04b6 0x256c09f839d00ea 0x1400c805900e2) (w 0x48c01a812680b3 0x3a243fe87eb076a 0x1743d487b50732 0x112401b8153148a)))) (q (q (q (w 0x641f5805880bb 0xb60ae802c8033 0xd8c7e484270f49 0x63436381cf0f5a) (w 0x148c4c2802b038e 0xc5c2bd88510d62 0x166496821f000a 0xb44c2825b0089)) (q (w 0x256c02c8947062e 0x1a040e340458032 0x1f4401588d50d8e 0x57406287930f92) (w 0x1410f857b10a2 0x93c01640598366 0x1640224071800a 0x1661f780458032))) (q (q (w 0x57401581870f91 0x1145b9857b10a2 0x6602c80050032 0xa1467a87ef0545) (w 0x39c0f9806f0876 0x18dc2fa8595125a 0x11600c895b03b6 0x289c74c8bf316bd)) (q (w 0x251c3058e3f0812 0x9944c24059800a 0x174c02c804500eb 0x64496895b01ce) (w 0x1d42fa8212808b 0x9ea03ac5d30032 0x41c007831f02f6 0x273203cc2ff0236)))))))) (q (q (q (q (q (q (q (w 0x7cc305824f00da 0x644a38c130fbe 0x1d403c8005130a 0x852022c92d008a) (w 0x6407389b10876 0x3db44c2406d92b6 0x256c00c806d00eb 0x261c4ad80e700b2)) (q (w 0x1b60228019125a 0x107420f871d03ad 0xebc2228a450906 0xb940ae884d0626) (w 0x1ee1f4806c80f3 0x1e44b583a5173d 0x30844c289db0552 0x144a389870032))) (q (q (w 0x114036892d00f6 0xc60ae8030808b 0x35c06589b10876 0x1b62fe801905fe) (w 0x9841288d0d0b5d 0x251c39d82a90172 0x261432080f507de 0x256c27f801900da)) (q (w 0x1b602283eb000a 0xc630180cb0061 0x3ae406b8c1f0495 0xa34429825d05d2) (w 0x1e630180cb015e 0x1ee691856903f9 0x251c4ad8b3b0061 0x11f203ec0050506)))) (q (q (q (w 0x70c096807d0862 0xaa471f8b650812 0xa0c4a3873b0c16 0x18dc03d800512b6) (w 0xa0c301894700f2 0x13f40228019092e 0x144ad806d130e 0x261c00c895b00ea)) (q (w 0x11602283eb00da 0x1b66ed84b914c9 0x2cfc1cd86230cbd 0x645b9857b02ba) (w 0xc5a03ac0450c0a 0x4040164079808a 0xfa44ad8019008a 0xac0d281c68033))) (q (q (w 0x17e471788d50fa6 0xb60ae88510af6 0x261400c8071128d 0x66496804500f2) (w 0x11403a802d09f9 0x6603c80050032 0x1cc4e7806305c1 0xa1419d81330666)) (q (w 0x6422a80e30436 0x3392016c005072a 0x5d4007853f030a 0x107420f89cf02e2) (w 0x240c11b848f029e 0x2d406b80eb0146 0x20a022c0050032 0xc3c02b900708f2))))) (q (q (q (q (w 0x93413382550632 0x15e0028a270786 0x208417e834d0069 0x123c768830b0502) (w 0x25ac02b80eb008a 0xe54057897f017e 0x641ce80df005a 0x2fc4b54045800a)) (q (w 0xb449680450892 0x1da022c95b01be 0xc7c6ef896b091e 0x7cc21384310fea) (w 0x1bc0918133073a 0x86c142897f125a 0x2bc00c810101c6 0x256c06f8045000a))) (q (q (w 0x37c033404587de 0x2612031c387050a 0x24ec4a74045808a 0x38fc1548af1105a) (w 0x2e9c74c879916ca 0x25fc496860b128e 0x1400c897d12b6 0x24b4695894680cf)) (q (w 0x19e022806680df 0x276c4a380990001 0x25f409f8497015e 0x256c4c280050032) (w 0x3a038c067008a 0x218c1888e49016e 0x10ec705883901c6 0x78c4b5882d08f6)))) (q (q (q (w 0x945b282a90282 0xc2ca85f70f32 0x26144ed860b128e 0x4fc00c895b12fe) (w 0x1140338071000a 0x1160578bcc8007 0x18a033c01912fd 0x6c4a340638032)) (q (w 0x168c0348063125a 0xe5407780568037 0x25fc496839d01be 0x644ad801b023e) (w 0x14200dc0030b46 0x125c10b80010c6e 0x14012896b027e 0x1445cd816880a3))) (q (q (w 0x945b2879908f6 0xfbc4be860b128e 0x6c002895b0032 0x11ec71140518006) (w 0xaa45b280011686 0x251c3cc879504b6 0x125c02583ef0c16 0x256c4bf8739027e)) (q (w 0xc02880050032 0xb403140018036 0x11541fa80df0007 0x1ea400689d68037) (w 0xb543e581230b06 0x2bc06f82850452 0x2134280806f01c6 0x19c00d898512b6)))))) (q (q (q (q (q (w 0x2112006c0190002 0x8043d487cf1a82 0x38c28084bd03c2 0x251a016c455109a) (w 0x2d54564842700c6 0x6c4bf895b125a 0x3600685a30032 0x10c70384bf0145)) (q (w 0x2174185815b1da2 0x934133825501ae 0x10bc59c89b1140a 0x6439c815512d6) (w 0x144c280af125a 0x251c12d873c8087 0x25fc000892d0086 0x144ad8019001a))) (q (q (w 0x28fc0aa896a8087 0x24b40778b9300b2 0x44ad839d0086 0x4044ad4043801a) (w 0x251a006c00d0086 0x192021c96b152a 0xb601683ef0906 0x24dc0328585006d)) (q (w 0x251a016c02d07de 0x140425e845b139a 0xe7410b884d07de 0x172025c00508aa) (w 0x10c01b81530f72 0xb6016804b07de 0x36a40a0866d1971 0x1844b58431139a)))) (q (q (q (w 0x25fc4a3839d0552 0x4fc00c83ef12fa 0x4006895b005a 0x2cec4a34037800a) (w 0xfbc05280368097 0x34000802d12b6 0xfbc22a80028003 0x61414e400381be)) (q (w 0x11433e80fb001b 0x16545d18ee50d8a 0x251a016c0af0be6 0x2c03f40038006) (w 0x273c1b082bf066a 0x1604289803905c2 0x1f2c18084bf0ad2 0x37c10d8229050a))) (q (q (w 0x1428080e310a2 0x2e0338739128e 0xe00280030002 0x25aa005c00b0009) (w 0x261407789c5008e 0x214406f802d125a 0x44ad8947043e 0xc4ad81010006)) (q (w 0x2b92001c763130e 0x1ce4277839d101e 0x256c496897f0256 0x1d8c00180050032) (w 0x2d72016c11d0007 0x140128b650252 0xde2808851044a 0xb3c22d843b0139))))) (q (q (q (q (w 0x96c1548b651676 0xb0402180050e76 0xb44ad803710a2 0x16da001c0010006) (w 0x160418687d10166 0xe5442780190a5e 0x19d4035853e805b 0x42ef83f4806f)) (q (w 0x1c48b861a8073 0x99c12a8987037e 0xc0459c8a05006e 0x37c1ca842f005a) (w 0x213c08e89470036 0xe41ce896b043e 0x25fc39c895b0006 0x14000892d0032))) (q (q (w 0x39c765800a800f 0x4496895b023a 0x3bec4224007800e 0xf84275845b0fb6) (w 0x1ce42778ca107ba 0x3c417d400b800a 0x15dc04889630a7e 0x1a1c0718a3b0b02)) (q (w 0x3143c98845039e 0x18ac2f3401b800a 0x261c30482eb0bf6 0xaa406287930016) (w 0xfbc4a3802d800a 0x213c00c84fb12fe 0xaa40054037800a 0x182c4a389870f26)))) (q (q (q (w 0xda005c00512fe 0x600080070006 0x452001c01f1a79 0xfac0004007836a) (w 0x38c2808006803f 0xb7c06a80190092 0x1e00084530082 0xcc1eb80350b9d)) (q (w 0x2e8c08c804f060e 0x3692019c3af01aa 0xbbc17b814b0f5a 0xb7c280833300da) (w 0x14000845101c6 0x7742e280aa806b 0x302c3f68223057a 0x3541eb81070be6))) (q (q (w 0x16540008445075e 0xde002801909f6 0x29a01cc1b30001 0x354496896b03e6) (w 0x1c0338043800a 0xb040d080250552 0x1e01c80050002 0x1c42880350475)) (q (w 0x2612003c0050072 0x93c63383af0392 0x354496896b0086 0x68400282a90002) (w 0xb040338001004a 0x71a01ac0050072 0x3c01b802b08be 0x373c1eb811b020e))))))) (q (q (q (q (q (q (w 0x43af80d5088a 0x17cc18d801909f6 0x1201bc0050b2a 0x3c5c74440438476) (w 0x14c29f813d1cba 0x32ec46d85cd001e 0xdc1e8817b02fa 0xc6c02184451b9e)) (q (w 0x26142f985950ebe 0x6427d8851049e 0x1e4c160800101aa 0x261c002892d018a) (w 0x1c01a892d1c32 0x7c00280670072 0x1fd424280c8800f 0x157c11181150606))) (q (q (w 0x6427d818f0cea 0x14426800101aa 0x38c28083330676 0x3043e7403588a2) (w 0x114407185010676 0xde000801905be 0xe9401b8bc51999 0x261c17581e512d6)) (q (w 0x386442680c50f26 0xe4496800500ce 0xb7c01a4037800e 0x63c1968985049e) (w 0x13ec0338e19130e 0xb0442780010032 0x1c01b892d000a 0xfcc000c01f0072)))) (q (q (q (w 0x160c04687ac800f 0x8540a7830b0f96 0x8a410d82850716 0x1406f80af01c6) (w 0x1e003892c8033 0x6200fc00112ed 0x3c7a00cc0010d32 0x22c06a83d7084e)) (q (w 0xdac01e403581b2 0xc4c21c897f15a2 0x7fc01a8f350232 0x7c1fb80df0032) (w 0x66000892d000e 0x290a01ac00107ed 0x35414380f91e6a 0xde00c8317000e))) (q (q (w 0xe606a81190959 0x22c07c84691c4a 0x1c06c8037125a 0x6600f8019062e) (w 0x5ec0be821d0199 0xe411b8fd70066 0xd2019c1190116 0x6600083ad0032)) (q (w 0x66a01bc3af0071 0xbe41478f3519b2 0xb7c06582a50bfe 0x10e2ff82128073) (w 0x122022c1770009 0x12600380479846 0x129456d8165128d 0x13e00380d5003e))))) (q (q (q (q (w 0x109c1eb80d907ed 0x22c00380d5009e 0x7c0ff8001003e 0x24b402480070232) (w 0x13e17280068093 0x129422d835f0069 0x1c02481f90032 0xa1c4a34035803e)) (q (w 0x109c1718f35056a 0x1c027897f006a 0x2da201ac01f0116 0x7c0248035002e) (w 0x18d200bc00509fe 0xbac34482f5121a 0x7742cb8a1f0c1a 0x1c06a80a30266))) (q (q (w 0xc9a027c019148a 0x19ec212812b0f1a 0x197435386110c52 0x2414027863704f2) (w 0x6042268a4510ce 0x7e406a801907ae 0x1c06c84390116 0x400f8b6908b6)) (q (w 0xd9c1b58373007a 0x10e40fc897f15a2 0x251c14b80df002e 0xd47a6800701aa) (w 0x5e496801f0092 0xd64b581b11fed 0x2e8c0198cbb130e 0x5c00380d50232)))) (q (q (q (w 0xf7c01a4033803e 0x13ec0c78987003e 0x5c01c897f0032 0x63c5078005000e) (w 0x64003803909f6 0x26ca01ac005002e 0xabc23381250026 0x5340a480a1055a)) (q (w 0x13bc0958d791aea 0x7c44bf89870e72 0x10c27d818f000a 0xcc00b80070032) (w 0x7c47678005003e 0x7c01980350872 0x110400f4007925a 0x4e09f8007800e))) (q (q (w 0x1b342b48f791a49 0xa1425f81230a16 0x38c06f838b0436 0x5e00284ef0e72) (w 0x233418f800d001d 0x16542fb81e3026a 0x13427d80af05d6 0x1872006c005000e)) (q (w 0x4c287823504ce 0xce1f680068033 0x37ec00b88f5130d 0x251c06f8285041a) (w 0x1c02680af12fe 0x1c026897e806b 0x2ba42778c108073 0x344c0068465130e)))))) (q (q (q (q (q (w 0x3ad40af844f1362 0x37c00380051f36 0x7c01a895b128e 0xd44ad88b30072) (w 0x17dc05d400d8002 0x53c01d8017130e 0x65c10d82850246 0x2bc4a3897f01be)) (q (w 0x401884fb01c6 0x2b4200bc005000e 0x7c21c895b0b82 0x112006c00d002e) (w 0x168c4ad802316fe 0x14009800d0e76 0x7e46898a6c802f 0x8c255836d0046))) (q (q (w 0x3400b81f912b6 0x5e023800d803e 0xda011c033128d 0x9460a896b049a) (w 0x8c0028017001a 0x5fa00bc01f001a 0x34018c11303aa 0x7e47c78007000a)) (q (w 0x8c000801712ee 0x77466c400d801a 0x1514300830b053a 0x37c003800d015e) (w 0x256c227801e802f 0x5e4a38017049a 0x5c160800107e1 0x7d406b89b0802f)))) (q (q (q (w 0x1c00b8f9b003e 0x8e011801792b6 0x140118031002d 0x7147b44017800e) (w 0x39041698f630952 0xdbc15484691d5e 0x1cec006846b002e 0x140098023003e)) (q (w 0x13ec016897e8027 0x3400983170cc2 0x3600280070046 0x3402d4013930a) (w 0x1ab417040178002 0x141428055005e 0x17c1784023800e 0x14e429e84e70f5a))) (q (q (w 0xbe0068005000e 0x139c19a853b0219 0xc600680050abe 0x14fc0dd84270041) (w 0x19840178031007e 0x3c30f82290f9a 0xe2c10d80170046 0x3407180df050a)) (q (w 0xa44ad40218002 0x256a011c00d003e 0x198400d845b16ca 0x5c0118947000a) (w 0xdfc16d40178042 0x6e003866101c6 0x15430281511cd5 0x182427e4021800e))))) (q (q (q (q (w 0x15ec30284070d82 0x8e00380050cc2 0x1b12010c021001d 0x17ec304867511ee) (w 0xbe0038bcf0cc2 0x12fc30881c70221 0x13bc001c0190006 0x2c7c434802f130e)) (q (w 0x9541388fd511fe 0xe7400881831672 0x25fc007873916aa 0xb0401488b30042) (w 0x34002801301be 0xac16d40118002 0x198404780230706 0x71c0134021800e))) (q (q (w 0x19e443486110032 0x4bc76488ff163e 0x9c47ea858709de 0x2ce40178267130e) (w 0x25fc1ce873916aa 0x4411881850042 0xa445982c101be 0x40068013000a)) (q (w 0x22cc00f80870096 0x34000801712b6 0x86c30f82288003 0xbac09a4011801a) (w 0x2c00bc0070bf6 0x198400d84fb0022 0x21c00080090842 0x260068005003e)))) (q (q (q (w 0x216443488fd0005 0x93412a8267163e 0xe7439c84ef0782 0x13ec00b897f130e) (w 0x2dc16080df0042 0x3400280131ba2 0x24467895b0096 0x3400f80870002)) (q (w 0xe27d80048003 0x4a004c5b50025 0x2ee4002400b8c82 0x5e0068dd08023) (w 0x1a00ccc150009 0x317400240218c0a 0x9e006855e8047 0x1a002c0250009))) (q (q (w 0x396c00340258412 0x3600686ba8053 0x1a009cac30025 0x3fc003402f8212) (w 0x1e01680068063 0x2a742f88013130d 0x69c29e863713ba 0xd440128303005e)) (q (w 0x3c19c81fb0676 0x4540018027097e 0xc1c0ea80e3002a 0x1ffc3f98041003a) (w 0xa406a8c2307ae 0x2007c00105be 0x4412940138066 0x88a008c44b05e6))))))))) (q (q (q (w 0x35c0188009097e 0x8c4b5400981aa 0xb7c005800903aa 0x7c071800f0002) (w 0xc2004c013128e 0xb7c1d781d50022 0xc003897e8017 0x5c330801b0007)) (q (w 0x24005896b085a 0x4c0078001128e 0x251a003c01f01c6 0x3f5c1eb824d0032) (w 0x4c00380d5075e 0x600f80010052 0x44a3800512d5 0xac07940018026))) (q (w 0x15ec01087c9038e 0x1614001866102ba 0x10e41b78ad10cc2 0x7c0068013128e) (w 0x70002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h44 h56 h58 h60 h62 h64 h92 h126 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u120 := (R (R (R Z4163 u56 56) u62 62) u126 126)
  have u130 := (R Z3330 u207 207)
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
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2481049 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2945 121),(R u1 Z5 1),(R u1 Z5 1)⟩,Z778,(R Z1468 u157 157),Z2262⟩,⟨⟨(R Z296 u69 69),Z3412,(R Z296 u69 69),(R Z296 u69 69)⟩,Z901,Z1582,Z2412⟩,⟨⟨Z470,Z3754,Z470,Z470⟩,(R Z1072 u69 69),Z1819,Z2588⟩,⟨⟨Z652,Z4134,Z652,Z652⟩,Z1213,(R u120 Z2057 120),(R (R Z2777 u56 56) u62 62)⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u121 Z3149 121),(R Z61 u130 130),(R Z61 u130 130)⟩,Z801,Z1497,(R Z2299 u173 173)⟩,⟨⟨(R u7 Z343 7),Z3500,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u27 Z919 27),(R (R Z1627 u28 28) u160 160),Z2450⟩,⟨⟨Z493,Z3940,Z493,Z493⟩,(R Z1100 u150 150),Z1859,Z2638⟩,⟨Z689,(R u57 Z1244 57),(R Z2112 u97 97),(R u120 Z2834 120)⟩⟩,⟨⟨⟨Z158,Z3259,Z158,Z158⟩,(R u65 Z840 65),(R Z1525 u62 62),Z2342⟩,⟨⟨(R u1 Z401 1),Z3609,(R u1 Z401 1),(R u1 Z401 1)⟩,Z970,Z1723,Z2482⟩,⟨⟨Z547,Z3991,Z547,Z547⟩,(R u7 Z1135 7),Z1905,(R u60 Z2662 60)⟩,⟨(R u7 Z720 7),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2156,(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3324,(R Z188 u67 67),(R Z188 u67 67)⟩,Z878,Z1556,(R Z2381 u126 126)⟩,⟨⟨Z447,Z3689,Z447,Z447⟩,Z1019,Z1757,(R u121 Z2523 121)⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,(R u71 Z1174 71),(R u101 Z1939 101),(R u37 Z2710 37)⟩,⟨Z758,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3036 121),(R u65 Z21 65),(R u65 Z21 65)⟩,Z785,(R Z1472 u157 157),(R Z2272 u124 124)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3424,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z905,Z1594,Z2420⟩,⟨⟨Z477,Z3816,Z477,Z477⟩,Z1078,Z1837,Z2592⟩,⟨⟨Z665,(R (R Z4151 u62 62) u126 126),Z665,Z665⟩,Z1220,(R u57 Z2070 57),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3225,(R u65 Z65 65),(R u65 Z65 65)⟩,Z805,Z1501,(R u101 Z2311 101)⟩,⟨⟨(R u71 Z363 71),Z3524,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u27 Z926 27),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z500,Z3952,Z500,Z500⟩,Z1108,Z1867,Z2643⟩,⟨Z700,(R u57 (R u27 Z1251 27) 57),Z2126,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3263,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u65 Z856 65),Z1529,(R Z2354 u62 62)⟩,⟨⟨(R u65 Z415 65),Z3635,(R u65 Z415 65),(R u65 Z415 65)⟩,Z977,Z1728,Z2486⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4001,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u7 Z1145 7),(R u37 Z1910 37),Z2676⟩,⟨(R Z728 u143 143),(R u92 Z1315 92),Z2165,(R u120 Z2906 120)⟩⟩,⟨⟨⟨Z264,Z3351,Z264,Z264⟩,Z882,(R u27 Z1560 27),Z2388⟩,⟨⟨Z453,Z3696,Z453,Z453⟩,(R Z1046 u5 5),(R Z1761 u97 97),(R Z2537 u97 97)⟩,⟨⟨(R Z625 u5 5),Z4060,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1183,Z2011,(R Z2722 u181 181)⟩,⟨Z764,(R u92 Z1431 92),Z2218,(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3116 57),Z35,Z35⟩,Z791,Z1479,Z2276⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3445,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z909,(R Z1602 u91 91),(R Z2430 u103 103)⟩,⟨⟨Z481,Z3821,Z481,Z481⟩,Z1088,(R (R Z1843 u44 44) u164 164),Z2606⟩,⟨(R Z674 u142 142),(R u120 Z1224 120),(R u57 Z2083 57),(R Z2804 u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z69 65),(R u65 Z69 65)⟩,Z811,Z1506,(R u101 Z2320 101)⟩,⟨⟨(R u71 Z369 71),Z3548,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z940 u3 3),(R u92 Z1638 92),Z2464⟩,⟨⟨(R Z515 u3 3),Z3964,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1123,(R u37 Z1875 37),Z2647⟩,⟨Z704,(R u121 Z1270 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2887 120)⟩⟩,⟨⟨⟨Z179,(R u120 Z3310 120),Z179,Z179⟩,Z866,Z1537,Z2366⟩,⟨⟨(R u65 Z430 65),Z3649,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z994 u28 28) u148 148),(R Z1735 u33 33),(R u57 Z2493 57)⟩,⟨⟨(R u92 Z578 92),Z4011,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u71 Z1158 71),(R Z1931 u166 166),Z2683⟩,⟨(R u71 Z740 71),(R u92 Z1328 92),Z2169,(R u120 Z2910 120)⟩⟩,⟨⟨⟨Z285,Z3372,Z285,Z285⟩,Z887,(R u27 Z1565 27),Z2395⟩,⟨⟨Z457,Z3742,Z457,Z457⟩,Z1053,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z631,Z4071,Z631,Z631⟩,Z1194,(R (R Z2034 u39 39) u56 56),(R u101 Z2736 101)⟩,⟨Z770,(R (R u92 (R Z1442 u91 91) 92) u124 124),Z2222,(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u57 Z3124 57),(R u1 Z41 1),(R u1 Z41 1)⟩,Z797,Z1490,(R u37 Z2285 37)⟩,⟨⟨(R u7 Z339 7),Z3472,(R u7 Z339 7),(R u7 Z339 7)⟩,Z913,Z1608,Z2435⟩,⟨⟨Z485,Z3825,Z485,Z485⟩,Z1093,Z1848,(R (R Z2616 u59 59) u179 179)⟩,⟨Z683,(R u120 Z1228 120),(R u121 Z2100 121),Z2824⟩⟩,⟨⟨⟨Z141,Z3244,Z141,Z141⟩,(R u1 Z825 1),Z1514,Z2330⟩,⟨⟨(R u1 Z389 1),Z3601,(R u1 Z389 1),(R u1 Z389 1)⟩,Z956,(R u92 Z1649 92),Z2473⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z3983,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,Z1127,(R u101 Z1891 101),(R u60 Z2655 60)⟩,⟨(R u7 Z713 7),(R Z1282 u91 91),Z2145,(R u120 Z2892 120)⟩⟩,⟨⟨⟨Z183,Z3319,Z183,Z183⟩,Z873,(R Z1550 u126 126),(R Z2376 u126 126)⟩,⟨⟨Z441,Z3665,Z441,Z441⟩,(R u92 Z1007 92),Z1753,(R u57 Z2506 57)⟩,⟨⟨(R u92 Z589 92),Z4026,(R u92 Z589 92),(R u92 Z589 92)⟩,(R u71 Z1167 71),(R u101 Z1935 101),(R u120 Z2692 120)⟩,⟨(R u71 Z748 71),(R u27 Z1352 27),Z2188,(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z290,Z3385,Z290,Z290⟩,Z894,(R u27 Z1571 27),(R Z2406 u39 39)⟩,⟨⟨Z461,Z3749,Z461,Z461⟩,Z1060,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2573⟩,⟨⟨Z641,Z4105,Z641,Z641⟩,(R Z1206 u56 56),(R u120 Z2053 120),Z2753⟩,⟨Z774,Z1447,Z2254,(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2980 121),(R u1 Z6 1),(R u1 Z6 1)⟩,Z779,(R Z1469 u157 157),Z2264⟩,⟨⟨(R u7 Z304 7),Z3413,(R u7 Z304 7),(R u7 Z304 7)⟩,Z902,Z1583,Z2414⟩,⟨⟨Z472,Z3756,Z472,Z472⟩,(R Z1075 u69 69),Z1822,Z2589⟩,⟨⟨Z662,Z4135,Z662,Z662⟩,(R u120 Z1215 120),(R Z2059 u103 103),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z3150 121),(R u65 Z62 65),(R u65 Z62 65)⟩,Z802,Z1498,(R u101 Z2304 101)⟩,⟨⟨(R u7 Z344 7),Z3505,(R u7 Z344 7),(R u7 Z344 7)⟩,Z921,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u27 Z496 27),Z3942,(R u27 Z496 27),(R u27 Z496 27)⟩,(R Z1102 u150 150),Z1864,Z2640⟩,⟨Z693,(R u57 Z1245 57),Z2117,(R u120 Z2836 120)⟩⟩,⟨⟨⟨Z159,Z3260,Z159,Z159⟩,(R u65 Z843 65),(R Z1526 u62 62),Z2344⟩,⟨⟨(R u1 Z402 1),Z3610,(R u1 Z402 1),(R u1 Z402 1)⟩,Z971,Z1724,Z2483⟩,⟨⟨Z548,Z3993,Z548,Z548⟩,(R u7 Z1137 7),(R u37 Z1906 37),Z2663⟩,⟨(R u7 Z722 7),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2158,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3325,(R Z189 u67 67),(R Z189 u67 67)⟩,Z879,Z1557,Z2382⟩,⟨⟨Z450,Z3690,Z450,Z450⟩,Z1023,Z1758,(R u121 Z2525 121)⟩,⟨⟨Z609,Z4057,Z609,Z609⟩,(R u71 Z1175 71),(R u101 Z1940 101),(R u37 Z2712 37)⟩,⟨Z759,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2198,(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3037 121),(R u65 Z22 65),(R u65 Z22 65)⟩,Z787,(R Z1473 u157 157),(R Z2273 u124 124)⟩,⟨⟨(R u71 Z320 71),Z3425,(R u71 Z320 71),(R u71 Z320 71)⟩,Z906,Z1595,Z2421⟩,⟨⟨Z478,Z3817,Z478,Z478⟩,Z1081,(R (R Z1839 u44 44) u164 164),Z2593⟩,⟨⟨Z668,(R (R Z4156 u62 62) u126 126),Z668,Z668⟩,(R u120 Z1221 120),(R u57 Z2074 57),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3226,(R u65 Z66 65),(R u65 Z66 65)⟩,Z806,Z1502,(R u101 Z2313 101)⟩,⟨⟨(R u71 Z364 71),Z3545,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u27 Z928 27),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u27 Z503 27),Z3954,(R u27 Z503 27),(R u27 Z503 27)⟩,Z1109,Z1868,Z2644⟩,⟨Z701,(R u57 Z1253 57),Z2135,Z2843⟩⟩,⟨⟨⟨(R Z163 u3 3),(R u120 Z3298 120),(R Z163 u3 3),(R Z163 u3 3)⟩,Z859,Z1531,Z2356⟩,⟨⟨(R u65 Z418 65),Z3644,(R u65 Z418 65),(R u65 Z418 65)⟩,Z982,Z1729,Z2487⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4002,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u7 Z1146 7),(R u37 Z1911 37),Z2677⟩,⟨(R u71 Z733 71),(R u92 Z1316 92),Z2166,(R u120 Z2907 120)⟩⟩,⟨⟨⟨Z267,Z3352,Z267,Z267⟩,Z883,Z1562,Z2389⟩,⟨⟨Z454,Z3701,Z454,Z454⟩,(R Z1049 u5 5),(R Z1763 u97 97),Z2541⟩,⟨⟨Z626,(R (R Z4063 u62 62) u126 126),Z626,Z626⟩,Z1184,Z2022,(R u101 Z2729 101)⟩,⟨Z765,(R u92 Z1432 92),Z2219,(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u57 Z3117 57),(R u1 Z37 1),(R u1 Z37 1)⟩,Z794,Z1485,(R u37 Z2278 37)⟩,⟨⟨Z334,Z3446,Z334,Z334⟩,Z910,(R Z1604 u91 91),(R Z2432 u103 103)⟩,⟨⟨Z482,Z3822,Z482,Z482⟩,Z1089,(R (R Z1844 u44 44) u164 164),Z2607⟩,⟨Z679,Z1225,(R Z2086 u33 33),Z2806⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z814 1),Z1508,(R u101 Z2322 101)⟩,⟨⟨(R u71 Z370 71),Z3550,(R u71 Z370 71),(R u71 Z370 71)⟩,Z944,(R u92 Z1639 92),Z2465⟩,⟨⟨Z520,Z3965,Z520,Z520⟩,Z1124,(R u37 Z1876 37),(R u60 Z2649 60)⟩,⟨Z705,(R u121 Z1271 121),(R (R Z2142 u58 58) u170 170),(R u120 Z2888 120)⟩⟩,⟨⟨⟨Z180,(R (R Z3313 u124 124) u126 126),Z180,Z180⟩,Z868,Z1538,Z2368⟩,⟨⟨(R u65 Z431 65),Z3651,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z995 u28 28) u148 148),Z1749,(R u57 Z2497 57)⟩,⟨⟨(R u92 Z580 92),(R (R Z4015 u62 62) u126 126),(R u92 Z580 92),(R u92 Z580 92)⟩,(R u71 Z1161 71),(R u101 Z1932 101),(R u120 Z2685 120)⟩,⟨(R u71 Z742 71),(R u92 Z1329 92),Z2170,(R u120 Z2911 120)⟩⟩,⟨⟨⟨Z287,Z3373,Z287,Z287⟩,Z889,(R u27 Z1566 27),Z2398⟩,⟨⟨Z458,Z3743,Z458,Z458⟩,Z1054,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z632,Z4073,Z632,Z632⟩,Z1196,(R (R Z2035 u39 39) u56 56),(R u101 Z2742 101)⟩,⟨Z771,(R (R u92 (R Z1443 u91 91) 92) u124 124),Z2250,(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u121 Z3142 121),(R u1 Z43 1),(R u1 Z43 1)⟩,Z798,Z1494,(R u37 Z2287 37)⟩,⟨⟨(R u7 Z340 7),Z3488,(R u7 Z340 7),(R u7 Z340 7)⟩,Z914,Z1609,Z2437⟩,⟨⟨Z486,Z3854,Z486,Z486⟩,Z1094,Z1849,(R (R Z2618 u59 59) u179 179)⟩,⟨Z685,Z1235,(R u121 Z2102 121),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨⟨Z155,Z3245,Z155,Z155⟩,(R u1 Z827 1),Z1517,Z2333⟩,⟨⟨(R u1 Z392 1),Z3602,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z964 u67 67) u91 91),(R u92 Z1651 92),Z2474⟩,⟨⟨(R (R Z544 u67 67) u91 91),Z3984,(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,Z1128,(R u101 Z1892 101),(R u60 Z2656 60)⟩,⟨(R u7 Z714 7),Z1288,Z2148,(R u120 Z2893 120)⟩⟩,⟨⟨⟨Z185,Z3321,Z185,Z185⟩,Z875,Z1553,(R Z2378 u126 126)⟩,⟨⟨Z443,Z3666,Z443,Z443⟩,(R u92 Z1010 92),Z1754,(R Z2511 u33 33)⟩,⟨⟨(R u92 Z591 92),(R (R Z4032 u62 62) u126 126),(R u92 Z591 92),(R u92 Z591 92)⟩,(R u71 Z1169 71),(R u101 Z1936 101),(R Z2697 u124 124)⟩,⟨(R u71 Z749 71),(R u27 Z1353 27),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z291,Z3386,Z291,Z291⟩,Z895,(R u27 Z1572 27),(R Z2408 u39 39)⟩,⟨⟨Z462,Z3750,Z462,Z462⟩,Z1064,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2582⟩,⟨⟨Z644,Z4108,Z644,Z644⟩,Z1209,(R u120 Z2054 120),Z2760⟩,⟨Z775,Z1449,Z2256,(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2981 121),(R u1 Z15 1),(R u1 Z15 1)⟩,Z780,(R Z1470 u157 157),Z2267⟩,⟨⟨(R u7 Z305 7),Z3415,(R u7 Z305 7),(R u7 Z305 7)⟩,Z903,Z1588,Z2415⟩,⟨⟨Z473,Z3757,Z473,Z473⟩,Z1076,Z1825,Z2590⟩,⟨⟨Z663,(R (R Z4138 u62 62) u126 126),Z663,Z663⟩,(R u120 Z1217 120),Z2064,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3155 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,Z803,Z1499,(R u101 Z2307 101)⟩,⟨⟨(R Z360 u136 136),Z3519,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u27 Z922 27),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z497,Z3944,Z497,Z497⟩,Z1103,Z1865,Z2641⟩,⟨Z694,(R u57 (R u27 Z1248 27) 57),Z2122,(R u120 Z2837 120)⟩⟩,⟨⟨⟨Z160,Z3261,Z160,Z160⟩,(R u65 Z849 65),Z1527,Z2347⟩,⟨⟨(R u1 Z405 1),Z3613,(R u1 Z405 1),(R u1 Z405 1)⟩,Z973,Z1726,Z2484⟩,⟨⟨Z551,Z3994,Z551,Z551⟩,(R u7 Z1139 7),(R u37 Z1907 37),(R u60 Z2667 60)⟩,⟨(R u7 Z723 7),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2161,(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3327,(R Z190 u67 67),(R Z190 u67 67)⟩,Z880,(R u27 Z1558 27),Z2383⟩,⟨⟨Z451,Z3691,Z451,Z451⟩,Z1028,(R Z1759 u97 97),(R u121 Z2529 121)⟩,⟨⟨(R Z621 u5 5),Z4058,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1177,(R u101 Z1941 101),(R u37 Z2714 37)⟩,⟨Z761,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2201,(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z3039 121),(R u65 Z31 65),(R u65 Z31 65)⟩,Z788,Z1474,(R Z2274 u124 124)⟩,⟨⟨(R u71 Z321 71),Z3427,(R u71 Z321 71),(R u71 Z321 71)⟩,Z907,(R Z1600 u91 91),Z2427⟩,⟨⟨Z479,Z3818,Z479,Z479⟩,Z1085,(R (R Z1840 u44 44) u164 164),Z2594⟩,⟨⟨Z671,(R (R Z4160 u62 62) u126 126),Z671,Z671⟩,Z1222,(R u57 Z2076 57),(R u120 Z2795 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3231,(R u65 Z67 65),(R u65 Z67 65)⟩,Z808,Z1503,(R u101 Z2316 101)⟩,⟨⟨(R u71 Z367 71),Z3546,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u27 Z932 27),(R u92 Z1633 92),Z2462⟩,⟨⟨(R u27 Z509 27),(R (R Z3958 u62 62) u126 126),(R u27 Z509 27),(R u27 Z509 27)⟩,Z1112,Z1869,Z2645⟩,⟨Z702,(R u57 Z1254 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2858 u103 103)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R u120 Z3299 120),(R Z164 u3 3),(R Z164 u3 3)⟩,Z864,Z1532,Z2359⟩,⟨⟨(R u65 Z424 65),Z3645,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z991 u28 28) u148 148),Z1732,Z2488⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4005,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u7 Z1148 7),(R u37 Z1913 37),(R u120 Z2679 120)⟩,⟨(R u71 Z736 71),(R u92 Z1317 92),Z2167,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3353,(R Z269 u5 5),(R Z269 u5 5)⟩,Z884,Z1563,Z2392⟩,⟨⟨Z455,Z3703,Z455,Z455⟩,Z1050,Z1765,Z2551⟩,⟨⟨Z628,Z4067,Z628,Z628⟩,Z1187,Z2026,(R u101 Z2732 101)⟩,⟨Z768,(R u92 Z1434 92),Z2220,(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u57 Z3118 57),(R u1 Z38 1),(R u1 Z38 1)⟩,Z795,Z1487,(R u37 Z2281 37)⟩,⟨⟨(R u7 Z336 7),Z3449,(R u7 Z336 7),(R u7 Z336 7)⟩,Z911,(R Z1605 u91 91),(R Z2433 u103 103)⟩,⟨⟨Z483,Z3823,Z483,Z483⟩,Z1090,Z1845,Z2613⟩,⟨Z680,(R u120 Z1226 120),(R u121 Z2093 121),Z2817⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z817 1),Z1511,Z2325⟩,⟨⟨Z386,Z3598,Z386,Z386⟩,Z947,(R u92 Z1643 92),Z2466⟩,⟨⟨Z523,(R (R Z3978 u62 62) u126 126),Z523,Z523⟩,Z1125,(R u37 Z1885 37),Z2650⟩,⟨(R u7 Z707 7),(R u121 Z1279 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2889 120)⟩⟩,⟨⟨⟨Z181,Z3317,Z181,Z181⟩,Z869,Z1540,Z2370⟩,⟨⟨Z436,Z3661,Z436,Z436⟩,(R (R Z996 u28 28) u148 148),Z1750,(R u57 Z2499 57)⟩,⟨⟨(R u92 Z582 92),Z4018,(R u92 Z582 92),(R u92 Z582 92)⟩,(R u71 Z1163 71),(R u101 Z1933 101),(R u120 Z2686 120)⟩,⟨(R u71 Z745 71),(R u92 Z1330 92),Z2183,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z288,Z3382,Z288,Z288⟩,Z891,Z1568,Z2401⟩,⟨⟨Z459,Z3745,Z459,Z459⟩,Z1056,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z635,Z4074,Z635,Z635⟩,Z1199,(R u120 Z2049 120),(R u101 Z2745 101)⟩,⟨Z772,(R (R u92 (R Z1444 u91 91) 92) u124 124),Z2251,(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u121 Z3143 121),(R u1 Z44 1),(R u1 Z44 1)⟩,Z799,Z1495,(R u37 Z2290 37)⟩,⟨⟨(R u7 Z341 7),Z3489,(R u7 Z341 7),(R u7 Z341 7)⟩,Z916,Z1614,Z2439⟩,⟨⟨Z488,Z3866,Z488,Z488⟩,(R Z1097 u150 150),Z1852,(R (R Z2619 u59 59) u179 179)⟩,⟨Z687,(R u57 (R u27 Z1239 27) 57),(R u121 Z2106 121),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨⟨Z156,Z3257,Z156,Z156⟩,(R u1 Z828 1),(R Z1523 u62 62),Z2336⟩,⟨⟨(R u1 Z396 1),Z3604,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z968 u67 67) u91 91),Z1656,Z2475⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z3987,(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,Z1129,(R u101 Z1901 101),Z2657⟩,⟨(R u7 Z716 7),Z1293,Z2150,(R u120 Z2895 120)⟩⟩,⟨⟨⟨Z186,Z3322,Z186,Z186⟩,Z876,(R u27 Z1554 27),(R Z2379 u126 126)⟩,⟨⟨Z444,Z3668,Z444,Z444⟩,(R u92 Z1011 92),Z1755,(R u121 Z2516 121)⟩,⟨⟨(R u92 Z592 92),Z4050,(R u92 Z592 92),(R u92 Z592 92)⟩,(R u71 Z1171 71),(R u101 Z1937 101),Z2700⟩,⟨(R u71 Z751 71),(R u27 Z1355 27),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z293,Z3388,Z293,Z293⟩,Z897,Z1577,Z2409⟩,⟨⟨Z467,Z3752,Z467,Z467⟩,Z1067,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2583⟩,⟨⟨(R Z647 u69 69),Z4109,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1210,Z2055,Z2772⟩,⟨Z776,Z1456,Z2258,(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u121 Z2982 121),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z782,(R Z1471 u157 157),(R Z2270 u124 124)⟩,⟨⟨(R u7 Z314 7),Z3420,(R u7 Z314 7),(R u7 Z314 7)⟩,Z904,Z1589,Z2418⟩,⟨⟨Z476,Z3774,Z476,Z476⟩,Z1077,Z1831,Z2591⟩,⟨⟨Z664,(R (R Z4145 u62 62) u126 126),Z664,Z664⟩,Z1219,(R u57 Z2067 57),Z2786⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3211,(R u65 Z64 65),(R u65 Z64 65)⟩,Z804,Z1500,(R u101 Z2310 101)⟩,⟨⟨(R u71 Z362 71),Z3521,(R u71 Z362 71),(R u71 Z362 71)⟩,Z924,(R (R Z1630 u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u27 Z499 27),Z3951,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1107,Z1866,Z2642⟩,⟨Z699,(R u57 (R u27 Z1250 27) 57),Z2124,(R u120 Z2839 120)⟩⟩,⟨⟨⟨Z161,Z3262,Z161,Z161⟩,(R u65 Z851 65),Z1528,(R Z2353 u62 62)⟩,⟨⟨(R Z410 u137 137),Z3632,(R Z410 u137 137),(R Z410 u137 137)⟩,Z976,Z1727,Z2485⟩,⟨⟨Z557,(R (R Z3997 u62 62) u126 126),Z557,Z557⟩,(R u7 Z1141 7),(R u37 Z1908 37),(R u120 Z2674 120)⟩,⟨(R u7 Z725 7),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2164,(R u120 Z2904 120)⟩⟩,⟨⟨⟨Z247,Z3328,Z247,Z247⟩,Z881,(R u27 Z1559 27),Z2385⟩,⟨⟨Z452,Z3692,Z452,Z452⟩,Z1032,(R Z1760 u97 97),(R u121 Z2532 121)⟩,⟨⟨(R Z623 u5 5),Z4059,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1182,Z1957,(R u37 Z2716 37)⟩,⟨Z762,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2217,(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3105,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z790,Z1478,(R Z2275 u124 124)⟩,⟨⟨(R u71 Z330 71),Z3443,(R u71 Z330 71),(R u71 Z330 71)⟩,Z908,(R Z1601 u91 91),(R Z2429 u103 103)⟩,⟨⟨Z480,Z3820,Z480,Z480⟩,Z1087,(R (R Z1842 u44 44) u164 164),Z2600⟩,⟨⟨(R Z673 u142 142),(R (R Z4167 u62 62) u126 126),(R Z673 u142 142),(R Z673 u142 142)⟩,(R u120 Z1223 120),(R u57 Z2080 57),Z2798⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z68 65),(R u65 Z68 65)⟩,Z809,Z1505,(R u101 Z2317 101)⟩,⟨⟨(R u71 Z368 71),Z3547,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u27 Z935 27),(R u92 Z1637 92),Z2463⟩,⟨⟨(R u27 Z512 27),Z3962,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1121,Z1870,Z2646⟩,⟨Z703,(R u121 Z1268 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2886 120)⟩⟩,⟨⟨⟨Z178,Z3300,Z178,Z178⟩,Z865,Z1534,Z2362⟩,⟨⟨(R u65 Z427 65),Z3647,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z992 u28 28) u148 148),(R Z1734 u33 33),(R u57 Z2490 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4008,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u7 Z1149 7),(R u37 Z1914 37),(R u120 Z2680 120)⟩,⟨(R u71 Z739 71),(R u92 Z1327 92),Z2168,(R u120 Z2909 120)⟩⟩,⟨⟨⟨Z284,Z3359,Z284,Z284⟩,Z885,(R u27 Z1564 27),Z2394⟩,⟨⟨Z456,Z3706,Z456,Z456⟩,Z1051,Z1773,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z629,Z4070,Z629,Z629⟩,Z1193,Z2029,(R u101 Z2734 101)⟩,⟨Z769,(R u92 Z1437 92),Z2221,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u57 Z3123 57),(R u1 Z39 1),(R u1 Z39 1)⟩,Z796,Z1489,(R u37 Z2284 37)⟩,⟨⟨(R u7 Z338 7),Z3469,(R u7 Z338 7),(R u7 Z338 7)⟩,Z912,Z1606,(R Z2434 u103 103)⟩,⟨⟨Z484,Z3824,Z484,Z484⟩,Z1091,Z1846,(R (R Z2615 u59 59) u179 179)⟩,⟨Z682,(R u120 Z1227 120),(R u121 Z2096 121),Z2821⟩⟩,⟨⟨⟨Z87,(R (R Z3237 u59 59) u191 191),Z87,Z87⟩,(R u1 Z823 1),Z1512,Z2329⟩,⟨⟨Z387,Z3599,Z387,Z387⟩,Z950,(R u92 Z1644 92),Z2472⟩,⟨⟨Z526,Z3981,Z526,Z526⟩,Z1126,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2651⟩,⟨(R u7 Z710 7),(R u121 Z1280 121),Z2144,(R u120 Z2890 120)⟩⟩,⟨⟨⟨Z182,Z3318,Z182,Z182⟩,Z871,Z1543,Z2373⟩,⟨⟨Z440,Z3663,Z440,Z440⟩,(R u92 Z998 92),Z1752,(R u57 Z2503 57)⟩,⟨⟨(R u92 Z588 92),Z4019,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u71 Z1165 71),(R u101 Z1934 101),Z2689⟩,⟨(R u71 Z746 71),Z1339,Z2185,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z289,Z3384,Z289,Z289⟩,Z892,Z1569,(R Z2404 u39 39)⟩,⟨⟨Z460,Z3746,Z460,Z460⟩,Z1058,Z1799,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z637,(R (R Z4077 u62 62) u126 126),Z637,Z637⟩,(R Z1205 u56 56),(R u120 Z2051 120),Z2748⟩,⟨Z773,(R (R u92 (R Z1445 u91 91) 92) u124 124),Z2253,(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u121 Z3144 121),(R u1 Z45 1),(R u1 Z45 1)⟩,Z800,Z1496,(R u37 Z2291 37)⟩,⟨⟨(R u7 Z342 7),Z3495,(R u7 Z342 7),(R u7 Z342 7)⟩,Z917,Z1620,Z2444⟩,⟨⟨Z490,Z3868,Z490,Z490⟩,(R Z1098 u150 150),Z1857,Z2629⟩,⟨Z688,(R u57 Z1242 57),(R u121 Z2109 121),(R u120 Z2833 120)⟩⟩,⟨⟨⟨Z157,Z3258,Z157,Z157⟩,(R Z833 u145 145),(R Z1524 u62 62),Z2340⟩,⟨⟨(R u1 Z398 1),Z3608,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z969 u67 67) u91 91),Z1712,Z2476⟩,⟨⟨Z546,Z3990,Z546,Z546⟩,(R u7 Z1132 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 Z2661 60)⟩,⟨(R u7 Z719 7),Z1305,Z2154,(R u120 Z2897 120)⟩⟩,⟨⟨⟨Z187,Z3323,Z187,Z187⟩,Z877,Z1555,(R Z2380 u126 126)⟩,⟨⟨Z446,Z3670,Z446,Z446⟩,(R u92 Z1016 92),Z1756,(R u121 Z2519 121)⟩,⟨⟨Z594,Z4053,Z594,Z594⟩,(R u71 Z1172 71),(R u101 Z1938 101),(R u37 Z2703 37)⟩,⟨Z754,(R u27 Z1358 27),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3390,(R Z295 u69 69),(R Z295 u69 69)⟩,Z899,Z1581,Z2411⟩,⟨⟨Z469,Z3753,Z469,Z469⟩,(R Z1070 u69 69),Z1818,Z2586⟩,⟨⟨(R Z651 u69 69),(R (R Z4112 u62 62) u126 126),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u120 Z1212 120),(R u120 Z2056 120),(R (R Z2774 u56 56) u62 62)⟩,⟨Z777,Z1457,Z2260,(R u121 Z2944 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
