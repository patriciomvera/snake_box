import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2470950 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 132504104607917) (lf 13208364209916567371846) (lf 138550545711156)) (node (lf 10134659219) (lf 3959791645) (lf 9445818464107209818288) (lf 125358687682646)) (node (lf 6375596055) (lf 745551) (lf 141304358772929) (lf 6375596055)) (node (lf 127005875364007) (lf 16846135515) (lf 15436144742) (lf 127005875364007))) (node (node (lf 10000375941) (lf 12282388627) (lf 16175145191) (lf 126456320278586)) (node (lf 99516339626117) (lf 69823350956087) (lf 17114783959) (lf 99516339626117)) (node (lf 123708011454623) (lf 14832738501) (lf 3309861) (lf 123708011454623)) (node (lf 1044936280432230536) (lf 15101304989) (lf 125354526933016) (lf 1044936280432230536))) (node (node (lf 95117487743109) (lf 105015642742935) (lf 139104127639725) (lf 1597519)) (node (lf 6715326495144419672198) (lf 140200551833775) (lf 16980598971) (lf 6715326495144419672198)) (node (lf 11476967587) (lf 132506252353681) (lf 3482023) (lf 11476967587)) (node (lf 130304007577771) (lf 9371954918371161129118) (lf 123155772080156) (lf 130304007577771))) (node (node (lf 1433759) (lf 12953526425) (lf 140203907735787) (lf 1966152)) (node (lf 120409073885339) (lf 1153027619828400288) (lf 140754468831452) (lf 120409073885339)) (node (lf 15369347237) (lf 14765555860) (lf 10201653272) (lf 15369347237)) (node (lf 12819226795) (lf 6913040483) (lf 126455380754476) (lf 12819226795)))) (node (node (node (lf 1597573) (lf 16174686353) (lf 9076870068535266394278) (lf 13087719478)) (node (lf 86321931657363) (lf 4362510365) (lf 2056439) (lf 139652339056726)) (node (lf 12819112095) (lf 1679555) (lf 141303419248833) (lf 12819112095)) (node (lf 11208532105) (lf 1810525) (lf 85772107743256) (lf 11208532105))) (node (node (lf 13221666949) (lf 1387137825643986964) (lf 16040960235) (lf 13087801408)) (node (lf 6641530511650192507012) (lf 106115691405471) (lf 16577650871) (lf 6641530511650192507012)) (node (lf 106113677893777) (lf 14832738445) (lf 3424567) (lf 106113677893777)) (node (lf 102815948431523) (lf 16980353229) (lf 139648178307096) (lf 102815948431523))) (node (node (lf 918820095555379332) (lf 9076626847213796245654) (lf 139104396091597) (lf 15033983072)) (node (lf 1253401) (lf 9371810785588483047582) (lf 16846250171) (lf 1253401)) (node (lf 8338730055520019054755) (lf 1761491) (lf 3408249) (lf 8338730055520019054755)) (node (lf 130303739076749) (lf 123710025212113) (lf 138548935098396) (lf 130303739076749))) (node (node (lf 1187857) (lf 855786745484361882) (lf 140203773485287) (lf 14362992726)) (node (lf 1286173) (lf 1728707) (lf 1720444884831944766) (lf 1286173)) (node (lf 99517413499013) (lf 1108007568553951382) (lf 12080701492) (lf 99517413499013)) (node (lf 16040583343) (lf 15772475619) (lf 100067638165556) (lf 16040583343)))) (node (node (node (lf 1597587) (lf 3959873587) (lf 9076870067985174806694) (lf 16107618358)) (node (lf 10537312403) (lf 8389140509) (lf 2056419) (lf 139653010145376)) (node (lf 14966579355) (lf 1925327) (lf 3293443) (lf 14966579355)) (node (lf 15637880999) (lf 15101305051) (lf 102264782405656) (lf 15637880999))) (node (node (lf 1122439) (lf 99517749035156) (lf 1941613) (lf 117660629778496)) (node (lf 47832447000599) (lf 140200686117047) (lf 8389615723) (lf 47832447000599)) (node (lf 123705863905425) (lf 778319) (lf 3342667) (lf 123705863905425)) (node (lf 1053937981860438178) (lf 1826911) (lf 102265050841116) (lf 1053937981860438178))) (node (node (lf 647199) (lf 12416639157) (lf 139104127590573) (lf 16913031292)) (node (lf 88520954912905) (lf 106115691389105) (lf 8389501021) (lf 88520954912905)) (node (lf 11611185315) (lf 14430134419) (lf 3539321) (lf 11611185315)) (node (lf 1062944631225090188) (lf 141302345474209) (lf 102266124582956) (lf 1062944631225090188))) (node (node (lf 10805715081) (lf 1126002723126591642) (lf 9372022478413690945710) (lf 15436734566)) (node (lf 86322065875085) (lf 13758931077) (lf 9445881521099733975230) (lf 86322065875085)) (node (lf 1368103) (lf 794711) (lf 1597575) (lf 1368103)) (node (lf 132503030849709) (lf 13134568226422340206660) (lf 12080185396) (lf 132503030849709)))) (node (node (node (lf 9463472261) (lf 12148170915) (lf 7047274569) (lf 12482838586)) (node (lf 10537345173) (lf 8388976669) (lf 1859763) (lf 138553901154406)) (node (lf 106113677910173) (lf 1053962173398220994) (lf 3383707) (lf 106113677910173)) (node (lf 828759099600830600) (lf 14832853149) (lf 10201194520) (lf 828759099600830600))) (node (node (lf 9731907717) (lf 1396149973036711958) (lf 139104396091627) (lf 16107700288)) (node (lf 118208171548823) (lf 105015911309471) (lf 8523833403) (lf 118208171548823)) (node (lf 8264866511433774596240) (lf 1827023) (lf 3457381) (lf 8264866511433774596240)) (node (lf 3288703013) (lf 140202833862871) (lf 10469572636) (lf 3288703013))) (node (node (lf 1433745) (lf 12416639129) (lf 8855504637150434525356) (lf 14362001480)) (node (lf 828750302635278472) (lf 1153027620231119024) (lf 1153060609606910172) (lf 828750302635278472)) (node (lf 125905692565667) (lf 14765670596) (lf 3441021) (lf 125905692565667)) (node (lf 11879702699) (lf 9445746397716005126304) (lf 13892943916) (lf 11879702699))) (node (node (lf 14027071633) (lf 8389140539) (lf 141303419314385) (lf 16913129596)) (node (lf 990879889489084564) (lf 963883583311200390) (lf 141304359002337) (lf 990879889489084564)) (node (lf 15503515811) (lf 794649) (lf 14362001415) (lf 15503515811)) (node (lf 12953460909) (lf 1044961022799544484) (lf 123157382692916) (lf 12953460909))))) (node (node (node (node (lf 1106053) (lf 132503030833297) (lf 13208337187768711561254) (lf 139650057355316)) (node (lf 10403094675) (lf 8389091373) (lf 9445818464106941382832) (lf 126458199326806)) (node (lf 6375858207) (lf 876623) (lf 141304224686305) (lf 6375858207)) (node (lf 8486322024707295297670) (lf 14832853147) (lf 1966215) (lf 8486322024707295297670))) (node (node (lf 11074117765) (lf 12550824099) (lf 16175145189) (lf 16107651130)) (node (lf 10537312389) (lf 69823216705591) (lf 17114783927) (lf 10537312389)) (node (lf 88521223381137) (lf 15906480325) (lf 3522869) (lf 88521223381137)) (node (lf 1044936280432214152) (lf 139103322218701) (lf 126454038577176) (lf 1044936280432214152))) (node (node (lf 95118293082253) (lf 7010591510958326464662) (lf 139104396091621) (lf 1695939)) (node (lf 7895918115861830975622) (lf 140200551833759) (lf 17114816747) (lf 7895918115861830975622)) (node (lf 11476983971) (lf 1008921229322190992) (lf 3391859) (lf 11476983971)) (node (lf 95119232770189) (lf 9371950412022486253726) (lf 125354795368476) (lf 95119232770189))) (node (node (lf 1695903) (lf 105015911211163) (lf 140203907735783) (lf 16912449608)) (node (lf 120409073868947) (lf 680003) (lf 2089087) (lf 120409073868947)) (node (lf 12148056197) (lf 1761367) (lf 10469212167) (lf 12148056197)) (node (lf 16040452267) (lf 15504023779) (lf 16107536428) (lf 16040452267)))) (node (node (node (lf 1204359) (lf 132504104607889) (lf 8781695141208057757862) (lf 12214403126)) (node (lf 99516071190675) (lf 8389140533) (lf 2023651) (lf 126458870415456)) (node (lf 14966595743) (lf 1794253) (lf 1157564759124345056) (lf 14966595743)) (node (lf 15637733541) (lf 68725987057755) (lf 94568200896536) (lf 15637733541))) (node (node (lf 13221798021) (lf 101167217918116) (lf 16846266603) (lf 12885491776)) (node (lf 1237015) (lf 140200686117051) (lf 3080296) (lf 1237015)) (node (lf 123705863938193) (lf 15906480269) (lf 3473719) (lf 123705863938193)) (node (lf 129205167038635) (lf 14832738461) (lf 94568469331996) (lf 129205167038635))) (node (node (lf 918828891648401540) (lf 9076653869361651826838) (lf 139104396091565) (lf 15302418532)) (node (lf 88520954929301) (lf 9371806279240076607646) (lf 16846119099) (lf 88520954929301)) (node (lf 1351717) (lf 1794259) (lf 3424633) (lf 1351717)) (node (lf 792728653582860428) (lf 141302345490653) (lf 139648446742556) (lf 792728653582860428))) (node (node (lf 9731940489) (lf 1126004372998078634) (lf 140203773485231) (lf 15034081376)) (node (lf 88521223397525) (lf 1859779) (lf 140203773386943) (lf 88521223397525)) (node (lf 125906229502117) (lf 1108003719927611542) (lf 12214919222) (lf 125906229502117)) (node (lf 1450033) (lf 15504007331) (lf 102266661453876) (lf 1450033)))) (node (node (node (lf 1597603) (lf 3691405331) (lf 1908841) (lf 138550679928886)) (node (lf 12147925139) (lf 3557138461) (lf 2056403) (lf 16107995236)) (node (lf 14966579351) (lf 1794243) (lf 3350935) (lf 14966579351)) (node (lf 15637815461) (lf 139103322218715) (lf 105563317338136) (lf 15637815461))) (node (node (lf 1237127) (lf 101167217803412) (lf 68726792478821) (lf 123158187999296)) (node (lf 100615582834835) (lf 140200686117039) (lf 8389615707) (lf 100615582834835)) (node (lf 123708011454617) (lf 909391) (lf 3227987) (lf 123708011454617)) (node (lf 1053944579064430763) (lf 69825498701915) (lf 105563585773596) (lf 1053944579064430763))) (node (node (lf 647215) (lf 101717107974297) (lf 130307497500845) (lf 17047249022)) (node (lf 6789122479188201341064) (lf 141300197744817) (lf 1711436586065690716) (lf 6789122479188201341064)) (node (lf 12148056227) (lf 14832787605) (lf 3219847) (lf 12148056227)) (node (lf 1062946280693858444) (lf 1153045214564942032) (lf 105564659515436) (lf 1062946280693858444))) (node (node (lf 11879456905) (lf 4362559541) (lf 141303419363565) (lf 1966159)) (node (lf 121506572230805) (lf 15369543813) (lf 9445881521099197104318) (lf 121506572230805)) (node (lf 56628540137507) (lf 712777) (lf 1105992) (lf 56628540137507)) (node (lf 12953460911) (lf 13134568226422340206628) (lf 12080242740) (lf 12953460911)))) (node (node (node (lf 10000343173) (lf 12148170899) (lf 7047258185) (lf 13893058618)) (node (lf 99516071190661) (lf 1564735) (lf 1728691) (lf 16913399932)) (node (lf 123705863954589) (lf 14027432133) (lf 3211535) (lf 123705863954589)) (node (lf 1044936280432230564) (lf 139103053766813) (lf 13892780056) (lf 1044936280432230564))) (node (node (lf 10268778629) (lf 105015642841255) (lf 132507057873069) (lf 138551351017536)) (node (lf 118209782161559) (lf 140200551866551) (lf 17114833147) (lf 118209782161559)) (node (lf 8265006124671624773776) (lf 1958095) (lf 3359079) (lf 8265006124671624773776)) (node (lf 7315267629) (lf 123710025162911) (lf 10469629980) (lf 7315267629))) (node (node (lf 1695889) (lf 12953526453) (lf 9298226494919463764140) (lf 15033172040)) (node (lf 828750302635262088) (lf 1153027620231119008) (lf 140754468946156) (lf 828750302635262088)) (node (lf 125906229436579) (lf 14765670548) (lf 3359103) (lf 125906229436579)) (node (lf 11879702695) (lf 1153045214564843680) (lf 117659287601196) (lf 11879702695))) (node (node (lf 14027202705) (lf 3959857197) (lf 9445818464107210014928) (lf 17046683727)) (node (lf 990879889489084556) (lf 1035941177349128326) (lf 141304359002305) (lf 990879889489084556)) (node (lf 12282355879) (lf 598041) (lf 14362402902) (lf 12282355879)) (node (lf 11879686289) (lf 1062975421309026468) (lf 125356405981236) (lf 11879686289))))) (node (node (node (node (lf 1204357) (lf 12953460881) (lf 128108608413863) (lf 102266795671606)) (node (lf 10403111059) (lf 8389091357) (lf 9445818463007429755056) (lf 16107880534)) (node (lf 10805829787) (lf 12175328519692063703106) (lf 141304224686273) (lf 10805829787)) (node (lf 11879637157) (lf 14967070875) (lf 16912539772) (lf 11879637157))) (node (node (lf 13221601413) (lf 12550824083) (lf 131957033582820) (lf 138550948364346)) (node (lf 12147990677) (lf 106115691405495) (lf 16577781975) (lf 12147990677)) (node (lf 106113677893785) (lf 13758931085) (lf 3359031) (lf 106113677893785)) (node (lf 96218878664867) (lf 123709890863261) (lf 16107372568) (lf 96218878664867))) (node (node (lf 95118293049477) (lf 9076653869361651925158) (lf 132507057823949) (lf 14362001475)) (node (lf 7896026205551489900678) (lf 7084410014100092207262) (lf 17114816731) (lf 7896026205551489900678)) (node (lf 12013854883) (lf 1080978823360118928) (lf 3252619) (lf 12013854883)) (node (lf 130303739125925) (lf 1843297) (lf 126454307012636) (lf 130303739125925))) (node (node (lf 1695919) (lf 102816351084699) (lf 132507192058031) (lf 17046683720)) (node (lf 981871590655615122) (lf 1614019) (lf 1720444884832075870) (lf 981871590655615122)) (node (lf 15369412773) (lf 1108007568553951430) (lf 10470088732) (lf 15369412773)) (node (lf 12819226791) (lf 15772459235) (lf 138550008840236) (lf 12819226791)))) (node (node (node (lf 1335431) (lf 1466419) (lf 9076843046387410583718) (lf 13893025846)) (node (lf 10268876947) (lf 4362444829) (lf 2023635) (lf 16107962464)) (node (lf 10671579287) (lf 1925325) (lf 1157564758318907584) (lf 10671579287)) (node (lf 12416589991) (lf 68725987057741) (lf 98966247473176) (lf 12416589991))) (node (node (lf 7231862348606289805445) (lf 101167217918100) (lf 15906726059) (lf 12885549120)) (node (lf 30238247673875) (lf 106115691372719) (lf 2056315) (lf 30238247673875)) (node (lf 123708011454621) (lf 8707854109071898083468) (lf 3522881) (lf 123708011454621)) (node (lf 129205167055019) (lf 16980353181) (lf 98966515908636) (lf 129205167055019))) (node (node (lf 918828892453707908) (lf 9076653868811560468630) (lf 132507057627309) (lf 15436636262)) (node (lf 84122774184073) (lf 1581121) (lf 9372081034554964132026) (lf 84122774184073)) (node (lf 55528894341157) (lf 1728659) (lf 3449251) (lf 55528894341157)) (node (lf 1062946280693907620) (lf 123710025212065) (lf 98967589650476) (lf 1062946280693907620))) (node (node (lf 10805715085) (lf 1126004372998078618) (lf 140203773452463) (lf 15301640271)) (node (lf 88521223397517) (lf 1613893) (lf 9445881521099734106334) (lf 88521223397517)) (node (lf 125905692565637) (lf 1108007568553853078) (lf 12483354682) (lf 125905692565637)) (node (lf 11879702701) (lf 15772442787) (lf 105565196386356) (lf 11879702701)))) (node (node (node (lf 873787397950718084) (lf 12282405043) (lf 7047274597) (lf 105565599039546)) (node (lf 86321931657349) (lf 8389042221) (lf 2056371) (lf 138553766936676)) (node (lf 14966841503) (lf 1925315) (lf 3482023) (lf 14966841503)) (node (lf 15637717129) (lf 123709890977949) (lf 13087473688) (lf 15637717129))) (node (node (lf 1368199) (lf 1499191) (lf 68726792429645) (lf 125357211287616)) (node (lf 118207768879251) (lf 140200686117023) (lf 8523833451) (lf 118207768879251)) (node (lf 123708011454609) (lf 1712335) (lf 3318163) (lf 123708011454609)) (node (lf 1053944579064422562) (lf 123710025195735) (lf 10469531676) (lf 1053944579064422562))) (node (node (lf 9961593105864873607174) (lf 12953526455) (lf 139104127393965) (lf 647240)) (node (lf 828750302635278484) (lf 141300197744801) (lf 141304224768221) (lf 828750302635278484)) (node (lf 15369281699) (lf 14161584277) (lf 3391869) (lf 15369281699)) (node (lf 7449468967) (lf 1013431976714698912) (lf 13087637548) (lf 7449468967))) (node (node (lf 14026940553) (lf 4362559533) (lf 132507192107217) (lf 1966287)) (node (lf 121506572181645) (lf 1026932878448541828) (lf 9445881518900173848766) (lf 121506572181645)) (node (lf 56628540203047) (lf 712729) (lf 1105999) (lf 56628540203047)) (node (lf 16174686383) (lf 1062977070778040516) (lf 13893009460) (lf 16174686383)))) (node (node (node (lf 11074084997) (lf 12550856883) (lf 132506789404901) (lf 117660227125306)) (node (lf 10268876933) (lf 35738356244535) (lf 1126035161941164210) (lf 17047617662)) (node (lf 106113677910169) (lf 14832771277) (lf 3244303) (lf 106113677910169)) (node (lf 1044931881714614408) (lf 15101305037) (lf 117657945423896) (lf 1044931881714614408))) (node (node (lf 10268844169) (lf 105015642841239) (lf 139104127639781) (lf 139650862661696)) (node (lf 118209782145171) (lf 140200551866543) (lf 16980599019) (lf 118209782145171)) (node (lf 1335331) (lf 132506252353741) (lf 3424615) (lf 1335331)) (node (lf 97318390292645) (lf 140202699612375) (lf 13892812828) (lf 97318390292645))) (node (node (lf 1302663) (lf 106115288703129) (lf 1957999) (lf 15301640264)) (node (lf 102815008792731) (lf 1153027620231053472) (lf 140754468946140) (lf 102815008792731)) (node (lf 12148121765) (lf 14094467220) (lf 3383707) (lf 12148121765)) (node (lf 12819243183) (lf 1153045214430625952) (lf 123156845821996) (lf 12819243183))) (node (node (lf 7674638256168252833928) (lf 3959857181) (lf 9445818464107210014896) (lf 17047347326)) (node (lf 990878240020267148) (lf 4899528773) (lf 141304358904033) (lf 990878240020267148)) (node (lf 15503581351) (lf 14967087323) (lf 15033491552) (lf 15503581351)) (node (lf 16174686381) (lf 1062977070777794724) (lf 126455917625396) (lf 16174686381))))) (node (node (node (node (lf 1335429) (lf 16174817457) (lf 9076870068535266394310) (lf 105565330604086)) (node (lf 1220629) (lf 4362510381) (lf 1666398938913718322) (lf 138552827412566)) (node (lf 10805829783) (lf 1695949) (lf 141304224555201) (lf 10805829783)) (node (lf 12416508069) (lf 9224371956933029675162) (lf 17046757502) (lf 12416508069))) (node (node (lf 11074183301) (lf 1482805) (lf 7449960547) (lf 139650460008506)) (node (lf 12147925125) (lf 106115691405487) (lf 16577781943) (lf 12147925125)) (node (lf 123705863938201) (lf 15906611405) (lf 3408183) (lf 123705863938201)) (node (lf 102816082665643) (lf 139103322218653) (lf 138548666662936) (lf 102816082665643))) (node (node (lf 112711552966797) (lf 9076653869361651925142) (lf 132507057823917) (lf 14362894422)) (node (lf 7896026205551422750854) (lf 9371810785588751483038) (lf 17114816699) (lf 7896026205551422750854)) (node (lf 12013887651) (lf 12470404365078690807826) (lf 3375481) (lf 12013887651)) (node (lf 130303739125901) (lf 6510338141) (lf 16107405340) (lf 130303739125901))) (node (node (lf 927837191354318982) (lf 138001260044443) (lf 140203907735727) (lf 14362001487)) (node (lf 981886983952621714) (lf 1630403) (lf 1720444884832075838) (lf 981886983952621714)) (node (lf 15369281669) (lf 999917328870719638) (lf 11543830572) (lf 15369281669)) (node (lf 16040452263) (lf 15369789603) (lf 139649520484396) (lf 16040452263)))) (node (node (node (lf 1335443) (lf 3691421747) (lf 9076870068535266164902) (lf 123157516910646)) (node (lf 99516339626131) (lf 8389140525) (lf 2023603) (lf 138553498501216)) (node (lf 12819095707) (lf 1794255) (lf 3195139) (lf 12819095707)) (node (lf 11879637129) (lf 68725987057693) (lf 100065759117336) (lf 11879637129))) (node (node (lf 188423) (lf 828761849185206420) (lf 9224444023324234498218) (lf 13893107776)) (node (lf 30238650343447) (lf 106115691372703) (lf 8523849851) (lf 30238650343447)) (node (lf 106113677861009) (lf 647239) (lf 3195211) (lf 106113677861009)) (node (lf 129205167022243) (lf 139103053652125) (lf 100066027552796) (lf 129205167022243))) (node (node (lf 647185) (lf 106115288719541) (lf 139104127590605) (lf 1966275)) (node (lf 88520954929289) (lf 1441187619047604256) (lf 2072701) (lf 88520954929289)) (node (lf 10773132750418740527108) (lf 14698602707) (lf 3473785) (lf 10773132750418740527108)) (node (lf 1062946280693907596) (lf 141302345474257) (lf 100067101294636) (lf 1062946280693907596))) (node (node (lf 14026940557) (lf 1126004372998013082) (lf 9372026984762365821102) (lf 15302516836)) (node (lf 121506840682651) (lf 15369609413) (lf 9445881521099734106302) (lf 121506840682651)) (node (lf 125906229436549) (lf 9076798001593970114710) (lf 12886007872) (lf 125906229436549)) (node (lf 106114751783085) (lf 1876069) (lf 13087703092) (lf 106114751783085)))) (node (node (node (lf 4630814725) (lf 12550840499) (lf 57731273498697) (lf 13087752250)) (node (lf 99516339658901) (lf 8389042205) (lf 1859795) (lf 16108011622)) (node (lf 1318945) (lf 1925339) (lf 3547567) (lf 1318945)) (node (lf 15637881009) (lf 16980353243) (lf 10201137176) (lf 15637881009))) (node (node (lf 1630343) (lf 1396149973036711974) (lf 132507057873125) (lf 126456722931776)) (node (lf 100615985504407) (lf 105015911309487) (lf 8523833435) (lf 100615985504407)) (node (lf 7084274890716363292816) (lf 1695943) (lf 3391845) (lf 7084274890716363292816)) (node (lf 1417261) (lf 140202833862875) (lf 13087506460) (lf 1417261))) (node (node (lf 1302673) (lf 106115288719513) (lf 9298240007368016167116) (lf 1695816)) (node (lf 828746454143238280) (lf 869299194036617376) (lf 139105067180253) (lf 828746454143238280)) (node (lf 99517413499043) (lf 14832672917) (lf 3416479) (lf 99517413499043)) (node (lf 7449600047) (lf 1153045214564941984) (lf 11543314476) (lf 7449600047))) (node (node (lf 11879587985) (lf 4362559517) (lf 141303419347177) (lf 16912449615)) (node (lf 720662262378037388) (lf 56630687899719) (lf 141304359002353) (lf 720662262378037388)) (node (lf 12282290339) (lf 794697) (lf 1695879) (lf 12282290339)) (node (lf 132504104607919) (lf 1062977070778040484) (lf 117659824472116) (lf 132504104607919)))) (node (node (node (lf 13221568645) (lf 12282388643) (lf 15638257893) (lf 123157785346106)) (node (lf 12147957909) (lf 69823350956091) (lf 17114783975) (lf 139654889193596)) (node (lf 123705863954585) (lf 15906513101) (lf 3326223) (lf 123705863954585)) (node (lf 1044936279761125512) (lf 16980386013) (lf 123155503644696) (lf 1044936279761125512))) (node (node (lf 684626317392527492) (lf 100617327796375) (lf 130307900350637) (lf 1597512)) (node (lf 118209782210711) (lf 140200551866527) (lf 16980599003) (lf 118209782210711)) (node (lf 11208532131) (lf 132505178579089) (lf 3457383) (lf 11208532131)) (node (lf 97318390292621) (lf 8265145767599913156766) (lf 117658213859356) (lf 97318390292621))) (node (node (lf 1433735) (lf 12416622745) (lf 132507192090855) (lf 15435874376)) (node (lf 102814874558611) (lf 9445602264933327044768) (lf 139105000063196) (lf 102814874558611)) (node (lf 11611185285) (lf 120960373522580) (lf 3441023) (lf 11611185285)) (node (lf 11745452199) (lf 1859683) (lf 125355869110316) (lf 11745452199))) (node (node (lf 5570224147) (lf 8389091381) (lf 8892402629997261095088) (lf 123159664394326)) (node (lf 990879889489035404) (lf 647245) (lf 141304358904001) (lf 990879889489035404)) (node (lf 15503646887) (lf 14832853203) (lf 15301927012) (lf 15503646887)) (node (lf 106114751766673) (lf 1892455) (lf 16107601972) (lf 106114751766673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdc4350c3770cb1 0x19fc1b9865a8d47 0xebc18c467f8d46 0xc5400a46a38736) (w 0x10840bf81a0862b 0x1a9e13181ce8d4b 0x8ba354c39f09b1 0x16416246ab84be)) (q (w 0x2ac11c46ad80ae 0xe5c1d483188d5f 0x14b628b852c8d63 0x15428785530a35) (w 0x1574292450f8002 0x14ee2ae853a8d67 0x8ba35ac25b05b1 0x155c2aa46b782ca))) (q (q (w 0xe441ce83188aab 0x73c0a081b48d73 0x111c1fb46bb83a6 0x111c0b583f68d7b) (w 0x14642a384aa8d7f 0x50c0c145198a4a 0x154289851e8a4b 0x147e02181d28a27)) (q (w 0x1b062cb83750cb1 0xd6a361c0a50461 0xd92362c08d069a 0x145c29146c78692) (w 0x74c03784848a2f 0x14a2291c4470406 0xeb426f45298a9a 0x1b2e1a483688d93)))) (q (q (q (w 0x1b3608680850181 0x19822a5c54d0a95 0x15742ad46cf8846 0x14f62a6853c8ab7) (w 0x153610d80930459 0xd6a2aec34906d5 0xeb426e46d1873e 0x146c2a9852e8da7)) (q (w 0x8b228dc055060a 0x120a297c09f091e 0x1b3c32e4553840e 0x1b5609980d88d9f) (w 0x15b630b856d0029 0x8aa30bc08d0029 0x9842f646d7842e 0x81c2f146d984be))) (q (q (w 0x7f431c46db8ba6 0x66236dc6db03f2 0x1b760fc815d04b6 0x86c36fc08b0459) (w 0xf9c30b835c8dc3 0xd2c1ad4617892e 0x1b9622584da8dc7 0x1b9e14c82810c49)) (q (w 0x14da374c1530455 0x7cc03345378aae 0x7cc0bd81a08dd7 0x1bbe15682428ddb) (w 0x1bc60ee810900cd 0xab4379c48f0495 0x19a377c17b0dde 0xcac02446f58552))))) (q (q (q (q (w 0x8da37bc1cb039a 0x83c11446f9841e 0x5dc10f82488453 0x7e40ae81a28df7) (w 0x1bfe244826c8dfb 0x14542a74701848e 0x13ba28ac5390956 0xc8426c453988c6)) (q (w 0x55c118454f8646 0x1c161f183f48e07 0x52383c1e100cd 0x1792384c2250446) (w 0x732385c2870516 0x5ec033470d8352 0x1c4615282468e1f 0x4fe0d0813f0345))) (q (q (w 0x1c4e15982b500cd 0x1c5625e84bf0631 0x1c1a38bc1ed00cd 0x1c1e13682710212) (w 0xa9c37a4719820a 0x1c6e1a4835a8deb 0x9c238ec099075a 0xafc033471f8352)) (q (w 0xa3c2ee4721857a 0xadc13547238d1e 0x1c9e1f383f68e4b 0x1bf2394c4a9048d) (w 0x69c39246fd84b6 0x37415c826c8e4b 0x1c9639280670573 0x8e2372c5030dc9)))) (q (q (q (w 0x49c319472b8546 0xf841f9472d824a 0x1cc613082de8e5f 0x7de10581f700cd) (w 0xd7229cc4bb0a71 0xddc2dc4733813a 0x1cde0fa80668e6b 0xf4a39cc0b700cd)) (q (w 0x111435c8319076a 0x1cee241848508be 0x19c1dd80b906d1 0x1cec10481f50777) (w 0x16fc2c48349094a 0x16dc2b2837306f6 0x1cd42e084130b7a 0x171420d85c30b8e))) (q (q (w 0x1cee25585b90832 0x19c1da811f07ad 0x117c23283190d72 0x10240be83ba8d73) (w 0x16241a484a50d72 0xd041b9837b0b7e 0x16dc2b2873b067a 0x1cd42e084130b7a)) (q (w 0x106c2e183e30b8e 0x12ac2dc84190b8a 0x59c17983f88777 0xd6c1e583688d73) (w 0x1cee1a4808d016a 0x5e41fb84730811 0x1ae439d801502aa 0xdec2df8589094a)))))) (q (q (q (q (q (w 0x17141f183bb06e6 0x106c20c85c70b86 0x104c39a85c10b72 0xeee2db85650956) (w 0x1cc2239c34b06bd 0x392398c12f040a 0x11ca39dc0830706 0x107c0cd4473872e)) (q (w 0x1cfe05d82488e7b 0x1d060ef81430369 0x1a723a1c04703a5 0xfea348c6910a06) (w 0x5dc122474585de 0x1a8c22a84e08e8f 0x9f413d85cb0bce 0x662351c67d0ca6))) (q (q (w 0x2ec1b54749819e 0x1d3605e82488e97 0x8aa3a7c16b0461 0x1a723a8c16504b6) (w 0x5fc12247538a0a 0x39e08880e68eab 0xd6a3abc09f0459 0x194c3588759813e)) (q (w 0x12ec249867d097a 0x1d6e249835a8d63 0x1c5435886a30c05 0x130431386530cfa) (w 0x1002351c4bb097a 0xdec33246b187c2 0x1d761bd85a88e2b 0x12ec351875f8cca)))) (q (q (q (w 0x26413e85ca8d47 0x1d7425d84c10c4e 0x1d7625d86030cca 0x27c2d484bb0e29) (w 0x7bc03345a98eba 0x2b4287471583fe 0x126c1ae40ad815e 0x11dc28540af845e)) (q (w 0x1d761d6835a8a1f 0xc123b0c2170461 0xa2c31e43058a62 0x1d8e12d82328a63) (w 0xfa3b2c3290091 0x346038801b01a2 0xf023b3c1f905b1 0xd3e1b5836d069e))) (q (q (w 0x1362377c2550ddd 0x118c20347698892 0x48c07f476b893e 0x12bc27441238086) (w 0x1dbe0d481488edb 0x1dc60a881a90395 0x1dce1f183e508e1 0x1dd619d83350905)) (q (w 0x13ca3bbc03d01b5 0x1f2279c4f50912 0x193c18c44f5807a 0xb0416180668ef3) (w 0x1bae10286ea8ef7 0x19a3bec49309d9 0xd923bfc2af055a 0x9123c0c37f06fa))))) (q (q (q (q (w 0x2dc387478382f6 0xda2387c247048a 0x9841704785816a 0x1e2602180f68f0f) (w 0xe061c0838304d9 0xe0407b80450e11 0x125413443818706 0x98416b426984de)) (q (w 0xd9c246836c84df 0xcc01886d486cf 0x111c0b083fc86db 0x13fc231847c8dab) (w 0x1e2e0b881a08e13 0x16c23c6c2ab09e5 0x34a3c7c29704fe 0x111c1fe4791807a))) (q (q (w 0xc74193848087fb 0x13240d5826a8f27 0x73a3cbc21d0f2b 0x91a3ccc3270652) (w 0x13205fc4a9017e 0x13d406d83290042 0x52c114404d807a 0x7ec033479b810e)) (q (w 0x1e7e264826a8f3b 0x19a3d0c1a904d5 0x5220f8c20303e2 0x7ec38b420387ce) (w 0x1bc603b86f08e2f 0xb7a3d1c0870451 0x1b323d2c2b109fe 0x3cc39d46cd8066)))) (q (q (q (w 0x34601880d081e7 0xbea2d4c4bb0b51 0xcec23842fb85ce 0xbe617382f888e3) (w 0xf0a1dfc339077d 0xcec23743c38672 0xbd617282f488df 0x60a1e0c3390781)) (q (w 0x77c2924183806a 0x31601980c48a4b 0x31a060c0330181 0xcc06140c78066) (w 0xd0e19a83428187 0xfa1a2c3350689 0xcec3b9403f8062 0xb8e17183468e77))) (q (q (w 0x1caa1a3c2550dd9 0x86438146ed8422 0x1cae20a872e8e07 0x185a380c21d0e01) (w 0x18c38c461785d6 0x1c9610e87248e33 0x1c3a017c02f0159 0xc4c1c040ad84b2)) (q (w 0x628880008703 0xb8a02ac51d00a9 0x150c24342e38a66 0x14462a0853e890f) (w 0xb8a243c557090d 0x14d400042e38a8a 0xbae17580148003 0x52172c2e50029))))))) (q (q (q (q (q (q (w 0xba400a43098612 0xb9e173801485d3 0x52189c3130029 0x190c00a451d8c82) (w 0x14d631f80148a67 0x5229fc5d50029 0x192c00a45418ca6 0x15162db80148a87)) (q (w 0x522abc64d0029 0x17bc00a45b78c8e 0x17be31480148bab 0x52304c6090029) (w 0x194400a45958b2a 0x18fe32480148c53 0xc6200ac64f0029 0x2418c40118022))) (q (q (w 0x4e00983188013 0x14ca18cc5710631 0xcdc17d45338aee 0xbe619b82f885f7) (w 0xb9a292c0350a49 0x15d428e42e7806e 0xc662bb83188a3b 0x14fa29ac5730a69)) (q (w 0x161c2a0453f8ace 0x150e2bf85428a83 0x155a2a2c5650a89 0x15ec2db45578b02) (w 0x159e2b485d48acb 0x18222b8c56f0bdd 0x15842ca45758ad6 0x161e2c286288aff)))) (q (q (q (w 0x522bec57d0c7d 0x17438c40158b06 0x165601280488b07 0x126c11182e506bd) (w 0x38e07183128b6f 0x102e205848b081d 0xd7a207c20f0471 0x88c13845d58936)) (q (w 0x19c06e82688bdf 0x123c37f46098dea 0x7bc0ff86088c53 0xe601c807c83df) (w 0xaec304c4c704d5 0xc8c1af463f843a 0x88c1894641864e 0xf9424e4643844a))) (q (q (w 0xda425282fa8c8f 0xddc2cb464986ce 0x196a326c3790c97 0x193e326859f06f6) (w 0x1b041b9837b0b39 0x182c1bd858e8b3b 0x194e1b886688ca3 0x15fa32dc4cb070d)) (q (w 0x163a360c57d06f2 0x1bfe307858f86f2 0x1c3e32b83770cd5 0x166a329c6530cd5) (w 0x4238cc66b06f2 0x4a397c2250f2a 0x74a3b9c1a90f3e 0x115e179802b08ae))))) (q (q (q (q (w 0xa94137c1f904dd 0x1e9e02181ca8f3f 0x1ea613b828d0ba1 0x1ea42d582750b61) (w 0x4c00885448f53 0x4c008856c8f57 0x12f425f84550f5b 0x15fa3d7c4dd09c2)) (q (w 0x14fa3d8c0130022 0x223d9c0110026 0x138425e84bf08aa 0x8aa3d7c7af09ba) (w 0x1ede10c87b582ae 0x15c23d7c61b0f5d 0x1ee600980110012 0x4c00880090acd))) (q (q (w 0x10e422484bf0acf 0x1eee2fa84e109ba 0x1eca3dec0110a85 0x178c22487b38012) (w 0x112c27047bf8bb2 0x1eb600487ac8f83 0x15d23e1c3e10805 0x183400980090022)) (q (w 0x159e2fa85668f8b 0x1ee23d5c0090f55 0x10f426f47b98c5e 0x5a411947c7897a) (w 0x1f2e22e84088f93 0xcc6199833109c9 0x1d4a272c45109bd 0x13dc31c44fb89f6)))) (q (q (q (w 0x1a323a9c4fb0c7a 0x12723e6c5070a0a 0x1a323e7c2e905d6 0x1a4427cc4f909ee) (w 0x12f425f87b08d23 0x2842b647b18b36 0x8aa3e9c08f0fa3 0x159a3eac215049e)) (q (w 0x1ef23ebc4bd097e 0x19bc22480130012 0x19d43bc47bd8d26 0x1f66221844f0ef3) (w 0x115622584550ef1 0x1f6e3dc84490c71 0x13623dec7d90f79 0x243d847d98886))) (q (q (w 0x1ec625f84bd0b36 0x4c00480110b0d 0x86c2ba47dd8cf2 0x9e413f85ec8fbf) (w 0x86c10c87d08fc3 0x146a3e8c22b0466 0x13b23f1c5630b6a 0x147a3f2c4610986)) (q (w 0xf9c35f451f83fe 0x1fa610082e08fcf 0x15b43e9821b0459 0x16c43e8816902ae) (w 0xa3c14885eb0ba2 0x125c1ae456d8516 0x1f4e04f87608fa3 0x1fae10f822105c9)))))) (q (q (q (q (q (w 0x1fb625480bb0ab9 0x91412381810e71 0xbd2123c2570efe 0x1fbe1ad87398052) (w 0x1c423f8c1070181 0x57436b4711843a 0x82610487368fe7 0x9b239bc1430361)) (q (w 0x1e823fac22501be 0x77c39b47a18446 0x15b613c856c83bf 0x1cde14582790bd5) (w 0x1eb23fbc2f305c9 0x126c1ad47f98752 0x2ac1d886488ff7 0x1ffe1f1840c8ffb))) (q (q (w 0x2bc10d82190fed 0x5b418a47f7845e 0xe5c3fc480182b2 0x138425e87f98c36) (w 0x12fc26e480389b6 0x1ebc22087f8900b 0x81417047af9006 0x1372401c1290ff3)) (q (w 0xd62403c4bf072e 0xd243ac48098692 0x202e0ae822a8eb3 0xd3c24d8115017d) (w 0x3021a7c36706d6 0xdac1b281130102 0x203604f80ae86cf 0x19a407c1250f0d)))) (q (q (q (w 0xfa420448118232 0x96c0cd481388be 0x4a44084815840e 0xebc22484de9023) (w 0x206620e8704902f 0x14e627b849f0a71 0xd9240dc54b0955 0x41c06b481d8942)) (q (w 0x2dc06c481f81b6 0x1ebc2e8482184b2 0x91a411c2930f5f 0x141c4114247894e) (w 0x1892411c2890c2a 0x1862411c823052e 0x208e411861f06ee 0x1dfc03380b70495))) (q (q (w 0x92e130820503e6 0x1b7e10d825d0dbd 0xcec250877d06dd 0xb2a1b7c3370672) (w 0x522165c06300ca 0x1f720f2c1e103ca 0x154a3bec4c10996 0x1bcc12145538a0a)) (q (w 0x16f62de87aa8487 0x59c0aa82e70819 0x8843a646f387c6 0xa5c144863a8e9b) (w 0x1e760ee879c8f57 0x1ce0cd8073033d 0x362412c21f05cd 0x30a413c0d50036))))) (q (q (q (q (w 0xce427640c3821a 0x119c27748298676 0xa9416c482b8566 0xd6404982e4905b) (w 0x85c136482f86b6 0x86437448318982 0x54c0b185408dd3 0x20d60b381a29067)) (q (w 0x1d1a042c0850185 0x740d040c3843e 0xb0412247478336 0xd412442c182f6) (w 0xc8417a48378066 0xba2190c35d06b6 0x8ba41cc15302c6 0x20ee1a688390936))) (q (q (w 0x1f0a41ec0df01f9 0x5e42044417882e 0x7cc40847c387d6 0xd9241fc2d905b6) (w 0xebc27048418936 0x5ec15b8244875f 0xfc0cf42b7843a 0x2fc033407380e6)) (q (w 0xdc17c40bf8efe 0x1ffe20f87fe85f3 0x200e41f88030efd 0x91241fc4a90109) (w 0xfda421c2a5043a 0x3bc07248458916 0x714136807d065a 0x14015801d037a)))) (q (q (q (w 0xc6c1a240418082 0x4c0088540865b 0x6ac13848478cfa 0x31e40f80c69093) (w 0x212e04d8163045d 0x211e33e8009108d 0x3e402280df0a81 0xdc17d484d81fe)) (q (w 0x1656192859485f7 0x1eb23bec4c90ef9 0x17643d947ad8c36 0x213e28287c08f67) (w 0x206222ac44108a9 0x12a43a648198886 0x160e02b85828e9b 0x1d2a3dfc4550f7d))) (q (q (w 0x128c160474b8952 0x20ae27f882a8583 0x1bca2dbc2250b6d 0x88c3b946f3883e) (w 0x1f8e2dd87e28ee7 0x115a401c2551005 0xcec2054457804a 0xd243684851866e)) (q (w 0x115e17884568da3 0x13623c8c2610f21 0x1f441fa4853872e 0x196e070865a90ab) (w 0x1f7242bc0e101f9 0x1f2a42cc44d0876 0x1406047cb82e2 0x1b1c1b381130642)))))))) (q (q (q (q (q (q (q (w 0x5443b7485b8692 0x1f723b7c22307d6 0x1e1242ec445086e 0x10e43e2478586a2) (w 0x137426d88170736 0xe6c26e48178a0a 0x141422484390f8a 0x58c119485f8982)) (q (w 0x132c070826c90c3 0x21960d381ca90c7 0x17ba433c43707ed 0x26437f45ef8992) (w 0x9ac0d7857490d3 0x4942c741af8fea 0x182a435c12d0c1e 0x182e284860f06ee))) (q (q (w 0x182c1d0880f0dfd 0x8643ef460b840e 0x21b621c84e08fbf 0x1bfa437c20705b9) (w 0x941b0487184c2 0x12e30580ff0096 0x3fc025832506c1 0x81c16b404b8c16)) (q (w 0x21a6284886890e7 0x12c103887585c2 0xa5412d85e890ef 0x141442f84e090f3) (w 0x21e4309485f8c16 0x217e43b85cf10be 0x217c30282830b9d 0x1f1425f881690bf)))) (q (q (q (w 0x184c270886d0892 0x182c025886910be 0x112440287c48097 0x182c28284e110da) (w 0x184c14a85ce900b 0x21d412d85e9100a 0x163a402c04b0416 0x13240d7458f81b6)) (q (w 0x163a0d7c0e10f8a 0x3fc307806b10e2 0x163e025860b100a 0x1bc2c7850907b9) (w 0x12c305880501fe 0x1143ef822c8097 0x25c37f458f81fe 0x96c3f485090b1e))) (q (q (w 0x17a22c7c60b0096 0x213c309858f04fe 0x163e302860b0096 0x384226843b0f89) (w 0x1bd402180fb0d4e 0x804305856b0c1a 0x15d22f4c58f0096 0x3fc05180910ee2)) (q (w 0x15d40d482688c0b 0x15d6022809101e2 0x15d407c85b7035d 0x15ac3028047008a) (w 0x12c100858f0bd2 0x11f2025c86b0c16 0x20aa0d7c483063e 0xa9c134456b892a))))) (q (q (q (q (w 0x163e15586088aeb 0x1c7a025c04b0c21 0x16de07084cb0c86 0x8da2f4c2170459) (w 0xc9c26e46058546 0x114c009460989b6 0x79408780668c17 0x11c00983ed0bde)) (q (w 0x88c0a887710f4e 0x6a400680070b6e 0x7a40e4842e8c1f 0x43c39282c903ca) (w 0x1c841f685ef0992 0x11c02180130dea 0x3400385b70446 0x10fc30541c98352))) (q (q (w 0x17bc1d5801283cb 0x3400385b701f6 0x114c3a243ed8352 0x1304369415982b2) (w 0x34378860e885f 0x43c3ce8770887f 0x724006843f07da 0x10c40a583f28393)) (q (w 0x1dc21f6c1cf0396 0x11c06e800d0e2e 0x16dc0e4877304d2 0x7260d4800d000e) (w 0x116221fc1790edd 0x1ba2229c15502a2 0x9e430d45b784b6 0x182e13f86788bdf)))) (q (q (q (w 0x1b7423b80d10fd1 0x183e40a825b0ec6 0x146610885190c09 0x182e305860f0be9) (w 0x19c4308c42110a1 0x17bc305862e8dff 0x6d40d981410286 0x19e403283110c36)) (q (w 0x6d61c785bc8287 0xc1c09981250cd6 0x6d22f7c30f0622 0xf64131866b01f6) (w 0xcd419c830705ba 0x6d61c4830f0622 0xa442fa86c30b79 0xc3c18883070516))) (q (q (w 0x125c1b286528c17 0xce424f84fd0ed6 0xf1c3b64337866e 0x1b0a1e3c5290abe) (w 0x1be411b85f5041a 0xc1c1c785bd078e 0x182a106c30f0622 0xf1e14585f5042e)) (q (w 0x19ac28485298c5e 0x83625784d3041a 0x3fc06f80a30a65 0x17bc38c465381f6) (w 0x19ac1c785bd0ca6 0x834150862f0a12 0xc4418384d30712 0x12bc4288171061e)))))) (q (q (q (q (q (w 0xcd424183370cfa 0x195a106c4210676 0x15642a584ab0836 0x7140e081c7041a) (w 0xc1c1f7845b0352 0x19d40a184310622 0x83630686790ce2 0x111c20e81df10a1)) (q (w 0x5fc42843378622 0xcdc337820d0842 0x20b2106c6750ce2 0x874305862f04aa) (w 0xce419d878c866f 0x16f4096870e871f 0x15542698297036a 0x183c2fa84ab0a92))) (q (q (w 0xc1c1c7867d095e 0x104c0e3830f0622 0x11dc1ff83370a4a 0x14a421881c50382) (w 0x19d40e28143041a 0x14a40a141b58cf2 0x1c3a0a1c679038a 0x1dd40a181c58a12)) (q (w 0x50e33a81c1036a 0x6d621182070ee9 0xa3c31741c1838a 0x176422d81c18382) (w 0xc4418386790286 0x29407241438cea 0x19a20e3c30f00c6 0xb2427b836f06ea)))) (q (q (q (w 0x166c06081c704da 0x8ac118825104be 0x14dc395814d0bea 0x18c20a84ab0a92) (w 0x3c260843100ca 0x30619a833b0aa6 0x5340e3c5150e55 0xdbe1bd859a841b)) (q (w 0x17d4115838f84be 0x3042098657041a 0x51c0a086ff0862 0x1ef40d981b103be) (w 0xc440a184550f7e 0x30633a830f00ca 0x5340a0c51507e5 0x137427b82c88287))) (q (q (w 0x8c411580f304a2 0x5020a3c06500c6 0x9ac13881470296 0x10540a185f5042e) (w 0x71a0a0c4c107c2 0x51e0a68143882a 0x137412d80f30459 0x85c13881410a0a)) (q (w 0x18c26081470bea 0x1b7c1b740f38862 0x96c11581630a66 0x20a416541418b6e) (w 0x1ad40a0848f042a 0x195c30d827b0bea 0x92404085328283 0x8ac11682cb02c6))))) (q (q (q (q (w 0x51e2db825b0d6a 0x51c0d9c27b0be9 0x50424a84890976 0x51e28282070c36) (w 0x71e30d82750c5d 0x83625d84f71051 0x71a165c5030e1d 0xc443de80f3028e)) (q (w 0x184433880c1061e 0x59440a41478cea 0x70433c43f38846 0x1764188830708b6) (w 0x51e2ec8675028e 0x108433880f3038d 0x85c3d641c1859a 0x1dd40c282750456))) (q (q (w 0xc3c18883070382 0x6440c687748383 0x71e14385f4831b 0xc1c1f7845b0382) (w 0x7060c685d90622 0x19bc3de828f10b9 0x30418783110382 0x70633a81470bb2)) (q (w 0x6cc11584950281 0x62c33880f30c36 0x120c337845b0842 0x7043178207036a) (w 0xcd4183833b031a 0x176406086750622 0x27c3fb40f3828e 0x15dc1bd859b0283)))) (q (q (q (w 0x116c32b838f02ca 0x51e1888307099e 0x3cc0a382cb0cf1 0x71431781c70cea) (w 0x3ce33a85d901e6 0x1fca0a3c28b0c5d 0x9a426382c904a2 0x85c032806304e2)) (q (w 0x85c0ae86c28367 0x39437e81b2836b 0x6d437b80050032 0xc3c031805b0396) (w 0x2943b1406382ba 0xa1413c85bd0c5e 0xc1c0ae80630c36 0x11dc0fe830f0622))) (q (q (w 0x1c3c284814680c7 0x3cc187845510b2 0x18c2fa41478cea 0x115442c80c1028e) (w 0x18e33a80f3061e 0x60a0a3c2150455 0x63403281470dd2 0xcd424184210316)) (q (w 0x105a0a3c1fd0676 0x14dc28883f105fa 0x6d61f085270a56 0xa6c30582d90c5d) (w 0x60c0a281b50df2 0x6340b880650c1a 0x1084338818b0826 0xcec19a84830cae))))))) (q (q (q (q (q (q (w 0xcdc3d6406583fa 0xc3c188830704fe 0x62c0a385f500ca 0xcd419d80630906) (w 0x115442c81fd0862 0x3cc223866f061e 0xa2c2fa40638cea 0x1424130871880cb)) (q (w 0x115442c828b0c5e 0x18c23b819b061e 0x52c33a80f303fa 0x6cc0788760828b) (w 0x205431782790f5a 0x6437b81450bea 0xc441838477033a 0xc3c22a885900b6))) (q (q (w 0x7f40a581cb00c6 0x66060867501e6 0xc1c13c83c70f59 0xdba02dc30f0622) (w 0x17d414b85bd101e 0x195c02d862f0c1e 0xc1c0a1814b0032 0x19c40fe84310622)) (q (w 0x18c223866f0c22 0x3cc187845510b2 0x84430240198cea 0x18e0ae876280b7) (w 0x18bc10381c50901 0x6433a83350676 0x2843da85328183 0x195a047c22d011e)))) (q (q (q (w 0x16f4047825f06de 0x9e43d682170522 0xc4418783070182 0x19f427e84f2811f) (w 0xce419d829b0542 0xa3c04785d88143 0x19606080650182 0x1d82047c4a30419)) (q (w 0x130437240f182ba 0xa3413b85d90f5a 0x45c1ec83a70b7a 0x12ac2a8852d059e) (w 0xce4183860d0142 0x12040f5830f0622 0x6419d86750a06 0xe9c2de40a1866a))) (q (q (w 0xb3c08b827707b2 0xcd419c8307053e 0x136a079c30f0622 0x3cc3d681458982) (w 0x19f425585510a5a 0xc4418380a1011e 0x12040f58413061e 0x6419d86750a06)) (q (w 0x19433c870f066a 0xb2c23d408f8182 0x19d419d83350032 0x94c1164019811e) (w 0x2cc124408f842a 0x6403286788143 0x19604b82328033 0xba2060c09b0465))))) (q (q (q (q (w 0x25c04740f3869a 0x91441f8242811f 0x4290814e828f 0x53e0b180c08003) (w 0x9220c6c12504dd 0xea42de419b843a 0x1f720cec3ad072e 0x6ce2e483ab0732)) (q (w 0x6d603a807b0341 0xd641ad854f0e71 0xd64014835a8383 0x71e379873c838b) (w 0xeb40ce81ab0b55 0x836298869e83d7 0x1eac2e4828b0b65 0x28c1788360848b))) (q (q (w 0x18ec14a85d28493 0x9c07f42758e16 0xa7e02381cb0f32 0xb2e2f382950d3d) (w 0xbf634c828b0c6d 0x1bd2033c01900cd 0x6439243078032 0xc4600c8706861f)) (q (w 0x7c20fbc01903ed 0x6405641f18032 0xcd600c8712815b 0x1dea19bc0190e41) (w 0x6437843398032 0xdbe00c877e8677 0x7ba009c0190025 0x6438a41ef8032)))) (q (q (q (w 0xe9e00c872e871f 0x22008c0190021 0x6410440098032 0x91e00c82468413) (w 0xd3a1e3c0191021 0x64401434f8032 0x2fe00c80be882f 0x722125c0190495)) (q (w 0x640f241c98032 0x6600c86ea83cb 0x11de2d484d50eb5 0x13560b083e30d79) (w 0x14461a4885b06d5 0x102228ac3a90f71 0xd4121452188c6 0xdc1b545258066))) (q (q (w 0x10e43ed45278066 0x87424e45298c72 0x14c600985348a57 0x2a2295c4c70a55) (w 0xeac12445338102 0x154e1f3849c8493 0x4400980090aad 0x4400982e48aef)) (q (w 0x166e17982ef0632 0x4400480130af9 0x4400985648b53 0x88441245d98012) (w 0x17d62cd83f88bdf 0x932302c19d0365 0x16a2126c2bb043a 0x1d1c2f742bb8752)))))) (q (q (q (q (q (w 0x103624c817f081a 0x16ca305c43d07f5 0x1892306c61504fa 0x12c2d7460f84e6) (w 0xa2413985b08097 0x18ea306c60d0c23 0xa2c30a460f8c1e 0x183e113860f0fc2)) (q (w 0x15c2208c2f90821 0x9c0cc40898112 0xec41380d70676 0x18be323859a8c37) (w 0x191e41b83390159 0x11ec03dc07b08f9 0xe061c0865a8ca7 0x2400880130a85))) (q (q (w 0x2e401e80668caf 0x15fa32dc0d501b6 0xef427646698022 0x7c19043bd898a) (w 0x4bc08e80668cd7 0xbcc0b683fa8cdf 0x19c60bf824a82db 0x90a33ac2f30e65)) (q (w 0x4a33cc25902fe 0x19a233ec4c3098a 0xc82334c0090026 0x180235ec22f02c6) (w 0x1732361c7370c1e 0x1b963858601051e 0x137426f844b0a19 0x1bc601d80148dd7)))) (q (q (q (w 0x16aa379c1690af9 0x11242b346f58512 0x37c3c480668acf 0xbdc2dc46ff8016) (w 0x171c22585aa8e0f 0x1c3e209878a8e17 0x1c4e0a981630ac9 0x1c560a981630ae1)) (q (w 0x1c5e0a981630af9 0x1c662fb82890b7d 0x1d2a38fc77d0621 0x1c8624d85ef8bde) (w 0xd3a28ac3970a29 0x66c163434f8176 0xd402e805f0a4a 0xd3c33f40358066))) (q (q (w 0x1d7202ec25905f6 0xc406b405f8132 0xb1e04685648337 0x17602e84a90cfd) (w 0x19e437d861b05cd 0x96405d834f0e9a 0xd433f817f094e 0xd602e8259094e)) (q (w 0x35a02ec3710c61 0xd721a7c08b0166 0xcc0a9883905ca 0x27c06b822f1096) (w 0xc821a7c34f0df7 0x8bc0a9816501e6 0x3ce01d8031013e 0xd3e10a8259069e))))) (q (q (q (q (w 0xd72392c3770cc9 0x512397c3210056 0x12b4273445188a2 0x1cde08482c88e67) (w 0xbd2044c0950111 0x13043754095804a 0xaee1cb82ba8e73 0x1c3239ec48f1081)) (q (w 0x2124008470d82ae 0x1f223a2c22501be 0x43c07247478136 0x1d2e1cb859a821f) (w 0x1d362f282790ba1 0x9c23aec21905c9 0x22087c26b021e 0xba413582490356))) (q (q (w 0x126c249834b069a 0x1ff427442498392 0x8cc2a686f284e3 0x7b443246f38e06) (w 0xd4405a86488e07 0x1dbe0b088448ed7 0x1ba4370814f0ae1 0x1ac620a86b08ee7)) (q (w 0x36c40f80770275 0x18741d687388277 0xe9a38cc7190bb6 0x151402c80570592) (w 0x73c0a8815f0eca 0x51428681fd039a 0xea40f5819d0882 0x183426086eb072e)))) (q (q (q (w 0xdc438c41eb8b56 0xa1c13981eb0e3a 0xd611380350512 0x17c20f5c7ef1011) (w 0xd601a82c986ee 0xec07980b50eb9 0x27c06d80d50062 0x59435e403184be)) (q (w 0x42c1e04441845e 0x1c66005876a8d7b 0x3ce12f80f30df5 0x66417d84050345) (w 0xb9406781630276 0x86439e83690a4e 0x1af438c80f3091e 0xd741ad83970062))) (q (q (w 0x97c04f83490e3a 0x198a018c0350cfe 0xc4145803586ee 0x149c17240318592) (w 0x15343748163091e 0xd241ae8233045a 0x15b2067c25f013e 0x58c2c3413b8bd2)) (q (w 0x4ec119854d0dd2 0x33e067867e880b 0xddc31540318062 0x15f2018c0310a4f) (w 0x85c37486e11096 0x182e1f2860a8adb 0x8ba33fc6e10af9 0x15b2045c21b0116))))))))) (q (q (q (q (q (q (q (q (w 0x1c5c119456d84be 0x97c04b86e10d7b 0x17741d686ea8df7 0x18cc14482870b82) (w 0x187a375c0310982 0xc431986eb04e6 0x27c37987a88dd7 0x15b437d863304be)) (q (w 0x15b601886eb0bf2 0x15b4347828b0c65 0x33c2fc456d8062 0x1502018c0310ada) (w 0x1ba437088330182 0xecc27440cf84be 0x58c2bf43b3896e 0x112427044b782a6))) (q (q (w 0x854128880a8adb 0x58c0a980148dd7 0x1e4c0f186ba8de7 0xda2194c7990652) (w 0x1afa35dc351017a 0x8aa35fc74f0932 0x56c39346fb82d6 0x16c3e584e68e33)) (q (w 0x14fa02dc6b30ab6 0x14fe0ae815302c6 0x1512393c4a70ea9 0x574032473982c6) (w 0x1d562e185df0e9f 0x13623aec1530b0d 0x132400847658746 0xe541d287458e8a)))) (q (q (q (w 0x1dae26587f4874b 0xe9606f83a501f1 0x1dd625e84bf0b79 0x1dee00880090a61) (w 0x5123bfc44f0f65 0x12a439f47898896 0x1e2e40d855e8e7f 0x16c43a7c25f0e9d)) (q (w 0xb3413c86c30e9a 0x25619280948d87 0x1923a6c44b10b1 0x128c126406584ba) (w 0x11de23b86a2849b 0xaea1dec4a10779 0x12a435d42bb873e 0x5661f381588d77))) (q (q (w 0x14aa3c6c12f0f21 0x107426a452b8946 0xae610e82b889ab 0x10323c8c2530dc1) (w 0x129c338440d891e 0x191e12c86468ce3 0x1d523b9c25f0ee5 0x724426475584be)) (q (w 0x186e001861a8f27 0x1b0a3ccc25f0ead 0x15c02046c38522 0xc7418f84e08083) (w 0x1bee10b86fa8f3b 0x1b0a323c4a30c8d 0xc2c02046c3851e 0x183630685ac8083))))) (q (q (q (q (w 0x8ca3d5c6e90a89 0x4c3e747ad8a7e 0x77c12147b58012 0x1ca20efc6eb04a2) (w 0x20c18a472984a2 0x8b43748525004e 0x20c412881df0456 0x20e260821704d6)) (q (w 0x149405e80270f9d 0x12a4115822d0dd2 0x169a05ec2510e52 0x1d720efc6870176) (w 0x105432e422b82c6 0x5bc117422d8832 0x24c2bf416f8136 0xec1904729814e))) (q (q (w 0xeac1cc87448ebb 0x1f2622487b08f8b 0x1f2e04880a30afd 0x132c3e7c59b06b1) (w 0x4a3edc4930992 0xd8404e82e902b2 0xb923efc34b0b36 0x140c3ec47e18056)) (q (w 0x1ff626084e48fdf 0x219a26fc4c109bd 0x24c00a480387ca 0x2441724805814e) (w 0x20ba407c359038a 0x2541b04811838a 0x12e413886ec902b 0x15f2138c55b0d66)))) (q (q (q (w 0x3fa376c0910146 0x203c1ad48178146 0x206e265859a901f 0x1f3a40fc4bd0575) (w 0x1f3e24984bd097e 0x209624b83eb1021 0x8e40ba8173005d 0x2dc072402f846e)) (q (w 0x1ba404d80e30106 0x23c2f488310f22 0x15fa047c2530a4a 0x13820b9c00b0006) (w 0x18020bac4dd0f92 0x1d1211bc2910512 0x1c7a292c83d008e 0x3f407c80470086))) (q (q (w 0x1c7e0a982308bd3 0xcc619884af0ced 0x146e32285790a35 0x146a2bcc15d0461) (w 0x218c004451b8cce 0xc6400887b48c8b 0xcfc02087428f23 0x19c431874d03e2)) (q (w 0x9b406e826b034e 0x153c2278704867f 0x16a421c868c8a9f 0x1d9622487648e0b) (w 0x11543df84390bc5 0x610980008f6b 0x84e07e806d01f1 0xfea357c6b30d5d)))))) (q (q (q (q (q (w 0x9e42d841e583ca 0x1c623e4c2910f7f 0xa1c2d64197832e 0x1bd42e64719851a) (w 0x1bac2d546f58e32 0x2f404280829053 0x72a041c21d04da 0x11401684570356)) (q (w 0x2161cc8856805b 0x115205ec54d0a7d 0x11560a284dd072e 0x1672222c4450909) (w 0xdd42df44578192 0x20ae064864e8a7f 0x100a416c37b0cc1 0x103a17bc2f70832))) (q (q (w 0x108c0d141018202 0xcc0cd440382ca 0x31e06380d68337 0xd6205ec0bd0fa9) (w 0x130426e40d7873e 0x20be1bd862a8fab 0x164a418c3750c61 0x127c290482f905e)) (q (w 0xde42c945218842 0x85412886b69067 0xf1c0d385748d6f 0x20de3e787d88aeb) (w 0xd2424e82191021 0x7242c5483d894a 0x2106264849c907f 0x10ce258843309a5)))) (q (q (q (w 0x206a00fc01f018d 0xa8c13844b18992 0x190400482f484e3 0x124c25f84bd06be) (w 0x1e4624687909037 0x4417282e906b1 0xc6618c80130012 0x15bc2b4828b0b09)) (q (w 0x211607282688b0b 0x32e06580810fe1 0x3f42f480450c85 0x1400f45e981c2) (w 0xb8200fc32106ba 0x4bc1834321825e 0xdaa3f8c2e105b2 0x1c9a1a8c351016a))) (q (q (w 0x39a393c421081a 0x37c2b840e7870a 0x72407f80f9008a 0x183c13a81c90112) (w 0x5c000802e8113 0x1524359853707e2 0xf840a184ab0a8e 0xdec32f4001882a)) (q (w 0xbe1bb865e802f 0x125c1a681e505d1 0x15c62ba80fa83cb 0x205a424c5030d2d) (w 0x2441d24817808a 0xe840e488170aae 0x17842e28621025a 0xa5414b827f05fa))))) (q (q (q (q (w 0xd540f243a58d32 0x5c2d141e58696 0x621aac09f002f 0x171617082db055e) (w 0x20e04784c10105 0x23e0de81d90361 0x58c0d8c0a70465 0x6f62a686e90aae)) (q (w 0x134a0ecc2170ea1 0x6f21c5c4b30716 0x126c07941bd84b6 0x3ce1cf86c506b6) (w 0x1a0c07983750b45 0x18dc13c86990da2 0xbc3458355037a 0xdec2d140f38c42))) (q (q (w 0x3cc10b865f0f32 0x6f610b879881e7 0x191a1aac03b1069 0x128c398866f0ad6) (w 0x95410384ff0f4a 0x155e13087f08967 0xb6c170820b060d 0xb6c0ff83068b47)) (q (w 0x3ac2ba41ff85c2 0x191e1ab80da81d7 0x188407982730bf9 0x1a0e1a581c08cbf) (w 0x1d943f784390aee 0x1a2c26086a9073e 0x212434b865f005e 0xbf22bbc02f0d16)))) (q (q (q (w 0x15dc07985fd059a 0x178413d862085fb 0xb6c00c81f90552 0x3cc2fe858105c2) (w 0x984017868b0266 0x141c00b82fd0c6e 0xbc34582fd0c6e 0x1a2c07985fd074a)) (q (w 0x97c0cd4017805e 0xddc2b9402f813e 0xc00580f38afa 0x141c2b7419b801a) (w 0x15142b4828909ba 0x1b4438e809f0912 0xdec2bd85610aba 0x66c1cf857306e6))) (q (q (w 0x3400180330016 0x9841b64033806e 0xbe01780330b0a 0xbc0b9837b0ae5) (w 0xc00580f3001a 0x7e416e4003801a 0x3620e80168017 0xbea017c6a5002d)) (q (w 0xffc212403387fe 0x3ce1ff8470806f 0x5a0b9c3e3002d 0x118c00b419b87d2) (w 0xbf6203801685f7 0x5a1b6c409002d 0xffc0c143a58816 0xf8e25380168307))))))) (q (q (q (q (q (q (w 0x5a1f4c41f002d 0x129400b43ff8842 0x102624f8016880f 0x5a0bfc17f002d) (w 0x117c00b43eb87d6 0x107623480168817 0x5a20fc46d002d 0x5e400b442188ca)) (q (w 0x5f60be801682f3 0x5a0c0c181002d 0x91c00b44258e12 0x117e40c8016848f) (w 0x5a231c539002d 0x1ffc00b44659026 0x10fe21f801688d3 0x5a0e3c1c7002d))) (q (q (w 0x19e400b44118822 0x11c626a801688db 0x5a206c40d002d 0x1f0c00b449f8ce2) (w 0x129e4128016894b 0x5a02dc05b002d 0x148400b44d58a9e 0x148639380168a0f)) (q (w 0x1b0200bc83d002d 0xc17282e901ae 0xaec18c40d78192 0x14d22a7c3c50a73) (w 0x153c018456186f6 0xc24189831509c6 0xc2b0857f059a 0x15a602586068a9f)))) (q (q (q (w 0x99c132804100cd 0xa7c0e986a7034e 0x11406e80ef071e 0x3be001831d064e) (w 0x99e34283730cc1 0x622b7c3770cc1 0xc03340198006 0x15ce001861680cf)) (q (w 0xc3a183c003060d 0xc188430f8006 0x7de00181f68623 0x2b20f8c00303e1) (w 0xc19a40ad8006 0xcde0018336866b 0xcea19cc0030671 0xc1b7433b8006))) (q (q (w 0x15de001864886df 0x7ba184c0030611 0xc17441ef8006 0xc56001831485d3) (w 0xbaa189c0030625 0xc17242eb8006 0xe3e001838e85cb 0x38a2bdc0030c85)) (q (w 0xc3fb40e38006 0x82600182088b03 0x2002123c003048d 0xc3f545858006) (w 0xf1e00183c68bc3 0x20e205fc003017d 0xc12545fd8006 0x50600181408497))))) (q (q (q (q (w 0x19ba30bc0030cb5 0xc1c046218006 0x127e001849e8703 0x92231bc0031075) (w 0xc40842498006 0x192600187de8c87 0x203a253c003094d 0xc19f465b8006)) (q (w 0x197e00187f0867f 0x9c2337c0030fc1 0xc00b42718006 0x15d60018574802f) (w 0x15c22f4c0030bd1 0xc0f245718006 0x12ce00184b283cb 0x168a2abc0030aad))) (q (q (w 0xc0ff45a38006 0x3ae00180ea83ff 0x171220bc003082d 0x20b42d240038006) (w 0xea41cb87788b8b 0x19e61bb87cc8ce3 0x1a343e6839f0fa9 0xd24203849c8d17)) (q (w 0x18e42b7868a8d2f 0x6a40e4810e8adf 0x7e43b8468b801e 0x197c08e838e8d33) (w 0x1dc03341ff83fe 0x76e16d81db020e 0x90a352c0b700cd 0x9841698019016e)))) (q (q (q (w 0xb84105836e85a7 0x12ca105c25705b6 0xf41b744b38562 0xab431045218a42) (w 0x362353c20b05b2 0xc1c13646a9807a 0x77419c82c48d83 0x11f43298115066e)) (q (w 0xbec1ff84ef09da 0xce6018864e858b 0x170430f84c10d91 0x194e225828904e6) (w 0x1a3432982870bb9 0x207c26d46538d1e 0x1b46282844b109e 0x1a32384c0330fd9))) (q (q (w 0x1a3c32986330da2 0x12f415d83588da3 0x14143b442bb8926 0x1ac03a84f48e3b) (w 0xab41b7813f0c42 0x9840bb80c30496 0xaec38e868c8187 0x1c1426c42ad8c66)) (q (w 0x18cc15d82ad0f9a 0xeb414985c0855b 0x252156c5dd055a 0x26439680ff0f8e) (w 0x177414985c1075a 0x9f430f42bb855a 0x1f341d781450b82 0xab415d85a90646)))))) (q (q (q (q (q (w 0x1b44329868f0c66 0x1f3426e41458c9e 0x5143198397097e 0x6c20a2c68f0ca6) (w 0xab62a6857d0e2e 0x5142fc809b0cfd 0xe961ff83a48577 0x1ba437082bb0d79)) (q (w 0x193c0a285f904be 0x94c10a816e828b 0x94e08e81f682df 0x3742b842bb8d4e) (w 0x6fe0f7838f037e 0xebe2e081c90dd9 0x98c2be815f0f4d 0x10c1d780f70dfe))) (q (q (w 0x4a415482a70392 0xbaa1d7c5c1060e 0xa540a242eb87ce 0xa640a244f58bba) (w 0x153438b457d8bba 0x15f42e0825d00ca 0xc627a85f90062 0xaac03287f50e2d)) (q (w 0x187c2e08633098e 0x133c14182990e46 0x13d42fc85dd028a 0x81c32f40318062) (w 0x13d6097877680cb 0x8ba018c0310c9d 0x15f610c815304b6 0x141e1f581790a0d)))) (q (q (q (w 0x2822d4c3e31085 0x1b0c2cf40a18442 0x17760a284cf1056 0x1f4a329c28b0289) (w 0xc432985f902ba 0x167e2ee882b0b3e 0x84e109831101f1 0x17e41d7827f0c3d)) (q (w 0x7e40a2874f031a 0xc42cf863301d2 0x78c23e43118c9e 0x5842238423039a) (w 0xc4414b85c083c7 0x41438043af828a 0x96c15645dd820e 0x167c31983af0bf2))) (q (q (w 0x1bf428782e0855b 0x1ac14b85f904b6 0x163c0e686f700da 0x1a640a881a90446) (w 0x51426782ad000e 0xc42cf863303f2 0x2f2018c3110b82 0xa1430f406b836e)) (q (w 0xc442e081450062 0x2f60fc86b48063 0x1bba017c521005d 0x516310817b0e92) (w 0x7b60fd81ed00cd 0x4641e3838f10c9 0x7be0f781ca83f7 0xd7a156c3790b11))))) (q (q (q (q (w 0x124c3be83ab05e2 0xa8c02d42f18146 0x724124865a80b7 0xcbc19984008493) (w 0xc461bd86548547 0x16ea197c3770ca9 0x18b41a4805f0512 0xccc14586768667)) (q (w 0x4cc17043338c5a 0xccc284820704c2 0xdec1b985990cce 0xcce33983770062) (w 0xebe28282070aad 0x4c00880090a39 0x13dc28183388803 0x4b609680308673))) (q (q (w 0xc2280c5010061 0xe7c01845038a06 0x14262848030873f 0xc2095c12b0061) (w 0xe840184127824e 0x13f627e80308743 0xc21d1c3a30061 0xcf4018439d873a)) (q (w 0xf2e1e58030867b 0xc21dcc3b90061 0xf2401843b7876e 0xf361e680308793) (w 0xc21a0c3410061 0x4cc01843cf879e 0xe461c880308267 0xc21e8c3d10061)))) (q (q (q (w 0xe5401843938726 0xed61da8030872b 0xc2090c1210061 0x46c018411f823e) (w 0x4d609a80308237 0xc2098c1310061 0xf4c01843dd87ba 0xf5e1eb803087a7)) (q (w 0xc21ecc3d90061 0xf6c01843d587aa 0xefe1e283be8063 0xd0a1e0c3c50781) (w 0xf142864343878a 0x4e61e2813887b7 0xce21e2c3c50a15 0x108c36a43398a0a))) (q (q (w 0xe12a80028a17 0x177227ac26109e9 0x93c035450d8212 0x95e12b82ba80d7) (w 0x512017c261005d 0xe7c26e414584c2 0x143e1dc84ec8577 0x146c1a4839f0c85)) (q (w 0x144027837306ee 0xc0c18082ff00a6 0x54c290c3330be6 0x155e32a83330be6) (w 0x167e1bd809f0b31 0x155c19985f30462 0x86429045578caa 0x19542ab83330be6)))))))) (q (q (q (q (q (q (q (w 0x155e1b986548a43 0x11d40e0848d09d9 0x11d61cf83d30886 0x58c04dc09b0ec5) (w 0xe8e1d184e08b77 0xf4a188c3110b31 0xf4a2e0c3d700f2 0x7aa2eec33d073a)) (q (w 0xcc433d41eb8692 0x10042a387e50ab6 0x101c0f583910956 0x14402783730a36) (w 0xc0c18082ff00a6 0x19cc20d85210bba 0x2072200c6550cda 0xdcc019851b0692))) (q (q (w 0x157c198867b0caa 0x13c20a82a30a7a 0xc0417f805300a2 0x10041f085210606) (w 0x97c18842a38cda 0x2d40ad851c8803 0xd242bb86750282 0xdcc1bd851b0b32)) (q (w 0xbfc0298051009e 0xccc2f983030602 0xccc2f984010caa 0x1662027c2a30caa) (w 0x167c2c0405186f6 0x14e19985f302ca 0xccc2f9825f00a1 0x1e2c198405180a6)))) (q (q (q (w 0x14432a40538a42 0x5062ab866680a3 0x5041dc80530cf5 0x106c32a404f809e) (w 0x13e028866d009e 0x1462f983330ca9 0xc4404f825f0275 0x18b402885210cee)) (q (w 0x144284867280a3 0x22a027c32f009e 0xee41b2405182ca 0x108c3f340538942) (w 0xb84157838e8277 0x10c183414185b6 0x82e12b820a8547 0x171c3bc80910611))) (q (q (w 0xfd4013842302aa 0x12441f787bd07f6 0x166c249819d06be 0x5212bc4bd097e) (w 0x166c249835f011a 0x1f3a157c4bd097e 0xbfe21184bd0ce2 0xabc05480e904ad)) (q (w 0x114c0b2801106be 0x1ae4227844309ae 0x124417f83f507f2 0x12f425f859b0926) (w 0x4c004854e84af 0xe8a157c7b90022 0x13c02a42ff8f9a 0xc06027851280ab))))) (q (q (q (q (w 0x2181c04f0609 0x129c00b4001809e 0x13e40185f4802f 0x2ba182c3850781) (w 0x97439780db0cd6 0x38410940af813e 0x82424142138996 0xcbe0f080668623)) (q (w 0xc2198c12d05b9 0x13e415d43338682 0x48409a8066870b 0x7c60f884808747) (w 0xc1c273834108ba 0x156c1bc829b0552 0xcba1fdc4af0a8e 0x73403681098212))) (q (q (w 0x4d4001432f83a6 0x1ba4047440186de 0x41426482690dae 0xb6416d80190b06) (w 0x9aa047c25b042e 0x4ac033444f860e 0x129e1cf84d888a7 0x1a241cf83490381)) (q (w 0x97c02841c186e6 0x67c0fa818280a3 0x1c01d835502de 0x1fa2003c16504be) (w 0x33c3af416f8a12 0xdbc3c180be819f 0xf6c1cf40bf8952 0xe7a0cfc4510ffa)))) (q (q (q (w 0x1a7419c87d90e4a 0xeac42341f584ae 0x18f41aac5710732 0x150414f884687b7) (w 0xf6c13180df01c2 0xa9c1e382a9071e 0x72431e83070086 0x15043b588468553)) (q (w 0x74c0e680450356 0x15021e3c1c90e86 0x211c0e480df01de 0x70c1aa40ef81c2) (w 0xb3415480ef04d2 0xc1c0fc83c68387 0xf6a0e1c1c30a3e 0x3d607782cd01ea))) (q (q (w 0x3d41c082a301ed 0xc9c423837f06fa 0x3be07785750386 0x37c0fd815f0a81) (w 0x7243c9857501da 0x1f403340f581de 0x6c0e981a7063e 0x3742a08027053e)) (q (w 0x72402380fb01be 0x37e2bd86c080fb 0x3842b88043008a 0x3ac03e88470996) (w 0x1f607781bf01ea 0x1504022815f03dd 0xc3418b81ab0e8a 0x66203ec1c900fa)))))) (q (q (q (q (q (w 0x2ac0b8878d0f36 0x1acc28b840f0df2 0xf425585470aa2 0x1f42e540eb84c2) (w 0x9fc14b82cb0c4e 0x5fc2d4407d899e 0x5a40d840ef84aa 0x100207ac54d0a8a)) (q (w 0x142416c41698a12 0x5a612a820702d2 0x67e0cf833908a1 0x3d20dfc3390f11) (w 0x29c18440f58f6e 0x4cc16f41c38126 0x141441b41ef8a12 0x96c12f859283f7))) (q (q (w 0x3e401080fa853f 0x7ce0f986208547 0x1f2a154c2170ead 0xb2e2c88589107e) (w 0x1a6c18fc26110e5 0x12d4213848686ab 0xa1c22a85aa86ff 0x183426085c70672)) (q (w 0xb821c0c2270b66 0xe040998261040e 0xe061b885c70672 0x1be4075803d0e1d) (w 0x7e4137829b060e 0x4cc13082950b56 0xeec2a3878f0d66 0xdc41c085c9048a)))) (q (q (q (w 0x16cc2d185b081d7 0xe0414185aa8703 0x171c16685090fd2 0x16b41b8825d0266) (w 0x6f43e4438181d6 0x3ac2d683810b66 0x1ce404d41bd8b92 0x97437085b70a8a)) (q (w 0x1b1204dc0eb0b5a 0x3042a74381873e 0xe0439c40c18116 0x16cc12f86e90182) (w 0x3ac2d681bd0136 0x140c2e3409b86e2 0x3ae284886e8183 0x16220dec4c10575))) (q (q (w 0x3e204dc09b06ea 0x26436283d701ce 0x9fc2d343818742 0xec41eb43c78b1a) (w 0x100614387b487b7 0x35a213c28b0d35 0x26404882cb0146 0x1b241d684010bd2)) (q (w 0x171c0e484c1099e 0x9cc31185e30512 0xd141e940d7884e 0x109e1a682e88803) (w 0x47e098811f00cd 0x35a029c34900a5 0xbc1334131850e 0x11b405d8267893e))))) (q (q (q (q (w 0xc52243c36f08a3 0x8f423780d3004e 0x96420884510562 0x127c017817f07c6) (w 0x1264243812f00b2 0x17ba017c21f0442 0xbc05d80d3004e 0x121c09782590936)) (q (w 0xbc39f8266805f 0x91a017c17f04b2 0xbc01e8195081a 0x1762017c49f04b2) (w 0xc2405d823d86e6 0x11b418a85350626 0x91c1b78221043e 0xbc0cc803b007a))) (q (q (w 0xbe12c817f093e 0x91e110821f0de1 0x964123837703dd 0xec01e836f0a6a) (w 0x92a110c221043e 0x63e2478221031e 0x2082014c0290bc1 0x8860c78019023a)) (q (w 0x6640a2823f01b1 0x63e12c818f0442 0x1f32110c37d077d 0x142434d423f86e2) (w 0x198211fc23f06e2 0x19e432c42478a0a 0x175a0efc23f03be 0x17c40a481a5052a)))) (q (q (q (w 0x3240ef83730a6a 0x33411780b700ce 0x2b424582430166 0x66401d803d06de) (w 0x63c12c873f05a6 0x69414a85da847f 0x8fc2fb85650292 0x334117806703be)) (q (w 0x90c24580b3016e 0xec01e836f015a 0x324169873f0332 0x35201dc18f04b2) (w 0x188412c84f50d4a 0xe423c8684815b 0x19c2b281a30042 0x2dc05d80cd0032))) (q (q (w 0x18840bb82590166 0xe601d817b015a 0x209c01e80bf058d 0x63c12c803901b2) (w 0x5ec056862102ee 0x2fe1b980398076 0x209c05f808d0a69 0x2b4310817704b2)) (q (w 0x14d205fc03b02f6 0x2b40598177013a 0xdcc01d817b017e 0x7cc0a240398072) (w 0x90a001c0390006 0x9640c4803d06de 0x188406940398006 0x82a01dc2590dde))))))) (q (q (q (q (q (q (w 0x175c14a86630a0a 0xc017803702be 0x54413d85d6815b 0x186405080ad0a6a) (w 0xc0c582591086 0xebc13e86188143 0x5442eb82950cc6 0x23404c85350b72)) (q (w 0x284246872f004e 0x2860178003006e 0x236059808d0075 0x54c050c0a10be1) (w 0x282056c00302aa 0x2b429a816302ce 0x36a050c003011a 0x9c1bb80ad8266))) (q (q (w 0x2fe050800304b2 0xdbc1a0804d07b9 0x55401b81ef0a12 0x64c017825902a2) (w 0xdba026c1330006 0x4cc0f785090666 0x13418983c3002a 0x4cc05688210132)) (q (w 0xc0c9825906e2 0x23401780330fda 0xddc02640ad89c6 0xa543438505082e) (w 0x5440aa85db006e 0x2b42b287130bee 0xcc3f680a10006 0x13605f808d005e)))) (q (q (q (w 0x1a240aa84b3006d 0xdcc001802f0aca 0xbc01987ed011a 0xde05080bf009a) (w 0x14d4026c3730ac9 0x208400c813f0143 0x1c241a3862104b2 0xb5a017c08d005e)) (q (w 0x2dc00c81a10482 0x96401780270076 0xdc1a386210006 0x2cc00e80a0805f) (w 0xc01780390176 0x30c246872e803b 0xc00e8155032a 0xe0178039019a))) (q (q (w 0x7600182890c61 0x7600e834f0bed 0x13041d68123061d 0x9cc2ed86870c3a) (w 0x18c404c82870516 0x17dc00e85bf0006 0x1c24236401d869e 0x1c82017c01d0176)) (q (w 0x2ec12c823b0c36 0x5fa017c02f003a 0x964017873f0e12 0x4341c3401d803a) (w 0xde0a38628805f 0xd6a01cc21d1086 0xb7a01dc1c50a66 0xb8a046c5090746))))) (q (q (q (q (w 0x1a0a03fc07f0162 0xf72050c397097e 0xe8440481eb0636 0x10f43bf40ad825a) (w 0x24405183088167 0x1cbc1a685fc816f 0xf8c0cd88408177 0x30e1bd85d6817f)) (q (w 0x162c00e83730bad 0xce421740c38186 0x34e1d0871a819b 0x154a06cc7cd0575) (w 0x4840fb410d843e 0x5160ed82d88247 0x142416d812305b1 0x51e12b84dc8247))) (q (q (w 0xbec2ee83bd0f65 0x12841dc84fd0fca 0x128436380330bc6 0xdcc2ed83770772) (w 0x173412e82a88293 0x174414882970ba6 0x173c255854704e2 0x102a061c3490186)) (q (w 0x82421b847f0832 0x104c20d85e30bbe 0x16ac2bb80b90186 0xe841e583cf0bca) (w 0xdec2c58377073e 0x59e1b985db0692 0x2642e682970b55 0xdec2c5835b013e)))) (q (q (q (w 0x5de1b985db0692 0x1c6c2e9809f0de9 0x5dc2f2805f0f9a 0xd241bd858b06ee) (w 0x179a02fc3730bb6 0xe443d9814902ce 0x17e1bb805f073a 0x13c21b818508f9)) (q (w 0x101c0b9840b08ca 0x106c20c85e30bbe 0x5242f380c30826 0xe442f285ab0f66) (w 0xddc1cf83a1073a 0xdec2c583730bb6 0x5260bb80c380be 0x2cc1da85c10801))) (q (q (w 0x20dc12b82ef094e 0xc8c27040b39012 0x179440480b303d6 0x176c02f80c30292) (w 0x20da02fc37306ee 0x1b342bb40b38672 0x134c21a83028187 0x44418241498866)) (q (w 0x17e02f85d68223 0xf6404880e701f5 0x13843ce86410656 0xdec33440e7875a) (w 0x124c25e84bf01ce 0x4b406c81bd0702 0x9ec02f41678f9a 0x17b4052875a82ef)))))) (q (q (q (q (q (w 0xeb4260861502ee 0x1b4c281863882ef 0x16a0b3c16702ee 0xddc0b3405b8972) (w 0x138440d86d282cf 0x4320a3c3ad028e 0xde42cb41778952 0x5fe12381470132)) (q (w 0x28c04880e70a61 0x51c24984bd097e 0x1f3409680d9085e 0x3660b3862b02fe) (w 0x114a03dc07b0685 0xb4421240e78236 0x102425d8463058a 0x6e4395411b89ee))) (q (q (w 0x6c42a241478376 0x59e374854d0e72 0x17a0bfc4390acd 0xff402f41858402) (w 0x63e1bd85f08313 0xb7a0c9c28f0bd9 0x65613081330a02 0x1d409fc13f0305)) (q (w 0x1661a181b500b2 0xb9a0b0c16100bd 0x60e00980090022 0x3ec151804301bd) (w 0x132c096839501c2 0x117c3a5883681bf 0x66610082dc81f7 0x2be0998349015d)))) (q (q (q (w 0x80a0d2c4230edd 0x17a0c8c1a90322 0x111c02f41b18a46 0xb2c0788590836b) (w 0x6e613c829100be 0x139402f41bb851e 0xa2c0dd858c837b 0x1f0402f41bb8b4e)) (q (w 0x1694281817483b7 0xe7a0bac64b0376 0x5d60dd81750c96 0xaba0ddc5030fb1) (w 0x17a0efc4390892 0x5d42c9416b82d6 0x11243d882ba82eb 0x1694281839f09c2))) (q (q (w 0x8061b782d883e7 0x1d8a101c64b03e5 0x16dc2a68729096e 0x1c1c2df420984b6) (w 0x5be0b7805e8417 0x16fa10fc3a10491 0xda2058c5890162 0x8ee1a484a10772)) (q (w 0x17241c5838d0fc5 0x63e0c7858c847f 0x83210fc21f00bd 0x181a03ec4cf00fa) (w 0xb941ae401d803a 0x72e0e5805e841b 0x1be2080c1030201 0xb92081c1d503ae))))) (q (q (q (q (w 0xd2440486c5038a 0x69e0d3805e83ab 0x984030811d0c2d 0x90605a80d483af) (w 0x52121c6f30465 0x1a1200ac6e90dc2 0x19841bb837301a6 0x4c431c40d38132)) (q (w 0x34c2e242478bfe 0x97c0a7801481a7 0x15344028242802b 0x9dc311414f8dd2) (w 0x90e31c80d30b8e 0x188c069827d0b8d 0x17fc12d814e8493 0x17a0a7c2430492))) (q (q (w 0xa5c2e342438e1a 0xa642e3424981a6 0x1fcc02f40d381a6 0x16940a7825f01a6) (w 0x9242ff40d3905a 0x15bc0a740d381a6 0x34e069869b0262 0x169406980150bfd)) (q (w 0x12842874015905a 0x210c0a2871081a7 0x57402f4131854a 0x53e0fe805e828b) (w 0x17a0abc15700bd 0x57c02f415182a2 0x57e225805e82bb 0x17a0fec44d00bd)))) (q (q (q (w 0x74c02f42498876 0x7360e6805e83a7 0x17a023c04700bd 0x74402f41cf839e) (w 0x7e60fc805e83a3 0x17a0d4c1a900bd 0x6dc22c4045808a 0x9660db845a8497)) (q (w 0x17a0d5c1ab00bd 0x1b7402f40438086 0x9ee3cb805e84cf 0x17a151c1b70f51) (w 0x213c02f42a98f3e 0xb1e1c7805e858b 0x17a137c26f00bd 0x1fa402f42d1874e))) (q (q (w 0xb8e2c2805e85a7 0x17a173c80b00bd 0x56402f43038ece 0x106020805e82b3) (w 0x17a182c7a100bd 0x1d3402f430987da 0x18e031805e861f 0x17a0e4c1c900bd)) (q (w 0x6dc13a431388e2 0xcae3a2805e84eb 0x17a1a3c1b70dc9 0x1bec02f436f8d7e) (w 0xe2e3fe805e8703 0x17a1c6c64900bd 0x115402f438f8a16 0xe9e375805e872b)))))))))) (q (q (q (q (q (w 0x17a1dec7c500bd 0xb402f43cf8e06 0xcfe19f805e805b 0x17a1ecc57900bd) (w 0x205c02f418d831a 0x2e005805e87c7 0x17a1f6c43f00bd 0x79402f43fd8f6e)) (q (w 0x10063ca805e83cb 0x17a05ec0bd00bd 0x1ac02f41e383c6 0x5060a0805e80d7) (w 0x17a0f6c1ed00bd 0x4ec02f440d8d16 0x10463a3805e8277 0x17a0ffc1ff00bd))) (q (q (w 0xcbc02f43fb87f6 0x104e3c4805e865f 0x17a0dfc1bf00bd 0x149402f419f833e) (w 0x5b60b6805e882f 0x17a07ac0f500bd 0x3c402f41f183e2 0xca6194805e81e3)) (q (w 0x17a06cc1b701b1 0x66402f40df81be 0x6960d2805e8333 0x74202fc19100bd) (w 0x133419183250352 0x124c1ac86430632 0x43e0d4810e8323 0x72a0dbc213082d)))) (q (q (q (w 0x1ca20e8c1e103ba 0x15842bf41dd813e 0x200a0f0c0110012 0x4c0f042138846) (w 0x4fe09f81a083c3 0x15ca0d0c2e507f1 0x6241fa8855004e 0x1cec23f4027836a)) (q (w 0xc1c09a85a28313 0xb3410785688633 0x8601080a88647 0xb9a192c33d0889) (w 0x53c19442e784b6 0x12540ed82e7055e 0x136c25e84bf0d46 0x7542df41db82be))) (q (q (w 0x132c1c1830506e2 0xa9c1348133052e 0x1e3c14a8621034e 0xdc43c285be83ab) (w 0x163c13581110912 0x9a40ea80e5044a 0x188408e81a7054e 0xa5c3c782950266)) (q (w 0x15da088c31f01cb 0x1db42df83b10692 0x8e403e80ab0136 0x1acc191829b0556) (w 0x15a41dd85470ab6 0x1e3c14a80e50552 0x3960888297059a 0x3942c483790a11))))) (q (q (q (q (w 0xa5c14a818505ba 0xa5c07282ac8223 0x126c1c1835e823b 0x9ac1348021004a) (w 0x4741d181a7079e 0x132c072822702ba 0xa5412481fd0b7a 0x1414b81110f1e)) (q (w 0x38c2bd826c800b 0x16f42658305000a 0xa5414b824903fa 0x10443d540058f1e) (w 0x860a2825f0116 0x101c2e5809b0b7d 0x39412240258812 0x44619e81f081c7))) (q (q (w 0x24c05385610e51 0x3c41f6811d813e 0x7560ce835a81e3 0x7540f8c28f0b91) (w 0x61c0b18465084e 0x941ff811d0462 0xa8a0b1c2510b5e 0x171c0b38163042e)) (q (w 0x3c43df41638b66 0x61e0b185b30b92 0x46c24c805b0b95 0x3c41ff83d90b62) (w 0x4740b383bb0a8e 0x171c0b1818702be 0x58c41485af004a 0x1174399869680b7)))) (q (q (q (w 0xa8404d84a50b7e 0x141c2d785cb004a 0xfac10c825107fe 0x151c2ad85c700b6) (w 0x962d981670776 0x171c12281bf0c21 0x16cc01285ad00b7 0x3c438c85b281e3)) (q (w 0x13e42534025804a 0x46e14385b281e3 0x95c1cf81bb0b8d 0x61e019805282c7) (w 0x58e2d9816303e1 0x16b40b1809f0559 0xde40b141bb8236 0x59412f823282c7))) (q (q (w 0x16b40dd81630b12 0x108c1b7411b8236 0x16ca0b1c11b0b8e 0x16b408d805b80b6) (w 0x19f424e416382c6 0x47410a81e502b2 0x2a20ddc4a302d6 0xb8c1a68353071a)) (q (w 0x16c4295834d03ca 0x5b40dd85ad04e6 0x157417b85be8153 0x9340b885b90066) (w 0x40c4a30102 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1204380453838667315629469122786234045867098118),(1,12953510041),(2,72846525257771538260664373),(3,72846340952455439746900071),(4,128657491853445),(5,1153027620230922284),(6,132506789388390),(8,128657491853459),(9,128657491853475),(10,240),(11,1126020867551567974),(12,12953460894),(14,864775246866546742),(15,68916667870354499678970004),(16,815237304729042972),(18,105563586084892),(19,8892375604548789805100),(20,108314177724565),(22,41875550108572499877406138926317477932),(23,75566055071195379098968215),(24,1153043564357484640),(25,1630311),(26,16912449633),(27,611599810283320597202035064984),(28,58337681401428164979507352),(29,8117513247320467243159),(31,83572548509828),(32,340316931007193313763440865909393920663596),(33,86321394720812),(34,86321126219820),(35,112710479093804),(37,106115086336028),(38,963859390498111561),(39,8892375604550803603620),(40,125906229338259),(41,140202162569312),(42,1783450743219552262),(44,574467352129591656399875399777),(45,864776893919232028),(46,117660629868608),(47,576949276210075692989221724204),(49,106115019997228),(50,9445818439364909662361),(51,11678236816),(53,106115154485292),(57,8560118003803140325508),(61,633898146676459638311309901921),(62,139646433468469),(63,14647120164125271072791),(64,59488125288868805293438332756514586652),(65,1139515171880231093),(66,986391133268639884),(68,623988277804180849720545509429),(69,828761848245592211),(70,72844901930778955745706080),(71,1153027620231143605),(74,15302434957),(77,702631366697082908),(80,140754468765915),(84,42373929581355504296752268487453671452),(86,9445759904664784183392),(87,8412683677646460231776),(88,7895909108656132816919),(89,139104396026076),(91,112710814769301),(93,125356473622676),(94,1153027620231094316),(95,8670915573381856641126),(96,1157564202924900380),(97,8191322758107861573784),(98,963870386419859607),(99,64684320570941040716038280),(101,100066363891861),(102,139104395681949),(103,17047134334),(104,10805747849),(105,9445881521099197046880),(107,131945757843500),(108,139098757529645),(111,8080543201827740188716),(113,9298244466431985950773),(114,8892199924028262031413),(115,95668317429856),(117,1085473625820364896),(119,106115422937190),(120,1148557009979539552),(121,1144045712696524903),(122,828761847707828252),(125,9445872508951871660134),(128,1396168114978594847),(129,1396176911071617071),(132,105014837387408),(134,9224480048271284691107),(135,619035912999743148661295693868),(136,633898146676459623464479490092),(141,1031429878253461532),(142,12148031637),(143,95668317397088),(144,106113677910112),(145,1085473625820561504),(147,88521223381088),(149,88521223315552),(150,106113677893728),(152,9445840957363046514871),(153,106113677860960),(154,106113677795424),(156,5940563246247708852321),(157,1085493416425709612),(159,70124486759219518130684007),(160,9445602261634724921388),(161,59380540940324),(162,12148056108),(163,1603338098971123757),(164,1010273924621969207202721513538),(167,16174686252),(168,11074297900),(171,99516876611628),(172,125907840032812),(174,11074052140),(175,139104396091436),(176,15369281580),(177,1031429878254305308),(179,101167217737756),(180,132504104656992),(181,125906229436460),(182,1062975421308510252),(183,8892199939421894344748),(185,15369789542),(186,12886147096),(187,9224403479381037998243),(188,11208515686),(190,11745419366),(191,9335137999113988505652),(192,100617059360870),(193,128657491853511),(194,132504104607788),(195,140202161791072),(196,5152328797761643518937548941820078),(198,869299192224489516),(199,12080840756),(200,5152356036976053367297404705210412),(201,864790092890669101),(202,9408708776785370882144),(203,8707894628822549930147),(204,9445818439365110792236),(205,15772442726),(206,139103926198300),(207,9372085526057144770604),(208,70126147164337937719640196),(210,1112521614951227436),(211,102816082649132),(212,102815814148140),(213,129205167022124),(215,9445818464106941358256),(216,77380144830940813823451180),(217,1135035763789889564),(218,132507057823788),(219,66497819962815227249188908),(220,6678405970550057173016),(222,1139548160047939628),(224,633902076238838756257603256393),(225,112712089878677),(226,14765670533),(227,74357387343844552819753062),(228,102815277228076),(229,792727003912568876),(230,1062946280492531756),(231,1062946280492335148),(232,860283747102195756),(233,1062946280089681964),(235,968380033428299924),(236,125907034923189),(237,9445872508948650041388),(238,99516675170328),(239,9335137999113988604031),(240,128657491853464),(241,9445818459155380690988),(242,8449559135450303594540),(245,125359091278028),(246,11879563308),(247,72844901930778955745534048),(249,139098422247448),(250,139654957146238),(251,132504104607902),(252,12953460780),(253,1139543212245614785),(255,9445602263284059414572),(256,9445602261634725052560),(257,16979787800),(260,106115020029976),(261,963856089077047324),(262,945844992122962052),(265,132506923606180),(271,855786744074469420),(272,1004424227301081185),(276,1387138925356941332),(277,1135006622973837436),(278,15301681255),(283,138550545227805),(285,140202162176096),(286,1053962173935091785),(287,517271071566017014572585408491864832835600),(288,7932928701997742456979),(289,8707705475438841454636),(290,138551351279669),(291,16107700404),(292,132507057872940),(293,8855504637150434525229),(297,1085473624947957913),(299,16980599013),(300,9298226494919463764013),(307,869294245026005036),(308,104466155389082),(311,869299192425816108),(312,15237978994261218517047),(314,138551350435885),(317,1058450378587562028),(335,101716972797976),(337,102265050898477),(342,85772108308508),(347,1107988325019869359),(348,1126002723462045853),(349,140754468946016),(352,1148519072331612335),(354,1139543211641413676),(355,106114751643692),(356,12080390196),(357,5608481266640972120088),(360,8043699254927503286316),(361,9445818439364708139052),(370,108312768168068),(372,116009349562500),(373,125909316288644),(376,1130506321344372860),(378,125358017388676),(380,1753287),(381,140203907735654),(382,9076870068534930620518),(383,1139540461855711328),(384,1841997538375368710),(385,1153027620231118892),(386,1126004372997955628),(387,106115691405456),(388,881466506979777345602326380588),(391,1085497816954929196),(392,9445818464106941382814),(393,132506519912492),(394,129203489095812),(396,77380144655279539178897504),(400,9445602261634255102097),(401,869294787197820956),(402,77380144830940816575168608),(404,5192893616969020610720845159333932),(405,8043699253276222578732),(406,131955422699664),(407,8707723487087766544428),(408,9445602264932790018144),(409,9445818455306016006240),(410,140200686117008),(411,140200551866512),(412,17249050865),(413,12819243169),(415,41543263436605948064137760137393700908),(416,132505178087520),(417,114912656490593),(418,131955422757008),(419,138550545227821),(423,12282405017),(424,1108003719121936531),(426,9298028312342039830652),(435,74356870952116174965637269),(438,9076870068534930358374),(447,15385156575656518762546),(448,1031427131354554412),(450,140204713132128),(453,1139536614571597868),(455,132506520682540),(456,14832853088),(457,139103053766752),(458,1153060609606508588),(462,14832738400),(463,16980353120),(464,14832345184),(465,106114550341728),(466,1085498365368909926),(467,12282404908),(471,1139543209829425305),(473,1720444883154198590),(474,122610245099616),(475,140202699612256),(476,140202699579488),(477,25234210844),(478,995398332523372588),(479,1004422578033639521),(480,1144036915529629793),(481,1144036915530088606),(482,1157564759124344929),(483,1135006072344895512),(484,122610379268192),(485,141302211256416),(486,122610378874976),(487,842269348592713772),(488,141302076547168),(489,1153043565163184224),(490,999920077515260000),(491,1153043565162791008),(493,1153042461624107103),(494,1153042464845856864),(497,990879889488912428),(500,15638241382),(505,1085493417231163558),(509,513188349501285400727015396379047804370969),(510,101167217795116),(511,16175145062),(512,1058450378587521068),(513,8892362069009889624200),(514,1135008273315037249),(515,16577650790),(516,17114783846),(517,132507192090726),(518,9224353924389826486316),(519,1396149973036736534),(521,1153060609002528812),(526,140203773485158),(527,140203772993638),(528,132507191599206),(531,14161297540),(544,945857088965722260),(551,9224241334399142281360),(555,1753113),(562,9076883580983482564710),(564,1108011415703437414),(569,139102919360660),(570,633902378470293667069172629600),(571,16980598910),(595,1153060609606910048),(600,138004078829755),(618,77380587633865029775368294),(623,139104060407995),(633,1153061708313116862),(637,141304224292990),(638,141304358903904),(640,141304358510688),(641,141304224686176),(644,141303418986592),(646,842274297670279327),(648,9076825023190928900248),(650,1139539363417817152),(651,3547445),(652,572014331240570918),(659,12885696576),(660,1139541012483932224),(662,3547457),(663,135802035544217),(666,89070240825416),(667,3416421),(668,1139539363216588896),(669,3383655),(671,117658213384217),(673,1026909785281298532),(674,729668911339962396),(677,3449209),(678,12349513875),(679,9334782164709875376193),(682,3416445),(685,3383679),(686,135254360244374),(693,9408947495604309090479),(694,1153060609002799309),(702,106115020120212),(703,729666712316706840),(707,1134996176338190460),(714,108312365498509),(717,128658230165701),(718,1753240),(731,12953493667),(733,106115020038277),(736,1153043565162668128),(746,120959433859220),(748,1053962173935091798),(750,1153054010657841248),(770,128657692524572),(772,140754468946125),(773,1139539913710534820),(775,138551351525429),(779,7932928709694793654420),(791,75566940555442764048277682),(795,116010826244244),(799,140200283398314),(801,120960373399714),(802,70729687574824625701625989),(803,8154348190872022229128),(805,10201341976),(806,1245281),(808,12215058486),(811,1053967671761666148),(813,120960373244061),(820,1053962173263577112),(823,108312969625746),(830,140204578537635),(840,141304223744096),(843,1126024166086426726),(848,14362091606),(849,140754468954238),(852,828750302635278481),(853,815249400096039060),(854,864796144299327633),(855,1860069663393112114),(856,1612349146651205702),(857,3383607),(859,125906363785364),(860,127558718603397),(861,122060220588179),(867,135254830145734),(869,135254830145686),(871,15637184584),(876,101715093749812),(877,11878793260),(879,106115020038291),(881,14765744276),(883,138550947717149),(884,12349513891),(901,1139541008321970204),(906,864790645331607616),(908,98966516015149),(909,14765711508),(911,99517749026964),(914,17046683745),(919,125358419779732),(922,10469777436),(923,9371810785588483047585),(926,122060220711091),(928,128655344099495),(937,141304223744064),(938,8412530533263460368412),(940,120960708944025),(941,16846127252),(942,1026936174030258313),(944,102816485245076),(945,106115020128404),(950,1720444885033271358),(953,105565264224320),(954,1139548708125507612),(955,828750302635262097),(957,128657491853384),(960,1108007019066613958),(962,1108007568553484435),(963,1153027619291398297),(968,9224425999028509573298),(972,12148162713),(977,1387190602537803812),(982,828761847171792940),(983,1153060605310484524),(986,139104127500332),(989,9445872508950931734580),(991,837755300987019292),(998,141304224292960),(1000,15235317908),(1001,102816485245081),(1003,1139548708125704244),(1005,138004079018171),(1006,1135035763589218428),(1020,1153027619828269201),(1021,14765416596),(1027,17181941979),(1028,14765711556),(1030,882806694182420633),(1034,125359090729101),(1041,102258474131485),(1047,12886147136),(1048,117660629598233),(1049,105563317608512),(1051,1153060609002873052),(1058,65893467774011899062222994),(1065,1153060609606910171),(1072,101167217672325),(1081,1085473625820561568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470950,get4 s2470950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x7140ddc28b0c09 0x9cc2d880810a8a 0x16b41dd85470a76 0x125c1f283e7023a) (w 0x16cc01280a907be 0x912040c1630236 0x9cc0dd85b109be 0xf941f3811d0b5a)) (q (w 0x912054c1630b66 0x16cc13985b1033e 0x17c1c0419f8236 0x4ec2e3405f82d6) (w 0x2040cf85ad023a 0x16c2040c1630236 0xfdc10c805f04e2 0x16fc0b5811d0692))) (q (q (w 0x2a40cf809b0b5a 0x151c0b1811b0b96 0x17e04085af0776 0x56433e84a10939) (w 0x2c40f2821907ce 0x2a604f80a7023a 0x58405482730b59 0x46c108829d0472)) (q (w 0xeec2a386b302c6 0x17c2d980810b5e 0xd5c305860480bf 0x52c14582450716) (w 0x58c043811b0452 0x16bc1dd85510a2e 0x17c2d885b30102 0xe040cb82428103)))) (q (q (q (w 0x16c404085ad023a 0x17e0b1811b00be 0x46c02f81b50b8d 0x16e02d85ac80bf) (w 0x16c2d987d30f7d 0x1624010805a8103 0x304270402186f2 0x863858021073e)) (q (w 0x16fc04d83a70b5d 0x12bc26983891012 0x105429b83f105da 0xeec2a4855507c2) (w 0x172402f85c3004a 0x2054c05b0042 0x16bc14d833700d2 0x172c263863f060a))) (q (q (w 0x47409e81a90152 0x16c404087610b12 0x158c0a182790296 0x17c2e180250b6a) (w 0x16cc01085c9044e 0x90c08e400180b6 0x16c40a2814f0ec2 0x10c402d85b304f2)) (q (w 0x842e480010b8e 0x172425d83848003 0x1cd400085b3051e 0x14dc0a380248043) (w 0x170c00083bb0a92 0x20c38c402580be 0x414785c90546 0x16cc15085af0536))))) (q (q (q (q (w 0xb3c02dc0210b96 0xeec2a8852d004a 0xe7c1ed40258b66 0xa3c2e485c70a06) (w 0x9408b85b30002 0x12b415d40258e6a 0x151c2ad802509d2 0x1cd42e3850300b6)) (q (w 0x41dd828f0b92 0x62d980210b96 0x16b414181d90b61 0x3d2010c001052a) (w 0x13fc0c4402584b6 0x16540d883f700de 0x7e40e9838f0846 0x96141802480b7))) (q (q (w 0x17e28483190245 0xa6c155876d0b95 0xeec2a3855b0002 0x5840f1805a80df) (w 0x171c2848185036a 0x8600087350042 0x136a02dc7cd094d 0x10f412b80010a0a)) (q (w 0x2062e380210b92 0x2040ce80b30b8d 0x2010c0210b92 0x15ac1604081840e) (w 0x128c1588255011a 0x82a040c0010102 0x117417d86b1030e 0xeec2a3853b09e6)))) (q (q (q (w 0x427f80210b86 0x20c1dc853e8107 0x410381950b12 0x2a613086a88107) (w 0x2ac054823b0161 0x16c41d182110472 0xa6c15582b3066a 0x404085af0106)) (q (w 0x2061dd85470d66 0x202041c25b02cd 0x2040c5b906ee 0x9613f85ad004a) (w 0x15b2041c0830001 0x141425e87750c0a 0x1812058c0010b92 0x2c426d84dd0872))) (q (q (w 0x2c600085c90a0a 0x20c2d64025804a 0xdfa060c0b1052a 0x13442c4823f00fe) (w 0x16d41d9814901c6 0x842e185490aaa 0xc042078323099e 0xa6c273810300aa)) (q (w 0x4042b184af0ab6 0x2042e580b100de 0x151c35982a50b5e 0x418380690776) (w 0xcca02ac0250b62 0xec402a8509026a 0x16c4000830700de 0x1cba02ac0b1004a)))))) (q (q (q (q (q (w 0x69c0e6814b0f46 0x145c07583a3000a 0x16c401083bb0aa2 0x3040c280b1004a) (w 0x20c2d680550002 0x172c04d85bf0692 0x39400040218102 0xab404185ad0162)) (q (w 0x62c23f40218042 0x1b403c800503a6 0x14340bd813901e6 0xc13d88730072) (w 0x16bc0b480ef04aa 0x20c2d680550042 0x20405880250b62 0x600080c1030a))) (q (q (w 0x1628483a30331 0xb5420780ab0151 0x171a010c29b060e 0x104c0ed40018002) (w 0xe60968000804b 0x202ac3a10001 0x1992034c29301b2 0x7d434886a30382)) (q (w 0x1f434f406f8e4a 0x1be067860300de 0x6f2034c28700d1 0x28c016407d84ae) (w 0x39c01581d0805b 0x28c02283e306c2 0x72410f865b084e 0x109c32d402b8742)))) (q (q (q (w 0x264000407f8002 0x183c01582448103 0x20e0fc82e08057 0x6da04dc1270001) (w 0x29400040a9877a 0x3060ae83ce8163 0x72a067c1930c01 0x3c206cc1ed02ba)) (q (w 0x11d2071c4bb0872 0x1dea072c4bb0a06 0xee41db85d906e6 0x3c422480e301ca) (w 0x112429c40e38976 0x1382072c53905fe 0x4cc3c340e7873e 0x10e425e805a81d7))) (q (q (w 0x106c3bd405b81ca 0x47c30b40e58cae 0x3c620382f881df 0x41c065871b0189) (w 0x16c0ef80e6818b 0x16e071806f0a06 0x16c1c988370141 0x48442240a18a06)) (q (w 0x141688331035a 0x34a002c1850332 0x13ca065c4c3083a 0xf5c19a83a3083e) (w 0x1dea069c5010b82 0x32c0698391073a 0x115c1dc80530066 0x14e1bd83790a02))))) (q (q (q (q (w 0x63c30c82170d2d 0x1862065c297050a 0x198c26480d3850a 0x66c06480cb06f6) (w 0xe7c071c37b0cc6 0xe443bd83a10002 0x39e019837b06f2 0xa1406584c90c31)) (q (w 0xdec01980cb8336 0x5c01d40f58192 0xd241b480e90192 0x5e1bc83b5080e) (w 0x314006818106d9 0x108400b849103d6 0xf4c1eb83450746 0x1dec1da83690b82))) (q (q (w 0xdec1bc80c901ea 0x39c01984070692 0x29413f818e802f 0x186433180170002) (w 0x1d6c0f587db04ae 0x5e1bd80c901ce 0xa9c14b808f031d 0x14c06484cf099a)) (q (w 0xf741d1830d0616 0x1982047c379073a 0x316331805b80b6 0xc6c0568001011e) (w 0xc2c1ce835905de 0xd241bd8379002e 0x1f3407a8662802f 0x23e1bd8379002e)))) (q (q (q (w 0x5c073c5090cc1 0x186207ac37b06f2 0x1f6c331810184fe 0xdec07380ad04ae) (w 0xe843ad80a5031e 0x1d6a056c0c906f2 0x3d41b386c70796 0x324244834906f2)) (q (w 0xe84071800081cf 0xd741da82570b36 0xd9c36385110eb6 0xde406480e7002e) (w 0x198a00bc4890692 0xd7412b84b101a6 0x2b41b385110002 0xdec06480170066))) (q (q (w 0x200bc4890692 0x1c6c05280ad8522 0x16741ce828b031e 0xc2c06283790192) (w 0xc2c02d40c586f2 0x2dc07f405b86f2 0x186409680470392 0xa5c13f82950002)) (q (w 0x64408740b7873a 0xa6414281570c32 0x410c800f0cc6 0x63c321871b014a) (w 0x14c02d8663016e 0xde41ce830d0616 0x3e064859d0692 0x18aa02dc2910c55))))))) (q (q (q (q (q (q (w 0x1c6a007c00f018a 0x28433040a5814a 0x9cc31540b786f2 0x18bc05f808f0c32) (w 0x15741da80330ef6 0x63c01d80010d76 0x190c32d80290a6a 0x7ac38d81c506b2)) (q (w 0x12a4007834906f2 0x7aa014c0c90b3a 0x3242ce800f07de 0xd6425881008077) (w 0xd2401d865d02ee 0x198c01480c90b3a 0x12c4069403b816e 0x7ac2548029021a))) (q (q (w 0x41a48359001e 0x167401d818f014a 0xa605b86630192 0x7241f1832b0a69) (w 0x430c812d01be 0x18ac14b827f052a 0x198c00783790516 0x30c1c3403b816e)) (q (w 0x84c3bd408f876a 0xde400b8661011e 0xd24321815b0052 0x3c01d818f03d6) (w 0x402d80c90b3a 0x167401d818f014a 0x5e05b86630192 0x198c00b83a10159)))) (q (q (q (w 0x1862014c379016e 0x1984098816f0502 0xf2c14b818f049e 0xcc3638511079a) (w 0xe8400080c90b3a 0xa43158379002e 0x167406580b70cc6 0x1dec05b86630192)) (q (w 0xe84000800f0722 0x1201dc379002e 0x134c14c843107f6 0x9c42aa85090c32) (w 0x12ac2a385490cc2 0x101c254822d0ca2 0x3242ce83490076 0x3c1c8877b0712))) (q (q (w 0xde400b83a10002 0x18ac029806f095e 0x1605b86630052 0x140b282130cc1) (w 0xde400b83910ef6 0xa5c0c74005801e 0x5c1d08001000a 0x3241bc80b70cc6)) (q (w 0xc1c04c8776800b 0xa5c0008125031a 0x98414a827f0c32 0x3e2f880050b2e) (w 0x99c0fc87410395 0xa61cc8000802f 0x19201dc39b0001 0x3fc000405384ba))))) (q (q (q (q (w 0xd2c1c8835a80b7 0x1ee03d847a80cb 0x1eba047c1f90395 0x1a419c80cd04e6) (w 0x81c28480ea8133 0x19741bb8693014b 0x2de1dc806e815b 0x1ba002c37b0009)) (q (w 0x28400a40bf89fa 0xcfc20086448187 0x28c0488586818b 0x28e11280a88123) (w 0xf8c08280c100cd 0x28c2c3804501fa 0xb2054c1c90122 0x98c3ee80c50082))) (q (q (w 0x11404281ab04ca 0x244051858705e2 0x1e403b80d90392 0x3f408280a900e2) (w 0x28c2c3804507c6 0x183c0e4828b0122 0xa1c1448001059a 0x161c02280d8805b)) (q (w 0x40e480910146 0xa2401681b30356 0xa1c166860f0516 0x3dc19b87368083) (w 0x15c06e82b904d2 0x6cc0d5804100c2 0x161c02282f1005a 0x72414580910146)))) (q (q (q (w 0x414382cd0c1e 0x26406b402d8512 0xb41448001050e 0x1061bc8202805b) (w 0x18ea022c48f0d55 0x6d40d240618186 0x1e619d832e80ef 0x23a042c2230819)) (q (w 0x108c003408f828a 0x24631b8440800f 0xaa044c0890489 0xc34194402b84ea) (w 0x28e263806e8133 0x1ba054c4a300dd 0x130c03740c18942 0x326262806e818b))) (q (q (w 0x1ba065c40900dd 0x13fc03740cd89ee 0x35e275806e81a7 0x1ba06cc2fb00dd) (w 0x119c03740df88c2 0x39e155806e81c7 0x1ba075c2c300dd 0xad403740f58566)) (q (w 0x3f615f806e81ef 0x1ba07fc2bd00dd 0x1404037410188d6 0x416279806e8207) (w 0x1ba083c4ef00dd 0x13b4037410d89e2 0x43e27183c280df 0xf02079c4e301e5)))))) (q (q (q (q (q (w 0x138c1e2411789c6 0x3b607680008237 0x206ec0dd0001 0xeac00040e181c2) (w 0x11e02380008243 0x204bc0970001 0x4940004123875a 0x49e0948000824b)) (q (w 0x2021c0430001 0x4ac00041198232 0x607c80008253 0x4da024c0e90091) (w 0xdcc31840e981d2 0x4ae071810681f3 0x45a096c10100dd 0xd8208bc36b0226))) (q (q (w 0x1c6a098c08100aa 0x1541ad41378102 0x10c02d41398102 0x30405b86ca8277) (w 0x50e1bb80a0827b 0x17c20a3c0a1048d 0xddc3bd41438286 0x98409282e08293)) (q (w 0x1ea0abc2070297 0x110c00684d50816 0x36050825701f6 0x136a03dc3770cb9) (w 0xea41cb87d702fe 0xea40a440fb8f76 0x28426d84e1097a 0x10e40a441598a0a)))) (q (q (q (w 0x201c05081590892 0x44c01741498a0a 0x3140c182fc805f 0x44e06584910192) (w 0x41c1e481150621 0x4561ff80cb00de 0x3d607b80f500cd 0x27c31b872f1019)) (q (w 0x56e01c82e082b3 0x3cc09f803d01e9 0xba4106413f83d2 0x24009801102c7) (w 0x169a0b3c391013e 0x5ae0508169800a 0x5be05b80c10d8d 0x5bc0bbc3730d0d))) (q (q (w 0x28433181150066 0x10ac02a8299017e 0x28419382590852 0x1dec0b7804c822b) (w 0x60c00480130022 0xe4419381150492 0x2dc060806e8023 0x1360b7823c8027)) (q (w 0x13208ac3910ef5 0x10dc08a83910306 0xd92008c3270022 0x1360c180b70182) (w 0x45602a82990369 0x45407282990491 0x15642a584ab00aa 0x10c41c484af09a6))))) (q (q (q (q (w 0x4619383910022 0xffc1d280f108c9 0x284146863a81cb 0xdec05285a681e3) (w 0xc3c331805501e2 0x4605083910022 0x35a078c1770cc5 0xc4240837d021e)) (q (w 0x1ba408e40118022 0x97c0b44031880a 0x25402d40318062 0x474430854e81af) (w 0x1c7a087c6e90a9a 0x1c6c34041158432 0x5d412f810e823b 0xc601882cd000a))) (q (q (w 0x91a06bc0d70261 0xc40168143059a 0x43c0168600821f 0x205402d40318062) (w 0x4cc01082d6821f 0x18940fc81ff06ee 0x184c130827d0526 0x151c35986630006)) (q (w 0x2ac06a40218956 0x83c130829b0472 0xc3098229010e 0x151c35985510a2e) (w 0x8409283550956 0x5ec01b82b68043 0xde42d34037843a 0x2ae0d3826a810f)))) (q (q (q (w 0x50e06c80d3020d 0x50a0bbc0970465 0x32c06c80f50226 0x73401180488197) (w 0x3741364023839e 0x96066802481bb 0x44e34a80310d26 0x2ae05180ff0155)) (q (w 0x37605180fd01b9 0x168207ec2910225 0x3f43aa8113800a 0x150c12f886081fb) (w 0x142d082190436 0x2ec11741438162 0x2ee0a180b104be 0xde41ba80550239))) (q (q (w 0x2ee05d85a10162 0x2ea08ec3790b41 0x3d205dc0fd051a 0x4d43fc40fd840a) (w 0x5ee09380668287 0x46409382c70401 0xd0406541418282 0x32e06c8483035e)) (q (w 0x5fe05b85dd03d5 0x11e090804700b5 0xb6c17080f703ed 0x606069825d024a) (w 0x2ba008c01107b9 0x18d400285a100f6 0x18dc00f40af8176 0x97400180af013e)))))))) (q (q (q (q (q (q (q (w 0x2ec31a80050b42 0x2be103815a803f 0x1a4a05dc1f70641 0x12fc42941878142) (w 0x1ee03d81868313 0x35e02a808101ad 0xb431a80390226 0x18d2089c01f0bf6)) (q (w 0x2b6089811d015a 0x2b400f802d0bf5 0xffc08180ca815b 0xa5c05640cb840e) (w 0x1ec34a801f0bf6 0x28c07f812a803f 0x2b604d80d680f7 0x4a06bc1f30b4d))) (q (q (w 0x3a207fc0c501be 0xe4401783d70b82 0x177407f81e10192 0xbe05b813d0692) (w 0xc3c02680b90221 0x4c24980c906d2 0x4e07f80b70182 0x5fa026c39d02cd)) (q (w 0x2b441740b9817e 0x3a62f682970193 0x31c31c83d101fd 0x1fec3ae804d0c8e) (w 0x2034045822f0c6e 0x3fe12f809f069e 0x18e405f802f1061 0x3a40a280ff0b26)))) (q (q (q (w 0xf44096402f8192 0x36c02680b701de 0x1d741ad8495018e 0xd3c0228637045e) (w 0x182022c09f0116 0x2e400a402f805e 0xbc36c829300aa 0x36c01e832c8117)) (q (w 0x20409880b907aa 0x22c05b80550136 0x2e614985ec807b 0xf405c87150089) (w 0x30405b87850116 0x18ac1b9802f0c62 0x97c0bb402f905e 0x2ac033403d828a))) (q (q (w 0x4a402d404581ba 0xd843fd8095008a 0x2b202dc0550596 0x256017808b8522) (w 0x5bc009803301b1 0x25400a80bf01e2 0x1ba009c02f068e 0xf3406281010a5e)) (q (w 0x36c026811f07a2 0x27c31b875d06b6 0x1642009c01304be 0x169c017827900b6) (w 0x4c2d382910026 0x6e42c6404d805e 0xbc147804c80b7 0x30c00280130b4e))))) (q (q (q (q (w 0xbe01c82dc8027 0x42026c0b70b39 0x6408180150682 0x2dc07a813501ee) (w 0xccc00a40118026 0x4c07a81350206 0x208c2f540118022 0xcc0b7859c812b)) (q (w 0x4c13080ab8196 0x1360268104816f 0x13205bc0b70029 0x2340f780e30206) (w 0x4c00a8207016e 0x7e401740118022 0x1bc07582208027 0x136428a80df020e))) (q (q (w 0x137401d87b4805f 0x201c294404d89b6 0xde4008406f89b6 0x2de2938010811b) (w 0xb4148803d0be1 0x441bb802d00b6 0x2340088035016e 0x41406083be80b7)) (q (w 0xd0c02b86ad020e 0xea428a80df0902 0x8d41ca818909b2 0x540af86db08ee) (w 0xd8c01740578ea6 0x15c303801d0152 0x540af875308ee 0x7602d80111066)))) (q (q (q (w 0x11cc2ea879106bd 0x33423b804c805f 0x9dc04a404d802a 0x94066804d072a) (w 0x16c23b801d002a 0x7414780b6803b 0x22012c011006a 0x10e401782f50dc6)) (q (w 0x11dc06684d90892 0x5401281230102 0x48c09b805c8013 0xec21c81e0805f) (w 0x33426e860909b6 0x24012801508ee 0x24146801c8013 0x7632680108013))) (q (q (w 0x149a012c21905c9 0x52a004c0110012 0x98427d82db01fa 0xc54125403b824a) (w 0x16dc19385bb0a9a 0x13ec23b84db09ba 0x3d2026c00904c2 0x68a02bc0f70176)) (q (w 0x17c202dc75d0e5e 0x4401d83770526 0xa54331403b8012 0xec02ec2c906ee) (w 0x94c16d403b8022 0x13ec026805705b2 0x13601d800904ba 0x34c0c080530dcd)))))) (q (q (q (q (q (w 0x54004804d0076 0x434085817a8077 0x28c073807b05ba 0x49c07a404d81a6) (w 0x72029c2d905c2 0x52400a401d8076 0x5ea02bc0090077 0x7e40a5407b8232)) (q (w 0x15c01a8010811b 0x23c216801680af 0x3d403c806d00e2 0x96c05e82e101ce) (w 0x14a036c14503f2 0x34c00a405383f2 0x984004405380a6 0x123c093804480e3))) (q (q (w 0x39c069804d0016 0x7e413f8591002a 0x2400e80710b1a 0x74004805300ae) (w 0x98414b858c8017 0x11602b800b0012 0x34c0ff827f0129 0x2400e82c9002a)) (q (w 0x11432580570022 0x441bc80110016 0x4605880628017 0x2400a80d300d9) (w 0x282004c01d0016 0x24018863b005e 0x53403480208017 0x54005801f082a)))) (q (q (q (w 0x2401885268017 0x2041a4805a803b 0x81c13083ff0d0e 0x5400e814906e2) (w 0x29431d400b8016 0x24018800b0142 0xde40ba400b802a 0x2c03480868043)) (q (w 0xbc00280d6805f 0x3ea005c2950016 0x17b42ff86010a0a 0xbe00580090062) (w 0x1ea022c00b0591 0x2942f64037806e 0x2c2ff818f051e 0xa4c005c045005e))) (q (q (w 0x1802022c2c9005f 0xbc2ff80a10532 0x5d2005c00b008a 0x24018800b0ee6) (w 0x1162828156805f 0xdc434382410455 0x25c12e8233024a 0xbe005802f008a)) (q (w 0xde401782030b4d 0x116337835c805f 0x45431b854d0466 0x14e1478772809b) (w 0x86017800b0042 0x54c31b854d0089 0x84058825b0ec6 0x7740b140218016))))) (q (q (q (q (w 0x16dc10485bb0a9a 0x24018829f003a 0x8414c83790016 0x18dc3ae401d802a) (w 0x27c06d8021813e 0x2c06b813304ba 0x74004803100c2 0x14c005402f800a)) (q (w 0xba022c175005e 0x96c103815b0532 0x7402285090016 0x142412d80ae8017) (w 0x54002800a803b 0x4bc08480228017 0x26404683030106 0x57c1628505075e))) (q (q (w 0xd92011c18504c2 0x5aa017c781022e 0x240188061014a 0x4ec1834045802a) (w 0x4c01c85910596 0x2c14b827f00aa 0x11400a8509000a 0xc5402480168027)) (q (w 0x29c04981c301a2 0x74169814307fa 0x18c0a2825b00be 0x2c009818f0a12) (w 0x4e00a80a5002a 0x4c00bc00502e9 0x15404d8088803b 0x191a024c5ed052e)))) (q (q (q (w 0x564010873d079a 0x12412f87990eb2 0x7402280150142 0x18ac01980f90026) (w 0xa5c05640498026 0x840d140538bda 0xffc029814504be 0x540a780450092)) (q (w 0x22c00e80130016 0x212009c01d008a 0x1b7c3d6401d8992 0x19a2010c09f04ba) (w 0x19a2022c1210052 0x5f430b404981c2 0x5420580e504c2 0x43c014802f0306))) (q (q (w 0x4c0048349080e 0x2c0928081008e 0xa600983710d42 0x11402380490001) (w 0xa432580128003 0xbe00182028053 0x17dc1a4875d01b5 0x116040812504c2)) (q (w 0x151c14d86af01a9 0x83c255826104de 0x440258371008a 0x7c0928081082a) (w 0x116014800b0026 0x10c2bf8225089d 0x740e681cf02ba 0xc5c12484c90356))))))) (q (q (q (q (q (q (w 0x3b4184401d83f2 0x19c18381a704d2 0x740008119024e 0x16942c882cb0a6e) (w 0x7e4255827f0a92 0x169c20a80110b1a 0x7c1f0800b008a 0xb142d240118052)) (q (w 0x2c00880450246 0x200fc0030023 0xb2c152801d006e 0x46c1e382550b22) (w 0x7c03582550282 0x44004800b0026 0x4a000c011005e 0x6000801186f2))) (q (q (w 0x4c005803d0591 0x4c0168526803b 0x40088175003a 0x461bb800e8003) (w 0x17c200ec64d0025 0x4c1bb800b0042 0x149c009401f803a 0x198a00fc01f0043)) (q (w 0x3e1bb8227001e 0x8c00a40138026 0x7c00e800b0026 0xa44000400b8042) (w 0x600580090062 0xc4c000400987de 0x2d40be81c68017 0x75c06a86170032)))) (q (q (q (w 0x101c1308081024a 0x5e423440138002 0x4c246842705f2 0x5cc1f486b90272) (w 0x2942ff40138002 0xc4c12340198592 0x163400c80cf0002 0x86c1174019800a)) (q (w 0x1cc0bc81dd0afe 0xfa435c816504b6 0x68200ec00102e6 0x1ae40b280510afa) (w 0x404f817307d2 0x7600c8005003a 0x1441fc8025045d 0xfa435c825f02ca))) (q (q (w 0x7e000809f02e6 0x1400c801d02ea 0x760b280008033 0x2010c4430001) (w 0x6d400040238846 0xbe1f380008053 0x2018c3f70001 0x554000403785e6)) (q (w 0x10e1fc8000807b 0x2004c0090d9d 0x166c000404587e6 0x1262018000808f) (w 0x2025c6b70001 0x13c000405180a2 0x1e0038000809f 0x2029c2570001))))) (q (q (q (q (w 0x1f400040578166 0x17e0b6800080b7 0x2030c0770001 0xc94000406382c2) (w 0x9e013800080cf 0x2035c1d90001 0x7ec000406d8426 0x1ce175800080e3)) (q (w 0x52000c00d0001 0xa5400c400d8016 0x1de0b4800d801a 0x4a005c00b0d35) (w 0x3401a800b0526 0x18ea005c01900ee 0x64005800d005a 0x3601180148017))) (q (q (w 0x1dc061804100ed 0x619c80008027 0x91a00cc03b0015 0x7c00580190002) (w 0x142400a40018026 0x4e0f380f28017 0x3e00780110c01 0x81c242831d00b1)) (q (w 0x34282802100e2 0x19341308001002a 0xc326400f801e 0x544018400f801e) (w 0x1b409f4011805e 0xbc01e804e8033 0x7141eb807f076a 0x63a00fc34900aa)))) (q (q (q (w 0x860078015014a 0x1b1c03683b50cd1 0x34030806300ce 0x142401980050b3a) (w 0x400a8185001e 0x11f400c82de805b 0x34031800304c2 0xa40c2802d0266)) (q (w 0x400780150a12 0x1424006801e8033 0xa4c00780150072 0x662ce80190042) (w 0x3c00c80a50029 0x1442be8534801f 0x19843268007013e 0x661bb8001001e))) (q (q (w 0x3c12e809f0099 0x860028596803f 0x1642016c06b001d 0x1140b880050a32) (w 0x8420c802d001e 0x163288001002a 0x12009c0130001 0x19340554005803e)) (q (w 0x7c0028021802a 0x120c03a803e800b 0x12402580130036 0x1b402282070046) (w 0x3c002824f003a 0x3c00c800a801f 0x140018021002a 0x14c19c806e8007)))))) (q (q (q (q (w 0xc00b40058006 0xdc3e8805e8017 0x4e00180ce801f 0x44030835105c9) (w 0xddc0048659004e 0x54019802906e2 0x3c004c0010016 0x18aa007c0150052)) (q (w 0x133c02e40118006 0xa34008400f801e 0xddc040809d0012 0x10a004c00f0016) (w 0x97c0398091004a 0x144003801d001a 0x27c000800b002a 0x1e00580090003))) (q (q (w 0xddc331812300ad 0x260018007048e 0x91c00380050c75 0xa2416440058006) (w 0x2c0008009000a 0x18c0368046800b 0xaa003c00b004e 0xc2f68003000a)) (q (w 0xe7c034805a8013 0xc2f680050012 0x1c13a80128013 0x141238065001a) (w 0xc00281470006 0x20411b8008800f 0x140a3800b000e 0x580010006)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470950 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1223,(R Z2615 u59 59),Z4032⟩,⟨(R u65 Z415 65),(R u30 Z1508 30),Z2909,Z4141⟩,⟨(R u7 Z723 7),(R u37 Z1879 37),Z3300,(R u7 Z723 7)⟩,⟨Z961,(R u101 Z2310 101),Z3930,Z961⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1277 121),(R u84 Z2680 84),Z4060⟩,⟨Z483,Z1560,(R u121 Z3037 121),Z483⟩,⟨Z794,(R u101 Z1936 101),Z3495,Z794⟩,⟨(R u84 Z1021 84),(R u106 Z2368 106),Z3954,(R u84 Z1021 84)⟩⟩,⟨⟨Z285,Z1384,Z2788,Z4083⟩,⟨Z540,Z1597,(R u121 Z3138 121),Z540⟩,⟨(R u65 Z843 65),Z2057,Z3830,(R u65 Z843 65)⟩,⟨Z1106,Z2432,Z3973,Z1106⟩⟩,⟨⟨(R u71 Z330 71),(R u84 Z1437 84),Z2834,(R (R Z4110 u56 56) u100 100)⟩,⟨Z635,(R Z1658 u94 94),(R (R Z3210 u94 94) u122 122),Z635⟩,⟨(R u84 Z903 84),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3896,(R u84 Z903 84)⟩,⟨(R u71 Z1169 71),(R u57 Z2490 57),Z4012,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u84 Z1227 84),Z2642,Z4037⟩,⟨Z467,(R u30 Z1512 30),(R u121 Z2935 121),Z4146⟩,⟨(R u71 Z739 71),(R u101 Z1890 101),Z3310,(R u71 Z739 71)⟩,⟨(R u84 Z999 84),Z2329,Z3939,(R u84 Z999 84)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1312 u28 28) u58 58),(R u101 Z2729 101),Z4066⟩,⟨Z487,Z1582,(R u121 Z3041 121),Z487⟩,⟨Z798,(R u101 Z1940 101),Z3575,Z798⟩,⟨Z1054,(R u106 Z2372 106),Z3959,Z1054⟩⟩,⟨⟨(R Z295 u69 69),Z1391,Z2793,Z4090⟩,⟨Z546,Z1604,(R u121 Z3149 121),Z546⟩,⟨Z859,(R u121 (R u106 Z2093 106) 121),Z3859,Z859⟩,⟨Z1121,Z2463,Z3978,Z1121⟩⟩,⟨⟨Z334,(R Z1494 u94 94),Z2843,Z4117⟩,⟨Z652,(R u101 (R u65 Z1703 65) 101),(R (R Z3234 u59 59) u64 64),Z652⟩,⟨Z907,(R Z2219 u108 108),Z3904,Z907⟩,⟨(R u71 Z1175 71),(R u121 Z2525 121),Z4017,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1248 57),Z2646,(R Z4046 u56 56)⟩,⟨(R u106 Z473 106),(R u30 Z1516 30),(R u121 Z2939 121),Z4152⟩,⟨(R u71 Z746 71),(R u101 Z1896 101),Z3325,(R u71 Z746 71)⟩,⟨(R u84 Z1005 84),(R u106 Z2356 106),Z3944,(R u84 Z1005 84)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1339 u94 94) u122 122),Z2753,Z4071⟩,⟨Z503,Z1586,(R u57 Z3110 57),Z503⟩,⟨Z802,(R u37 (R u7 Z1973 7) 37),Z3670,Z802⟩,⟨(R Z1072 u69 69),Z2382,Z3964,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z315 7),(R u84 Z1422 84),Z2797,Z4100⟩,⟨Z583,Z1637,(R u30 Z3178 30),Z583⟩,⟨(R u84 Z891 84),(R u121 Z2106 121),Z3864,(R u84 Z891 84)⟩,⟨(R Z1127 u94 94),Z2477,Z4001,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1498 u94 94),Z2858,Z4123⟩,⟨Z683,(R u106 Z1756 106),Z3260,Z683⟩,⟨Z917,(R u60 (R u44 Z2229 44) 60),Z3914,Z917⟩,⟨Z1212,(R Z2562 u58 58),(R Z4022 u100 100),Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z1270 121),(R u60 Z2655 60),(R Z4053 u100 100)⟩,⟨(R u106 Z479 106),(R u30 Z1520 30),(R u121 Z2943 121),Z4160⟩,⟨Z787,(R u101 (R Z1904 u69 69) 101),Z3341,Z787⟩,⟨(R u84 Z1017 84),(R u106 Z2362 106),Z3949,(R u84 Z1017 84)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z1364 u28 28) u59 59),Z2781,(R Z4075 u56 56)⟩,⟨Z526,Z1591,(R u57 Z3118 57),Z526⟩,⟨Z806,(R u101 (R u71 Z1999 71) 101),Z3780,Z806⟩,⟨(R u30 Z1087 30),Z2414,(R Z3968 u100 100),(R u30 Z1087 30)⟩⟩,⟨⟨(R u71 Z321 71),(R u84 Z1428 84),Z2802,(R Z4106 u100 100)⟩,⟨(R Z597 u108 108),(R Z1654 u94 94),(R Z3205 u122 122),(R Z597 u108 108)⟩,⟨Z897,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3876,Z897⟩,⟨(R u71 Z1158 71),Z2485,Z4007,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z369 71),(R u30 Z1504 30),Z2902,Z4129⟩,⟨(R Z701 u94 94),(R Z1813 u100 100),Z3293,(R Z701 u94 94)⟩,⟨(R u84 Z947 84),(R u60 (R u44 Z2242 44) 60),Z3923,(R u84 Z947 84)⟩,⟨(R u84 Z1219 84),(R Z2591 u122 122),Z4027,(R u84 Z1219 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1224,(R Z2618 u59 59),Z4033⟩,⟨(R u65 Z418 65),(R u30 Z1509 30),Z2910,Z4142⟩,⟨(R u7 Z725 7),(R u37 Z1880 37),Z3304,(R u7 Z725 7)⟩,⟨Z969,(R u101 Z2311 101),(R Z3932 u56 56),Z969⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1279 121),(R u84 Z2686 84),(R Z4061 u56 56)⟩,⟨(R u106 Z484 106),Z1566,(R u121 Z3038 121),(R u106 Z484 106)⟩,⟨Z795,(R u101 Z1937 101),Z3570,Z795⟩,⟨(R u84 Z1022 84),Z2369,Z3955,(R u84 Z1022 84)⟩⟩,⟨⟨Z287,Z1388,Z2790,Z4084⟩,⟨Z541,Z1598,(R u121 Z3142 121),Z541⟩,⟨(R u65 Z849 65),(R Z2059 u100 100),Z3835,(R u65 Z849 65)⟩,⟨Z1108,Z2434,Z3974,Z1108⟩⟩,⟨⟨(R u71 Z331 71),Z1487,Z2837,(R Z4112 u100 100)⟩,⟨Z644,(R u37 (R u1 Z1677 1) 37),Z3211,Z644⟩,⟨(R u84 Z904 84),Z2170,Z3897,(R u84 Z904 84)⟩,⟨(R u71 Z1171 71),(R u121 Z2516 121),(R Z4013 u56 56),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1228,Z2643,(R Z4038 u100 100)⟩,⟨Z469,(R u30 Z1513 30),(R u121 Z2936 121),Z4148⟩,⟨(R u71 Z740 71),(R u101 Z1891 101),(R Z3311 u124 124),(R u71 Z740 71)⟩,⟨(R u84 Z1000 84),Z2332,Z3941,(R u84 Z1000 84)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1336 u94 94) u122 122),(R u101 Z2734 101),(R Z4067 u100 100)⟩,⟨Z493,Z1583,(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),Z493⟩,⟨Z799,(R u101 Z1941 101),Z3577,Z799⟩,⟨Z1058,(R u106 Z2373 106),Z3961,Z1058⟩⟩,⟨⟨(R Z296 u69 69),Z1392,Z2794,Z4092⟩,⟨Z573,Z1605,(R u121 Z3150 121),Z573⟩,⟨Z864,(R u121 (R u106 Z2096 106) 121),Z3860,Z864⟩,⟨(R Z1123 u94 94),Z2464,Z3979,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1495 u94 94),Z2847,Z4119⟩,⟨Z679,(R u101 (R u65 Z1704 65) 101),Z3257,Z679⟩,⟨Z908,(R Z2220 u108 108),Z3906,Z908⟩,⟨Z1182,(R u121 Z2529 121),Z4018,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1251 57),Z2647,Z4048⟩,⟨(R u106 Z476 106),(R u30 Z1517 30),(R u121 Z2940 121),(R Z4154 u56 56)⟩,⟨(R u71 Z749 71),(R u101 Z1898 101),Z3328,(R u71 Z749 71)⟩,⟨(R u84 Z1009 84),Z2358,Z3945,(R u84 Z1009 84)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1340 u94 94) u122 122),Z2758,Z4072⟩,⟨Z522,Z1588,(R u57 Z3111 57),Z522⟩,⟨Z803,(R u37 (R u7 Z1974 7) 37),Z3701,Z803⟩,⟨(R Z1073 u69 69),Z2385,Z3965,(R Z1073 u69 69)⟩⟩,⟨⟨(R u7 Z316 7),Z1423,Z2798,Z4102⟩,⟨Z593,Z1641,(R (R Z3179 u58 58) u64 64),Z593⟩,⟨(R u84 Z892 84),(R u106 Z2150 106),Z3868,(R u84 Z892 84)⟩,⟨(R Z1128 u94 94),(R Z2482 u108 108),Z4002,(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z366 71),(R u30 Z1501 30),Z2887,(R Z4124 u56 56)⟩,⟨Z685,(R u106 Z1758 106),Z3261,Z685⟩,⟨Z932,(R u60 (R u44 Z2231 44) 60),(R Z3916 u100 100),Z932⟩,⟨(R u84 Z1213 84),(R Z2563 u58 58),Z4023,(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1271 121),(R u60 Z2661 60),Z4055⟩,⟨Z480,Z1553,(R u121 Z2944 121),(R Z4163 u56 56)⟩,⟨Z788,(R u101 Z1932 101),Z3384,Z788⟩,⟨(R u84 Z1018 84),Z2365,Z3950,(R u84 Z1018 84)⟩⟩,⟨⟨(R u84 Z181 84),Z1378,Z2783,Z4077⟩,⟨Z529,Z1592,(R u121 Z3132 121),Z529⟩,⟨Z808,(R u101 (R u71 Z2000 71) 101),Z3784,Z808⟩,⟨(R u30 Z1091 30),Z2415,Z3969,(R u30 Z1091 30)⟩⟩,⟨⟨(R u71 Z322 71),(R u84 Z1431 84),Z2804,(R Z4107 u100 100)⟩,⟨(R Z598 u108 108),(R Z1655 u94 94),(R (R Z3206 u94 94) u122 122),(R Z598 u108 108)⟩,⟨Z899,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3880,Z899⟩,⟨(R u71 Z1161 71),(R Z2486 u108 108),Z4009,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z370 71),(R u30 Z1505 30),Z2906,Z4130⟩,⟨(R Z702 u94 94),(R Z1814 u100 100),Z3294,(R Z702 u94 94)⟩,⟨(R u84 Z948 84),(R u60 (R u44 Z2243 44) 60),Z3924,(R u84 Z948 84)⟩,⟨(R u84 Z1220 84),(R Z2592 u122 122),Z4028,(R u84 Z1220 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u84 Z1225 84),Z2630,Z4034⟩,⟨(R u65 Z424 65),(R u30 Z1510 30),Z2911,(R Z4143 u56 56)⟩,⟨(R u71 Z733 71),(R u37 (R Z1888 u5 5) 37),Z3305,(R u71 Z733 71)⟩,⟨(R u84 Z997 84),(R u101 Z2317 101),Z3936,(R u84 Z997 84)⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1280 121),(R (R Z2694 u100 100) u124 124),Z4063⟩,⟨(R u106 Z485 106),Z1580,(R u121 Z3039 121),(R u106 Z485 106)⟩,⟨Z796,(R u101 Z1938 101),Z3572,Z796⟩,⟨Z1050,Z2370,(R Z3956 u56 56),Z1050⟩⟩,⟨⟨Z290,Z1389,Z2791,Z4087⟩,⟨Z544,Z1600,(R u121 Z3143 121),Z544⟩,⟨(R u65 Z851 65),(R Z2060 u100 100),Z3854,(R u65 Z851 65)⟩,⟨Z1109,Z2435,Z3975,Z1109⟩⟩,⟨⟨(R u71 Z332 71),Z1490,Z2839,(R Z4113 u100 100)⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1692 65) 101),(R (R Z3232 u59 59) u64 64),(R Z647 u69 69)⟩,⟨(R u84 Z905 84),(R Z2217 u108 108),Z3898,(R u84 Z905 84)⟩,⟨(R u71 Z1172 71),(R u121 Z2519 121),Z4015,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1235,Z2644,Z4040⟩,⟨(R u106 Z470 106),(R u30 Z1514 30),(R u121 Z2937 121),(R Z4149 u56 56)⟩,⟨(R u71 Z742 71),(R u101 Z1892 101),(R Z3315 u124 124),(R u71 Z742 71)⟩,⟨(R u84 Z1001 84),Z2343,Z3942,(R u84 Z1001 84)⟩⟩,⟨⟨Z87,(R (R Z1337 u94 94) u122 122),(R u101 Z2736 101),Z4068⟩,⟨Z496,Z1584,Z3105,Z496⟩,⟨Z800,Z1957,Z3619,Z800⟩,⟨Z1064,(R u106 Z2374 106),Z3962,Z1064⟩⟩,⟨⟨(R Z298 u69 69),Z1393,Z2795,Z4094⟩,⟨Z574,Z1606,Z3155,Z574⟩,⟨Z882,(R u121 (R u106 Z2100 106) 121),Z3861,Z882⟩,⟨(R Z1124 u94 94),Z2465,Z3999,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1496 u94 94),Z2850,Z4120⟩,⟨Z680,Z1712,Z3258,Z680⟩,⟨Z909,(R Z2221 u108 108),Z3908,Z909⟩,⟨(R u84 Z1209 84),(R u121 Z2532 121),Z4019,(R u84 Z1209 84)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1265 121),(R u60 Z2649 60),Z4050⟩,⟨Z477,(R u30 Z1518 30),(R u121 Z2941 121),Z4156⟩,⟨(R u71 Z751 71),(R u101 Z1899 101),Z3335,(R u71 Z751 71)⟩,⟨(R u84 Z1012 84),Z2359,Z3947,(R u84 Z1012 84)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1341,Z2770,Z4073⟩,⟨Z523,Z1589,(R u57 Z3116 57),Z523⟩,⟨Z804,(R u101 (R u71 Z1988 71) 101),Z3756,Z804⟩,⟨(R Z1075 u69 69),Z2409,Z3966,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u84 Z1425 84),Z2799,(R Z4103 u100 100)⟩,⟨(R Z595 u108 108),Z1642,Z3187,(R Z595 u108 108)⟩,⟨(R u84 Z894 84),(R u106 Z2152 106),Z3874,(R u84 Z894 84)⟩,⟨(R u7 Z1148 7),(R Z2483 u108 108),Z4004,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z367 71),(R u30 Z1502 30),Z2888,(R Z4125 u56 56)⟩,⟨Z696,(R Z1761 u100 100),Z3262,Z696⟩,⟨Z935,(R u60 (R u44 Z2233 44) 60),Z3919,Z935⟩,⟨(R u84 Z1215 84),(R Z2588 u122 122),Z4024,(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1274 121),Z2674,Z4057⟩,⟨(R u106 Z481 106),Z1554,(R (R u121 Z2945 121) u122 122),(R Z4164 u56 56)⟩,⟨Z790,(R u101 Z1933 101),Z3385,Z790⟩,⟨(R u84 Z1019 84),(R u106 Z2366 106),Z3952,(R u84 Z1019 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1379,Z2784,Z4078⟩,⟨Z535,Z1594,(R u121 Z3136 121),Z535⟩,⟨Z811,Z2051,Z3787,Z811⟩,⟨Z1103,Z2420,Z3970,Z1103⟩⟩,⟨⟨(R u71 Z327 71),Z1432,Z2806,(R Z4108 u100 100)⟩,⟨Z628,(R Z1656 u94 94),(R (R Z3207 u94 94) u122 122),Z628⟩,⟨(R u84 Z901 84),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3881,(R u84 Z901 84)⟩,⟨(R u71 Z1163 71),(R Z2487 u108 108),Z4010,(R u71 Z1163 71)⟩⟩,⟨⟨Z386,(R u30 Z1506 30),Z2907,Z4131⟩,⟨(R Z703 u94 94),(R u44 Z1820 44),Z3298,(R Z703 u94 94)⟩,⟨(R u84 Z950 84),(R u101 Z2304 101),Z3926,(R u84 Z950 84)⟩,⟨(R u84 Z1221 84),(R Z2593 u122 122),Z4029,(R u84 Z1221 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u84 Z1226 84),Z2641,Z4035⟩,⟨Z440,(R u30 Z1511 30),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4145⟩,⟨(R u71 Z736 71),(R u101 Z1889 101),Z3306,(R u71 Z736 71)⟩,⟨(R u84 Z998 84),Z2325,Z3938,(R u84 Z998 84)⟩⟩,⟨⟨(R u65 Z69 65),Z1288,(R u37 Z2712 37),Z4064⟩,⟨(R u106 Z486 106),Z1581,(R u121 Z3040 121),(R u106 Z486 106)⟩,⟨Z797,(R u101 Z1939 101),Z3574,Z797⟩,⟨Z1051,Z2371,Z3958,Z1051⟩⟩,⟨⟨Z293,Z1390,Z2792,Z4088⟩,⟨Z545,Z1603,(R u121 Z3144 121),Z545⟩,⟨(R u65 Z854 65),(R Z2086 u42 42),Z3858,(R u65 Z854 65)⟩,⟨Z1112,(R u44 Z2436 44),(R Z3976 u56 56),Z1112⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1493,Z2841,Z4116⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1698 65) 101),(R (R Z3233 u59 59) u64 64),(R Z651 u69 69)⟩,⟨(R u84 Z906 84),(R Z2218 u108 108),Z3902,(R u84 Z906 84)⟩,⟨(R u71 Z1174 71),(R u121 Z2523 121),Z4016,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1239 57),Z2645,Z4043⟩,⟨Z472,(R u30 Z1515 30),(R u121 Z2938 121),Z4151⟩,⟨(R u71 Z745 71),(R u101 Z1895 101),Z3319,(R u71 Z745 71)⟩,⟨(R u84 Z1002 84),Z2345,Z3943,(R u84 Z1002 84)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1338 u122 122),Z2748,Z4069⟩,⟨Z499,Z1585,(R u57 Z3106 57),Z499⟩,⟨Z801,(R u37 (R u7 Z1971 7) 37),Z3663,Z801⟩,⟨Z1067,Z2375,Z3963,Z1067⟩⟩,⟨⟨(R u7 Z306 7),Z1421,Z2796,(R Z4096 u56 56)⟩,⟨Z577,(R (R Z1631 u28 28) u64 64),Z3158,Z577⟩,⟨(R Z885 u20 20),(R u121 Z2102 121),Z3862,(R Z885 u20 20)⟩,⟨(R Z1126 u94 94),Z2475,Z4000,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z364 71),(R Z1497 u94 94),Z2856,Z4121⟩,⟨Z682,(R u106 Z1755 106),Z3259,Z682⟩,⟨Z910,Z2222,Z3910,Z910⟩,⟨Z1210,Z2541,Z4021,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1268 121),Z2650,Z4052⟩,⟨Z478,(R u30 Z1519 30),(R u121 Z2942 121),(R Z4158 u56 56)⟩,⟨Z758,(R u101 Z1901 101),Z3339,Z758⟩,⟨(R u84 Z1014 84),(R u106 Z2361 106),(R Z3948 u100 100),(R u84 Z1014 84)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1363 u28 28) u59 59),Z2780,Z4074⟩,⟨Z525,Z1590,(R u57 Z3117 57),Z525⟩,⟨Z805,(R u101 (R u71 Z1997 71) 101),Z3776,Z805⟩,⟨Z1076,Z2411,Z3967,Z1076⟩⟩,⟨⟨(R u71 Z320 71),Z1426,Z2800,(R Z4104 u100 100)⟩,⟨(R Z596 u108 108),(R Z1653 u94 94),Z3192,(R Z596 u108 108)⟩,⟨Z895,(R u106 Z2161 106),Z3875,Z895⟩,⟨(R u7 Z1149 7),(R Z2484 u108 108),(R Z4005 u100 100),(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z368 71),(R u30 Z1503 30),Z2896,Z4128⟩,⟨(R Z699 u94 94),Z1773,Z3292,(R Z699 u94 94)⟩,⟨(R u84 Z945 84),(R u60 (R u44 Z2240 44) 60),Z3920,(R u84 Z945 84)⟩,⟨Z1217,(R Z2589 u122 122),Z4026,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1276 121),(R u84 Z2677 84),Z4058⟩,⟨(R u106 Z482 106),Z1557,(R u121 Z3036 121),Z4167⟩,⟨Z791,(R u101 Z1934 101),Z3390,Z791⟩,⟨(R u84 Z1020 84),(R u106 Z2367 106),Z3953,(R u84 Z1020 84)⟩⟩,⟨⟨(R Z189 u100 100),Z1381,Z2786,(R Z4080 u100 100)⟩,⟨Z538,Z1595,(R u121 Z3137 121),Z538⟩,⟨(R u65 Z840 65),Z2053,Z3789,(R u65 Z840 65)⟩,⟨Z1105,Z2430,Z3972,Z1105⟩⟩,⟨⟨(R u71 Z328 71),(R u84 Z1434 84),Z2833,(R Z4109 u100 100)⟩,⟨Z631,Z1657,(R (R Z3209 u94 94) u122 122),Z631⟩,⟨(R u84 Z902 84),(R (R u106 Z2168 106) u122 122),Z3883,(R u84 Z902 84)⟩,⟨(R u71 Z1167 71),Z2488,Z4011,(R u71 Z1167 71)⟩⟩,⟨⟨(R u1 Z402 1),(R u30 Z1507 30),Z2908,Z4140⟩,⟨(R Z704 u94 94),(R u37 Z1873 37),Z3299,(R Z704 u94 94)⟩,⟨(R u84 Z952 84),(R u101 Z2307 101),Z3928,(R u84 Z952 84)⟩,⟨Z1222,Z2594,(R Z4030 u56 56),Z1222⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
