import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94568200896536) (lf 155653) (lf 155653)) (lf 8707655931444491223180) (lf 1531270608053633044) (lf 8389615723)) (node (node (lf 1812111379) (lf 126455917625396) (lf 1812111379) (lf 1812111379)) (lf 105015642742935) (lf 139103322218709) (lf 3244303)) (node (node (lf 85837127663781805736230924) (lf 126457259802696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823350956087) (lf 61029942616135) (lf 3211591)) (node (lf 55528894341157) (lf 13490495625) (lf 132507057627309) (lf 3457393))) (node (node (node (lf 1630343) (lf 138548666662936) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 16711868629) (lf 140754468831452)) (node (node (lf 117108525703317) (lf 131953610063926) (lf 117108525703317) (lf 117108525703317)) (lf 105016045559979) (lf 69825364451415) (lf 3277083)) (node (node (lf 10805829787) (lf 16107823216) (lf 10805829787) (lf 10805829787)) (lf 140200551833759) (lf 16175145191) (lf 3178833)) (node (lf 56628003266595) (lf 6241787981) (lf 110621361578709332567638062) (lf 3473789))) (node (node (node (lf 95118293082253) (lf 131951865233436) (lf 95118293082253) (lf 95118293082253)) (lf 11879702701) (lf 16711950489) (lf 1153061708313116862)) (node (node (lf 18143619768341) (lf 138550948364346) (lf 18143619768341) (lf 18143619768341)) (lf 68723570860077) (lf 1585320401457348688) (lf 3178801)) (node (node (lf 35736342732817) (lf 125358687682646) (lf 35736342732817) (lf 35736342732817)) (lf 46734412161093) (lf 13355992209000642732074) (lf 3277149)) (node (lf 15637717129) (lf 909391) (lf 13577312605488242360368) (lf 12080021511))) (node (node (node (lf 1187857) (lf 126455380754476) (lf 1187857) (lf 1187857)) (lf 4094074901) (lf 51133398294557) (lf 3227907)) (node (node (lf 32437673631771) (lf 1695811) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021021) (lf 1892515) (lf 3359035)) (node (node (lf 1008894837687255184) (lf 139653278580836) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 963883583378350214) (lf 62129722662957) (lf 3539301)) (node (lf 102816082649251) (lf 132505178579145) (lf 1007735) (lf 14362001415)))) (node (node (node (node (lf 1327238) (lf 10201071640) (lf 1327238) (lf 1327238)) (lf 3288719399) (lf 14832803989) (lf 8523833435)) (node (node (lf 1220629) (lf 139650057355316) (lf 1220629) (lf 1220629)) (lf 12282282134) (lf 139103053717709) (lf 3162391)) (node (node (lf 8117414157133615890572) (lf 139651399532616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823216705583) (lf 13208400238713586106406) (lf 3408201)) (node (lf 10773348923200854310916) (lf 745551) (lf 9298240007368016167116) (lf 3359091))) (node (node (node (lf 9739988966106397196292) (lf 100066027552796) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040583343) (lf 15101255833) (lf 2089087)) (node (node (lf 116560313385109) (lf 12482773050) (lf 116560313385109) (lf 116560313385109)) (lf 855787295844155546) (lf 140202833862875) (lf 3522845)) (node (node (lf 14966579355) (lf 16913129596) (lf 14966579355) (lf 14966579355)) (lf 35738356260897) (lf 136905372803301) (lf 3375445)) (node (lf 12282290339) (lf 7315628109) (lf 140203773452463) (lf 3383707))) (node (node (node (lf 647199) (lf 98967589650476) (lf 647199) (lf 647199)) (lf 16174686353) (lf 6376104027) (lf 141304358969585)) (node (node (lf 2214797333) (lf 647232) (lf 2214797333) (lf 2214797333)) (lf 68723839311925) (lf 1585320401457250336) (lf 3375413)) (node (node (lf 53328528744465) (lf 138552827412566) (lf 53328528744465) (lf 53328528744465)) (lf 55530236715013) (lf 1958123) (lf 3375457)) (node (lf 127554490237064) (lf 1958095) (lf 141303419363505) (lf 12482723847))) (node (node (node (lf 3288604689) (lf 139649520484396) (lf 3288604689) (lf 3288604689)) (lf 103366241058964) (lf 68725987057741) (lf 3326211)) (node (node (lf 10404368998033204142098) (lf 15301640259) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100905906333) (lf 59930162274341) (lf 3162431)) (node (node (lf 2886000675) (lf 139653412798566) (lf 2886000675) (lf 2886000675)) (lf 44535120453701) (lf 68726792429645) (lf 3457383)) (node (lf 26941055131685) (lf 8855446076609906966728) (lf 1007667) (lf 15301640199)))) (node (node (node (node (lf 4630814725) (lf 13892780056) (lf 4630814725) (lf 4630814725)) (lf 4228243499) (lf 12618104422856248672278) (lf 2072701)) (node (node (lf 29139004497941) (lf 109963377180726) (lf 29139004497941) (lf 29139004497941)) (lf 4362510361) (lf 8265136760400524181660) (lf 3326231)) (node (node (lf 6375612447) (lf 14362992726) (lf 6375612447) (lf 6375612447)) (lf 96111964126363120197550110) (lf 1908841) (lf 3162443)) (node (lf 99517413499043) (lf 1794253) (lf 62129856929895) (lf 3252619))) (node (node (node (lf 13490135177) (lf 109961632350236) (lf 13490135177) (lf 13490135177)) (lf 62126769446959) (lf 15101239497) (lf 14093884496544902529086)) (node (node (lf 84023517438318590189256710) (lf 13893058618) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35738222026805) (lf 140202699612319) (lf 3309861)) (node (node (lf 1318945) (lf 123159530176596) (lf 1318945) (lf 1318945)) (lf 4362575921) (lf 16712081641) (lf 3490133)) (node (lf 15503646887) (lf 15906513101) (lf 1974385) (lf 3506559))) (node (node (node (lf 1302673) (lf 11543273516) (lf 1302673) (lf 1302673)) (lf 3557187619) (lf 14832853147) (lf 141304224751841)) (node (node (lf 84122774184073) (lf 15033172032) (lf 84122774184073) (lf 84122774184073)) (lf 68723570810925) (lf 15101321425) (lf 3522869)) (node (node (lf 87046200935750735069642768) (lf 131956428636256) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 97926681115943859833552900) (lf 62129722712165) (lf 3490145)) (node (lf 32438747504683) (lf 62128917192781) (lf 132507057660081) (lf 1105987))) (node (node (node (lf 11879456909) (lf 12080144436) (lf 11879456909) (lf 11879456909)) (lf 103366241058964) (lf 51132995575837) (lf 3514795)) (node (node (lf 102265185861787) (lf 16912449603) (lf 102265185861787) (lf 102265185861787)) (lf 1135011022027194524) (lf 1603338648727093284) (lf 3408193)) (node (node (lf 11476983971) (lf 16913465468) (lf 11476983971) (lf 11476983971)) (lf 57729796874309) (lf 139104396091627) (lf 3359083)) (node (lf 90673421238059478307651620) (lf 6107603027) (lf 8523800663) (lf 16107044871)))) (node (node (node (node (lf 581639) (lf 125354526933016) (lf 581639) (lf 581639)) (lf 91277957943850287122169894) (lf 14430036119) (lf 14020088513050138345532)) (node (node (lf 46731190509573) (lf 117659958689846) (lf 46731190509573) (lf 46731190509573)) (lf 34638576050203) (lf 53332690034719) (lf 3490073)) (node (node (lf 4228112407) (lf 15302516836) (lf 4228112407) (lf 4228112407)) (lf 140200551866551) (lf 62129454227529) (lf 3293515)) (node (lf 15369412773) (lf 1925339) (lf 69826572574767) (lf 3375485))) (node (node (node (lf 24740957888517) (lf 117658213859356) (lf 24740957888517) (lf 24740957888517)) (lf 62126769446929) (lf 14295834777) (lf 141304358887615)) (node (node (lf 118209782210711) (lf 125356808634426) (lf 118209782210711) (lf 118209782210711)) (lf 33539064504365) (lf 53332690051153) (lf 3309867)) (node (node (lf 53328528793625) (lf 16644735060) (lf 53328528793625) (lf 53328528793625)) (lf 565315) (lf 1925227) (lf 3424599)) (node (lf 11208532105) (lf 15906480269) (lf 62129454063665) (lf 10469212167))) (node (node (node (lf 1433735) (lf 116559775957036) (lf 1433735) (lf 1433735)) (lf 1482805) (lf 53332555817045) (lf 1157564759124345056)) (node (node (lf 10268876937) (lf 2031680) (lf 10268876937) (lf 10268876937)) (lf 103916399665309) (lf 1892581) (lf 3211577)) (node (node (lf 123705863938193) (lf 126459138850916) (lf 123705863938193) (lf 123705863938193)) (lf 56630687899719) (lf 59930565189677) (lf 3391845)) (node (lf 58827831861283) (lf 62128917192721) (lf 8892402629997261095088) (lf 1105999))) (node (node (node (lf 11879587985) (lf 116560312827956) (lf 11879587985) (lf 11879587985)) (lf 4228309015) (lf 123709890977949) (lf 3178765)) (node (node (lf 33537319477269) (lf 116561655005256) (lf 33537319477269) (lf 33537319477269)) (lf 35738356244511) (lf 15369543845) (lf 3522881)) (node (lf 29140078338083) (lf 12101532526851584983048) (lf 139104396091621) (lf 3309935)) (node (lf 130304812884133) (lf 1744981) (lf 7986667575) (lf 16912539772))))) (node (node (node (node (node (lf 286739) (lf 98966247473176) (lf 286739) (lf 286739)) (lf 8707709974640019669132) (lf 12544200348022960848916) (lf 8389615707)) (node (node (lf 1812127763) (lf 131953475846196) (lf 1812127763) (lf 1812127763)) (lf 104465886920854) (lf 139103322218701) (lf 3260687)) (node (node (lf 86322065875085) (lf 131954818023496) (lf 86322065875085) (lf 86322065875085)) (lf 69823350956079) (lf 65428391780423) (lf 3227975)) (node (lf 55528357404677) (lf 14027399305) (lf 139104127590605) (lf 3482023))) (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 14430150809) (lf 140754468831420)) (node (node (lf 117110136316053) (lf 16644489270) (lf 117110136316053) (lf 117110136316053)) (lf 105016045559963) (lf 69825364418591) (lf 3326235)) (node (node (lf 12819112095) (lf 2031695) (lf 12819112095) (lf 12819112095)) (lf 860289795624386718) (lf 136904835915977) (lf 3211601)) (node (lf 56628540203047) (lf 7315529805) (lf 140203907735787) (lf 3506557))) (node (node (node (lf 112711552966797) (lf 16644276252) (lf 112711552966797) (lf 112711552966797)) (lf 16174686383) (lf 16711753881) (lf 140203706269886)) (node (node (lf 13745439023113) (lf 139650460008506) (lf 13745439023113) (lf 13745439023113)) (lf 68723570860061) (lf 12986944728738600452128) (lf 3211569)) (node (node (lf 53328528777233) (lf 126458199326806) (lf 53328528777233) (lf 53328528777233)) (lf 55530505183301) (lf 16040960235) (lf 3211615)) (node (lf 96768164659336) (lf 1712335) (lf 13577312604388730732592) (lf 12080701492))) (node (node (node (lf 3288473613) (lf 131952938975276) (lf 3288473613) (lf 3288473613)) (lf 3557072917) (lf 53332555767885) (lf 3252619)) (node (node (lf 32437539397651) (lf 14227767363) (lf 32437539397651) (lf 32437539397651)) (lf 103915996946589) (lf 1925283) (lf 3391803)) (node (node (lf 1335331) (lf 131956831289446) (lf 1335331) (lf 1335331)) (lf 1035941177416278150) (lf 68727060930637) (lf 3359079)) (node (lf 129205167022243) (lf 132506252353741) (lf 974931) (lf 14362402902)))) (node (node (node (node (lf 2483101701) (lf 10201096216) (lf 2483101701) (lf 2483101701)) (lf 4228259887) (lf 1761367) (lf 8523833403)) (node (node (lf 46730922074131) (lf 102266795671606) (lf 46730922074131) (lf 46730922074131)) (lf 4362526773) (lf 121510330736797) (lf 3211543)) (node (node (lf 1302559) (lf 14227767375) (lf 1302559) (lf 1302559)) (lf 69823216705567) (lf 108203214782563847118569510) (lf 3424585)) (node (lf 11611185315) (lf 876623) (lf 8855504637150434525356) (lf 3391859))) (node (node (node (lf 9740205138888510980100) (lf 102265050841116) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1450033) (lf 16711868617) (lf 69827243663455)) (node (node (lf 1237015) (lf 12482797626) (lf 1237015) (lf 1237015)) (lf 103366643761306) (lf 140202833862871) (lf 3522847)) (node (node (lf 12819095703) (lf 17046683727) (lf 12819095703) (lf 12819095703)) (lf 4362592305) (lf 16175145189) (lf 3391829)) (node (lf 15503515811) (lf 6241755149) (lf 8855513644349823500462) (lf 3408255))) (node (node (node (lf 647215) (lf 100067101294636) (lf 647215) (lf 647215)) (lf 1080961229026328720) (lf 6376087579) (lf 141304358969569)) (node (node (lf 1677893641) (lf 1695808) (lf 1677893641) (lf 1677893641)) (lf 35738221912093) (lf 1585320401323032608) (lf 3424565)) (node (node (lf 53330676293657) (lf 139652339056726) (lf 53330676293657) (lf 53330676293657)) (lf 55531042086981) (lf 16040943787) (lf 3408225)) (node (lf 127555161342088) (lf 1712209) (lf 132507191877809) (lf 12483354682))) (node (node (node (lf 5436088337) (lf 100067638165556) (lf 5436088337) (lf 5436088337)) (lf 12617949348) (lf 53332555702301) (lf 3350935)) (node (node (lf 10404369013426501148690) (lf 15435874371) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 851282596235411612) (lf 1603340847951945796) (lf 3277119)) (node (node (lf 11208532131) (lf 16644964464) (lf 11208532131) (lf 11208532131)) (lf 57729259987013) (lf 68726792429613) (lf 3506535)) (node (lf 24741897609229) (lf 8265082710607389065360) (lf 679987) (lf 15301927012)))) (node (node (node (node (lf 73735) (lf 116558433779736) (lf 73735) (lf 73735)) (lf 7449468971) (lf 12618104419007622332438) (lf 1711436586065690716)) (node (node (lf 46731190542357) (lf 12214460470) (lf 46731190542357) (lf 46731190542357)) (lf 171528109342772) (lf 1826911) (lf 3408153)) (node (node (lf 2080595991) (lf 15033172047) (lf 2080595991) (lf 2080595991)) (lf 96114251522628260181950494) (lf 62129454243941) (lf 3195211)) (node (lf 125906229436579) (lf 1925325) (lf 69826572574827) (lf 3449251))) (node (node (node (lf 900803498022609030) (lf 10469629980) (lf 900803498022609030) (lf 900803498022609030)) (lf 35737416605713) (lf 16711950549) (lf 14093884496544902398014)) (node (node (lf 84023517546408279781031942) (lf 116560715481146) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35738222026797) (lf 8265145767599913156766) (lf 3326245)) (node (node (lf 18144022470681) (lf 125358553464916) (lf 18144022470681) (lf 18144022470681)) (lf 4362575905) (lf 16175145161) (lf 3539285)) (node (lf 127005875298467) (lf 14832738501) (lf 62129856946257) (lf 3539327))) (node (node (node (lf 1433745) (lf 109962706092076) (lf 1433745) (lf 1433745)) (lf 3557187603) (lf 14967070875) (lf 141304224686305)) (node (node (lf 10268893333) (lf 15301640256) (lf 10268893333) (lf 10268893333)) (lf 68723570810909) (lf 15101305041) (lf 3408183)) (node (node (lf 123705863954589) (lf 16644833376) (lf 123705863954589) (lf 123705863954589)) (lf 116561924391109) (lf 68727060930667) (lf 3514795)) (node (lf 32438613270563) (lf 62128917192777) (lf 141303419117745) (lf 13422362631))) (node (node (node (lf 10805715081) (lf 109963242962996) (lf 10805715081) (lf 10805715081)) (lf 1499191) (lf 68725718556701) (lf 3547567)) (node (node (lf 119857371906203) (lf 17046683715) (lf 119857371906203) (lf 119857371906203)) (lf 1564735) (lf 1603340847750348836) (lf 3440961)) (node (node (lf 1368227) (lf 17047683198) (lf 1368227) (lf 1368227)) (lf 44535120437257) (lf 132507057873069) (lf 3457387)) (node (lf 90673421238059478307602444) (lf 5704933395) (lf 8523800631) (lf 16107233392)))) (node (node (node (node (lf 1122439) (lf 126454038577176) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 122060220711062) (lf 1711436585126035516)) (node (node (lf 46732801187861) (lf 123157516910646) (lf 46732801187861) (lf 46732801187861)) (lf 67624193450011) (lf 69825498701911) (lf 3522841)) (node (node (lf 6375596055) (lf 15435874383) (lf 6375596055) (lf 6375596055)) (lf 140200551866543) (lf 1621357445551800392) (lf 3342667)) (node (lf 125906229502117) (lf 128657491869900) (lf 69826438324327) (lf 3391869))) (node (node (node (lf 42334217805837) (lf 123155772080156) (lf 42334217805837) (lf 42334217805837)) (lf 11216124826914795126800) (lf 16711852185) (lf 140754603065566)) (node (node (lf 963857191877664902) (lf 126456320278586) (lf 963857191877664902) (lf 963857191877664902)) (lf 33539064504349) (lf 53332690051105) (lf 3457325)) (node (node (lf 53330676293663) (lf 138552693194836) (lf 53330676293663) (lf 53330676293663)) (lf 581699) (lf 7449976939) (lf 3473751)) (node (lf 15637733541) (lf 663631) (lf 13577312605488510992464) (lf 10470088732))) (node (node (node (lf 1695903) (lf 117659287601196) (lf 1695903) (lf 1695903)) (lf 4094074931) (lf 68725987057755) (lf 1157564758855909600)) (node (node (lf 720660063086346376) (lf 16912449600) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100906021045) (lf 1925349) (lf 3227961)) (node (node (lf 123705863905425) (lf 131956697071716) (lf 123705863905425) (lf 123705863905425)) (lf 98530627489893313900199942) (lf 68726792478765) (lf 3424613)) (node (lf 10994736874783114616866) (lf 101553310987325458780586000) (lf 9445818464107209818288) (lf 1695879))) (node (node (node (lf 14027202705) (lf 117659824472116) (lf 14027202705) (lf 14027202705)) (lf 7986470967) (lf 139103053766869) (lf 3326221)) (node (node (lf 51131384602653) (lf 117661166649416) (lf 51131384602653) (lf 51131384602653)) (lf 69823350956091) (lf 130307766132901) (lf 3547567)) (node (lf 55528357404707) (lf 12101532530700077023240) (lf 132507057823917) (lf 3375473)) (node (lf 130304812884109) (lf 46734814781461) (lf 17249018089) (lf 17046683655))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100065759117336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488437388) (lf 1531274456545656852) (lf 8389615675)) (node (node (lf 3422773267) (lf 16644472884) (lf 3422773267) (lf 3422773267)) (lf 12752183462) (lf 123709890863261) (lf 3293455)) (node (node (lf 8117288054694580748428) (lf 16644636744) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823350956063) (lf 13208400242012188368966) (lf 3342663)) (node (lf 55528894275589) (lf 8560226109437932765320) (lf 139104127590573) (lf 3506545))) (node (node (node (lf 40133852209157) (lf 94568469331996) (lf 40133852209157) (lf 40133852209157)) (lf 12819226791) (lf 15101255881) (lf 140754468700348)) (node (node (lf 117110136348821) (lf 138550679928886) (lf 117110136348821) (lf 117110136348821)) (lf 104466222637226) (lf 105785658228184424664121374) (lf 3391773)) (node (node (lf 10671579287) (lf 2031823) (lf 10671579287) (lf 10671579287)) (lf 1144019321196232862) (lf 16712016103) (lf 3260753)) (node (lf 10846928735012479320070) (lf 5436448781) (lf 140203907735783) (lf 3539325))) (node (node (node (lf 385041) (lf 138548935098396) (lf 385041) (lf 385041)) (lf 11879686289) (lf 1117015867253227720) (lf 141304359002361)) (node (node (lf 1677910037) (lf 548928) (lf 1677910037) (lf 1677910037)) (lf 35738221977645) (lf 1585320401457348640) (lf 3309873)) (node (node (lf 53330676293661) (lf 131955757547606) (lf 53330676293661) (lf 53330676293661)) (lf 55531042054213) (lf 1941739) (lf 3277151)) (node (lf 127555161342116) (lf 1695943) (lf 132507192107241) (lf 12214255623))) (node (node (node (lf 5435957261) (lf 16644407340) (lf 5435957261) (lf 5435957261)) (lf 11363464594523139899412) (lf 68725987057749) (lf 3285391)) (node (node (lf 50031738724379) (lf 14362001475) (lf 50031738724379) (lf 50031738724379)) (lf 139100905971885) (lf 128658297356450) (lf 3473723)) (node (node (lf 2617548835) (lf 16644882534) (lf 2617548835) (lf 2617548835)) (lf 1035945575865442438) (lf 68727060930605) (lf 3408231)) (node (lf 1053937981860438178) (lf 132505178546321) (lf 974899) (lf 15033171975)))) (node (node (node (node (lf 4630585349) (lf 109961363914776) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 65427317907527) (lf 8255266875)) (node (node (lf 46731190509587) (lf 12214337590) (lf 46731190509587) (lf 46731190509587)) (lf 3691421721) (lf 139103053717661) (lf 3227927)) (node (node (lf 2214846487) (lf 14228774996) (lf 2214846487) (lf 2214846487)) (lf 69823216672815) (lf 13208400242012120989734) (lf 3457353)) (node (lf 12148056227) (lf 12175328519692063703106) (lf 9298226494919463764140) (lf 3424627))) (node (node (node (lf 10268844169) (lf 10469507100) (lf 10268844169) (lf 10268844169)) (lf 35737416622125) (lf 14430052505) (lf 69826438225983)) (node (node (lf 47832447000599) (lf 109963645616186) (lf 47832447000599) (lf 47832447000599)) (lf 104466155389082) (lf 140202833862815) (lf 3178785)) (node (node (lf 14966579351) (lf 17047347326) (lf 14966579351) (lf 14966579351)) (lf 4362592289) (lf 16712016101) (lf 3424597)) (node (lf 12282355879) (lf 100344827939109294114897932) (lf 9372026984762365821102) (lf 3441023))) (node (node (node (lf 9961593105864873607174) (lf 102266124582956) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691421747) (lf 6107586587) (lf 141304358904033)) (node (node (lf 2214797321) (lf 14227767360) (lf 2214797321) (lf 2214797321)) (lf 68723839311917) (lf 15101321437) (lf 3473717)) (node (node (lf 53330676293649) (lf 125359358771296) (lf 53330676293649) (lf 53330676293649)) (lf 55531042021381) (lf 1925291) (lf 3440993)) (node (lf 127555161325704) (lf 53331750395977) (lf 141303419347177) (lf 524295))) (node (node (node (lf 5436219409) (lf 102266661453876) (lf 5436219409) (lf 5436219409)) (lf 12617949332) (lf 68725987057693) (lf 3416479)) (node (node (lf 102815008792731) (lf 16107044931) (lf 102815008792731) (lf 102815008792731)) (lf 1135011022429913260) (lf 1603340847951945764) (lf 3350935)) (node (node (lf 11476967587) (lf 138554572243056) (lf 11476967587) (lf 11476967587)) (lf 40136939708425) (lf 59930162339885) (lf 3539303)) (node (lf 59926403964965) (lf 8855446076609906966672) (lf 1666398940255895602) (lf 15435874311)))) (node (node (node (node (lf 188423) (lf 117657945423896) (lf 188423) (lf 188423)) (lf 7449468967) (lf 12618104422856248573974) (lf 1711436586065690684)) (node (node (lf 46730922074117) (lf 13893025846) (lf 46730922074117) (lf 46730922074117)) (lf 171527438237720) (lf 53332690034775) (lf 3424537)) (node (node (lf 4228112411) (lf 15034081376) (lf 4228112411) (lf 4228112411)) (lf 105015911309487) (lf 57731273498697) (lf 3244363)) (node (lf 12148121765) (lf 1794255) (lf 69826572574823) (lf 3187075))) (node (node (node (lf 1155085) (lf 13892812828) (lf 1155085) (lf 1155085)) (lf 62126769446957) (lf 15101239449) (lf 14093884496544365527102)) (node (node (lf 100615985504407) (lf 117660227125306) (lf 100615985504407) (lf 100615985504407)) (lf 35738222026781) (lf 9371954918370892693662) (lf 3227943)) (node (node (lf 35736342749213) (lf 126458065109076) (lf 35736342749213) (lf 35736342749213)) (lf 4362477601) (lf 16712016073) (lf 3359063)) (node (lf 8486322024707295297670) (lf 15906480325) (lf 62129856946225) (lf 10200743943))) (node (node (node (lf 1695889) (lf 11543371820) (lf 1695889) (lf 1695889)) (lf 3959873587) (lf 122060556427418) (lf 141303956250849)) (node (node (lf 10805780631) (lf 15435874368) (lf 10805780631) (lf 10805780631)) (lf 68723570745373) (lf 17248821469) (lf 3506487)) (node (node (lf 88521223381137) (lf 138553498501216) (lf 88521223381137) (lf 88521223381137)) (lf 125358554284229) (lf 62129722712109) (lf 3539297)) (node (lf 58827831877675) (lf 53331750363153) (lf 9445818464107210014928) (lf 13422878792))) (node (node (node (lf 11879456905) (lf 12080242740) (lf 11879456905) (lf 11879456905)) (lf 4228309043) (lf 105181121531399715726917660) (lf 3178761)) (node (node (lf 1286173) (lf 13422420040) (lf 1286173) (lf 1286173)) (lf 35738356244535) (lf 13134568226422339960868) (lf 3473729)) (node (node (lf 1400995) (lf 139654889193596) (lf 1400995) (lf 1400995)) (lf 12101532530700077023300) (lf 139104127639781) (lf 3211631)) (node (lf 103915728511147) (lf 6107619411) (lf 7986798679) (lf 2031623)))) (node (node (node (node (lf 1237127) (lf 131951596797976) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 15101255893) (lf 141304224653533)) (node (node (lf 46732801122309) (lf 125356540198966) (lf 46732801122309) (lf 46732801122309)) (lf 94905178124558541550665770) (lf 53332690001951) (lf 3195163)) (node (node (lf 6375858207) (lf 15436734566) (lf 6375858207) (lf 6375858207)) (lf 140200551866527) (lf 136904835916005) (lf 3457357)) (node (lf 1026919682631049378) (lf 1679437) (lf 69826438291503) (lf 3416479))) (node (node (node (lf 9887797112474236461060) (lf 125354795368476) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11216124835161333678096) (lf 16711950537) (lf 140754603065534)) (node (node (lf 963870386419851398) (lf 131953878499386) (lf 963870386419851398) (lf 963870386419851398)) (lf 68723570860085) (lf 53332689952801) (lf 3522861)) (node (node (lf 35736342732825) (lf 139652204838996) (lf 35736342732825) (lf 35736342732825)) (lf 680003) (lf 7315742763) (lf 3490135)) (node (lf 11879637129) (lf 647239) (lf 13577312605488510992432) (lf 11543085063))) (node (node (node (lf 1695919) (lf 123156845821996) (lf 1695919) (lf 1695919)) (lf 3557187605) (lf 53332555816989) (lf 3187075)) (node (node (lf 1269787) (lf 17046683712) (lf 1269787) (lf 1269787)) (lf 103916399599773) (lf 1876131) (lf 3277113)) (node (node (lf 1008894837821505688) (lf 16644866148) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 98531217785703672605851654) (lf 68727060930661) (lf 3457381)) (node (lf 102816082665643) (lf 101553901283135817486237712) (lf 9445818464106941382832) (lf 14227767303))) (node (node (node (lf 7674638256168252833928) (lf 123157382692916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691307031) (lf 121510733455517) (lf 3162383)) (node (node (lf 85837127663781805736280084) (lf 123158724870216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356211759) (lf 1062977070777794724) (lf 3178821)) (node (lf 55528894275619) (lf 12101532530700077006856) (lf 139104396091597) (lf 3408241)) (node (lf 6936768500368374268044) (lf 1531274456545771588) (lf 17181909224) (lf 17046757502))))) (node (node (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (lf 3288719403) (lf 14832804037) (lf 8523833451)) (node (node (lf 5570256915) (lf 138550545711156) (lf 5570256915) (lf 5570256915)) (lf 12752183446) (lf 139103322218653) (lf 3326223)) (node (node (lf 8117414157133615939732) (lf 138551887888456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216705591) (lf 13208400242012188368934) (lf 3375433)) (node (lf 10773132750418740527108) (lf 647245) (lf 139104127393965) (lf 3539313))) (node (node (node (lf 40133852274697) (lf 98966515908636) (lf 40133852274697) (lf 40133852274697)) (lf 16040452263) (lf 16711950551) (lf 139104060407996)) (node (node (lf 116558702772373) (lf 139650191573046) (lf 116558702772373) (lf 116558702772373)) (lf 104466222637210) (lf 105785658223678075989245982) (lf 3440925)) (node (node (lf 12819095707) (lf 16912449615) (lf 12819095707) (lf 12819095707)) (lf 4362592317) (lf 15638257865) (lf 3342673)) (node (lf 10847144907794593103878) (lf 6241755205) (lf 132507192058031) (lf 3359103))) (node (node (node (lf 647185) (lf 139648446742556) (lf 647185) (lf 647185)) (lf 16174686381) (lf 1008923978503880856) (lf 141304359002353)) (node (node (lf 2214797335) (lf 13422362688) (lf 2214797335) (lf 2214797335)) (lf 35738221977629) (lf 12986944728738600452128) (lf 3326257)) (node (node (lf 35736342700049) (lf 16644751446) (lf 35736342700049) (lf 35736342700049)) (lf 46734143692805) (lf 15906726059) (lf 3318163)) (node (lf 1044931881714614408) (lf 1827023) (lf 132507192107217) (lf 12214919222))) (node (node (node (lf 5435957257) (lf 138550008840236) (lf 5435957257) (lf 5435957257)) (lf 103915996881045) (lf 53332555767837) (lf 3293443)) (node (node (lf 50031738707987) (lf 15033172035) (lf 50031738707987) (lf 50031738707987)) (lf 139100905971869) (lf 1876069) (lf 3522875)) (node (node (lf 2885984291) (lf 138553901154406) (lf 2885984291) (lf 2885984291)) (lf 1646665) (lf 62129722466349) (lf 3424615)) (node (lf 1417261) (lf 132506252353681) (lf 1007699) (lf 15033491552)))) (node (node (node (node (lf 2483200005) (lf 10201194520) (lf 2483200005) (lf 2483200005)) (lf 3154468903) (lf 12618104422856248672326) (lf 8255135803)) (node (node (lf 46732801122323) (lf 12214362166) (lf 46732801122323) (lf 46732801122323)) (lf 4362526745) (lf 139103053652125) (lf 3277079)) (node (node (lf 4228128799) (lf 14362001487) (lf 4228128799) (lf 4228128799)) (lf 69823216672799) (lf 1071984270166769830) (lf 3490121)) (node (lf 15369281699) (lf 1695949) (lf 1957999) (lf 3506547))) (node (node (node (lf 13490069641) (lf 10469531676) (lf 13490069641) (lf 13490069641)) (lf 62125695688749) (lf 16711868569) (lf 14093884496544902529118)) (node (node (lf 84022336846697872777953286) (lf 12482895930) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1548349) (lf 140202699612375) (lf 3211553)) (node (node (lf 14966841503) (lf 117661971955796) (lf 14966841503) (lf 14966841503)) (lf 35738356162593) (lf 15638241481) (lf 3473749)) (node (lf 15503581351) (lf 14832771277) (lf 9372022478413690945710) (lf 3473791))) (node (node (node (lf 1187975) (lf 11543248940) (lf 1187975) (lf 1187975)) (lf 3959857203) (lf 14967087323) (lf 141304224751857)) (node (node (lf 10330320810210796666888) (lf 14362001472) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723839311901) (lf 123710025212113) (lf 3506485)) (node (node (lf 87045020344130017658339344) (lf 126458870415456) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 97926681079912863791333380) (lf 1941613) (lf 3473761)) (node (lf 1400875) (lf 62127843418185) (lf 141303419347121) (lf 1105984))) (node (node (node (lf 9731940489) (lf 12080119860) (lf 9731940489) (lf 9731940489)) (lf 12148048020) (lf 68725718556749) (lf 3449251)) (node (node (lf 120409073885339) (lf 2031683) (lf 120409073885339) (lf 120409073885339)) (lf 1135011022429847708) (lf 13134568226422339960868) (lf 3375425)) (node (node (lf 1351843) (lf 139654083887216) (lf 1351843) (lf 1351843)) (lf 44535120453641) (lf 68726792233005) (lf 3228009)) (node (lf 26941055082509) (lf 5839167571) (lf 8523800679) (lf 15436144742)))) (node (node (node (node (lf 319495) (lf 123155503644696) (lf 319495) (lf 319495)) (lf 7449600047) (lf 14967038103) (lf 1711436586065559612)) (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (lf 1531963) (lf 69825498701915) (lf 3473689)) (node (node (lf 6375596059) (lf 15301640271) (lf 6375596059) (lf 6375596059)) (lf 105015911309471) (lf 62129454243913) (lf 3260747)) (node (lf 15369347237) (lf 1925327) (lf 62129856897071) (lf 3219847))) (node (node (node (lf 24740957921293) (lf 116558702215196) (lf 24740957921293) (lf 24740957921293)) (lf 62125695672337) (lf 16711852233) (lf 14093884494345342271550)) (node (node (lf 118209782161559) (lf 123157785346106) (lf 118209782161559) (lf 118209782161559)) (lf 68723839311931) (lf 1843297) (lf 3260711)) (node (node (lf 35736342749209) (lf 131955623329876) (lf 35736342749209) (lf 35736342749209)) (lf 11806208975238779502624) (lf 9150666052579048063176) (lf 3408215)) (node (lf 11879637157) (lf 15906611405) (lf 62129856716849) (lf 10201653272))) (node (node (node (lf 1302663) (lf 13892943916) (lf 1302663) (lf 1302663)) (lf 3959840803) (lf 1810525) (lf 1157564759124410592)) (node (node (lf 10268893321) (lf 16107044928) (lf 10268893321) (lf 10268893321)) (lf 103916399665325) (lf 9445746397716005126304) (lf 3522871)) (node (node (lf 123705863938201) (lf 139653010145376) (lf 123705863938201) (lf 123705863938201)) (lf 125358554316997) (lf 68726792478821) (lf 3375461)) (node (lf 32438747488291) (lf 62127843385361) (lf 9445818464107210014896) (lf 1695751))) (node (node (node (lf 14026940553) (lf 13893009460) (lf 14026940553) (lf 14026940553)) (lf 3691405335) (lf 139103322218715) (lf 3326217)) (node (node (lf 51129237069845) (lf 13893173320) (lf 51129237069845) (lf 51129237069845)) (lf 35738356244527) (lf 15906676933) (lf 3506497)) (node (lf 1351717) (lf 12101424440460528091144) (lf 139104127639725) (lf 3285391)) (node (lf 130304812916909) (lf 5839151123) (lf 7986798647) (lf 2031751)))) (node (node (node (node (lf 1368199) (lf 16644243480) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 14430150857) (lf 141304224653501)) (node (node (lf 99516339658901) (lf 126456051843126) (lf 99516339658901) (lf 99516339658901)) (lf 94905178124558541550665754) (lf 69825498701855) (lf 3244315)) (node (node (lf 86441664369572614550798358) (lf 16107044943) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551833775) (lf 136905372803303) (lf 3490125)) (node (lf 1368103) (lf 5436448837) (lf 110620845065368920025317422) (lf 3441021))) (node (node (node (lf 9887797121270329483268) (lf 126454307012636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11216124835161333661712) (lf 15101141145) (lf 140754602934462)) (node (node (lf 1253401) (lf 16644522042) (lf 1253401) (lf 1253401)) (lf 33539064438813) (lf 53332555735073) (lf 3522863)) (node (node (lf 53328528777241) (lf 123159664394326) (lf 53328528777241) (lf 53328528777241)) (lf 1613893) (lf 7449960491) (lf 3539287)) (node (lf 11879620745) (lf 778319) (lf 13577312605488510795824) (lf 11543830572))) (node (node (node (lf 927837191354318982) (lf 125355869110316) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094074917) (lf 68725718605909) (lf 3195139)) (node (node (lf 17044376608787) (lf 13422362691) (lf 17044376608787) (lf 17044376608787)) (lf 139100906021037) (lf 1925351) (lf 3309881)) (node (node (lf 1008894837821472912) (lf 138553766936676) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 98531217821735768159698950) (lf 62129722662989) (lf 3506533)) (node (lf 102815948431523) (lf 101553901350691461298487312) (lf 9445818463007429755056) (lf 14228185172))) (node (node (node (lf 1543675923) (lf 125356405981236) (lf 1543675923) (lf 1543675923)) (lf 93696104730988573316399126) (lf 139103053766813) (lf 3211535)) (node (node (lf 85837127663780156267462668) (lf 125357748158536) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 35738356211743) (lf 1892455) (lf 3227973)) (node (lf 29140078338053) (lf 13490512009) (lf 139104396091565) (lf 3441009)) (node (lf 8707709976289488486564) (lf 1531274456545771540) (lf 8523849851) (lf 85772107743256))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18145acc46d0c2d1c6e38d838c96af0a3c4534b5588f6115252dc289050e089452d4b53835a0a125a8cb43169f2b8430b4b4d857a29da5a5c2b7131d2d26011817703852d1e1f7834508022d1653384ea968711941ff4b418bce0ffa59fc19f05112cf61a284ea96770b8c1354b398926106a59bc619166b2b841ff4b3387a62cc630a8b2f93ea170a596c1a914092cae1ac850896531854593c75d09d529be09f84ca8ebb29bc3ae469b8aba185234ac7930d2919ce339869a964b0a4446e467f8cfe0132591c3590a092c86051826c933b26741324b1f814a09b258ec3dd1637013439087950cf92c660d88284962f02ac5504b158c9e2682589c65112ad27de1e984ca8e2b1c541c649bb93ee2c223c4c3ef0bea10044dd87290f521e22588c3450a3213d2587c09b161b119c5844b0b868a291a584c34508092c1e1798284960b0fbc4a54b03816e0a1a580c09708011c5e0d482848ccb0e34332871695ff067c28446998ea61a6257ec0b705112bee28884ea8e6b17c42ff849b08ca18cc54f86168dd71ea439a4313809a0c4c34187770dd52be603c805e93a327443704af78f7626b257ac24300bd2bce27080088e2315c42be839a8cbb1974388838c95e3165424d863495df08e4576c3d90b8526de2ff861482c3093c15e8265136e18520aec15d00a20582575c3ef082118de1bc806706e918d631b85e10c692ba6305829c844f17942f48632843f089c10f81ca95cf181417a8ae58c2e2b8e4da833695c31e7c396c7930e592b7e04f8ac095bb077c1524adb8bd2185a566cacd00be2b660768317054d2b360ee8acc95af08940e54ad58b2a16ea569c71307192b4612a82f5053d2b3e1438804959b0c541524acb8a9e1882564c6450c4929463e78a50958f0abc1364ac585662302561c19904dd2b06173826c957f0c6c18e805e957b12ac31f4abb8316070a55cc0ed05552ade0ef82aa8d230c5c143466b8d220e34335871a956b16542e04ab3893618ca4e2c9c505492ac6120805e955f027c1364aad835a0c541414aab859a15ac30d4aa9890e1892553c2e70c492a963db89ec9547029453f43b585e60cda1abc3b506ad2a861798286953f27bc3cc4a9d839605ac0e64a9b88ca132a506ca0d0ec52a660d6805e952f0b244104a9583be07fa549c319050d2a4612181ca951f0b141648866951b138c1cd4a8b831e0722515c19114551a963ce86a49513153c22b8620950f0654542c2470399265e31084db132d0ed61da83b30c412a0e0ca8a2a950315e43104a7f931209ba53ec5ff0ad6185253dc9b10a1129e617982ac94ef181430b4a758bce185a539c64f0bf929c60f98a530c2929be3c187a094db029c1374a6b82e20022534c1a90011299e3ae87830e5d299600f800894c706a41414a618ea61e8a52fc72b0985297610e8a5b8246017a52cc7cf1359295e0048a5583520a22354c6730d51294e3d086bb8f061aea528c2af13d9293e3be87598f3a1d62526c46713ed292e3e189ac833b07340e5816b033919b63ac866d0efa170a524c66d0e96132a337c66f0e99291e1f78400948b15fc3114a4389b2206a520c4d9110128fe345869d8f2e1a7251ec7f3001128ee3e7898894731fdc00449f789961cae4fb872a946f06541374a35831628ce3e18008946316143114a2f8f7e0022516c7b7135928ae172826a945316143134a27832a217a512c7b713da200a511c443087224e2510c7df121a017a50fc7cf00111d6e3c9875a943b1f2c0044a1b833209aa50cc443085a251a50bc52f0332072235bc7770d6d28563d383368d131bf43ca8688942727bc3a4440988121892508c16f04d5283e0b58008941b1ea43bd4a0b8b2e1644504c04d071a19fc503c7970e2528161428289025602ea501c48d0c49280617984930c7d27fe29485fc8a3b14742fe49fd8dee1d463a9875093f713144fcc79b13ef1e743a549f593661df24f9c9ef0ef5275e157826a8f4f275c3d347678f261d9a36bc6730dad27c62338145098926ae4d5826e93df1ea43d349ed931209aa4f5c7670f261eb24f4c7630a0d279e077845493cb126c26249e383620a1428784df045216b24f0c41113bf1eb44eec7930e71276e15789d98a9e188a4ebc7a90ddd27564d688fe8da319cc36849d38bda185c3c489d18f521e624e7c4730c2d27363c485ec93970134015867d0f2a19d24e4c0a504e1271e0cf8506938b077c0044205808208124e1c7050d0f01343358686938311b426249bf82e206d24dec249005a072a4ddc3ef0bd926e621788fa936f1b2c3cf46718ce21cc24dac6f113671e743cd43e787ce135a4d8c757135f1ea43b149ad89ba00224d5c193001126a60b784e4934f040407e803901c603844d2c005009a197c3cb867e934724144d0c5310bf9198e00286618cc619824cfc4ed133b1b344cdc7830eb91be633986f885d70c6417549998f3a1caa4cbc47709060e6a4cac05100a60c8a4c9c005071a19843c887149323120431046cb8cde1b2a4c7c6050c2919a6002866b0cd1263607782aa9317013411d867d0f2a1b020acc19504d5054e0ac815300bd26260c68008930f14840d881ca930b22b445c88b313070d141fe498182da00224bfc5f9015a104a0d1c1a30b2e141a4bec3d108d6132a4bdc45d092a13124bcc28b110925de145828f1005) (q (ReplayFast.packedGroup 6 0xc3c186867e874f1e3c0b58284822304441ff83a708e931ae22c84c498d30b9c4164c6787760f042e04c6587420e7c2024c6385ca0b9c4124c618e3619a412b871298bf0eec1df84c88e830f4423184c0874f0ffc1d3840088eb19943a0847481f703ec1ff4c5d867a0ce4200411187e211241ff410f821e04443194c5b87820efc3174c59867a1c4a185c60b093e0c2a184c60b061216643184c578f5e1c642824c558d7e1eb2629c7130e5131462af8714989f0bec5fb4c4d8b2a2fd25f6c13f08ce0f4c5f64c4b92be13743c84c4987a626ea623c2af056609ac43381910f2131162b08866988716542f7862e988313242db8634987f0fc422c83fe86170c2c3194c3d82de28e261dc5f1128d30e606e849308a930de4f985bc986b138451c4c33845216b22bac5750c4d30c626e8a38985f163c31e4c2d81560a22615c1f303e200f40ea865d0cf1308e412885d1846216a614c4190511309e465839a984b234421388ce98470fbc5ff4c2185d2189a60fc303060a199a60ec3dd0cba1c8260dc1d5141130663ac8708982f160c2ba8c12982b182c17d8ab2982721dc1cd4c118a8616aa607c19f181b0a14144812b0175302e1a2837c9813052c09e883a980f22541cd4c058de226645ff4c03949e16f25f6cbed0b8130063a8878497ff024c23383fe97fb1d642784bfb8c162aca5fcc089158d2fde3058be697eb18bc4ef840e97e71164231871a97e31e9c5f34bef87aa0f345f04bed8f0a1d442654beb84d609bc5f4c2e7014d2ace2f88ab297cf17bc2ca863097cb199c381835c97c70d142784be1892e127c5044bdf87e60ffa5eec64511b92f6e2b08b1097b306441354bd794561e2a35cc3d11411076e00286b903b52f563278bd38a3e17f25e8c54f0b852f3e4f78630979b28ac50e4ad3945628e24dfc65111a126960e981d113491f461de89c306bd1eee11a85c28f5311b40a280fc817b049405e479d8462154c504420585ba08123cbc3190559094612882530cc50aa6076831705511e5618c82a483bb07740ef86ed00bd058630281608f271f9c00447918ff200223c7c7b700111e363e380088f171f7c00447838fc600223c0c7bb00111dde3f580088ee71ff400447718faa00223b7c7db07351da63ec80088ea71f440044747803e26fa1b2c3c506c90d861e2836086c70f141b146ed8fb600221afc3bd06bd0d761de835c86b70ef41ad435f86760d7a1aec33b06b90d6e19d835a8d8f1bb436346b38dda1aca351c6ed0d4519ee376867a8cef1bb433b438d8e8e0e32026c747009900163a380048e4b1ddc392473d8f221dba36dc7910db51ad63c886b48d1b1e4434647038f221c0a37dc79715a5197e3cb865e8cfb1e5433e46e98f2a1ba210cc6fb0431047e37d811e8d7b1bec35e46bf8f261afa385c7930e151aae3ce86aa8dc71e7437146818ea61a0238fc7530e791c3e3a9870e8d0b1e0c34243ad8f060eb238ec7830f011c663c187688e1b1e0c38645418f5215022f6c78f0bd91afe3c685ec8d571e2c2f645418ee21502342c7730a810eb638e83ac8d031c7c1d6438d8e320e3210cc6bf0431047e355811e809b1a14026467d8cfa0132333c681009900163338004934f0afc4d34b698bea2da2573c2b715cd167e1e0859e9397004c4e541a38bee068a50bc031142d069600b81a4815f005405741a7802e069a2d0c3c10b410f761dd83dc869f0ce41a744a7877e129a252c3bf09490d4619c83508057004c0154029802600a21afc01906bd0d7600c835c86b700641ad43db87760f6a1efc3bb07bd02ce00a80b2816300540584b7d87922df25e5c3190c8500ce00d803287d70f0c1f543ed87860fb21f4c3c307d102ee00e80ba817b007405e49bf844226fa2d5c3c90b5506d600f81b48b5b0f242d644b3878e12ca25ac3c7096916be1e485ae96f3088c5bc4bc99682185a341c6830099281e1c68a070e85197e32f8004978f046c5b84bc58b1e141a373c6fb0dcd1b863d486e094bb01e452e49cd81520422389c7a913991a7e04e866181d20014330869e8b3f0e342cf87130f2e1dd25e1c0b9050d2f06227863e977f12ac3214bbd966a185a5ddc7cf172d1d8e3d487630a092ee602f8bb7803a007c1414acd85ba2b325dac4a3094228225d3cba707f91ab60cf81ca86d313041b4840e829f01340a7867d0f2a1ab25d9c19709f92ec62ca8506975f17fc30b4bad90c2136442f46838eee1a0a5d5c4d911752ea645b88c3093622d24f4c7a913d12e9e1fd84f0974b075414e4ba387de0ffa1b5c41306d60ff25d0c3c9078a143a5cfc7ef00112e7626c8818973713644694b99803e00842874b9794d20a125cac31f0642017a5c1c32117052e4e1e483c30bb929862b287318e62298430d4b918c2e179c1fe4b8f87de104a5c6c56b0aca256a5c5c56509d92e2600e8008970f0f4c2e14b85850a06b402f8b83816a0a1a5c0c0b716ff06c41444b7d89b2136c2d74b7b8bd609742004b798a9607920fec18b03be07f25bbc24f057a09925bac3f5092a103a5b9c79f0c252dc62ff86328dff1e4437f4b6f8c720a125b6c03103952dae055841296d3145c1ac8b6786ea103c5b2c6eb0e0d2d8e056813f08221ce6262866f8cde1ce25b0c9690bee229a524c94b0bf2229a3cdca490f352d7e28489af0f312d761a2896096b7) (ReplayFast.packedGroup 6 0x230c1bf88bb0bde193c45e859511522644221842b086e201c45a8ba911660a3c1f7888b0cf227860d48a1c8cf30a1414482f30156278431a452386ca10ac1b1437f93b6191432788a90cf222b42918443100e0a3c6a7888b06fe06c40e582850512087409583248cf322a44ed864f0c8a17ec1b38d4d09b222e433c884d09be2f34436828b111606c42878c33050919e64ed864f117a146433c4d4f91620a3c4f1888a9a9b1f2c1b08419085e201c1478b7f111519e64ed864f117a22a411a8991116e0f4c32285610b861dfc3c287510cf234844594679916e10ec21088071752052c264403d8cfa19e401e4d4b83622812666c3030b3208c466686349a93118c1a087411a8f1cac1fe4d3b8c0e34ea6a2c3ef081d350e1ba85051a8326bc3834c518e0615446284d3f8b2a2f9c31a860717c134f61e9855f06862b5452784ea9a77182450447d189362f843e8834306e934e63d587b10f5e1d64387871d09e20df42e08d3782ee008c11581c29a67230c2ca88b7116a2bc41ac8c568d730f6435c457f8afe34a6172862293b7276c4d088bc93b7264445b8d2f115a0f4c69a85fd1176144429688b913b6201c21d842f116622d41a2835907de0dd45b487091a5234da4edc8a913b608d44268d33150621b269bcd350b62264445b8493093634ea4edcd2f115a34dc4368d351176145c4c888b707a622a42d885fd0a5a22e469c88070296276c2e0877d0f0a1d643a884c90996124c22b8d3b0c522ea421088b317da2cf4415854f05ce188a69dc8c30c7618fc3108d198a8634624edc8a9132222dc69c8807029634bc4568d351176145c1e9858f0b2a230c31d863d09260bcc26487550e9e1be438e833713b6170a69ccd35117617f429688b91a5e22b428b8991116e0f4c21d842f116622d41a285f506b20fbc6988b670b1e124c31d8ba89a6f264445b8d2f115a0f4c69988071a6a22ec28b8d391a6e153c2e1877d087617f43ac88b30a5a2cf445c4d398b821dec4d78d35117610bc45a85f5164534de69a88bb1322163c2ca88c30c7618f4310812f089e10bc2594d358a4a17f2699c291115134c650685c09a5f14d42fe4d2d8ac216f21dbc3b70c4934ae4cc83fe941b28342824d2988ae26644c24d278b1e18ea692c5050ed61d9c38f87ad081e348e2f38cd89a431d6c59e4d1f812604fc23389ba9a3b0fbc1ff840f1a37266439b49918ca226442fe4d0f8a2a343a68cc2290b55345e2758d1594ce0ff24c8c9910a4a22ea4c8c991086622cc21388b50a22153c21e88ad1a1e14b445c4d0f86b217d41f78345168e13ac3ab875f0dd61c3c20983790186110440349918ca2343c4c888b29a1f343c6888651088210f44038621115a109c45a85111172121c41580930a4a22ec67785311179344e1f783f91309344632885fc9a1f194445889969a1b0d6445a4c0188ce0f4c0a28c009a17064c1354d0982e607140e4843700ea00ca683c71f0ed534162c78d038c8a18f2680c18d143930062658c010b8533fe386874e99c3338431d4cfd935e142267dc88b0c0a229267cc6bf0f3d33de16482b710d9328615b8ca099eb0cdc2e18cf38e3a1bd259ac09308e62cd465249b5846a159419b89b50c29311e62382b1110d33c645482c3193a0b044168221998e213a0b8c22102e2079257ac24915e933ae2f783590936141426487510ed533a6288809319d214c44b685350a4a14b4483896712be33ac677c3450bea0d645a38a470e521cbc4d7870d0a0a16cc1ba4ced832a0b5c135412d825a02ea675c427129133a6674853112d933a6674852d12bd33a64aa8467027e024c6248535120d270e4e1835a99cf0fd41fb899299cb0a1c20b863e93e727cc2dd4ce3936e27d64fa85bc99430abc16482cd10da2134650826a99c3163c2824cdf85c6337613581910f15336e4cd87a10c2933662f8849b0c5d335e30a89f50b7533562028c3f06822822658c09308e632c46524cd3991e217413581910f2514f614f8083053a0a7c29e80e90d461c6a668c3f108be32bc30b4ccf8926103a666c9f30b8132fe1f784650c261e643cf87a30dd61cb43a883ff197e025c4444ccb88ca32c43094cc98e1a1cba663c2e3197533161ec8149153504ce070813301f9330e1e9813f153533062e185bd07b20f445054cbf88ca0fbc2f8849b1686104406084c498ff1194309879f0eb631fa65ec46507a6184c1be870b0f3d32ee1358cb98322287a63fcc7f04d532de1358191147932d62ae8345165132ce4d9861699631e7c3968404995f1e7c39683fc9927244c6494cad89b213745cf4cab8296119426583fd073e0f72654c3f30801292e525887e821b043408d84c4994f227426e878c994b181416189ce9947166c282482f8f7220bc5044ca18322287264fc8b909ba287264ec2b7057a21ba64dc69d01d132662718a1e992f1fec4798a08992b1fc44768a0899271f944738a08992321041718862991f20ec171885c991b13743b94c8b89ba28f2644c4dd0f25321e089829e990b0eec1df84c099070cf419c83fc99030eec1e085ba98ff05dc2764c7d90aa1ef44288a0891d3245c47487e9141131ee2c8850498f3157c2a884e90e3619a41f9808b080131de494839a98eb136449a4c73921a0e6a638ca4110fd0f8e1f184d698df15fc2c38921073531b6249863a861b))) (q (q (ReplayFast.packedGroup 6 0x1d60e28075039110660108289083228126dbc1b11b6e36fc1424091813602444094dbf973236f61148dbb9a6a06c429285ad1b6217240e54b99836214946b78b9906c2110c5024db988da27ea169c2d3058e236a5acc5ff16b136de2928db51a6a06c46d881cb043e17240d885ad89be0a1431c85ac9b6b06c46148d6e9b670d1428c85c117fa1df26d8c01b15e536be41a839a9b5b351c2604d258ece1eb43b5871f0be2103c2f3862e95f30d642f8849b1a4904860908af88e23249438842bf857e0a7a3b7c76f001136ae1e483c70c7531e65a0861289d313a463c83f1080136a622e84970989369e0cf81c29b4b0f4c2604da38ac206042764da186fe22fa6cfc20d0412141a6cec48f0afa189a3e4c5710c450d46006835086ff1f24445837f051e22a26cdc79b0c35354e28885fc9a8318042ad86148ccb19943a284a69a27144c4604d0d8eba26da53ac9b31332119453a8b42989b014c019479d8472158c3ce4c3782962eae23284c4963732ac24e8b1a975318cc50984c496bf1eac3ac84ea968b022c04a865e930b117c50448c197ce165461b48bd8b2a22d64f78cd886ff0dfc4568443100d0dfe403837f088222da1bfc37f117610bc45a84d913090dfe2178d0d116a0d64689852d0f92222c2fb84b706fe23041f78d53117a145c5d488a9051632844368b45171e09f45af85090bfa35045d54b458e6e1cec4cc89b30e1a2d125d4c8b511862ea42ff8c4c9aa714b425b8d529b0f19242fe4d138f92222c2fb836706fe230445c8515085e22d41ac843b116611946898d870e5209f46ccc6eb171d30662758c1906e9362e3018b751b16185a6cbc34508ca2c9c30d4d958c9226826c9c1951675364626e81b4968b0dfc4608ca106ce2eac6658b4497570dfc460864b0c9222dc45e83d31756186c2328d0d887622ca5d5c37f1182153c2ae88b9033214b45d584fd09b20cfc45d842f1a1a0dd25a2c37f118210bc220843b116a22dc5a288b29b1f185c30a83a908b61c526b0c99907f9261645c840b06fe2304220843b116e22cc1f78985117a147c6a9c5fd06fe23043248d531ac12d7e1ac85f916bd22ae2ca88aa9b1b0d145b34d8b93661cda6aecd5d0981362624e84951411361e2738d130a121f2e38c872e8f931f244d087ca9b0b26bc6c1c49319c1360627880891a1f05dc13747cb8f9622f2680c3d308da2cba5a2c4651a251f2e5a2886d0f9217f429a88ad199622e41bf88c10aba14443e588b3167a1d7c33883451a02360a3e5c43b08421f2c5968a1c968b22a45a288b308760a444034b45968a22e43e48ccb8a5a17f2597cb2f0c352d166c088bd06fe23042ae8b45115a10ac221843d116a201c45b8c9f08ca1cb43cf8d530c352d161bf88c11b0222f42ae8345168a10bc2138807116e025c4c285e719952d166c088bd06fe23042ae87c9116a0fbc4c288b71a6a343a4c2c3450a320d9c2ae84e707f211945a289849b0314c46c04d8386fe23045238405116a119421388b69b031f242fe4d7f882e0a1a6bec9af15ff2bfc1444d0f9a1e22ea1fac3f5094217c42ca835917e935ee1818305141135de2a98d769af308c43ce8a091aef180430a45998b32164c5044b5187de11945a84b6596ca0de264fc3ef012e2d0a4fdc9fb0c2d27e64fc861693c30f4c28b8ad48f9327843e48c9f08161f2c5024d6f8a4a143a6a6c63904520c9264fc7c9100e0dfc46088b5193e22f432a8649115222dc4618ca1029617fc6b788ad052221b421088b308ca185c3d2879f0f4619cc3968751099613142498d731a9a106c05580cf1a0334046bac08904dd35363e58d4d0a4535ce1b980cb080935c61e68a089adf10ac45a4c9f916a327c4544cc999920df265ec55d068a146466580cb197934ae695874a9757145c5d54d6d8aba14645984c9f993e0dfc4608ca10f92201c2ae8427116e052c2158421115a22cc1e98465153627e430d4d698aba0f4c59e8a9b0ea21d7a6b2c9e105091f2622087c891572f9c4f5850a8f9322a41bf88c1116e10ec4598465085e22d422188ad017e1f2445588af1942358432488bd07a635942f086010c0635a43cf874d0c361304265855d0ac612740a688b90e361a1c3ce8bab1ad7145c1ac85971a6135a645683ef08ca09cc45588af0e5a27746898b4307fa0d0438a868d09b222ec1ac840f082612746b3c07f015d359645683d307de119430b87990f3e1e8c375870b0e5a1d446898b4307fa132c04481311aca008c1b680db01562e3c2fa8baa9acb0f4c5d58d638a2e0d641bd4d61916a0fbc45b846511862ea42ff85f10c2e1e643cf87a30dd61cb46afc75106d20ff26aec66f081d356e19684c49ab31a340574d578a2617bc5e64bb18a262ec26aac5f10b2a2c8a6a9cca111513546137826d02ee0abc2768d4f8eba186a699c0a304dd33ae2ca8ce283ff091c67585d903fe06b40d8854b0b5d33ae12381c48767341c20a435386a6160c1d9862698670f4c2644bcd8b2a14124edc5b70d72181c318437f93b617ec1bf4991892613221bfc9db0c8a230c1bf88bb0bde193c45e88a913222f3445685171a9e222c675886d0522201c2178d33065a30ca6a7c517118617bc1478301100e10bc6994ceb93b619144f08285051204ac192821d1a020712619c517116e0f4c461859519d622d25e6c9db0c8a) (ReplayFast.packedGroup 6 0xd9c0bb8437087a146c0c68e130e7a0cac50f4c938622258a51ac93b0c9e24da39ec49b0be2380c5b888cd10b21eac1988de08a37244c3f2893111a2254442e832b0662193c6ca822d046625544ab856b14fa17fc2f887990f3e27bc3ad86310c66128425186670e7a28d428d84ec946b166c279834b19251ba60348e1f087a10ac1c08195033210dc697822b0b620c4451a87671a46343437486290cb2371436189bf046a21726e2c8cf046a216a361c3ef0d851ba66e282350dd13716433864510d11b0e2fa849b0d8616540cf86789a1b233411a8858946b08ac70f8069062210f42158381032a066421b817714692986289855d14c2343251ac767146a348e46a823510c128d62ae85131c1e1d7c3ad86710f3e28d446688cf11a20fbc2328b4314c302246a84a358aba0cc411a861b10ba119442c476791a608d442f40699c3e10dc6978d2b070205dc1158a35052201a41c188cd012e388c46e864b11a211943b3837f06320a140d888d51a1a234c21581971bf2213c64f82d114c134362ae8e0f0ebe1d6c338879f18f12dde2ae8d0d1c1d22d62f58e2c8ecf2ddc15e8dc487070a441c186e997ba236a1c1c291086e233429a88db085626fc6fc849b07de0c4446a859507061b1e54e8a1e8d8716542f88ddb1a461d9c05587ad0d830a1c1798af0870717c40dc8678862314d40d88db1039501a651a8291047a01a411fc8d70c9e236a11ec8dd0c92235a034ca350522082c115823d11aa01a4469818f143d08f646b85350362072c21b88cd0416234421583831169082e32a88d680d310dc14888cd11a211942ff809704e605dc29a83670bde389c09c8069047a0efc24b820b0e521cb43cf86130c2e15ac2ab856904b608fc62c86c6841717bc23285ff012e320c5a184050bd60d2c7158e2d057a0b4411f86c30d821bec374859b0c62082c1884e2d9b8a0992715c7b30f561b444d982650c260b442ab86c7047d08f62f784650bfe08ac7158c83187e10141a5823d0f561ec44d987510c2632142608557183908f62f78c5b0c5e08342cd823d0d8f1b1c38d4e2b8bfe1ca439689ef0f3e1d3431786130982163c2a783cb0bb2235a714cd1b15d5389e21b8291119a234421588cf0936327c3958baa985b30b40674a35886e21e451a8883087a193c324887d110e2224437832b1c0638962158df8946b21bc11a8a351091388e30885b10a6a18a46f84e21885621ea70fcd2b1bae0e0429a822b1c2e262270ec9bf12a937561478dd49c372d5c46e4e19831a0a3c3c64e178036007c0e54e1585222332709c18d0f21384632285fc9c13157440c4d2b9a56208c7048d95103938261c08e091011383e2ae8e0a9c1b06640ca881914fa2002186c5f3061a19fc24f86329c17144c2764d2b9a5e0e0469588210c9e202440e8e09846a37de400818b0f1d34ae21b8813087a10ac40b881510120cac1988734997f34ac26245b99686098430b43818a6a17f465f843d102e10dc4098535045607341c0842b102a37dc0e2819f10120cac19883350b72206c0d5878e9c0f18145a845b9903a202411a88010bea381c322882108ca16e440c855d0c361e643d189af0ea2376c2db8a9a8b73119427e854f0c361e643d189af0ea22a6c2dc85b70a0d381e2fa881d1be2208c2ca8af10f5e1c646ed88190b0a13f26efc55d0bfe377a6fbccbf087a205c69786490c9e208c404882106560cc46fb8dff885620526fbc7351beb10dc4094deb91ae0a444414de5964a222265fcde50a6a08ac0e285fd197e37ac32488dd051e37d265fc5350bfa08ac0e68383087a10ac6f28437038a37fc6fb88cd11b617fc4688cbf119e3816135826f055e02245a84cbf8a6a10f44688437119a18a42158df110de22d646785ff0c5232fc2a785d9193e163c45a87289c0717c42ff849b08ca2acc5d487ab019226645d14df786560cc41478df7113238060d487829bef37dc44b81a90f1537de6fb889b03521e4a6fbc7351bed37fe3278deb91ae0a3c45081a91479379621b85350b6237ac3148df117d637926fec4671751379629a822b1bca07126fdc29111b537c66f885fc9bf3233c148887a9bef22946f9c1a90f21377e30985ef1bbd37ae6978deb1be537d645381a90ee537ce2d888dd052208d4444886904d60b946f8c43d0cb137ae29a822b038a192c3228de5085610dc6f588cd11a2233c46d846504d609bc15780891bdf2e8c5a8872d0c0a1e7c1bf861b19da15944274deb86620a3c11a8deb1132225c44d88a510960fbc676837f166b33ec59a8b51105202246f6c2e304d137ae0d4826f04d6029c1718a2e9bd321dc14888ca9bcb37946ebcdd71bb222326ebc2911bad379e5198291143d37960d48a1f0522375c6f1c1a9146537864d98a7c96c7119c5b14ddf8b2a1e644d78dda9a47126c2ca8ddb0ed61d9c38f87ad1a4610426eec255060e09fa6edc5130a0d3766437828d1011375e4bb886a9bab212c11a88a09ba714d432fc0310399100e19e83390805081e1df865f0cc61d0c25382fb053a0cdc10380630ccd374629a8dcf805e07326e6c6830d422824074860d053d22fe16d88bf05f623626e5c49b128d372609280ba979f17fc2f78595136e338c3cc832b179d371e23286169b8b1b3c36586710f3e2f226e1c473174537060288d4d0a1d36fe28785c90b59)) (q (ReplayFast.packedGroup 6 0x181430c8a5303e122f629a8a71087a10dc006803d0b6210ac31488cf1be223344688e3b093631a416d8467027e36dc1bf84c511aa182c45e874896c717c45b14a71801a14d45388def1c03237470888da9bdf29c4006803d085614d421b88cf119a223446e83ef0bf217f432588d108ca28ec1578cd3012620b416c837f0c0a09544e94cd388ca37ba51dca3b04d529c653886110c5200f42d885351be12d8e24d80c694e300342158535111a10dc2fe88cd087a387451d88db0be6233c24d8a7118d209aa538c3ef16c506e622b846718d21892006c28f001a06e2530c55d19c506e621b81b9112d1ba652784ec837310dc2158a70801b00f4034800d0dd236dc215843d127e14d42fe814b163a06e44a48465055e250c530826f011229d4378833705e62cd6700828494c305dc0cc8a61128106e632281b912952c761358797831a1e0a0dcc2af05b60dfc6db860b05f62fc44a1400d851e14d400685fd0c8a06e445285350bfa191421587f883732c7400685350bfa19141f7828f007a10ac0348cd303721574702819519da1e5c1bf8ca116693816147884b10be06643cb41b980d200f41478b1d19a606e41578c23994233b413587bf831a28ba0dcc069007a0a3c00685350bfa2c7466984650296192c1f7842b0c361e943cf87a30df21cb43a8833716860ff454d82f301120cfc1e58c2306fe18140dc81951c0906e6034803d051e003429a8b1d19a610ac42587bf0f2e0a140d881b906ca0e12611cced04da0b646114cd388ca052c1f78565059a1cc430d879f0f461cb43ad875119062d0c1fe8cc518be2a6c61b8089012a0e7c24a8cd306fe09bc0bb81991c5638fe16c826c9c5720a46db883f1c1620f2669c465059a159430d87a50d7a181461581771c092c7600685350bfa192c147842b163a226a398c09308e61cc41ff4c9781261cf62398bbc8d2f185c30a84730aca334a006c28f007a16c40348535001a1a5c39e82af1be210f416d82e711360dfc6db8c090c160bec602c94f17e32fc419b473d887a1a9e719826a8d2f10f44ab400d807a16c4034853506ce38ac70d8df1001a0a6e1358299831a1dca006c92b02960abc16d82e705ca0dfc4238db710d2024c2338969180a0bcc17c82f7050e02ac14c86a70d4a1a54396874b019e1014265800d0e790a6649580fd0202039414c829b006e00ec01c8c97139616442aa86850d2e033a602c14b07de301419b4e2b807a052c2d880690a6a38ac6f88e3b1c7b0abc16d837f182a0bec50a4e3b84d606340cc87770d8636dc5cf4e2b8be2126c715814b051e229471484671bc138d616d82a69c5320a41738dfd84d6324e0c6878c807b14d401e85fc983b182c60a825518a90e0622b8467154e20a201ec381007a08f411f820b0be2234424d8809018e10dc4664b1b8f3e28d63ad84f2818f0fbc64980c9018e38a45a1403d870210ac0348a351c4e2c6c40e87f1123e25bc147864b114210dc4a8893702960fbc232879702ee06640ca895b007a218a3cbce050bc21814715837f09260c645e58ced050e0a140d48dc916f21e5a58dca351c4e0e040348367087a3654411892b11e6255c0a58437127a0fbc2328b1b1c0a09bc13586050c02180c04482af06fe29d45a182d90e961ccc42384cb0d5204041d2806518392c6e23283ef02961fec4958177033206544b08869007b15ac166861b0f4a1e7c3d186f90d7a1cb43a8833703e607c45a18bff07fa2eac265821100ca02541a5849d007928d658d8a35103a193c4104a35963610f4655814b0702126c2f88437146a38d43278dfd1c7309ac71bc18d147937f616d82e706fe210430582fb1bf938d6147842b114a1fe63fc8b2d0f2137ce6f9828499572554327895096370e046558d2b051e10f444d8b1b1c6706343c94d2b887a205a655c5ff0be2126c65584651c5634ac0ca8801059a38c639a8e2f865a27ea715c14b192532ae6fa828f1c562c6c6554e2b831a10dc3c54e1f859a29f2701c26b04de0abc052861708da1ffa695c5ff1c0932ae21b8896992711946f04b1b885609bc1358437087a0abc58d8b1d8fce2cb43c94b1b811217fc5a88a718fbe2cb43c54381885601a429a8815119e2514374843d0c9e365421b893f1292252c497814b0bfe11941c08941033209ac13782af0112185c53a879f0de21a4c3968337080a0bcc19f828709fa02ac2e780cf004607321c0c42b128a193c4a4843d127e11946ca894b0bfe233c0a5890f06ce0e04135826f055e022430b89fb14ea1e7c24f86f10d261d2c3968337099610141798303069a0a1c05580cf0e7b019c4e546e9851e146e2158898870306540bb85ff06ce10dc215893f119e24bc42d87e1121e052c16684650ad629f44fd8a710f4a1e8c24f86f90ea20cdc265830300ca0e9458e4069870234ac6978e1f00d2063421586e90f0610f40cc84370a362534469895b12660cac3278d9512be380c4b0451b887a065421b817704560d9c28d873d047a0cc419a8e271636365449b87f1123e218c64983ef08ca15ac11682330bea186c6f0879f0f46127439687510cfa1c846554b1b90d224ac3fd893d0ad608b411983ef08ca186c3cf87a30e5a1d4458d8baa9c4f388c3278d9512e9388e4b6864512dd1cf60c6873d0c9e28f26f0c4c50e921d2c375899915d603145d1473d832a) (ReplayFast.packedGroup 6 0x52c0db83ef06ce1e643d2879f0f461bac4d786f90e5a1d445a183fd186e331454d80c501160254249849d092a0f440de85e10c022e3c32186fb0cba1c5435c858f0e021bf4331835d069e06846ed41bd9a26124c01e814b0816003403486430b1e06f40ecc285050e06c40d68dc90b56152c15641bd893a0dfc67b833705ee362433385530cc607642a041b785e60c641bf8cf70c0a2b9203cc03d001a375c01e81bd001a06dc2ff8887087a21f4215887b0936182c1bf85e70bc210dc43c886f0296378422b8467104e0b841548053005e079403c80711399079617086270a6a17f43278883086e21e421e887d085621ec1888a9d1ab61b0c43f85850aea305c0f2898c85530b8429a85fd0c9e220c21b8879087a21f4215887b093621dc3e18acd09ee0c446ad86c30b2a21fc33c8575035a06a40f282a900bd13de125821d16a506f601e82911a2610dc46681bd083310f446841bd807a06dc2ff860b06fe10ac14885e70bc2003429a8de911b61f3c6fc85fd093608fc0de82f3062e0c5402f802f09ee01ec45e81b1083236fa45ecdf905221f3c6ad836515e20e143d5833f13322c0227bc2911ba208fa0dec2870156372457582a70e6e0b844cc8bff105906de01e800d1bae00f40068e25007a22f400681b71a5e10dc6f785f109362d8c443864f110606f443f84d91ab6165466c87b10e3e2bac05583839bc60a220dec1b7001a34bc01e88bd086e37bc5b188870c9e220c1f7849b037a1b0c6ad41bd88162e620dbc00d007a22f469784371bde0e0c29a82911c2a236c11f842b0c9e37e424d83ef036e096c36188d503622a642c784190a1d06de6fc83ef093617c414887cf09b2356c1b2859519b219e43d581ad036e06f44cc8b01067e13dc27e4b9983622e6270ac4371c2a37ba1c1ce15070522d61488097109e0b4445a8bbc870714d41c1842b1bf20fbc24d85f1110e193c18888831ab616546f186789c3b062c6f34383852208fc1c181c50352287a70acb631c49381617d814b066d37661278dd89bff0a14534c01f14d137d62b289b69ba30e0c6e84def9c2a21e26ecc09708ca38b26adc8811a9b0a4446a4d2b82563532689c03d001a375a45ec03d001a10f439ac87d052223422d9c5ef0b2a157428985b30b7a0bcc3bd8285135e12fe0cf8dda84b721fc14888d2807b34ac01e882304b612fc39a881d103222f440d81b1086e204c215881509360fbc5ccca990b1e2e6254cc5f10cf122f621b881308561b0c40a4735801a1b061f68804897f12fc58a8820897f12fc404468980c2053419b82f3050a2f0c54c44bf886e204c232800d100600f441185ff0592185c3d18751097e37fa2dcc5ef0606167431844bf88ca126c6ad873484b700f4411800d100610ac40a849b0d1222f44028ccb086e204c25f825b103a193c12388091042200416884651c61096e45e8805001a200c01e8823086e204c25f842b102a0fbc24d86c10362206c2ca8cd90f661eac3d887af0df226644d987510e3a16e412d88208d8317c433c8595148512fe21584371026332c2ff88210c9e136440e881507de126c2f884be89ef161427b824b00f60e12344c535007a208c2158815093617c40068803086e17f440983ef0d821ca43cc85b91042193c404881d12ee201418884bf90361654689867884b714d42fe864f103a00f44118595001a20244bb88050856205424d84371026200c3a083ef0be2139c034836719b21eac3d8871f15d602ac34484670ffe1aac22b824f04b60a1c1bf82f305c20cdc31384bf0a9e16fa344c3ff07fa043404e808f069e1a2405745b98bfe11942dc46c1885610dc409803d1046205424d85f10dd627bc45e8aeb100a02ac36088211b832a845b846c18a6a17f421588150c9e207418886c1103522f600683ed92ee376201ec00d100610dc4098d2f0c8a2024410897708ca201401e875b0f3e22f201ec00d101225dc40283ed007a2e5c29a81c51a2706a43c7403d801a200c6ca881d1a5e20244bb88050c8a208421b8813103215746e085351a26206c01e8e0a87db0034697880912ee201421b88130c8a208423288031b2a12dc45e87990f3e1cb41f68dc1886e204c1f78dfe87db00344048977100a1914410881d100610dc409853507fe0ff4131825d067e0fb440c8e0f1036344e0d888110f6e0a1418c8b95083237021f6c82107da2e5e0c7878e87db10ac40a87b70a6a13f426c8365103617d4389860506fe0c6414281bd070a01ec1d883ec959f153c2b2855d10022ecc40c48bd8f6e2d341bf8319172d00f6232825f04c6186c5708b42801b10ac006881500d222f4411803d104210f440b8acf1549334e0a28467197d2b3e40482e71c7a05143ff403d801a00f469545b38bfe1574689403d801a22f4411842b102a00f46fa849b0be20fbc2d9872d13ba2d0c5758089015609b4157873505e609e456745b388ca126c2ff879f0e9a1eb430984c10b66336245ec00d007a14d421b85fd1026192c32288171042119414988bd0e5a1e7c4eb8a718c36185c2b28605100233b41bf4a538c0a0dfa45ec42b102a0fbc6ba8b42852706343c7400d807a10ac12c80690a6a00345388273052610dc21e86d9117a233c46287cd1c022334468846514760abc669808901262d14137882d02ee06640ca82d911a6213c1bf855d03a6)))) (q (q (q (ReplayFast.packedGroup 6 0x10042a787290c4226bc2668ce0948718f431d812f09650d5601e89a1103a332c40c855d1a6a206c2fe8511001a20341aa881707a6365c4098421102a17d41ac89850c2a179c302837f148618fc31e84930b1e103c6838504948700f46658819063220144048a5312ed26162ae87990f3e1e844d7870b0eb61c74284837b1c1e170c0cf8d3686ab157440587b5101e10cc2138813102a0d1459e83ef0bea0d643ab875f0eb6306437589af0ce21e7c1e783d70826103c28283fd1aee046c2cb8984807b003432286490c9600f440688211012207440b83d306aa28145298819143629c43ff82e305b20dfc3028a650a2e290a538ca0507a611b40a284cb0e9626cc5384a659012208440082350aca2cc2529ca05001a20341e985190aba13e440988bd0ffe029413682e305b220041bf82350c0a35b2502cca1059a33b440048bd88da05146cd44f987a626321aac00d007a203432588170c9220741e988090c8a208440182c9117a204c1aa85110a5a38244c643558c9600f440b8645104222f44098465001a203440488030592192440e83d309f20d54567861b0f4628143a8833515352816597851917390d5626c835489f3192c01e88170c8a208445e881308ca0034406880912ee201440182c90c9220741e987b710360d8c28b898d0aba2b3c40c833f088e136c27c82a90b5627343a584c10926190c140841a939b26644d98b90931b1194597861b066a1e8c3a88a9a917b00f43dcc80912ee20143a2c7b708422cb43c744f98a5a192440e88090c8a208440887b7050a0c645ca837f00ea181427c8197159e200411a8b308e0305dc0de41618aba28140cf85f502c214240558765050e26cc18c86b994a6185232ecdfb110d0c460038de6807b17ec01e41b7803a007c14440798aba18543cf875b09d60d0c19c8b3d0f421c7464087a30ea20f4c5778cd70b5230cc2c88597106e1ee46c48421107100f632586490c8a003401e81b70622106427b865d0d7201e446846fd858620b203cc26f01121bf446680790e96330c4168a1f14220b641bf8605197a1bfe26e88d28dfb342450f46b9851e226c4eb8ca70cf315741e9828f0b5220a46fe828f05b20b8c67d8dd51ad91976006841902ee06340cc8195143e0a3c6ea889b113a0f4c2ae85190dd2170a2d4c13f08da366a2a0c195033206340bb800d0832287c1478dd51136227444f83d30aba14643368e0e89ef229414788da8833231c147889086230c440c6841917120a2220cc18d14c90d460de8900869f0d3c4a6885f12b21d9c1e985650a2e2cc21a7c55d037a14644a78d2316650c46188842114d2281400d81c8862309ac154864914da0b8c53482f7838a01d412542a9835a0c7c14241b7807a1924314800d047a1fcc490828f114206dc4ad8199147a06a438b8075172907663f98421165a28f20dbc64912061fcc32589510c5208f471384e703b224dc2108361128a06dc4b185150bea0d64154819f0a121d944d982f719da0c644318287059a15ac05582050c290bde1bf8ca10c0a2d6c30a8841171a0294648826c855319243f98a0483b31924481864b12a218a411e8e2707f2111c0ec896303622dbc6da41d988ca192427f80c70f3e1d3461b849303420dfc6508a76818f14541a2872d0eb636045844069918e0a44439403d8c961cd46eb8629001a01a470088c511921f3c463823d07a6031c1b08df9088e0fe40db8d5b0bea145c1ac81d9033e00f418c82870156372415382af02c2081428483590a2e0f4c3b2876b13661c3c30a8d771b1e358c1ba85630dfe0d42102c5f50bce1424683841282c317d42ae85090eca1dac4d9871f0c2a179c209403d90de0dfc6788605007a096c2ae81bd02ee081201ec60506b2145c2fa8161040a153c27e833f007a0dd2102c51716621854115879f039a079638580231ac505863028177032e213c2b2861502c21e7c065870b1ac507666eb80690f9e003446380c7140906f62ae8cdb1c1d06de0d8850f0b5236ea063c86f0c961cd432484211bde031c46a81b11b6a05262d485ac818f18a47008465047a0f4c04b80790e9613042498709081623243e6864909fe145c0638139019a05241be833f068a234c0d0837f19e218146ec8bbd02ee0fc427e84a70a9e1d145988cd7041a1a0a0d0c31917960a140d685490b5501e6232899913662c242028c7900f2234a063c51708ca0f4c54d8d690e96234c4cc89b3080a31e403cc33f0a9e159427e8197109d01a632587351bae1924322800d0522052c439888711060f4c03484211bde119454d87490e9626bc4d981d90bc218141bf8319050a0a1c0cf81b1082e22045e58517178901a61488dd70f862cb4519403d99fa1c1a006c535001a00f403c80690bfa19146f24069807a01a41488419007a01e40068de5085600f403482911a2610dc0068d2f0c9237bc46d8df9012e327c23281a10e5a1e7c5a6837f050a0a1c0d88dc91ab60a9c2fa82af018e2d4424981bc83430a4418c8def06fe33c404b8e0680d301e40068887111210f443e8d95001a38840068883007a344c21b887908ca01e444488750f8221c4034840b10de052c0db81a103b217840de8493018d076643b87c30c26185c2a785650aba3284167884910fe209c5668197048a08120dec6050c8607641bf41a180d200346898465007a) (ReplayFast.packedGroup 6 0x15740b0840b084e10840fb81a106fe181403c87d311be01a448088fd118e23e4672814b1942119463f82f30c2a26346a881e513f626d43cc87a50f3e02241a688530dc226bc37c86a90e5a2cdc61f82e3066e17ac2f183f3106216dc14e81010266141c0b4820680f30dfc302855d00f21cd44688931167a32843ae869680f30dfc30283d3197a233449a8def0296328403c8d6d19be34320d0c1a1063235fa0fbc55d083229945668465197a0d142f38d1682c306e42ae803d1a6a16c408d800d02c210cc0fb834f1bae10645668541142209a40528781143e0b3c0fd434f83ee06e401e8161086615742fe85111a6a046c006853900d2356c39a8df90bea0d641e98985141a163c1a78c9d06fe0d4618c863c869f17d439a83d30aba0d641a741f7837200f40b084330aba17f42888d350236003415781f700d2356c39a8df90bea0d641e98985069f283430a858f0bce18ec5298cce83ef0abc0dc803d02c210cc2ae86110bfa144469a85b1023600340fb841907022b3433c81fb07a6235441685f506b2261435c41f78866157469a85fd199607dc137817703760654142831906fe18141a7835083ef04b4052832101760a240d487810ee207ec3c941618372157401e85fd0a2234d408d800d12ee05843ea8b2d0ee10586006811b007a34d42fe8511037215744bb85b503ee24bc49a8def06b214e415781608a7317f413581bb144a04b20fbc55d0bfa14441a28539119e37e459e81f70eb620e43cf8b1d0d730abc16c86b88a730d142ae85fd0a2234d429c88d51ab607dc41f89bb055e0b641bf8605165126ee5088b9e92ef10641c08a650a721f7e46a85ed851e227a2dac7ef0fbe1f8c29ccb3d0bea33bc1ac8757018a3662261c41307231c7c2f6426194221bb20dcc03d199606e44af8d350b62046c12d88d3051e267444e41b9807a17f42888d350236332c00689771376375c20c81b9070216d446a888d0bea0d64056826111a210cc532834519de2e3c0658b6484c323541ac85f50b6212dc1e9844709860e44130863f0c76163c11485050b561d943b585430eb2188c46a88c90f9a23141728c69109e04fc29c4261892612cc130812f185d16d669a81b9070217f428885b119960a3c44f8e290bea0d641aa889708662b341e985b50b1e18f431d812f09660e461c8839908f6189431082e50b1516d62d88a0d1a62153c6948dd489870d642fa80c5019616d21c0c8cf051e22620dcc5fd0a2216c421384211486124c5328acd09860e0414781b889870f4c26180cb019a297c58444c387a60d14538837d01921c2c3a684c2959b226c14788d094e30d141e98cc91611299644b828f1199290e31f863b045229c24ddc03d1a6a16c408d800d148626ec4cec99d0552109c2108a650c7629c62d583930732150c310862305ce1242532c421084e34d42fe8ccb082e12bc14481a90376139413583930a8a0b9c2488620937717f428880691bf2109c21087351bde0f4c1a28a7106fa032c06689bb0a9e2cf43b0875f0da219c45868401161217ac22b862514ca2a66157886f105a09940c082e9109d26ee1e9862108ae26ea538c34507a61c2438589990eb21d34275854f0c42115c58480c90995294e39a83d309261cec375870d0e92358c0668c32948700f4205899c944b0a2419080ba933b04b419080bb12ff29a4144412d850e04b431f4977807a17f408d800d120e197446d84f712ee0a1c31f84170ff125de28882f306320dfc62389771292109c2108955127633a44228e1304d60b8c43382350ac21a624bbc40b0ff11d5638f875e8d33052c1e98cf48c3328443c845b59ac61c1c37589af0b6914e605683590ac217dc1e985b10d321c3c38f80cf06ea25fc20a80250686124c705863b02f616ac29c8ce68b6b141420a85a98b1e31b21d9c561030226747054355812633ba130c5f706b202b41d9850483f70f4c2d441f7859e11cc39885e703cb2c9c30c415d8a32348208dc03d001a203466588191342207469a881b023607940fb8817055e17f428881fb10421894311854f02ba20220fdc11b055e289408d82c9101107de2fe85110866109c4098815168e294c2ae882083cb0abc044826104da200a08dc03d1a6a206c4d0881d0bfa14446658819001a20341aa88211012046c31286230a9e057440b84cd0c7e346431d415d896e0f4c5328b3d1026108423d88150bea0d64506858f1485046e4048819103a17f4288880d0236205c1e9815d0a9e1584310880108ae0b9417488030ffe051426587490eaa1d2c4d786f913322c3c4098421102a17d41ac85050b1e16d41da863c82bb203440e881707a6202440c85fd0a2220443db8a65167a204c21088150bea0d64506858f0c7a18ec097849309660e441cc847b07d218842c582e505d207dc0fd89770ffe05744028145172a30cc03e81e50e99283650685ba94cb0f4c3af875b0ea209763bf85c30b760cd42c78c6d1865046e2fe85111016203c2198427102620541a283ef0bea0d64529811b0ffe0b9c24382e105d2200c310837f1002098c04e825d0a9e08d47058c190eae1d841e783d70e261af43078c2a82370d642fa83ef068a202c3da880f0136200c17288010ac22cf460c87570ebe0f3c1eb86eb135e19c45c7840f0a0a0ff408d85910b2e11845044a5386b217d41f78345168e)) (q (ReplayFast.packedGroup 6 0xa3c13589d7083213643ef8517179e153c2b284fd10960cfc67682e306fe32c433a43d58a3215744db879f0eb610cc59e8a6486ef228414788d6837300f400689a10c9e19541bb81b90236106470d84f7159a1a5c53286c101760f5415785488d8314c40cc84d90d821f521eac4650bfe185c3d18751190a1e7c3968c830f4a1be43cc86e1068a2c2466883fd0192024c04585eb13f6132c24f83cd07aa1d742a4ca110a911d7633a82e305b20dfc3ae87cd111a213c1838ae903a237323aec28f05f638143e2884b045a373234bc5ff08420e0424d86970cea02943ae826e8d2f1a5c3aec18d0a911a5e236813f13ae27ea33ac829051e20b22a4c78d051e287a25ec5150a1106e60f284bd03722cb425e8de706ed14ee4168291104d12f6298800d0a7616ba0f2c3770a62003421081e51bde14ec3c541e586ee26843278531001a079432e853b0f2107961bb8531007a00340f28de50a761dca0f2c1e503ff0bcc6ff41e586ee14c400681e500d214ec3b841e5934219540f2800d06ee1cd4298853b0f2507961bb85ff0a6200f423281e50f561ec44cc89b30ea2185c309854f097a07fc437809704be101458488b5067e2ecc46941ff855e1194298829102960b342658849079638740ff44bd855e1194135826d033206540448b0911a60b3442f41e58a62119425e858f1b6a0ddc2ff800d0a9216bc0d482070a76001c0b08af5038a05dc0c7818b04b622d442483450a2a15ac43782cd03c917261a084048b5f06dc004454986ee14c40068548897b0ddc2ff89a10a6200f400686310bde12f46da85499ab62e7c29dc18d03520d3e03a834e897b17bc29885c9097a356c29d81ad0a9216ba29dc1c50a0306345cf44bd9b62261a1bbc9a10caa193c01e800d101a208c4048821102e17fc34b87eb100614ec3cc879f0f4627bc385872d0ea228b43ae849b102a25dc210881306ee26343184377901a126c40a8421102611944ce849f0bfe202c3da880f0b1e36d440d89f90b72166c25e867d1412335433a8341013a00a41bb850106f92636232898c93f317fc406880b0f6a203c40d85ef0b72108431888130b3611944ce8d7109951d76516800d101a268432a88170d2e14ec3d187510f3227bc01e88230c9e20842ff880910161ed440789f9144a0bcc182832d06061314264846907aa0a1450481b10eb928964fc858f144928b64d08655102e1a5c29d879913de193c41087eb10062024164803d104617fc22d849713f2163c4fd832d144b2acc31988150bde36d440d49f98c6a18bc17985ef1632206a4cec3d5029a132a4c6c8230bc617bc1fe881b068a36d42d38b7d103119be1ea84c88a772684327882110121fac401853b0cde2e5c40c466f807a208c1648a7d1bed14ee4d08655102e00f4411864f10421fac4018809059217fc30b846510261a5c2108815093617c422d84690c2a0034406880b0f6a203c2d8898d156633641798305065a0c0c29d82871412167c05583d506b213243378414931b14c421088150be21ebc38c8a2d103229f44008247038a067c0d8881b130b145459547eb8d2e09cc01e88231342193c41085ff0caa205c404800d04b2281414a86d912ee1fac3d589b31c1a185c7018465102525de17987170f1d1fae32788210bfe195440b880d1016203c55988150842204c23286170f3e1cb4149826f01122c242028b43187e20641a085e309b21bec318875d8b36206a34bc03d1046268432788210bfe195440b8809001a20342d8811b100a281418085f30d2e206c26c88190eba204c1a2846519a2185c4e687990f3e1d2c3d586e10e5a1d6c31883fd080a17ac044826d0fd620042b58d0f09e51fae4058ced05c60dfc3ff8ae9028a14fc10984cb079a167a3aeca050bfe108440a8ab30f5626cc53e8617100211b43ff82e3163d1a5e08d800d0a6213fc34b881903321f5427f875c8fab07340e482431b211d760cc86c18a6200cc0298d9100e91a5e006803d104620142f98809060226843278821023628142ff8655102e203440587b5101e14c428a8697102a108440983451b2e11942b4856b0aae273440087090f562a1c5b885b900462f841ea837c8d2f14542f9830109362acc1ac87b10f5e1c7c38c84150cf309f428445b58f9e1f1c14787b68a83232c408828f112914e624d8ab30bce103a188c359068a1454188434f80660722188c1d90a11081e144812b050907663b2876b13321c7c52380c5171d06e618887b682c337a4408411b9bae1b0205dc8d3051e227203cc5ff0c5d00f66ca803d00f202ec4b68d350236235c6f5828f133a228205dc079023600f4665800d017605846ca88d712a2240c6f5828f0bfa228469a851112c606e4166856b1b2e076449b41b990c60654676826b13ae0dfc64881d916b611b449b80c70f3d02ee03c811b017636546f540bb807a332c08d807902c200346ca85fd1a6a109c46b89030a2210cc4b18945051e24dc2fa835911420d140dc826f011204b452383210e5202ec6be41b98a2205dc0dd84f105121d5c0558d9882c336544ad4079823600f4665800d1a6a06e403c88d3051e22740b08427199604b419080bb051206a43bb416191fe25341e9814b02c206863f58b2d0eed05862d88421034224cc1bf8ca108ca2a6c30289f880f306e401e85fd0a2234d42d8811b001a) (ReplayFast.packedGroup 6 0xce46304b53847235e2201c40319a92d266338cc082230efc0884a9998d22a6259ec16f1a112cde2f88c1c96670efc5f745398be214e2596c5151b2d16661e0859896570efc6c44b298bea35aa583c3bf17692c062f88bf495df0efc5f04ae58bea1d8a1aac51306a922f616788bc87eb18241fa4acf867a339a54dc51719dd29c648f8c94905f20cc4174a5b836e296a52fc0071659294e1618b5a948b144c6aa4a4185c632da516c60319a11ea616787a8944b145459e49f98be637720ecc0bf03b127ce6508cf093d3082c46849c3814a1e2a4c8c09f0f1d1c162bb8c6e8cd322c41cd4523924a0e6a010c0210a450d96010836486c700841b1435b87e20fcc33487050e360d6c63d498d96ba24224c3c45707f925de3278a44916b0fbc1ac83450a121f2e3e584008fd71d5c27847e384c613c23efcd610e111f565ee86248fa315dc311475d87a6145c1ba474f925a0e6a34bc87306be21ea2d6c8ff06be25022a4c51509d914ee38b8a3880d3009427480688a0f30c44ae44e9852223621bbcc3512c90db61a2840086a70a940ef8a3884bf27cc31a40278b2a144c1c084bf0eae1d6c1ec89af0efe355c01389c2843f06a451c4069804a2212013c561045e16f2012c21f06a6152400b806906be145c2ca85ef0a0e009c14883d3118a232412d88cf04be12fc46d884f0842233404b83451a3e14ec174836d0456009456a854f06ee1cbc386899b06fa2d2427843779612115c31340258efa1dfc4cc87590e1600940ae436d812e17046d9877d0efe06140be899909d205721a9c0690a2e1654283802705220f4c1bb852d06a6108446680970b5a08ac2e08b0706d916b60e2818f1bcd0db628b85950bde1dec3c3877d135e27bc33989990c6218d42f3850507fe10041b684bb1859152603480270a9216b426e8de68b5b0a442d6468985e61c5c3bb45ad91a60d7c28b85950bde0a441e98ddb119e1d943b584210eb21c3c46680251679152603485170b2a17bc4f48728804b146404b834518ba350c1be84f100320ef4012817d09d1141e5348376843f356c1a983770b6214940d88d351b6a36c410f85ac86a70ddc05f819700d20d4c1bb44bf8ac20e041b0ca4f15a9097e2ca85ff0aba2b5466b877d04be1d647074353817e07dc1af87e3165a1e0a0fbc0bf0195065e0d88c0c819b00841b040cb8fde2cb45cf402780d2009c28b851918e1009e0cb887f019617bc2ca80270a0e067c05f837700d20d4c43b87c30f8221c443a83d3084221e40fb83451a7a221c183886f0296313c1bf8455050a081c179805f17ce18d403085e70c0e2f8411885c10efa1a243ac854f1679009e0658595032e21fc05f837700d20d4c3e0887110ea0f4c3b589af0e1e1d443bd8ad50b8215442af842110f20d141be8027019a30cc437823117c111560d683150509032e0cb887f017e0ddc034835308161f04438887507a622046da84210b1e21e4065874d0efe1eb42e085bb10de08c41958239066a15442af8be118810d4e3e1887b06be352c440419780d212fc665852d00d20f4c1b3842110f215242f385ff0c1621bc443837f0296115426c8d5b0b2a1a242e082351092065c16f835309f91a263be878513321d445ff84cb0a76115c3a7445582960f4c2a7861d182e161442482351802170c29d878501de1d444c884548a93108443c8ccb00d20f4c2a4886f110e052c34486970c3a305c2c28849046a30042e1853b0f0e1e1437c87510992124c22a80ef06fe0acc7024697829601a41e984d91ab62b5434b877b099627bc22b8467189e14ec1bf874f85c2189a344c68909b2356a344c54f06ee108443c854910de052c44388770f861f04438887500d20f4c2ca86970992132c22b846708c614ec6108849046a15542e0877b0f0e27bc37c8be70b720c9c3448be08d2f16543a4874f13de1c745f3832b0b81152666584b70b6218a43088658897f21ec1af8a4088331d7c3a88c3287ab27a43bd4069817e00340344381830215847054377817e046a183c7af1a721c6425f41f78bfe32f20ecc1b9007a003408d84191c360ddc1838d350fbe145c66580bb03b22b341e9835f0702108453281f71a3e13dc7148675051e0b9c51d41d98a2e17bc21383811aaa0d6434b834503b10d7e28b859515f1032e1a283d30a321c2c396875b06fa0dd4065833b077a0d7c2758c3f18a10c1e0dc8377023600f470d800d07aa22343ae84f70cb2296405d855d0fa20dfc1838a1f0bfe284415786150f3227bc5fb85488fa3046c50f8a11031a0b641378433014d1d76006803d0372046c1ea83771c3610644df8a83109e1d741178237143e284416d8c6906fe1f5444683070c1604fc2f988c90f9a23142b087d112fa30cc5f0859303aa18c434287ae8fa31d243a689ef0e161f423aec00d083206e41bb803d02360f5470d888d0eba287a3e8c51907a622342f988c90f9a2314305830717ee0c241858bfb0c6218cc1c0859308421f44532802718151d7650882db06fe182c183875d0fab137405d475d8a321584460854989c21f7a1eac3771c3610641478e1907aa19645668e290a9202ec28c8a831baa212c2b082cb0d320bec3c6837f0d830b6c508454986ee09ac15782e505b613646ea837f0fbe313c3d38e0487ab106432884f713ae0f5405d85490d2f10cc53245498a5a))) (q (q (ReplayFast.packedGroup 6 0xf1c5e58ceb12591bb6382892501de2aa42ae86150f3227bc0af8ad5123a144c0de8c4f02ee24b4137803d0dda1104221890d122a2c4627c88f68ddb10840518a5f0dd9057e0af891d16222e4c44a4b11851621da53dc359081d057e43b815f1162093c30280ef02c2249421789110bea29ec48c855d0c2a1e6438983ef0876243253dc877124a058421789110bea29ec0af88b1049e1814665864b08762454486846507de274a53dc15f116203bc4968b11189d057e43b80ef0c2216c453d892d02be0c0444a8b93123a05841958b3d1249057e43b8a7b125a17fc0778b1117ce24740af8b9395aa2492588c92d0bfe03bc30885b10f5626cc30a81610aba2c444924b3d8b662c4648c8ccb0882196256ac1b10a4a2e8253dc3c9078e2f2c0af4a1585c62aba490c921050903ee2b2861481f303e407d492183661bb22eaca1517ed15ee1a2855d07fa2b8430940ef81de232a1e1c0ab082903be49289210a62249449083c9078603bc2ea864f125217641238857059a19244968655122a06e421d857a8e0b073c48c41bf837e09ba381c2db04d90d861e383c906c118760a686868af710bc4868119122107c61ac8a7b1449056616489b681df153c490839501de15ec3828703048e24644928531172619543248915125a232c0ac82af136e1e644f781f110ee2b544db879f0eb61e644d7819f051622540d8891d162218744884b118bde04644868437130a23da30ec4210856187448641f1848e14c45c988cb0c9224b432a891519da22c460a8911085e06e20acc1f102b221da0f8c925119607c456ac2470a6207140c586ec95530e541cb83c7071e0f2430285ff0cd22f2c4964a8d83561bb230eca2511ed163616b82aa897f24741dcc4e10dd90e761198a0883e30a2c44a81a90dd903be07781f086c30bcc32141f1872e0e3c2c681cf89ba1bb2077c92101de193c492415f85162252077c9a1124903b66d5892c804f138460e80ed1196009c0f888dc804f305c003886f118a23243e68043109e2354170815f11a216c42ca8027035211545f787171816018417988d30a260e0460184bf0eae08bc1b0402791aa1654170815f11a2305c43788c511921f34021884f111a073c20584e301de0e7424786270b06234c2898381180612fc3ab8237045e0f4c4f78027061e34fa1b0c9ef17e9073e31482e102be16c44678b9902e7110c00640ed983a13840e7807385c2057c60b80730c4e115c246848f08fe1374076839710ee247448a890d12320ee40d486c312222bf4215881111ee052c04b8c4880e70b840af854f00e6247448a8173091a18744868ccb0bfa2464288853511ee28941e9836082e70b840af8915182e21dc1ca8397071e18940b983b98516301a0b9c5b1071e0e5c0b9805d03520ee42c28919151a24441af86c311ee10dc4864a8d95fa10ac2fd834e877306a4605858a82e7063c0c5858a82bf1944554407380e603b627180ee80e7010c1708c17076e123c32886270a9e160c1dc817302de05d415282ab01da01cc2fd843b167901ce1798073151a217c3b3887f12b2253447f85ad058a145c34c842f103101ce0038535088602a4084815f14ba01ca546ca8d0a26165458882351a1a214c512875b0efe21741e98ad49623144c2de877d0eb22c446018859144a214a588c879144a21ca546c8611102348c49a894f12020604588866d8a320f4c33647958b2a1e5443e885d046a300a3cac5950d2e2a34601879510b52a3611a8dc50f2b0d7c42945ad92b216b44a640ef85c20e6c07781750555073e60e81e30086073c0f885c389ba25820f8c1e305c219145c4862508fe2a320f1c3c9078e24b4322863a839f139c60e82e1182e13842d881cf110225a43228b890c46162c0f187950516227a0e7c4e7183a0b8460b85b1039e170c0f8828b1111073e0d481ce8b87139c17085b1114e07c63228b890c46138c2c541cf8a260b8460b8455050a0c644448869058a08d41c0856103021d843ad86bd0efe07c40e782ab01de16c40b784e305ee1d3c29a83b7121219442e183d312ad307660b84e11252259c0218867110e236c26e895f183a05cc14582851149300e2b08c02983b158411a828b114a0c644ba85951805305e16c8a1098070e042898c029817063c29682f697eb0f4469f4bef840e115402f4be1887a109c06645d78bae382a5e2c09f04d12ae6164811895631eac31842dd8be221ea021c2dd03be010c55c8ab0976b16545304ab1800e07f41228ab0976725744b5855d12e12e764b7896d156f17fc5594043956e010a5ccc8d111ae231c46e835f11a9010e0218a8c972f220c5f3888089eb157427a4b91885e110c0664b898c8a0ede1db862296fb1fec32587e496df237432588d096cb229c325889a96bb25cc4a9864d12d52ade16e80ef156d022e0458bde8baf165460143b18bba0ec42eb462f8c66085c3174779809a1de20b6c16d0f19151e2a382a481671a0c34780b293b711b40a2849b175126d623983ef17791c860db8af2838f027c71f407380e6071a381c5810ae631da33ec47b0c410da61dd89da8223317408843118bea0c421aec2cd1369046623285ff0c2e1e644f78cd90dd60fbc2f8849b081e1e7c39683fd0f461d441b48ab3042e2bac08c83c1002a1314260806b0cce1c0c1ae839f0cfa1c842ca83dc96b7) (ReplayFast.packedGroup 6 0x17841648465169e260a2bdc149122a080c5b086490c8a24744588443087617ec490892d0af624345e88c21836e20d43ed4bd1805a2a2c3c185f5173d2a2e0d48a8a829300f469a81b10c922e440a48d6e96c320542fa881a881b0d141e9875f0eb61c3c33887510efe0dd44c1840d08ae30cc310833517a127d64fa8614860f308418349838bc6260a183c30716c217bc2f9889e897f23742f9888c860f12fc2f98306949329242f985f11131310641185f3100930861018c2112e6207c2f785f112ca2e044a34c2d9b6e296a610c203184210bc6164c378a4a14d41b14c2d840636dc5dc4c2194b614940d88c071722143e2878dbd050928c615782c51462219260ec8d5182f138450f4c07904617c440a4bf591ba17c44674bef97722fb62178a5a979732bc5d74a97952e202252dca5b0bde17c44a14bb9904617bc40d4bb580861e3a274c587091e189a101c20309d12e8638b8b9e972b2334164893a9727251c2fa8964970b12242c18620967b18941db847b0a452c4e4a184e10f052c460d98c0c95eb15e43764ae3836e26b256ac64715012afe49785f9112d2aa64a68a25129d2a36312857708fe31ca1b0c31906c1297605f803c94b7296c4b44203817e00f41018b248507067c179828294b717d44a54a2994522c4c4ba4a298c8a192c4aa49e3927a191449d440789b2101a4cbc47f073524b649a85f5125d23de0728a089197232c47b4929919e17d446a4925907217d441f4921920217d447d476f912217e447d4407913a17e44a0416f880e13f40b784db0edd24764b189198bea251248ac94f122317d449f490d928217d44ac48cb8bee232a47bc89f0bf2250a458c8b11291238642d85f510c1232e2fa8898916317d44b3489585e634123a7c4db0e9d00960128bee808700940214121804a048243bc02515e90e6e012839a90af009452e4835804a2e52408c025157d1f6e0128b848faf00945dc4705804a296a376c025132d1ac601289e280bf009402f4153804a054a334c025008600222c6c0250086287a2c4c39712cd15ee2f185e108ca15ea2a0c88d0bf2233a25fc4e10ee5121e45285f912910f2654788db05a2213a1e3c2d3108a0b244164361856236841578bb71389080e1b08202878b11ec244852286c30d8405f83b984b2046a1cbc2c911a90d862f78d4d017e0d841cac427032d0d861ca83610c5202fc69a839703ca19621cbc3f9017e00342234395872a1084270878a872b17c414888ce871f14642ae8cd686c3184429285fd06c20a4411f436184b20a4403488d086ab36d422a8dba80f701dc03d81ca860f13843c64261908609846d0407180e20422130c025008628e2101c5ef06ed077615782c5145221920c3c96509be148a0b0c9471272107c48240ef898a0e84264405d855e0b2416389711406210a02ac9650a62258a012c025124a061c2f785f3123a2b5444a4025924a017448a802508662432012c0551252017448a86511a6a2474012805d122a03bc02a8d11125103be220881100aa24a432880ef0a5a14d448c88f706aa2a6c41a8097090e2a9c43b405d878a0f2402e81dd12390176012818701de0d7c0b988f6804b2444217802480b7289452785ba804b24440c383c9004a15046da891d085623dc02d84271229016e07785170b2a153c1e985bb0ef627bc02d805d02c1009602a89291222080c328891510221084486818701de232c21588f7060e165428b80251506215c11a8bed106a0b9c1304307923a2b542a042039022109c48a82031a6a2472101c42b11ee03bc1e98517084224340c38595119601544948ccb12320d1468f8307106a313c45882e10c45078e1a083fc839f08e411885510abe2bba0c3c05503c624a202ec05512520b6c07785b1072e0e3c676826b0332162a02dc8b1119603bc02e805b0c52313c19289211239057e35a8c1e82070d643ae405580aa232a076ca451362289202ac4bf01de073c48c8513124a040c33480550bfe03b4496864b122a057c1b080ef039e24642ae8541014624342218b1080ab03bc0c38857046a01742d88055049624940818669039e24642ae86150f3e1d6c1dc891d0a26383c5da8b3102ee24b4076864b122a15041e98dd311ed07765468d6e830f040c0af89250cd203bc30885b100ba016c1e383c919da0c8c0c3891d1a6a190c1ca4187820619a444a815f19da22c417a860504aa073c48c80ef0aba18543cc86e1053a0a7c3cf875b03ce096447087d70a26383c2fb84eb0e2600440b38087000b001435881868207073c07785b1072e0e3c3088589055e0adc16482cd059e22c443b8857106a06543ed805b00aa09c40ee858d0206080a1b0c15f0e0a0d84458860500b619a402e832301de18442d883c70792157430a879913de2494321892d189e247469a83958cb211042a0436182be03bc1ca8397071e1bb42ff892d1b560d8455489190aba2494676864b10ae09b448a823505b236bc236814515c6186a554cac302bd1c1656189188ddb03bc0af8669072a0e5c1c7826d19da0b6442b8daf0e0a24b41b086ec8e0b03bc334889506021bb61ae8541124a051422089148cd30f241e38397072a0e3c37686691796184407785b10e0a1444554891d0a2e24946f888f6955306c45d04705897e03bc0af8397072a0e3c376866919da215c2b282350792)) (q (ReplayFast.packedGroup 6 0x1744a9407993de01e20bfca550f2505e656188d280bb0174366801d01a629fa08fc18d0f15044e3cb826e82172a7c70f40f7908a257c66981991ae9017602e88d880f31bac4d7840f0bce18cc141850880bb1c840f08885124623bc3fa89651272288c2118905192a0d6424d80f70156105439b86eb13ba26cc3a487ad182a368406f8843096a195c4b8805d0bfe26dc5d78b7100f216e41d4845b060a173a06fc359093610544ee87ad01bd03de49c8423192a126c3908965144624141ac87f711de248c07b865712e201742ff8b611086042c3d987ab0f621b9c4d9871f136e2ebc20a8b75081e0ea42f581131b420bec29e41138142078c5568287062e017a085c49b1b8103de49c8423192a1c844b28a23120a0d643fa88ef124609cc05f8113193a042c07b8da082170b1c0a2849b06b2182c17d8c15049e2ea43d987b10f5e11ac22e86f90dce1c7c3a88719066e0a7c20a814301c2020c0bc40f7858e051424d83590fea248c13980bf155a047c3d987b10f5e1be438f87510e3210545ba840f0286132407783f7079603dc19b8305190d03de1af896b06b21fdc3fa88ef124609cc05f822b02f2042c02f802d02fe163c07b417f86b22be428685110d5905e6057868b0d1e1bec341859b0412143208fcaa1058e05141af896b09360d6431a85390b1e1cfc39d86eb0df21c643a48337099208ac1e580f795fe144428a85d90af2257206fc14509360d7c1ac84150e7e1bac3a48da90286131407780df060a0d8a06fc6d10df20b1c31982270c6a0cdc303859d071a282438a86c5023e037c11d80f704ca05e40bf866286c70c0c5048d3b0b363362089c49b04e602fc07a83631b42182c17d8c15049e0ac43d987b10dce1c7c14f841516ea020c08980e9147e02ba2e7c59b14120534337444590ee2a743c543638142078c2468aad05c2280c34886270cb6017c2e785cd1c2d078e016815501b5078639081e1110a23bc3fa896512e20b242ff846502322ebc4a38a190f321e7c3d180b706c624144f7872d0ea226742228b711672078c664444585e62c0a18ac2cf023107861fc8721088a25fc055801d016a259450c849b15b22bac42186eb13ba1d243d68c151b420b843a0805f062a0a940f08a388e83126c3fa88ef1246018448a896b15e2310c3a08cce922b00c42998877122933460bb81c8999f181c3048d7a9673179c59c4cc98c6216e42cd8aee888b0fe4222810f816e25fa07cc4c501f2043a662c3451a2a13c2661c2b7059e22dc660c1c710751ce61ac814508ce1ce463f4cbd838e2abc6d082af182a04643d88967120e1c7c1ac8c7e996f0abc13680a30f1620dc51582cb10b116be16d826d04d6034c144816b0b5d2ac62cd86ab15610ca608c84650651329e302824f13a52d861648b60993f259c2c48118993b210c21d883692ef0abc16382c5108620fc412842f088620e461d835f12ee210225ac2e1096a111264ac947087624ba59ccb390c65043e31784c50982043c0a7c06b029d321e6ac8c1e86532dc419484c49903093c38945c38b861dca628c83f06b220c206ac14518a101c6233809b1745009614480d5036e009406980708287050c3374c7f893635125f2c3bd17c931e6638885898ef094c057482b907230544154c7180861e2a637c0a10f152a3e5478887059a21225d3c3450eb226645d38b0898cf04ec2624c61959609ba62ac49b028a17fc628c46d059e27ea624c49b07de0464422890712be051423383451a8e13124edc5ff13b52f5e5eb893a97231cb43a689f68a1f06c45c885250a1d2d860a28b60988f252449d89e7108930ee47d89e710612f464a0883d13cf126c4f34b65868a35825a7c3ef0f561ec44cc871f1abd1c165a7837e81ab035438247a78f4e30525b0c5ff1b712b66442893913cf0fbc48e44b5891a280c32d8ad90c4e12d44f38710969f182c1278c5518291c160aa87049597063451c453d990e14f255fca1114712aee49e85f1125d28c648485f111f524b661d897285bb00a416e8888924b0ba4311492194aa2e7a48ec09b19a50f7e1ba863707bd245654e8a3891970ec4291470992de17c44a2454192ea17bc4b344878aba336a203c2c9146225c2101c4af0c7500a610180290773228c1b0c28b11b10c1e3848374840700a41018307119610bc40285f710350c1e0148203060e20242178540860f00a41838361085e0ee21b0cd350a4a080c48a843b157e24743b78e11090e18a43258361169e101a48ec2030886245640285f910292436324864b12a117962f2885c916317846e3436196ca17e449f4029840600a440f8361112b02dc366c21f051115ee1e98c18881b091455d8a3886c330d45c94029860e00a4217803c8293017c41a8bc28053080c0a48b610882080c0a48b611252178c48a857b199610ec221890d125a24841a28b4f116238446ca8511123a0f4c1b0802904c613c43af875b081a1c3c338877f12860dd41fe850308ae2b2c2dd4029868a2d3c45886cd07a6178c20080290e661cbc0a682390df21c7419b88950b8117962bb839a80530f4c5a788b1068a080c2f185e504ca10040c081850e5e1cb4470870d13361d341be837509d600a419d83bd0a9e154433b862317e60ba44fb814512491b362f186cf0d9a19c44cd83fd151213aa1b0c2c5056223841b0837e969f) (ReplayFast.packedGroup 6 0x97e02180b1060210bc221828b104e21ec1f7849b10e621d443887c106d2220c1b183d309b221fc6a483450a3236b4666845708b2189c2a7825f0b261c6c2d7841909d51b1e24f8c668d1b132c106804c816302c449c436194221e2a058c8d906c202c456988848163010c180897910ca1e5c421814508ce2afc16d8da10c1602c46e58ba881632afc16d8da104aa182c3cb88430596119c0a287f511de0c0405f842d120a1f7c4b58c3112ba0d14363849f159603643f3819f0da627e405883370dde1bdc370886c81631fd44918233045a199c34680b118a60ff2369c6d30daa1b8c436c75115d2132c0e881d516651f9e48281c3039208ac290833712ca031c37947df846a1f2e4fb89fd066d1e5e173809f0f232b2c134459d811e32a21b0c3610087009444688970f2a010c43587911c5212d4217863509362262021c795004a2234021859d10951c160c0866c8b3b225c2178443113222444f388290b3a22740c087048b3b224444b84d9113e0d7c1ac88a118fe16744ee82e10f5a30541bf4705868a19b44508bd5113e0d6428a84f10eaa31fa336c561046a19b45ed40438f2a009444b888d085e226424d83ef123a20a402187048f2b0094451404380861e3206cc0d904dd1e4616d8dfc8ebb11cc660474189363692093c2a5024e0aaa39fc867056e21320a7c14f0e261d2231ac467028a2ea42f386348e7714641a287df06e902c61f783f301611ce60478bde8d8f2ea426285e71a8d049e09380f282db0b6c152816d04d51b1613581910f011b0e17382e910911ab60218a3286d3193c6ce86250c4611fc2b88c128667010c3bb423b8bfe08ec1938e2e847717fc5b88ba90f560ccc659404d80da01341b486c504751a5e0c88a948d23126c4f8468f8c163682337ccb9109d18d63058cd306fe0224381461d914a315444c45cf90523274422883910620c0429c45af827618722cec5790c9e188a0a7c4c5029e130229cc49b08ca2d3c55b41a78d6a069a286c1911471140642f834510a5136e1a28bfc8327064c5cf44b586020bec44544458a622a121fbc1450a190f56298887703950f0e5458b9e86c70d8c4404227844e21821d4c8d30d86233a194c3d311f10a0e41b8c5118fd0a063cc80798dd60f0c03c422790b6214c1af8862841321b460a887a81df03bc4bd8a0883170b6c135417f89ba1e0a06fc4db0735035e24b8c6a80bb16543b140258e4200944ab896901be252c0bf844312120d6421d893d00ba02ac06b8b8f0e6e1cec3ac870d0e32062c10489610a2a0d144c284f1033e3342104ca8b0ee5062e296853112c225bc1a2875c82ff00944b9407f87ee01fc20941138316070c120824500bd037e05b805d94aa1dca012c05d004a1c844a780df02fd03e61f783450f96291206fc42f127e110c47e8359087624c43f380ab016a035c5c7873b0e32037c07c887712a2145c5e640f9953a1e4a06fc52d0a6225345228950804b017421d84430e4202fc01280df0936044c46487cd11aa231c5cc88cd06be0d644d083ef18fe08fc39b86eb13ba17fc232811913321d243d680f88227078c13781130a01078e0db80d314ad044e21d844304de09b40ca8199055e044c08f8443085e31242d78b1506fe082460a86c30f5a21044818467018d044e56f81c7197a0dfc42c89331276042e0858c1481bf10bc06f80d314aa1e0a06fc42f0225009602e8721004a034c52a8b9f0876110c039849b01121e2c3b8835f06b228f468e853114e611943c84073885e1e0a012c05d088610bc3908227003a02d406b8025119e2e6429888770d8d0096113805d087610bc3908025075202ac21d8443085e176425a80730502078c47c890b0fba238c06f883683c704640f18a73188d0a0629885cf03c7126c1f78c3b123a0d7c420407381ae02d4221842f03c610bc41c8145087614b429885390505009611380ab00ba10ec221842f0e42009444089351202250c1f78c9f0936104437589dd0e921eb460a8da105c20a04539896300e62e7a140c5fb00aa189422b8da4804b089c06b80b5003a017421d84430e420f5401288f906be24dc2988444804b126c0558443085e2bac39d86eb13ba1c643a487ad004a1c5c142819f05020ca43b8835f0b390ca624d83288b3b28f4539879085031444296853104121b0c28483591205009605a801d0156126c57589dd0f5a30546d0845500be018439b87590e7e1be41f780d7088610bc179828115662bc431a86070c12167433781cb045621dc1228883173a240c43182e106b20b14012833708ae04ec6ae83cd14e119be28885fb0a5a14c41048b9d12060d1427582e113b10f5606b80b5088610bc64a866f03c7078c59a421d8b2a0f542e041e3803a0a040e5821d10ee017c12281e318161e0a337c8fb0a2217ec29685311282078c4a283d30b2a016c2a7855d124a2522113ca55044e287a2ecc87b10e621e4413849b0e71173e47c835f126d14e6221842f192a23ec41c89450a1b119c5c88b0e896b0b1c1e38977106d0d8e34b8882844f017452a843b085e089c1b143a9910224d44a189e7107d0d8e51987830f16279c3c0428390fe2f44499422794aa1c845cf805d03c20dfc52a843b088610bc3c1878b0ee230541ac87b10e3e31fa104c5ad12b5078e4a08795128907860f18aad050e0c5c0db805e80bb))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c36586e113de19c4379829d061618cc184833703aa12ec0a6840281bf010c403830f04ee0d54006880d0372207412787ff0112098c336881901be08d4305848f0262189c08381090a9e037401a829f03e61aec372448f846a182c3ef833708ae1bbc31385750dc227bc2c1839b053e30e43194355828a279c2338815162a10ac40e87df1019009e021880104ee0c3c12c811b0372003440e880d046a0f4c1aa848f0122009c3ff435588aa203440e880102ee060440c852d05ee111c1aa819f043b206c28b821c891f20341e98235088e0d5440d85170b2a17043bd878713de1b445f3845d8bd20992013c1b9103a1844013878e84ef0c3c02182b106fe0b1c3ff82c504ed10666f78812862b0a4440b430f80860a4440f4277976a2002107c67f046216642de4143976a010e02189730876010c4b981431112083c4ba893d12ae119446e82770f3e1cb4217894b07de2d0c1fe808904de0664221898c861b095435f42d3813e37b213bc27708ca185c30d8605118633b4434856b0b8509de1678ac7013e211a107c0250086229c46e895702862224107827704ff10ec49e427785362c5415782e705ca0b6c4b7884710d2230c11a814508ce0bd419b86f70ea227dc2218908841f010c4b94143804a010c45380a185162372021c043041e010c050895511a200944a9814310fa10bc49f889b0bfe24c413f87990f3e1cb41f7844311fa09dc4a784d90d7e253412a8345116e1d741fe427f8d4e330c5d784731076323c04f8e1f1586253213bc8fd06b224c41f7889b0dd62e3c13b87128143010c050820f8876254a0d3c62701bf11fc24780de8143010c012889b014210bc221893f028621f402688b70d4e0b9442e8c89129a23f449883ef0c1609541a2861102d2253c69a8cab0a321584389875709d505a61ac85150d56130c3b2867882870094021889b01ef0a2c46840a18086254a026c2db0d4d010e021843b11b2010c01280a1009a108c21d88a301462b1c1fc843912e217fc180892311de325455f89050936276c55b823b10861ecc3d587b108d2116c0e382e30dae1b9c4d9871f1b4221944db82550a7a3504574827f082a363c107816906b2069a026c0430876009402680f68143010c21d80a081ef25e443540a181ee010c1fc8025084610e44518301192a126c050814505a6221449188ef0fea241455f82e505b621946d0860b04aa30545d487b30f6211ac22e86f90dce1d4419b82bf15d2050c11680e118350b4e05080f500860fe407b8cb71109028602183f9193a009402188a312f2028456040f7808610ec026c28b0f29010e02688cd004a225c1808043127624e407b8879085e24bc55b87ab13660d844ed8837013e0b8c42c8e1f158624ca07bc04d119a0094077c28b112d013602180ef055e013407b88db0232093621788ce81ef0134221804d01de0abc0218025049a0c04169842f01ee17fc2328119175e1f8448788fb10f608ec3cc879f0f46125c24f86e113de1cb43a8899d061a17fc1578465175e1e644f786310f461d443d286f9023223943f08145066e132c1068b330b362c4a186c3010c620abc2e782d906fe0954574829f042614fc18640f7849a10bc443894907de03dc59b837e81ef0fbc24d81c71892139c07b42d3808603bc157804d0516093601288a5023210bc44c404d81de010c012865711b20abc4b88119143225c423282af175e1e8c3a886c70f3e1cb464185ff0f3227bc62d87a50df2228c1808b710c62125c12681e705a6051419b84cb041a1fd402642d392f20b8c421424d855e11945d7879913de17fc18086310b1e2dc43cf872d19061e8c3a887a50df225e41268145066e132c3fa890510ca08ac036823507960f344b58cc90bba14844b2424d855e11945d7879913de0c045b884970f461d4436385ff18b61e7c39686e10fea24144328843133a0b646d0825515d20a7c0e881d50619053e4bc88a281df0c54141804301de0c54012888d049a236c23285ff0f9a232405f842f0886233c463849b07de046429c8b4f0c5e0b4c187814e862b03bc021802506290c36201830d0102326a1b4c42b11210c5621783690c3a0a2c20c83150bb10da6221842f0b9e0da418085930c320a2c2ec81190a72328467688728c330c04221842f0516176408c8539059a214a2eccb1d10f5164e14584198c32221a1b4c8a511322ae408c886b038e3282077c02501de2362141ca3b10dd03be03988a28163210c4428195178901ce55f89788087010c03988cd01620a0c15783011216238c3ee842f125e126c145887905ce0b6c172883706fe21640a2860b04aa305471e87b30f6208cc11686e70ea22ba414f81d501c203ba141c04300e623341b0828b10f1082621588c680e701cc058842f0886233c58a8c17173101ce039804301620a0c10443638ac22302141c301028a0a2c23382af085e110c1b1863505ca126c42d88fb0fbe2c544a2420980e6010c058842f08860a2c10482e705b6318c418883910561ec43d7871f0e3a0a0c26c8bd5107a097c4204209904e21ec43986c305c208243d887af0e3e1c7463f8359110213645ea887f1106097e28c856107a61eea039c043060202c412f8a11155e1e0431a849b00e5097e02180b104be0a2c1b1c46701ea10bc22185d910f621cc44083ef0d2213643a58b6510fd) (q (ReplayFast.packedGroup 6 0x1b617d862900da0dfa048c3f9014d01b60bb802784d60b6c16c8821108a33a42fe81b90cb1005631483f900160054442862907f2002c27380158c52184400a8657009a009c232823b051e228c24f8b63128e248c3fa88ef029617fc0bb826f0aea02245d78a750f3e1bc4349874b0f561cb426584050796319400880910c620cdc2db822b00da25ac06b8cc90a420152048c2f306060a141438bc3035a02ac3eb80cf00c235cc4e54027802a18a420c401588ca17fc308804d02ee18a4021802702960a3c5b1823b077e127c29c826f0aea02245d78a75177a1e7c37886930e961eac1f9872d066e132c318820d00da16dc00a85471ae6033a013c465009a05dc31480430f6a202c5028119175e20543d1842b0ea220344ce823b092e02441bf8d7508ca2ebc3cc89ef0bfe0bec31884970f461d444ce879f0e5a1b845a184050bd60d0457480271992084c29f859e812311945028baf0f461d44363879f0e5a1e9435486f9101e1ed40bb829704de09ac04482d705b22d0c40087ff07e605143d480eb02021a840f7868306060cda026c62900860fe402683150016139c0488821001a06e4483896d0cb217f46658ce912be21143368d9310cd024631483f9062a002c02684e7008617fc2328091140a046430b88150f4610ac3a8880d0372207432c89f707a6332c19a8d6d103102ce0db89aa812311942ff862907f20c54005804d09ce010c147814b16c608ec1df849f0a7215d430b87990f4a1e7c3d189ef0df219cc39687510c620cdc641808b0996083403685b70a8e35cc00a80cf011209bc0dc81990fe202444ad4015802a02ca2bac2af059a308a29cc1d916c6052c23285ff0c520bcc19582fb064e18b41438da10c2e02ac67687a50f3e1e843d186730e5a1c743a884cb0a7215d42d885650b7a19646a945758a8e35cc0678089012609b416c81b91081151e006853d8372240a29cc53913ee06e4431453990b610ac4294333907a0ccc42f40d78bfe17742ef858f0a9e035c318416b85b209b4135816b1321139e021835586aa200a26dc6ad104d0c56026800b110a0c541798301073b14ec45143158cae0e7420c814b124623bc3fa89710bfe11941668ba906ba2ebc24f896b0f321e943d189ef0df21d4431883370996163c115822d04660f2c04883150bb90e7620c814b124623bc3fa89710bfe11945d48497093e136c1ce8da089b733b443244198086207a1cec2b7175e1e643d287a313de1be43a886310d1a0cda18ac52b12b9035e54f861281231a1c39384650bfe035c265809114120f742ab8309868a0a4e58d8612812315a41ce8b72809b0a4c18a809108320c2409e848f159a2c545418db712a221744a7823505960cdc37789ef17ee01341bf448f85e60c0417d889b03cb0dfc16d81e48613024418a883b05ce1a9a0f2c48f0549024618a82930086052c18482e705ca0b6c20c837f0c160bec26d809308ce2ea41df8497093607640f28091037238dc53641e590b607940068db710c6214c43089f714262f9a26dc2db06fe0bec30582e7055e052c6318675162a36dc420883f046a2fc220cc31506120b9c021839f814e318219cc20710ee070a184c293062a136c1cf4091856a182c0a58467083208d43ef83370dde1bc437986f713de1a944cc86950ea20c240808405012200e401b8339004e272c00a80ce89b707640db89ec891f09ac0db898088a328445418a2e8833127c3638ba90e9626645a0439f957e0c521cec39f074628d218ac00b10fa0a4c021831506ab06e40348882862b002c44242e185c2205c0dc830b001a09b440e87ff101a0abc172814508ce1f7c40042938086002c401829317d22a92149c29304dd0c3e16d8aa486170b9c13b826c85c30bcc18082fb100a0dfc14282db04d605ac3c7427785ce28444c8421d85b638d43118625076e11442a3839a8017010c005810911a1069e2c38c268287231c1a28b9a8213202412c80691bd606e446c40278c62009c319400b84b2010c0058418820f35041ce400b861e002c148804301bf06e440e400b861e002c06f82f306020a442d886590086205c410880508ca332c69a8819050a206c0cf8dde81bf010c187800b0522096440b8821152e17fc55c8465102a2ebc3cc89ef0c622f9c2c7881b1b6a046a005c2590086106402183150522002a048c46307a2132a013c49f0b31002e187804300160bcc1808805037200341958285103a20340cf81b107a60872005c30f04b2010c013811b0372003440e880d01220ba402181b9103a003440683d304b2046c3da880b101e050c40381070f561ec43d689990e1e037c40c83450a3205741be855f09b616742a8800b04c605f461f899281231ffc6db8091028a119c40d89f70e921d2c4f7899916822f9a083c60b17f6042440a40df8b0a069a013c277061e0964021880106aa1ffc01382e1100e182c08d81b9001a2074406823507a6037c0c08819088e042426c87af10361c7428b8ab481bf08d4127860b0f6a202c407844702121ecc37c86d10dce0cdc132829d0276053404e808f1349009e021830f04ee20043da880b101e096401388070c16093c08d81b9001a207440680df020e09940c08819088e123c09d814d02121ecc3d586e713320a740ea81d1080616bc5f9410997ce18c440d858f1b69041e11a860b0d92) (ReplayFast.packedGroup 6 0x207428b8427102a0d6402e875701da17fc3058821100e1944676818b199620040bb820c81db2f9c45587b104fa02c638f8b8e815f08d469640038e4203b400a800308820a52035c9491282127c4a24003802a10644b2806b12e20784058801501da10a44a3835907de25c449188ef110a021425b81590bd2181c30482530d921bbc38387290eae1dec0c7895d03ba000c1ba840107fa026c1d08474800725741ac83ef12e2248c3fa88ef04e6005425b83470682139c37d871b12d61a2c35985950a0a1db43b58d250e3e128c5c78d67015602bc13281110512000c0c48141033e08d433f820f03da0862129c9af08c201e20f0c9650a2a145c285895c82b302c400a80ed0852251c442808502b21ca43ab818f12ba0d6427381e112d5077620384d503b907862ca8c5717cd063e1a287e3161505661ac86eb00ba2e3c4b580ab0ca6054457a895c82a326bc59f84bc80d710644b283df11de1fd449180b1110a0b2400a80ed0852251c035896b0a560d641f785ff04e602140a887290f32056430b854f08de117c0c784fd067e10045bd8ab10df61afc261868b0f5a2f1c6b34151816200540768429128e0d641f78885059217fc49188ef04e6021437086eb13de098c5c786310942128c2cd81510e260e9c1298adb015e11bc335418f831e28e20a8c0ab110a0b2449187f511de09cc1a383410df61c5434582511ace02bc278808310860a7c0a881e11b4101ae1ac83ef0bfe021400a84b700d50f7e058801501da10a44a38359110a0b242ff892311de021425b895d093e14541a284b5145a155c2b486fb0d161c8c1fa870707bd0fd61f782730dd601e43898b8f094631da1d3c7990f3e1c4c3968b7a82a3034c366406b8b2a145c19883f5074e017458085630d5e1bbc3bd8799094611345a983370b8201ac0a840b181da02c400a87210b0711044b24193832609ba29cc473195e113227ac3450aba336c27a44f1859e26d2058c0ed083202c414a438d8332062a14ac38d002905061658141052911c6329860b1b420b6c312862308ee1c42230c62b0a090a561198336816302c420c825901da09cc4b8829515be1b6436e8abf10861adc16d8da10c1622544a38c3112ba0d1428a892311de0fbc1ac853904de05dc2788cc50eae11c423089af19461bea29cc08914722c2c0b681630e5206944f785b88a1725ac273c5790ca61bb2058c41901da0054058838d887e2412058c419186217fc20c825901da09cc042801512ba0a5436f838d089a387c421886505c602c21c6c92311de17fc3cc879f13de1d6c5b88631144a166c2b48429071a12844a344b58c2a1e7c3ad8a2512b9127e289855d0661125e41e8a1510bd123e1668df4889b0b3c4e743318bfe2f3c19888c0883309dc076426387de29ea07cc5b30aba0cc45e740ed903e021400a80ed100606e4006881d101a106441086511a6a109c66585fd1036205440c851106b20d1407c805d04c61faa20cc419072a206a20cc5ff001a20340dc881d0b2a145c5f387af0e32109c591881481db09cc04280150c5209640dc800d052a207440686d907e6206c20c88210ca22a0c2138ccb1002205440c856101d91066407880b140a0e9a1f9c52517c21ac21d3c5ff0a2e2f9c5e787ab0ac6154c4d986fb06ab117c30b43058caa2f4a0b6c515116902160428301002a05b408d844111450c0e2ca851314c105b60b6827705c30bcc29d416b9102220c2ca816b10e505b61798015103e06e4006881d050e0a1440680ab033e06c440d85950a2e05ac2138814810b0c04179808505c212d40b688a485c30bcc1708bb713110b86042826b05e60bec6b282db1be505ae1ac8b8f1a0e142a068c5610bad0216068830102d60b846498327065a09bc2ff8301096a071c41484730c2e1e94354888f11261f1404480fd020202143c642e182d60c14181830105e60054220825912460b8218ac09f04dd0b865db87f5052a1f6c36e80610d0502160b18039006e307c33183f3010a274a13bc441002908ee4a28bcf128505ae0b58301100a0bcc1d3420d97b620620b5c3270bfe0bec40383f901a205ac16c87ff08e6185c3d286a90419084e22683f301d508362398301101e1ed412c8327065a09bc0448101006e307c36d829482d70bec4038301100a0bcc136828502d6029a068c30105f607bc10680d1096a0b5c42540d185f60bcc109884d032a09bc5db8a1d0352298c05a80d10225084e00a82d70882219206bc0d704dd083640382d7100107be13580d7832a1efa026c50d10c9005600a862900860fe4005887d009a0abc40b8629159a254c00681b911fa254406b823503de255424782db05ce0dfc6048db70c1630120f7c9510c5218442b28659136e34d4665879f0eb62aa206bc85d191e0b9416b89550cb20dfc6658cb1068a2532026c62907f2002c00a86a710f9005631483f90016010c00a802786aa221200ac015009a18a4021802702ee0fe45f5897080db284c6194027802a01340bb86290086009c135806d07f22faa036c629037225b432c800d0bfa332c69a89070a2233a44af896707a621142ca82e3188a016a013c02706fe01b400a8629008620841708277001a06e43ff880d103a0ad40a284670fbe2a0c4004027802a01340bb86290086009a036c015009a18a4021806d05f605dc4b8818b1b41))) (q (q (ReplayFast.packedGroup 6 0x207c40283010866108421b8817102a203424d801910420c2c3ff8145061e201c60a806d01bd00662198817084220545028ab704c61eac3ff89b3014a09b4171880114fa0062012c259016618a419c83a11272108c21a892d00490e8612c80b3067210ec314850f126a17bc1adc44100850ce612c80b310261d1440f43058bde01aa00ccac31031005e00c80170a1102ce31480150bde17cc05983a1103d02ce00a85f1010a18a4059840717aa2fba059c0150c5202cc1d38802816700542f985f1010a18a41ad840717de0c1428785e30bc2208440b8339140a11944588bbd0f3e0224396898301662062203c81d085e2512026c04d04d50d6e1ad8c4087eb009c43e437f85222212042c08506fe18a400a806905220b7439a84271109032e2a6817509c9021604280cb11460a3c1bf40cb81960dfc31480150bc617c42f98a491c52146c213813d1122101c44d408586fe0fd404280ca88030b9c55f43f581960dfc2d88629002a17bc0f283f5185a100417389bb083314940d88c290d6110066db8400880f0f4c5268bfe880330244a7883f150610ac233886112020b2c3ef43f58ca2109c2fe852514b5079617982fb03c9032e1bf80bf0b6218a400a80290bde17cc065888510d6220469a83950cb1032e1bf80cb002a17cc1f9c1d91145032e00a85ef06ee16c4314823b0b6200542f785e106fe18a42a08a5b0856240402e89591996032c32c43df856a0e3623381450f950dfe00a85f30bde18a41c6837e874f10bc16e438d871a0e8649689651702228a1c6c38d085e29221c6cdb717d90dfe00a85f30c5220145dc8db7103d08ee11d86591a690d6e524842f11450ce6603881f08562032198cbb50ffd0c0e1f78302820f08b408343118a2a33120f8c5f503e10c0e2f1835a820f0b34083429588b6362a13bc1b70671016e28b805a84c717c44ed425398c611420f8c51503e108ee18283f28227001c089416d8bea05b210dc2e909d108662fa8262841f00645f2420d8bea26120f6c2d70d2d007600e80b900bd07865af8be68223044443040cb817e0e5421380ca83bb194466541bb8a5a06641a741ad8a8a13920a8c3590dd62dac0a841598a6205620d2c3451831063e1a281658a3213aa035c5130b2a15742ff89b716ee0c0c66b8799047208c41dd89af13de2ec4318801702ca0c0403541898d6a06920b5cc911c7105a65f389eb1489057e48783ef077a0f041df8b0082b319542fe414f89b62a3a0a0c8270d8a2092088c83f05c6342c5cf406b82be069200ac003002a0a44442806b010b318405f83f9010903e617d82b50ba902165f48abe80d700546188015000601ac4b5828f11460a4444287f7010a14840d8820710ee031656581c4810b021406240ed8a6621dc07681ad038903b629988771b9e017a068cacb147206a40e240c580060054035896b120a14cc14788a3052222143fb8a39035206341038877038902c652f8a38810b00544b2897100060054148888512ba0d140888865032a09ac67682e31b4232c4421406b802a30c400a85b112e225745d983770a26127c1938bce80bb14642ba8cb4802b000c14880bf002a01740dc800d1bd621cc035865d0ca2109c69a8ccb1bf2356c12d83591536291406280b10ed501ae00180bf03b200541ca800300ba356c2ff8291017e003443981b91bd6076400a84271bf20d64035819f050a0a2417980ab172e277c5c7406b90e60d6428b816b162e22aa02ec00303b202fc00a80850ca2109c21e81b91a6a332c03580bf12c6240c4a2805d12b501ae00a80850ca2332c69a8a830bfa144421e806b1202214c47f8595046a158405785d70ef605dc4f7818b189e0dfa035c00303b202fc00a80850ca2109c52f8ccb1a6a06e42fe8511181a067c0dd818b06fe2e7c17d860b17ee22ac3d783590e3a01aa042c00303b218a40db80bf002a06e400683f3010a2404481890713aa144c07c4085810a000c57181d8810b18a400a800303b202fc0dc83f301da0214137826d02ee0654157814112ce257c4338517046a03420a0c5ff026a25643b3885f0a2e16545c68ce2826b146427a40ed92c625b44ad8111068a218c6768a4106fe32c44204085800618a400a81d9017e06e41f98427011202fc0dc81d914be02144a489671536257a042c0890aea1ddc2ff855d068a146430a823b15c2291a02ecc0f0621000e02e8c35002a000c02e84410236207c0dc800d1a6a20744068651104213645028819068a157428c8b27136d0176001808500ba05644b2814f18620a540768015026a25c4451895d12d62afc23882db1b420954214894707de05a209ac0150bfe25741a2811110ca06541698843085214e41f7894681db04d4482803101da285c0cc852f039a086c6c840ed81da25c44ae8abf0a26062209ac5950a2e063c0cc81dd12e20e3445188ef0fea248c3cb8abf1b42210c15782e50c162fdc12a88650f661ebc11a86f90dce1c742de833702822ba414f85550ace04d40e888f683bb145c2ff833117ce15943d589b3089a210c1698864831f145c076897112ba2afc0c4c2e510ca08d42b088c105b61a3a0acc27700b903b62ff80ec8223387c2b5879f0eb62892076cbe70f5626cc24f844d091e125a035c9450b2a2504057806b1506216a02ec003010a0054402811b1036207c006880d0372) (ReplayFast.packedGroup 6 0xfca022c045042e16fc2de837107b505a62498aea82c312945c7874306761bea0acc953177e251a09ec56f0c3504ce486863c823f255c4b7815912e503e600180bf19da0346434803d10c9031653a874b175502e63fa87fb0fca2df455e87e0810b192c55e40338c060d52013c73f059a2b12005c533001500760c68776801700c45434003803a002c451828f0005002e0428003004e00740058843010a2afc001806305ce009a005c003010a009c019801d00162afc3fb8c6104ce28e407681a9040d00ce0318033003a18a432d80b910ca0b9431287d1078902e600e82cb157e00744a9896b00c602e4001813d00660fe4005836702c2018c00e88bf05b60cdc3d38da0817308d403aca8310c9018e00e8c3100060074042895d004e0074001830f003a25c403a886500c60adc167826080c701d405c801d10ca000c0428953029625c42ff89230fea2afc06282e31b4206544218a5304de11b43cc87a5011227bc37c86a9020228e419b813300c6138418b89648173007403a80b910c901d600e8971000602144a9814b0bfe002c1668a7d0f4a1be403a801d05c1031616b850d04d502e617982fb018a3682042c0330862002a03ac35d066e25ac115853301a100ce00e8939186a01d200ec00b000602fc00640198a260782005c00300160dfc0058abf001630c400e82db0032002c00180bf0c520a3c451853b18c2099c51c8a550352138405c834f064a14dc029803304ed00660058003017e02c4187400b8032000c0058027817e0a440138734801710cc00540198016108400180bf003206ec00f814f03b1006600e8b15000602fc00c830103b1006600e800b0866079400180191b42021447d88fd182a052c3d986f91506214c1598235066d021621981d9019a18a454180850a4a1ac2042c60b0b5a089c28c82b30ac208d41b18699129d006605f82db06720762005c01d0032002c00c80030c520b7200cc01d000600640ee8ccb0332047c327818b1b420214498893718ea07dc41b814b01f22a0c686401983ca007400186290032047c58a835302d23684305808512661f744718931126e052c0e78935083207620fbc2e706c1073e28c83d30b2a2f9c3d887af0ea21c7461989e1039e1702042c085002a07dc2f789631b6a2c6469a8d2b16fd05a667686c10e0605a44998931126e21644e185191a1a158441b82cb0d3105a6042801503ee17bc6db8962823f000c05f84468033079400e86290ca2109c69a833114b600544978933126a047c6d0860b02d2268400c411f823e062a1a9c8f9010a240a198c6291462005447c40198032005449b42dd85ba0cc219cc26b036e283c60641e5803a0794001400b8c520ce4014842700150ce643c8085162a220a113c22710b9079605f829103b20794013887d0372109c2198019066300546f7431797ce16e44c541978ade156c38d40c585ae0d4a035c45f07e22ef200ec06b186201ac001830f00d60074062893900d6000c05f86290522221455f853b18c2029451c835b05dd0076035833912a625c44ae89050662065c001814b0bfe1fdc3fa88ef052214ec22a8885062e2afc02f82af05b20b5c030884310ca2d6406a856b06ba1e6445e896b13de0f3400e89650bde33220cbc33100d62574001819706fd0ce60358003017e0ce449c828f11461074058435b8352081c1928c4d02250ce60358003061e01ac062c08512d6000c3148291002a22142f7892d12ca06c4290801d04860312187c28f114501d64b285ef002900765bf81b10a4200745658074832f09cc03589710bfe241449188ef000602fc3148947125a33b4432856b1c3e1e643cf89af13de1d6c5b8863109420c3c0cb8964861f14542dc820d0a92166c275817b06860c3a198c06b05c10c160db814e80d7000c0ec8ae300d50a06014800a83ef021400a85f3114101ae001829100d5042e58c894e817708e41eb8d6c80d701ac21080bb000613dc05d8003017e1fe205dc06b0216108405d800283431bac53d40bb817e068405d414f94be0022085c10b056e36841678575029d05ae2648cff06f5042e08581d90005042e0358421021605ac6db890082d7000c05f83050a79042e035800302d607dc1408db71102250c41f894f163e0b641718da102162182140cdb7128631544a741f7817e0e540fb416b800602fc219833107ea0c1419c85150bde25444a2816b06b2126c1408e1e86630c141988003067302fc0dc433192a231544a2430194be28f2035c003052201aa11dc19f041901ae00180bf06020fd41808003017e18a403585ef0be6111c19c8935112e0cc411d43398be617bc042833912ce2294198896c8673021405f83390372256a19cc1d9010a17bc2f180bf0aea0ce42328bcb068a151a19cc951129e0cc66da85a71b7501ae00180bf037201aa180c15900d6109c00c406b8006005443c893314ca005449d89370c5208ec2ba806b126900663148abb010a1c22001c06d103e000c00c8885005218a4180400380da24e400c88850052000a036c0190c5202cc036430f83121c52185c85918e220da059c42f08820b74021406d8032200c01480150f72204a012c3311001006612c80b30c52009400c806d1272228c2f98301886a010a131ca3710c901b600c843b04b202cc00c80250c52225c2f9835a8033009412c80b31026)) (q (ReplayFast.packedGroup 6 0x19404188db08ca033c46a842f119e0fbc1fe872d0f3e00fc2ae810711ad033e126846507de343c188408380ca10bc46783ef0c8a231c4688adf04de20b40bb8467062234d446a4065808610bc5fa402791a6022404f882d143e11044688b0d0e521cbc39689af0e1a266c3cf802711b628ac0328629008617bc5fa84bf11aa06cc57e4065909e0d143e688c511ba2f747088511085e233c69a88d5125205b45128359010a15642b685050c6e08545954027804e00fc5ac855d11ba365446b403f807e1104468403f80ca009e1578027007e22a41618aaf1059019630a861b0c0a11b403288a8804f213c30882d5004e01960e3882c807f0b5c65d40338aca0b5430d40218c02155c3094001827e11cc04988c9118a089c39b86930e96132c4e080210e661cb4354879f00ce04046528b590066186c30b811700ca0e942f085e70c021c6c37d867b0d461c8c3a180eb094e0004041803f019e104c2b2811c8043024c2398405044e034446c88cf027e1d2c4e0849308e6132c3498093004202ac067837304110086467841b0856050c0104227933226cc5e4412784d62abc0938399033226a2111c3e50bb9084e2b583088423000c49e8013104507fe0de899f08b9044e0d4811283f7000c427405d8a320514233805d13ed07de0db8aa2804f009c46d884f058222a20f2c1b714fd07861e087790b4107763b18748835b19140ca82e5081209a20cbc2e904362a34311418f8c0a36820bac46d13ed05c638b878a82df15744994167895e2d520b0c55d03f5054e5c2857915aa19f40b741498f922cf209bc931084224fa08ec36f07b903e60c085488027000c00982af01f20a6c6f240f980260abc00180bf039e04dc0a482b5059e368408e831901f105260a48da1056e0acc129811c82930c640f241478e561012035c1770cd901765d3874a8027004c00180bf00d637940e78973037200344b7890900ba2a0c0928869108e36dc11a809312d2145c0a389610ac22a6c600894b084e255a0a3c125108e24240ee838d12ad0176001806b12ea170c035800312e602fc0dc800d121225bc6f2805d0aba179c30287311186078414d413785220112096c55d0a322d1a035c0bf007a01aa083c64917a503460498dc281930b6c36081ad0c4502c60b3829c80d701ac07a83f9017e0a441cf888480d702fc01e82910026000c05f888510861fd449188ef02a62afc08e82d905c63684068860500d6254c0a58465029101ae05f8291039e054c08e888510862afc16c8da10c0a000c17180d1025a004c25b8b5d020e0d742b28137028e03240358905084a02c2035cda10c0a18543cf872d00d6058423785c882c3368430286150f3e1d6c47789230fea063c4ae84d912ca145c50589f4825b0a4405f812d023a00f40a9c8850802210a096c0bf007a04b40098003017e0dfc42187f5124623bc4a98abf0296119416c82e31b420344302814993f6185c3d2879f0f461be43968751066e022c2658233045a05240448c608293181430b879f0e5a1e64370806b177a31942f5829f022e3732096c0bf007a073c1488013000602fc4428843157e0b6417182a91b420344302812d12d60d742b28235019202c43fb81530956349c30a87a10e3a1e7c39689f50b7e0f2c26b8457084a10141b88904825b210c15480b10fee12ac096814882b311fc2f2413d82460c8a099c319050904b632687f702a60f9c23c863b0b460e6c24283e2820f219411a8b5c806f00dc0198106824b0b9c14d401383fe000c0098b56823f0604665894c818b15f41cd40b98c1a1c4a009c0bf002604740e782f30a7602e406240f981f22afa08ec03d12e104561ec84ca81f3191431e862517820edc3118543073503ce2a582230b550316322812c81731914672406788ce03f2009c003002637941488066810b2c2c68d821880cf004c022c0bf007a2212015c90f0089004e0098da105ea0bcc1ce8dff03b1004e1798013077e248c01589130296019c41982cf01260312033c9230056244c3ec838b07120e1c0258049008e0b641528067138a31f2033c14b0fb20efc16680c501122604138402b800624ac1df83bd010a192c48783ef005620cc167809308e61cf42f08d1c80570b6401582d915ba1da2009c3270025011647287e1141100de237813c80270cb4009402b8c7a0a940ba8b7880270a5c1798003017e03e414781cf03ca024c239803714ea0314349874b023a132c14380ab019e004c0338313042e084401588ef007a23ca015c473012629d43a584cb0d26033c0338737018a01141f78ba316a2125439887330bc2065c3548b8f0cee04041b78039005501160498003008a15bc2ad80b90066199205cc7a50f3e1aa439687a9168630fc62e82130d46065a022c4730126186c398879f0f42179c19e83f10e5a1a142538c65140d00de05f800305e603e414781cf03ca0cac239809305e600dc1f78ba3192e1cc439487330bc21804301856f0dd61aa407e8115050e02ac0b08aea806f11cc04980f503ce0a5c17980b901e6159430d87a50d5203f40808115006e00ec189811508e6186c3d0871d0f3e1cb40498731080a084c02287250d4103ce08f8a93050a04cc0ac82ad024a03cc229863f121a2d720acc54b02e104ce099815883cb2edc0f082a514d60a120f0c2d9108e00f442141cf851e) (ReplayFast.packedGroup 6 0x2c6401b42e189fe2aa216ec4ff11c10b566da8036859313fc52142a19ade00da141cd35006d06be0d78036835706ac01b428189c200da0d8c1b1006d09a6290803684cf149401b42618a4e00da12ec4ff0e8d092e27f85aa836b13fc0da423f8b4a00da11ec4ff1351082e27f84e48413137c01b41f589fe0d920dbc4ff0a6d065628f803682eb147401b414f817e044413985b4803f0d142328d168037001c50f811100b2013c00f801b039607241258195029d05763fb84330f9e001c3c587f7002611043db412d800e04b450f80030ff9053e14587c2825b36543fb412796ce16a46a14111836e1f1a02acc7b160d00de01b894f0b06015207dc7591b4501a630280fa80ab049c40d4037806e01a44b24037806e2204088896500aa115c1408963096e00dc44080290876110c21789351202250c1e9812d12ce064c2fe8511029e1cbc396871d0e9a1d044b488d513ee130419a84931a4e17020a7c3ef00aa115c1fe83450a5a2562096c611006e22042c48029096e010c02a843b126a10bc4a183ef08ae2e8418c8ca7117501564b2806912ca015421d89348107119453b4055806e220401484b700862354145889f0106053c4b384650502258c4b2844312020f4c2178943006e220446a828b113e00a425b804300aa04b454980db117604c43cd8b4c829f0a044b18965088624041e980371102235401484b70086064c7088621199614442a7895902ba1d3412e412d806e2204145889f01562594140896300520b24096855d12b214b41e1412d88ca0fbc27c861b0f321e7c375872d06d502a60a2817481071fbc016823c80ab25940a78055006e02a202ac26900aa110c480814f126a0224041896700aa110c480814f126a04b42968959068a0224585872f133618842a78afa825b01542fe40838502258c0968ccb12b101560a7893500d200dc4408029096e064c4b38055006e220401484b70326259c04481f50c0a17fc45d896911aa0a2c041889e83eb2d4413441938c8a010a0a7c965087601a640d828112c600dc0344127806e356a034c069007a25a2088c89f0516235202ac037072e220201bc965006e1fbc46a8055000625a408889350026206c0a78967038e20fc0fa8441129e064c130403791aa000c4b48111126a004c40d8441129e1fbc02a814f12ce071c41f81f5123623ac3f68089024e09ac16b886104120fbc01b8cd30542124c31f86430c9203ca104c8d5022224d40098269103500de0a2846707de2d0c66982270e661cb424e86f10d521e7c033803701ba29e419b412784ce049a0a7c2db0316049e4c0812680ab259402a81118876235440d814f0bd9015646a800312d225940a7889f11760bd449a8013103611044a781110416259c70880550886240411f89590a5213ec2c289630412348c1ef883e847f259446a800312d2004c40d8441129e259c32282830886240413483ef1c2214441a283fd0e5e1cb44cd874d09de05dc104883f028a08fa141c45708ce2a9c41f420b926a259446a800312d2004c40d8441129e22ec15b8261126a2354141883f04162b0a141c1111176181446a89650026206c220894f056e18543d187510502258c232814f113e051457389f7045624040cc8dd28223259446a8013103611044a7814f113e22ec17a8255123623ac3f6854f00aa259c15b860508ca185c3cc86e1053e0a044b185650aba2564088814501ca03843ce8ae6850323544b280031b2a25a202ac96511aa000c4b48013103611044a7814f113e22ec17a86451c221884311844308ae0abc17282e71202218441f81450fbe0152138c6470c4103ee16080fa84d310bc4a1421388ca084a129c0e1053d09362338a6e829f25944dd814f129e09342198934849b053c4a784411036004c46a414f829e093449a414f8fde10ec210814e849b23540018969055e004c40d824d12ce094c130c95908ca110c6ca890112c60d142ae861b0f3e1d6c0b242538026206c56180d31241093646a800312d2191466588d50026206c0018969085e250c1f78adf107e119c0a28443120238444ac834507fa1cb43a6823f93ee01520fac2af059609ac0fa8860847b20d45d0420b814a027c49a8013103508264b382e704122f1440d420992ce0b9c46a8013139224d20fac191173d06ce14f89d10c2905962ae8164806711b401941a7841a26c42a4416d82da213a084c109007a237205bc0b71525019603281a681d7194432280ea834f268446b415182a21d5a0a9c52902a505b62bb81a6823b0a9c0fa82ac822f009c0ec880881d70a0446e408381a62a4a032c20b11ae19240328809047e27a411e8083022e03ac4168001119a04fc23685ff13f6126c08e40eb91ae082c4f4823d010619240328cc701d5045e32789f314a221bc2c683c68107045c528808282870b644164083822e082c46b864900ca2024041884f047a08fc4f48a5911a6050c41682d91475050e53e87a30ea20194404800108da04fc46689e5023b108446741178416235c3248065047a27a4075c10910dd020e04180eb11ae08f41058649022e0a041414117817e108452f8a1e8107235c324820b010606e2075c8d70c9e0bb401381b911ad03465938612804f009c21d88cc819f11040324083897e010a013ca59004d00fe4e68306804f110c46988c7004e1104463834511a2)))) (q (q (q (ReplayFast.packedGroup 6 0xe1c0258049008e057c4748cad026f1784491819310ea04dc07b892707160e241c3804b0092011c1df85f7112607dc0ac882e82bf248c1c58389070e012c024804702be17d4015415f82be23d40c5816f123d062e2f080f7124e0f041dd838e82df248c1c58389070e012c024804702de00ae210802a82df248c2f881071255057e21b892282b30354464406381ee248c16488c900c624aa09bc30f124504261aa833a81ef232407b8923000624ac52e842f101d03de48781270bea091407b818b122e04243b5871f02b2242c4d7877b02de057c48f8923026e21d429a88f506be24ac0d6885504be23220c5c16f0a5a248a0b7c9231c2205ba0afc9230a6229cc4914159877e0ef46a240f79246144407b8a73123d03de07b890b0a22248c093813710ea0e2c1c4838700960124023851311d20664708818b125622bc305815e81ef248c09380f7123e145c0ac40f79246049c07b89170a2a056621b88f481ef248c327815901ed09164918339061e09144074241877e0ef41dd824087872324009880e86770e541cd41b386761892064c0c90505068630281b282a7068413340f781ee193c0a943a7896e19621d2c4b709210e8625b8446873f12dc1f5439d896e0fa21cbc4b70965005626b801482b7056c00a439588ee00521bfc41d00290dce214801486df10fc00a436b89a200521b2c4d300290d8e267801486bb12b400a435b895200521aac4830029055e0ab801486a7133400a434f8caa005219ec43500290cee24080148673110400a43278ca60052189c42700290c3e219801485c3194400a42c98c96005215dc43d002909061f78d8c832704dc1338193124e010e70885fd0ca2010a0c9c1370052064c40782830482091610d890a84830efc1de8421121e062420a80ab015a0c4c449418983120054375874918be052c464421b802623220c9c029040904de491821b0326245c0148443087604da0c9c1930437203c14888c88327248c01484411996064c1028926826f23d409b890a840b0efc1de83bb087610bc220890b121e005423283ef1ab906861e083bd07761444298852d123e245c2ae8a0c8313248c325816f9256056600188c8826f0f041de83bb0a2a0d146a14109877a0f042824085879a11a42654043810a000c0148043164a208a07bca81091211ec3a7408591b200a40218109002b005409b80f712a6086c43e8029010905461228241009d02160218c2100a2021207bc9531136086c07b887c826f205c0b78952826b145c63d84bd0a0a1c5410a8188823f299c0b2410b805a308203cc5330cbd005600a887d0436254a02ac02d039900564a9807901ee226c00a802910ba01544a8815913fe10ec217811f08862534498893f11fa15ac1f7803702a2152202ac07901ee226c00a885d05a200a447387e50216253422188fd026a10bc6568055127d04d603c842f026e255c085894d002a21742b280f711360b44014893f07de04d430a87990dd632b41ac841301562a4c64088b6826b24fc00a8605116e2a4c09980ab033e32b428b83590409042e00a885d0aca01e407b889b05a2060422188fd0342255c21d8931026a181445b8319152602dc08580ab02ba24fa0d0c85d00f2110c47e8181002a0b442ff8135026f10ec498407990ba0b244a8895300f2253400688fd002a159416881370eb61e7c4db82ba826f14640c08b8b002901e64a9800d11fa32b442e80f70592226c4a9881700f2068409b407992a2254c00a82d10052239c3f282bb00ab0d6428b85650bfe26dc2ca8ceb0f32335c1178237135e01e41e780548593254c2d882c8857b0af44c7421b8d4e1e4c140821b12a20b260ac89a0843705bc40b87931c6609bc0518931002a027c41d8473055e1374498816f102e00544a684430aba23f46a78a2482b327a448681588343004c468416f94ba0c9c4ab41598006255a00ac01512a623440018a29199500564a98955162a254c468800312ae05bc4a6895102b221742b0895311a2000c514895712aa005443e89310026205c217893f08860fbc47e828312220b24170849303421d5a0acc955002a2a0c43e4085805a044c3c9401592a600a44aa830f126202144df801514510216187893112aa00a446880150026255c40b833902b220ec04d844319963844217828311fa2534288893f06b22c2c0428d850e51056642e82e904362b240ac862286730c3c49888d10026205c014801512ae332c4a68d95088610bc141895111fa24fc145838107de054444d42bb807a255a132c2bb04c90c3e187832780062342187c95702df10ec01e415d86b217d45c78755144903b6645895a800f001c076414f800e19a2096c00707a9049e003830e8243001c0904111800e21da068c00710ad017e003883480b3001c4084057800e26b2027c00700bd007e0b789368013001c004401b88ca14641a2855d003e179c0684007800e053c003815d0f260c9c3fb801b0a6a1dc41e983390a5a1ddc28881110bee016402b804f085e10ec2fd878314420d7c1ac834507de049c3b9401b825a006a19cc12d0fee099c00d414f829e1e3a198c013143d0c9e09687f2819713fc06540f389fe03ca192c4ff1821032627f80c8806f2f4c01b4107820e00da18bc50f006d0c4e5bf8036861f2bcc01b4309962200da183c4ff12510c0627f8b9285f7) (ReplayFast.packedGroup 6 0x2b2c0e1400f800e207c007890511b2004c49c821f083e3032007c21f040e003c088896a801f081c0a8805711b2000c4b98007103e0a4444283770b620aa41b381b715960bda003c09d12d6001c0d8826900fd001e08588d9013a25ac00189731862003c4828031000e2e0c29981110339001e04e896b001e241446c800312e62e0c5658006801f087c46c800312e60144205810b013a003c4b581891862257418088651b420acc3fa8c2105120a14030802d01560bcc13b817715960e3c05a893901a6153c2b5897104e2123417586470291034e127851506b2069c07c87570dc21bac5728413082a08542f3849d174a0782007c96b00a2102c618895d06022364001897306de24140078c21051200b4055827702ee0cf41c7893880ff23640018973137a3082007c19f12ba0144205830110ca1fd44778359041a1d943b589990eb21c7c19e893907de07c41a28b0b071608642b6855907fa01fc007817b0892090204ecc3d02160ddc51c809d09ba257204ec05108160c0443288d903123684159839507de000c4b98c21046a02744428a3914aa034c137418991b2000c4b9821f026502762b0818107021d8435e81f30ebe19c43ab806111de093c09e8713013a026c307818906960eac1fe4395843e28e451188d9000625cc610802d03920a042d8839483531d2c4cc8070821728e446c800312e6042c0d4840d18410ece59589f0816b02d419c8884870715847058a4f015d04b60018888816b221421d8885000622245198c21005a02d42968a8a816b0e0c51981a9016a221443c800311123084016812d1106018405587c110e221fc1d983bb888621ca1d9c3d300a20fbc1a2831702ba2da42a8855f05322caa04cc6630132012a087ccaf01050146087805082ff144c2ae8605090e13aa028c3bb18420ef44a38531128a110c47d826702fe2504467805110b615841d9875b0efe097c19c43b3944a3252028c02d00a20eca1dec3bd11f61e0c1dd8c21005a05fc4a08a9d049225144a38e1108762524160892e877b110c4a343bb919e000c4a543b382261e0a1cac4dd036d04f6127813c84cb093c132438f86b22e3c3aa838b8a2a2f8a1c4ca19137224121c3c3590bea33f21aac937126620dc49d855d08da186a194c44f072d0ae62398226827b0ae41d9405f8c7618fc02f8059045204f218ac233045a02b20a1c14311510c0e16d88a885372844004429984622ca213fc3ef06b21cea06cc27f11ba03644118013127a00244b9842114bd09fe06c8e1b1045036606c8972824b06bc54840d984fe24f464689610886242414d8299024a21a41728975058225bc06c84448583006c19c412591ba32344b0827f127a110c4848345024a10bc4d0828312960ce44b7851306b215842bd427f853234ca034c30300d224e202ac11100aa013a06ac39506aa31ca054c2c1131d01a606a88cd1272000c49e831512660ca44598939000624f449b80a910b20ce451188f904be0f4c3c3877d0f0a1be44d9875100d224ec13f8ac90c460edc22b858b0982150c636427f8152216445982b3127a08d413f835f828a0cdc5008c32865302a442c89370ac20d8416d82d9127620dc1a78813048a288c19488bc869f000c49e8a5d12710cee12f8cf3066d05c60b8889681cb038c0728240815324e405480d5919a000c6ca893c815302a42a78d291276332c00f40a9927202a44668d290bfa24ec001893d1272365401e8535126e285412288f9106e0f4c45e40a997ae23340548003127902a619d88b3056e181406a89370c2a1e8c3a8893919be17f441b80a9048a0c5652e8812815324e4054853511f1035619d88b30c0a0c5449c8cdf0bfa233441b85c5000624f431d849301aa0d6a19dc2d719b90c562c0857318e504760a8831d0c8604a408e4309919a000c49e8b950c8a23345ca82c5058e21640cb8836860713743c5427f85ce20da092c90912c2049418488c3038e09fa092c96112120ce4092827f908e0c0c13f4125824a0e9a184c2b30c9e25d42b586050c2a1e7c13f856b068a0c240bb8a3486130c0c18a884686070b2c181896f046a14642b08c0106710c0e1a2834f0c9e119c4ba856b0c361e7c39683fd085e2c12122c339127104d63a884c6805700ac09a42418056264a10dc02b060508160158ace835b00ac2014193805628220c5c02b16b506260158c2a82df00ac37d415f80561c6a0acc02b0d0d054e0158682826f00ac33f40f780561c52056c02b0ccd018e015879c809700ac4d34049813e01241718cbb013e012404f80130f1e064459d40499002004c42740478332289a015c92301ee249c0ac815302b2144409b88f507160e241c3804b0092011c01580630626243c2fa80ad02ea23a2015c5e30bc2064c43a80f7124e00ac4858465190a1d2c4cc89b302bd05660c9887501ee249c015890b0bfa018c2328c850e9626644d981590bc2178c0afc61717f22d0a0acc02b121603dc493821b040a203a09bc02b1216110c1e140ad81ee249c015890b077a0eec12083450bea306401b855d123d00ae491802b026e05640af85fd121e203c1df83bd0312105405683051125057e015892301ee054c49341598876248a09bc421124500ae491838b07120e1c0258049008e056415781370056248c0c988751642102c2fc889306121da20acc38b0712)) (q (ReplayFast.packedGroup 6 0x1a4076818f043604720c7c0ed0b62024405f8069002608444108247034e2e2456482150736113c5e0863b0452092c14140ed812202fc03480d70092029c04880bf00d200dc232817501ae022416782b90e96011c217844301da1dc4302819101ee36820bac091017e01a401b84650026035c04487ff085e1e0441c819107de275c07b818f17790506446889700262012076c465044e2d443a588fb008e20e205fc0ed017e034c13b803d017e034c13b86450122192406b8037013e05043c58443106e0ad441b893b08da051401081750e9626cc26e835482eb27dc47c414181ae027c05f80d304ee19143248021006e0474232825101061e8c3a881410f02011c22187708283035c05f80d304ee19143248021023a027c128803701061e8c3a884650282137441e804702c3110c47f4141806e181406b808916a2006c1c4411d81ae027c0448037108a119c0a28c4b0886241c4fb872b161902fe05f80d70122029c0f681ee80f701ec49940cb869a032a048c091023a10dc463411d8122047450f81ed105a034c03281a711b60abc01b81610dfd04760488a3a81ef07ec1354091800603dc06c4037861e00dc0698091059201a408e81ed105a024c0fd8da1034e236c30282af062626d4467403781220ce408e81fb1b4207b40d382c900d2004c15788210ffe11cc2fe83130576144440a880d006e03e40a0881881f30fbc1a280f8806f01a40098821006e05d401080f100f5047604882c9061e08e4034833906621e3a03dc07b11a5024613b8289004e0884048830f02390a2613b866f04dd09de00180d884a30adc37e411d8422233201fc11d007d091e694803e82a3054401f423997b200fa089c113007d065e0cb803e8017002c01f421f85a600fa10dca83007d079e0f3876683fb07f401f4041808200fa10ac577007d077e0ef803e840f0ba401f420383ce0bba0fcc1f9007d080616f803e83f70b5c01f4191832200fa0fbc247007d07b6171803e838f079c178419b83ce0bb20a0c2970c0a0bbc4da819b1ae90086010896a825307b401f410f8452092a010c12914ba2074010843b126d00860948a5d103a110c48181fb0592008418b842f114225141f78cad02de235c0948a5d103a256c1a2810f0516220a087c259021e0abc65082cf059a071c0a0410f88ca0ff4396879f0c36043c5c680ed83ee3682010c12914ba2074221842f11da05bc0fd81290592251448c890301da005e1ac83ef08ca0d1428a83fd0e521cbc39686eb135e1c344cd879f043218dc1ba8a2500420e8c00b41fb82de04a452e881d0506110c2178ccb0bfa240c4a2895b0a220ce41f7834508ca03e61fe80f90e5105be46b812914ba2074001896d1c4617f421d8283088610bc6658511126e240c4a2895b07de05bc1a2854f01f218843948986811f023c34f41f799da00fa0edc17d030a076a0f0c05111190716034887883871e1c3c286f90ea20d7a0dbc391081d041e1ac81071a05069e172803e833b15fc01f4189903e2024001803d104505be51280f90ead059e515803e829f0f4c2ae88bc829301144424133891209c2096c14f007d04a64b7811f8006019208ac00311a503de07b803e80f7004c40c407791f2119448340538bba0ec41cf807b00a601dc085ca9d036903de07b8d33007903de0c8800881a7009c404404581a601144018115008a200c1dd80f70c8a221c6ca88830592006c52540f785063654441804510060eec43780f708760ce443d83d30216332c43c80b510fd042e02288030216045621d88788217365444188870036332c43f41078b1e34c207cc5f506b21bac4d78d83043103de210842f10f2004c40140f187de0d1408f83fc81a704b443740b586b2144c1a280b504fd032e1a2834b0435005e00b84bd0a0a085457785a103c21dd424c816e813b08dc576406f801e228a031c45302520e5a030c14d022900fe427809d007d0166300859113e9011e0a289f6807f2004432803f03f621a42fd80ca807f2194069884f10ce00fc43280f9000621a406586490876218c42c801b01e100fe433886501f201bc42887bd10be10bc42d82dd00b2011c427800313ae21a46c3843b0886218c42c885307a6145c23283ef06b200fc6ae8295067e0d0424e84fd0a9e041a02cc867109201bc432842f05ba216c07c88510f7a10ec221885910a611941f78359109e02cc1e48d87052a218c1e985171aba124c24e803f068e0d04083855300c603dc12882991a62274c595858f0c0a018432180591b41041e30d8b2f0f3208e44d7823118f6064a037cbad10ca01bc078c44310a501be432843b10b203e407888670036218c083806e81f30ce443240f190ca099c069ce1100dd032e221843b1996214c42c885f0196099c0838e1110c60b0443340cb9996217c22188530a2a10ec42c85011b2a10bc431885b0672006c1ac83ef07a6219c39d80b59512306204ec86500062974434406f83f621a2017c10101fa00e401d80e4801f003c1bb8007103e23640018013052225cc49c888503ee2afc1548a690266081c017804f013a07146068a3901e202d417784dd038601bc0e281b70196138c10085810b9a17141018522816b059c26e84e3036e0f143888270813b2364003881f05222b2c442402f800e207c46c8291110a000c4b982a9001e081c027802f00ff) (ReplayFast.packedGroup 6 0x191401e802908ae18842a78b870ef61e1c37586f90432041c25d83b4808f119c0d4804681c32414076890281bf0be412940b18fea03b43f840a986b6028203ec0df103d010647780ed11d900f61588da1058e03e4162812c807303f4080803901c900b616c80f8803f015c49c8003014200f449c83391272000c050802d0c8a07140768937003e24cc020844311f2097c28c80fb0ef9010649c8003007a0282016c01f126624e407689370006028449d802d03022974409833901fe00fe2b0825f0a321ba2016c93901da24dc00f89330ac2000c0508879038a0b2452e881308860d8447c825f029e1df407c89b30d71007e1a78813126624e40768937025224e41a7881301fe24e400b8045069e204c001801f0b1e00b449d89e3032e03e401f854f0c42115c19c8029127203b449b83d3028a0a0c2178c9509960d640ee403f8b1e00a449c80ed126e0ce41e98283085e28341ac8c94805b007c2c78939002e0114184834f102618440708338803f24e41a788130672007c49c80ed126e000c050834f102624cc1e9802d1276340c0cb863b01f2124c0978145050605442178c95065230cc1ac8ac90c421d240b581f9135e008c6d3820c805b24e40768937003e005c02283090052000c050834f102624cc3ee802d06a20a0c0288da102fe18141278349037a05f40ca402d9272005c0778044803f02a449c8017008a0c240768937000602841a788131266278c164801f007e02c40778367063230841908da1005a044c12781a1029e037407c8c6f02aa010403e8105075e0e72058c1711272005c1458044815324e400b8045061203b41a788131266000c05080a91276007c05882c90212056422188f901c2000c050893901da24dc00b8045061202a449d82f3088623e41e98643092604d4054893b08d2116c10b893901da24dc00b804505e60c2447187dd02b6368430282f905ea02ec0c988970b220bea09ac61b165e1e8c197813482b711b4185403f87a608ac6b68605007e36820acc93901da24dc094c51901fd042649c8003014202c4164834f102602a400b80450612163c07080ff888623e2058c34f102624e40768937126602a400b80451276007c17980290006028422180b111f10386499893901da24dc28c893b003e0f4c2dd8cd70efa18144d98da118f20d52058c51906720a0c21783d3192a0d646178a0c81530bcc49c8017008a00a40768937000602843228d030c7e065c2c7849301f209140a285fd085e110c2888c9511f230cc3a489af16460a0a03ac0290c0a093c62c404d99f21852008c07b08862572005c071161e0e22003c0a9057a0524002c25911de1fd4005896b00ea25c41bb804d055e07b407c88d903f6368400388a305ea095428386050aba05fc0de869b034200443cc80e30dc202c4002400b91b228e40b389710322087c07c8263014624e423980891862257400388a30fea23bc167800b03ee0a0448280ff1b42095430280e102120d143c440ff83f6077c09481fd0556153c01a80dd144a03fc354876081c314542fb8605068a11cc167814501062cb45168ae70f321e8c2ab85690dc226bc3a8815f15a2367c4ce80e102b104261b9894681ab3684302844314460fbc06a88a30886001a06ac5f90619031623e80f88123024446d40a792ba251c4828359014d017e02f80a101da07fa02fc21b00be0d6c062805f06a609c202fc32700be0d9431d85c704e1029e28a81a480bf0c9c31f805f01da236202fc05f064e086c05380130312056c0848014814f017c10d8327014e0cf40ad80d50029029e10d832701da06cc05389388367017c193821b01da15f41cd8221127206cc1518b548443265449c837f0609017e10d8109064e017c00a421b864e168c31d85710b460c9c1ae821b0222176a10dc57106c609c2108c0030142096401e800f0235081644688970516228c44e84430e0a22420ffc00311b1072e0768020814b029407c41c381420abc0e141b988ca186a0abc089013e2c3407c40d982ae03e2067c99701f102ce0508003019d028605980d9014222220bac513024d02ce45380d9001e05d40598822832b0d64289855d169618140bf8799068626bc3898c7b0409063e289855d03fd05d606c8de4826704b407c411f858629da08ec5330445042e24a8c6a81f3210c57b883d01da21044168003108e29743ff80f90216099c21d8e11106e211400d811c821720b4001884714ba1ffc21d8af7107a20b407c8003108e29743ff8837021604762218830821703b442083d300362114322842f016a20e207cc82d0006211c52e83390ffd03de5958d450822043410740ed837236542d880ed008a047c06c40ed9b2a096405940d787de02fe158824f017d031e0288898817f00a4302846513a5029e33e8133073502464108013127501a6406801311f101261c5875f0e1e1d5c375834506b20fbc10c833906ea12e418840378216072a00bc091017e01a400b80d70092009c0534017812202fc034801301ae01240768017103a02fc4d04017817e10bc221821b0bfa00840ca89ff01f205d416789a3012202fc0348037018e1d4c3c187770bea005a063c091017e01a401b846501ae02240c880f71b4218146528b510f3e031c4a040f9817e000c2fe8511012201a401b884512ea2524483895f08ce03e2076c091017e))) (q (q (ReplayFast.packedGroup 6 0x4200ec01d10fe234c14888190396007c0878145008e257c23688ff05162274028840b13ee03343a4874b00b626cc28b806d023e22e200fc115003a096c40c895d0886007c00e895d0396079c023895f01da2e34030825b10320144205810f10fe0b4447f80cd07a6016c28b8b8716621dec302806d1171033e302804c80db044c142819f070d018644e801d10fe0a2c469401f803a21fc46982911032257421d88d3003a257443f81cb05222064001810f008e257c3f4801f066622e40308160808f043c02388d30006007443f8291103200a44ae80ed020e256c11a8043085e10ec13385110a6a250400f88ff07de0f4c1ac806d1aba124c0bf858f0b822b943bd4047819e234c00e887f052220644ae810f008e10ec499404781da256c469801d10fe0a4440c8443085e23fc0238940821f007443f88d30522206419c895c819f0694469800312ba01ee08380ce803b00744694033813e09b200ec07b021e01ec44e811712ba03b44ad8235000600741658339006610ec083801f088623fc1c682f305ea08746d04033828a03b44ad895f08da00cc3d18751026d01ee4ae811d128210bc4ae842100f504764ae80ed12b6007408e86f70ea204b419c81450876007c233813793ee0582096c40b06090476205830512ba045c076895b046a00741658339028a1a2419b411982de04a4105410f839e206200ec10f003a09ba08bc01712b9043e04f80a500f5033e3118625076e0854067410b82120672079c12502fd00ee1e6803a81d70904072860f057d034e010895d0a322412061c12502dd0306157829a816b05440b74097868a345a041c083103d00ee2b6846b00760d0c1d640018002236204ac42d03e9024e2c78595022605ba045c113004e03cc152406580c60a9a02dc0ed050606c417d8191023a0a82013c11301410006000808f087610841828001011e10ec041880880330fbc1fe4001804e10bc00c800107d9009e00c8173118e015c469800110de0194467828d1012009c16088da804f05cc463800110de006402b88d3051a20241fc802700c900660b988c700ae234c000886f07f2019444680191012078416088db004f03ac19c828307a602d200cc05711a605cc4638345000221bc03280970032233c5858a9b0e5e099c4cd804302ca236a00cc00110de025c0b988c700ae234c1fc8065004e2eec179801901d60a0c2ca81c506260f4c02d8d1f0a9e06943114019868a236c2ae85ff00323072013c173118e015c469800110de0fe403283130036236c07582830116105c1438173118e015c46980650626006c46d8113004e22a2045c3f9000221bc075806501da05c40bf810f022605441928393073222a43108623020a04f40d2402780ae234c000886f07f2019407680eb00860c4c1418c37027a009c52a841b025a05b43108623041606941c98104804f105c64c810e80470fbc10784128003307451d80230856233c1f78307055e034c013801700ca1f3404988db0aca11940dc80010f321e7c3d087a302861bac39687510c0a2d0c04583fd012a045c061810b092a03045754117919e0fbc2b281b90f3e1cb45a1808908ca0ff41a581788187062c0ea85910d09024e061802707f203b45ee81970126124c0bf810f07260e642a181050c41024e0698093004e04fc23383ef197d030e069802700ca165406182af022e233c24d811911b6065c1818467027e182c2628a1319b1045e21580228187045c013802300ca286c21583a8804f0aec011c1470186008c5b78cca80470fe40118026821f05fc0878170804f009c1d040238186051c03288c70a2e034c00b88c50f9a14b4665819906262f7413583d311b60abc2b28465000206e459781430f3e1e8c115822f046e1814385872d0ea2073466b89f70046164409c837d06f604dc0d683fb0a062d1412b86be8187051c06988c7002e01944698561068a289406187610ebe233c368867103760c4c1b68405161a006c2f5845711b62a643ea41bb81a6024c04480650626006c46d8c6904d9030e2b08a250ebe1c3c1a2851706b22a6c0e180c306f1051e06988c7002e019407681c511a614b466581991586286c04482af03760f4c0c8861f18d213f4233824d067e051a0ddc01700ca0b8446d8565037626da0e2c0650ac228943ab875b135e1dfc52289e1184906ee0138799135e01946658b6f0b2a17bc15d88c70376145c4e341c38ac205720d9c23b050903d607a81c6835303d4101410581ea0e9207cc10501f1069610380f882ab055407c419785ce03e204fc09f01f1065624580f8832318a41d340a18c8602820bfc63b014105c631f80a082df18f4050416b8c8202820b3c35d0141057e16480a082b712c40504159863602820a9c31d0141054618f80a0826b0c84050412d895e0282094c5a30141049611f80a0823b18e4050411386320282084c6470141041e32280a0820308d40e140498a2a012207fc18103b503ee289838280b3154c02c40018026000206fc2b501bd03be124811c816f09a409240b3816e02ca041c1cf0105001600b800481d303b40b7408f803e2332041c1d911b101d61308b6c80c300f404187a30ea21e7c396879900ea1b842328605049e0f4c4fb84c100c21ce409d832d053e0a7422580e90d421a740a9874303ae129c0478b5080db0f4c148806d0142) (ReplayFast.packedGroup 6 0x4ac00b80db143206d404483ef02c60ffc394873301721aa4017401f95ae00da00dc269024a030c0bf8995025e044402780cf076206bc03a839e802f00c42998acb0391002e0a482110292006c0028011002a001c005801f01ea05240c082cb01360174145806f002e110c18b8890802f01bc2d88181031e04f445280171b41007e0e5805e80170524005801b812e023a005c1270292026c0c0801f00de072c083844300ba04f407d8891012622b2003c0070016065c14d400b8002052414881890292000400580ed0035002e0a48001012e002a00dc28b00dd002e0008005004208d400a80110ac205240c0803d000e023c382804700de041c2218043085e22441c08c030ec2163c04986bd02de05fc05a8da103e604d40318329009e04f401a8155011203e2003c0070396003c0418011002a001400381cb12e2002c21c800500020b340e5806f0022005402080b112f22c840168da105ea0954302856b16961e64370829d0f3e1d6c070801b03d21524093401b80de25e4590802d1b420b3417a82550c0a15ac5a587990dc20a740e981d503a21e7c3ad87a50d7a1be40d080dd0f46027c19b8131029a04ec056801b030607ac33180e7032611a41e683430d01006e2a481f3006a03e40ca80c5030d002e00081cb008202c44b8806f12f2023c2328aab0f3e002c0168da1003600a4070401b859a119455587990dc2095430282f5053a074c2b581a10f3e1cb41a28b09042628b4040818303d2198409d8ae68017072c039806e800f000400280150022158411a800b000e01bc012801b014a10dc060826d005a36840138821114a241c28c825f0d321dec21082f3135e25240d982fa804f08d42b08b4b0c0a1e943d086f90e3a097c4068891029609bc19b817705e606f417d401b811e0504048801b00d210ac18240258016001c0378001002a0014008809f088610ec563808f04da00b46d08025120e01ac137402580361814448826f0e020c5a003c00b00020014008801504e600940038083014a10dc136802d1b42009c1478820804f09cc2b08b4b0f42073c38e825f1019001e0058025000a00442b08001002a2c840168da1087625c400387a10e3a097c21c8904804b00040088015011e004c0128821103e006c04240258022023c0058001000a158400a809f004a00b46d0802712e2001c00d879f120a00a606a8388804f2b1c00884431a1e095417a8273046a1584336890700ee1f4c46f81b90c0a2b9c3cc87a3037a053437086eb0ea20a74217838903a20754149876f07de0d2c07b40258066002e0008005002a00440a482910302002c0378025087600fc21b880c804b00140a4800b002206040008029011e0844012819b008a0144089828705f602ac1c080fb0eae163c3758169004d01160028211040a0052012c015000a0524005806f0002023c10880110e0a00946d0820500a20fbc05f8070804b001410880150b62005c1028210802f02cc089805b05f5002e1458000800b009400080050042042c30880e900bd00160008025002a0044002807b00de005c0228291031201bc00b8045007a00a40a285b1088610ec021842f011e031c233809b07ee002c1f787d31122237c39487330e5a019436886a90e9a368413280fd12fa093c05c818502fa039203dc005004a01ec03740058002009400281a7003d00160008005042207bc0a440058002001400f407b834a01ea032c2010226016e032808a8093043424e8aea804b000401282910292005c015c28f00dd0096012882112e210ec04780251042016c4b8804500020a2c4528051039623c400a8011062e01c4014834507a60d64024827f020605f422c84630e0e26bc01540718886241a012c001004a01c2043c46d059e186a038c1cb00b6017e4bc806e804b00440ba800100b60524008801500e20a2c0378437012e046c406805f1b42053c012405f87a61ed4405803d005215741278605169602ec66b8d6d0f321e843d1858f04620cac19a86e10e3a1d440d0829d00be14fc40a82d5037a013404380fe812f0a2c21d806e80e3016c0a4803d0aba023c00d81b90f3e1cb404b8071051601bc042806f00a20da40634097811e006c02d814902663684145806f010a025c06b8050812f01bc00d844311210216006806880c3041c084896a80bf0f4c61980850b7614fc595404384ce010a02dc017000a207a023c001003f0a2c0a44015802a007c187806e803f007c00a8273061e020a00fc33d002b0004047801303120dcc000808f002606241b780150002023c00981890672003c451805f0042025c4a380110ac2016c48240158002023c0098189011e025c1b980cd002a0ce44b840158022018401081cb008e228c1dc8149002a11cc00f836f01c1007e4a3801f021e144428a8167015204941048111119500564a383ef002215ac06c809f06de2414078810f08ae00541e580a701e5043e00f851501e503c62fc849302ce0dac088810f1b42095430280cf06b206da067c12504d21772030c001002201840a48339128e228c067847301e20dbc48240cf8bf20fbc19c82cd002215ac04f810f1b420954067410f805a1e4204bc001011e004c0c48097019b0ce40074097800a0524030c3390771016e093815d04fa07c2023c15f16b9007e1f7856b012d00760a9804e802304544ae801d086e)) (q (ReplayFast.packedGroup 5 0x9d417f8018802716c406989051a0225c2007c1cb001e020c0e589710ad6021c3cf875b00de038405880410042004c04780a304de05dc45e84ed06e213ca009c56b010e1e8c3a8879f0eb61e9435487990dc211b40a28345144a007c4e08a3504d204946d0849302ee02840a9815900a9003600b800d011e10dc015400d8026003440f40179446001400b8235002a00442b08009000e0b2c0a2844300de23bc3fa8971010e1e643d2879f0f4226bc37c875b0e3a0cdc13a827b05fe049c00cc5610a26383c2758b4902f6032c301804c802f288c00a8011000a00240e589710ad6001c043879f0e5a11b40058017024e00842998031004a174c0138a19067e006200bc005000e00540a280410162072c037800912e20044236856b010e1e6437087a50d52007c6d080310042005c09280c3016e03bc00e4017801600140038015028a010405881cb00de00244b8801108da15ac04387990dc21e94354801f1b4200c401085330df2006c00780250486044400b802904ba10b415680bd0242036a012c1cb004a008200fc2cb0c0a2b9c12a82f5053a2b4406f822d0466074c07180990629006e4b8846d001e01bc1658145011228e4033818d153a03740e4822b03560974573833714f23682004c00b000e001400a80110036007c2b08235005a00cc047802b020e10840048a5f1422073c406810104bd00ce1fc8069005f1464600402d803600b4015c02b103d00b60838d2e803f072c015807c8037002c0038005059600540a28011003608d4016801f011e028c21d870300de24146d082f50675007e0168005003608d400885610016001c00a802f020e0a0c06485131b4230043e988df003e22440f181e4805f16c40698c01120900b6002801b002a002c0038a230022110c03788ef0fea2afc16d8da1024e007e11a814505960bd419b86f50e3a1bc43ac86a50dde26bc370825508ce15847058513034613ac0bd8183015e02741a5859100960234075401b8016072c00d808f0146318200dc01f01c20054005802100c2072c0078abf05b6006c6d080b10082001c00282cb028a0044017802d04de063408c402d80c2072c010802d022206fc014402f88ce022451c815702c61ccc39786a9133600ec5128559007100b600a800f157e0b6c00d802d04de07040298129047900b600780290646089403f40298256048c06d401f944600842998031002a002c03081cb001e2afc16d801b1b4202c4020800707f2007c012811106ae009c1f085cb0ba205ac310815b0209009e04a8384804b2b2c03c401f800e00542338533006201bc2fb8255001e002c00282cb028a007c121811101a2) (ReplayFast.packedGroup 3 0x15c002800300010016000800b000e00141658015028a0044004800d001e158411a8013002e006404387a50f421be438e833704be0bcc4068dff039d006611a85610066023c1658821120e146412f86990ef60bcc0e7829b05f610840d4806d1291005e00b843b011d005e11a8561059605142338017062e10bc0178907071222443b78087117a1e643d287a307b21bac37c8751066e012413c82fd0045005e23382350ac20b2c0a285131802241c3e988df010e016459787990f4a1e7c3d087a307b20f444d786f90eb61c743a88337015e165c00b88910766014200bc2350bee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h58 h60 h64 h66 h73 h84 h96 h108 h113
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3941,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1125,(R (R Z2141 u44 44) u58 58),(R u57 Z3110 57)⟩,⟨⟨(R u1 Z392 1),Z4029,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1384,Z2367,Z3385⟩,⟨⟨Z678,Z4109,Z678,Z678⟩,Z1560,Z2600,Z3644⟩,⟨Z882,(R u108 Z1859 108),Z2795,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3958,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1167 71),(R u108 Z2252 108),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z479,Z4046,Z479,Z479⟩,Z1475,Z2394,Z3446⟩,⟨⟨(R u71 Z733 71),Z4125,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1598,(R u84 Z2680 84),Z3689⟩,⟨Z930,(R u37 Z1907 37),Z2830,Z3877⟩⟩,⟨⟨⟨Z287,Z3976,Z287,Z287⟩,(R u84 Z1209 84),(R u108 Z2268 108),(R Z3262 u123 123)⟩,⟨⟨Z547,Z4063,Z547,Z547⟩,Z1509,(R (R Z2456 u44 44) u64 64),Z3545⟩,⟨⟨Z772,Z4141,Z772,Z772⟩,Z1723,(R Z2722 u49 49),Z3746⟩,⟨(R u84 Z1012 84),(R u37 (R u7 Z1974 7) 37),(R Z2884 u64 64),Z3903⟩⟩,⟨⟨⟨Z334,Z4012,Z334,Z334⟩,(R u28 Z1300 28),Z2336,Z3321⟩,⟨⟨Z602,Z4082,Z602,Z602⟩,Z1536,(R u121 (R u113 Z2529 113) 121),Z3589⟩,⟨⟨(R Z810 u96 96),Z4157,(R Z810 u96 96),(R Z810 u96 96)⟩,(R Z1813 u97 97),Z2766,Z3783⟩,⟨Z1060,Z2049,(R u57 Z2919 57),Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z3945 u96 96),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u7 Z1135 7),(R u108 Z2156 108),(R u57 Z3117 57)⟩,⟨⟨Z440,Z4033,Z440,Z440⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2372,Z3422⟩,⟨⟨Z704,Z4113,Z704,Z704⟩,Z1568,(R Z2618 u49 49),Z3653⟩,⟨(R Z887 u20 20),(R u37 Z1879 37),Z2800,Z3833⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3963,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u71 Z1175 71),(R u108 Z2256 108),Z3211⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z4050 u96 96),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R Z1497 u125 125),Z2411,Z3458⟩,⟨⟨(R u71 Z746 71),Z4129,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1609,Z2684,Z3707⟩,⟨(R u84 Z945 84),(R u37 Z1913 37),Z2850,Z3881⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3999,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1227 84),(R u37 Z2278 37),Z3295⟩,⟨⟨(R u28 Z558 28),(R Z4068 u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,Z1513,(R (R Z2460 u44 44) u64 64),Z3563⟩,⟨⟨Z776,Z4145,Z776,Z776⟩,Z1728,(R u113 (R u101 Z2738 101) 113),Z3758⟩,⟨(R (R u84 Z1020 84) u92 92),(R u101 (R u71 Z2000 71) 101),Z2894,Z3907⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4016,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1335 u89 89) u92 92),Z2343,Z3327⟩,⟨⟨(R Z621 u5 5),Z4091,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1546,Z2560,Z3606⟩,⟨⟨(R u1 Z823 1),Z4161,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1819,Z2770,Z3789⟩,⟨Z1077,Z2058,(R u57 Z2925 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3950,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1143 7),(R Z2193 u44 44),Z3158⟩,⟨⟨Z452,Z4038,Z452,Z452⟩,(R u28 Z1406 28),Z2377,Z3430⟩,⟨⟨(R u7 Z714 7),Z4117,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1574,Z2647,Z3661⟩,⟨Z895,(R u101 Z1891 101),Z2807,Z3854⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3968,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1191,(R u108 Z2260 108),(R Z3233 u64 64)⟩,⟨⟨Z515,Z4055,Z515,Z515⟩,Z1501,Z2424,Z3495⟩,⟨⟨Z758,Z4133,Z758,Z758⟩,(R u28 Z1617 28),(R u84 Z2691 84),Z3713⟩,⟨(R u84 Z952 84),(R u101 Z1934 101),Z2859,Z3885⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4003,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1244 57),(R u101 Z2311 101),Z3302⟩,⟨⟨Z574,(R Z4072 u96 96),Z574,Z574⟩,Z1518,(R u108 Z2466 108),Z3570⟩,⟨⟨Z780,Z4149,Z780,Z780⟩,Z1737,Z2754,Z3762⟩,⟨Z1025,Z2025,Z2901,Z3913⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4020,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1339 u89 89) u122 122),Z2347,Z3337⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4099,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R Z1552 u96 96),(R (R Z2565 u49 49) u58 58),Z3615⟩,⟨⟨(R u65 Z849 65),(R Z4165 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1830,Z2781,Z3801⟩,⟨Z1098,(R u57 Z2070 57),(R u57 Z3011 57),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3954,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1151,(R u108 Z2205 108),(R Z3183 u58 58)⟩,⟨⟨Z458,Z4042,Z458,Z458⟩,Z1461,Z2386,Z3437⟩,⟨⟨(R u7 Z722 7),Z4121,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1592,Z2659,Z3668⟩,⟨(R u84 Z905 84),(R u101 Z1901 101),Z2815,Z3873⟩⟩,⟨⟨⟨Z264,Z3972,Z264,Z264⟩,Z1202,(R u108 Z2264 108),Z3246⟩,⟨⟨Z538,Z4059,Z538,Z538⟩,Z1505,Z2437,Z3524⟩,⟨⟨Z765,(R Z4137 u60 60),Z765,Z765⟩,(R u37 (R u1 Z1666 1) 37),Z2700,Z3719⟩,⟨(R u84 Z999 84),(R u101 Z1941 101),Z2878,Z3897⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4008,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1288,Z2330,(R Z3314 u96 96)⟩,⟨⟨(R u108 Z587 108),(R (R Z4076 u60 60) u96 96),(R u108 Z587 108),(R u108 Z587 108)⟩,Z1532,(R u121 (R u113 Z2516 113) 121),Z3582⟩,⟨⟨Z799,Z4153,Z799,Z799⟩,Z1773,Z2760,Z3776⟩,⟨Z1041,Z2031,Z2908,Z3919⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4025,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1347 28),Z2359,Z3372⟩,⟨⟨Z664,Z4105,Z664,Z664⟩,Z1556,(R u113 Z2577 113),Z3619⟩,⟨Z869,(R Z1842 u44 44),Z2790,Z3824⟩,⟨Z1120,Z2117,(R u57 Z3015 57),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3942,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1127,(R Z2142 u58 58),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z398 1),Z4030,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1388 u89 89) u92 92),Z2369,Z3386⟩,⟨⟨Z683,Z4110,Z683,Z683⟩,Z1562,Z2611,Z3645⟩,⟨Z883,(R u108 Z1862 108),Z2796,Z3830⟩⟩,⟨⟨⟨Z141,Z3959,Z141,Z141⟩,(R u71 Z1171 71),(R u108 Z2253 108),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z482,(R Z4047 u60 60),Z482,Z482⟩,Z1476,Z2401,Z3449⟩,⟨⟨(R u71 Z739 71),(R Z4126 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1600 u96 96),Z2681,Z3690⟩,⟨Z935,(R u37 Z1908 37),Z2834,Z3878⟩⟩,⟨⟨⟨Z293,(R Z3977 u60 60),Z293,Z293⟩,(R u84 Z1215 84),(R u108 Z2269 108),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z548,Z4064,Z548,Z548⟩,Z1510,(R Z2457 u44 44),Z3546⟩,⟨⟨Z773,Z4142,Z773,Z773⟩,Z1724,(R u101 Z2729 101),Z3752⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 (R u71 Z1988 71) 101),(R Z2885 u64 64),Z3904⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4013,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u28 Z1302 28),Z2340,Z3322⟩,⟨⟨Z605,Z4085,Z605,Z605⟩,Z1543,(R u121 (R u113 Z2532 113) 121),Z3591⟩,⟨⟨Z811,Z4158,Z811,Z811⟩,(R Z1814 u97 97),Z2767,Z3784⟩,⟨Z1067,Z2051,(R u57 Z2921 57),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3946,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1137 7),Z2170,(R u57 Z3118 57)⟩,⟨⟨Z444,Z4034,Z444,Z444⟩,(R u28 Z1395 28),Z2373,Z3424⟩,⟨⟨Z705,Z4114,Z705,Z705⟩,Z1569,Z2619,Z3654⟩,⟨(R u84 Z891 84),(R u37 Z1880 37),Z2802,Z3835⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3964,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1182,(R u108 Z2257 108),Z3225⟩,⟨⟨Z493,Z4051,Z493,Z493⟩,(R (R Z1498 u89 89) u125 125),Z2414,Z3467⟩,⟨⟨(R u71 Z748 71),Z4130,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u28 Z1611 28),(R u84 Z2686 84),Z3708⟩,⟨(R u84 Z947 84),(R u37 Z1914 37),Z2855,Z3882⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4000,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1232 u96 96),(R u37 Z2291 37),Z3296⟩,⟨⟨(R u28 Z560 28),(R Z4069 u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,Z1514,(R (R Z2461 u44 44) u64 64),Z3566⟩,⟨⟨Z777,Z4146,Z777,Z777⟩,Z1729,(R u101 Z2742 101),Z3759⟩,⟨(R (R u84 Z1021 84) u92 92),Z2011,Z2895,Z3908⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4017,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2344,Z3328⟩,⟨⟨(R Z625 u5 5),Z4093,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1547 u96 96),(R (R Z2562 u49 49) u58 58),Z3610⟩,⟨⟨(R u65 Z840 65),(R Z4162 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1821,Z2771,Z3791⟩,⟨Z1082,Z2059,(R u57 Z2928 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3951,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1145 7),(R Z2194 u44 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z453,Z4039,Z453,Z453⟩,(R (R u28 (R Z1416 u20 20) 28) u60 60),Z2382,Z3433⟩,⟨⟨(R u7 Z716 7),Z4118,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1579,Z2648,Z3663⟩,⟨Z899,(R u101 Z1892 101),Z2808,Z3861⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3969,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1196,(R u108 Z2261 108),(R Z3234 u64 64)⟩,⟨⟨Z519,Z4056,Z519,Z519⟩,Z1502,Z2430,Z3496⟩,⟨⟨Z759,Z4134,Z759,Z759⟩,(R u28 Z1618 28),(R u84 Z2692 84),Z3715⟩,⟨Z958,(R u101 Z1936 101),Z2862,Z3886⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4005,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1245 57),(R u101 Z2317 101),Z3304⟩,⟨⟨(R u108 Z576 108),(R Z4073 u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,Z1519,(R u108 Z2472 108),Z3574⟩,⟨⟨Z788,(R Z4150 u60 60),Z788,Z788⟩,(R (R Z1760 u66 66) u97 97),Z2755,Z3763⟩,⟨Z1028,Z2028,Z2905,Z3915⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4022,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1341,Z2348,Z3339⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4101,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1553,(R (R Z2566 u49 49) u58 58),Z3616⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4166 u60 60),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z1831,Z2783,Z3806⟩,⟨Z1102,(R u57 Z2074 57),(R u57 Z3012 57),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3955,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1161 71),(R (R Z2222 u105 105) u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,Z1463,Z2388,Z3439⟩,⟨⟨(R u7 Z723 7),Z4122,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1594,(R (R Z2672 u20 20) u60 60),Z3670⟩,⟨Z908,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2817,Z3874⟩⟩,⟨⟨⟨Z267,Z3973,Z267,Z267⟩,(R Z1205 u20 20),(R u108 Z2265 108),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z541 u73 73),Z4060,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1506,Z2439,Z3531⟩,⟨⟨Z768,Z4138,Z768,Z768⟩,(R u37 (R u1 Z1672 1) 37),(R u37 Z2703 37),Z3721⟩,⟨(R u84 Z1000 84),(R u37 (R u7 Z1962 7) 37),(R Z2880 u64 64),Z3898⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4009,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u28 Z1289 28),Z2332,(R Z3315 u96 96)⟩,⟨⟨(R Z593 u92 92),(R Z4077 u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1533,(R u121 (R u113 Z2519 113) 121),Z3583⟩,⟨⟨Z802,Z4154,Z802,Z802⟩,Z1787,Z2762,Z3778⟩,⟨(R Z1046 u5 5),Z2033,Z2909,Z3920⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4026,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u28 Z1348 28),Z2361,Z3380⟩,⟨⟨Z668,Z4106,Z668,Z668⟩,Z1557,Z2580,Z3620⟩,⟨Z871,(R Z1843 u44 44),Z2792,Z3826⟩,⟨Z1122,Z2126,(R u108 Z3095 108),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3943,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1128,(R (R Z2143 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z404 1),(R Z4031 u60 60),(R u1 Z404 1),(R u1 Z404 1)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2370,Z3388⟩,⟨⟨Z700,(R Z4111 u60 60),Z700,Z700⟩,Z1563,(R Z2615 u49 49),Z3651⟩,⟨Z884,Z1867,Z2797,Z3831⟩⟩,⟨⟨⟨Z156,Z3961,Z156,Z156⟩,(R u71 Z1172 71),(R u108 Z2254 108),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z485,Z4048,Z485,Z485⟩,(R (R Z1495 u89 89) u125 125),Z2406,Z3452⟩,⟨⟨(R u71 Z742 71),(R Z4127 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1603 u96 96),(R u84 Z2682 84),Z3692⟩,⟨(R Z938 u20 20),(R u37 Z1909 37),Z2837,Z3879⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3978,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1220 84),(R u108 Z2270 108),Z3291⟩,⟨⟨(R u28 Z549 28),(R Z4065 u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,Z1511,(R (R Z2458 u44 44) u64 64),Z3550⟩,⟨⟨Z774,Z4143,Z774,Z774⟩,Z1726,(R u113 (R u101 Z2732 101) 113),Z3754⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 (R u71 Z1997 71) 101),Z2886,Z3905⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4014 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1313 u58 58),Z2341,Z3324⟩,⟨⟨Z609,Z4087,Z609,Z609⟩,Z1544,(R u113 (R Z2537 u97 97) 113),Z3594⟩,⟨⟨(R u1 Z814 1),(R Z4159 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1817 u97 97),Z2768,Z3786⟩,⟨(R Z1072 u69 69),Z2056,(R u57 Z2922 57),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3948,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1139 7),Z2187,(R u57 Z3123 57)⟩,⟨⟨Z447,(R Z4035 u96 96),Z447,Z447⟩,(R u28 Z1397 28),Z2374,Z3425⟩,⟨⟨(R u7 Z710 7),Z4115,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1571,(R Z2620 u49 49),Z3656⟩,⟨(R u84 Z892 84),(R u37 (R Z1888 u5 5) 37),Z2804,Z3837⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z3965 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1184,(R u108 Z2258 108),Z3231⟩,⟨⟨Z503,Z4053,Z503,Z503⟩,(R (R Z1499 u89 89) u125 125),Z2418,Z3469⟩,⟨⟨(R u71 Z749 71),Z4131,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u28 Z1612 28),(R u84 Z2688 84),Z3710⟩,⟨(R u84 Z948 84),Z1931,Z2856,Z3883⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4001,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1239 57),(R u37 Z2294 37),Z3298⟩,⟨⟨(R u28 Z563 28),(R Z4070 u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,Z1515,(R u108 Z2462 108),Z3568⟩,⟨⟨Z778,Z4147,Z778,Z778⟩,Z1732,(R u113 (R u101 Z2745 101) 113),Z3760⟩,⟨(R (R u84 Z1022 84) u92 92),Z2022,Z2896,(R Z3909 u96 96)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4018,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2345,Z3331⟩,⟨⟨Z628,Z4095,Z628,Z628⟩,(R Z1548 u96 96),(R (R Z2563 u49 49) u58 58),Z3613⟩,⟨⟨(R u65 Z843 65),Z4163,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1822,Z2772,Z3792⟩,⟨Z1083,Z2061,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3952,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1148 7),(R Z2195 u44 44),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z455,Z4040,Z455,Z455⟩,(R (R u28 (R Z1418 u20 20) 28) u60 60),Z2383,Z3434⟩,⟨⟨(R u7 Z719 7),Z4119,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1590,Z2650,Z3665⟩,⟨(R u84 Z901 84),(R u101 Z1895 101),Z2811,Z3866⟩⟩,⟨⟨⟨Z247,Z3970,Z247,Z247⟩,Z1197,(R u108 Z2262 108),(R Z3235 u64 64)⟩,⟨⟨Z525,Z4057,Z525,Z525⟩,Z1503,Z2433,Z3501⟩,⟨⟨Z761,Z4135,Z761,Z761⟩,(R u28 Z1623 28),(R u84 Z2693 84),Z3716⟩,⟨Z969,(R u101 Z1937 101),Z2863,Z3895⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4006,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1248 57),(R (R Z2325 u105 105) u125 125),Z3307⟩,⟨⟨(R u108 Z579 108),(R Z4074 u96 96),(R u108 Z579 108),(R u108 Z579 108)⟩,Z1520,(R u108 Z2473 108),Z3578⟩,⟨⟨Z795,Z4151,Z795,Z795⟩,(R (R Z1762 u66 66) u97 97),Z2757,Z3764⟩,⟨Z1032,Z2029,Z2906,Z3916⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4023,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1342 28),Z2353,Z3351⟩,⟨⟨Z652,Z4103,Z652,Z652⟩,Z1554,(R Z2567 u58 58),Z3617⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4167,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R Z1839 u44 44),Z2784,Z3820⟩,⟨Z1104,(R u57 Z2076 57),(R u57 Z3013 57),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3956,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1163 71),(R u108 Z2250 108),Z3198⟩,⟨⟨Z460,Z4044,Z460,Z460⟩,Z1469,Z2389,Z3443⟩,⟨⟨(R u7 Z725 7),Z4123,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1595,Z2675,Z3675⟩,⟨(R Z915 u66 66),Z1905,Z2824,Z3875⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3974,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1207 u20 20),(R u108 Z2266 108),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z545 u73 73),Z4061,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1507,Z2444,Z3534⟩,⟨⟨Z770,Z4139,Z770,Z770⟩,(R u37 (R u1 Z1677 1) 37),(R u37 Z2710 37),Z3722⟩,⟨(R u84 Z1002 84),(R u37 (R u7 Z1971 7) 37),(R Z2881 u64 64),Z3901⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4010,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u28 Z1291 28),Z2333,Z3318⟩,⟨⟨Z599,(R Z4078 u96 96),Z599,Z599⟩,Z1534,(R u121 (R u113 Z2523 113) 121),Z3585⟩,⟨⟨(R Z807 u96 96),(R Z4155 u60 60),(R Z807 u96 96),(R Z807 u96 96)⟩,Z1788,Z2764,Z3780⟩,⟨Z1051,Z2034,Z2910,Z3921⟩⟩,⟨⟨⟨Z386,Z4027,Z386,Z386⟩,(R u28 Z1349 28),Z2362,Z3382⟩,⟨⟨Z675,Z4107,Z675,Z675⟩,Z1558,(R Z2593 u122 122),Z3632⟩,⟨Z873,(R Z1844 u44 44),Z2793,Z3827⟩,⟨Z1123,(R (R Z2138 u44 44) u58 58),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1132 7),(R u108 Z2154 108),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z405 1),Z4032,(R u1 Z405 1),(R u1 Z405 1)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2371,Z3390⟩,⟨⟨Z701,Z4112,Z701,Z701⟩,Z1566,(R Z2616 u49 49),Z3652⟩,⟨(R Z885 u20 20),(R u37 Z1873 37),Z2799,Z3832⟩⟩,⟨⟨⟨Z159,Z3962,Z159,Z159⟩,(R u71 Z1174 71),(R u108 Z2255 108),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4049,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R Z1496 u89 89) u125 125),Z2408,Z3454⟩,⟨⟨(R u71 Z745 71),Z4128,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u28 Z1607 28),(R u84 Z2683 84),Z3696⟩,⟨(R Z940 u20 20),(R u37 Z1910 37),Z2839,Z3880⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3979,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1221 84),(R u108 Z2271 108),Z3292⟩,⟨⟨(R u28 Z552 28),(R Z4067 u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,Z1512,(R Z2459 u64 64),Z3551⟩,⟨⟨Z775,(R Z4144 u60 60),Z775,Z775⟩,Z1727,(R u101 Z2736 101),Z3756⟩,⟨(R u84 Z1019 84),(R u101 (R u71 Z1999 71) 101),Z2888,Z3906⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4015,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1331,Z2342,Z3325⟩,⟨⟨Z618,Z4089,Z618,Z618⟩,Z1545,Z2541,Z3596⟩,⟨⟨(R u1 Z817 1),Z4160,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1818,Z2769,Z3787⟩,⟨Z1076,Z2057,(R u57 Z2924 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3949,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1141 7),(R Z2191 u44 44),(R u57 Z3124 57)⟩,⟨⟨Z450,Z4036,Z450,Z450⟩,(R u28 Z1400 28),Z2375,Z3427⟩,⟨⟨(R u7 Z713 7),Z4116,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1572,(R Z2645 u123 123),Z3658⟩,⟨(R u84 Z894 84),(R u101 Z1889 101),Z2806,Z3840⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3966,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1186,(R u108 Z2259 108),(R Z3232 u64 64)⟩,⟨⟨Z514,Z4054,Z514,Z514⟩,Z1500,Z2420,Z3470⟩,⟨⟨(R u71 Z751 71),Z4132,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1614,(R u84 Z2689 84),Z3712⟩,⟨(R u84 Z950 84),(R u101 Z1933 101),Z2858,Z3884⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4002 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1242 57),(R u101 Z2304 101),Z3301⟩,⟨⟨(R Z568 u44 44),(R Z4071 u96 96),(R Z568 u44 44),(R Z568 u44 44)⟩,Z1516,Z2463,Z3569⟩,⟨⟨Z779,Z4148,Z779,Z779⟩,Z1735,Z2753,Z3761⟩,⟨Z1023,Z2023,Z2900,(R Z3910 u96 96)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z4019 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2346,Z3333⟩,⟨⟨Z635,(R Z4097 u60 60),Z635,Z635⟩,(R Z1550 u96 96),(R Z2564 u49 49),Z3614⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4164,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z1825,Z2773,Z3795⟩,⟨Z1088,(R u57 Z2067 57),(R u57 Z3010 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3953,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1149 7),(R u108 Z2203 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z456,Z4041,Z456,Z456⟩,Z1447,Z2385,Z3436⟩,⟨⟨(R u7 Z720 7),Z4120,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1591,Z2653,Z3666⟩,⟨(R u84 Z903 84),(R u101 Z1896 101),Z2813,Z3868⟩⟩,⟨⟨⟨Z261,Z3971,Z261,Z261⟩,Z1198,(R u108 Z2263 108),(R Z3236 u64 64)⟩,⟨⟨Z529,Z4058,Z529,Z529⟩,Z1504,Z2435,Z3503⟩,⟨⟨Z764,Z4136,Z764,Z764⟩,(R Z1630 u64 64),Z2694,Z3718⟩,⟨(R u84 Z997 84),(R u101 Z1939 101),Z2869,Z3896⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4007,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1253 57),Z2329,(R Z3313 u96 96)⟩,⟨⟨(R u108 Z581 108),(R Z4075 u96 96),(R u108 Z581 108),(R u108 Z581 108)⟩,Z1531,Z2485,Z3579⟩,⟨⟨Z797,Z4152,Z797,Z797⟩,(R (R Z1763 u66 66) u97 97),Z2758,Z3775⟩,⟨Z1034,Z2030,Z2907,Z3918⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4024,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1344 28),Z2358,Z3359⟩,⟨⟨Z659,Z4104,Z659,Z659⟩,Z1555,(R u113 Z2573 113),Z3618⟩,⟨Z864,(R Z1840 u44 44),Z2788,Z3823⟩,⟨Z1117,(R u57 Z2080 57),(R u57 Z3014 57),(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3957 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1165 71),(R u108 Z2251 108),Z3199⟩,⟨⟨Z478,Z4045,Z478,Z478⟩,Z1470,Z2392,Z3445⟩,⟨⟨Z728,Z4124,Z728,Z728⟩,Z1597,Z2678,Z3677⟩,⟨Z917,(R u37 Z1906 37),Z2829,Z3876⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3975,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1208 u20 20),(R u108 Z2267 108),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z546,(R Z4062 u60 60),Z546,Z546⟩,Z1508,Z2450,Z3543⟩,⟨⟨Z771,Z4140,Z771,Z771⟩,Z1712,(R u37 Z2716 37),Z3724⟩,⟨(R u84 Z1008 84),(R u37 (R u7 Z1973 7) 37),(R Z2883 u64 64),Z3902⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4011,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u28 Z1299 28),Z2335,Z3319⟩,⟨⟨Z600,Z4079,Z600,Z600⟩,Z1535,(R u121 (R u113 Z2525 113) 121),Z3586⟩,⟨⟨(R Z809 u96 96),Z4156,(R Z809 u96 96),(R Z809 u96 96)⟩,Z1791,Z2765,Z3782⟩,⟨Z1054,Z2035,Z2911,Z3922⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4028,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1367,Z2365,Z3384⟩,⟨⟨Z677,Z4108,Z677,Z677⟩,Z1559,Z2594,Z3635⟩,⟨Z881,(R u108 Z1853 108),Z2794,Z3828⟩,⟨Z1124,(R (R Z2140 u44 44) u58 58),(R u57 Z3106 57),Z3939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
