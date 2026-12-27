import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478313 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 12684992669) (lf 62129856929895) (lf 139648178307096)) (node (lf 14429659287) (lf 5436416069) (lf 14020088513050138345532) (lf 123158187999296)) (node (lf 87045020344130017658339344) (lf 14295802005) (lf 3195163) (lf 139654083887216)) (node (lf 35737416622121) (lf 15504023779) (lf 3408225) (lf 35737416622121))) (node (node (lf 9740205152083120300038) (lf 12953575599) (lf 7584211053) (lf 94569274638376)) (node (lf 10268893321) (lf 1794255) (lf 17114816703) (lf 117661166649416)) (node (lf 15369314469) (lf 1843413) (lf 3211577) (lf 15369314469)) (node (lf 106114751733905) (lf 6913040457) (lf 3359091) (lf 106114751733905))) (node (node (lf 1433745) (lf 11806208975238779502624) (lf 1007699) (lf 105564659515436)) (node (lf 103914654638229) (lf 778319) (lf 3195139) (lf 16107044943)) (node (lf 96768365985928) (lf 68725718605909) (lf 3227973) (lf 96768365985928)) (node (lf 1360022) (lf 15772442795) (lf 3473791) (lf 1360022))) (node (node (lf 1812127763) (lf 11953940561512800755778) (lf 8523833435) (lf 12482895930)) (node (lf 12819112095) (lf 5839167571) (lf 3326221) (lf 131955757547606)) (node (lf 90673421238057828838834188) (lf 69825498701915) (lf 3375445) (lf 90673421238057828838834188)) (node (lf 68723839311931) (lf 132507057873069) (lf 85772107743256) (lf 68723839311931)))) (node (node (node (lf 1220749) (lf 1564735) (lf 69826572574767) (lf 105563585773596)) (node (lf 18143619768341) (lf 13490512069) (lf 16980484317) (lf 138551351017536)) (node (lf 106113677861009) (lf 12618104422856248672278) (lf 3440925) (lf 106113677861009)) (node (lf 62125695672361) (lf 129757741859012) (lf 3539297) (lf 62125695672361))) (node (node (lf 110512261177481) (lf 17114325179) (lf 7584194641) (lf 109962437656616)) (node (lf 32437539397651) (lf 5436448837) (lf 2089201) (lf 131954818023496)) (node (lf 1368103) (lf 1843401) (lf 3522875) (lf 1368103)) (node (lf 8855301943827497320616) (lf 6912811049) (lf 3219847) (lf 8855301943827497320616))) (node (node (lf 1695919) (lf 12953575601) (lf 2056419) (lf 13892943916)) (node (lf 8117414157133615939724) (lf 1827023) (lf 3326211) (lf 17046683727)) (node (lf 32438613270563) (lf 53332555767837) (lf 3375433) (lf 32438613270563)) (node (lf 171527639466008) (lf 62129722712109) (lf 11274616839) (lf 171527639466008))) (node (node (lf 46731190542357) (lf 15369674949) (lf 17114833147) (lf 123157785346106)) (node (lf 14966841503) (lf 14430150867) (lf 3260687) (lf 126458870415456)) (node (lf 4228259887) (lf 105785658223678075989245982) (lf 3539285) (lf 4228259887)) (node (lf 35738221912093) (lf 132507057823949) (lf 105563317338136) (lf 35738221912093)))) (node (node (node (lf 1613989) (lf 69823350956079) (lf 110620845065368920025317422) (lf 116558702215196)) (node (lf 31338296188949) (lf 936859236700815496) (lf 2089087) (lf 15033172035)) (node (lf 87650737709102135901454371) (lf 14430134423) (lf 3424547) (lf 87650737709102135901454371)) (node (lf 62126769446953) (lf 1892455) (lf 3424615) (lf 62126769446953))) (node (node (lf 1207006483456327693) (lf 1581121) (lf 16175194349) (lf 117659019165736)) (node (lf 102815008792731) (lf 6241755205) (lf 2072801) (lf 14228774996)) (node (lf 126455515512999) (lf 1794139) (lf 3408193) (lf 126455515512999)) (node (lf 12617810068) (lf 7583899689) (lf 3441021) (lf 12617810068))) (node (node (lf 5435957261) (lf 581699) (lf 8523800663) (lf 125355869110316)) (node (lf 6375612447) (lf 62128917192781) (lf 3547567) (lf 125358553464916)) (node (lf 102266259734699) (lf 68725718556749) (lf 3244363) (lf 102266259734699)) (node (lf 94905178124558541550665770) (lf 68727060930661) (lf 13422362631) (lf 94905178124558541550665770))) (node (node (lf 1286293) (lf 98531217785703672605851654) (lf 17114816699) (lf 138550948364346)) (node (lf 35736342732825) (lf 51132995510293) (lf 3277079) (lf 126459138850916)) (node (lf 7449600047) (lf 1585320401457348688) (lf 3490135) (lf 7449600047)) (node (lf 12953559227) (lf 132507057627309) (lf 13892780056) (lf 12953559227)))) (node (node (node (lf 1122313) (lf 11732696719070832476190) (lf 140203773452463) (lf 126454307012636)) (node (lf 10330428900450345598984) (lf 12175328519692063703106) (lf 14093884496544902398014) (lf 17046683715)) (node (lf 11611218085) (lf 1761493) (lf 3391789) (lf 11611218085)) (node (lf 132503030849705) (lf 130857387704486) (lf 3285391) (lf 132503030849705))) (node (node (lf 647199) (lf 35738356228129) (lf 1007735) (lf 131952670539816)) (node (lf 51131384602653) (lf 15906513101) (lf 1843393) (lf 15034081376)) (node (lf 792726454291169416) (lf 1810525) (lf 3522881) (lf 792726454291169416)) (node (lf 12617810068) (lf 16040960235) (lf 3359103) (lf 12617810068))) (node (node (lf 5436219409) (lf 46734412161093) (lf 8389615723) (lf 139649520484396)) (node (lf 4228112407) (lf 101553310987325458780586000) (lf 3326217) (lf 139652204838996)) (node (lf 26941055082509) (lf 9298167940976811344028) (lf 3211601) (lf 26941055082509)) (node (lf 1126004372998013082) (lf 68726792429645) (lf 15301640199) (lf 1126004372998013082))) (node (node (lf 47830836387863) (lf 126458200178887) (lf 1711436586065690716) (lf 12885549120)) (node (lf 35736342700049) (lf 12544200348022960848916) (lf 3473689) (lf 131956831289446)) (node (lf 16040452263) (lf 7181475939) (lf 3211615) (lf 16040452263)) (node (lf 16980091067) (lf 9298240007368016167084) (lf 125354526933016) (lf 16980091067))))) (node (node (node (node (lf 1220745) (lf 16980091053) (lf 69826572574827) (lf 92369446043676)) (node (lf 14429708439) (lf 44535120437257) (lf 1711436585126035516) (lf 125357211287616)) (node (lf 106113677910173) (lf 990909030104334484) (lf 3277083) (lf 139654889193596)) (node (lf 62126769446959) (lf 15772475619) (lf 3440993) (lf 62126769446959))) (node (node (lf 11342585993) (lf 12953575583) (lf 62129856946257) (lf 102265856147496)) (node (lf 720660063086346376) (lf 1925327) (lf 17114718399) (lf 123158724870216)) (node (lf 1417381) (lf 1745097) (lf 3227961) (lf 1417381)) (node (lf 132504104607913) (lf 6913040425) (lf 3252619) (lf 132504104607913))) (node (node (lf 1695889) (lf 11806208975238511067168) (lf 811091) (lf 11543273516)) (node (lf 103914654638221) (lf 909391) (lf 3227907) (lf 16107823216)) (node (lf 25841543503907) (lf 68725718605853) (lf 3227975) (lf 25841543503907)) (node (lf 12752044182) (lf 9224444023324234498218) (lf 3506559) (lf 12752044182))) (node (node (lf 1220629) (lf 125908377215173) (lf 8523833403) (lf 13893058618)) (node (lf 10671579287) (lf 6107603027) (lf 3162383) (lf 138552827412566)) (node (lf 90673421238059478307602444) (lf 69825498701911) (lf 3391829) (lf 90673421238059478307602444)) (node (lf 33539064438813) (lf 139104127639781) (lf 92369177608216) (lf 33539064438813)))) (node (node (node (lf 1351821) (lf 35738356244527) (lf 69826438324327) (lf 109961632350236)) (node (lf 31337759301653) (lf 14027399367) (lf 16980484285) (lf 139650862661696)) (node (lf 8265006124671624773784) (lf 12618104419007622332438) (lf 3522845) (lf 8265006124671624773784)) (node (lf 35737416605713) (lf 129757741858980) (lf 3391845) (lf 35737416605713))) (node (node (lf 1155085) (lf 17114325167) (lf 62129722499121) (lf 11274936360)) (node (lf 50031738724379) (lf 6241787981) (lf 2089185) (lf 138551887888456)) (node (lf 11745435815) (lf 1843353) (lf 3277119) (lf 11745435815)) (node (lf 8855301943827497320592) (lf 7584129097) (lf 3375485) (lf 8855301943827497320592))) (node (node (lf 113261375897744) (lf 12953559217) (lf 1859795) (lf 116559775957036)) (node (lf 1302559) (lf 1958095) (lf 3350935) (lf 17047347326)) (node (lf 58826892337187) (lf 68725987057741) (lf 3424585) (lf 58826892337187)) (node (lf 1531963) (lf 68726792478821) (lf 11543085063) (lf 1531963))) (node (node (lf 10537345173) (lf 1630279) (lf 16980598971) (lf 125356808634426)) (node (lf 1318945) (lf 14698586323) (lf 3326223) (lf 131956428636256)) (node (lf 7449485359) (lf 8265145767599913156766) (lf 3359063) (lf 7449485359)) (node (lf 68723839311917) (lf 132507057823917) (lf 10201096216) (lf 68723839311917)))) (node (node (node (lf 73735) (lf 69823350956063) (lf 140203907735783) (lf 117658213859356)) (node (lf 31337759285257) (lf 647245) (lf 69826975096895) (lf 15301640259)) (node (lf 1351717) (lf 14967038103) (lf 3424553) (lf 1351717)) (node (lf 62126769446929) (lf 108203214782563297027211302) (lf 3359083) (lf 62126769446929))) (node (node (lf 1207006484530069517) (lf 35738356260921) (lf 16175194289) (lf 123156577386536)) (node (lf 119859250970779) (lf 7315497029) (lf 2072769) (lf 14362001487)) (node (lf 1384489) (lf 6376087579) (lf 3440961) (lf 1384489)) (node (lf 1540260) (lf 7449976939) (lf 3473789) (lf 1540260))) (node (node (lf 3288473609) (lf 680003) (lf 7986798679) (lf 126455380754476)) (node (lf 2080595991) (lf 62128917192777) (lf 3178761) (lf 126458065109076)) (node (lf 128654538801323) (lf 68725718556701) (lf 3260747) (lf 128654538801323)) (node (lf 94905178124558541550665754) (lf 62129722662957) (lf 14227767303) (lf 94905178124558541550665754))) (node (node (lf 14295474325) (lf 98531217821735768159698950) (lf 16846250171) (lf 139650460008506)) (node (lf 53328528777241) (lf 1531274456545771588) (lf 3375385) (lf 131956697071716)) (node (lf 12819243183) (lf 1585320401457348640) (lf 3539287) (lf 12819243183)) (node (lf 106115557187741) (lf 139104127590605) (lf 116558433779736) (lf 106115557187741)))) (node (node (node (lf 22541666230281) (lf 12953575611) (lf 8855513644349823500462) (lf 131951865233436)) (node (lf 10330428900450345582600) (lf 1695949) (lf 14093884496544365527102) (lf 13422420040)) (node (lf 125905692598437) (lf 1843415) (lf 3457325) (lf 125905692598437)) (node (lf 106114751766697) (lf 127008761233574) (lf 3375473) (lf 106114751766697))) (node (node (lf 647215) (lf 35738222010401) (lf 974931) (lf 138549740404776)) (node (lf 85837127663781805736280084) (lf 8707854109071898083468) (lf 1144052859925168320) (lf 15301640271)) (node (lf 96768366002340) (lf 53332555817045) (lf 3547567) (lf 96768366002340)) (node (lf 12819161239) (lf 16040943843) (lf 3383707) (lf 12819161239))) (node (node (lf 14027071633) (lf 55531042054213) (lf 8389615707) (lf 105565599039546)) (node (lf 6375596055) (lf 101553901283135817486237712) (lf 3178765) (lf 123159664394326)) (node (lf 90671650296583557193433100) (lf 9298167940976408625308) (lf 3244369) (lf 90671650296583557193433100)) (node (lf 1548349) (lf 68726792429613) (lf 16107044871) (lf 1548349))) (node (node (lf 10256524826167014998022) (lf 1646665) (lf 1711436586065690684) (lf 13893107776)) (node (lf 53328528744465) (lf 1531274456545656852) (lf 3490073) (lf 138553901154406)) (node (lf 16040583343) (lf 6778806307) (lf 3277151) (lf 16040583343)) (node (lf 12953559213) (lf 9298226494919463764140) (lf 126454038577176) (lf 12953559213))))) (node (node (node (node (lf 1351817) (lf 16980091037) (lf 62129856929839) (lf 94568469331996)) (node (lf 117658348617879) (lf 5436416009) (lf 16980599021) (lf 126456722931776)) (node (lf 88521223381137) (lf 1761367) (lf 3326235) (lf 88521223381137)) (node (lf 35737416605737) (lf 1876069) (lf 3490145) (lf 35737416605737))) (node (node (lf 13490266249) (lf 12819325103) (lf 7584210993) (lf 105564391079976)) (node (lf 1269787) (lf 128657491869900) (lf 1148555359906676926) (lf 125357748158536)) (node (lf 15369347237) (lf 14295834777) (lf 3277113) (lf 15369347237)) (node (lf 132503030800529) (lf 7584145481) (lf 3449251) (lf 132503030800529))) (node (node (lf 1433759) (lf 11806208974138999439392) (lf 679987) (lf 109962706092076)) (node (lf 121508719763613) (lf 1712335) (lf 3252619) (lf 16912449615)) (node (lf 32438747504683) (lf 53332555767885) (lf 3260743) (lf 32438747504683)) (node (lf 35737953443865) (lf 1941613) (lf 3539327) (lf 35737953443865))) (node (node (lf 46730922074131) (lf 15369576645) (lf 8255266875) (lf 116560715481146)) (node (lf 12819095707) (lf 5704933395) (lf 3211535) (lf 139652339056726)) (node (lf 130304812916909) (lf 53332690001951) (lf 3424597) (lf 130304812916909)) (node (lf 68723570860077) (lf 139104127639725) (lf 94568200896536) (lf 68723570860077)))) (node (node (node (lf 1351829) (lf 35738356244511) (lf 69826438324271) (lf 10469629980)) (node (lf 31338296188951) (lf 13490512009) (lf 16980353213) (lf 14227767363)) (node (lf 8265006124671624741008) (lf 12618104422856248573974) (lf 3178785) (lf 8265006124671624741008)) (node (lf 62126769446957) (lf 125909249589412) (lf 3424613) (lf 62126769446957))) (node (node (lf 24740957921293) (lf 17114325151) (lf 7583965233) (lf 13892911144)) (node (lf 10404368998033204142098) (lf 7315529805) (lf 2089153) (lf 139651399532616)) (node (lf 15503532199) (lf 1646745) (lf 3350935) (lf 15503532199)) (node (lf 3959840803) (lf 7584129065) (lf 3391869) (lf 3959840803))) (node (node (lf 1187857) (lf 869299194305052832) (lf 16779067602) (lf 117659287601196)) (node (lf 2214846487) (lf 1712209) (lf 3449251) (lf 117661971955796)) (node (lf 58827831877675) (lf 53332555702301) (lf 3162443) (lf 58827831877675)) (node (lf 34638576050203) (lf 59930565189677) (lf 12482723847) (lf 34638576050203))) (node (node (lf 1253525) (lf 56630687899719) (lf 17114816747) (lf 126456320278586)) (node (lf 35736342749209) (lf 119861130461395) (lf 3211543) (lf 138553498501216)) (node (lf 4228243499) (lf 1843297) (lf 3408215) (lf 4228243499)) (node (lf 68723839311901) (lf 139104396091597) (lf 109961363914776) (lf 68723839311901)))) (node (node (node (lf 188423) (lf 69823216705583) (lf 132507192058031) (lf 123155772080156)) (node (lf 10330320810210796666888) (lf 745551) (lf 14093884496544902529118) (lf 16107044931)) (node (lf 24741763391523) (lf 14430036119) (lf 3457321) (lf 24741763391523)) (node (lf 91882494582086001678942224) (lf 131407143526599) (lf 3457387) (lf 91882494582086001678942224))) (node (node (lf 385041) (lf 35738356260913) (lf 16175177905) (lf 125355600674856)) (node (lf 1286173) (lf 5167947789) (lf 1974497) (lf 14362992726)) (node (lf 89462576903014139050622984) (lf 6107586587) (lf 3473729) (lf 89462576903014139050622984)) (node (lf 1540244) (lf 7449960491) (lf 3506557) (lf 1540244))) (node (node (lf 5435957257) (lf 811075) (lf 2056315) (lf 131952938975276)) (node (lf 4228112411) (lf 53331750363153) (lf 3211529) (lf 131955623329876)) (node (lf 128655344124075) (lf 121510733455517) (lf 3342667) (lf 128655344124075)) (node (lf 855787295844155546) (lf 68727060930637) (lf 14362001415) (lf 855787295844155546))) (node (node (lf 1745045) (lf 117661570236615) (lf 16846119099) (lf 12885450816)) (node (lf 53328528777233) (lf 1531274456545771540) (lf 3408153) (lf 138553766936676)) (node (lf 16040452267) (lf 1585320401457250336) (lf 3359067) (lf 16040452267)) (node (lf 12685107373) (lf 139104127590573) (lf 117657945423896) (lf 12685107373)))) (node (node (node (lf 40133852274697) (lf 106115691405487) (lf 9372026984762365821102) (lf 138548935098396)) (node (lf 10268893333) (lf 1794253) (lf 14093884494345342271550) (lf 13893173320)) (node (lf 1384613) (lf 1761481) (lf 3522861) (lf 1384613)) (node (lf 97318390276241) (lf 130857387475110) (lf 3457393) (lf 97318390276241))) (node (node (lf 9961593105864873607174) (lf 11806208975238779568176) (lf 974899) (lf 139649252048936)) (node (lf 85837127663781805736280076) (lf 663631) (lf 3162371) (lf 15302516836)) (node (lf 92919873962120) (lf 68725987057755) (lf 3178821) (lf 92919873962120)) (node (lf 1556646) (lf 16846282987) (lf 3408255) (lf 1556646))) (node (node (lf 7674638256168252833928) (lf 55531042086981) (lf 8389615675) (lf 12482797626)) (node (lf 6375858207) (lf 8855446076609906966728) (lf 3195149) (lf 125358687682646)) (node (lf 90673421238059478307651620) (lf 1826911) (lf 3260753) (lf 90673421238059478307651620)) (node (lf 35738222026797) (lf 68726792233005) (lf 16912449543) (lf 35738222026797))) (node (node (lf 10256777031044682629126) (lf 44535120453701) (lf 1711436586065559612) (lf 116561118134336)) (node (lf 53330676293657) (lf 14832804051) (lf 3522841) (lf 139653412798566)) (node (lf 1450033) (lf 7181492323) (lf 3342687) (lf 1450033)) (node (lf 12953559197) (lf 9298240007367613317292) (lf 131951596797976) (lf 12953559197))))) (node (node (node (node (lf 1613961) (lf 9298023808194401632412) (lf 69826572574823) (lf 102265050841116)) (node (lf 1253401) (lf 12101424440460528091144) (lf 16980598973) (lf 131954281152576)) (node (lf 106113677893777) (lf 12618104422856248672326) (lf 3391773) (lf 106113677893777)) (node (lf 26941055115281) (lf 13134568224772871192612) (lf 3514795) (lf 26941055115281))) (node (node (lf 92919001391241) (lf 12819325087) (lf 62129856716849) (lf 11274838056)) (node (lf 32437673631771) (lf 1679437) (lf 2089213) (lf 126457259802696)) (node (lf 1876133) (lf 1745049) (lf 3359035) (lf 1876133)) (node (lf 7084346957107568115856) (lf 7584145449) (lf 3187075) (lf 7084346957107568115856))) (node (node (lf 1695903) (lf 12953575613) (lf 13651140118577370775602) (lf 11543371820)) (node (lf 8117288054694580748428) (lf 1695943) (lf 3285391) (lf 16913129596)) (node (lf 58827026571307) (lf 68725987057749) (lf 3342663) (lf 58827026571307)) (node (lf 171528109367336) (lf 68727060930667) (lf 10200743943) (lf 171528109367336))) (node (node (lf 46731190509587) (lf 125908377247941) (lf 8255135803) (lf 117660227125306)) (node (lf 12819095703) (lf 6107619411) (lf 3244303) (lf 125359358771296)) (node (lf 8707655931444491223180) (lf 69825498701855) (lf 3490133) (lf 8707655931444491223180)) (node (lf 68723570860061) (lf 139104396091621) (lf 102264782405656) (lf 68723570860061)))) (node (node (node (lf 1613973) (lf 69823350956091) (lf 69826438291503) (lf 13892812828)) (node (lf 18143619751945) (lf 13490495625) (lf 1139548160517701820) (lf 14362001475)) (node (lf 8265006124671490523280) (lf 14430134471) (lf 3359011) (lf 8265006124671490523280)) (node (lf 35737416572945) (lf 129757741613220) (lf 3359079) (lf 35737416572945))) (node (node (lf 42334217805837) (lf 9371810785588751483038) (lf 13577312605488510795824) (lf 116559507521576)) (node (lf 10404369013426501148690) (lf 5436448781) (lf 2072817) (lf 14227767375)) (node (lf 15503581351) (lf 1008923978503880856) (lf 3375425) (lf 15503581351)) (node (lf 3959840787) (lf 6778593321) (lf 3416479) (lf 3959840787))) (node (node (lf 1140957193) (lf 565315) (lf 8523800679) (lf 123156845821996)) (node (lf 4228128799) (lf 53331750395977) (lf 3514795) (lf 123159530176596)) (node (lf 10994736874783114616866) (lf 68725987057693) (lf 3195211) (lf 10994736874783114616866)) (node (lf 67624193450011) (lf 68726792478765) (lf 12885426183) (lf 67624193450011))) (node (node (lf 14295441557) (lf 98530627489893313900199942) (lf 17114816731) (lf 131953878499386)) (node (lf 53330676293663) (lf 1744981) (lf 3227927) (lf 139653010145376)) (node (lf 7449468971) (lf 53332690051153) (lf 3424599) (lf 7449468971)) (node (lf 68723570745373) (lf 139104396091565) (lf 10201194520) (lf 68723570745373)))) (node (node (node (lf 581639) (lf 69823216705567) (lf 140203773485287) (lf 125354795368476)) (node (lf 10330428900450345598996) (lf 876623) (lf 14093884496544902529086) (lf 16912449603)) (node (lf 55528357437477) (lf 999917328870719638) (lf 3195179) (lf 55528357437477)) (node (lf 106114751783081) (lf 130857387704518) (lf 3211631) (lf 106114751783081))) (node (node (lf 647185) (lf 35738356228145) (lf 1085498367919390896) (lf 126455112319016)) (node (lf 33537319477269) (lf 7315496973) (lf 1974465) (lf 15033172047)) (node (lf 92919941079177) (lf 104576584825608357357961242) (lf 3506497) (lf 92919941079177)) (node (lf 1343636) (lf 109412288176133265261609002) (lf 3539325) (lf 1343636))) (node (node (lf 5436088337) (lf 1613893) (lf 8523849851) (lf 138550008840236)) (node (lf 6375596059) (lf 62128917192721) (lf 3227913) (lf 138552693194836)) (node (lf 1417261) (lf 121510330736797) (lf 3178833) (lf 1417261)) (node (lf 1126004373065261210) (lf 68727060930605) (lf 15033171975) (lf 1126004373065261210))) (node (node (lf 1237015) (lf 126457663258823) (lf 2072701) (lf 109964048269376)) (node (lf 53330676293661) (lf 1531270608053633044) (lf 3424537) (lf 139653278580836)) (node (lf 12819226791) (lf 1585320401323032608) (lf 3539291) (lf 12819226791)) (node (lf 12685107357) (lf 139104127393965) (lf 123155503644696) (lf 12685107357)))) (node (node (node (lf 40134926082057) (lf 106115691405471) (lf 1974385) (lf 139648446742556)) (node (lf 10805780631) (lf 1925325) (lf 17114816751) (lf 116561655005256)) (node (lf 15369314469) (lf 1761433) (lf 3178801) (lf 15369314469)) (node (lf 132503030833321) (lf 7584145509) (lf 3482023) (lf 132503030833321))) (node (node (lf 1302673) (lf 11806208975238779568160) (lf 1007715) (lf 102266124582956)) (node (lf 85837127663781805736230924) (lf 647239) (lf 3187075) (lf 15436734566)) (node (lf 96768366002312) (lf 53332555816989) (lf 3195205) (lf 96768366002312)) (node (lf 1556630) (lf 16040943787) (lf 3441023) (lf 1556630))) (node (node (lf 1543675923) (lf 11953868503918762827842) (lf 8523833451) (lf 109963645616186)) (node (lf 10805829783) (lf 1728595) (lf 3244301) (lf 126458199326806)) (node (lf 90673421238059478307651596) (lf 53332690034775) (lf 3342673) (lf 90673421238059478307651596)) (node (lf 35738222026781) (lf 132507057873125) (lf 17046683655) (lf 35738222026781))) (node (node (lf 10671562903) (lf 44535120453641) (lf 14020088513050138345532) (lf 117660629778496)) (node (lf 53330676293649) (lf 14295916741) (lf 3162395) (lf 138554572243056)) (node (lf 35737416622125) (lf 6913024035) (lf 3375457) (lf 35737416622125)) (node (lf 16980123837) (lf 1957999) (lf 138548666662936) (lf 16980123837))))))
set_option maxRecDepth 524288 in
private def p2478313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd3c07b80ba878f18ac31384de8787060c1e3876e86f7105c1c183c283b308a40ec421d804601720eac37b088d02c610e804b0162075213cc2c704f109d6163827484ef0b1c13b4017857e005a138c2bf04e109be15f826e802f094400b427184a209c2137c25104dd000629680008a0b14b428244e18a5a138226cc52d09b1152e2cc855c8a47168c29144ef8b4613ba2a1c5a30a8514fe2d487a6898316a4260453b8b5214fa26ec5a909b900f62d3803c89ff169c27f451d8a761472264c5a5099114462d2854a8a1f161c2b844e38b3e138a273c59f0b390ede2dd83b6866f16ec19b41118b7604421dbc593076d138e2ca83b6866f15d419b44d38aee0cda088c50f022113262888110807b138c01e41e389ce00f2000c4c90001029e0f180a688230b0c208425584aa1ff21b4c01309a501ee00a807a85b70af416d4261849e0982139c2c106d1097e127825e8043004c0104017802e09ca138c01704e109be00b826e85b30af416c407d802a01f220ec2290a9d0b7616282dc88370b2c20d43bf859610721b5c2c906d505d60ba83be8b2f1fe423e44e989d200f2276c0010f5e13b22a7c47109490a6614c876d0af1130626080008a5314ec29445278b76149a223c5bb088d104614c84110a9e16a42cb4829810606fa286c7f308f909f61b8827d060d040601e810109c6169c286482782360e3a412c45708f913a62cc84e8904719a433983630ccd208612b838e903f095c03182f8903b0b8417a481b85960b1c1ce47838446088402541978342065a38ac22b0e29159e2b387830905206623e844105e5205e21d82f4902b0b84185481387b60f5c379435b800a028a1acc381072d0a761ad829d06b10efe1df8152902300a409f480f8b6211e2406c457093112f62d384bd000115062d185409017128c0de44d78b46135a209c413072d15be1b984cd899a15ba404c45d100f0d3c23e45558aaa0a62402c1f50371200e04c871704891e060e081bf02ee1e02400c7fb0f5211f23ddc4730f751ffe0fb81b28ffb0df41bf870e8ff70d1c17a47f988820bd23fbc20103651fd624087f38f520bd228fc51f00791fc607983768fdf07ec0d944fb8f0613ea27ec3d108f513de2d284f689a3134427e44e589ca00f23f6c0750db101be03787eb823a06da3f2c0730369121e3f2848703651fa610287e780e206d23f2c4870e8d1f8e16d803d0aae169c27147e18ad214e412047df825a06f23eec2030fb704640d945138b4a144a3ecc11f03651f1603487c48faf1d8c1bb47d589621bba3e9c2d306ed1cb60ef872c8fa304742d045518aa20a62396c0f1047d145628a859f09f1158e39685628f9f07fc3a447cd801a06ca3e5c0fd012d1f261a487c784b60bea3e2c0f30f87007c04d47c188920e2a2a9c1dd0479131e14c84c70aa50996132838c8e2f1c5c27b47bf88a2115c1b1834709321e6c23e47bd81fa1d9c23d456b8b7615aa3ddc21b03ad1ee60f881b28f6f00f410c84e90b3214aa3dac26505210486090838c8333066402547b3825a0e6a2a6c12d07310fb61f682a4897f12fc2a682988f63101c1b1849a8f5f16a4260410f88ae11ea085c10b007e043a24ec2e10611126e24e843909351eb623181d08f5711f438e82408f5316c42b2c5a50ac91e9e2a782988f4b07d40eb47a383ba19c23d0c11f036d087e10281b4843b087410f479f86c612623cec229037d1e6e3a885aa8f330d1c1bb45af87020e22283c5af0a0d1e5e08c8795833e0502116c22d037d1e4e096813c8f23080c0d9478f82ca06aa2a2c5990a89076623881d88f1b115c1ed847a8f17117423e4789888211f23c3c1630a3611ea3c2c1190281087e10f804a8f07161c2da478181c2012a285c4d10a15146e2d9859f0a35065e0cb804a8b1716bc2c544cd899a160a3bfc2e105ed140627685a90a0114662d785188efb0ddc3afc75f0ac5068e0d1819b033e1a1a0d1c6410346195228bc5a90a2d1dee08f86a48ef31ac4025458d8b4a1632399c6cf09561b621f1c3e30e651dde2dc82408eeb12543b9c7510afd1dc603781b48edf00f414c84e50edb16a42a7476b837a070407380848ed3112c17f838c8ecf1c74122476586e61d8e29b85858b0e16123b0c3730b5b16b43afc5af0b011d7603a81b68eb704940d9475983b606ca397c4970b731cbc2dc45918b4a16423abc34901ee0dca3aac127036d1d4e09381b28ea316ec2dc474f838a090a3a6c5910b4a16fa3a5c1db0e9306cc3a3c00d03691d16184874384121d0603b81be8e7f0d8c1b9473d81e2091239dc48b03651ce609681bd07360e741c1817b08391cde2df87358b4a15ba399c3f305491cc6175844c8e5f16ec297472d8b5e13d2395c11f0b4301b40db44eb86a611f2223c5a1088d134e01e802109c6169c26944cb807a132c2754729869e0dca393c06303691c9618f86a0899f133c2b3472181fa1c82391c71d047d1c8611f871f88fa1c76298871b8b5e16b238cc11d0281163e2dd858e8e2f169429940a7817602a405384df800200f426085a909c9131626f84c380021314261453989a214e238ac22d00951c4e2d785628e2304841c5470f80020a6426185a30aa11c3622e847a8a3f138c2d3851e8e1704b409f47098cbe19ac332870784b60bca382c11d03650d36168834d06ed0cfe19f835f06e5) (ReplayFast.packedGroup 6 0xb4c079879890ff07141a3887e91030d1c170845106c61fec184808906e51c861a3872090ff11740f080fd032221f63b3847c90f71c6c23e433781560cda43cc5b10aca0bea43bc5b10aca0bca43ac1850f7921ce1f58125071521ae430886a819b033406d8372822b04540ad487188ba079c275486f830a21b607e824490d721a43b780ed042608fa434c181042208f228bc51709c9219e09287ee90cb07f43a4485d90ba1d22206c40d092d218e2ef86990edd21860c780f90489217e30a82010c9d21760fe81fb0c09216e03886148fef0af416083708c8f094c12782f28c8704943fb45cb8c8e172c321876e90b31aec34985d90edd215e018815e90ab1b1c15243f782460dfa1f9c0fd047d0fb61f983ec87df0fbc1fb885487e70f9c1f988558d860a921f6c6f30d7a0fb20c4c1890322190207ac0f506ed214e0ef80f7047d214610784de909f0cec1b94847802a004c04c484183fe081430442ab85560aa417d41d58406081430240018aaa12fc000853d035a075413047e1857a0b041ba42f785a20d141b842b185ea0ac417b40b981720bd23e2c253049e0bda276c0ed01b6025a19bc2e306760d8419b40d185c20b94276807c819f033c06884988f830b0c1608494890b118c1b388408193118c10a8409092d017602e863b01920c3e2578638819318bc2f18623096612c425386250c6618f407e80c9051618a4187806300d206d41028602861f12cc312874b096218cc07e830f05be0eac31a87c107021134224c48508910c3e258863309661894253863d019218c410783ab0c6a0c3c3e0c3a50c6d0c3e25986250b3a0e04187844d090a1f041c4812504ae188417b818d0fc10a2e18e8630819314b41b185c30b0a0dcc1a487e90c05017606486d70bfe19c402e86ff096e1a240e2884b05161aac00f84a9096a1c0c376820f01fa08fc29984f70a261f0c3e2809900c6187403b81b7036a070408982010252195c0c28134851712d437684a9063a03f438186e3041e14b42dc823e80bb19c436b85ff108e1c0c25684ab0d121bb40e28191109603f412285310a660ec428c871309ee1aac1d686f500ba0a26031875480bb1bd418e86e305c212ac37684ad0d1203f442581c50d8e1f2c04d8077003206fc11584a30e2a017408981b70eda06a6038861c80bb1a240c8841f074e1bec1c0839705160a241c68389024a0f1432b81a900b9213609181b2908f124420f884709760ca4426484b83b607740d981230cad211e2ff84b90dda0eb437a884b0c3a03cc1a48847109b0ec43554847863a1b8c1b188470afe0dca425c1fd0ea5211e1b184510ad61d4424e8743108d212610481be908f118c2c9831d0dc5211603b809690870b8c19d82f49083085c24c405d82c600ac02e483f8412090a41dc019013516561c085948193032441d483d841e1cb241dc5f30cca12cc25884a7095e19f436786d90daa071407e820f0322090c29787510a5a1b3418e83b10d3d20e60b1815d0062053441bc4bf09b520ce37488330dbd20d618a81c090670b843b647fd84d60ffc1cb4449889216523d3c2110426078a2bbc2db097e155a296c463041e164a065c0fd01e21852064c0cb096612c425384af019219bc34387010dd60714231820f0f4e1b842c985c50a7215dc29647a78d0e1c0410787a7063a1aa23d3c6eb01fa07143a481db040a08fc30d853309ee1f12064c4b30196032432d8191038a0eb433587fd0f4d20c6298882f8e261db2416c56b09e51ff625886690966196c07e83810ea6076c2458205048a0e24303853104ae01a41a4871305f51e9e1d3866c8b3f0c74132c3b10cbd032606582650aa6118c06440e5837e1e9c0e040c9888e154c259859f0cfe0b8422883630192164c10481bf00ee0c242b687130eda1fa430440c98aa6111c1b1845105c2129c25985bd0b861c4c287849d00ee06fc0e08177045e03943b68609040a032400581b28edb01a41a482f48b3f12cc18e83b10ced0996065859f04ca129c3b6820f074e1bf23b6c191094e12c43b6852f074e1d4437486df0dfa16a6231859287170e041c542658b3e129c13285a9041e1ff2415c0630f5f076c0da45a98322129c258876d0a5e1d442d487af0ffb0eb437b47af88c6164c1d686e68b530eb436e426589620e04197812704c9167e2cf83b1063a16a23d3c17702611e7e23185868b53064425386a70d5a113c2038463041e125c2dc876c8b3f167c1d8831d0b511db60e284b1047a090c39681db01fa16ee3f386148b530eb43524179872e0e6c0bc83be8b4f125439b83068b4b118c107823d0a5316e42c341af85aa0b3c2ba40cb8bce12cc25884a7095e17a42fb86010bfa118c10785a50bea0b842288363093217142e185290a1e12741838077037e07040bb822f019606bc1c88130835f083c23181af00f613c42a283b104e106be0d7806103a6076c0ee81b3024617922d2c4af063a17b42d1c3b10bf9167e1c0859d061e121c226459d870212bc253859987360e5c09783bf07721656093838a8b2711443cf4587889e101c24b457782461e422bac36106ce1dba2b8c01b01f6026a1bfc071037104460a4837f0221061e0c3802d02c5157617282f48aa712cc253868a8a9f0b443b742f185e20dda296c4df0c9e195407e81910485137e0c28552888f12cc2588680882f)) (q (ReplayFast.packedGroup 6 0x5c33888a100be179c07e80170ce20c7418c865f0cca0b4c1a383b10f32188c2c087130e36120c23e83c507ae110431f82f30b83046c41045ad802e19c4450805f0bce0f4418d866901fa0c7418c865f0cca0b4c1a387990b4f16b4241405f8656005c3388669065a0c7c193865f0cce19941a382e100be196c25684b70ce6208c337845708a20b4c1b887750afe160420387130cda1c241c087fc80bf005c3388669064e19941a3831f0cce0cb413a865f010e22842d384a90cde1d7c21c845908b6017c2d8848300f70f141e883d70cd618fc1d2866d0716046c2e0405f8cbe0b841a3865d0cc2159439a87090ff60bcc12c855109de1d14336826d060e0c2c1b2805f00f51d7e32f834708fa16c42b28709074a19b43a2c381073604b42e0c3b10c45169e33382e10cd20d1c339882308ae114423e85ab0b6216d42b585650b3b161413e82f28b3711e42d683708a9f1334183454781fa06440e2824489b719a400b86710ce6115c3a8856b063a0c8c33388230cca0b842c984510e8911861b183650f6d0fd60f5823c851b0b4c1ba4017802e19b4257866f051a0bde1d2865e851b129c3e7865b096219a4196831d0646179c33388230cca03f417087e90c0e0d243b6875f06e505ce13c831d04ed005e00b84a7095e1f3c32d83f50cbe0cb42f381c505ee188c146812d027e06f40e0817301ce08ba1fac7cf0cb6005c13d82f10b3a0fd4335438984d20e221fac4af075619ba17bc663038a1ce431142f184ea0c5418f85e7038a188c10fc12d0381070e01e84db0061005e2538673095e19bc3e7865b096219a417881c3002e084c1b380ef043e0dd421685470a5e090a10fc57f0b121d4429c849b084a090a0e1c4b10f9e196c25784a70cde19a4168821f10460c7c18e83190bce197c33280fd07560e941d883450cd619b4311837707020fd42c481c30c7e14e40c68242843f12c433484af0cde0b443e7865b043e0bdc1ba866501fa22f210fc4af0cde087c33283190646197c1f1c27507560e941d8866b0cda188c1c087b2843f1604389857f0ea212c425784a70ce619bc33483e30cce0b8446e82b10cbe018c19685e70eda087c30343e3863a197c1d583a507622374335866d0c4610ec220838103861262178c4b10f9e196c25784a70ce619bc334833106c20bc42a7857f0b0211843898667063a0c6432f866507560e9419d82e30cd619b4179838107c6095c1c4454f86ea0dc407e833b117d1186173845106c211842b5875106121d0c2c942f186c20b4c2a3865f0afe0cb419185e70cca03f4427401789621f3c32d84af094e19cc3378669002e197c196831d0646179c33388230cca03f422882f1080e153c22f889f0b8a170c29c850f0b0a12741ba8077085a20fc0df454f88a203f42e6865d0cc2166c24e80770a9e0dd42bf875110921ec22a7c5cd0cba19842a3854f0a5e234a178c65f0646199418e866705c20cb42f380fd0b9a197433082f10aa2150c13888d90b3715cc2b585390afe234c2a7837485e3114422f8403113e169c2e285c304e214e42c2854311a60dd416b81e2802f12c43e7865b095e129c339866f0cd20b4c1d583a5076219ac33686230702005c22f840305e20fd431f818d085e166c3a8889f0cce0c7c0e185e701fa17021fac3f511a9170612188b1085d0bc61e283c90716046c31f40178cda19ac1c0866905a609ec33985cd0cba19842a8853f0a8617044118363063e0c6400b85e70cca03f40e182f10aea10240c188d311be14d2178c0fd05a6064c00e82430a6614dc27b85110b0a026c17882868387082409681c311c30c541cd45c18cd60e042e686610b82139407f819306ea162429c812d04860e6c1048275062a070a2e0c66b042210240c1849b0b82237e273842f078a047c1c548dd868a096417b88db8ebe0bca2a3c2d30cbe0c7433384510646199419685e705a20b5c2e6865d0cc215ac3a888d9093a01e42a38271080e1ec444f821111a3117c46845478a8e150c26587a70812126a46cc31d0646199c332845111af0b8418348d582360e2a469c2110306090a468c4610edd233e1c1844c8a9f0b5c2a748cd88860e1a465c5b90e9d23261d2866c918f1d8c12148c58e260bd2461c11303651d3e07e874e918307fc38248bf8cca22f619385e691770b8417a830711731c4c2b648b780c606da2b1c0f105ea158c04b470985c20bbc384482d861220b404b430186020e3a45ac113036d0f8e33183e2916703bc11f48a183c22282458c4e70a691fce03483530fe621c2457c18d07ae0904456c71d08f5069644386408243048422e83a50cdd048607e834708fa1c842d885b5038a15942c282f306ee095c12d82d30de6048431c4199834a0662455c11903ea06ca454c0bb017e035401984dd09c9229e3b38482914b07f430348a389ee160a450c1db03d6213431f489f88a20d8c24a47fd88a215ac3a883070ffa125244ec099013601dc44dc063038206dc09481130269226617d884304b21dba43cc06906a621e443848978b6a16142d885650b5615ac1a382e1110220743b6861f00c622560fe81b49127217c2dd4891838a01a407887c2911f0b8c1a0887708f91dd63ba8370911b01c430c488b80e2182a444c34710f211e2443c2010e911cf60c8873c910b21c42d6888281f70b5c07d87989107) (q (ReplayFast.packedGroup 6 0x64c23042e786da03ac182805f0bce005c338834b0b3e19bc1ea82d1094216d42c2837106ee208c07e82e68943005c33884790906115c450867305cf12b432d407b81d6017c2f380170ce20cf422d835f00f6196c45080fd085501ee03d865f002e19c419e859f0cde03ac173835f08b60db425686730942136c44f85bd0e261fec191866489b7005c338842308f2136c2d544a186da0dc426d857e80f7005c338833d0b3e19bc075835f08b60b4c1b885810e3601ec23c440386620db4075830500be179c00b86710b9a197433084030c4604b4336845309421994191865f04da153433784b70952196c3398823114203f422b87090ae616242db85c5061a0dd4087880d092a01e416a83b304221dba384c05f0bce03f400b8671114200a429c84d1047e1d0c04b454d8662100c311812d0cda128433283a50e21060e11f818304890a161428330894303ac229836d060a017c2f380170ce20b841a387fb0b3e15842b485650cde1d4429c858301f6118432d84ad0ce6208c22b8407092911862cf866f005203ac02f85e7002e19c42e68661114203f411f824506e6060e0c18460880700a402f85e7002e19c42018673095212b4337865b0322228407e82450a6214cc38984f70136025c00f80770cbe0e9c33683ad0cd60e040df84a1064611342a6866488070db4075830500be005c338865d0cc211441b187090cb612dc33787b1080e100c2a885430f6619941a388bb04e209ec19747b38e12196c25b82650cdd1ec625b866f01d60d8c22880170ce2115c02f85e7092a16f42e187130a1e161444087618cca0996191826488131024201876e8ebf0b843a2c34710011c26075836308a2005c338849106da00a402f85e70b9a19743308231114203f425d87090b3e026c1a3801f0cca1c46191865e8e13115c27984f509ee1d4438d8533092a199e08783b310d5167e1b680eb060a017c2f380170ce212dc254865b0ce6208c45080fd08ae10ae3b0847c85e31d44406400d8006003409e4029802e19c4014865b095a19cc22b80eb060a12e44118669096e19bc02f85e705e210ac23c847b069e0d1c0ed86070fca1992215c5b5112e16143328075036a07f430383c181e61ca2178c0170ce20f5c1e8863f10ce19aa142c0170ce212b43398457097219a425b866f01d6017c2f3812d0cda101c44f85bd0b861c4c38d850f0b0a22043328075036a06dc0ed81fb023e11ec409863e805303ac02f85e7002e19c411888a1038a188c0148285038206fc09582f1041206cc0db806300ea01c43328607040e0d4c078881d0ad2159429c850b0b62090405f847d090605f40158455078a11340b383c102a90a1602f85e7038a188c00b8671114208c4075865d0cc201dc198812d0cda114c17881b3036e018c03a80710cca181c103835301e2055c40e85610ad215942b584d10a1616c424e8095017602fc23e848306660a12178c05f0bce0714311812d0cda005c33888a10232047c31f866b07b60bc400b86710ce6043c2d5839f074219bc32f84b509b50cc602f80eb060a1daa178c4a9073e19ba176c4a302f608ba014c05f0bce071431180eb060a0bb40e08029025a09e2176c2df002e19c4450823101d60c1402f85e70cba198403b811d036606dc090806300e219941768607040e0cc41a980f102ae0bd42b4856509a2142c2d88095017e11f42418285809e0adc0198459106d00a6225805f0bce071431180170ce222840e081bf025a082433680290cd212ac25a86730cde115c2c385bd0e36043c1e283d10e2219aa014c05f0bce0714311812100521992090c0750fd500a602f85e701fa0704096866d037e082416f80170ce222840758663068e1efc33984a90e2a19bc090865f00520a141bb82cd0522095c17985690aca14e42d882410856120a142c0fd002e19c445085890b0214e438982410eda063430388870c7d048616f844b002e048433840eb80be179c00b86710cce03ac33784b7096a12a432d86690ce6228407e84570b3e197c14281c50c460c64332834708fa16dc2d885b509a215942c2837706e60d7404982f10e8a0c5c16f870905e91d1603b80950e13047445b42f185e205ca049c28301260bea142c59f0cbe005c33880eb0cde12a43398457096e196c02f85e7096a19a407e88a10cce173433083190cca0d1c390847d042616dc2da853909a21614122837700b21e9c27782850b5b026c04c806500f9167e18e86668a9b0b7c3fd40eb8a9a03ac332454d8632199a075c66701d60c7432f40eb802e19c433385ad0cb612e43348347095a19cc22b83ab0cd603ac3a28478827723142c040eb8cce16b432d84b90cd2005c33884ad0ce6115c38481db075619ac2a6817d05a60d1c2d585b50b3e1d442c2862306ee03ac12682090b0e04ea2a6c54d075619aa2a6c6670b5a196c25c866905a6005c3388347095a19cc22b875f08f216cc2cf84e70a9a188a3afc5ad0cb6005c338874587ae219c31f4709802e19c433385ad0cb612e43348347095a19cc22b847d0b66139c2cf86230e120c7432f82d3075619ac3a283c507ae18fc08d838b11911d161d5866b0a9b10bc1d283ff0cda0e042a647098cce1c24335831d0756197a384c17d0cce167c311831d0cbe0e9409dc66d025a047c09d459f8b3e199a2d6c5ad063619a22d6c5ad0cd6) (ReplayFast.packedGroup 6 0x1144385836303b212dc2f4808d064619ba046c2e111aa024404688210ff5076604588230e1620fc43584570fc6047419187430da9022e3f1831d0f12022c46283d50bfa176c360870109560c8c37586d501fa0b841a381750226047c08c86f306ea19520bac74308721174473801706ba08a420e88ab037e136c0ba81d887ab022c46287e30f1209ec25a84a90c021b2434c86ef01fa0c8c36c82e1068e0f543a181b70366117422c845b00c6076c00b83310ff607dc2c085690c3e0ddc28580bf055e01442bb43d5868e0b8407e85df0d92044c08f81190dee19641bac3db03d6120c2db85b10b6a14e428e85650b0a09040b1815d0eda0bcc132837702da014412e83650385022e400808b0bfa12bc2ff408b90020ca446c80fd0fc60d8c22883231176022c257870503f2081400b861b08c6083c332408b8f1203f41b18451117a0d2430e88eb011614e412081db0e09022e17080fd06c611442b485730b12171424e830706ea14b403b808b04d60b3400b81c10efe07dc12b83d5036523ae107801711cb07dc38248d98dda12bc37548018fc6236440085fd096a17da46cc45708a20d8c472834711ce236408c85e503d61efc474c2390855239e07e88d491cb238c400c11d1001238e19185f291bf07ac3c648dd836606dc0ed807308fa0d3c2f048d988ae1d0e0db8743036523561a388bc9003115c0db81b306460ca403181db10021b3c170850d06a6216a400c06308ae03f41b1875f00e2153c30847e3863a1e242fa88010dc212d425784a906461b6c37186e50d9a03f422b83470fc61b7408f81b3036e076c031847d066216c429884f50aca090417d820904ae06fc1c78077086a025400c81408fc70c7437084af0dc612d436d834709521b9422b880101fa1acc13d81330fc606cc0db81db00c610ac19883670a6213d42c0824106ee082410881bf00ee0254464c05506d11f8e08c811308ae09ec191831d0db62004366864d0baa1acc07e81eb068e0f6c3c6842b0f0e16dc2da83670a72161412083770422014415787e28f1304743c448c5917e12bc2548702917f1bfc2538700917b0dcc2bf85810ad61c4c24e808b103922ee36b84af0da922e644b818d1163154c34448978cae129c32c48898cfa0634325424d8d060634328410383e6040c126486b90d612dc25986fe90d71a1c2578688907f1d34345883789521a1a411c4b509721a1a410c8b90939200633f84b70dc11ece33e84b30dad111e22386ec8f630d1c17081db095a225c41286608f27047c08c85f90f1a179209dc13b06e51e260be8761804a05023a6c4ad096e1c023a1c1db0e23018c3af470b8d021c2625b86ea8cdf19f4335c4b70da9199e22886cf0dae18441b1834f030519961a481828cc307f40f8861f0cbf1fcc00b465d865212ea321c3d70c81173610081b08b3f13ec04a45998e361e3223fc06311110b9e0c980bb08fe02ac1734591831a179217cc253049e0be2232c4e90a061dbc056846503a515ee07e81c50f85136e0718084872b0d1c23e438386a6207209fc12d072a0e0c26d8433027d153e1a7842a877f115c4034383870606f425183be8a9b04b441a839c89b704b440d839d038206f4073817b0046012a260c12d103607040de80e709420c541ce84a302f61ce4025819900461c2a250c12d03821dac050811d0f2511ae2538229040d118630782a48853236c1b84403870216621f1c46b08ea21521a1c67303ce187a083c7f908f101e61a180788207041c08143d5826e0a42081c10300950f0e0be813e86fb11641e7847a867b131c2bd827286631c6c38983470f121fea17bc5b907e50b9e1ea83c2850b03f4132c34706e5060e24c877306e503ae03284c080f7101c3a8889e80f3116c23e405f8a9e0dc2014c0631169005e00b866900520ca432f4029802e19a425a866f01d60c1413d83e2802f017c2f380170cb612dc337807900f6060c01486648307018c0c14079802e196c173805f0bce100c03180790cca060e03488950c0d01e600b865b096e19bc014c28504ca188a00bc2e7066204a41b6802901d60c1402f85e7002e19c42e6865d0cc2228407e818306720cf41a384030cca018c17b866f095219cc411845708a210a4311812d064619b432f826d08c201e4205837d113e1d341c940798a7e01e4299823f0422084c3b7407988a21cd42c88307061a110c03c8393081e1392230c2d5003a0dd42bf85830ad61444183828705be095c181442981d60bdc33784a90ce611441b6830510460b9c00b867103060cf41a38665069e181c02f85e701fa228401485cd0cba1984214837508c221ac2978751101a0844109876f05aa1c42230c2cd08a2005c33884570cde22842e6866108c2043c3de85ab02fa06040c781850ea218fc406889f04260ffc265855f05b610dc1f583af0cd5118600b8671079e0f2c31f86430cd510a622b857f0b1216043a885390e36199c44f42f783060cc400b8671068e19942148623025a0c8c17b866c8853005c33883470ec1060e02f85e701fa005c33888a105ce00a407585cd0cba19842cf866f08c211f424184390882116c214857f0b1215ac29c824503260f0c0c18079061110a600b867111421184241859f0cde017c2f380fd08520dda230c59f0cde017c2f380fd002e19c445080290b6e16d429c8585048a)))) (q (q (ReplayFast.packedGroup 6 0x106e25785ff08ae12d42fb85ed0bd617bc2c985f5063217cc1a3847d0b62159408e81b700c61f1c17d87fb108617e412c843b083614fc24b840b0bf5106e08f838b070210d41c68007028109de1b1859308820c1a074c2770332020c41480e9062d106622b8494881f01c430b41ab83b607dc0d54165807e12a40b285ed073317f41d284c10bf50e4e45081eb115617920f9c34f01ee07ca1b7c7130e3620620d5c1ab08f50c4e03881b683430b4c1764165807e06840b2431181fa1e64198858085db03cc1a781f38b4e0dda0d0c11d036e130403a84ab065e06dc25481a100e207ca10dc12b045606f20f9c4ab065e06dc0d9800d025607ca0d0c22903420c4c0df41f3895612b42538017040e066c10d80830ef207cc025421b8956129c0df822d0e2a1de40f9c69d0d8e1ae4442860e82cb12ac2548491007e231441f86eb03e61bcc08f81b3036e076c0318075065e1b541988581050a0d7408f81b7036612a425684a700e2000c00784c102820e3c0d08165040d07ce25486a904361b5418c827503e60e8437c421b89521aa425582ef065e0e8437c812d101615320f9c12d073a0e6c20c813e834311c4114841d037a06fc095831108360eec226419b833a008c3c24025804a1ed20a9c3d7021d040e12b80e7859a006414840e3825a0e640de81c10163039c176408b843607cc0df81bd0256040c0cd81a1009602c407187bb02a501ee2278211081e125a018c0310292131201fc31d007e17d43c4807b0c02022c2ff83290bee0dbc382413b81ee0d2409d436f83fe17a4184c20503b203dc2f0408b807e022c19485f6811700fc03d8601063a17d404588e306c61144170826f0aca1cd43fd849d00c601dc0da81db10921efa137c34706c6115c2d885830b7e11e41b88423113d01ee18e803f0bea022c25683230bd217cc25584a70bee01ec2ff41ab88ba005a03dc133039214840d5807b0fcd06ae17085eb0bde178426080f70bf606ac0db874300c6116422d87fb0a7e15942c1834c8357047c055c39f0bf101ee0fb801708ba04743a1403f81160c743c48133007e071c19183290a4201ec2a980ab095a06ac38140ab8cfe19d42e788b10cfa1a041a3870503b60c24031806901d606dc3048113023e04640fb86830c82005c1e8814908ba120428d815c80f70ca4191803f0116107c18e8491015619fc32e867d0d021c141b1884103f20d2407984c1002e0dcc342846300f615fa055c133007e071c292854506520c8c045831d04f612cc38281db03fa07c412384c1002e06fc0de846300ee04a41b7826f0dae1b3435785d30da61844055845106c6101c1a78215042e1dd416b84e884df07c400b846304de1b8c37d845106c6101c24e8737092909be0f8801708c607ec0fe81db0f620d1c32686df0c2609bc23e83d7089e101c28485ab0886163c1c9436f8db61b3c223861505c20f22046c45101190c261a3881d0ebe159422e85b1002e120c455864283570c7425686e50db20b8408e8661036502ae30886cf01e6199a054c071012102361b1808c807f022c18e8789015202ac19183290d9e03f426086d3007e1b5c25386d903b206cc08f8308807f0c8c01f875903d60464325403f8462107c19184c10da606ac10481bf037a04ac01f8309873e1b4201fc31d023e06cc0db8085004a003c01f81410f1e0e3a0d5c3290462107c23b84bb0646130436984530d9e090429a84e70a621c6c297856b0356005c45582290c9606fc1eb88af00ee120c220830906ba0dbc20e846b87fe10ba0d5c45d101222bc3088175910e192a055c3230d9902a604587890152130418e83290db603f43a480ab0dc6076c13c86df02ea06dc03183310a6213d42c082410f32082416681bf00ee025400c800f052105d608f839f0db902ae25386e503b607e400b84c108c6083c0e786de8153022c05484a7015606ac32b811902ea06cc26086fb073e1bd41c781650ec106ae118841f02ae047418e81b3036e01c423581bf037a04ac0428025007e06ac0a041758232003c0db40ab815602a4045831d0f12128429483d10ae604640ba45738ca2047c0ba45298e961e24055834701fa0b8424185b70b6216d429c85650b0a090417987990412095c16680a901560c740ba81bd025a04dc13c829089430d1c07e82e107ae07ac28484830b6216d42b285850c8e1fec17980fb0fc21e64142806305520d7c2508017036e047c294856783ee06d2294c4c10c3213e61cf861689430d1c0f583d7090616dc28e845d1072044c3a140ab8152129c25582e101160c7438286ed03b602ac1eb85090c2a07dc00b845d09f21284374450980d20d4c2b382f489f30f241ea885b036d0f5608f839f0dcd0f2603483530a1902ae327885f1156197a054c2310116107c3c480a901561c140ed865d06520dd60fc8205002e13040658463041e1ba40e7c529048102ae19486ee815308c4045841f0f1209ec1ba865d0e0a1b2407e813303b607e41028203002e187c260865900d20d2437e83d50412083410581bf00ee02a4284850709ee160404a88c906ed02a62ef86c9017602fc05480ab039a073c016802f10c60da412a84010792138c27c809487ab03f4170883104810dd604580fd0462107c3c4865d0e0a07660ed81f9002e14b41078776812304740d8408b8fc6022c41f886b1046) (ReplayFast.packedGroup 6 0x21dc41246498c92113c22886de81a7180422785fa815b034c05646b184ae16ba34ec4d100ee026233dc66f0ae5192632486fc8cdf12e425686ee8c93114c372462d8c5a1f54381462d894e12ac37645f18db2129c36b4501831a21b2230c67f08a61a1220ec4530dc1023e047828687cb0f141eb838b0236193a0cbc439100d00360068196811700340454199801a0662152c00d05490f8600687828787003438a4359801a1e02180c00d0e71012e006804a859704b42a6812b027e0b2647081c0815b0184056850100f90b1e2688539038206f403b82090132090c00c83c28153081405442c5840a11ca0cfc0ff0326091207ac2d701e9010e08f875c804b092c20d400d833e18b416486bd023e06dc0cf862d00860b1c1628025001a1a7409683a50d7d0b2616582c90d7d0b2e1cf80428593067c385862c85470f5c23d42a183da089205cc363093902de05b80b885371ddc3cf419f8086067c1d386be833f0d6435e83ad0085020612d83d105e601263d48478808f048c3f740438d86010c25b867a8087010c35e83e10d860b141658047009210dc0be819f095e12d425486490d8e1ae436581eb07b6197422b82090f7a17c438586bf037e020420e86b480930a6c02486c6853718b402186bd05360ebc34e429b85921b0c25a8323065a12a435c86b1063a17c436583470d6a0a6c07e836308550a6e15082a30536076c0f6866f0369069e0fa884c809312bc36140478d860b2c16283e109521b2c25a86b9095e1b1c21b80470c5a067c074864903d61182023c457038a17c4193831f0d621ad41a3827108a20d8c11d82330305010e02183e10d860b141658437009212dc18081a70952011c09281b303ea0f92180c6c305960b141f084b70cf612d435c84af0d8e10dc0be819f0c9207ac3a1811f0e5617c443681b70a62018c18083310d611d0e361872b01d1198e03681b488e701ac0da444783f206d221ac12510090fee008830287db01cc44a43e1886a0f1436182a105460f8435e83ed07d60f7c3248133059212dc33d818503d612d425486b90d960fec22381c50be21186193831f0d6209c435a444785420a8c14d810f0f7a16dc2f8853907d2091407b846087f7012402383e5845e0d6402483fa87c31b0c1f083e487f704c40de43e5870a0a8c14d84af07f50f8621a86c305420f9442682a107c20f1422384a90d95111e22384b50d71111e0ed810f0b5616dc3a88539096e19ec0ed82a105460a6c10081f508c2198c07b820f0a5a08fc35a81c5063e17c220ec2710d620c8c1d0869c85930a8415182c905360b2c22e845708e6107436544358c5a10d43614359858e0b2c1ac4435886a111a39ec1f90e091c2e096881a8cdf01c4230447f88fe1bc2333c319064609d2330c329063609d232fc1eb068e229a32ec1eb07ea1c743c646438c660644375459388ae164a307c41f0b320eac31a45a7874a1bea2b1c6290ac618da2ccc599075a0ec435245998de60ebc354458f863e0cb413a4577895619622bac5df0956175a2b9c68b09561a022b1c3a50c711576032855c8a8b0d1c17d4495893205c424a41078e261c6c083454389d213c403e42f187e60bc42974535869e03dc1b1818287e30d4c170850c87d301ac2b343df87d20f7c42a43e187e20f8442a44c5804e028a173c45d05cd0ff603484c484fb07ac45740d184a60342138c34708ae11f42d58751113e15ac170845106c60c1c2d8856505e616d42c2827d0b2605c424e80d9058600541b9837100ae078c2a18271055200f42ab840705b50fe61fc829f07f90b9e0ef82e68003093c00042f985f222620d7c2c1035d09de228827688130b0c2044529858215d20f9c1ed03e5034600a80d08a4b1b244314523826601721e3c5c9078d14860f388088a37116c4474467838a218219bc467066d04460d68110882f07b420b451583c2212a1f7c8230e150f961f283ee86f711b41bd44738cc60a921f1c47307c513360fe80a8826b026428a8134898b0d4c2b144a18e2e025a23fc3a50d49108e2998242844b071439e41678e3611e20aac15502cd04ae09582250379071e07983490efa01a43e441a38b3216f2074c04d096a00fc211404d895e12dc18c804d0d6203a2026c4af096e013436380e8809b12bc25b8165009a1b2c074c11d088e06cc0db819f033201c44148227040d0136026820908ae00fc0de8829025a03a40d1811d088e06dc21a8199001e0e3c1d086bc83471a740cc8446809b115c02684b5096e00fc0d186a3098a19da0d1c4b50346071c1a9843390b61faa0e3c4b50346107c385804d08ae047425081b701e2216a0d1c457096e0d1c0d185bd0e261c6c23e81db068e06cc0da811f0232018c3e3868303d619420d1c43307fe1534161804d08ae12dc074844f081612641b08457083e04cc2628675038e148408e84470a7e06dc0d1825907ba11fa262c34701fa128608e84470eb205f43d540e9809a00fc35f84a105be03a42234433809a115c24b843b089e10cc2a684a1823a12060db875907922232219c433088f04740db841b800605021c9c2d501fe0dda0e4c4cd061901360b28601095e17fc22b84b50bee12dc2f4803f02660e4c0e485210a46013420d85bd0e361e4c23e88dd068e17ca026c5f10b8e17bc10487a7037e06f4026812b0096020c211c121065d)) (q (ReplayFast.packedGroup 6 0x142fb818703b2018c3e685e301d202a401f85fd0bc217b407b83490fa6160438982fb0f92095c2fc811f0e760e3a3e6c00508ee1f3410281f91003042c24685228f9b00140c387cd03b31e242fb81d90bc603a4054803f012217f42f085ed03b6080c07b83490f6a17920ecc7890bee06d40ed8205040617842f280f70692061412081d90b2314dc2fa8585063a0ddc2f682d30b21061e00281870b2312bc2fe4187800a17dc3c485910692178403880050bee061c3c4c20f002e111e0fc87cd088d164600285f70b8e17ac2f7859100c601c42f080f702760d841b383630bea0c742f687d30afe16242c087510a721c4c12188d305f6064c12c87888b2300142fb8187900217e40c385e3088e005c04882050bc216e41d585f5066f0c742f641878bf2171c2f581b503b6081410181f90b2217842f280170a5e14c429b80f7066e0f4c23187510a3216141a681870811200600288010f42178a400c00508ee04cc3a9820503f2042c3f7c48d00b916460ed82030b2208f2071c38101c51c8e17d837701360154155828305b6008426c855e8813125c20484988b9b1854065851f86a61c8a12fc54104bd065628f819485a30d14168837688130d9c204452580d617320c0c18f030214923f1c18d0b491f562d8858d8b1a159446682f28f7f182c18e8612813f0d9c04f47bb81fe090c02c83768f6b06343d8c7d30ec609023d5c2c30582126a3d4c0f703d208fa3ccc0f7069e1c8a3c7c78110a219c231fc65703c218fa09dc34901ee060c220813a8f13102446884968e5f1cbc26f423b88ae08ec11988e88477115c40681830b7a08ec43d404f809e070a3c2c05506ed1e0e0c888c7051904ee231813b002e018c223472383da1c8c4124781830a0fd23bfc39f0d051cde0ed87528ccb186c1d2860a8b3b19141d286548adf0ffc24d4529802206da28bc1f50cad143e0fc81b2892b0d84427447f88fe1bca183c1990281027608f88b6800b1f440024057892e01ec2058528800b001402b863d0dfa0cb41d486ac80af0014043809d0cf2173c3408685063e0cb4193867f0cee19f41b182e104da0e94183856d0ad61cd4389857f0b7e21ac22b834704e20dcc05b805684a301b43aa40e5875218ca04ec09d0c660014374832d07521a8a04ec00501ca18dc18f832d064e18c4314862f06c60b8413683070e6a16fc29680170a6a027428b40e5800a0cb419380e502031a7c1d486d281cb0cb4080849506c6143c04e82710df61aac30e826d01ee0d242b78250813b076c0da809d01c9143e1f48473002e076c29682710b861bec355850f04da094224ac32d063e0dc636f83a90d41040619682c50a6a005c231820f02020d8c29685c30a1e094439b80f70cc9040629a8017041e118c162832d063e16742ea868f0dbe1a8430980f70692060c33182030c9a0614120852f0a6e1d442c2807b092e0ddc20581ae819f0c9c3664057892a0dcc1b880cf00ae040239bc61904da182a2d4c09d0ea916760ed86628b2b0614327435b81ee0d6a05cc6e301721b5a29ac1f90cc5145e2ce863a829f145c0a74277842622ca128c36311ad08be3a8856b04a209dc347412f8c2614b430341058dc614b433840ef8ea214b204fc0ef06e500160bd831f065a0c9c002809f095e04bc345867f0d0219f433b86090d120d8c1a4845704e2041424c81db041206d404e81be825f12bc193858f065a0c7c09786ef0db61a8c36786150dda0b8422b835303da11f42d8856505e6095c12d86e7070216bc2188396825f163c196822f0c7a1ab4097878e845f163c2578327063e04bc11786cd0c221b5c214c36301ee115c1adc34f03da10aa117c32d063e01b40da81db0f0a0d8c17082710c3a1aac37a80f70692096c46d8372825f0e041cb84310b29038622b8534813f0014193858f065a0c7c201809f0d1619fc340867d0cee1824341868706c60b841a4825b05a610a204fc32d0b1e100c002809f0d461b9c1d586ea813f0cb42c7832708060c7c04f86e50d5a1b6430f86f70e020b8407b834904b6236c3e9409f864e0cb418f809f0d421a7c314860b0d520d8c17080f70692064409d837300c616040da871b03b6076441286aa813f0cb42c783270806027c051c5990c5d027e2c78403063e01b40da809f01461e0c31840a383b61e0204fc1b503f2005c107809f00ee028c31883b10dc1028e1b185a90e6e127204fc1b503f206dc0e081bf025e08bc070835a800b0c9c196831f08e601ac10281f70402027c3bf81b7002e1d5400280a300ee1e2431986a3075e1b9a3c4c7890c7a1e4e356878f875e1bda3c4c78506c614b42de85c30e36143c24e86d70c96237c36847858c621a843c1c3af0db91e06138863b07621bfa0bdc12d0b1e05ea3bfc1db0d1619fc31286810cfa19dc1388689095e1de61d886868b3b18c4138862e820b0b842de85c30e26143c2ce409f813e04123bbc20f0b73214c2dc852c820b04141ac477581fa10e41a38721092610aa3b0c6d908a21b323a2c6ad08a21a823a1c61f08a2184a39cc67f038a18c2395c70108a21b8238ac703089e1bea385c6ef08a21b6a383c70308a21b8a365c4a909561baa1cac43907290f0e02583c310511b1e03187448d871d8c12246bf88761c1a0bdc39b073a06f40bd813e8d7b180422885f48d731a2c228867e8d6b) (q (ReplayFast.packedGroup 6 0x4d431d8005027a17fc07e802b002e118c2b8820f0c3a221c32b81dd07e614bc29985370ea213dc2c281050a5a121424a831d0d5602e41a2849707fe126407e86c50d2e17742a686fb0816015c263801d09e216b205cc20f08c60fcc2978751092e0ffc07e85370b0a126434b85dd06ee0e4c16780570a9a1bea015c49104620bbc0018023026a18ec002813d0bfe22ac32b88e50c3a16341a48023092208c41778003026a18ec4558657000a04f42ff80fd041204ac0df807706fe042c30e806903d21f2c27984f509ee15ac28385330b0602e405f824506ee20a4015817d059a08740254135892208c400282ef0006008c09e85ff078e005c2b8861d081a005c09a80fd09be061429785330ea213dc2898105113a0c7400f86aa881b221c32b43eb8a6613dc289889c878f124411882ef0006008c1e3834906fe18721e3c49104620bbc0018023000a17fc09e8135078e162429c874b07e50f1e248823105de000c01180050bfe04f409a80fd092a027c1bb837306c61b8c18e86ab078e195c2c681850c3a1d3c0fb872708190f1e0d68277875e1bd209ac209041e19c40df807706fe187403483490f96228c1078671041206f409481bf00ee03f41b983630dc60c74355801f026a06141d78657035a1bd209ec5ff046207141e3863a8047124411882ef00060014011813d07b209c42fa831d04ee178c1e3c0e9097509de1a3845707b211f42da85850bda08ec2db85390b561d441d785f904ee125c1ff83c701ee17841eac0710ea90f1e12087d306ee05f40c285fd059a17941f5843684ef17ac22b83d90b8e17bc1d785f9068e11f42da8585072616dc28e8237041e08e410887a7002e0ddc1bf81af0bc206b42f283cf02ba052c261806705ca14320d6c1f50eb504f6011834708ae124411882ef000600140e280fd011a08ec160836706c20c1c3a5847d0b5616dc2d885b50a4e1d4429c84d10aca161424b82410c8e15741bb816b00b2109c11a8093059e0f2c04a827700c601a400b81b7035a03a408f85db027a1bca0d6c5c9078e06b423243cb802a150a183c231038a023407e834708ae1244104820f046606fc00b847d00ee16dc2d885b509a215942c2837704ee0be620f84ba84ef08d4049809500c601a40da81f70c0603a430d4235846a00fc07486a8846b18c40b0c31d0c51008e1a38457092208c4177800504ee0824107801700460f5409583d906fe09c423e85e10bea16dc07b88290a720f2a011c277041e005c1a3845701fa1284142837706c6008c02c8393034e0be4326807d863a1912011c28506c60d1c07e83770fc2084c1088457004607ac23e85b70b6214e4268851d0aca21b442386470aba06143d384e509ae13bc03e87cb013201a40758021059e06bc0e183cf02960582011c28506c603f4107801704120d1c11a81a70c42193418e88290256191402587d30caa04740118306846b0a141b180fd04120d1c22b855f0c9a06fc0de807702520c74322801f013204d427a823510f5157e10781a7002d12861a385810e361d2c41242f983d611f438e886c84ef0d1c22b849104620bbc00284a10b8e0f542f783d904e211f42fa85ab0b6e16c42da831d0ea214e42b285850bda125c3dd823d04ee0ffc0b5854d0bf6102c08e88b705f1128622b874b0e41103629984f70a621c4c297875101fa108c20643d5800600142ff85e3068e0f54107801707b220942db853906fe178407b8245030a069c2f243d983da0f642f043d5800a000c2ff83470f3217841ea87990fce17821ecc0710f5d0f562ff81db040207dc41285e50e3614c43c743cb80960914011817d0e310dfe0fb87470ffd0ab61bf861c827b132c2af834708ae12541bb813d0ede0b6c1e5818784b61f5423c413d87b20ab44074003800a061c001813d016a03c4085878907aa071431984af0fba1304375864f0dd206340f482410a5e1d443cf873d002d0f5608881838fba1304257864f0dd21bac0f4818d0b4a005c0fc83d5036504460888748827b000c30a82050b75029e25082428007061c00280fd0e92076c102820303f2042c00b8463041e073c034834903060b041b083630ae20714026824f061e1c8c26085db0d2a1be408e81b7000604f40a0812902fa029c120404d8c9a1884026803f0982195432286530fa61dcc2c34571869201a410780fd0ae21cb20e7c1f9002e083c231820503b603f40ea8785038a180c25784c10c3618640c681ce8f0b07e400b81db03aa081408884af0982186c3f18618822307e423b87ee814f118c29785310ea20444283807b014e00b405f458d869201a407e8784849f077c23180fd069216340c687b5048214bc29885330a6e1d44283871309ee161406480bf05f60b44016824f08120da400a80948f530b4c0e347858f5215c63c2845f8a6e161407e858d08bd108e07e8571031e13dc21147858a6614dc27b85850f0a026a0c9c19305ae1f5c121458d86ce027c0c185810aaf1c4c3fc445f86ee125429785310a661d4438984f7081b211c3d5809b05f61fe4155824f0506102420642ad85520ab42c6440d85b615642ab853f007a117c20647cd8ec608fa391c34900d203f420f80e9047e14c429985370e2613dc2c287228e770da404c446780d2071427a84f70a0e1c4c29980bf05f6091411f886908ce0ad40c288a8830f) (ReplayFast.packedGroup 6 0x5c19a86f5114209340b586f0849b083c1f882310b4a104412643358046000c248839f0942005c1078463026a228419a85ab0b6e1d4429c8497084a08f219ac3d1114211ea0a9c2311156119c37a8651049a1d2c0a985b70a720914078833488cf119c1948484894305ac37d448589220eac0b586a688cf0ca423344658046000c19487d108c9119e1d2839f0d49119624885ed0bf20e840b585fa88bf183c3144437912210ce38b883c804704ec01143c781e201a41e381ce8047008c055c4b50005008e011863b086602aa011c0ab004618e4219c0030922109e14283290b3110860788353060f119c44840238156008c0018491060d008e011874b08ae064409a842088471944208c8870c2d008e01180ab00060eb4107801708ae089424882850669008e20880230bc5108611e852f0a621d4438d84970842043a208c0030656103e19483b10bd910363108201081700740d9423b83ea198a055c0ab047618da1e3c4fb012d08ee31c823b000502ae0558135078e1bec37c84570813089430c840903ee080400b8653041e137c38e8152881322340da43c780060e9c1e343f181e2147a1e3c32907521aa21dac1a903690dd619a81ad0c0a0d860fb8752866b185c0fb840f036908960f68225049f1c740e740ab849e06dc09380ab00050a6e1d38628849f093c03685e2849f01b42fe83a70bf502ae19585fd015617ea09ec20f03be0a6a09ac003096204d424880870006093c074803f02d604f435386a90d56115c3a5839f0ef606dc18d82118d420b841e4888a827b04d40438003049e03a409e811f036e0c6c03183350dfe1b8422b8211068b01c430d4335826a021c001824f027a1244074816b0b4e04d408f81b700c6000c18d8491010e03a40b58457074a1b7c108888c827b12440018135049e021c074816b027a0eac1d286f0827b04f437c424f838a124412784b5060f0ca412c82858cc2100a12cc6290c1e18e2127c1c5096a18dc31c823b874a0ca4314421386521a82108c1ed07e1076608c852482a707ac0a941cf83da13aa09ac0230269060e096831b0ed504d60018491026a03a401f85fd0bda05ac1d285fa82d719841804159868211f209ac1350bc504ee2588002826b000c19485ed096a168a095c62303ee180a088c11d0c05030619a82e5015d02e60fc851680470cac001401d823a048c3104003803a1d24248823101721bb400282050c2a000c3198023030502e62488231003a1d2400285f7000618cc01180b90b9a02d421940b983b60824107866903f207dc37686150196115c1a9806908fa16dc268809f908a06fa011c1db0bee124411880e90dd6008c0c6809f06ea1bb204fc49100af11dc25d40238c9e080c25d4003803a08c4248800505de000c09980230dda0814085811080471244118801d000a17dc0e280230006015c32781850b9a197405a86e70127216c3aa408d81f2139202bc2030402173437640039186124411882ef003a00142fb81c50046000c37685cd016a16ea011c2310922001400e85f7038a083c334874903b607e40fa81f70dda193c30a80cb08ae06141a9887c803b00740898023036501363b9828c80470074089802300ae024c00b809f009a08c42488005011a02e42b882ef025502e62b881a9036d02362ff85e30152178442985b901ee0d242c8404d813e024c02b8023003a044c1188491000a02e40d9808d040a042c17781b3039e04ec1b08017058206dc03180fd08c60d243c88363009a093c060803f01d2130435486f9001e04d409ec3a10de504d6245838e81830bbc3f7408d8462124404640b9813e024c00b8057004608c424880050bfe07642f18071007e03a42f085ed0bfa077c07b83490f6a1f742f2409f812602e4060809e8257081408587848183015c011801d022608c4248800505de06cc0db81db00c60fcc211845f0672148c060810a813f08c42488005004617fc049801d02260bbc04f40b98126008c00e81130462124400282ef038a17fc04fc1b3040a2002049c0570046007408982310922001428781b30bfe07d40fb86570c3a1634046c02b0975015e1188491000a0074011820f0412124400b8113046206dc0d9806303b607e40fa81f70bfe195c065861d037e0d2403b84bb00561f2c27a84f70a0e14cc05f8159048900ae2ff81c501d218ea011c457003a044c02b802300561d64390402b81fa0d1c22b8211042612840db81b30fc20a141bb806303b60d8c198850d0a6213d4172886d0f9601641e54023868e00740898491046200142e385eb07b209c441285f50b5616c42da831d0ea215942c285ed072606dc03188430046005c107802b1019015e1a3845708ee007408982310922001402b80fd038a023411d82c106ce0c1c0db874b00c62094198850d0b6214c427a85810b7a0b942b2824106ee125c0b58059084e0f2c11a80930129015e1a3801d022608c424880050b8e17ac1ec8271104a17d42da831d0b0a17b41c9823b06c2008c00b88b700570d1c41285ab0ea2115c107849706c216d42c283930b62159429387fb05f6111412c87ad0812015c0b783b50821008e1a383d9104a16d42c2809f0b6215942db850b0a7217bc2e38113039606dc0d9806303ea07dc3fd85e50bc20b9407b8417015e02fc281815909d20844120401d892208c417780030046))))) (q (q (q (ReplayFast.packedGroup 6 0x1dd42eb86b70d4618cc210874903ee18520b5c1c5046608e431983470855040606780ad010e12440808183096a0c6c32480030d3e1b541d286d28203040431780a7096a18e2080c31b0cc212d4248814f0806000c08040cf819e05ac31d86ab0dea13041d086fa82d7033c13b86aa819f033c0c78319031e0b1c36e80ad031e0b1431a83210dce0d8c2288087092208c421486170fca07dc00b820f05e203a40b5847e858b0b1435280ad003e071436e845106421b9c07e836305e208240df80770132200c27b81850b0619443948410819f033c0c782c780ea1eba077c1f70fc9006600c8796819f033c0c7831901de18a416384c10d4d0b1e31486a109221d1422b80ad010e0e7c19086a90d4603a41b1835b05e2182c10787e503ee005a077c0cf031e0e8419082c70592130431986310c0610343f288df025603bc2d542c98dbe186437487e503ee080400b86530a5a1e6c46f42c7858e130431984290c610b1e36f84290dd1096603987ea819f0ebc0c783190d420c843518429019e182a0ecc3b10c35033e22880ad038a1f940fb8017041e033c0c9885e83ab185442f87e483270d8c178418f832607640568087092208c40c7844f065e096436981d502d5096622780a704b21bec0ea86fe84b3029c227808704b21bcc37886e701d20b2c450877484b3029c228844f087604cc043874b049a0d1c3ba86b504b608d2126c6eb0dd20756096854d0592105409f418f83260764056800303aa1a7c36b86d10d9e03f4056808701d2000c126864b02321e544438019031e1842126c00311be16dc163812d07421b4a0c9c1d9049a10e405682590dae1b4431781930d9d096612c86f50c760ebc3554259815a10ec12c86350c5218cc3a5825b068e1ad212cc1c504b21b9c3ba82c583d607b42114259838a09641d786a30eea0a16091875884b310e41d7864504261a8a126c0ad03b2000c36b86d10c5e1b3c22b81938426064c3254213838a07ac1ed8874832702b434f862f038a007c0c941d9896a075418d814e83ab000c34f81a38da20eac36a4193910e1844091818f815a03c40d981b703ea018c00b84330135054e1d886d4829f12443b080a70e55034e0c2818f029d033e0c2865c815b02b406980cf064e1244118862f02f61b4c227815281a7033c05685f30bc60c8c2f680d30bfe12bc1cc40d38bc60c8418c85f70bea068c03a87a10bf1033e06980ad092208c406784b1000a0c9c18f8760819f02b406780d3064e1b5a069c0ad019e17cc2ff84af0bfa064418c84b10bee17d403a83090369033e056823101a61244195800508a20c7c06740d381a602b42f985fb032612d42fb83190cce17d40d185f907020e5c218838883470d8c1ec845706b617843f281f70402179c2f281a30a59064e23b8491046217f420784ba81a71244118844f01a6054e195800481a702b42f98323075217b2056c00308a2029c06984af0159034e00184510876029c24880ad01a612d40a9817b065a163c331831f0c621d140ed86db0dc60ebc1a383950dba16c41c08565072e0bcc21886b082a710ec21c85ff0bee07641ec8347072a14342d880630aca1afc3aa85f881a70f7c06940ad8bfa0c7c37040a7814e054c0c9841f0922000c21d844f08a21e2425880ad03aa02d410281b3036a049c446831d08be04b441a830083bb0eac31441d58196075418e84c10c5218cc30182d30eda0d243be41d5819618dc37486190fba0c741a486530d4e07a43da40ad8c62130432440a7832607140c88153000610f421c843b08a2111c00b820f04260c6c18e83b10d4603f43a7852f0a6214dc29387130b0a1db424a860b03aa08140ee81b503a6018c05680a683ab07544268644842712440c98153000611442238017041e10ec0e287e90e861cb421b8531105e084a108c3ad0de1054e20f800308a21244118821102a605ac318831d04b20a1425d41538422107c001844f0326124411886490c6e0c7435383ab0de2054c25d42118922084420f8231084e12ea108c193038a000c22784390922102438a41938006093424882c508a2113c29a8017041e064c0c88210858b093420f849107cd0936001849103b2093406941938a6a08440c681930ca605ec3104211802e12c41628335063e1b6c10881df069203dc3d844658ec61f4a1f3c23107cd1096196859887cf0cac25d43df863e192219ac31f0e85084e109870a82d705ac25d424d89820ec42f14211865a1a820ecc3370d79064e00e879081ff03fc0c940ab83d602aa027c013009d038622880e0815707b4055416b896a05aa0cbc381071904ee0f6819682130424262408387ce0f7a025c083009504d60788069012d02ae0f0860703b218fa011c1db0cc60f62001c003096a000c258813b026a008c055800302a7021c0c1831b0df61b7c22b811f05c2120209dc491000602ac09a832b050a17ea09ac003096a000c25880230156000c09a838506520cac35585ed0ef60c6c22b81b70eb2084209ac003063604ec0558023026a054c12683a50dfe0fc408f83130c350936170813b041e0e9400b86ff06fe115c30d874b0791054e1d286e08277000c19583a50bf903b60788069014d02ae09d80ab02a50236076808c82a7008c001849102a61bcc126816b0df1093600183a106521aa20a9c465004604d4001849102a6) (ReplayFast.packedGroup 6 0x191c22c82b3098d029e3ef86528147116c0ac40858f82115c362404d8c7e07ac3d1402b8056013431d81e10c4501360ed811f01560ab2015c1db0fb218ec30181eb00d610d431040198ed60064098400380061d2200cc76b008a05dc04281be8007006418e8019015a021c001803f0056028c0ed84af0646041407080a703f21b34026801680070064191802b01a6028c07080ad038a021c015847703b608c40fc82050f12005c08583f3009a148c29886cd0c260ce4389800300d2205a070c4910289034e069862e805700640158323027900ae00c8323003202b4043802b007e0382015c02b027604f600c831d027900ae015813b86460062015c02b0032038618e80a303b602b409d86cd0d9e013400b81f708521842015c0e1003202b40e28639064600aa09ec4910dae1c1c001413b8922000c3ba870a8057038405181db003209ec0568087038a08d4015862f04e218ca070c491014608c417c40cf8c06080431040b183ee07d430240a386520062026c20f014500660268121009a006405680cf0962047c07084af0a1e005c05886cf0daa04ec36981970716122c00781b0827702a430880fd046204f43ee8888819f013400c84af0276033a058c231014e000c22786f90a9a1f7c058821e8277068c0538003089e130437c40e1815a021c197404d809a006407080d3063218ba070c04d0632006425780ad0032033c223801702a6071405384370fd2186a069c0a7061d033e34f80a70d5101360678019015a01340698017095e0384258863301fa064a070c4af09620714070814f0276063c350414f8dc21bac3bb816b0c3504ee258814f01c3038409d41938c6218cc1b1862904ea18e42b1828d07020e5c2bf87510add034e0fc819301a604ea0c9c4af0962034c070404d819e00640568447009a005a051c2f70a590136051804d0c521a840e284b10d461ddc0b5860a831f064425886a3119614b2026c4af0962063c31886390c660d8c29680fd0099063e25880a3029f053c0b5c2050fc9053e00f81c50196053c1f58242829f064432186e10eee186a051c08701460cba0a2c70b00061b3a070c14f020a000c31786cd0d9e0714070413b89221d14001869e820b053c00186d4814712d40a78003014503861b180fd0f05034e03a81b4819f1e2400c409387ba0f3c2aa408386820b8c286407b82321d7200cc0ad019e0064355807b0dda020c069801701261244118831901c61b5c38a80028127083c07e80870dc604141b185c50b8614e42c2828d0dfe03a404940d381a60b2c07040d389221c1c00180430dad020e00c807b019e02b431d808301a6005c10786ab038a1bb407e8515031d034e31d86ed0d56034c07e85dd0d8a06b41bf86570c3a07a41a4830681c3124438a800301a70c6436b4083815a071400c807b0dda033c0418017020a083c2e28539012714541f9408389221c1c00186d704ea034c37d8381080603842d780930105038613382ff07c61132069c3a90d5501ee00c807b06421b5a03dc0a7096a1bfa00cc0cf0032010c03d409388ea1cc203dc0930032033c056831900f6005c10780d30c6618c40708603025f01cc3aa40d383c2083c13a845702d60e041cb83ff02760714107819301fa0fcc29785330a4e1d4427b85130a5a1eac24b849b025e211c350843d06ce221c00f87ad0c9a22740a2814d0292034a0c9c20f09221c2c39781d482d707140f0820f092219240b582f106c60dc20b5c6a307521ba203dc31904ea01ec1c0839707fe05ac09d823301de12443a181928277115c24880f103da066411f852f0a621d4438d849702761c2a0b5c319041205ac0778603058e06b40df81af0c0905ae05a81ed044e05ac31881ad037e19340d7c077039105ae22b8363113e1dcc1e0407b81de05ac18c84910c92032c03d82330327180c30982c7038a064a03dc1ed033208fc29785310a6614dc38d84f70a261614423807b047218ca03dc457092219243a88497101a07b41a7822f0b26120c1bb86df0d420ecc03d81ae84731a8c00f81ad0b2a22720ccc231038a1ce4070863282d703bc1048319070a066430182c706ea06140b54199819608240f681990472089a0b5c74102d508e60f68429077e18c435085b7003e1a740df42278c6606fc0d680770c9e07260c2816a833312443248231038a1ce40df86290c6618dc1b1826d00ee07241e0416b838a032c12288030a62007c38d86a3077e182a080c1010c6e0ec43534101874a0a6a049c3210033040406780ad010e1244118809302d61b3c08f80fd09761d640748199002e083c11f853309ee1f640db807100c6081c00c809a8333047c3ac86cf01fa06dc031808701d20cbc11c8209044e08fc0cc8533028213dc41d42399052066420d416b8006113c0538087092208c425d832f01d209343a587748127040406780ad02d6005c10781e101261a7c367862f01fa07140c7c23f0a6613dc144857a8127000c21d8457031e0fc43908092831f07143aa86c70c6505ae0b5818f0d3e1b3c317801f01fa07140d6864b030a0fac3c0418f800610ec0e58457031e0fc411987370e4108ce1b08614831f0714319874b068e0f24286812b0e4d05ae104816b0d3e1b3c317801f037e03f40e281ad00ee192c0f58185100505ae22b8003092605ac1c2818f03d607b41ba418f8006)) (q (ReplayFast.packedGroup 6 0x82431684af117e1d2410186590a0206fc299807709ee04d2032c01b0006187c001801b00121fa4381405d83be111c33940538006002400d870300a6122424582ef0462021c2588065016a042c223870500b90196001800900361c0c029848b0fce187a029c01b00061b940048703046218b425884af117e014c246874880a71c0c223848705de021c24782050c3e042c02e831d023a1ab40db82d3001e071c1c786f68037021c004801b038a013e253802f82ca18ea00dc74b094e002436285dd00a60c1410481bf00ee006c22a846f08da00bc42a820b054e12a437f808d01fa013c30e8069026a0d2427a84f70a0e14cc280819f1151013e07e820d041608240df807700121a5c36285dd05c202d444386570a02063429885330a72200c28c84f7009e1f2c0318065036e044c0ad814d039a0524387833b06be134a046c0090107000c316401b810e002410481bf09b601dc00186c50bba12a437f862d01fa024c338820b011a00241048003037e01dc04384db09521bfc31680930ce2083410580fd0d2e1b142ee8231016a221c0418657117218ec28088030a6214cc29b801b0a3213dc2c284e50f960b44075804f02920452049c00904120dfc3d2861d0cae04d438b8500811b18740348135069213d427b85070a66160c280819f069a22a2029c4a700a50156085829d00b9014e00480530dc6072c11884a90dfe015431d83b1063a1aaa02ac7490436020c1e1819b040d014e00b80530956129c00482090dda03f43a480b903ee140430e853300d213dc04f4053801212a425386fe80970d2405d402f88d211c4338401d810e05940df807709b604140eb80b1031a0f5c45340158d6600ba009c4a90c7100260098209002e082c1068009000606f400b845d03c20bbc04380150dde03f41a3847d085616dc2d885b50a7215942c28377059a007437282e10ebe1fcc17980630c3e095c0db88870cb200d431e87df026e09e4148832e803b1bbc1a386c90bbe0c1418e86ad0726132c2be82731086146c031825b0eaa1bda00ac0030d321b242ef801708ba078418d86e505c21fcc30f88870cb2020c31e81c5030a12d402987008013004c00b820d0416082425581bf00ee00240e2804b020a12a400a888700aa21fc30a4015838a11740f0801d10fe064435b86910bae193c36d83d705c20052025c1c5037e01dc22e84a90096055c443805510fe08944494055820a186a025c01d10fe0c741d886a2803b11740f086eb0caa0d1c38f8034801306fc03b8017095611740f080550012023400e86310c66180c034875e803b021c22e81e102ca046408281b70c2a1c44309400982ae06fc03b81e10462021c00e84a9036606dc10080630196042c0048093009618cc315860306620c4444284f505ae0da404a404b863a086c025819d043a0b7415c829f02a9024e04386390c3605940824055802e12ac22e81e108ee08c402a8093011b02d404680830c6218cc315840d0b921d7c07e8347031a0f5c031847d036e16dc2da81130a3a16140b180fb05a2070a046c4a9010618e202ac01708ba078423b8231095201540468093840e1d22046c0830c6603f41a3847d0b6a16143e98160810701c43f540558c721c1408e8313040d014e1eb801588f600543b34035838a21ba00ac45d03c211ec2d885650b6e147407c808d09ba00d40af801510ad00d622e814d029203ac041401380260b0401a86b701fa014c30681ed00d2034a029c0350d6e0a5c14a8293007600e401b81f700a60fdc2e5405381fa1f842c0871b068e0b040f580d30906018c1ed81b9024e1aea01ac00309561b22009c01303d607b4070402f8d1e17543b7402d86a20512009c01301fa03c40ac401586a20ad41794013839608240018087002a014c0e280ab00d20d4c016833101a613d42c080dd06ee06fc03b8095002601543db817102da00bc31381650d3100be1a98069066216041bb84f5012a01542b680d3005e0b843af835f0a1210e4049881509b209fc010402f80d2000c01783dd079e00d4051833c806b16dc2d8850b0aca105c3fd88430f8a03042828092805f0d4c03484830a1216c42d9844104a6110c171856509c609cc1558298805b021c001801500a60714055823706a601a40e58575014a0f5c24185b70a1602ec05f80d5005a00bc3db80d506a6120c2d984e70b621594034850905f6030401a854b0a05029636580a481571d240e581f70256059430f4035806a05c4217828105b1014e0a7835300d2014c0a781cb000605a408280d90155053e00a8153029e0f5c32f815980061d240fb861f095618520a7c003029d054e00a8003031a053e09e8748828b0f74241413d83ee187c254861a814b1bbc25a8700802b000c0438015038a069c32c81650c41005610480e1014a14c400a81690489029603480030662029200ac01501c102961a985070e3602ec0e780a508aa1e9409dc5770c9d00561a98069002a014e12285310e261c6c3fc81ce802b041400a835300d204ec2db85b109a2142c2b2809b017e0bec02982b5115104ee082801506a601a40e784830ff215a4268850b013602fc02982b7115104161e3844107f902ae1a98069043214ac05584f5108e026c02984e881c302c43a440d386621604132408381060ac43b740ad816206d2055c71b01461c4c23e848306de) (q (ReplayFast.packedGroup 6 0x19fc17082f30aca16c401983d1106d024e1d78624811b129c002c005063e1ae2019c061021e15cc019806183b6018411d865b03ce11cc304403388f6120c22e834f0066196a030c64108ee07bc020803387d21822010c3d703de120a00dc0f306a601a433c867500b615b427a858106ee1ca400d85690aca142c2d8804b017e21c41df80a3090611f406b8051055e10e422084590aaa14fc27085050ab215e4057827300c200cc04a830b07ae008200dc06906a60bec07987f908fa16dc28580bf00b616041bb80510e52012c06b85b10eda01742ae801a80f715042ad401b8cfe03cc2c0872906ba0d4c1bb84f500d2006c03b809505060c7433b401b8cfe095c221844505be0ddc33c8317063a05cc33b82d304b60a0c3438683012a0e04439838d0c82044c0e0801b01a204a40a184c880b71c4c38d859680b3085c0e980d70931015e1ed818680ab0cb4258847710d6107c18f84a704ea0014201864880a7000c36c80090c01013610a81d102de125a00ec00309661902008c6830d12190432d83db0e19002e1918073003a013418182e904ea01cc0db801d009a0c0c09381b500160bac17481f709560c9c00880c709b608b4059404d80e614a2022c11707b6084c01a843f0a62162c1c34041809a1a2432081e50cb5007617e835706aa01cc152846d00aa11341dd87eb06320c9c3b58131008a08ac00e401180a60bac225825900e60fb407781b5036e1dac1028201018a030c0088041021a037c1ac40418082016c098815108260fe415d837b0549015623688ce80a701cc0da81b7018a0fea00ec4a509560daa009c4a700a601ec318863b00aa005c22e81e10b9218ac00e801302ae015c25586030c66032c1a78521085616dc2da83650a7213442c283f310da0ddc104820b00b206fc0ca80770fa61cea03dc3190039015e05a80cf0fc90156009815703ea102a029c01d00f6004a017c34f0fa5007600980090c5e00740318119036d007600486d70c5e004c004868d0ba61abc24884a9023222ac36a8759002e221c3088733069e007442985310e36148200ec0f1041208340df8077012e13d427b85070e3614cc17382448027004c25384ab095200bc30186210c7618cc00e8638805f0484017404f87a2068200ec1e9003900be25380130012184432581e909221b5c25487330daa00761a783d7003a1402009c4a70026195c31084a90caa00bc32883d10026195c0048621005e194432584ab0c9e03f425486550c421f943a581ab0b6e14e41cf823f0412029a009c04f0c76014c31a83db03d6002431780ef002e12ac22e86330f7a06340094053801204bc317404f809e00bc25488130dfe0f4c37a404f84b2002436b84a9001207ac11886d5111212ac36787bd08ba0dfc00b402f823e0c4a010c27f05b5006e06683ca80131d2c0018087003600240e2863d01d200fc38086ad09820e9437e40098036000c02786ef005e1c04010863d07621ab407e8009047e14c438980530e060c7437282e10fd21db430f40538036000c0178701004218f40c88009009e1bbc07e823f0a620d1c43f8331114e19cc031806900a50086001801b009e1bbc01787010266015438180210152187a010c0fd001208fc29b858505a214cc27b85310e26141c297800300361a6436480690692012c05f8757013613b407f87d305f61fe4199802106d2135426e853b0a7e00cc1308379079a051c20283b680ab006c1188056809f006c001802f0e02013c31e83b106521ab2027c01b0006021c0c183290dfa006c00186ad005e0e94380402f805e006c00186e505c212d437780fd001212bc11f87030a621c8438983310eda1174031861f0ace19ca017c003003600bc31e8003003612d437780fd001212bc11f8703063a14cc29b83470e421ab427b85130b0a02341bb845908b6007c44e8099059e036c0c0402f8006006c25a86ef01fa107c00484af047e1c0c29887210662117403180690ce604f4048401d8e3a120a00dc087003a05940e2801b095218e42558633009e01a4078800906220cc4298842d04810076004801b01e201a425584a9003a02d400182ef0462021c04f84c1094e22fc02a802f01261e7204fc09f015612ac00d827906920024078806905de021c11f85310a6614dc197871309ee161417d809b02060dda055c009003603c403484a9013e00741a48003063a129c45f823f08ca1aaa052c3d1114d027e001801b00d203c4004801d0c59024e03b819101d902363b2823e80cb0e84373405d80d20e0a017c63b003b0d4c11f801d0aae14c200ec24f047d006e0048087003607142538165095612a401786030c6610341bf863901fa005c22e827c8037129c00d801d09521bfc0d481b7024e0eb437a401d803618ec0d487ea8037002400d801d0956185406584a9068e1c8411f861b08ba14c40c880170662229c031805387ae02b200ec009095612a41bf801708ba1c8444986eb07ae22b426f401b8012006c30184a90c36014c18284ab0c2a032c1a3872108aa117400b82290039014e254861b00121efc255861501960d1c3e687d2803700243f381f7002e117439084a90956217c375818d07ae08f438e81aa8013014c001800900361c0c02e806480a7014c18280030012006c38182ef010e02340e2863d007e12c4197408d80ca000c004801b0e06) (ReplayFast.packedGroup 6 0x1c0c0408064821f1f3c34540658c3e1a2c1a1867b02661d3408780650cb1043e3e8860100420f5c2d881a10aca1ab43e8860106460c7436c805d0dc9038e3dc81f10e8d03861d5869e81bf0e7c067405781d2040413a4015802a015a06ec0150795000600a80008173005425f4085802a14fa02fc0150aa900f600a803c808700542a8403b802a078a01cc01504a900de2f280090c81005606e86c5002a1abc06f83470fee1604389871b006e10e421d847d10561fea01bc0150d5e037436280e300be17ba00ac3230d3603743628297052a0a4c01d8039006e005418c8275064e17bc07080430c560ea41d78859014602e405340438bde0374362808500860e8435d401586460a5c14a8293007600e401b810f10b2005405183190d6609d422880a70d9203b424f844c802b0a5c14a8293007600e401b84530029043e191869b07561b0414b8295052600ec01c8037021e005618c8014821f114425486c881bf040c07580de81bb037425386c881bb12cc06e40d9895a0362026c463009901662318058808b07ac022403583d600d2049c087012504361b684ba82170db40854025896a0092082c32b0049040e25c802482030c6c01240ff8642009207cc4b1004903ae255802481cb046c05640e181c2009416082c30a9214443a88583083203943f040b9803e0afc15e83b1050e1b0412b8431017103a61948024810b11dc04280e30d5d021616082bf06321acc042830d00ee035a042c0e1004a15ac39a857f0b7e1f8404280e581fa1b24256867881c70384012847700120d1c33c87f7095a15fc36487510109017e16082bf057a0c9c18f832b0d5e1acc012834705c2017a070c4ab0972037e36480dd800619e205dc0a701760ee405c40cd878a02b2041c3c50b8101960ab81fb081501262c780d2804b00942fb85a1004a17dc09386e700920cb41d586a280930fbc36580ea804b020c03286cf00121a0402486e7004a1d240f881fd002e185443c8257024e036a012c0650d9e00243408709074e0092024c0650d9e002434080830092115c337404980ca1b3c004868101060fbc1e880dd00ca1b3c012808300921b6c18e80e2804b019436780090d02020c31984cd0c2a19ec1f784ad08ae009437380df07a20c7402486da804b020c03286cf001218cc012867b08ae0fbc34084cd0c2a047c06680db04ae0152012c0650d9e0024340863301c21b9c08f87d9004a1e82070c0650d9e0024340839f0e1101261a9804900b9037e37786cf00121a0404186a3096e037c375406581ca0c8c35180e100c9039607480e50e0a1a0412380ce81d7000c37740e981c21b9c074863281c30c64191827501c2028c05380eb01df1134076c1270ed103ae24f83bd0dde0364001868081c3010c07040e5810e000c04986ee81c30c8c07286a281070384041868081d30c8c071c3af0d45024e099809281c31f3c37640df88ae0f4412d805501bb185442d889481b7028c1c640d9896e02ea00cc3910031004e0bd801281af087c00940d581c6004a069c403002503461c88460819f1f7c00940cd87ca004a065c13f0025031e2a68012818b130400940c3872205ca05dc179002502e62d7801281670e7400940b18ffa004a056c38b002502ae096801281530e6c00940a7872e004a051c3810025025e22e8096813f1b0c3e94099868e1e2a017c0f7005d025e0f282a2812b01d40d84081823a1ee2020c5650081013e0ff866280271d2400986e9097212ac04c401383b60db400986d3012e07c40fe81ff03f619b430c86fb0ca611741a48095096e1be401085b10aca013c35388850bf60c7c36f82e10ebe020403187a10de102561b684b70df200842d885650202013e196831d106617ea009c01303fe1a1400184a70df9004e04f861903b61bec04a813306461a9c03785fb00861bc402786f9096e03a40098684813f002c0fe80998dfa000c34240958df6076c04a868503fa07ec30c865301320c9c2fd409981320f5c0d083230d4d026634284b70df1025631b86fb03b6000c37e83270bf602640e280030dfa002c30c81910129025e34280030dfa025c04cc4a90df1025e00485fb012e1f441088636812f002412885fa812b0d3c07b8245114e14c41e883d70e361bc43298521035a19b2009c00300261bf2049c165002502361d5801080af0df401680a30aa100861a7802080ab0d4c23c85b500d2133c17d40418b061cfa008c0050bd221ac1f7883f00220a140208609003619f4079834f08ae10ac1b180548083221c008c86b0c8200440ed81ef0fce1822008c0050bd20044320883f07de21ac02080ef0c120d3c07980610d061e342da85850e7e015618c867e808300142f4801107de21ac33e8749003600a60fb860880231d2434384af0082190441f83ef10d6004433e832300c219dc341878d0632015433f40118d0e12bc10380410c8220fc435845707de0d1c01980110cfe16c418e85650cee0f5434187c70052015a008c687095e0104435801108fa01841a3867c80c301d43aa40558b561d442c9820907421a143ef809280670fbc138883e800b0014193867c800b001401980550d1100ce195831f0d02018433f82710d160cb413a8677000a20fc1d2868507020e5c25185a9037d001619686830cee00141d58822800b19dc12d8681000a02343448347063e)))) (q (q (ReplayFast.packedGroup 6 0xb9403382f4801702dc07c81430016014c00c80470056048a011c041103900660a180b70016014c07c85f3027204fc09585ff0c02038c00385f9075a178a005c143026a018c05b80f9095a129c2548033001600bc00c85f30bfe01c401185e102020d1c22e80990ebe16d42fa8585025a0cda00cc0b701f2002407e86d70c5e05d40e28611069e07b4150809f014a14c434f86d10e36049418e848300320332017c0b701f204ac33e802b81060462005c13500c602dc07c813d0016076c026802b0126020c33e402b802e059409985f30bfe00bc22e85f90ebe00ac18e85f4828701b409a41418006042209fc1390bfa04ec25480528277004425b803281230244368402f8bfe00bc2f0402b8bc617b425483ab0055020e0ed8083009a1a2400d860880b301640dc40a7893e029a052c191014903e607580f8823301640d9409181221a0a07cc0f90203046400b40f9826a03e400187ed01f2000c03282ef0212014a07cc135020603e4002812b0d120694304813b10e216c42b2805d020219fa09dc10300ea048a09ac059036d048e029867c80171f6c0054119834e002a071c867001503760ab8188813b055c10340598246002a026c201001500ce36a86ff013a04ec38081350066038c00b875510ce002c0f282710dc20c743548347104a16d42c285ab0ea2149c22b806f0c72018c286844508760b9402c804d0ea607f430d80dd063e17f206ec01f006e046416a80dc8067000c37980e3002e04fc354831d0dc200cc0ed81e7068a06d209fc06f075e18e209dc4ad0daa1a1c00485fd04a21a1c00485fd0de601bc31c83af065a1aa204ec0eb020604d2037c13b00571a1c09a80930bfa00ac03786d4805704ec09a8687012617f4009813b026a1a1c04985fd065a0c7c09d813501d61b84170813f068e1aa41d086f30056027417a402b827e04ec09a80eb0dc2107435483a10de609b417083470d0e024c2fe81330ac215942b585b1061601dc015845d0f3a005a015c477039e00ac23e413f82761a1c00188be827704fc0a08087099a04ec30d4141824219aa09fc0270bf904ee2fe800910d61a1c081874d027615942d88871077e005c0f7813d9156002a09dc5fd00d20024343810310d60d1c02e82fb0dc2095c18e86a90f921bcc08f838f03660f140ed828105d904e625384b30c02000c2f44125824a002a023c0470015020e101800a805f17a4041802f0281020e2f4834f03da17cc09e85ed0272178c09f85fd027604b4169818d0b0207cc005808306dd04e62f48139028317f409fc0030952180209ec5e90006180409e85e3027212a42fe413d8be60d3c001860103da0c742fa82e10952047c2fe813b02fa06340a0800b051e22ac41385e7078a117445b87f4805f00bc072c3230bd900be2f481390bc600bc0c6800b05a607cc1e283a501c900be1a780f703da091409d85310a6e17cc38d8585090600841e2800b104e098c01785ec827317a40c8813b027217ca09dc1ed01ee0914298871b0042002c1a78483078a1c4c43881cf002e11040928435103e0e3a09cc5e903da03dc0c882450a621c6c01080b6826f00a40da41358e02000c008413188ae03cc1b1854e825f076430540b7825e002a048c0090bf1022e13d807f064617d400486cc8087010c06284530c3a009c2ff8231095a040c435870301e60d8c1d286ab007e0c8c36b82e100d20e7c41686f500ee1f6412381be808708c405a808b002e07f443587d90085001e00384b70bf9001e04881fd0bc2001c05b85f8812304c42fa8091063a01c42f685e10756001c2fc413185c209c413781db0aca1fec0318090816f0d1c22b83d1075611e42f685b10b6a0c742b285850bea0b841388363016e1ca2003c11f0f72005c0f382710bea0c7425b85ed036617f41258141074a001c06d409f838a03f404f412f82461d72095c0050bd1027e0c8809e82530d1c0b340bb814602ea08ec3b9014d023e047854482370d1c23c40958146029a03ec34f01ee229a021c4cd020612cc30e845d0c2e01f402184ad0c3d010e22e804303b613f42d58751012a044610480de812b164c18c8612808704cc021407d8c2e0f443088347075611e43df85ab0b6216d43e8856b0aca161425685e11102187a021c111012900de1a787f0803b116422d804280171d2c08d801d0cae04bc095808700fa00dc086864b0016046c32a807d0c8204bc095811d0c42151c29b8585010e00dc32580fd0fa60c8c322400b80160d3c302407d80fa192c08d86550646191409480c5026101f600e8657095a196422b812f068e09c423e864d0b6a161403e811b0caa007432b812f0256220c42e41318762188200ec477003904be0818641000604ea095c11b0caa04bc32283ab025504be19685e4825b03dc3e9412b8ca209442f2401d8cae007444b4129896e1672058c2e106c602c208ec0030126196208dc4a9096e19640018640823303cc2cf83be822f025c00b411581561daa006c0ab037a088c1f0800d1021042631e832d04a21e4a050c6130c3e09c430e4027823a009a03fc32d0e49009e03f83e10492009c09c81bb00da042203fc1bf00fe0284006814080b70d4c02d403b831605fc01d4029822a07c40144115914a196a087c1f903fe196a040c63d00cb04743e8860100ca00243ae86d880cb1a2c266868b021e) (q (ReplayFast.packedGroup 6 0x1b4200ac01f0de608c434985d908ee204c04e81f305a60052014c1210c69006e00f86f3003618d4014823101220ec4018c3230d49006e118801b0fd500a63e88635003e109200dc06b00e6024200cc073009a0162008c0090031001604b802100e604da000c0110002019c18c832304ea03fc002801f011e189400f80ab019e029c04980b2802300440008067064602c2002c00100ce00440028449064619dc1d280a301dd0016002808d0d0500160008067064619da000c0010e9200e4002803501aa015c008812b0e920014420868903b6002c1eb80490b6a161407d83470b6215942ae85b70a3a00a422e80390002007c33a85cf0c4a021c047831d0cfe0b84179825701b6044c3c3815d056a00c2002c057000200e43a4812b00160014177807100361a24040811f091602b2040c0050d1207e43f740578072000402b40398d0600441d5868300220eb40008677000a189418e8114800300043a4401b83de006a000c0b5063a19fc17080d103b604ac05b80b504f6002c00885cf01721a241eb83470092006c2d585b10b6616d4014856b0aca161422e87fb0aba0bcc01c800101020d7c044849c807319fc17083d7009216c42b287fb00c60d1c179825d0d060e9c3d086248003000401c814d0802138a05cc553025602dc00884070172076c05d867f06c609c4344802d021e0d24079846306e61dcc44f40bb863a02d205cc01101720e9c31240b980221f643bf40b7802203a405840b5802202c61d28676813b02d404e4071816a042a026c04d00e102be0fe807080d701ac03840a789220432029c0eb00a5024e251805280fb07b403e401b8012006a01dc3490075022e18e808a810b00643d94079803e01ba033c0190cf9019600f85fc80bf007c34a403b80d203cc05f403583ee01c2016c20500e1006600187330016000c2f8801f0daa006438d802100e20dfc08b4019803218bc00f86d50a6200d41d885f3065a1a7a00cc0190006014c04985f3003e1b541eb832d0d3e0b4c0f9807100d61e8200cc6d1003e1b54070800300a600643178093065a17ca00cc01f00ca1b5200ac1ef03960d1c17080f7002a16dc2d885b50a3a15942c282f305ea00643ab8377067e018c1b282a904c214f42a080b9097a00ec1e7814b116a057200ac0f703de0d1c170807900420df400a802d0a82017c04285050ab2029c2b485650a16160c3ab837706ca0b6c02880bf017a019c05740a784c20bca04dc0f300d20154083825709ea160404d80e7006d029600f85988083010434440a1805e19da047c7790ced021e0c280dd0d0d01fe00f802a80e701cc03840758e92005e00b862f003e00ac191862900ea06dc1d581270c6901de2568052802f005c03b81030c4901de00481050bc5005e00b862900ee1894004832d0bc501de00b862903b6007c03f863b001600ac1eb8347090616c42b281fd00e20cb42f1805d0515005e0ed801f00fe18ec005802b07ae0b4c03b862503fa01c417685e3095a005a03bc01f00560eac31a82d3068e002c00485e30b1e01da03fc1ff0c4a000c027c4a700a501261a38482802f014c001801f002e1a1c04782ef016d005e02980170006021c027812a802f01240478053020a005c1d5807e802f021c001812b002e0cb435583b1008618ea00bc00b04e207940f780a5002d012604782ef003e014c196831f020a028400580b70176031402484070162027c053889f07ae04a42de40c58d4a1b7437a82d306c6115c1a383d70b3502ee02780a0816f013c01940b180a6115c04f40a7874a01fa052c3e900e1028602980030009027e1d286aa812b0eb437f408f80a6000c193867d011e009c317408f864e007c196869f0daa0e940248065875a1b42029c06500a604243004053810e023c33d80530646019431e801f012a1c02047c08f0d16019431e808700a6007c38083230129023e041801f0e02002c259870307ae07bc01081a10b621ab42b2808f06461b6204cc3d703de068204ac3b10d59023e00581ef003e1c041eb805d0dca040c0d0831d0d59020e432807081030d7c427407180e2187425984a7011d01c60418617012a028c04080710c2203b433380a7089901c604084ad0c12007c038860300121784196812e8103020c30b809500ae028c00f861b00160f5c03886030c3e115c0408611023616ac0588613063a04ba040c01f0cce020202bc01f01d6015c0694095803e186c03883a70c05023e30f80030c11020e00f861b00e20eb4301408184d202ea038c0c5003e186c27c8083020601c4259861c80e3020c118811f012a1844047808100e10256041811f003e199c04a83230cc9025605180d9023a02b2047c083095a187c00f861b08ee047c1a380a104e2209418f87bf0b6216d42f082d30a2215942c287d3074a034c06d826b04ae023a041c01f0c361824001861f0126178418f8105065a0c9c253860b04ea184430e82d3068e002c03bc1eb031a0f5c24185b3074a139c235809480e300a40d9402583de04c200fc41f003e12dc008401f801612a403880030c020094257870300a60c8c35681eb01fa000c032863d038a007c01a8185100614cc03b84f70a26226c3e1408183ca002a038c4b700e212a420f801100060202038c1330952107c25b8141002101062ff80090dad00be2f680090d3d00ae03786388033) (ReplayFast.packedGroup 5 0xe3400240098012098200cc061000900560938004801b0f5c0d04009870a00160028009008e000e0018000800b005400c83ad0012000c00081030032002400d80750006003400e8327000a16ac3a88027074a008a013c009002a037c104859306321a8200ec019002a0eac00c80090036115c03a80030002003400a83d30d3e046c2d585b10b6a15ac3a885650b0a009c2f680df1102082411086a10b0e035c05580c7062a032c054401b8012000c000810300ea0074193801b00470c6408a401b8012000c000800d00ea006c011401d801201d40018001001a021400e802391821aaa00ec009003201d40018001002a12cc02186e3063e17fc3d480af0769006e1d280188027008c371400d803200541d680090006000403a80130019006600f806f003211dc019832300350066004800310d5002603b8008802f007c37f4013802a007c1d1839f005500260008013001607a402980f700120054027801d00f20f4c0c68019002e16dc29c811104810076027801300a603dc0058009002a007403c83d3031a00a4191806680530bbc020803f0cbd00763e880088027004c01687050011004e00480790002002c0048053002a004c00e80730fd500760c683d300ce01040f58049075616dc0178539007e04441fa40138012004c00a401987561aaa009c39f0025005e1a781ed0905002602780750012005400f80948013005c029801500020714004800b030a0f6c03e4009802e000402981c501fa002400a8019042606141ed81eb075a0114453805f069600741d7825e8033002400c4017805200c400b85e2806300a400a803100ca0eac072403180520c94052402980ea00541d6801f0065005e00b877080330064033401b802a02940ee802a802b00543418103002a1a0c01480af003601cc0da401b802a1a0c368807700361bd40188635003e002c40986f308ae046c2d585b10b6a15ac2b2858507621a94196831d0bf2220436e402980361bd400f86f3001600c431a80210b6215941d886a5065a17e419186d100ba00a2018c00b00361bd400a86830e0a076c0578035064e17e407f801f10261bcc0d08030806b006c37a80150d0602bc0ed801f0016204c37986d1007200d42fc832d063e031403b4039802a040c3414035803e1bcc0d085090d4a0b84014c31d0db9006e00a87cf0d05005600d800b002a1b7418f801f0de6000c0f485f9009e014c37a881303420c7435240158016007c379818d0006006c0f48029002a17e407882450a621c6c029801b0016007c37980030042013c37a4029846200542fc8091038a00a200ac00b0006006c082806d036a013c37a8015064e))) (q (ReplayFast.packedGroup 3 0x4ec0038014802f003c04f801680270ea400740098f9e040c1968083001217fc19186d700d20d24079831d002601da004c00f003e020c13d834f00160c7406180770646115c019840700420f5c2d58751113e1b342fa809b001200fc03a4009801e01a40f7834f074e0efc02d85b70b6216042858565006e00ec17d82ab00a2008a003c00b004207bc1eb85ab0b6e16d43a8850b0b0a00242f68007076201d2004c34901ea115c03480f3079201540d083c105a2012c21d80090ba20d9c29e84ff007a032406040158dae1a7c04c85f2801f005400e81b7001e006a011c2db00f60022002c2510009007605180048037) (q (ReplayFast.packedGroup 2 0x40088065001607ac1eb80490b62159400480630ff60b840454009801e000400c801100ca1fac1d385e28003001c00040038006001e0818077000a001c00484b3002d001e0078007001a0e94032400d8106011c0f7800d002601fa003c009000e0c6404180470bda00943504007810611dc02380090462) (ReplayFast.packedGroup 1 0xa000400180528003001c00c800100120102000c0010032004409c4009800e003c00080190022019400483a501410026003801900ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478313 : (runProg 6 (evenMask 217) (s2478313,get4 s2478313 0) p2478313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  intro h44 h52 h58 h60 h64 h66 h90 h91 h92 h122 h124
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u128 := (R u124 (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478313 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u90 Z1543 90),Z2807,Z3959⟩,⟨(R u91 Z529 91),(R u52 Z1830 52),(R Z3183 u58 58),Z4072⟩,⟨Z779,(R u108 Z2158 108),Z3443,Z4164⟩,⟨Z1187,(R u121 Z2516 121),Z3759,Z1187⟩⟩,⟨⟨(R Z164 u2 2),(R u91 Z1584 91),(R u52 Z2860 52),Z3980⟩,⟨(R u108 Z581 108),(R u101 Z1895 101),(R u128 Z3241 128),Z4106⟩,⟨(R u66 Z906 66),(R u124 (R u108 Z2261 108) 124),Z3582,(R u66 Z906 66)⟩,⟨Z1225,(R u52 Z2650 52),Z3833,Z1225⟩⟩,⟨⟨(R u71 Z321 71),(R Z1630 u64 64),(R u57 Z2924 57),Z4002⟩,⟨Z690,(R u37 (R u7 Z1973 7) 37),Z3319,Z4124⟩,⟨(R (R Z1022 u92 92) u116 116),Z2335,Z3635,(R (R Z1022 u92 92) u116 116)⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R u101 Z2745 101),Z3884,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u1 Z398 1),(R Z1735 u2 2),(R u57 Z3117 57),Z4054⟩,⟨(R u71 Z739 71),(R u57 Z2067 57),Z3380,Z4143⟩,⟨Z1101,Z2385,Z3707,Z1101⟩,⟨Z1504,Z2783,Z3939,Z1504⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z1553,Z2815,Z3965⟩,⟨Z547,(R u108 Z1846 108),(R u128 Z3198 128),Z4077⟩,⟨Z801,(R Z2193 u44 44),Z3454,Z801⟩,⟨Z1195,(R (R Z2588 u116 116) u122 122),Z3764,Z1195⟩⟩,⟨⟨Z186,(R u91 Z1592 91),(R u52 Z2871 52),Z3987⟩,⟨Z605,(R u37 Z1906 37),(R u128 (R u124 Z3295 124) 128),Z4110⟩,⟨Z917,(R u124 (R u108 Z2266 108) 124),Z3596,Z917⟩,⟨Z1230,(R u52 Z2657 52),Z3868,Z1230⟩⟩,⟨⟨(R u71 Z332 71),(R u128 Z1641 128),(R u121 Z2939 121),Z4007⟩,⟨Z702,(R u101 (R u71 Z1999 71) 101),Z3327,Z4130⟩,⟨Z1028,Z2342,Z3652,Z1028⟩,⟨(R (R (R Z1418 u26 26) u27 27) u60 60),Z2757,Z3899,(R (R (R Z1418 u26 26) u27 27) u60 60)⟩⟩,⟨⟨Z453,(R u66 Z1758 66),(R u121 Z3132 121),Z4058⟩,⟨(R u71 Z751 71),(R u121 Z2093 121),Z3386,Z4148⟩,⟨(R u7 Z1137 7),Z2408,Z3715,(R u7 Z1137 7)⟩,⟨Z1514,Z2791,Z3945,Z1514⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z1562,Z2829,Z3971⟩,⟨Z558,(R Z1867 u116 116),Z3211,Z4089⟩,⟨Z833,(R u108 Z2200 108),Z3481,Z833⟩,⟨Z1200,Z2594,Z3787,Z1200⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z1606,(R u128 Z2887 128),Z3991⟩,⟨Z628,(R u37 Z1910 37),(R u128 (R u124 Z3302 124) 128),Z4115⟩,⟨(R (R Z966 u67 67) u81 81),Z2276,Z3615,(R (R Z966 u67 67) u81 81)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u52 Z2666 52),Z3876,(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩⟩,⟨⟨(R u7 Z338 7),(R u37 (R u1 Z1672 1) 37),(R u57 Z3011 57),Z4011⟩,⟨(R u7 Z714 7),Z2025,Z3339,Z4134⟩,⟨(R (R Z1070 u69 69) u81 81),Z2346,Z3665,(R (R Z1070 u69 69) u81 81)⟩,⟨Z1469,Z2764,Z3915,Z1469⟩⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z1788,(R u121 Z3144 121),Z4063⟩,⟨Z770,Z2135,Z3427,Z4153⟩,⟨(R u7 Z1149 7),(R (R Z2456 u44 44) u64 64),Z3722,(R u7 Z1149 7)⟩,⟨(R u90 Z1527 90),Z2795,Z3950,(R u90 Z1527 90)⟩⟩⟩,⟨⟨⟨Z141,(R Z1579 u27 27),Z2850,Z3975⟩,⟨(R Z571 u44 44),(R u37 (R Z1888 u5 5) 37),(R Z3234 u64 64),Z4101⟩,⟨(R u90 Z901 90),(R u124 (R u108 Z2252 108) 124),Z3528,(R u90 Z901 90)⟩,⟨Z1215,(R (R Z2642 u116 116) u123 123),Z3823,Z1215⟩⟩,⟨⟨(R u7 Z315 7),Z1612,(R u57 Z2919 57),Z3995⟩,⟨Z668,(R u101 Z1934 101),(R u128 (R u124 Z3309 124) 128),Z4119⟩,⟨(R Z1017 u92 92),Z2329,Z3619,(R Z1017 u92 92)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u101 Z2729 101),Z3880,(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z1723,(R u57 Z3110 57),Z4016⟩,⟨(R u7 Z722 7),Z2033,Z3359,Z4139⟩,⟨Z1088,Z2378,Z3690,Z1088⟩,⟨(R Z1499 u89 89),Z2770,Z3927,(R Z1499 u89 89)⟩⟩,⟨⟨Z500,(R (R Z1817 u67 67) u97 97),(R (R Z3179 u58 58) u64 64),Z4068⟩,⟨Z775,(R Z2142 u58 58),Z3436,Z4158⟩,⟨(R u71 Z1174 71),(R u57 Z2493 57),Z3752,(R u71 Z1174 71)⟩,⟨(R u90 Z1533 90),Z2801,Z3954,(R u90 Z1533 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u90 Z1544 90),Z2808,Z3960⟩,⟨(R u91 Z538 91),Z1831,(R (R Z3184 u58 58) u64 64),Z4073⟩,⟨Z787,(R Z2168 u122 122),Z3446,Z4167⟩,⟨Z1191,(R u121 Z2525 121),Z3760,Z1191⟩⟩,⟨⟨(R u66 Z179 66),(R u91 Z1585 91),Z2862,Z3983⟩,⟨(R Z593 u92 92),(R u101 Z1896 101),(R u128 Z3246 128),Z4107⟩,⟨(R u90 (R u66 Z907 66) 90),(R u124 (R u108 Z2263 108) 124),Z3583,(R u90 (R u66 Z907 66) 90)⟩,⟨Z1226,(R u52 Z2651 52),Z3854,Z1226⟩⟩,⟨⟨(R u71 Z322 71),(R Z1631 u64 64),(R u57 Z2926 57),Z4003⟩,⟨Z692,(R u37 (R u7 Z1974 7) 37),Z3321,Z4125⟩,⟨Z1024,Z2339,Z3645,Z1024⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z2748,Z3885,(R (R (R u91 Z1392 91) u92 92) u123 123)⟩⟩,⟨⟨Z440,Z1752,(R u57 Z3118 57),Z4055⟩,⟨(R u71 Z742 71),(R u57 Z2070 57),Z3382,Z4145⟩,⟨Z1102,Z2388,Z3708,Z1102⟩,⟨Z1508,Z2784,Z3940,Z1508⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z1555,Z2817,Z3968⟩,⟨Z549,(R u108 Z1849 108),(R u128 Z3199 128),Z4078⟩,⟨Z807,(R Z2194 u44 44),Z3458,Z807⟩,⟨Z1196,(R (R Z2589 u116 116) u122 122),Z3776,Z1196⟩⟩,⟨⟨Z247,(R u91 Z1597 91),Z2875,Z3988⟩,⟨Z609,(R u37 Z1907 37),(R u128 (R u124 Z3296 124) 128),Z4112⟩,⟨(R u91 Z948 91),(R u124 (R u108 Z2268 108) 124),Z3610,(R u91 Z948 91)⟩,⟨Z1232,(R u52 Z2659 52),Z3873,Z1232⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u128 Z1647 128),(R u121 Z2942 121),Z4008⟩,⟨Z705,(R u101 (R u71 Z2000 71) 101),Z3328,Z4131⟩,⟨Z1030,Z2343,Z3654,Z1030⟩,⟨Z1447,Z2758,Z3901,Z1447⟩⟩,⟨⟨(R u90 Z478 90),Z1765,(R u121 Z3138 121),Z4059⟩,⟨Z758,(R u121 Z2096 121),Z3390,Z4149⟩,⟨(R u7 Z1139 7),Z2430,Z3716,(R u7 Z1139 7)⟩,⟨Z1515,Z2792,Z3946,Z1515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1563,Z2837,Z3972⟩,⟨Z560,(R u37 Z1873 37),Z3230,Z4091⟩,⟨Z864,(R u108 Z2203 108),Z3510,Z864⟩,⟨Z1202,Z2620,Z3801,Z1202⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1607,(R u128 Z2894 128),Z3992⟩,⟨(R (R Z651 u69 69) u73 73),(R u37 Z1911 37),(R u128 (R u124 Z3303 124) 128),Z4116⟩,⟨Z970,(R u37 Z2291 37),Z3616,Z970⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u37 Z2703 37),Z3877,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R u37 (R u1 Z1677 1) 37),(R u57 Z3013 57),Z4012⟩,⟨(R u7 Z716 7),Z2028,Z3351,Z4135⟩,⟨(R (R Z1072 u69 69) u81 81),Z2348,Z3666,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1470,Z2766,Z3921,Z1470⟩⟩,⟨⟨(R u90 Z485 90),Z1791,(R u121 Z3149 121),Z4064⟩,⟨Z771,(R (R Z2138 u44 44) u58 58),Z3432,Z4154⟩,⟨(R u71 Z1163 71),(R (R Z2458 u44 44) u64 64),Z3724,(R u71 Z1163 71)⟩,⟨Z1529,Z2796,Z3951,Z1529⟩⟩⟩,⟨⟨⟨Z158,(R u91 Z1580 91),Z2855,Z3976⟩,⟨(R Z572 u44 44),(R u101 Z1889 101),(R Z3235 u64 64),Z4103⟩,⟨Z903,(R u124 (R u108 Z2255 108) 124),Z3531,Z903⟩,⟨Z1219,(R (R Z2644 u116 116) u123 123),Z3826,Z1219⟩⟩,⟨⟨(R u7 Z316 7),Z1618,(R u57 Z2921 57),Z3997⟩,⟨Z675,Z1957,(R u128 Z3314 128),Z4120⟩,⟨(R (R Z1018 u92 92) u116 116),Z2330,Z3620,(R (R Z1018 u92 92) u116 116)⟩,⟨(R u91 Z1384 91),(R u101 Z2738 101),Z3881,(R u91 Z1384 91)⟩⟩,⟨⟨(R u71 Z369 71),Z1726,(R u57 Z3111 57),Z4050⟩,⟨(R u7 Z723 7),Z2034,Z3372,Z4140⟩,⟨Z1097,Z2381,Z3691,Z1097⟩,⟨Z1500,Z2771,Z3931,Z1500⟩⟩,⟨⟨(R Z514 u27 27),Z1818,(R (R Z3180 u58 58) u64 64),Z4069⟩,⟨Z776,(R (R Z2143 u44 44) u58 58),Z3437,Z4160⟩,⟨(R u71 Z1175 71),(R u57 Z2497 57),Z3754,(R u71 Z1175 71)⟩,⟨(R u90 Z1537 90),Z2804,Z3955,(R u90 Z1537 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u90 Z1545 90),Z2810,Z3961⟩,⟨(R (R Z541 u67 67) u73 73),(R u52 Z1837 52),(R u128 Z3186 128),Z4074⟩,⟨Z795,Z2170,Z3449,Z795⟩,⟨Z1193,Z2541,Z3762,Z1193⟩⟩,⟨⟨(R u66 Z183 66),(R u91 Z1590 91),(R u52 Z2866 52),Z3984⟩,⟨Z599,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z3263 u123 123),Z4108⟩,⟨(R u90 Z908 90),(R u108 Z2264 108),Z3585,(R u90 Z908 90)⟩,⟨Z1227,(R u52 Z2653 52),Z3861,Z1227⟩⟩,⟨⟨(R u71 Z330 71),(R Z1632 u64 64),(R u57 Z2928 57),Z4005⟩,⟨Z694,(R u101 (R u71 Z1988 71) 101),Z3322,Z4128⟩,⟨Z1025,Z2340,Z3647,Z1025⟩,⟨Z1411,Z2753,Z3886,Z1411⟩⟩,⟨⟨Z444,(R u66 Z1754 66),(R u57 Z3123 57),Z4056⟩,⟨(R u71 Z745 71),(R u57 Z2074 57),Z3384,Z4146⟩,⟨Z1117,Z2389,Z3710,Z1117⟩,⟨Z1509,Z2788,Z3941,Z1509⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z1556,Z2821,Z3969⟩,⟨Z552,(R u108 Z1853 108),(R u128 Z3200 128),Z4085⟩,⟨Z809,(R Z2195 u44 44),Z3469,Z809⟩,⟨Z1197,(R (R Z2591 u116 116) u122 122),Z3778,Z1197⟩⟩,⟨⟨Z261,(R u91 Z1598 91),(R u52 Z2878 52),Z3989⟩,⟨(R Z621 u5 5),(R u37 Z1908 37),(R u128 (R u124 Z3297 124) 128),Z4113⟩,⟨(R u91 Z952 91),(R u124 (R u108 Z2269 108) 124),Z3613,(R u91 Z952 91)⟩,⟨(R u57 Z1253 57),(R u52 Z2660 52),Z3874,(R u57 Z1253 57)⟩⟩,⟨⟨Z334,(R Z1653 u92 92),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4009⟩,⟨(R u7 Z710 7),Z2011,Z3333,Z4132⟩,⟨Z1032,Z2344,Z3661,Z1032⟩,⟨Z1461,Z2760,Z3907,Z1461⟩⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z1773,(R u121 Z3142 121),Z4060⟩,⟨Z764,(R (R Z2112 u73 73) u97 97),Z3424,Z4151⟩,⟨(R u7 Z1143 7),Z2435,Z3718,(R u7 Z1143 7)⟩,⟨Z1516,Z2793,Z3948,Z1516⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1568,Z2839,Z3973⟩,⟨(R Z568 u44 44),(R u37 Z1879 37),(R Z3232 u64 64),Z4095⟩,⟨Z865,(R u108 Z2205 108),Z3512,Z865⟩,⟨Z1205,Z2632,Z3806,Z1205⟩⟩,⟨⟨(R u7 Z305 7),Z1608,(R u128 Z2900 128),Z3993⟩,⟨Z652,(R u37 Z1912 37),(R u128 (R u124 Z3307 124) 128),Z4117⟩,⟨Z991,(R u37 Z2294 37),Z3617,Z991⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u37 Z2716 37),Z3878,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R u37 (R u1 Z1678 1) 37),Z3105,Z4013⟩,⟨(R u7 Z719 7),Z2029,Z3352,Z4136⟩,⟨(R (R Z1075 u69 69) u81 81),Z2362,Z3670,(R (R Z1075 u69 69) u81 81)⟩,⟨(R Z1494 u89 89),Z2767,Z3923,(R Z1494 u89 89)⟩⟩,⟨⟨(R u90 (R u66 Z486 66) 90),(R (R Z1813 u67 67) u97 97),(R u121 Z3150 121),Z4065⟩,⟨Z773,(R (R Z2140 u44 44) u58 58),Z3433,Z4156⟩,⟨(R u71 Z1171 71),(R (R Z2460 u44 44) u64 64),Z3733,(R u71 Z1171 71)⟩,⟨(R u90 Z1531 90),Z2797,Z3952,(R u90 Z1531 90)⟩⟩⟩,⟨⟨⟨Z159,Z1581,Z2856,Z3978⟩,⟨(R u108 Z576 108),(R u101 Z1891 101),(R Z3236 u64 64),Z4104⟩,⟨(R u90 (R u66 Z904 66) 90),(R u124 (R u108 Z2257 108) 124),Z3534,(R u90 (R u66 Z904 66) 90)⟩,⟨Z1220,(R (R Z2645 u116 116) u123 123),Z3829,Z1220⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1628 u64 64),(R u57 Z2922 57),Z3998⟩,⟨Z676,(R u37 (R u7 Z1962 7) 37),Z3317,Z4121⟩,⟨(R (R Z1020 u92 92) u116 116),Z2332,Z3632,(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R u101 Z2740 101),Z3882,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨Z386,Z1729,(R u57 Z3112 57),Z4051⟩,⟨(R u7 Z725 7),Z2058,Z3373,Z4141⟩,⟨Z1098,Z2382,Z3692,Z1098⟩,⟨Z1502,Z2773,Z3935,Z1502⟩⟩,⟨⟨(R Z519 u27 27),Z1819,(R (R Z3181 u58 58) u64 64),Z4070⟩,⟨Z777,(R u108 Z2144 108),Z3439,Z4161⟩,⟨Z1182,(R u57 Z2499 57),Z3757,Z1182⟩,⟨(R u90 Z1538 90),Z2805,Z3956,(R u90 Z1538 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z1550,Z2811,Z3964⟩,⟨Z546,(R Z1840 u44 44),(R u128 Z3188 128),Z4075⟩,⟨Z798,(R Z2191 u44 44),Z3452,Z798⟩,⟨Z1194,(R Z2566 u58 58),Z3763,Z1194⟩⟩,⟨⟨Z184,(R u91 Z1591 91),Z2869,Z3985⟩,⟨Z602,Z1905,(R u128 (R u124 Z3291 124) 128),Z4109⟩,⟨(R u90 (R u66 Z910 66) 90),(R u124 (R u108 Z2265 108) 124),Z3589,(R u90 (R u66 Z910 66) 90)⟩,⟨Z1229,(R u52 Z2654 52),Z3866,Z1229⟩⟩,⟨⟨(R u71 Z331 71),(R u128 Z1636 128),(R (R u57 Z2929 57) u58 58),Z4006⟩,⟨Z700,(R u101 (R u71 Z1997 71) 101),Z3324,Z4129⟩,⟨Z1027,Z2341,Z3651,Z1027⟩,⟨(R (R (R Z1416 u26 26) u27 27) u60 60),Z2755,Z3895,(R (R (R Z1416 u26 26) u27 27) u60 60)⟩⟩,⟨⟨Z447,Z1755,(R u57 Z3124 57),Z4057⟩,⟨(R u71 Z748 71),(R u57 Z2076 57),Z3385,Z4147⟩,⟨Z1125,Z2392,Z3713,Z1125⟩,⟨Z1510,Z2790,Z3944,Z1510⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1557,Z2824,Z3970⟩,⟨Z557,(R u108 Z1859 108),(R Z3209 u122 122),Z4087⟩,⟨Z810,(R u108 Z2198 108),Z3477,Z810⟩,⟨Z1199,(R (R Z2593 u116 116) u122 122),Z3784,Z1199⟩⟩,⟨⟨Z267,Z1603,(R Z2883 u64 64),Z3990⟩,⟨(R Z625 u5 5),(R u37 Z1909 37),(R u128 (R u124 Z3301 124) 128),Z4114⟩,⟨(R u91 Z961 91),(R u108 Z2271 108),Z3614,(R u91 Z961 91)⟩,⟨(R u57 Z1254 57),(R u52 Z2663 52),Z3875,(R u57 Z1254 57)⟩⟩,⟨⟨(R u7 Z335 7),(R u37 (R u1 Z1666 1) 37),(R u57 Z3010 57),Z4010⟩,⟨(R u7 Z713 7),Z2022,Z3337,Z4133⟩,⟨(R Z1046 u5 5),Z2345,Z3663,(R Z1046 u5 5)⟩,⟨Z1463,Z2762,Z3909,Z1463⟩⟩,⟨⟨(R u90 Z482 90),Z1787,(R u121 Z3143 121),Z4061⟩,⟨Z768,Z2117,Z3425,Z4152⟩,⟨(R u7 Z1145 7),Z2437,Z3719,(R u7 Z1145 7)⟩,⟨Z1520,Z2794,Z3949,Z1520⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1569,Z2843,Z3974⟩,⟨(R Z569 u44 44),(R u37 Z1880 37),(R Z3233 u64 64),Z4099⟩,⟨Z877,(R Z2222 u123 123),Z3519,Z877⟩,⟨Z1213,(R (R Z2641 u116 116) u123 123),Z3820,Z1213⟩⟩,⟨⟨(R u7 Z306 7),Z1611,(R Z2908 u116 116),Z3994⟩,⟨Z664,(R u37 Z1915 37),(R u128 (R u124 Z3308 124) 128),Z4118⟩,⟨Z999,Z2299,Z3618,Z999⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2722,Z3879,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z1712,(R u57 Z3106 57),Z4015⟩,⟨(R u7 Z720 7),Z2031,Z3353,Z4138⟩,⟨Z1076,Z2373,Z3689,Z1076⟩,⟨(R Z1496 u89 89),Z2768,Z3925,(R Z1496 u89 89)⟩⟩,⟨⟨Z493,(R (R Z1814 u67 67) u97 97),Z3158,Z4067⟩,⟨Z774,(R (R Z2141 u44 44) u58 58),Z3434,Z4157⟩,⟨(R u71 Z1172 71),(R (R Z2461 u44 44) u64 64),Z3741,(R u71 Z1172 71)⟩,⟨(R u90 Z1532 90),Z2799,Z3953,(R u90 Z1532 90)⟩⟩⟩,⟨⟨⟨Z161,Z1582,Z2859,Z3979⟩,⟨(R u108 Z579 108),(R u101 Z1892 101),(R u128 Z3239 128),Z4105⟩,⟨(R u90 Z905 90),(R u124 (R u108 Z2259 108) 124),Z3545,(R u90 Z905 90)⟩,⟨Z1221,(R u52 Z2648 52),Z3830,Z1221⟩⟩,⟨⟨(R u71 Z320 71),(R Z1629 u64 64),(R u57 Z2923 57),Z4001⟩,⟨Z678,(R u37 (R u7 Z1971 7) 37),Z3318,Z4123⟩,⟨(R (R Z1021 u92 92) u116 116),Z2333,Z3633,(R (R Z1021 u92 92) u116 116)⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R u101 Z2742 101),Z3883,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u1 Z389 1),(R Z1734 u2 2),(R u57 Z3116 57),Z4053⟩,⟨(R u71 Z736 71),Z2064,Z3375,Z4142⟩,⟨Z1100,Z2383,Z3696,Z1100⟩,⟨Z1503,Z2780,Z3937,Z1503⟩⟩,⟨⟨(R u91 Z525 91),Z1825,(R Z3182 u64 64),Z4071⟩,⟨Z778,(R u108 Z2145 108),Z3441,Z4163⟩,⟨Z1184,(R u57 Z2503 57),Z3758,Z1184⟩,⟨(R u90 Z1539 90),Z2806,Z3958,(R u90 Z1539 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478313 ok2478313)
