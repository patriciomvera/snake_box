import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2272159 : Store4 := (node (node (node (node (node (lf 286725) (lf 12684927125) (lf 53332622934096) (lf 286725)) (node (lf 1252047977422454807) (lf 34638576148527) (lf 7584194667) (lf 1252047977422454807)) (node (lf 14966579355) (lf 44535120453701) (lf 8255135803) (lf 14966579355)) (node (lf 32438613270563) (lf 51682885648454) (lf 3350935) (lf 32438613270563))) (node (node (lf 13490135177) (lf 4362543159) (lf 7181492323) (lf 13490135177)) (node (lf 252219172996694036) (lf 140200686117023) (lf 62129856897071) (lf 252219172996694036)) (node (lf 53328528744465) (lf 181426532859980) (lf 140203706269886) (lf 53328528744465)) (node (lf 3984766962290204639244) (lf 119311374549144) (lf 3162463) (lf 3984766962290204639244))) (node (node (lf 1187857) (lf 4501284810151336230954) (lf 131407277777063) (lf 1187857)) (node (lf 102815008792731) (lf 292768064666533936) (lf 1144045712696983726) (lf 102815008792731)) (node (lf 123705863905425) (lf 15906611405) (lf 3211529) (lf 123705863905425)) (node (lf 16040452267) (lf 53332555702301) (lf 94568469331996) (lf 16040452267))) (node (node (lf 10335994004) (lf 106115557187757) (lf 860233) (lf 10335994004)) (node (lf 8117414155484147122316) (lf 5167980613) (lf 9445818464107210014896) (lf 8117414155484147122316)) (node (lf 56628540203047) (lf 123709085524113) (lf 3326235) (lf 56628540203047)) (node (lf 106114751783085) (lf 12913153249393756520478) (lf 139651399532616) (lf 106114751783085)))) (node (node (node (lf 2483200005) (lf 34638307680279) (lf 53332488618016) (lf 2483200005)) (node (lf 14429659287) (lf 69823216705567) (lf 7584194605) (lf 14429659287)) (node (lf 18144022470681) (lf 468414498119122952) (lf 69826438225983) (lf 18144022470681)) (node (lf 129205167038635) (lf 122610110881943) (lf 3162443) (lf 129205167038635))) (node (node (lf 95118293082253) (lf 1515703) (lf 59380608024644) (lf 95118293082253)) (node (lf 119307817394327) (lf 140200551866527) (lf 69826438324271) (lf 119307817394327)) (node (lf 106113677910173) (lf 15705260236) (lf 141303419248833) (lf 106113677910173)) (node (lf 1433647) (lf 6241869851) (lf 3318163) (lf 1433647))) (node (node (lf 3288604689) (lf 4501284809600976371738) (lf 1071984270166769830) (lf 3288604689)) (node (lf 14698373275) (lf 292766964886405152) (lf 62129722499121) (lf 14698373275)) (node (lf 2617548835) (lf 53331750395977) (lf 3211535) (lf 2617548835)) (node (lf 8781505959783715651750) (lf 123709890863261) (lf 1277980) (lf 8781505959783715651750))) (node (node (lf 1677893637) (lf 12953559213) (lf 15638257865) (lf 1677893637)) (node (lf 4228128799) (lf 565253) (lf 9445818463007429755056) (lf 4228128799)) (node (lf 15503581351) (lf 712787) (lf 3309863) (lf 15503581351)) (node (lf 12953460909) (lf 140202833862875) (lf 1966192) (lf 12953460909)))) (node (node (node (lf 1122313) (lf 279253416822489110) (lf 9445746397716005191888) (lf 1122313)) (node (lf 14429905047) (lf 106115691405495) (lf 132507057873069) (lf 14429905047)) (node (lf 53328528793625) (lf 8560262142083443769540) (lf 69826371108926) (lf 53328528793625)) (node (lf 33538393350187) (lf 999917878962077846) (lf 3293515) (lf 33538393350187))) (node (node (lf 112161730035853) (lf 1581241) (lf 59380607778852) (lf 112161730035853)) (node (lf 7969822186296669536392) (lf 9371810785588751548590) (lf 132507192090855) (lf 7969822186296669536392)) (node (lf 123708011454623) (lf 6241755205) (lf 3195139) (lf 123708011454623)) (node (lf 7449485359) (lf 14967070875) (lf 3244399) (lf 7449485359))) (node (node (lf 11879456909) (lf 103366643761306) (lf 1908841) (lf 11879456909)) (node (lf 51129237069845) (lf 141300197744825) (lf 508967238012370992) (lf 51129237069845)) (node (lf 6644129827) (lf 62128917192777) (lf 3326223) (lf 6644129827)) (node (lf 62126769446959) (lf 53332690034775) (lf 105565599039546) (lf 62126769446959))) (node (node (lf 1253525) (lf 35738356244535) (lf 7449960547) (lf 1253525)) (node (lf 4228112407) (lf 179226167279687) (lf 811091) (lf 4228112407)) (node (lf 11879620745) (lf 5570600981) (lf 3309873) (lf 11879620745)) (node (lf 132504104607917) (lf 140202699612375) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 1188989885118226436) (lf 101167352037526) (lf 9445746396616225063072) (lf 1188989885118226436)) (node (lf 18143619768341) (lf 106115691372719) (lf 1957999) (lf 18143619768341)) (node (lf 35736342732817) (lf 8560262142083443769480) (lf 140754603065566) (lf 35736342732817)) (node (lf 59926672416805) (lf 119311441666201) (lf 3293521) (lf 59926672416805))) (node (node (lf 1302673) (lf 1531963) (lf 61029808136231) (lf 1302673)) (node (lf 50031738724379) (lf 1581121) (lf 132507192058031) (lf 50031738724379)) (node (lf 106113677893777) (lf 14832771277) (lf 3285391) (lf 106113677893777)) (node (lf 7449600047) (lf 53332555816989) (lf 3252619) (lf 7449600047))) (node (node (lf 14027071633) (lf 33539064438813) (lf 7584161895) (lf 14027071633)) (node (lf 3394471143134332141588) (lf 9445602264933595545760) (lf 132507192107185) (lf 3394471143134332141588)) (node (lf 3020201989) (lf 12396716465226405969936) (lf 3227927) (lf 3020201989)) (node (lf 62126769446929) (lf 53332690001951) (lf 1572928) (lf 62126769446929))) (node (node (lf 30238650343447) (lf 35738356211743) (lf 15906726059) (lf 30238650343447)) (node (lf 10805829787) (lf 14362935495) (lf 8523833451) (lf 10805829787)) (node (lf 1044936280432230536) (lf 5503483924) (lf 3244349) (lf 1044936280432230536)) (node (lf 132504104607889) (lf 1843297) (lf 132504104607889) (lf 132504104607889))))) (node (node (node (node (lf 17314365444) (lf 1548453) (lf 436900847076114464) (lf 17314365444)) (node (lf 1252047979033116695) (lf 34638576148511) (lf 62129722712109) (lf 1252047979033116695)) (node (lf 12819095703) (lf 44535120437257) (lf 2089087) (lf 12819095703)) (node (lf 58827831861283) (lf 51682885648406) (lf 3211591) (lf 58827831861283))) (node (node (lf 24740957921293) (lf 3825655833) (lf 6913024035) (lf 24740957921293)) (node (lf 252215324504653832) (lf 105015911309487) (lf 69826572574767) (lf 252215324504653832)) (node (lf 53330676293657) (lf 1794253) (lf 141304358904033) (lf 53330676293657)) (node (lf 6936768500368374268044) (lf 123159866572952) (lf 3211615) (lf 6936768500368374268044))) (node (node (lf 2214731785) (lf 4501284810151336230938) (lf 131407143297191) (lf 2214731785)) (node (lf 12550643867) (lf 292768064666533920) (lf 1974385) (lf 12550643867)) (node (lf 123708011454617) (lf 14832738445) (lf 3293449) (lf 123708011454617)) (node (lf 12819226791) (lf 6241755165) (lf 102265050841116) (lf 12819226791))) (node (node (lf 1220629) (lf 12685107373) (lf 7584161865) (lf 1220629)) (node (lf 8117414157133615890572) (lf 598085) (lf 8892402629997261095088) (lf 8117414157133615890572)) (node (lf 1324087980348203042) (lf 132505178546321) (lf 3178785) (lf 1324087980348203042)) (node (lf 12953460911) (lf 12913288357932669026334) (lf 1753174) (lf 12953460911)))) (node (node (node (lf 4630683653) (lf 279253966913945638) (lf 123710025212113) (lf 4630683653)) (node (lf 100615985504407) (lf 69823216672815) (lf 62129722466349) (lf 100615985504407)) (node (lf 35736342749213) (lf 468418346611163144) (lf 69827176546398) (lf 35736342749213)) (node (lf 128654538801323) (lf 122060287959238) (lf 3195211) (lf 128654538801323))) (node (node (lf 112710479126669) (lf 12416639129) (lf 59380608024612) (lf 112710479126669)) (node (lf 119309428072601) (lf 140200551833775) (lf 69826438291503) (lf 119309428072601)) (node (lf 123705863954589) (lf 5436448837) (lf 141304291786976) (lf 123705863954589)) (node (lf 3288719403) (lf 6376087579) (lf 3342687) (lf 3288719403))) (node (node (lf 5436088337) (lf 105015911211163) (lf 127558852591782) (lf 5436088337)) (node (lf 981886983952629915) (lf 106115691421873) (lf 508967238281003088) (lf 981886983952629915)) (node (lf 2885984291) (lf 62127843418185) (lf 3244303) (lf 2885984291)) (node (lf 1450033) (lf 123160135155916) (lf 1409068) (lf 1450033))) (node (node (lf 1946329093) (lf 12953559197) (lf 16175145161) (lf 1946329093)) (node (lf 6375612447) (lf 1671365) (lf 1007715) (lf 6375612447)) (node (lf 15503646887) (lf 745555) (lf 3309867) (lf 15503646887)) (node (lf 11879686289) (lf 140202833862871) (lf 2080894) (lf 11879686289)))) (node (node (node (lf 40133852209157) (lf 855785096552431766) (lf 9445746397716005191840) (lf 40133852209157)) (node (lf 118209782210711) (lf 106115691405487) (lf 132507057627309) (lf 118209782210711)) (node (lf 53330676293663) (lf 7969930299079227113608) (lf 572024230268092478) (lf 53330676293663)) (node (lf 59926403964965) (lf 122060220711062) (lf 3342667) (lf 59926403964965))) (node (node (lf 253969) (lf 12953526425) (lf 1892455) (lf 253969)) (node (lf 7969822190145161576584) (lf 9371810785588751548574) (lf 140203907735787) (lf 7969822190145161576584)) (node (lf 88521223381137) (lf 7315628109) (lf 3227907) (lf 88521223381137)) (node (lf 4228243499) (lf 122060556427418) (lf 3285391) (lf 4228243499))) (node (node (lf 10805715081) (lf 1548349) (lf 7584161895) (lf 10805715081)) (node (lf 51131384569883) (lf 106115557105825) (lf 508966138500743216) (lf 51131384569883)) (node (lf 3615787041520735256611) (lf 53331750363153) (lf 3195157) (lf 3615787041520735256611)) (node (lf 35737416605713) (lf 69825498701915) (lf 1523770) (lf 35737416605713))) (node (node (lf 1286293) (lf 35738356244527) (lf 7449960491) (lf 1286293)) (node (lf 6375596055) (lf 179227241021511) (lf 811059) (lf 6375596055)) (node (lf 828759099600830600) (lf 6241689621) (lf 3326257) (lf 828759099600830600)) (node (lf 12953460881) (lf 140202699579551) (lf 12953460881) (lf 12953460881)))) (node (node (node (lf 10268844169) (lf 104465886920854) (lf 843875) (lf 10268844169)) (node (lf 18143619768329) (lf 106115691372703) (lf 62129856929895) (lf 18143619768329)) (node (lf 53328528777233) (lf 8560262142083443753096) (lf 140754603065534) (lf 53328528777233)) (node (lf 59927477755949) (lf 123709622395033) (lf 3342673) (lf 59927477755949))) (node (node (lf 1433745) (lf 34638710399027) (lf 495453140528414790) (lf 1433745)) (node (lf 1270046982769180699) (lf 35738356260913) (lf 140203907735727) (lf 1270046982769180699)) (node (lf 123705863938193) (lf 15906513101) (lf 3326211) (lf 123705863938193)) (node (lf 12819243183) (lf 6241869853) (lf 3187075) (lf 12819243183))) (node (node (lf 7674638256168252833928) (lf 35738221912093) (lf 7047274569) (lf 7674638256168252833928)) (node (lf 3394471143134332092428) (lf 9445602264933327044768) (lf 141303419363561) (lf 3394471143134332092428)) (node (lf 1417381) (lf 12396716473473078755344) (lf 3277079) (lf 1417381)) (node (lf 11215908654132681342992) (lf 69825498701855) (lf 117661166649416) (lf 11215908654132681342992))) (node (node (lf 47830836387863) (lf 69823350956087) (lf 16040943787) (lf 47830836387863)) (node (lf 10805829783) (lf 15436677319) (lf 8523833435) (lf 10805829783)) (node (lf 1044936280432214152) (lf 6174572564) (lf 3277117) (lf 1044936280432214152)) (node (lf 3959873587) (lf 53332690051105) (lf 3959873587) (lf 3959873587))))) (node (node (node (node (lf 1409359877) (lf 103366442385556) (lf 53332622934048) (lf 1409359877)) (node (lf 10671562903) (lf 69823216705591) (lf 7315742765) (lf 10671562903)) (node (lf 14966841503) (lf 57729796874249) (lf 69827243663455) (lf 14966841503)) (node (lf 10994736874783114616866) (lf 47834259308566) (lf 3227975) (lf 10994736874783114616866))) (node (node (lf 24740957888517) (lf 4362543129) (lf 7181459491) (lf 24740957888517)) (node (lf 252219172996694024) (lf 140200551866551) (lf 69826438324327) (lf 252219172996694024)) (node (lf 53330676293649) (lf 1925325) (lf 141304358904001) (lf 53330676293649)) (node (lf 8707709976289488486564) (lf 1794139) (lf 3244383) (lf 8707709976289488486564))) (node (node (lf 3288473609) (lf 4501284810151336165402) (lf 130857454854342) (lf 3288473609)) (node (lf 14698127515) (lf 292768064666468384) (lf 62129856946257) (lf 14698127515)) (node (lf 123708011454609) (lf 15906480269) (lf 3326217) (lf 123708011454609)) (node (lf 16040452263) (lf 12839366271999406604316) (lf 105563585773596) (lf 16040452263))) (node (node (lf 15944596496389) (lf 12685107357) (lf 132506789404873) (lf 15944596496389)) (node (lf 1302559) (lf 4899512325) (lf 9445818464107209818288) (lf 1302559)) (node (lf 1324114368627269666) (lf 132506252353681) (lf 3211559) (lf 1324114368627269666)) (node (lf 16174686383) (lf 12913288357382577635358) (lf 1835104) (lf 16174686383)))) (node (node (node (lf 4630814725) (lf 279253966913945622) (lf 123710025179345) (lf 4630814725)) (node (lf 118209782161559) (lf 69823216672799) (lf 7315497005) (lf 118209782161559)) (node (lf 53328528793629) (lf 468418346611146760) (lf 69827176546366) (lf 53328528793629)) (node (lf 128655344124075) (lf 122060287959190) (lf 3244363) (lf 128655344124075))) (node (node (lf 112711552868493) (lf 12953526455) (lf 57181181870116) (lf 112711552868493)) (node (lf 6789122479188201341064) (lf 140200551833759) (lf 13503521126143666995246) (lf 6789122479188201341064)) (node (lf 106113677910169) (lf 6241787981) (lf 141303352131776) (lf 106113677910169)) (node (lf 3288719399) (lf 4501428942933745877018) (lf 3309933) (lf 3288719399))) (node (node (lf 5436219409) (lf 104466222637226) (lf 1071984270166769830) (lf 5436219409)) (node (lf 1286173) (lf 106115691421857) (lf 508967238281003056) (lf 1286173)) (node (lf 2886000675) (lf 62128917192781) (lf 3260687) (lf 2886000675)) (node (lf 35737416622125) (lf 121510666272924) (lf 109963377180726) (lf 35737416622125))) (node (node (lf 1243008891927830532) (lf 12684992669) (lf 131957033582792) (lf 1243008891927830532)) (node (lf 2080595991) (lf 1630279) (lf 1007699) (lf 2080595991)) (node (lf 126456052433063) (lf 6107619411) (lf 3178801) (lf 126456052433063)) (node (lf 16174686381) (lf 123710025162911) (lf 16174686381) (lf 16174686381)))) (node (node (node (lf 40133852274697) (lf 104465954168998) (lf 9445746397716005126304) (lf 40133852274697)) (node (lf 963870386419859607) (lf 106115691405471) (lf 131957302051020) (lf 963870386419859607)) (node (lf 35736342732825) (lf 8560226109437932765320) (lf 141304358887615) (lf 35736342732825)) (node (lf 59927477723179) (lf 123709622509769) (lf 3178833) (lf 59927477723179))) (node (node (lf 385055) (lf 1515673) (lf 61029808365639) (lf 385055)) (node (lf 7969822190145161560200) (lf 9371810785588483047582) (lf 132507192090799) (lf 7969822190145161560200)) (node (lf 106113677893785) (lf 3984911095072614285324) (lf 3252619) (lf 106113677893785)) (node (lf 4228243495) (lf 1810525) (lf 3309935) (lf 4228243495))) (node (node (lf 14026940553) (lf 35738222026797) (lf 860263) (lf 14026940553)) (node (lf 18143888187405) (lf 7121298999747529801888) (lf 132507192107241) (lf 18143888187405)) (node (lf 1351717) (lf 62128917192721) (lf 3277077) (lf 1351717)) (node (lf 62126769446957) (lf 53332690034719) (lf 109964048269376) (lf 62126769446957))) (node (node (lf 10537345173) (lf 69823350956091) (lf 4501501009324950700074) (lf 10537345173)) (node (lf 6375858207) (lf 179227241136199) (lf 679987) (lf 6375858207)) (node (lf 1044936280432230564) (lf 6174687300) (lf 3178813) (lf 1044936280432230564)) (node (lf 16174817457) (lf 1008928926708973726) (lf 16174817457) (lf 16174817457)))) (node (node (node (lf 110511187435657) (lf 1515577) (lf 876643) (lf 110511187435657)) (node (lf 18143619751945) (lf 140200686117047) (lf 69826572574827) (lf 18143619751945)) (node (lf 53330676293661) (lf 876621) (lf 140754602934462) (lf 53330676293661)) (node (lf 59927477723173) (lf 123159866687688) (lf 3178845) (lf 59927477723173))) (node (node (lf 1433759) (lf 67624193466427) (lf 495453140528414758) (lf 1433759)) (node (lf 1270064574955225115) (lf 35738356260897) (lf 140203773452463) (lf 1270064574955225115)) (node (lf 123708011454621) (lf 14832738501) (lf 3350935) (lf 123708011454621)) (node (lf 11745452199) (lf 6510321741) (lf 3219847) (lf 11745452199))) (node (node (lf 1237141) (lf 1423171021246398492) (lf 925801) (lf 1237141)) (node (lf 6936696433977169445004) (lf 9445602263833815416992) (lf 141303419363537) (lf 6936696433977169445004)) (node (lf 1368103) (lf 132506252353741) (lf 3195163) (lf 1368103)) (node (lf 11216124826914795126800) (lf 69825364451415) (lf 131954818023496) (lf 11216124826914795126800))) (node (node (lf 47832447000599) (lf 69823350956079) (lf 130857723322538) (lf 47832447000599)) (node (lf 12819112095) (lf 15436792007) (lf 8523833403) (lf 12819112095)) (node (lf 1400875) (lf 1761367) (lf 3326269) (lf 1400875)) (node (lf 3691405347) (lf 53332689952801) (lf 3691405347) (lf 3691405347))))) (node (node (node (node (lf 4630585349) (lf 1499191) (lf 53332622835744) (lf 4630585349)) (node (lf 12282175639) (lf 69823216705583) (lf 7584194637) (lf 12282175639)) (node (lf 1318945) (lf 468418346611163204) (lf 69827243532351) (lf 1318945)) (node (lf 102816082665643) (lf 51682885550102) (lf 3342663) (lf 102816082665643))) (node (node (lf 42334217805837) (lf 12953526455) (lf 7315431461) (lf 42334217805837)) (node (lf 252219172996677640) (lf 140200551866543) (lf 61030076833839) (lf 252219172996677640)) (node (lf 87046200935750735069642768) (lf 1925339) (lf 141304358772929) (lf 87046200935750735069642768)) (node (lf 8707709976289488437388) (lf 6376104027) (lf 3277151) (lf 8707709976289488437388))) (node (node (lf 5435957257) (lf 4501275802401721630746) (lf 130857454854310) (lf 5435957257)) (node (lf 120409073885339) (lf 292768064398032928) (lf 62129856716849) (lf 120409073885339)) (node (lf 8265006124671624741008) (lf 1712209) (lf 3162383) (lf 8265006124671624741008)) (node (lf 16040583343) (lf 123709890977949) (lf 109961632350236) (lf 16040583343))) (node (node (lf 1946361877) (lf 103916399599773) (lf 16175145191) (lf 1946361877)) (node (lf 2214846487) (lf 630853) (lf 9445818464106941382832) (lf 2214846487)) (node (lf 12282355879) (lf 1008921229187940496) (lf 3227943) (lf 12282355879)) (node (lf 132504104607919) (lf 123710025195735) (lf 1884262) (lf 132504104607919)))) (node (node (node (lf 2508919334607006007301) (lf 279253966913847318) (lf 123709890896033) (lf 2508919334607006007301)) (node (lf 12282224791) (lf 96111964126363120197550110) (lf 13429734148749316948012) (lf 12282224791)) (node (lf 35736342749209) (lf 128107668906183) (lf 69827176415294) (lf 35736342749209)) (node (lf 1417261) (lf 118761685827734) (lf 3260747) (lf 1417261))) (node (node (lf 112161729937549) (lf 12416639129) (lf 59380205125668) (lf 112161729937549)) (node (lf 7969822190145161576596) (lf 7084410014100092207262) (lf 13503584177088541573166) (lf 7969822190145161576596)) (node (lf 123705863954585) (lf 7315529805) (lf 3187075) (lf 123705863954585)) (node (lf 4228259887) (lf 14967087323) (lf 3211631) (lf 4228259887))) (node (node (lf 10805715085) (lf 104466222637210) (lf 130857387475110) (lf 10805715085)) (node (lf 18143888236565) (lf 141300197744829) (lf 4169459615997977296944) (lf 18143888236565)) (node (lf 6644097059) (lf 53331750395921) (lf 3293455) (lf 6644097059)) (node (lf 62125695688749) (lf 1826911) (lf 1490998) (lf 62125695688749))) (node (node (lf 10537345173) (lf 1564735) (lf 7449976939) (lf 10537345173)) (node (lf 6375596059) (lf 56630687899719) (lf 1007667) (lf 6375596059)) (node (lf 11208532105) (lf 6241804309) (lf 3260721) (lf 11208532105)) (node (lf 106114751766673) (lf 140202833862815) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 1188963496839159812) (lf 104465954168982) (lf 9445746397715736690848) (lf 1188963496839159812)) (node (lf 1253401) (lf 140200686117051) (lf 130307833036972) (lf 1253401)) (node (lf 53328528777241) (lf 8560262138234951729288) (lf 140203773386943) (lf 53328528777241)) (node (lf 33538393350181) (lf 123709622509721) (lf 3211601) (lf 33538393350181))) (node (node (lf 148437157003280) (lf 12953526425) (lf 61029808365607) (lf 148437157003280)) (node (lf 1269787) (lf 9371806279240076607646) (lf 140203907735783) (lf 1269787)) (node (lf 123705863938201) (lf 14027432133) (lf 3260675) (lf 123705863938201)) (node (lf 7449468967) (lf 6510321755) (lf 3342703) (lf 7449468967))) (node (node (lf 11879587985) (lf 35738222026781) (lf 7047274569) (lf 11879587985)) (node (lf 51129505521685) (lf 9445602264933595545776) (lf 141303419363565) (lf 51129505521685)) (node (lf 3020202019) (lf 12396644407632368042000) (lf 3211543) (lf 3020202019)) (node (lf 62125695672337) (lf 69825498701911) (lf 117660629778496) (lf 62125695672337))) (node (node (lf 1237015) (lf 35738356211759) (lf 16040960235) (lf 1237015)) (node (lf 3468267126628559306774) (lf 127008023060679) (lf 67076786634802) (lf 3468267126628559306774)) (node (lf 1044936279761125512) (lf 6174687252) (lf 3195197) (lf 1044936279761125512)) (node (lf 16174686353) (lf 1144037465621479582) (lf 16174686353) (lf 16174686353)))) (node (node (node (lf 13490069641) (lf 35737953558553) (lf 811043) (lf 13490069641)) (node (lf 144128933447761928) (lf 140200686117039) (lf 69826572574823) (lf 144128933447761928)) (node (lf 35736342700049) (lf 876635) (lf 1153061708313116862) (lf 35736342700049)) (node (lf 3984766960640735870988) (lf 123159866687640) (lf 3277149) (lf 3984766960640735870988))) (node (node (lf 11678236816) (lf 2287666513556575436826) (lf 468430992672604198) (lf 11678236816)) (node (lf 10671595675) (lf 2398355985748246003744) (lf 1080995317913796782) (lf 10671595675)) (node (lf 106113677861009) (lf 15906480325) (lf 3178761) (lf 106113677861009)) (node (lf 12819226795) (lf 6510321693) (lf 1245208) (lf 12819226795))) (node (node (lf 1269911) (lf 12953559227) (lf 7584161865) (lf 1269911)) (node (lf 8117414157133615939732) (lf 1613893) (lf 9445818464107210014928) (lf 8117414157133615939732)) (node (lf 56628540137507) (lf 132506252353737) (lf 3277083) (lf 56628540137507)) (node (lf 11879702701) (lf 69825364418591) (lf 1638472) (lf 11879702701))) (node (node (lf 47832447049751) (lf 69823350956063) (lf 1941613) (lf 47832447049751)) (node (lf 12819095707) (lf 1646665) (lf 8255266875) (lf 12819095707)) (node (lf 58827026571307) (lf 52232641372183) (lf 3277119) (lf 58827026571307)) (node (lf 3959840803) (lf 53332555735073) (lf 3959840803) (lf 3959840803))))))
set_option maxRecDepth 524288 in
private def p2272159 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10a427883748e53134c26684a186aa0d34250472781ce03cc2024725883a10a2141c1fb00f20a0a391c4b30a311c462c6841f0a651bee2bb87110df61892390c079014116b6142850c86430c842d644a98952143238fc49d0a19170613582690b81185603186148e3b126c21d471b823e14da37cc4ed09fe14042cf859285070a0c10646ed8dda1be424385768e330f3c287471786ba105238ac35f08291c4e03b82168e230a3414585488e1f046c204460f84ae183a37fc6ff06ee0f162cf83c48e1b06c4286470b876e1012196c32d06560dea384c35709a51c1e2c9853b0b0307fc2c04705869a0ef4200459f86ee0cc41bc43c58a72167c1e2459d8dfe151c2a6859d0b4e0f841b4863306ee0cc41e243ad86d602e41dd86ff07591c0e37f83e08e03043c07980a08dff0dac1d383768dfb0dac1db83d3075903ae07480eb0a1d0a2627e83db05110a1e27e82870df7128c28646f98dda10c417385768def126422346f5890e163236ec2750db91bce03985c88de3127c285459186ae16442b446ef880e131c28846ed8902107421542d186d60edc1bb421b84320b4410d46eb893a120426642898512143a374c3cf07051b9e0ae807704351b9613e827f0a6d1b8e1ac852f0b291b8603383bf06ed1b7e27e86528dbb13f436c46db876e0ef42c946d9893e14322b5c5370b0a0bca2afc2e30d21061601b854d0ad6157c0c280bd04911b5e1e983db0c4906060c0842302a51b561d580bc8cbf122434a4561875602f41f085610b55185e01b85b5095916f61a686248b770f3c20245518aa20bd22dcc1d509a516ce1338029034516a613386168b4314f42d545998192093a2c0c41f09ed15f62c0857c8ae716042b945618b0215822a2c5810a890c862d48320806f16a401b45918b5216622a1c5a90a85000e2d980028acf16e42b345598b7215622c2c5b90b0915de2de865e8a6316f429845538b7a15da2a7c5bd0aa5151e2dd85468a9716ec2d043218b220c8201bc54f006d151e2a380368a6f152c01b40038a6e000a325c22f0c951a9e12d86a68d7311ac35c467f88aa19fa333c1fb0ccd078e11681e282d3119c0b446d3837a05b235ec1c10d791b4624f866c8c870bdc222457f86d201f41c1431785ee0c5a2a6c54d006d0a3e2bf828e8c470f8419086230b4514c629880028b5f0b8c18441bb879e148202bc05703750ace04882168563190c10d403d856600f4158458b864212b42c585bd0b5d024e04982168d9f008405a46cd86e20dd22b1c563006d0c062008301070115be2d9856e8ac7151c2dd856287230bdc1c8457f8afe00da2a6c5b30a991b2e1a083ca879b03341e646c9846e0b721b8c4f106e210b2325c217042a022c32546c7810e02b219ec16704290ce619e83390621187624c861c85330a6c14c803e8c7307cc31c46c585560ab401f405b8036016a361c4ed06e91b061b483848d7f0c9c1e546bd88f6062a35dc0c301bd05a60b484b9088d1ae60fb86b7803e05e235ac02102f118ee116863a8d6708c410245938b260c8231ec219042e070c31e431780420c5a358c4210846180a357c4ed06ed1ab603c85348d2f0b8c34b46ab80fa08320f7c2ef087d07860f781e1007d15b60ed856d006d1aa608b84088a93152401b46a7844a075434f46a5883610ea351c08900c11a860b582148d3f0474164469d86d20dda34dc091043116362c683208d330da41ba4697883610a234ac2e308be10c2349c3bf0d151a46216868f89e20de2346c2e30c651a2e171837a8b1f023411782168a730c8429c858e8d1306f40c6468789d610aa342c291049d15fe2a685b30afd07960f2803e8d0711ac27441e783f2079c01f458981120e32297c52f0b120c82340c49f07ae144233fc41b085519f60ec867b86aa134a33cc2fd08d20be233bc04500860b1a33ac46f08e210a2339c10107620fda338c369070519be1848047060d19b620d843c8cd713f4120466989de143a333c285041919960e181788cc7127c265466185ee0e4a32fc58b06411976131824e8cb709542e9465984420b2232bc2a7055200fa32ac3eb0a390a5614982948ca70f5c28740f981f2194612782510c9303f4324464f854a085a326c26f0589192e0b3803e8c9306fc01f464782b607b40bd464580e202b2321c4430a41190620d8455085918fe11b815b04d218da14ac295007d18ee0b3863a837706ec31ec0fd007d18ee14c821283c7078c0b381788c73078c01f463780e2081231ac2590ba50cde18c8317066e0baa319c36906f118c617b844a8c5f0efc1bd455d8b7a1572316c1e902b608c40b9462b86be0c62314c1f509cd189e142850e8943128424d8625806e0c842a486238b7a162a310c087042d187e1df811d080918761e7850a8c3705ac2254619806e00642a385bb0a7d185e01481a68aa3161c29ec0370a7a154230ac2df06f1184e09182c28c230d9420a460f823a0b0a306c23105ad182e02e82188c13021c10c4535800600dc29885bd0a9114ce00185350a65181e03b820c8c0b0d940fb84e68c070c842c9853b800614f429d460183da13822ffc03703ba15b62a385bb0ad904ae09d812b007d17f6233816b02f117ee17183748bf310f42fbc4f3041517d60b084a1087917ce03f83d904f217c61c184f5041917be1a683c1081117b61dc83d10809) (ReplayFast.packedGroup 6 0x44c3dd454f824a0b1c0268408810309ec1eb87390f5614443348439041501b6036837709da1d84286855b036e1532036c0810aae156c2a7854d00da06dc00586c28f270b8c23087de8b7b047412d82c2869f0f5c110827b0f2613bc27684f909f6082c2f983810a22101c0db8439065f16f4256858b0b6e0d3c29e4321865e0c82378c49f0de1204624e87530a192036288850f09f61272382c5110a1e128c38287528f771bbc163476186d202023a1c0c30e860ca22b8c1ad03621cd410544ab809a00dc3b0857103b9123e20d845507a6190417182e70f76143436c84ab094a123c3e4c12503a60b1a3ddc4f90a0a1eea39ec73d0f25123e33f864105ce0c86190848e8227044c3e446c38d8614323efc641101915563ef82f281fb03f415a400380061554036480f86560dd22ebc0490bad203617184310d9a10b419983b709d6107420f85f70b1a14340db856702c9202e24c815d08911ce63d5865305e613e427d87390b060ef42bb46178f26144427c861690130b8c32047d183aa0b22055c7d1003608bc0558071010e18f405747d1845e02ac38c47cd845e1c62378c43d09d61bc238cc0710f990e1e3e8838284270e1c109467380e217ea131c2630b9517ee04680b1015e014c31e45d7809a101a1a9c3d30e1502ae2f580ab0bc9049e16182c10092073409340ab810e0d4c2fd85d7073a01c401083d7045e02b408380ab0b8a0efc20240ab804202aa2fdc7ff045e0e6410b82fb0baa09bc33985c5077e1c642fd4353810e20241a9880b07ae178a405c021101502ae11780aa901708bc055861f0b9102ae03a80ab015920261a9839c900f05740f74353845e1ffc1cc821705f619cc1a98805879e1daa1a9c26f0bce177c2e483bf06a519ce03a867284270e0427684f10a1e084c21f47a3803604cc056471989da1c641c944ab8a1a1e8c25286d686a70d4c20284010a1e1444089834909561d4a3eac7d50bc5200e08581190a6d1eae1eb875a8e730f5c32987ab0d32100427c84fb05e60cac39c46cd85c61b343454801822610123ffc22f0c1305ac30440ab815604cc31e467381220184339876a8ffb0c24337801681c700ac071460188ce18023fdc08901611fe600d803e8fef09dc0e882c08cf30f1c19445fd83ca17f2325c6c50c95177600e803e85d70bac271444f889e19e4223414788ba11842ee40e181be038407d804f028d1fd61ac84008fe7018c05147f1896e1df23f7c5230bd11fb625d803e8427057413782128ef307543bc43b3878e0eca3f5c2ed06111fa60ea87e784aa1f96110827105811c3e1aa870e8fc7088c35547e182ba01dc10947df8a76161a3eec22d04291f6e03182048fb30da42fd47d785de0e023eac3d70ce1188e27c84fb065e188a3e9c7730b391f4627686f08f9f107c0a9438780ee0e1a3e6c0870161183e138860e8f9701f410747c9824a14f23e3c15b0d651f160aa86b28f7b07ec3de47c385c610c20b6c43302d91f0608a82c88f7f15dc0e681d30a911ef6142820a8d7f0c9435f47bb8e7610ea19dc4e7067613823dcc4610f6f0b8c3c8479f83ea0b5237bc50f0372142a35dc0370b69031e063824e85270a4c127456380e2099409b86ba824f158c093449382ba1bda248c49309220ca21d9c0c707651a5e11b801b01590eb628083ac830307fc0c0445788ae1a5a37ec4fb0df903e601c80f88e6f0e6c39b471d86d614ec2c3859305e21c723a1c18904a1166603e8742898f132426340c981920c9c2cc879f04a10a4e128829303151ed60f987948f670b8c1bc47b182d618c623486308e770f5c1e9873a839f12240e784cc8f5f0a64049803e8547059c151821486a70d4c09284088f5b099c06180e083df115c20d81ee8f570f5c32984ed07011ea610c810304291e9e1e383b28f4b0eec312461d85ee190c30e838a8f4709f4255850c8dbf0a1436f47a180ba085a175c33f05d51e7e0df818a8f3b099c39f479b8836114c215479984da0812260c47709810c4617583108f2f00840bd4795803e05ea263c5bd098e11d2187c447061e113a3c9c27b0a1d113623482f708991e461bc84f1085113ce279842a8f1f0ee41e984048f1b05740b94711883a1c423c5c22f011602ca3c4c0b501f602c23c3c1b1035a10f20c6c1a7034612440c647858962111a3c1c23504091e0603982048eff011402384d28efb0fac29185188087011c02184068ef711ac273477982460b223bbc4f507091dd6051877380d214c23b8c2c105921d0413b81250c491dbe1ec83d10c491276251849d0c491db613782148ed702441c9476988a6127c35246d188a61b42326c1070c991d9e1a884068ecb01741c747638db213ac21d4761898e16f427c850c8ebf05ac10c475d8166017405a475389f21d4a372c5870b0a14f437284a30a211d6e1b483808eb319a4105475784fa074416346f589021bd23aac49f0db2144427c86d68ea713ec312475189f6142a2dec3550b791d3e03e86ab09ea0e0a3a6c48909991d2e03386928e9307cc16e4747877e0d4408e84088e8b17d43564743822e02823a0c27902260b0a39fc0c3049d07960fb81e48e7b13f42e9473b85e21ce62c2858c8e6f0d7c18d473589de1432399c22b04310db61b686028e6301ec29a472f83fa14c22e1c26b0b851cb61eb850a83e307c413482dc8e57)) (q (ReplayFast.packedGroup 6 0x178c2f383f90c62177c23183870a1a133431184d0870f118c25185510b3a02742d7437f839607542e5815b04da05cc10280110fe509f611485e90aae024c3a6806d07f2127c22c86d90dba144430b84fb0ba60bb413e8253100a178c1bf86cd00c608140ad842284ff045403380a084fb0b0416181d5022a172c13186cd02b61f6a049c74d00da0fe4137827504f609f413f85d30b9e12ac35085e7093e116404983870a160f741bf85c90f3a108e28285ca86ff0da408a80670c660284053859f06fe001c358843a81271a842f3849f0bc6024c1518215007e0574020843d0de215342a484230b4e1dcc38145578bd216fc03682350aae094c35285c900ea08140aa815b0b96117424487c30bbe0e6c38646a584b6159e12b85598fea174a2abc5570b9e16fc11a85070e9a01b41fc82c105861fdc0ea81d90b96056c35285c90216200c2a685590ace169c3b0849f08b21b64288861709de13ec106837f07c11d862df87f50ba613f433387bd03f61d840b2814f09ed1fd62e5815b046a1f8613186368aaf16fc11a85070e9a01b424785e306d20b0416181d503b207442e5815b0d4a172408587e10a1a13f43a985d30aae167a3f0c49f0fbf1ffc2f345078b7e09bc13d86210b9d0e1e24f826f09d6141c21e87e1070d077e0ef803e8fab047c0ec82c68f9301dc36047bf846a0d4a386c0210e191eee114815b0f01188611486208f4313e427d83c48f33143428784a30b390f1627683c4832f043c0cb46438c86177a38dc10f0e351e56061874301bd031e06383288f2701cc06187430ee31eb406f8763805219423a1c3c707921d0a007c02502b2004c007474d844a0dba38cc46b03ca1c640b38174811f023c05f80608e3311ac0f28795007d1c4e132873e8e1b04dc03a80b486df0dbc36d46ef8442173236dc2210b9d19ce00d80b48a0b07543a6421389d61414109436f8b7e0dbc10e86098c12179a2abc06304c608121b7c5bf0aae0dba315c39b0b1700843e6436f80da08741b785de8afb156c036457987860b9c1ba449384b60464249455b88660bf42ef839b004211c436c85e88aaf16fc10e806d091e12a62f1836905de0e1403b84a88a0b141421d44a9900e1cca249c1d30589123e1cb867288e311ac315436f8736008438c435382b61a921a7c3690fad0c860aa87da863b098c2e9419b8f420812036c06d0bc9065e08f854882271ef4249850c810714fc00c406d8226140c15c806d03360c8429c812302aa0b0c12982c706a6065c2ab806300ce01a410284ab069e0c741de836f091e15f4287850d07b606c43778677014a020c12e81fb0f7a13dc21b84710b150c76254831d0811155e0918353058e029c33b8557077e0ef42be848f0a1e0f6c37745578d5e12a2190c50305720c82255c2290b9d044e28182b90956044a29cc2250b7d12ae112832180da16fa159c46b09bd044e0368113033709bc13d85cf0452064438987d4832308a415941538f021722089c1910b7e048c16187c9058e0d4c0ea81cd0336054c190811282a7155c0a94191832216fa254c50f07a612a20c8c1230b960644161815b077e0ef41db82530956194c28782c7091e0f6c3778045014e0294031806906de0814041822904ba173c0fd871109ed12ae0c883bd0af912a62ad86da815713bc27686cd0416167c0558510878b0f14357442f84521c4a212c1b10bfd0646091822506a61024212834d091d044e08984f9083a143c21583db08c20642089c3bd0dae044a212c123044a0d4c212855b0812153c033862f065a029c18184a8884b089409184090ab60d4c16186db063b13b4407857c832310bc1b982e90c32029a041c5790af615642998539010607f421284f682a7153c09182c70c2610141eb84090ab60d4c254831d06560cb41ba806909ea13b4278850d036212ac29b832f0c3206442ac8533014a054c0af80828ddf15f438685fe8afb13f427c84fb04ba15f42c944a986b2165c2ca85770a8e13e4254448f858e0764377446f8c5e029c003854486430b0c1a9867f091e066c203851108de0c823acc53d0dae166c3fa454586f610240538047065a0c0c1ac80190a8a166a3a0c36b01791ce6173837a8e0b0ef41a684088ddf1d5c163881107b61bba37fc36909ed1b6e255850c8d9b13b427c86fe8d8713ec1e9850e8c0f1d0430346a580ea1e62303c7bf0ee101b603685ea8007030c001860700c101b603685e48c2f127c3b143fb88c219d2055c1b70ea5020611082c280db020405585d9012e094c2e7822104f60b0c08e85c904ca174c39e81fb07f601b222fc1c30499020605585d90102173c30b85cf08be08841a785e288bf173c22f82350042172403a87fa810302042e785d90c2f185c1df8097044201b427a823502b61f6c1bb4617823a09ec11082c304b6172a040c5d90b9e185c1ce82ff044202042f146178732117a2dcc23502b618da22fc5c9046a01d4102822102aa09ec3c985de86a3117c24483510b7117ce22a86a48aaf1184366406d84f60d3c2ad854f00da16f413d854f0ab6082c036811d0f1e0b1c2ab8408869f09ec1eb834f0eb101b6105806d0419000e27a81fd06ee0dd417480028ab70f6c40044ab858e10240d884aa8aaf06b4255434f84f60f5c1a780810be61eac288812505de06dc382861682270ef428886db0b16) (q (ReplayFast.packedGroup 6 0xf3c03683f901b901b60a883cf0b9209bc063806d0a41031e0148273018d054608f81d90591031e2a4853d0b3a1dcc2d581ff07c614041d584f702a2091a036c5d304ca01b2060c37d04de025c2f480c104aa1fbc33885e5073e0f3c09185210d82029426d84dd096e0bb400880c684ab1474077c3cf0ce1030604982070181031e18c85e705de177a060c26f00ee00ba049c5cf04e2174c03e826f04fe03ba028c36b06ed01162e483c90bc9007e00f827104de178c0c885ce803f174c12a85e3003e0112016c54d0b4e0b4405383e5080e1d9c30c800706f213b427884c6803f01442f2801f0ef2098a00fc5e50246173c137824d0986179415c852d0a3a146c32c83cf07e20fcc23d81c103960754194803f097e172c016815b0ece101c0d385df068e0cfc234801f05ee0c52028c26f0bc60fac028852100da098c13281d50f821722036c4c3049a11ec0e0806c80a3173c028826304ca07542e481150cb1014613783eb0a420934127847b0382014403180670b92030404980c680a309bc1f5824f00be130c290824d08f6070425f83910bbe118c2e7827904ee0e4c17682e30f6e121c337837909020142022c04504ab178c1378190808b174c022806704de03ba022c26f0362173c13c82770bca0114109c3bd0e71011609180290cb2029c16880450a9a151c31285ff0b4e165424283e5080e0d6418287b6839312cc19441b18fde19542f1418d81e203d4338412782560f2430840e38a46147428d83ef0fd90376296851c812704ac01f83c901c5012602f80488107094c39f406d889e12fa024c2290c9d00ae137873e805300a411280930586043c08a82c1009200ac03683f90ba613f4286850f0362020c38d819700d214cc2ae81ff0daa090a049c60b005700a41128093058604542e48265021e041c160804900da0fe409385cb039a020c03180c300560372093c5c901fb1bcc133409384de024c077c7130b91039e388842c817f1cfc2e440938052089408a827f058601dc04940838f42167428740298052096c112827f00ee019c08a80a701de024c1638677017e13b427c84fb06f2167c29782e305d2020a05fc2250a1a084c287409384de09ec01ec5cf005f12ac10b40298b9200bc08c815b01ce00bc08c825301260ae4112806d07f2174c13a84fd0a1e143424c81ed0de6081401e818d005202fc01f403d8ba613f428184ab045207ec3de8283007a1f8c0ae81c902fa158412440e7805e0464129815b0ba6089437982050956199c03b8060805f1724061802e80a30dac312403984521c62017c25300da00bc37980dc805f049c3798253005700ac2b28345092d00ae15c850300da00e40648155012600bc1e4802b01f900be017832906ca0144128847b01ce138c2ef84671012179a06ec0dd0276194207ec65101bd00e61028229049e09440df80fd056a037c01c83c9005d049e09385c884271c04212412780da09f4061825300da01cc3d6876304cd046632d85ca821708d423585f881cf0d7c23584e28007084c28385bf06de01b42ab810b01ce172400187bf0b95000e1b785c904aa174c03a8563076a000a073c3f906de0b0c2e480e7046a049c1a985ca8217042c228845508c20bac2b3811885d7096c08cc2c10396179c2ef839b06be008411a847102f21cdc22182ea821703bc18f85cb0216094c2dc410b85820b0c08c810b0ae217fa18fc0ef04b6124c16082c3039a042c2a680370a92169c2da855b063e14322adc4eb0ea60b9c2468428863f0fe428783cf0ab612b418f841d0cea0f8417483690e5e13da2adc6170bbe156c1cd85888427084c2e7462380ee113206bc2e30d1a035c34c461788ae066440442138b7e08ac10987de8c1709d42e945f98042191a2d7c44f0bcd0586105820d02c2057c356457d87ae1d3a2b2c47904a10d6e2a3859506b5154e210843a895301f4254455182ba1b42254c7770d550c5e03e83dd1016083a109c06d0b7e12a418b85e30c56177c22d82ef042512a6254826f0c4112a60368317095215f2247c071015d113e11486a0889b08a43af4391872a0e42211c229042d087e10f827e87bb1cd43554387872a0bea077c4c30125039e07380eb09de0832076c0ef01da19a4106406586d21c72007c065001d0dfe23087c2861711a4185400f85ca003a18bc22b091d099e133879486170e6418b427d84ce1d0a10cc13f0d2d02ae13487c6813b076408c82c881271d342ab85e901261f5410c85cf061602ac034809d00fa1f8c2f884ef0e5e0f7c28684a30a9102763a68093061602ac034837f0faa01b41fc809d00f20264163875703aa1524356854d0aa61cbc2d3825d041608e427e814f0e7a13dc1b583e0813b1d343ea827d061602ac034820f041a05740fe872f013a15940e8816486ff0b0c3fb819701320d2e397820c86171d343ea806d07f20454033827f0eae01f403c854d0b4e1c0c287880d07861aba055c74d0faa01b41fc80ab021e1c82055c0ab0f3109f624f84590db217e427784ed02c2057c10686ad00f201a42cf8752843317a42ab80930e9a08a413e85e702d6086403b827f0b920dfc1608253013a0df4360860b05da081430d815b08a2113c2e584990a0902763a682c7021e179c3ea806d0bc60e1c2878511101a1b9427684990b3e0bd4226809d0bbe11741a5830a870f) (ReplayFast.packedGroup 6 0x119c2f3416188d2179a0a9c4650bcd054621986d2829f11242f3414d888e179a0a4c44b0bcd051e22285e6827712dc2f3412b88660bf2093c43308d9047e21982fa82331224394400d8cfe00342144115844601e408880a0821f001c001410d83e60a52084c01102e503f6010823702f5031e1df80c6802b127400a84cc81e30b6416e81f90529038e1b1803b08d6139c260819081c313f431340dd80f2042405040c7821a1012060c3bf0d5102f616e82d9053618e205bc0710d8d026e11780870f46192a04cc02108d205da04ac089071d021616e82d7027e0a52041c13f05b901ee27e85ac80e706fc23e406d84ca171202fc36309cd012624d8552807b019c2cc403586460c9c24b402f810a1912016c3690aaa0e02014c383070201fc2b5401f8da21b640ae876c802b142c28881af0ea5004e35d84ae800f00a42f58225007a005400385d304ae1722003c03d002a172412d85cb005e00542e785c900ce045400f80130bca0efc163827f014e18bc2a7840900f2001c181805f0a89004e00a85c90b9e019c08a801f005a1f54163827f014e074403b807900fa15242f183eb00e6004c39785310c32082c0a4855e8027004c2ef8391023d00b600a85cf0b9209fc2f4807700fa00b42f1402f854a012432e402d8fe2025200ac03d006a005408c82530f75005601e80350232033400f80290ba6173c0fd802f0bca048c14187e304160b1c03685d303f6082c0d682830a92083403b85e5031e17fc22e801500c61dcc0a6814900c202dc37685010491005638281fb041606b414180370ad214dc2a487e305a200b4312818308e60052036c123003e0b1c014854f0cee175c1de83b7014e0f9403485a50b4614cc2ae8577029a02f427f8248805f00d415c85d30b9e07ec00f87e3041a178c03b83eb00f6026c017807301060fac03685de805f17a43f7802e81070e4c17187ea80f700d401e8119003e173c2e981fb0fc6178c1f5820d00ee082c1fc818f019a0b1c0d6816107261fc41c882ed0bd2051c2ef87d505c60c1c03d84c9029e0524215407b850600dc2b485370a9207ec105877302ca0054087849b086e13dc1b5818480e71164231818d0bcd00562c2820b0fc61dcc2998165014e005422c800705e21a3c21d406d872a0e3201ac035007a094c036403580e6063c03d8239019a00f4129801f0052056c04182a70552173c2f2825d0de600fc091857b0aea01040f585a90b6615bc2a5847904961dc416383b50d960d0420283a5092a130c0ee8035035a1f2c1f2407380f6020c153803d04a60ae404b807301860184128809901c1020e041803c80f700f4129879300f502561f5816080f700f4129806d007a0fe4129801f012e173c063807b025601cc061873f00c2094406f82a90cae01dc04a86bd076a0104106851909ea07f41bb83750ee6165c2e580c10fde0b9c17181d509121c22063c3cf07d615fc2f140998d7e062a03dc2a7049a0704290406d854a1cfa02fc1d10c3100f601485eb044a037401e8207003e03f201ec03d0bca04ec06e805f0bce148c25b851906d2188c374405f8276031c034806701ba148c1b48455083603c415282ab00be130c00f8029012e174c2e480e3008201b4374809900f61e1c15f406d8256148c391806d024e19e203dc41b08aa0da403d87310a7a15242c085b709fe14042bb84af05ce10f40a48640818f04ec22a869d076a1a3406e852306d2106c07882ab00be025c2ef80e303121724095806d0a2e031a09dc05f0bc5037602f85e30b9e062406e40f18a3a146c1e7849907061b9c21e405f803e017c10380f101fb17a425582c3058204540ea85c90b9609b40ad815281e3017c078803d0bc903c629183eb0fe21df407187230bce126425d83650836115421d82ed072601dc13f85c90276049c33c841480bf00f42f280f1003e173c2f4818900be05442e485d3020e0b040ea80fd0b9503c601e85e503120ae429183eb0efa195425d85c9005e03c4093865683230d8c341418d8722177a071c6c501c505860b08392831304540a8411f823e05861c3838c82a3007c1614015802a029a08fc39300ee087a087c4ff0a020f12078c3eb076607243be4015802a004c0b040dd80fa007c33887e3041e0b0c16081fd035a043c08f81230fa6065a063c46b0c0901b638a83a1082500be32a83eb0a32071c25982af025603fc01787a70651017e0fd801f041a082c14182c3058202640d6811f032e14f42ae86f9048602f43a083a906ed00f600f8612805f0f2438b401f805217ac04b8539003d00ae03383bf0d39007e036801f04de00ac2e4827f00ee01f401e402b86d2094c137802b0b9e00bc2e9823d047613dc20d85ae805f173c127805f005d01b600f82bd04de01b42e48067018e179406e85cf085e028206ec3bf00ce00a413b827901ba029a063c01f0bc601b42e480c704b6172c12b85d304a609bc12681870312019c15e82bb03620fac291845d0a4212fc050849900ee03c41c88393014e134426685df0562011c196848105c6173c1bd82770f490376168861f08120f9402385a0818f09bc32a851d0bca0f3c30f402b84e200ac2e940c188a2115423086430bcd01b6036801e8127063c35e406d84a609bc2f1819104de173c138873f0ba5007e00f836904de0ae404980c109860634217827f0ce2)))) (q (q (ReplayFast.packedGroup 6 0x7bc1778461083610ec0db8157002e0974244842884bb0bbc20d8461087610a418383fb091a0db41ad87d701e60e12122c10f00250896242848d0aed066623083e680ff01fc204414187a61d4203fc3a7080d005e171841b08c210b4214815902ae1214246807f0a62005a092c3b706e9048e3f285d2802f048c0928541002e0c341ff837506d6180a03fc41b08c210a4216819d0332055c0ac82c9058a1964112826f02820bbc29c807f0b9d05060a087fd0a8615a20e8c48d090a118417183ec82e30dac1dd83748227075c33d404d893e0bc42c385850226198c266804d069a14f414687548227120c245873b0ea21632088c4fd02250406168860281ef01c4021407982220a3403c40ed84be03e2016c3b102020e1a014c36908ba19f411082e705d200a412e827703a2133426981b707fa082c0fe802c80531dbc01440498092180a03cc07901da0f6c07b402f8c7205c40174209899a082426541318a16143414683e0816b13f413786d90165026e15f82d902620b5a00ec369067e00ec00e809b0c2a02d2098c13103cd02ce0b58161016508fe15f839e841301342b641eb841e154410a416582ba19b40b54141887610fc0db8162825f0afc1e382da81c70a6416780e2817f05ac0b087dd016708b414d82990c721ada046c46b0119026e01f85dd02820c4c05982ed0f910236010833f0631021e11f84ef048901fe2c785e280df178c117808d043e1ccc211807102ce17ec1cc811f045e17ec1ae808d00de01843b580ff07620ecc32780ca80db09fc2ea809700da006c32580030bc101b613f85d5012e000c2f0864b010e047c11787cd00e202b404d81070282171c1cb83bf0b761daa025c141025e00fa021c33f0d9d00ce18784de801308dc3cf400180020a1413d8009009609bc05f85d280130f5c000803305160a341b483bf0eb6010c1ba803708020024195875309ed012e025825f00d9012e2e185d0808700dc1b48375060200a201bc04b080900ce27a82090705002627584350e5900060048001044608841eb8207069e1b7c34085e90ba617642df85df03d6097c0b6815108bd002600082230066194c27584fd09f616fc2ef85d30fea0b8c230868d085a10a400483ea80670f5c0b087ab0a220bb418b40018afa0f5c2f886530a2219a403f84ed09f613e424c820b070205740db82ed0872053c1978451080200cc2a3803700521d4c29f856906620c3400b800102c900ce1eb865309f6144427c85f100fe19a410581b709da0e0421c832f02ba1264176814f08a200cc02182e30619012e0258400806700cc1eb86530a220fdc27684fb09f20e0419782f30802160c2c285770b620ccc26984ac87f30afc0a182da87ef0f5c2eb40bd845a07d405e82bf05ad02f615f80bc87eb1ab43ba854887e70a6419e87ae87e30afc0f8401385de106c171834f0d8207bc21d84570cde0c1c07981b70cea131400941dd82d61ea40ee43eb891a12141f543ef88c20b8c21487b708621c94278841f00120dd429d83bb0786164a0d6c17702d606b21f6c37506f60dac035837107d7055c301408f885201ac388406f810e01bc3d1808f007d0fa622d82ef087509ce17d827281c707dc07143e782b20b9421643e382aa19fa07cc23105ae0b6407c8638879701c43fd4201840205ea05ec299028a02f205cc0b90c050f2611882d705b204c431c41a7834e069402786488393056c11882690f01007e00f81c8878f04c40a2803e86330c3c18c439f88d60e7a1e2c1e509cd0ece1d8838c873b0afc0a2813107390c5e24c814685d70bac1b14313862e0c4a1d5c2d905ba0a6c0f043a987ca16942d185850aee0bc402443a5862e05141bc43a386ba16221cfc30f09d10e7601f81e70316139a158c33f02860d8a0f5c46b03d5090e11b82b0827f04fc12140bd845a02f21cdc3f90a550e5e1fc839c872b0fe41d1439187f20f2a1c7c3f90a590d9e1fc8366871b0fe41fb438787f20fd21bcc4170bc90dde20a85e486df104c2f24365882217921b1c4190bc905060a085e4828b05142f2412f825e1792098c1310bc90d861f385e486bf0f1c2f24143828617921aec3970bc90d4e1ca85e4867f0e6c2f2432d881a1792191c40f0bc90c7e1b285e4862f0d842f2430f86be1792185c40b0bc90c161f685e485fb0fbc2f242fb87d2179217bc3eb0bc90bae1ae85e4858f148c2f24137826e179215fc5290bc909d629385e4827b04f42f24149831a05220f5c1f504e9044e142811283bf07ac0ef42bd83d209a430642bb831a1d9215ac46b0f2d065e10f827d032e024417c42b1827e19ca042c25f01090abe0fa8084812b0e6404a41bf82c206fa13fc08700e208ac10c8299042d09f60b5822d0d720a641074275846e1ad2096c12d03cd02560c6809484e704ec28c426783aa0b1212ec1d104ee0b1a12ac295049d092e117820e848f08bc0b58098848707cc02d423d852a00fc07c82d481d70f6c0758404832f05dc0cb423b879e144a071c43301c5026604c85e68227044c2f34239862e179a10fc44d0bcd083e35085e683ff18042f341dd8bfa179a0ecc30b0bcd07263d885e6838319842f341bf8c3a179a0d8c30f0bcd06b63c285e682d305a42f341978c36179a0c6c2f70bcd062e25c85e6831311042f34185897a179a0c1c4b10bcd05ae0b585e682ef) (q (ReplayFast.packedGroup 6 0x85c32680ac807311540378077011619c401c83d907a204642f440a9815204cc31e40038616173c22a80170bbe025c00182b900420c3416482c1020e09bc05682150116059401c8499071e0e9a186c1cb03aa0ad42f4430b8fce1fa40e585e9056a0bbe00b85de856708d40fe811d002e1f4416485df0bd2072c15a41fd84a6096c0cac075040902c622a8235004205540ad867f0c820d7c038848d05d202c43038603032a07f419840b1856602b4058810707320c342f142b380ee02242f183d10ce1024e04983b0804f0d24013422985ee0eaa0fcc13b04f60e9a0c1c29d04ea0b6a067c0cf049901160f881a70bbe0ed4022835d0fb2178a022c23703e2069c02281e7057e050c16e83b505de177c0e8826a808b050c15f81f5046e0b6c081848e806707c4019833f034e0d82019c045064a0c9c1e6830f006607c423581f90256069c2ec8361021e04dc16382f706f101161878033076a01140c184990be60bb4114846b03f108a619f83530b7e061c2f141f986720c420c1c1f103060b1c18782b2830707c408781a70bb100ce0f883b5006604ec0c1810f0bb201140e881a70bbd00ce0f883b503f2043c2ec82bf0066177c1a0846105c60dd41bd836b07060dc20fcc1f1076a0b1c01985df05c61a6419185e283e302341e08229011a043c0f885d8811b05b4163832307f20c3c16383fb09ce02340fc81e7053e0bf41ce408d858e0c2c1fc812b011a0d821fdc46b07f30ed423f83418bbe1184171872a86470bdc1d641f183e211fc1fc41f182ee07c2134c5bf0bbe019c3dc422982da0f120f8c2bf02da0d0411881f507e6139c1e68323064e09a40f8416d82da08c40b6823506c105b623b834104d205b411483af81f202f2114c5d906c2135c23f810f070204ec18083af04520fe622b85de82db136423b84d506820fdc0e2816c87ef0fdc0ba416d87d60f040b6813a87ef09a40ad43f3827a09ac16e43f18db6176214fc2a1053e00fa1e2c46b061e0afc314430b82ee0eb41d3830b020a0f121f5c3c703b50f0608785d8866b14e42ec42e1853a0eaa013c48d0782009c170833482a7152431282250e49017e0a9805e87d3117428243e7873204aa1f0c3cf00ee0702019c15300650f6e15283a687af072c3c643cb85ea19ba1c2c3690ad60e121d9c2ad075507960f2877a819b126409d841b07d100c606680308197033406540df81be1722086c10d0b9104a609485c8827304e42e441338266172209ac1350b9109ae13585c880eb01d42e440c5818a1722061c0c30b910e6e281839a856f140c15b438d8a060e321d8c5210bd50eb628c85ea875714742f543a78a3617aa1cec51f0bd50bf617e85ea84eb09d42f542a7854e17aa154c2a90bd50a8615085ea853f0a7c2f542ab855617aa156c2ad0bd506160c285ea852f0a5c2f5429d853a17aa1c0c4bb0bd504ee09d85ea859f14542f542cb8a2e17aa152c2a50bd509ee29285ea803b012c00e400d88360032138c2cf059508fe1df8270841707ec105417f884205fa114c33f04f504961b5812481c70a74071419b844e066a0fbc2210c1d077611481dc806f056c01b41a783ea08fa02bc057034d06460fb819085f712640ddc1bb0bd5036e17d85ea81b3036406d8025017109c6033811701b5082e138820a84cb09942e442c7858e17aa17bc2f70bd50d660fa82bf07010abe01083990795002e1db800a824f049c2e44239844608e201bc0f903d200da0e1c233055d053e0c581c3029d05060a0835885970a64165831f09d1011602285c881e3097c078439784da07a43448036872708b41f94361860e17620e4c36103910e0e0ac83ea80e712d4039438182861b221b6c2e705d21c1a1afc41d090a10aa1adc06707590d5611b83f8808b0334022434f823e0e4a0e8c1d107dd0d3603180750d261722199c06300ea1a741df85c884e709cc2f5433182be1f3a09bc1370b910cbe00d875c86431dfc30c40a38c32028a090c1210efe029a18cc33f00421e2c00e413d827a1722078c2bf01e2026a18bc45d0d2a0c843db431384f21892186c3d10e1508ae00d80b7845602da00ec01d007d0a6e15f829a81e30a540a280f0855f097c1574307800e16fa0bcc16d02f10196174806480d30ba40348690834f069c2e541df83be172a15ec3ab0b9507fe15e85ca831f07fc2e54035831e00d2085c10b0b9502ae05585ca860312442e54293831e0a4a064c18f019107c60f885ca83c307842e5426d8c5a172a018c18f006109a60c7849683d307a42e541a5834a172a0f6c1ed0b95056e0ad85ca821b09b42e540f984d2172a042c25f046a021408680f884c318fc2e541c986ba0dba0d1c143046e03da0c3c0670d39049e0e485ca819f061c2e540bb82e605d40108126806f068c2e5400b86d60f4c27d850b09461bf4075826105a2049401b84050a6e157400580cf0a66160405d42f389f21c7a177c1430466076e1f885ca828314f42cd404d8836127c3b485f502820bc402685870b0a15cc37a84cb099a0d540ed42c585320b5a158c30f02a60e72071c0e3016509ee187827a82ff129c0bf8474808b0d7c022429b861e0ac2022c045065109ee025837884ef07ec142866a84c31bdc01b854884bb09842e541ef806e1bdc3ac406588360b8c17380648333106c0cc841b08c210b417784610cde) (ReplayFast.packedGroup 6 0x1cac2fa82e70e1e14c42c18549018e01ac1ea82f10091012e0018021046e09fc0fa846b0096000c13d81f5046e0b5c10182b4804f008411b827f026a009c2f48489008f09ac1f180da804f07d413d846b00960b6a003c063077e01ac21580070bda1c4200cc41b08ba122433f81570852019437040178a82168c00c83e5008e100a001c0030bb1001e083811b01aa02b40d0819f00ee06ac1c240038006001c009806f004e1a9c2df825b023a005c036822100fe1d1c2e6407f849609bc133406d83aa096c34f4017802e01b437787d0804f01bc0098003000e17a403f85df002e04ec19a801708c2096c08e869f039a074c01385bd04de16fc2d785cf04f20ec41e78405080e0ee4303815306be0b94046407f80de004c001800704b6047417781770276028c040847f091a12142e783f10cb2072c2718607068e01fa051c23503ba092c0b382ad0ff102060018013077e0d04037c06f0006001c009825b023a0efc133826f080a0bec1f4406f86c2004c00380030bd211ac17f825b023a00841df80a3091a121403781dd07e2173c20482c9010209e405440a3804217a4235811d077e028c09d81dd07e20292054c1cd03a60502052c5bd04de06ec30f406f877e115420483ed068e0b7c03740a388aa1cac16f8409068e01ba046c15706061ab4052406f86360f9c18a404b8cca05e2014c61907e9001608a80a2800717641838013000e000c2f485d9046a00142e7806f06fa012c2ef802108d6077409580a9066d001603a8221000a177c2358029011a02c404a813b0bc6051c0a682ed02ba1b0410580770ba6030c030408d846a01d4102830d04ca048a014c075000a177c2358221046a196c0fe80b1012a030c09d81470052178a002c221046a025c23082e3002e0234092837d016e123424282250c0e160c2a0819d05ea1a4418480050ff902de11082e3024a1184395837f0e4a0ef40aa81fd0c0d00a617687c900c1000e1b08013000e176403a84c3071e12241a883e90bbe126401485cf07b6196c05b8003048d02de11a81550f361822014c45d06a2177c11a807509121fa411085d304ca08140aa80b106be10c404a80290bc501ae39383d90ce1016e173872a800f176400385bf0bb2004c0ad8235021a0efc02d85e90216177c171869300c6081434c831d00de07dc2e7405b802616fc2ec823502b604341df811d098611741c787470c3e10242ef83cf0ab207dc2e7806f048e17b41ec84a1076605940ef80ba80630ea40e0401d88ba17a2009c01d04ea004c11681f9030618e417e82e08027007413a85cf01fa004c018813300b616fc03582290bc501ae13a83c9044601f4077839d00d6041c1e382d3030a0e040e285e9091219fc0aa8109014901ae13a807d01de0e7424c82db039607d42f4845d0912133c1a38377076a061a02dc2750286079a018c01301ae0072009c0fd003a09d414b82a1053e174c31c80b7019e039c07c801305ee0e8c2df835b019a006e2df80670bbe09a41c1855e802709d414f80b701f2039c1508639019e173c14b85d303f6051413785e30fc616fc00d80f701a2177c02d803100260c7c2f440138bc6122400983ad0f8605540b9818902f500c60a2813f06ee0d0c018405b8bc603e41508639019e0a7c0a2827505960cb402d84e50bd2122403540cf88ba033c2f4405b8c72016c1a28030826709d409e826b05b103f6118801c81cf09d4150863907e5035e13a81fe81a308dc19740cf88a2115407e40cd86a60e92047c25f049901ae17183690d1a05c42bc808e8087057c301401d8bb2001c2df801d00d617642f18043009607bc2ef404b845e0b8c0cc860880870fc42e7823500e202342ef833f0042010c3c48107026e012c12d87d10bd20b1c187838103c902362f182ff05c60be40cc80cf0bd2033404640cf89121fa41f7831704ca174a04ec13b02ee139a046c177028d00762ec80070b7e176400e806b85ee0e8a00ec007003a0b1c2f485bf011a08bc037836908ba06540b380d70af201aa046c3f10bc6173c0ad8235032a094c04e85df00421f84067401d800e16fc00e822f02ce012c046822b007d01ae09985df05c60fbc122868d02e20dd424087f50b5e01ac06886030ba609bc073814b010d04ce025806f045e0c6206bc2570266174a046c2fd076500761f885e30b9e00742f4808d0bbe11840c7408d83da0cfc187808d073d00760ca815b046a097404e85df00420074067c5d30fca0f5c105401d84c6033c00e82fd05520eaa04ec7f7013a0da42bc82e307de035c0b8848106260b0a12ec23502b6094e1298636831f0334122818f04e60c020cac15b046a043608681948027117400941ef867e162a0b3c16703dd036e03a8782811b023418080db06c9017e13d805f00710396116829104ba0a8c07241f9853a08b419e83c683cf0b6c31c82fd075503f613a81f881cb07a411682d48107079c041409983f6008407e80990c720b4c0ae80e5015a01dc3608211050215aa152c27b046609ac09a82d905ba0a840f342a385460f1a10ac29d0b5d07e609d84e7063e00e20f0c2bd025204e40f082c4816f05143a440a9815202da0f7c2ab042904ce1528620819f0a9c067411981d607ba045c117080900e614f81f8800708d4001803905dd000e10280030ba60acc132403985720fc4010830d0072))) (q (ReplayFast.packedGroup 6 0x17642df874b024d002600085d9069a02aa002c0010bd200142ec85bf0bbe11ac07c80ab02b608c43da80090b9e0a640cd40098446002437940058216177a000c001000a1224009823107de09ac18b4001801a004c00085df0b9e02fc20d8003000a127c261801d091219fc0ab86d10852133426581cf02c60b9c0eb8590801b177c009800100060014261801d0912068c2df8223001a058400785e300fa15fc00a8016801f16fc111800306a6003c01081550ba6097c15d86b2802f088c25482ed047100561ef85090d820a2c26681d70ad5003e0028003098600742448687002d0006001810f000a00042ec85df0b9e02fc13f801900d50006001810f000a130c00e84890002004c2ef839b0bc6003c2df8223009a01e408980230042045c2e9878f0bde03b424e801504de073c17986d6801f000c00085e3000a130c1cd8095010a003c2e9401786a606fa006c0050006130c00e8489093e106c33f800d0bea1334265842902ae075c19583570e8a00a42cb828d0695003e0018005093e01ea003c16106a6063415d8149040a05bc19b40058bd20014001810f0bb208c407882bf03ea0fcc31a85d3000e025c0078177002e006c2e780bd041e05ac0d6821f059a09c41fb81f105d602441d0401b8bbe0b8c2308067012e000c3488269032609da00bc23101e207d415f830f05620f140d3827d05b605b40c58377020a0ada007c0050006043c2ec8231057e07d41f9800700ce03c42e98635002e173c00d85df001e00941c9868d0bc50096171803b025e09bc22a841b08521904246848502ae064c05c8086803702f411882bf03ea0fcc033846b01c604bc16d863b03c6041c03b8011013d005e22a841b000613f404b82bf03f60a143f185e309ee0dac00d830f078a00cc1a9849904760d92003c003000a043c2ec85bf00060afc0e185d309fa050c1ac804503ea09fc135829b06aa001c0bb801705f2053c15b810301fe01c4030401786ba07241b78305019601c43514007857e070c2e9827f0b9e07ec20d80070dfe178a003c0450536177c15f81f506aa050c1ae81c906c60bac1b7831f06520c1401f845708fe01ca002c5e9000a005c03386930026002411180070bbe09f42e74007802e00140048223022e0efc033869d0d26025c0098455000e0b440608405079e00941ca811f0716176a012c2310b9e00941c985e2804b000c02086b90dc612940b240178b7e004c0028233000609fc2e780650002177c15785e28013019c08b83bf08dd00163798013000a002400b81970b9d005e001822304d608c40fa817702d204442e980c3019208f41498139064a0e4406f4005802609ac37987c508aa000c0048007002601a4404835f0bbe005c2e7822704d600142e980c30d09001600184550c820d7c404800709fa0014301836d03020da40ae869b0bc5005e13582070446005c11885d30186094412a81510d71008607083e10ccd005e14287bd0d86010a004c5bf0026000c1358075046604d413f85cf0002005c2f180090112018405780ff018a0e641c6834e802f178c004808900c208640b480ff007d004e1e08002800f0ef4246805a800b0f4c1db81188007001400180f9002602ac0ad8063000e16fc00b802104f617a400e80250446173c14e819a804b1d2c2ef83bf022e0284015808b00ee03cc2f183cf04260b44018402182b607a411880f903fe0b7414b829f00ae013c029803708f20e5a00bc005024e000a003c00504c2000a002c0350bd200740178003002e004c00382150b7e173c01282ff0446045c1df8067030e00141688115014e055c0ac8046800f00bc00180170026009c2f4801d042a173c24483bf03a21cac2ef82df05d20b9c38781d90bc60ccc34e8007052e023c12f824f005a024a003c5df0042058411886350ba6001c0aa80990d65009e0018231002e09ec09d817703ea012c273803900b201541008026805f000c00b82150026012413d85e9003a00bc2e780238b7e09ac1118023000900be001823104fe173c13580db02aa01d409a804904f617a400b802f05aa197c1378297053e0b3c2ef85d3048608640d881fb00ee05741084035800608c400b827b027605dc0fa84e70072016402a82dd040605ea002c489022613cc1bf8431085601a420f8005039e06dc0dc85f6800b1ab40148005041a03a41b980f50809009e00b8003002609ec0bb813b03ea027419d805f09c20b6c1b380350542086412183ad07120e1a00bc0270006004c00b85e900da006600c85be80db004c0018027002e17a4035c26b091219fc011c1550de61aca00bc27b009216fc01185cf002e01ac2e9402383ea08c413d829d042e059c16d80fb007e00940c8847f004500963a585de80470f8c38c401784f601242df8223050609641df8067047e005c1bd80250cfe055c011404984d608c402481f30c720a7c09482d880d70a5c076404984d60b5c16e8139053d00f60338100802f045c1df874b007a019c317835b014e0ba41128016808f14c400b402384b2045c1df823f00ce0b9c06c86af004605fc29a4027804e17a424484570026009c2f48489000609fc02480470005009e001802700260a9403285de8097012c16b812d05b101961df81d080970a84041829e804f0bfc001801304fe009c02585e90093114c244841b077e19fc0ab81590b9e) (q (ReplayFast.packedGroup 4 0x1c111821d00ce004c00080f90006173c0f4815b017a03942f485d309fa0fbc23f81a503d61ecc0be826f09ea09240698240800f000400980090b7e019c008868b0bbe03e411880170002056c0098231000600242df806700221a2c2ef80f908ba1a742f186af06f601441748007001a007c2e740118026000407c8015002208c400bc5e901360fac0e383c4802300242df800308ba00541dd80670026000407c823102b6001c3c882e9001a003e2e780e50ba602d40f5400d800207a417f8003021e0374007800d05aa05843da8175052a05743de85d2800f00040ad801303d208c405580090b7e019c001845d01f211fc37a81a50b0a017400d801105aa09bc003821b003202ca003c5bf00060bfc2e78007093e1da41ee82f0800f173c2df800302c2001c00b85e28023041c1e380a7037a0044136401b82b607a411880f903fe015c16e4015801216fc0338013000203e42ef801508c2157c2f48155057e09a40ff823108fe015c0ed401585c60f0c1dd80090b7e019c0098001000611741f7868d0f66120437a84ed0b0a178c055823100ba00542e7869b043e006624f8164802b15dc2d180dd02621bec24f83ca801f041c1e380a703520c82004c0090025003600080030836127c2fa82088013000413040058006043c00080050012) (ReplayFast.packedGroup 3 0x380050006043c2ec800d040e0024001800708ba043c005800f077e045c03386e10c5e1c3c35785ef09ea0ba40758001093a143414781b5035e06cc37584cd007a109c3e740018006001c22e8289050e002c08780010ada1bac312400f8002170400684c3000e000c1cd822d03c10036001810f0bb2001c22e80030016002426180010736173c1118079003607fc055847f04de018c379812105e6084c1df86af0df5002600485be800f004c0038001024d001e0098001001216fc003821d0446004400685df0002003c001400d801216fc03382e3001a0dea008c5e9075e173a006c0090b7e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2272159 : (runProg 6 (evenMask 217) (s2272159,get4 s2272159 0) p2272159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h59 h60 h62 h64 h73 h84 h90 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u42 := (R (R (R Z4138 u62 62) u106 106) u126 126)
  have u50 := (R (R (R Z4156 u62 62) u114 114) u126 126)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2272159 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u90 Z1331 90),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u1 Z6 1)⟩,⟨(R (R Z515 u3 3) u9 9),Z1564,(R u50 Z2754 50),(R (R Z515 u3 3) u9 9)⟩,⟨(R u71 Z746 71),Z1819,(R u57 Z3124 57),(R u71 Z746 71)⟩,⟨Z1028,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3613,Z1028⟩⟩,⟨⟨(R u84 Z187 84),(R u60 Z1401 60),(R u57 Z2499 57),(R u84 Z187 84)⟩,⟨(R (R Z569 u44 44) u140 140),Z1589,Z2813,(R (R Z569 u44 44) u140 140)⟩,⟨Z776,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z3263 u123 123) u125 125),Z776⟩,⟨(R Z1102 u150 150),(R (R Z2273 u106 106) u124 124),Z3750,(R Z1102 u150 150)⟩⟩,⟨⟨Z334,(R Z1469 u157 157),Z2627,Z334⟩,⟨Z628,(R (R Z1628 u64 64) u160 160),(R Z2858 u103 103),Z628⟩,⟨Z802,(R u101 Z1939 101),Z3352,Z802⟩,⟨(R u71 Z1171 71),Z2344,Z3961,(R u71 Z1171 71)⟩⟩,⟨⟨(R (R (R u73 Z436 73) u89 89) u105 105),Z1528,(R u60 (R u50 Z2661 50) 60),(R (R (R u73 Z436 73) u89 89) u105 105)⟩,⟨Z703,(R u50 Z1724 50),Z2907,Z703⟩,⟨Z935,Z2055,Z3449,Z935⟩,⟨Z1210,(R Z2404 u39 39),Z4113,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1353,(R (R (R Z2461 u44 44) u64 64) u176 176),(R u1 Z43 1)⟩,⟨(R u73 Z523 73),Z1569,(R u50 Z2766 50),(R u73 Z523 73)⟩,⟨Z759,(R (R Z1842 u44 44) u164 164),Z3231,Z759⟩,⟨Z1058,Z2203,Z3661,Z1058⟩⟩,⟨⟨Z287,(R u90 (R u84 Z1422 84) 90),(R (R (R u50 Z2562 50) u58 58) u178 178),Z287⟩,⟨Z579,Z1595,Z2821,Z579⟩,⟨Z787,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3310,Z787⟩,⟨Z1129,(R u37 Z2285 37),Z3756,Z1129⟩⟩,⟨⟨(R u7 Z342 7),(R Z1473 u157 157),(R Z2643 u113 113),(R u7 Z342 7)⟩,⟨(R u73 Z644 73),(R (R Z1632 u64 64) u160 160),Z2875,(R u73 Z644 73)⟩,⟨(R u1 Z814 1),Z2022,Z3384,(R u1 Z814 1)⟩,⟨Z1177,Z2370,(R (R Z3978 u62 62) u126 126),Z1177⟩⟩,⟨⟨(R u42 Z455 42),(R u90 Z1537 90),(R u84 Z2683 84),(R u42 Z455 42)⟩,⟨(R u7 Z713 7),(R u50 (R u42 Z1732 42) 50),Z2911,(R u7 Z713 7)⟩,⟨(R u84 Z950 84),(R u57 (R u42 Z2067 42) 57),Z3505,(R u84 Z950 84)⟩,⟨(R u84 Z1219 84),Z2411,(R (R Z4163 u62 62) u126 126),(R u84 Z1219 84)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1367 u59 59) u155 155),Z2482,Z141⟩,⟨(R u73 Z535 73),Z1580,Z2783,(R u73 Z535 73)⟩,⟨Z765,Z1865,(R (R (R Z3236 u59 59) u64 64) u191 191),Z765⟩,⟨Z1078,(R Z2221 u123 123),Z3668,Z1078⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u90 (R u84 Z1431 84) 90),(R (R (R u50 Z2567 50) u58 58) u178 178),(R (R Z298 u66 66) u69 69)⟩,⟨Z596,Z1601,Z2833,Z596⟩,⟨Z794,(R u37 Z1910 37),Z3319,Z794⟩,⟨(R u7 Z1139 7),(R u101 Z2317 101),Z3821,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z1498 u89 89) u125 125),Z2647,(R u71 Z363 71)⟩,⟨Z659,Z1639,(R (R Z2884 u64 64) u184 184),Z659⟩,⟨(R u1 Z830 1),Z2028,Z3390,(R u1 Z830 1)⟩,⟨Z1191,Z2383,Z4050,Z1191⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z1554,(R u37 Z2712 37),(R u90 (R u73 Z469 73) 90)⟩,⟨(R u7 Z722 7),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2926 57),(R u7 Z722 7)⟩,⟨(R u84 Z1008 84),(R u42 Z2126 42),Z3550,(R u84 Z1008 84)⟩,⟨Z1223,Z2420,Z1223,Z1223⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z1391 u89 89) u123 123),Z2487,(R (R Z164 u3 3) u20 20)⟩,⟨Z547,Z1584,Z2806,Z547⟩,⟨Z772,Z1869,(R (R Z3258 u123 123) u125 125),Z772⟩,⟨Z1089,Z2258,Z3694,Z1089⟩⟩,⟨⟨(R u71 Z320 71),Z1447,Z2613,(R u71 Z320 71)⟩,⟨Z609,Z1606,Z2839,Z609⟩,⟨Z798,(R u101 Z1933 101),Z3324,Z798⟩,⟨(R u7 Z1149 7),Z2333,Z3854,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z369 71),Z1508,(R u60 Z2652 60),(R u71 Z369 71)⟩,⟨(R Z675 u142 142),Z1655,Z2889,(R Z675 u142 142)⟩,⟨(R u50 Z883 50),(R Z2034 u39 39),Z3425,(R u50 Z883 50)⟩,⟨Z1202,Z2389,(R (R Z4077 u62 62) u126 126),Z1202⟩⟩,⟨⟨Z499,Z1559,(R u101 Z2736 101),Z499⟩,⟨(R u71 Z733 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z3116 57),(R u71 Z733 71)⟩,⟨(R u84 Z1021 84),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3601,(R u84 Z1021 84)⟩,⟨Z1228,Z2435,Z1228,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R u122 (R u90 Z1332 90) 122),(R (R Z2457 u44 44) u176 176),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R (R Z519 u3 3) u9 9),Z1565,Z2757,(R (R Z519 u3 3) u9 9)⟩,⟨(R u71 Z748 71),Z1831,Z3211,(R u71 Z748 71)⟩,⟨Z1041,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3644,Z1041⟩⟩,⟨⟨Z261,(R u60 Z1404 60),(R u57 Z2503 57),Z261⟩,⟨(R (R Z570 u44 44) u140 140),Z1590,Z2815,(R (R Z570 u44 44) u140 140)⟩,⟨Z777,(R u101 Z1891 101),Z3298,Z777⟩,⟨Z1123,(R (R Z2275 u106 106) u124 124),Z3752,Z1123⟩⟩,⟨⟨(R u7 Z339 7),(R Z1470 u157 157),Z2639,(R u7 Z339 7)⟩,⟨(R u73 Z631 73),(R (R Z1629 u64 64) u160 160),Z2859,(R u73 Z631 73)⟩,⟨Z803,(R u101 Z1940 101),Z3357,Z803⟩,⟨(R u71 Z1172 71),(R u42 Z2347 42),Z3964,(R u71 Z1172 71)⟩⟩,⟨⟨Z440,(R u90 Z1531 90),(R u60 Z2664 60),Z440⟩,⟨Z704,(R u50 (R u42 Z1726 42) 50),Z2908,Z704⟩,⟨(R (R Z938 u3 3) u20 20),Z2056,Z3469,(R (R Z938 u3 3) u20 20)⟩,⟨(R u84 Z1213 84),(R Z2406 u39 39),(R (R Z4145 u62 62) u126 126),(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1363 u59 59) u155 155),Z2463,(R u1 Z44 1)⟩,⟨Z525,Z1571,Z2769,Z525⟩,⟨Z761,(R (R Z1843 u44 44) u164 164),(R (R (R Z3232 u59 59) u64 64) u191 191),Z761⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2217 u105 105) u123 123),Z3663,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z288,(R u90 Z1423 90),(R (R (R u50 Z2563 50) u58 58) u178 178),Z288⟩,⟨Z591,Z1597,Z2824,Z591⟩,⟨Z788,(R u37 Z1906 37),(R (R Z3311 u124 124) u126 126),Z788⟩,⟨(R u7 Z1132 7),(R u37 Z2291 37),Z3757,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1487,(R (R Z2644 u113 113) u123 123),(R u7 Z343 7)⟩,⟨(R Z649 u69 69),Z1634,(R (R Z2880 u64 64) u184 184),(R Z649 u69 69)⟩,⟨(R u1 Z817 1),Z2023,Z3385,(R u1 Z817 1)⟩,⟨Z1182,(R (R Z2376 u106 106) u126 126),(R (R Z4015 u62 62) u126 126),Z1182⟩⟩,⟨⟨(R u42 Z458 42),(R u90 Z1538 90),(R u84 Z2692 84),(R u42 Z458 42)⟩,⟨(R u7 Z714 7),(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),(R u57 Z2923 57),(R u7 Z714 7)⟩,⟨(R u84 Z952 84),(R u57 (R u42 Z2070 42) 57),Z3524,(R u84 Z952 84)⟩,⟨(R u84 Z1220 84),Z2414,(R (R Z4167 u62 62) u126 126),(R u84 Z1220 84)⟩⟩⟩,⟨⟨⟨Z156,(R Z1388 u89 89),Z2484,Z156⟩,⟨Z538,Z1581,Z2795,Z538⟩,⟨Z768,Z1866,(R (R Z3237 u59 59) u191 191),Z768⟩,⟨Z1083,(R (R Z2222 u105 105) u123 123),Z3670,Z1083⟩⟩,⟨⟨(R u7 Z304 7),(R u90 Z1432 90),Z2594,(R u7 Z304 7)⟩,⟨Z597,Z1602,Z2834,Z597⟩,⟨Z795,(R u37 Z1913 37),Z3321,Z795⟩,⟨(R u7 Z1143 7),(R (R Z2325 u105 105) u125 125),Z3823,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z365 71),Z1500,(R u50 Z2648 50),(R u71 Z365 71)⟩,⟨Z662,Z1646,(R (R Z2885 u64 64) u184 184),Z662⟩,⟨(R Z833 u145 145),Z2029,Z3413,(R Z833 u145 145)⟩,⟨Z1196,Z2385,(R (R Z4063 u62 62) u126 126),Z1196⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z1555,(R u37 Z2716 37),(R u90 (R u73 Z472 73) 90)⟩,⟨(R u7 Z723 7),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2927 57),(R u7 Z723 7)⟩,⟨(R u84 Z1017 84),(R u42 Z2135 42),Z3551,(R u84 Z1017 84)⟩,⟨(R u84 Z1225 84),Z2427,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z1393 u89 89) u123 123),(R u57 (R u50 Z2490 50) 57),(R u84 Z184 84)⟩,⟨Z551,Z1585,Z2807,Z551⟩,⟨Z773,Z1870,(R (R Z3259 u123 123) u125 125),Z773⟩,⟨Z1091,Z2267,Z3696,Z1091⟩⟩,⟨⟨(R u71 Z321 71),Z1448,(R (R Z2615 u59 59) u179 179),(R u71 Z321 71)⟩,⟨(R (R Z620 u5 5) u9 9),Z1608,Z2841,(R (R Z620 u5 5) u9 9)⟩,⟨Z799,(R u101 Z1934 101),Z3327,Z799⟩,⟨(R u71 Z1163 71),(R u42 Z2336 42),Z3866,(R u71 Z1163 71)⟩⟩,⟨⟨Z386,Z1514,(R u60 Z2655 60),Z386⟩,⟨(R Z678 u142 142),Z1657,Z2890,(R Z678 u142 142)⟩,⟨(R u90 (R u84 Z901 84) 90),(R Z2035 u39 39),Z3427,(R u90 (R u84 Z901 84) 90)⟩,⟨(R Z1203 u20 20),Z2392,Z4106,(R Z1203 u20 20)⟩⟩,⟨⟨Z500,Z1560,(R u101 Z2742 101),Z500⟩,⟨(R u71 Z736 71),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z3117 57),(R u71 Z736 71)⟩,⟨(R u84 Z1022 84),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3602,(R u84 Z1022 84)⟩,⟨(R u57 Z1248 57),Z2439,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u90 (R Z1335 u89 89) 90),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u1 Z37 1)⟩,⟨(R u73 Z520 73),Z1566,(R u50 Z2760 50),(R u73 Z520 73)⟩,⟨(R u71 Z751 71),Z1837,Z3225,(R u71 Z751 71)⟩,⟨(R Z1046 u5 5),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3645,(R Z1046 u5 5)⟩⟩,⟨⟨Z264,(R u60 Z1413 60),(R u57 Z2506 57),Z264⟩,⟨(R (R Z571 u44 44) u140 140),Z1592,Z2817,(R (R Z571 u44 44) u140 140)⟩,⟨Z778,(R u101 Z1892 101),Z3299,Z778⟩,⟨Z1124,Z2276,Z3753,Z1124⟩⟩,⟨⟨(R u7 Z340 7),(R Z1471 u157 157),(R (R Z2641 u113 113) u123 123),(R u7 Z340 7)⟩,⟨(R u73 Z632 73),(R (R Z1630 u64 64) u160 160),Z2862,(R u73 Z632 73)⟩,⟨Z804,(R u101 Z1941 101),Z3359,Z804⟩,⟨(R u71 Z1174 71),(R Z2353 u62 62),Z3965,(R u71 Z1174 71)⟩⟩,⟨⟨Z451,(R u90 Z1532 90),Z2679,Z451⟩,⟨Z705,(R u50 Z1728 50),Z2909,Z705⟩,⟨(R (R Z940 u3 3) u20 20),Z2057,Z3500,(R (R Z940 u3 3) u20 20)⟩,⟨(R u84 Z1215 84),(R Z2408 u39 39),(R (R Z4151 u62 62) u126 126),(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1364 u59 59) u155 155),Z2466,(R u1 Z45 1)⟩,⟨Z529,Z1572,(R u50 Z2772 50),Z529⟩,⟨Z762,(R (R Z1844 u44 44) u164 164),(R (R (R Z3233 u59 59) u64 64) u191 191),Z762⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2219 u105 105) u123 123),Z3665,(R (R Z1075 u69 69) u81 81)⟩⟩,⟨⟨Z289,(R u84 Z1425 84),(R (R (R u50 Z2565 50) u58 58) u178 178),Z289⟩,⟨Z593,Z1598,(R Z2829 u39 39),Z593⟩,⟨Z790,(R u37 Z1907 37),(R (R Z3316 u124 124) u126 126),Z790⟩,⟨(R u7 Z1135 7),(R Z2299 u173 173),Z3816,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1495 u89 89) u125 125),(R Z2645 u123 123),(R u7 Z344 7)⟩,⟨Z652,Z1635,(R (R Z2881 u64 64) u184 184),Z652⟩,⟨(R u1 Z823 1),Z2025,Z3386,(R u1 Z823 1)⟩,⟨Z1184,(R (R Z2380 u106 106) u126 126),Z4038,Z1184⟩⟩,⟨⟨(R (R Z461 u9 9) u26 26),(R u90 Z1543 90),(R (R Z2694 u114 114) u124 124),(R (R Z461 u9 9) u26 26)⟩,⟨(R u7 Z716 7),Z1765,(R u57 Z2924 57),(R u7 Z716 7)⟩,⟨(R (R Z969 u67 67) u81 81),(R u57 Z2076 57),Z3545,(R (R Z969 u67 67) u81 81)⟩,⟨(R u84 Z1221 84),Z2415,(R u84 Z1221 84),(R u84 Z1221 84)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z1389 u89 89) u123 123),Z2485,Z159⟩,⟨(R Z544 u67 67),Z1582,(R (R Z2800 u114 114) u126 126),(R Z544 u67 67)⟩,⟨Z770,Z1867,Z3246,Z770⟩,⟨Z1085,Z2254,Z3689,Z1085⟩⟩,⟨⟨(R u7 Z314 7),(R u90 (R u84 Z1434 84) 90),Z2606,(R u7 Z314 7)⟩,⟨Z598,Z1604,Z2836,Z598⟩,⟨Z796,(R Z1931 u166 166),Z3322,Z796⟩,⟨(R u7 Z1146 7),Z2329,Z3824,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z367 71),Z1502,(R u60 (R u50 Z2649 50) 60),(R u71 Z367 71)⟩,⟨Z663,Z1653,Z2886,Z663⟩,⟨Z864,Z2031,Z3417,Z864⟩,⟨Z1197,Z2386,Z4067,Z1197⟩⟩,⟨⟨(R u90 Z478 90),Z1557,(R Z2722 u181 181),(R u90 Z478 90)⟩,⟨(R u7 Z725 7),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z2928 57),(R u7 Z725 7)⟩,⟨(R u84 Z1018 84),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3598,(R u84 Z1018 84)⟩,⟨(R u84 Z1226 84),(R Z2430 u103 103),(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨Z185,Z1394,(R u57 (R u50 Z2493 50) 57),Z185⟩,⟨Z557,Z1586,Z2808,Z557⟩,⟨Z774,(R u37 Z1876 37),(R (R Z3260 u123 123) u125 125),Z774⟩,⟨Z1094,(R (R Z2270 u106 106) u124 124),Z3742,Z1094⟩⟩,⟨⟨(R u71 Z330 71),Z1451,(R (R Z2616 u59 59) u179 179),(R u71 Z330 71)⟩,⟨(R (R Z621 u5 5) u9 9),Z1609,Z2850,(R (R Z621 u5 5) u9 9)⟩,⟨Z800,(R u101 Z1936 101),Z3328,Z800⟩,⟨(R u71 Z1167 71),(R u42 Z2340 42),Z3868,(R u71 Z1167 71)⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R (R Z1525 u26 26) u62 62),(R u60 (R u50 Z2658 50) 60),(R u73 (R u65 Z415 65) 73)⟩,⟨Z699,Z1658,Z2893,Z699⟩,⟨Z917,Z2051,Z3443,Z917⟩,⟨(R Z1205 u20 20),Z2394,Z4110,(R Z1205 u20 20)⟩⟩,⟨⟨Z503,Z1562,(R (R Z2748 u113 113) u125 125),Z503⟩,⟨(R u71 Z739 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z3118 57),(R u71 Z739 71)⟩,⟨Z1023,Z2170,Z3604,Z1023⟩,⟨(R u57 Z1250 57),Z2444,(R u57 Z1250 57),(R u57 Z1250 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z1341,(R (R (R Z2460 u44 44) u64 64) u176 176),(R u1 Z39 1)⟩,⟨(R u73 Z522 73),Z1568,(R u50 Z2765 50),(R u73 Z522 73)⟩,⟨Z758,(R (R Z1839 u44 44) u164 164),Z3227,Z758⟩,⟨Z1051,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3651,Z1051⟩⟩,⟨⟨Z267,(R u90 Z1421 90),(R u50 Z2560 50),Z267⟩,⟨(R (R Z572 u44 44) u140 140),Z1594,Z2819,(R (R Z572 u44 44) u140 140)⟩,⟨Z780,(R u101 Z1901 101),Z3300,Z780⟩,⟨Z1128,(R u37 Z2278 37),Z3754,Z1128⟩⟩,⟨⟨(R u7 Z341 7),(R Z1472 u157 157),(R (R Z2642 u113 113) u123 123),(R u7 Z341 7)⟩,⟨Z635,(R (R Z1631 u64 64) u160 160),Z2869,Z635⟩,⟨Z809,Z2011,Z3382,Z809⟩,⟨(R u71 Z1175 71),Z2359,Z3968,(R u71 Z1175 71)⟩⟩,⟨⟨(R u42 Z453 42),Z1534,(R u84 Z2680 84),(R u42 Z453 42)⟩,⟨(R u7 Z710 7),(R u50 (R u42 Z1729 42) 50),Z2910,(R u7 Z710 7)⟩,⟨(R u84 Z948 84),(R Z2059 u103 103),Z3501,(R u84 Z948 84)⟩,⟨Z1217,Z2409,(R (R Z4160 u62 62) u126 126),Z1217⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R Z1366 u59 59) u155 155),Z2476,(R Z61 u130 130)⟩,⟨(R u73 Z531 73),Z1574,(R Z2777 u62 62),(R u73 Z531 73)⟩,⟨Z764,Z1852,(R (R (R Z3234 u59 59) u64 64) u191 191),Z764⟩,⟨Z1076,(R (R Z2220 u105 105) u123 123),Z3666,Z1076⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u84 Z1428 84),(R (R (R u50 Z2566 50) u58 58) u178 178),(R (R Z296 u66 66) u69 69)⟩,⟨Z595,Z1600,(R Z2830 u39 39),Z595⟩,⟨Z791,(R u37 Z1908 37),Z3318,Z791⟩,⟨(R u7 Z1137 7),(R u101 Z2304 101),Z3820,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1496 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),(R u71 Z362 71)⟩,⟨Z653,Z1636,(R Z2882 u184 184),Z653⟩,⟨(R u1 Z827 1),Z2026,Z3388,(R u1 Z827 1)⟩,⟨Z1186,Z2382,(R (R Z4048 u62 62) u126 126),Z1186⟩⟩,⟨⟨(R u73 Z467 73),Z1553,(R u37 Z2703 37),(R u73 Z467 73)⟩,⟨(R u7 Z720 7),Z1773,(R u57 Z2925 57),(R u7 Z720 7)⟩,⟨(R u84 Z999 84),(R u42 Z2124 42),Z3548,(R u84 Z999 84)⟩,⟨Z1222,Z2418,Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z1390 u89 89) u123 123),Z2486,(R (R Z162 u3 3) u20 20)⟩,⟨Z546,Z1583,(R (R Z2804 u114 114) u126 126),Z546⟩,⟨Z771,Z1868,Z3257,Z771⟩,⟨Z1087,Z2256,Z3690,Z1087⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u84 Z1437 84),Z2607,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z599,Z1605,Z2837,Z599⟩,⟨Z797,(R u101 Z1932 101),Z3323,Z797⟩,⟨(R u7 Z1148 7),(R u42 Z2330 42),Z3825,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1503,(R u50 Z2650 50),(R u71 Z368 71)⟩,⟨Z665,Z1654,Z2887,Z665⟩,⟨(R u50 Z871 50),(R Z2033 u39 39),Z3424,(R u50 Z871 50)⟩,⟨Z1198,Z2388,Z4071,Z1198⟩⟩,⟨⟨Z493,Z1558,(R u101 Z2729 101),Z493⟩,⟨(R Z728 u143 143),Z1799,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z728 u143 143)⟩,⟨(R u84 Z1020 84),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3599,(R u84 Z1020 84)⟩,⟨(R u84 Z1227 84),(R Z2432 u103 103),(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z1400,(R u57 (R u50 Z2497 50) 57),(R u84 Z186 84)⟩,⟨(R (R Z568 u44 44) u140 140),Z1588,Z2811,(R (R Z568 u44 44) u140 140)⟩,⟨Z775,(R u37 Z1885 37),(R Z3262 u123 123),Z775⟩,⟨(R Z1101 u150 150),(R (R Z2272 u106 106) u124 124),Z3746,(R Z1101 u150 150)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1468 u157 157),(R (R Z2618 u59 59) u179 179),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u73 Z626 73),(R Z1627 u160 160),(R Z2855 u103 103),(R u73 Z626 73)⟩,⟨Z801,(R u101 Z1937 101),Z3351,Z801⟩,⟨(R u71 Z1169 71),(R u42 Z2342 42),(R (R Z3958 u62 62) u126 126),(R u71 Z1169 71)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R u90 Z1527 90),(R u50 Z2659 50),(R u73 (R u65 Z424 65) 73)⟩,⟨Z701,Z1712,Z2906,Z701⟩,⟨Z932,Z2054,Z3446,Z932⟩,⟨(R u84 Z1209 84),Z2401,(R (R Z4112 u62 62) u126 126),(R u84 Z1209 84)⟩⟩,⟨⟨Z512,Z1563,Z2753,Z512⟩,⟨(R u71 Z745 71),Z1818,(R u57 Z3123 57),(R u71 Z745 71)⟩,⟨Z1027,Z2188,Z3610,Z1027⟩,⟨(R u57 Z1253 57),Z2450,(R u57 Z1253 57),(R u57 Z1253 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2272159 ok2272159)
