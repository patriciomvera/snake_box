import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3162439) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 131955757547606) (lf 11208532131) (lf 11208532131)) (lf 98530627489893313900199942) (lf 127008828350631)) (node (node (lf 112711552966797) (lf 3539313) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 1712209) (lf 130307900350637)) (node (node (lf 10537312389) (lf 92369446043676) (lf 10537312389) (lf 10537312389)) (lf 62126769446953) (lf 53332287332377) (lf 136356019618006)) (node (node (lf 85837127663781805736280076) (lf 13893107776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 532543) (lf 9298167940976811344076) (lf 3375377))) (node (node (node (lf 1089541) (lf 3391821) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 138554572243056) (lf 125905692565667) (lf 125905692565667)) (lf 119310502125765) (lf 57731139051561)) (node (node (lf 1140957193) (lf 10200743943) (lf 1140957193) (lf 1140957193)) (lf 26941055131685) (lf 8855378520966094717072) (lf 7584211051)) (node (node (lf 711652314142883974) (lf 94569274638376) (lf 711652314142883974) (lf 711652314142883974)) (lf 1532083) (lf 136903762026697) (lf 140754468831452)) (node (node (lf 6375596059) (lf 15033172035) (lf 6375596059) (lf 6375596059)) (lf 1581121) (lf 53332690051161) (lf 3326235))) (node (node (node (lf 73735) (lf 3293535) (lf 73735) (lf 73735)) (lf 3154452519) (lf 1925325) (lf 136904835899561)) (node (node (lf 7674638256168252833928) (lf 14228185172) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 792728653582860428) (lf 121510330785941) (lf 13577312605488510992464)) (node (node (lf 14563877013) (lf 102266124582956) (lf 14563877013) (lf 14563877013)) (lf 1581209) (lf 14967070875) (lf 141303419248833)) (node (node (lf 35736342749209) (lf 123158724870216) (lf 35736342749209) (lf 35736342749209)) (lf 581699) (lf 9445746397716005191840) (lf 3522857))) (node (node (node (lf 79791760605864921497911300) (lf 3539303) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 57727649128487) (lf 15906513101) (lf 16040943787)) (node (node (lf 15944596496389) (lf 94568200896536) (lf 15944596496389) (lf 15944596496389)) (lf 16040452267) (lf 12617996333166656798742) (lf 9445818464107209818288)) (node (node (lf 120407194820755) (lf 13087752250) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026781) (lf 123709890978005) (lf 3449251)) (node (node (lf 123705863954585) (lf 16107044943) (lf 123705863954585) (lf 123705863954585)) (lf 125907840344261) (lf 128108474179749) (lf 3391803)))) (node (node (node (node (lf 548899) (lf 3375433) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 126458870415456) (lf 12013854883) (lf 12013854883)) (lf 7896134315035445444742) (lf 9076843046387410583718)) (node (node (lf 139271) (lf 3219847) (lf 139271) (lf 139271)) (lf 96218878664867) (lf 53331750395921) (lf 132507057823917)) (node (node (lf 7822122132367603810436) (lf 10469531676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318524526761) (lf 119311441764553) (lf 141303956185305)) (node (node (lf 121506572230805) (lf 125357211287616) (lf 121506572230805) (lf 121506572230805)) (lf 4228341791) (lf 6510338139) (lf 3424531))) (node (node (node (lf 4630814725) (lf 3211601) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 7969930299079227113608) (lf 136904835916005)) (node (node (lf 5435957257) (lf 11274616839) (lf 5435957257) (lf 5435957257)) (lf 59927477755949) (lf 14295916691) (lf 7449960495)) (node (node (lf 13745439023113) (lf 13087604776) (lf 13745439023113) (lf 13745439023113)) (lf 12550824083) (lf 136903761928345) (lf 25636356158)) (node (node (lf 10805829783) (lf 15435874371) (lf 10805829783) (lf 10805829783)) (lf 11806208975238779502624) (lf 53332689952801) (lf 3359007))) (node (node (node (lf 1122439) (lf 3408225) (lf 1122439) (lf 1122439)) (lf 6912532515) (lf 1925315) (lf 132506789159081)) (node (node (lf 1234000593027235859) (lf 15033491552) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1062946280693858444) (lf 119311307415701) (lf 13577312605488242360368)) (node (node (lf 1269787) (lf 109962706092076) (lf 1269787) (lf 1269787)) (lf 2039961) (lf 53332555817045) (lf 3187075)) (node (node (lf 35736342732825) (lf 16644636744) (lf 35736342732825) (lf 35736342732825)) (lf 1859779) (lf 15504023779) (lf 3375405))) (node (node (node (lf 1155085) (lf 3391851) (lf 1155085) (lf 1155085)) (lf 10920688686960707141640) (lf 13758931085) (lf 62129722712165)) (node (node (lf 86321931657363) (lf 13087473688) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 8191327264458147414166) (lf 2023635)) (node (node (lf 981886983952621714) (lf 116560715481146) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570860061) (lf 121510733455517) (lf 3547567)) (node (node (lf 106113677893777) (lf 16912449615) (lf 106113677893777) (lf 106113677893777)) (lf 125907571875973) (lf 1044961022799544484) (lf 3244349)))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 1335429) (lf 1335429)) (node (lf 24741763391523) (lf 126459138850916) (lf 24741763391523) (lf 24741763391523)) (lf 57729796874309) (lf 62129454243941)) (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (lf 129204227498147) (lf 62127843385361) (lf 139104127590605)) (node (node (lf 2080579607) (lf 116558702215196) (lf 2080579607) (lf 2080579607)) (lf 132503030833321) (lf 136904298930391) (lf 1153058410315186392)) (node (node (lf 990879889489084564) (lf 138551351017536) (lf 990879889489084564) (lf 990879889489084564)) (lf 516143) (lf 6376087639) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3539285) (lf 13221568645) (lf 13221568645)) (lf 11611185285) (lf 630851) (lf 132506789404841)) (node (node (lf 11879456909) (lf 12483354682) (lf 11879456909) (lf 11879456909)) (lf 90673421184014633310388236) (lf 8043744303020015894674) (lf 132507192058031)) (node (node (lf 18143619751945) (lf 116559507521576) (lf 18143619751945) (lf 18143619751945)) (lf 1351829) (lf 1794139) (lf 141304224751841)) (node (node (lf 12819095707) (lf 2031683) (lf 12819095707) (lf 12819095707)) (lf 12953575585) (lf 12986944727638820388896) (lf 3260711))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (lf 127005338427555) (lf 5436448837) (lf 1925227)) (node (node (lf 14161191059) (lf 16107044871) (lf 14161191059) (lf 14161191059)) (lf 3154468903) (lf 972894631594852500) (lf 132507192107185)) (node (node (lf 10404368998033204142098) (lf 123156845821996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1414164371881812010) (lf 53332555767885) (lf 3260675)) (node (node (lf 53330676293661) (lf 14362001487) (lf 53330676293661) (lf 53330676293661)) (lf 55531042054213) (lf 15504007331) (lf 3309873))) (node (node (node (lf 24740957888517) (lf 3309935) (lf 24740957888517) (lf 24740957888517)) (lf 10920940892388331913224) (lf 663631) (lf 68727060930637)) (node (node (lf 117108525670547) (lf 116558433779736) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622121) (lf 9076798001593970114710) (lf 1728691)) (node (node (lf 33537319477269) (lf 126456320278586) (lf 33537319477269) (lf 33537319477269)) (lf 68723570745373) (lf 123709890928797) (lf 3326217)) (node (node (lf 123708011454609) (lf 125358553464916) (lf 123708011454609) (lf 123708011454609)) (lf 125908377182341) (lf 61029942616103) (lf 3408193)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 55528088969221) (lf 131956831289446) (lf 55528088969221) (lf 55528088969221)) (lf 99135754527523827993837576) (lf 62129454243881)) (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (lf 129205167022243) (lf 132506252353737) (lf 8855504637150434525356)) (node (node (lf 5838725143) (lf 126454307012636) (lf 5838725143) (lf 5838725143)) (lf 7084346957107568115856) (lf 136903762043033) (lf 140754468831452)) (node (node (lf 2214846491) (lf 14227767363) (lf 2214846491) (lf 2214846491)) (lf 105565935583406) (lf 123710025195679) (lf 3522841))) (node (node (node (lf 11074183301) (lf 3539287) (lf 11074183301) (lf 11074183301)) (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 136905372803301)) (node (node (lf 14026940553) (lf 13422362631) (lf 14026940553) (lf 14026940553)) (lf 130303739125925) (lf 12544200349672429617172) (lf 1974385)) (node (node (lf 10330573015638421454856) (lf 126455112319016) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 20804059158) (lf 14967087323) (lf 141304224555201)) (node (node (lf 14966841503) (lf 13422420040) (lf 14966841503) (lf 14966841503)) (lf 17248559281) (lf 123709622460577) (lf 3408169))) (node (node (node (lf 40134925950981) (lf 3359079) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663461) (lf 5167947789) (lf 1630363545496281130)) (node (node (lf 1220629) (lf 16912449543) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 52232775720983) (lf 132507057660081)) (node (node (lf 102814874558611) (lf 16644407340) (lf 102814874558611) (lf 102814874558611)) (lf 104466155454618) (lf 53332555702301) (lf 3350935)) (node (node (lf 53330676293649) (lf 15301640271) (lf 53330676293649) (lf 53330676293649)) (lf 46734412128261) (lf 59930162274341) (lf 3473719))) (node (node (node (lf 86321394720901) (lf 3441009) (lf 86321394720901) (lf 86321394720901)) (lf 8560081976655523119240) (lf 1712335) (lf 132507057873125)) (node (node (lf 117108525703317) (lf 126454038577176) (lf 117108525703317) (lf 117108525703317)) (lf 62125695672361) (lf 53332287348809) (lf 827477)) (node (node (lf 51131384569877) (lf 12885450816) (lf 51131384569877) (lf 51131384569877)) (lf 1564735) (lf 139103053717709) (lf 3244303)) (node (node (lf 1335331) (lf 138552693194836) (lf 1335331) (lf 1335331)) (lf 8412670170696942895236) (lf 1612345848116068390) (lf 3522881))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 16644751446) (lf 11476967587) (lf 11476967587)) (lf 98531217785703672605851654) (lf 9076870068535266394310)) (node (node (lf 918820095555379332) (lf 3252619) (lf 918820095555379332) (lf 918820095555379332)) (lf 58827831861283) (lf 53331750395977) (lf 139104127639725)) (node (node (lf 117108525670533) (lf 94568469331996) (lf 117108525670533) (lf 117108525670533)) (lf 62125695639569) (lf 48933972287513) (lf 17249018103)) (node (node (lf 85837127663780156267462668) (lf 116561118134336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 4362592303) (lf 8265136760400524181660) (lf 3408145))) (node (node (node (lf 2483101701) (lf 3440973) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 16913465468) (lf 15369281699) (lf 15369281699)) (lf 128106595147973) (lf 62129453998121)) (node (node (lf 5435957261) (lf 10201653272) (lf 5435957261) (lf 5435957261)) (lf 33538393350181) (lf 8855446076609906966672) (lf 7584211047)) (node (node (lf 963857191877664902) (lf 102265856147496) (lf 963857191877664902) (lf 963857191877664902)) (lf 1466531) (lf 119311307448473) (lf 7449862207)) (node (node (lf 6375596055) (lf 15033983072) (lf 6375596055) (lf 6375596055)) (lf 11806208975238779502624) (lf 53332690051153) (lf 3375389))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (lf 56628003282983) (lf 1794255) (lf 128108474212521)) (node (node (lf 1204243) (lf 14362001415) (lf 1204243) (lf 1204243)) (lf 1062946280693907620) (lf 117112149942421) (lf 13577312605488510992432)) (node (node (lf 10805780617) (lf 105564659515436) (lf 10805780617) (lf 10805780617)) (lf 2040001) (lf 14698569883) (lf 1157563659344281792)) (node (node (lf 53328528793625) (lf 125357748158536) (lf 53328528793625) (lf 53328528793625)) (lf 1614019) (lf 9445746397716005126304) (lf 3195179))) (node (node (node (lf 110511187370117) (lf 3178857) (lf 110511187370117) (lf 110511187370117)) (lf 57727112241161) (lf 14027432077) (lf 15772442795)) (node (node (lf 46731190542357) (lf 102264782405656) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 119311441748167) (lf 9445818464106941382832)) (node (node (lf 120409073901723) (lf 109963645616186) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311931) (lf 139103322218715) (lf 3482023)) (node (node (lf 123708011454623) (lf 16107823216) (lf 123708011454623) (lf 123708011454623)) (lf 112713432342661) (lf 130307497435301) (lf 3440955)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 131956428636256) (lf 15235113123) (lf 15235113123)) (lf 8486430125394151096454) (lf 9076870068535266164902)) (node (node (lf 253969) (lf 3375485) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 62127843418129) (lf 139104396091597)) (node (node (lf 1237015) (lf 13087506460) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 136903762043093) (lf 17249018089)) (node (node (lf 88521223348365) (lf 126456722931776) (lf 88521223348365) (lf 88521223348365)) (lf 516155) (lf 6510338135) (lf 3211543))) (node (node (node (lf 78582687194285503361908741) (lf 3342673) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11342749829) (lf 8560262138234951729288) (lf 128108608659657)) (node (node (lf 5436219409) (lf 11275395112) (lf 5436219409) (lf 5436219409)) (lf 59926403915789) (lf 14698602707) (lf 7449927727)) (node (node (lf 18143619768329) (lf 109962437656616) (lf 18143619768329) (lf 18143619768329)) (lf 1466533) (lf 9150593986187843240136) (lf 210014103650366)) (node (node (lf 12819112095) (lf 15436636262) (lf 12819112095) (lf 12819112095)) (lf 1441187619047604256) (lf 12986944728738600517712) (lf 3326241))) (node (node (node (lf 1237127) (lf 3440993) (lf 1237127) (lf 1237127)) (lf 6912598055) (lf 1925339) (lf 136904835670185)) (node (node (lf 10134659219) (lf 15301640199) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 121510330671253) (lf 13577312604388730732592)) (node (node (lf 32437673631771) (lf 13892943916) (lf 32437673631771) (lf 32437673631771)) (lf 16711688345) (lf 68725987057755) (lf 3195139)) (node (node (lf 53328528777241) (lf 138551887888456) (lf 53328528777241) (lf 53328528777241)) (lf 1613893) (lf 15772459235) (lf 3391789))) (node (node (node (lf 24740152582149) (lf 3211631) (lf 24740152582149) (lf 24740152582149)) (lf 10920940892388331929636) (lf 15906611405) (lf 62129722712109)) (node (node (lf 10268876947) (lf 109961363914776) (lf 10268876947) (lf 10268876947)) (lf 1450033) (lf 9076798002144061571222) (lf 2023603)) (node (node (lf 1286173) (lf 117660227125306) (lf 1286173) (lf 1286173)) (lf 35738221912093) (lf 139103053766813) (lf 3383707)) (node (node (lf 123705863938193) (lf 16913129596) (lf 123705863938193) (lf 123705863938193)) (lf 125908377247941) (lf 1062975421309026468) (lf 3277117)))) (node (node (node (node (lf 1597573) (lf 3539273) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 131956697071716) (lf 55528088969251) (lf 55528088969251)) (lf 44535120437257) (lf 57731273498697)) (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (lf 129205167038635) (lf 62128917192721) (lf 139104127590573)) (node (node (lf 5838675991) (lf 117658213859356) (lf 5838675991) (lf 5838675991)) (lf 106114751766673) (lf 123709622509721) (lf 2072701)) (node (node (lf 990879889489084556) (lf 13422362691) (lf 990879889489084556) (lf 990879889489084556)) (lf 516127) (lf 6376054815) (lf 3424537))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (lf 15369347237) (lf 745549) (lf 136904835915977)) (node (node (lf 14026940557) (lf 12885426183) (lf 14026940557) (lf 14026940557)) (lf 90673421238059478307651596) (lf 1744981) (lf 1080995317913600174)) (node (node (lf 48930482233353) (lf 117659019165736) (lf 48930482233353) (lf 48930482233353)) (lf 11946721428) (lf 6376104027) (lf 141304224751809)) (node (node (lf 14966579355) (lf 2031811) (lf 14966579355) (lf 14966579355)) (lf 17248559295) (lf 141302345490653) (lf 3309863))) (node (node (node (lf 13745036271621) (lf 3539297) (lf 13745036271621) (lf 13745036271621)) (lf 783718705347707014) (lf 6241787981) (lf 7449976939)) (node (node (lf 10403111059) (lf 16107233392) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 990909030104334484) (lf 141303419347177)) (node (node (lf 10404369013426501148690) (lf 125355869110316) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1414164371881811994) (lf 68725987057749) (lf 3285391)) (node (node (lf 35736342700049) (lf 14362992726) (lf 35736342700049) (lf 35736342700049)) (lf 46734143692805) (lf 15772442787) (lf 3359031))) (node (node (node (lf 42334217674757) (lf 3342703) (lf 42334217674757) (lf 42334217674757)) (lf 11879653541) (lf 647239) (lf 68727060930605)) (node (node (lf 14295408787) (lf 117657945423896) (lf 14295408787) (lf 14295408787)) (lf 62126769446959) (lf 1777753) (lf 135255098540210)) (node (node (lf 51129505521685) (lf 131953878499386) (lf 51129505521685) (lf 51129505521685)) (lf 11658900736126696767516) (lf 139103322218701) (lf 3178765)) (node (node (lf 8265006124671624773784) (lf 126458065109076) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 8412670172896167502018) (lf 61029808136231) (lf 3440961)))) (node (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 16644882534) (lf 95119098552483) (lf 95119098552483)) (lf 99135754527527676485877768) (lf 57731273269289)) (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (lf 1053937981860438178) (lf 132505178546321) (lf 9298240007368015970476)) (node (node (lf 84023517438318590189256710) (lf 131951865233436) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855301943827497320616) (lf 123709622493385) (lf 17181941996)) (node (node (lf 4228128799) (lf 14228676692) (lf 4228128799) (lf 4228128799)) (lf 105565935583390) (lf 1008928926708908190) (lf 3195163))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 1695949) (lf 132506789388489)) (node (node (lf 11879587985) (lf 13422878792) (lf 11879587985) (lf 11879587985)) (lf 130303739125901) (lf 121510599237843) (lf 62129856946257)) (node (node (lf 10330573015638421438472) (lf 131952670539816) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 170428463366166) (lf 14832853203) (lf 141303956250849)) (node (node (lf 8191210140627843104918) (lf 13893173320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17248559265) (lf 141302345441441) (lf 3424553))) (node (node (node (lf 22541666230281) (lf 3424615) (lf 22541666230281) (lf 22541666230281)) (lf 22542605918217) (lf 100344827939109294114897932) (lf 16040960235)) (node (node (lf 15944596496403) (lf 16912539772) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 1540282755513507910) (lf 9445818464107210014928)) (node (node (lf 120407060603027) (lf 138550008840236) (lf 120407060603027) (lf 120407060603027)) (lf 104466155389082) (lf 68725987057693) (lf 3391749)) (node (node (lf 87046201075363972919820304) (lf 15302516836) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 97926681079912863791333380) (lf 13134568226422339960868) (lf 3506487))) (node (node (node (lf 95118293082253) (lf 3457393) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 1695943) (lf 139104396091627)) (node (node (lf 10268876933) (lf 131951596797976) (lf 10268876933) (lf 10268876933)) (lf 35737416605713) (lf 53332287348761) (lf 16712130791)) (node (node (lf 85835946946058649289785356) (lf 13087801408) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 4362592315) (lf 121510330736797) (lf 3260687)) (node (node (lf 2617548835) (lf 123159664394326) (lf 2617548835) (lf 2617548835)) (lf 8412670172895966150788) (lf 13208364209916567142438) (lf 3547567))))) (node (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 138552827412566) (lf 15235063971) (lf 15235063971)) (lf 98531217821735768159698950) (lf 9076870068535266394278)) (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736874783114616866) (lf 62127843418185) (lf 139104396091621)) (node (node (lf 14295474325) (lf 102265050841116) (lf 14295474325) (lf 14295474325)) (lf 62126769446929) (lf 53332287234073) (lf 16712130793)) (node (node (lf 85837127663781805736230924) (lf 117660629778496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4362592287) (lf 9298167940976811278492) (lf 3457297))) (node (node (node (lf 4630585349) (lf 3457357) (lf 4630585349) (lf 4630585349)) (lf 11611218085) (lf 119311039013063) (lf 13282160193960349040712)) (node (node (lf 2214731785) (lf 10469212167) (lf 2214731785) (lf 2214731785)) (lf 59926672416805) (lf 14430150867) (lf 7584210991)) (node (node (lf 1253401) (lf 105564391079976) (lf 1253401) (lf 1253401)) (lf 1466515) (lf 136903762026649) (lf 25636487262)) (node (node (lf 86441664369572614550798358) (lf 15301640259) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1441187619047702576) (lf 53332690051105) (lf 3391773))) (node (node (node (lf 319495) (lf 3342687) (lf 319495) (lf 319495)) (lf 6912548903) (lf 1925327) (lf 136905372803273)) (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (lf 1062946280693907596) (lf 121510599237829) (lf 111225344864161882050265136)) (node (node (lf 14563942553) (lf 11543273516) (lf 14563942553) (lf 14563942553)) (lf 1384601) (lf 999920078253867162) (lf 1157563658807279808)) (node (node (lf 53330676293663) (lf 126457259802696) (lf 53330676293663) (lf 53330676293663)) (lf 1630403) (lf 9445746397715736690848) (lf 3309867))) (node (node (node (lf 6198790635083801870468) (lf 3211625) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786647049) (lf 14832738501) (lf 1071986469458690218)) (node (node (lf 46730922074117) (lf 105563317338136) (lf 46730922074117) (lf 46730922074117)) (lf 16040452263) (lf 122609976631495) (lf 9445818463007429755056)) (node (node (lf 120409073868947) (lf 12482895930) (lf 120409073868947) (lf 120409073868947)) (lf 33539064438813) (lf 123709890977949) (lf 3514795)) (node (node (lf 88521223381137) (lf 2031695) (lf 88521223381137) (lf 88521223381137)) (lf 125908377215173) (lf 1062977070778040516) (lf 3522875)))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 16644833376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8486466157489704943750) (lf 9076870067985174806694)) (node (node (lf 385041) (lf 3391869) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 1677910035) (lf 109961632350236) (lf 1677910035) (lf 1677910035)) (lf 132504104607919) (lf 119311441764505) (lf 17249018073)) (node (node (lf 121506572181645) (lf 131954281152576) (lf 121506572181645) (lf 121506572181645)) (lf 4228341807) (lf 53332690001951) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (lf 15369314469) (lf 8560262142083443769480) (lf 128108608659625)) (node (node (lf 82209907429036952849055752) (lf 11543085063) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 90671650296583557193433100) (lf 14430134419) (lf 110620845065368920025317422)) (node (node (lf 48930482233367) (lf 11274936360) (lf 48930482233367) (lf 48930482233367)) (lf 1466517) (lf 8265118743802991411352) (lf 210014103650366)) (node (node (lf 14966595743) (lf 16107044931) (lf 14966595743) (lf 14966595743)) (lf 1441187618913386528) (lf 12986944728738600517664) (lf 3211559))) (node (node (node (lf 1368199) (lf 3473761) (lf 1368199) (lf 1368199)) (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 9150666052579047833768)) (node (node (lf 10403094675) (lf 15301927012) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 990910679573217476) (lf 141303419363565)) (node (node (lf 32437539397651) (lf 116559775957036) (lf 32437539397651) (lf 32437539397651)) (lf 136352328122520) (lf 53332555816989) (lf 3227907)) (node (node (lf 35736342732817) (lf 14227767375) (lf 35736342732817) (lf 35736342732817)) (lf 46734412161093) (lf 15369789603) (lf 3522861))) (node (node (node (lf 24740957921293) (lf 3260783) (lf 24740957921293) (lf 24740957921293)) (lf 10920940888539839889416) (lf 14832738445) (lf 68726792478765)) (node (node (lf 117108257235091) (lf 10201194520) (lf 117108257235091) (lf 117108257235091)) (lf 26941189365801) (lf 9076770979996205891734) (lf 1859795)) (node (node (lf 18143888236565) (lf 123157785346106) (lf 18143888236565) (lf 18143888236565)) (lf 68723839311917) (lf 123709890928845) (lf 3178761)) (node (node (lf 123708011454621) (lf 117661971955796) (lf 123708011454621) (lf 123708011454621)) (lf 117111747289221) (lf 1062977070777794724) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 24741763391493) (lf 16644866148) (lf 24741763391493) (lf 24741763391493)) (lf 99135754527527676485877828) (lf 57731273498665)) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (lf 102816082649251) (lf 101553901283135817486237712) (lf 130307497500845)) (node (node (lf 2080563219) (lf 123155772080156) (lf 2080563219) (lf 2080563219)) (lf 132504104607917) (lf 136903762043081) (lf 1711436585126035516)) (node (node (lf 990878240020267148) (lf 13423370312) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115691405487) (lf 105784551419033653416149022) (lf 3473689))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (lf 125905692565637) (lf 876621) (lf 136904835915945)) (node (node (lf 10805715081) (lf 12886007872) (lf 10805715081) (lf 10805715081)) (lf 90673421238057828838834188) (lf 51132995510293) (lf 1080995317645164718)) (node (node (lf 10330573015638421454868) (lf 123156577386536) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 20804255782) (lf 6376087579) (lf 141304224686305)) (node (node (lf 12819095703) (lf 16912449603) (lf 12819095703) (lf 12819095703)) (lf 141300197744801) (lf 123710025179345) (lf 3326247))) (node (node (node (lf 22541666164741) (lf 3391845) (lf 22541666164741) (lf 22541666164741)) (lf 1035923583082487942) (lf 7315529805) (lf 7315742763)) (node (node (lf 14161240211) (lf 2031623) (lf 14161240211) (lf 14161240211)) (lf 7449468967) (lf 990910679573102740) (lf 141303419347153)) (node (node (lf 87421711769747) (lf 126455380754476) (lf 87421711769747) (lf 87421711769747)) (lf 1414164371814563866) (lf 53332555767837) (lf 3293443)) (node (node (lf 53328528744465) (lf 15033172047) (lf 53328528744465) (lf 53328528744465)) (lf 55530236715013) (lf 8634112179769926238370) (lf 3408183))) (node (node (node (lf 42334217805837) (lf 3375473) (lf 42334217805837) (lf 42334217805837)) (lf 11342749833) (lf 778319) (lf 62129722466349)) (node (node (lf 86321931657349) (lf 123155503644696) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 53332287348821) (lf 1024101)) (node (node (lf 33537319477261) (lf 16644522042) (lf 33537319477261) (lf 33537319477261)) (lf 11658900734477227884572) (lf 123709890863261) (lf 3162383)) (node (node (lf 8265006124671624741008) (lf 131955623329876) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7822338331541218279556) (lf 1612349146718330950) (lf 3473729)))) (node (node (node (node (lf 1597603) (lf 3293515) (lf 1597603) (lf 1597603)) (node (lf 11342749859) (lf 138553901154406) (lf 11342749859) (lf 11342749859)) (lf 99135754527527676485861384) (lf 62129454227529)) (node (node (lf 927837191354318982) (lf 3506559) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944578930204834) (lf 132506252353681) (lf 9298226494919463764140)) (node (node (lf 87421443301523) (lf 16644276252) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497287824) (lf 136904298930389) (lf 17181941980)) (node (node (lf 6375612447) (lf 14362001475) (lf 6375612447) (lf 6375612447)) (lf 105565935485086) (lf 1004422578034032798) (lf 3244315))) (node (node (node (lf 13221798021) (lf 3211615) (lf 13221798021) (lf 13221798021)) (lf 2751782947) (lf 1679555) (lf 132506789388457)) (node (node (lf 14027071633) (lf 1695879) (lf 14027071633) (lf 14027071633)) (lf 97318390243469) (lf 119311307530437) (lf 62129856716849)) (node (node (lf 14563877015) (lf 16644374568) (lf 14563877015) (lf 14563877015)) (lf 170428463366166) (lf 14832853147) (lf 141303956250817)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (lf 1153027620231053472) (lf 9445746397716005191888) (lf 3457321))) (node (node (node (lf 40133852274697) (lf 3457383) (lf 40133852274697) (lf 40133852274697)) (lf 57727112241189) (lf 14027432133) (lf 15906726115)) (node (node (lf 46730922074131) (lf 85772107743256) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 1540282755513507862) (lf 9445818464107210014896)) (node (node (lf 120409073885339) (lf 105565599039546) (lf 120409073885339) (lf 120409073885339)) (lf 102816283967642) (lf 51132995575837) (lf 3416479)) (node (node (lf 106113677910173) (lf 15435874383) (lf 106113677910173) (lf 106113677910173)) (lf 97926681115943859833552900) (lf 130307766132963) (lf 3522871))) (node (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (lf 32438747504683) (lf 1827023) (lf 132507057873069)) (node (node (lf 117108257235077) (lf 16644243480) (lf 117108257235077) (lf 117108257235077)) (lf 62126769446957) (lf 48934106505241) (lf 16712130775)) (node (node (lf 85837127537679366701088780) (lf 109964048269376) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738356244511) (lf 139103053717661) (lf 3293455)) (node (node (lf 2885984291) (lf 125358687682646) (lf 2885984291) (lf 2885984291)) (lf 1630279) (lf 128108608643271) (lf 3178821))))) (node (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 125359358771296) (lf 11476983971) (lf 11476983971)) (lf 127008023060679) (lf 8781695141208057757862)) (node (node (lf 918828892453707908) (lf 3187075) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994736881380318601250) (lf 62128917192781) (lf 132507057823949)) (node (node (lf 14295408773) (lf 105563585773596) (lf 14295408773) (lf 14295408773)) (lf 91882494582086001678942224) (lf 123709622509781) (lf 16712130777)) (node (node (lf 88521223397525) (lf 123158187999296) (lf 88521223397525) (lf 88521223397525)) (lf 4228341807) (lf 1826911) (lf 3490065))) (node (node (node (lf 2483200005) (lf 3178833) (lf 2483200005) (lf 2483200005)) (lf 95119098552453) (lf 8560262142083443769540) (lf 132506789404901)) (node (node (lf 3288473609) (lf 10470088732) (lf 3288473609) (lf 3288473609)) (lf 33538393350157) (lf 14698586323) (lf 7449960551)) (node (node (lf 18143619768341) (lf 11274838056) (lf 18143619768341) (lf 18143619768341)) (lf 12550824099) (lf 136904298930377) (lf 25636487230)) (node (node (lf 10805829787) (lf 15302418532) (lf 10805829787) (lf 10805829787)) (lf 1441187619047702560) (lf 53332690018337) (lf 3522845))) (node (node (node (lf 581639) (lf 3375457) (lf 581639) (lf 581639)) (lf 3154436131) (lf 1794243) (lf 136905372803241)) (node (node (lf 1812127763) (lf 15033171975) (lf 1812127763) (lf 1812127763)) (lf 1062944631225090188) (lf 121510599237781) (lf 13577312605488510795824)) (node (node (lf 14563877001) (lf 13087637548) (lf 14563877001) (lf 14563877001)) (lf 2039977) (lf 1810525) (lf 1157561459784024256)) (node (node (lf 18143888220177) (lf 131954818023496) (lf 18143888220177) (lf 18143888220177)) (lf 1728707) (lf 9445746396616225063072) (lf 3326251))) (node (node (node (lf 7379454317793297612932) (lf 3228009) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 57727112224777) (lf 15906480325) (lf 1941613)) (node (node (lf 46731190509573) (lf 10201096216) (lf 46731190509573) (lf 46731190509573)) (lf 16040583343) (lf 9076798002144061571270) (lf 2023651)) (node (node (lf 981871590655615122) (lf 13893058618) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860077) (lf 139103053766869) (lf 3522821)) (node (node (lf 123705863938201) (lf 2031823) (lf 123705863938201) (lf 123705863938201)) (lf 117111478853765) (lf 1062977070778040484) (lf 3195197)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 138553498501216) (lf 1351717) (lf 1351717)) (lf 1646665) (lf 1908841)) (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 53331750363153) (lf 132507057627309)) (node (node (lf 47830433718291) (lf 13892812828) (lf 47830433718291) (lf 47830433718291)) (lf 97318390276241) (lf 123709622509769) (lf 16712016089)) (node (node (lf 720662262378037388) (lf 16644571200) (lf 720662262378037388) (lf 720662262378037388)) (lf 4228341791) (lf 6510338079) (lf 3375385))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 8560262142083443753096) (lf 136905372803303)) (node (node (lf 10805715085) (lf 11543830572) (lf 10805715085) (lf 10805715085)) (lf 90673421238059478307651620) (lf 14698569875) (lf 132507192090855)) (node (node (lf 48929945346057) (lf 13892911144) (lf 48929945346057) (lf 48929945346057)) (lf 12013838485) (lf 9150593986187708924056) (lf 141304224751857)) (node (node (lf 10671579287) (lf 16107724912) (lf 10671579287) (lf 10671579287)) (lf 12953575601) (lf 12986944728738332016672) (lf 3227943))) (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (lf 127004935774371) (lf 1679437) (lf 9150666052578913616040)) (node (node (lf 12013707411) (lf 15436144742) (lf 12013707411) (lf 12013707411)) (lf 7449485359) (lf 990910679573217428) (lf 132507192107217)) (node (node (lf 50031738724379) (lf 117659287601196) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 51133398294557) (lf 3252619)) (node (node (lf 53328528777233) (lf 14228774996) (lf 53328528777233) (lf 53328528777233)) (lf 55530505183301) (lf 15772475619) (lf 3178801))) (node (node (node (lf 42334217707533) (lf 3285391) (lf 42334217707533) (lf 42334217707533)) (lf 10920940892388331929608) (lf 15906480269) (lf 62129722662957)) (node (node (lf 10537312403) (lf 13892780056) (lf 10537312403) (lf 10537312403)) (lf 35737416622125) (lf 9076798002144061472918) (lf 1859763)) (node (node (lf 15944730714125) (lf 125356808634426) (lf 15944730714125) (lf 15944730714125)) (lf 68723839311901) (lf 139103322218709) (lf 3227913)) (node (node (lf 123705863905425) (lf 123159530176596) (lf 123705863905425) (lf 123705863905425)) (lf 125907840311429) (lf 1892455) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 138553766936676) (lf 55528357437477) (lf 55528357437477)) (lf 99135164195684672269221896) (lf 62129454243913)) (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (lf 129205167055019) (lf 132506252353741) (lf 139104127393965)) (node (node (lf 5838659603) (lf 125354795368476) (lf 5838659603) (lf 5838659603)) (lf 132504104607889) (lf 119311441666201) (lf 141304224653533)) (node (node (lf 990879889489035404) (lf 1695939) (lf 990879889489035404) (lf 990879889489035404)) (lf 106115691405471) (lf 123710025195735) (lf 3490073))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (lf 15369281669) (lf 876611) (lf 128108608430249)) (node (node (lf 11879456905) (lf 1597575) (lf 11879456905) (lf 11879456905)) (lf 90673421238059478307602444) (lf 6241820693) (lf 1076488969238724782)) (node (node (lf 10330573011789929414664) (lf 125355600674856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 20804255766) (lf 1558297154291458074) (lf 141304224686273)) (node (node (lf 14966579351) (lf 16913031292) (lf 14966579351) (lf 14966579351)) (lf 12953460897) (lf 141302345490593) (lf 3375401))) (node (node (node (lf 40133852209157) (lf 3539301) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 5436448781) (lf 7449960491)) (node (node (lf 7748434236364146507923) (lf 2031751) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702699) (lf 1761367) (lf 141303419347121)) (node (node (lf 102815008792731) (lf 131952938975276) (lf 102815008792731) (lf 102815008792731)) (lf 104466155454634) (lf 68725987057741) (lf 3326211)) (node (node (lf 53330676293657) (lf 15034081376) (lf 53330676293657) (lf 53330676293657)) (lf 55531042086981) (lf 1876069) (lf 3424567))) (node (node (node (lf 9887797112474236461060) (lf 3408241) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 15637749925) (lf 909391) (lf 68726792233005)) (node (node (lf 10537345173) (lf 125354526933016) (lf 10537345173) (lf 10537345173)) (lf 26941055115281) (lf 48934106603545) (lf 1024085)) (node (node (lf 51129237020685) (lf 138550948364346) (lf 51129237020685) (lf 51129237020685)) (lf 11658900736126696652828) (lf 139103322218653) (lf 3211535)) (node (node (lf 8265006124671490523280) (lf 16644735060) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 8412634141899923931268) (lf 1612349146718330918) (lf 3506497)))) (node (node (node (node (lf 873787397950718084) (lf 3342667) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611185315) (lf 16644964464) (lf 11611185315) (lf 11611185315)) (lf 114912455614661) (lf 62129454227497)) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 8265082710607389065360) (lf 1957999)) (node (node (lf 118207768879251) (lf 138548935098396) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827363070096) (lf 123709622493337) (lf 16980476124)) (node (node (lf 2080595991) (lf 14362894422) (lf 2080595991) (lf 2080595991)) (lf 105015844126878) (lf 1843297) (lf 3277083))) (node (node (node (lf 7231862348606289805445) (lf 3277151) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56627600613411) (lf 1794253) (lf 136904835899593)) (node (node (lf 14027202705) (lf 14227767303) (lf 14027202705) (lf 14027202705)) (lf 130303739076749) (lf 119311307530389) (lf 62129722499121)) (node (node (lf 88520954912905) (lf 138549740404776) (lf 88520954912905) (lf 88520954912905)) (lf 1581225) (lf 14967070931) (lf 141303956119745)) (node (node (lf 35736342749213) (lf 117661166649416) (lf 35736342749213) (lf 35736342749213)) (lf 565315) (lf 8302034753247350751392) (lf 3506473))) (node (node (node (lf 40134926082057) (lf 3506535) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663433) (lf 14832771277) (lf 15906726059)) (node (node (lf 46731190509587) (lf 92369177608216) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 1540279456911376406) (lf 8892402629997261095088)) (node (node (lf 102815008776339) (lf 12482797626) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026797) (lf 68725718491165) (lf 3424517)) (node (node (lf 123705863954589) (lf 15436734566) (lf 123705863954589) (lf 123705863954589)) (lf 117111747322053) (lf 130307766132901) (lf 3359035))) (node (node (node (lf 112710479093893) (lf 3506545) (lf 112710479093893) (lf 112710479093893)) (lf 32438613270563) (lf 1958095) (lf 139104127639781)) (node (node (lf 14295441557) (lf 138548666662936) (lf 14295441557) (lf 14295441557)) (lf 35737416572945) (lf 53332287332425) (lf 16577781975)) (node (node (lf 85837127663781805736280084) (lf 12885549120) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4362592315) (lf 139103053652125) (lf 3326223)) (node (node (lf 2886000675) (lf 126458199326806) (lf 2886000675) (lf 2886000675)) (lf 56630687899719) (lf 135805324288167) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17761bd8a4c835f17844de86f913861bdc4e585dd0bbe0d0c1a483470e1e25f4475892b0e1226ec4ca871d0e3619fc3428a371452271c4e0890d039606ba3aeca93108d177e38385dd958e1c242f089bd0df2270c2ef899513761bdc4e5871b0e3a19fc235844d0a76177451b89c1153a0d2447545dd8e220cb42ee86f28bbf17844de875d06860d244be88eb0df2270c37b89cb0e1226ec4ca871d0e3619fc2ef8a37154a1c423aec5e1137a1be44e186f713961c244dd899506661bac190834306920d1c388871d0e36258c4be88eb125618a433f869306f6271451b894913820d7c0eb8a4c8bc31c2445d89bb132a17841a18349068e25f4475892b14f61f4c51d86f10646294455d84d1003e0fc44e186f513962a444a48ab30eb928ee3e98a7b068e24ac1a488eb068625f42f08709117626ec4ca833314fe270c37a89cb0e3a2a4438d8a3b0afa252432f890d156607243ae837906f60d5c4b147d394f61f4c1a3892b069223ac1a1897d0bc222ec4dd899509e61c3c28e850b138226fc204811315a6007c56a89cb0dea270c53f83f106661bbc2f44ad582261c244dd899515ae2b5419c87658fb61d9441b8ad98b16137256bc71d0e36197451d4ad58476091430489c495a722ec4ca83230666083c53f82050402087c4e186091292271417a82450c2a09ac19c8a89948e1eda53dc34911d604144868a7b0a1626fc0898a88955f17342f44a7b932a178445d8107003e0cb43e989bb14f6130455389c30dea272c51d85d30de52a9e2e686f294f70d24475834312fa041448681c90fa61c243888a7b0e3a272a53dc6f5138618e44e3838114f51f4e1a488eb068625f42f087090dce1ba437586fd0e0a1c1c4df838102260cdc3e9876b0f1e1fbc56980d90662041448681c9026a13ec4e08aaf0e3a272c55383a6955f132c2b785e9155d2b4e45d89950666133c2688a7f08ca00f41fb4a8981b213cc28e89c1039604d4544878e8fbb1f7426e876910712b4617a8948959f225443a4acd87161ca2565c7d3112a1e3a564c08f08721ddc4448816958f0d0c4be4ac5889616123aec2f50e1229341d189c50fde1fc437d876b0eba1c443e988550c1e18a431783371386271c08982170cde26fc2ed84a515870f2c26844bd8dda12f42f44ac182260e9c55fca49066d178619280f30bc20cca55ec7ef074d2aee0e481d7121a270428e8ab98ae2133a55bc38107452ad631c87108bc30d1c00c800f0e1226ec4ca85e1138608e437a8a9113952aae233872095231c6c38e8683147517861a3892b069223ac1a1897d095203cc384823312920bd45598a911382147455585e09523075c54e8a908bc317843884aad8a3a2ab2559c70906da0dac4e5890d156315f438e4a91875a1fbc3b58a90955f272c37a89c2955b15bc2674aab8df62714554c24515151c264e487030e112a2e1c08a4b94960e9253ac7f7109f214442745e18bc21342384c9c9069223ac53a89cb0dee26f44ca88bb0dea270c3848a7f095208cc4a4822d12562724554834312fa0db417a8a8b07021dac3f783a495531c344e4488d911a223c4244a79894a13b2384ca7513961bdc4de89951176272437a89c30e120d0c4be8aa7068e24ac1a488eb0e061c2c1c08a790ed61fbc1d283a70602075c4e3873b13812a9e1b78333020a2432552ca9d13812a8e3078a8490ef294c43b4aa1952621d2384c6ef0de20c94191801f07e2041c2f4870909a106be1c081ae953f224c3934a9d8dfa26fc54dc58b14e529ee3148641138a24ac35183010e4e299e1d5889394ce224a3fcc7f914f61ca242dc88510b529461908a5095331da43ee4a978aaa07442d64a9582920d4a549c89511252a461c087d315160cdc2858113137d2a3e42d888511312a2e44987d307020cdc394810b0226161c27589be94eb2a2c4e186f9139226f439787310e661c343818349068e271c4e0897d11d624ac180838103ae29d41d54a8b95162722546c5c90c5a1812545c72f0e621ccc385870306920d1c4e389c112fa23ac495838103ae06be18083ab14ce29e2069c1af01a60482544c58b150f1dac41984dc950b1a8c3614a838b1616b2540c1c9075929fe1118237003d29f62c3872494f71da444f4a798fa6224c19a87270476091434f89c514ef17243024a758fde1dac3e98893066e1ca408581130b0e26fc25284ea94e70e040898729066e29c644c87d7910a1f5a537c89914db221441a4a6b894e1bca362c66709021b12534c1d70755299e44a87ee94cb12942734a6381da12a426741ef83de0272530c08f00c21dd4443876c94bf04141994a5d900e1dfe04787590efd296e2ad85ac94af18e452b4a598d1208cc2f34a578d12179a52ac88f0fe1294e447888c94a30dec4b14a4f912a2162526c2f5048a0e8c525c33514931fbc523c8950fa5291600780190471290e44287f2948306140bf8071029a052c51fc00b011e1d2c44487768e9f002c3a6c74f0e9928f63b487f89477159c2bc844c9473042c19b482f911e20ba51bc5630ae6113251ac0d9066528ce00584390e9a220c40c4a318ade1c62517c15d06b928b63e983368f9f1dd444387ce83bf07ac0ef809c8893112400f4a2b848a17da514c56b0afe11322c6c1190b1a13722acc4870ab216c2513c3e5099928964ba8959143e0d7c1bd82fd0749) (ReplayFast.packedGroup 6 0x14da0d2c8950349196643486588a6f20ec29b445b9046116a3c1c82508b51e06410845a8873207421c41a58f520692064c789019102b63c180ac8efb1e1405647798f0e02b23bac7810159023e3be808e8ecf1dd4047475f8ef2023a015c76700551d6e3af802a8eab1d6c015400b8eaa002a3a8c75100151d5e3ab800a94830d945204b7d976e2ee25b3c04316f9205e23b8816962b13fc5b34ad388fe2c522eec35f0bb92a765698a9c94c301045304be589ee2f8251bc3c9146d2c4e37f8b12971b129c5c64b3b87862cea5a0c515168107be34181ee95cf0c8c573424d808a093224ac47109290f6e1df83da8d5b11dc356459588ea16521eec3bf07b901860208060880b011c2024403808e100a200c0470801046e021811a975b11fc5d64adb878a2b6a1fac3c307e901960248064894311e4250449f88f2127a251c4790945048602581208247012c0914255809a0952129c04d04a5166e23e859a89630f1c25843f387860fca1fbc3c307ed0fe61e183f88d6711fc35946b588fe1ad22eac3c90ba9167623e859c881b0f142064409878a102235bc47f0d6d102e1e2840a80cf01240334bab85c22eaa09fc049027d2cc60c48b30962311f458840d38096034a5f1c6ff080e180a5f0c11309b91dee3bd808e97bf1b9c2f54bdd8292064a3a5c74b00152f6e1e8841897b3091413647e58ff61f923efc8950fbd21ae2e6820c8e9b0a3c1ab439b82a2002c3a6879c87330e6c04b8398902f10e43568817111221aa3e3c4eb0dda18123acc28508721d643e34bd78b0e139a002c151000a0a125eac29306ad2f4e34485ec97a3164c2c88ac8979f172437f860c979b1a7c3064a8d8dfe2a32277c2450d4617ea274c4e90dd213ba5e5c23b06692f2637f840709dd1dee437877a978f14f41ac4bbf92da162c4b54bb997722efa1fdc3c307f52f161bc83569787047c2754bc185020d425dfc6e30dca11ac32d844c977b1a7c3934bbb8a7614e4273445f88ca117c2134a7d8d3e29f25dcc3c3078a109a5dbc47f08f21b8a5dac48d0d952ece2e486029763042c2754baf8216161c2754bad8b92172c35b4bab8cc20a6a117c22f0bcd2ea6147820c974f05640c841e580f607940cb47ff91061ffa5d2c113026d2e8e301898a8edf220c3b74ba18c2e0ffc20a84db1066202241ac113039613742d687618ec220d209fc0b5005e04fc0324b9f959604e25ceca4f0f6d2e6e2368082903f207c21c4b9986420cca5cbc139172b2d1c1d64b938cce1c7a5c8c57d099d2e3e2528509099d2e362b38544971715c428d84d49713198436f4b8789a22e1637883329707212c2d84b8186f60e8c5bfca4916f12df6088810d147d2dee2c384f096f3044c19b430b86260c2c04e47cf8f9e023a5bbc1cb0b612d362828b5a8f3314145a64793910a1e4a3b4c7690f311dde3bb808e96eb0ffc2fa4a2d836605a23b5c76b022628b25b9c7f30fae2cfa3dec6330e211d8e3b187bc96e309fc5194b6f948609c23ddc8850f752db6119833296d711a42f54b698c4e179a5b3c0e316992d9653a85b096c70dec1228b3f151209ba5b0c2710756290e52187ba96bf12340eb841d07562d76521880c96b712342d84b5986c22d6240cc81908712d660e483a696af14040eb813496ab13fc1e884b8969b072c5a64b538a4e2d4631f8710969f140c5a6c05f02752d2e10a827090370d7c1d2475388721d4c40d438784820e1c19a479790a21e5a51bc5cb146e1c625a4c3e90bd12d1e521879283df0a4c16341e183c207ba5a2c623091a106a5a1c5c90dfe101c315860896831bec3198b12967f091419a4b3d8086011419c4b3b89860fd259cc615048a09aa59bc6290c092cd6122861b04d92cb62b38b2c966715bc28e84d4906722544194b31819a14f40b34b2f87d61332596c4a709a52cae2e483e50c5617a2594c67b0db52c9e35785cf0c052c962cb84ab09cd2c8e1c083a49643129c2664b1f948e222a58ec6791637172c2f240fd81fa134240ac317061a02723a4c749102a10e258cc6a30b161caa58bc30509261b2a58ac65b0d660b9c17083569627101c56e86ed0c1107de3518619145507ce0f9809103ed029605380a507552c460d985410b352c3e4fa873513dd2c361c5833696171cd45524b0989321712583c3e50bc91b0635186c0960b101c2784b038b9a179a580c81708712bfe507836d12a12bf64c4868513192bee11d820c95f30a3c1ae4af781f22bd62be84a5099d1d663ac881e95670e545594aed8b161ca20d5c35906ba06ac5764af38c8a1c42578c3e509a92b3e37684ce90b32b3c42c4aef851e0b0a576c2df01392bae35185f695d317242f24ae7843e0cca572c23315c71a4c2f347a5911e1e92570c6850bcd2b7e23384650e312b7620386ff09d92b6e37d86fd08192b5e37385e695ab0f942f44ad387860f142154abb85820b0c237808295670e5c04e47a78ed21e9a42ac88f10a92a96346871a953f129c2674a9d885a10ac22e83fa8ec31d844254a918996171a3c5c78b0f3722243cd47cb911e1f2a53fc0f31495295652a885494f71a4c38d47c38f1622243e14a518b3215124cdc99b003d14a6294852313ed292e25480d692c32584458801e94770d241a2893c945314a428b8a028f6321bc3d847d3953e0e922f0c2451495177e37d86290e21)) (q (ReplayFast.packedGroup 6 0x7241d687f50f121fcc3dd87ef1526291c28084f70a060dec2ee89b71626280c50d840717e22fce4d984e897e3161c3944b1389ee2c4c5028b0f14392c4e27b8501161a3004085812f17d21c4439889fb14122f2c5894be98c1e18cc31f8271042e28424dbc9c9139627044e28c010e62171c5ea87110bbe12044e3860f136e270a4b2cbf912060d7c482424797e2091c4818905123a237448082f506f60e943f78a4716f22cfc4898b0f1231091e20789651242248c496892711be24fc49e837b16b2038c0e487ef0fe21fcc3fa8a470fbe1e943c9878916f204d409d893302221bf45f48c0317e629841238334980701c40c28555126a1cc45a88bff8df224da5f4c2fb00da02a40c28555126a1cc42e3871116a212643078937136e24ea4b2c96511c223fc47188e7114223b447e82f506f60e943f787f50fee291c3ef8a930f12213c59f89a311f22edc5ea88f511f615540e885590b6216b41a8858f0b121c9c24986571591259607181c912ca25644ad894106f62d643f787f3148e1e4c5bc8b3f027604d44a7895518020144085863317aa2b742038b410dda12b41e38a9d0402094430185e70cb61aca4b2c1c901c60bd41d687ef0fe61f7c3c9813b026a015402d810b0226257c4d889e512ea280c1bd85dd17e6286c0fc8add095a219a4afc3810392038c17a83ad0fe61e4c09d805b00aa04d43f787df148e257c4da89e912ee2fa45f9495f81c6072417a83ad0fe61e4c09a813b00b601543f78a47132e2fa44b2895f13462d9a4cbc1c901c60bd41d687f30f2604ec02d8055026a1fdc42787f1105e1fbc52385dd13462fa40898c01022204345ff89970e621c4431989dd13522d9a600c6fb0dfa27fa5ffc0e30aaa16c425c8471077e2d9a5f8cbf11206241448e88dd1202243448f82f506be0dec02f83a50fde1fcc52387bb167e24645ea891b0c4609c41078217122e2ff631485c917f717a42f3846707e92fc65f88bf986c20dac4a04bf197e22484491892d124e24ac46f837b16b2038c0e487ef0fe61f7c3c981350276015c02e8bf797e62fd613f835097e72d9c13e835097e32fbc47f8be711f92fbe07181c917db2fb41bd894112c60bd402f83ad168e04ea5f6c3a70fde1fcc5238793026a04ec02a805f00b6264c4dc8beb93462d9c5f4c23d06692f9e47088e311d60bd41bd83a50fde1fd43fb8a470f12213c59f88f9176e23d42aa8bd503a216c424688fa97ab1bec3978bb98c5e1c425dbc6fb0e62171c38885df0902183c31788f711f626de33786ca934f25a4478893113f227dc488894d134e26dc4d5c4f306ca27344cc837b16b2072417a87ef0fe61fdc5c08a470f261eec4f689a30a2a14444de89ef00be1e6409c80e1167626ac5b34b3b80da123c3bc49a7929a244449888f1134e26dc528c36506f62d640e482f50fde1fcc5268b81148e1eec4f989ed14a226f4587cb0d066a2c060858adb84762d02528c6fb00be14144f787310e22177c30789f1135f085c13849a7929a244449888f1134e26bc4dbc343130526be1b2837b16b2072417a87ef0fe61fdc5268b81148e1e4c3dd89f313da268c25689af137a2b744d9c10b161926be02f899f135708f41088268934f24441b288f1110607e41a1898306f62d640e482f50fde1fcc3fb8a4d1702291c3c989f313da1bec2e889a3133e26f43198407179618224cfc9cd1332017c09d8139133e03845b349a384820cd24cfc06d0ef21204248848f13de2c3c2e3499b925a249c51f4997934227544638a3e932b1dfc422497b86522f5400d4947865205641ac492989d213ac37f840a9217172c37948e986520c9c22348d388d6119c26948cf911e0d62462c4a702c6158452848c18dd60d6208ec329095204740af80d68c1714f430588b7864e0d7244ac6f109a5182e223888f06520d72303c6070dce182a447c165088d222600d8882910f0a2c14787ed0139221601b8082803f234c00f486f919221ba436c8db10d921a6451886890cf235c433485d916a2172441c8c11335214646288509087233c4214841914e210241dc8cd107520de4558836904b22bc41248239176208a43ec03b1675113645e844c878b013c1e2487b88f62b6a206c47b0819102623d8408881711ec20547ed917a1fb2202c4730809100e2398402880311cc200440587821012201c3c1080510061e08400889b22dc226401d803a1132009c0130899006e00d844c803f26bc00f486f9346007a436c9b7003d21a6474801e90cf26cc00f485d92f6007a428c99f003d210e4d5801e9083242c00f483b934e007a41bc929003d20964a3801e9047265400f47ed932e007a223c447003d0f161e2801e878f0f1c00f443d887a007a1e1c3c3003d0f261e4801e8eaf1fb43ab47b58fda1ed23d5c7ed0f551e863f687a08ee31fb43b84439908610e2047c843011d002e421800a9043210c420475190de1d4240ec86f10d9204644188668f5f220c3d7480591062012400c88916011d2e444874a8fcf22243f34767910e1d9a3fdc887100100ae3fd802a8f831fec3e047cd8ff61f32064c88501911d6e442875a901b22144064659911e19623c0c88f0f011d5644787548fc3223c3f0477990a21de2407c851106d1ea642888108f0721f43c1477d90fa1df23c4c87d10f51e1e43e885c8f0b21f44074537912a) (ReplayFast.packedGroup 6 0x13cc3e18c4f123e25dc071836103920dec1d387ef0fe6291c3c98b79169e281428a89ca989f1c3438e4c4786f607245ac87ef0fe21fcc3fb8a47105e1e4c4278c4a8f870a7c4b48999139a27e4488837b06c207245ac871d0fde1fdc398872f148e1f7c549884f13de27d42ac8351066a0d4c39382d30cae1d6611e814f0eb110a61d08c47069a0a7c21488ff11c623741bd83610e3a1cc439788f511f60c0459187ef148e1f7c5498b0d066a0d4c1a887270e52090411e814d0296195c142858b0f86046a214cc4f120a25dc07181c90e3a1cc4397896d12e614042aa838106020eac3f787f10fe61fdc527882f0f26213c0fb84b90f3204ec2d885ad12e20f2c4b1805109022efc203842898a3007400d8960989f0dec627891f0e3a1cc439789151236075c280830107561fbc3f98a47152620345bc8b3f161a0cd439489131232042c11d8587168213a448683fd00be2d12420c01d00362102627c37b01c607245ac87ef0fe6291c3c98b79167e2d3c6248709161f281450e8b0f1395313609d813500aa016c5f5470981c607241bd8b590fe61e4c5a787ef148e2de459f87f7109e1fc441787310e12312c28089fb161e2822625c0e3027604d402a805b189615542d884b908e20efc5f54c4b934227545f54c4998021c4438e8a1d0c66272a623c96911e227e44fb891106f62d643f787f3148e2a4c4068b79167e27b44f98bd513ea1c7439889ef161a0cd4394810b0476161c5a084e9137a0ff4444c05f0a0a2d12208c01d1111091e4d382470822248c480893d188e0d0c4924c4791be038c279837b03922d643f787f10fe61fdc523882f0f26213c5bc813b12661454288892b126a15542d884130971104612389a7082225644708c311883240c071894109e625941bd8bef16b2149c28a87f312a2253c3c9811316ad104612389a70822238c46e88fd17ee30f61a188e497ef0dec1b282f5074a1fdc42784f317ee149c28a88f511e615540e88a8297ef0dec1b282f5074a1fbc5238b3f11f21bec3ef89a30fee213c54984f311d62fdc47a851108120cd411d8c3c8eab039c03883d300b208543aa4c3d95261c9c34f860d0b9230ee37c88f697ef0dec1b288e70aaa07442d885ad090612341a887270b120a0440b441189e6269c6138411131e26c451188d513ca25d448e80e306ca1c7439c8a0d071615540e58c37027604d402a805b18520cd43ea87e117ed30a61208c28985f1be450a4411984630bc2084ac7958e2612208cc2309e6309420885270a2a30ec6038555158f162c41a441181c613cc56384109483044c60a441189e630ec2888c070686072c2aa80e3116625e44bf897d00be1e643c787910f2a1e4c52387a5105e1d8c4258185097216c4036841118120e1c5204c3b86862612613c4f312ca0bd445289b113ca25d448e837b01c607241d287ef0fe61e4c4e8c13b185604d2452c2f512ca13cc45285270a2a274448289151226075c5c049d185ea038c0e483ad0fde1fcc3c9813b026a044c4b5899d13a20dec61548a585ea25942798bef120a2294484890d06f6017c1d287ef0fe6291c3ef8a930f262de44898511122a075c5f6813901ba03940888c1986a20d4c394827f0a6a0e6a123c9a7048e30ec61e8c4118321404613898f1446283439c871c988b007400d8866984f309c62189910e7e283a621c7330e62261a620c925187f0d0c49e4c3d92b230c61a18942983330c460c4c3b91ca30e61a188fc986330c44ba8365123930c66118c2f86ca309260ccc191862263c4d88a2311aa27944ba891d01c61c7439c8737141a287c1c5855503960be461b81350276042c0898c2b185e280c3d187b7108e21d430781850b5a161c274840714360914351826b05561b0a61bc78f0f22291c3d283351346061411e806d148130d613e8a3e9867286c3948a71167d30c66118c2718421ccc398897912fe241c4c380e30aaa072c56d8c2f0c7e307256dcc1515b6044c4c24c2f871601446168a4718562c32616c82d108e12e42d883cb090210ba615c05b00aa291c5f54c29847a2d9a56dc38b182a04ec085878f148e2cfc19a8adb1315309e38e8c20983b1be44c44be98c1e09bc1228be8983330744c789c914462474071871d0e721cdc5068c19143d307660e8c258686241a611c34312b9307660e8c218686264260fc7db101e137a60ecc1b0e392b1e0898c1d0f1e04dc02f8ac6983b044c6094c1b81c61ccc398872f12fa261c4c68c198aaa072c3cc8c17891a2e0e3c98b82982b04dc3c78c13948e2c32608c2f90d95303e3658c0d8f7621e2605c3431319302611e821104d9301e1a18986980b11cc52e8404848f269c4b28247180a240c482891d11ba240448f82f506f6140c27b8501074a243448989150fde1bf43988a470e222cfc3198918980b26dc490892311be24fc49e837b16b2140c27b85010fea24ac49989350f121bf4398871116a2171c3078645126e120449d866f18070bf436549b7936e25644ad894111c20dec5ac850309ee14043f78949129e254452386fd0e622cfc589c7110c6625524dbc2f5136e23fc47188fd06f60e943f787f5148e1e2459f88f9176e23d427f84f511d62c3c47949b785ea072428184f70a020eb43f987bb0bba25d44bb896312d625b437e87310e222d44319896f12e2085c59c45dd85ea))) (q (q (ReplayFast.packedGroup 6 0xbc437e808f0ef61f143cf80c506aa195c14281f9086621b2016c02d00f201644b488e30e3a1cc4397896d12e6075c1c0830118a901661ed88f10a661c74386872f11f60c0439888f511de23b445088e706f601643ea8a470fae1f8441787ef11320eac393872903b2071434f86a50d461a842c3858b0b12169c2d2877f11f2207c4798c01089e046c300870b07a518060a480d306aa13a44cb827b0c021a0c33243d3889e06440c980d900f612e403284a307960f3421788ea82371cbc47d87270d461cc447a87290b16300447c869f0e12034c0c880ef10d217443cd40598e5e23ec180873111ea23b445088e706f60a7c59f8b0d066a23e4085823b048208f4384889f113a226c51e87e50f52203c3c483ab03b20714047877b0efe1d7c3e2878d100e046c08b84f50b161d3c26d84030c46123402c83d30839046e08588f302362d0406388eb06aa188c24682850caa1b2a384c6fb0e6223d439387290d3e161c2c5881d11e50f6e38e83db0a6701f4080819687b71c34397873106f60a7c1ed8b790e12274c23e847b17e50f6e1bd87d50fb21f6c52387d70fc220bc3b187850f2e203c3f78899114e0dec0b587270e5211dc2c383db03ae14042c5858f0b120eac17f82f10602280446886fd011e1dec3e2879f018a0d5432b828503f2007c219c0ef095a064406984ea818b0544062810d02690f6e23b837b118e268450583010d4a1a8c35083ab0382074c3b3808f0ef61dfc3fe87c5107e201c0008595103e13dc08984df0806017c31183cd090a1072000c4330a6614d41aa8285000208f40fe826904d6017c09981310c3e0f6c25c48a793de269c4fa470986f62cfc5bc872f0e622c3419a8b3d0216044411d82410e12229c4af81d70a020eac17f830104c2097c60289e1135a280450c8c29168203944e389b782760f4c3ca87850831257e1bd8335048208ec586811102162cf459f8b79134227544fd8a0914162d0418089c10756017c28186231017074c09387c30ef630141e9883f083220244058a93105e1ca425c85330b29229e39787ef0fe61fd4549880d0f121c9c394869f0b0e229c2c4871f0a0211dc60086670d061a5c349895f06021a844cb899d13fa187c3658b17133f121c564499789d213ac02784ab095a00741e3495f940228645098b4109d2271c1fe805f0c422f6a453cc010e6227ec504881d89d61bb43cdc70b0c091c264f789f513da27cc0eb830116820eac4de87ef0fe6017c2828a93101a1ca45a2858707fa13a2214cb7f0755091e00587c5050901e6214802d848e1c2440e802d11c2239c4508bb70e1a229a016c37b0f362534080819700f201fc01680370e3a1cc4397870d0e1625442518c1712ae10bc0eb87f30fee25243c988a5901a213c41e479b86f6206c3f78a930fbe291c3cd87f48e1325943848905128225a447181c9184e038c4db878b92be2fb2384c965048e0084006837b132e1cc4397870911c223c447388a111da237447a88fb17ee206c4db81d10fde1fdc4578a470fbe213c0a6814f066a0d442ac823d050228ca384c73112ca1c24481894d188e31044db4709914a0dec3978731182e1fbc5238b3f16f22a4c3ef896506a22c3459e833504fe042c08681110476267c384878b13da2d044f9499786f625941238021001a265c47088f111ba2fdc40d89b717ce1fbc5238b3f11f226ae37d87bc932f0dec4b28997120625340e48b591882038c4db87ef17da291c5bc8b3f18022c4a452c8a5135624424cbc37b10361fbc54987df148e25941a88b0d167a1c9c394827f021a044423b8587133e265c45289aa932f0dec40d87ef148e2cfc5bc8c010fe61eec17a85c10e221e2c3198be9135230aa3c5c1c906f6206c3f78965148e268c3f987930fee1e2c4cb850117dd267e4848c18932f0bd448889bd14a2267a3c5c96513de24542ee8bee848f091c3c5881d928225a4471838105ea1c74398872f12da25cc0eb8c548f1705ac1bd881d11c2239c450881b0fde291c54988a70e621e2a453c37b10361fbc54987df148e0d7c0b587210cce22bc5868997018e067c10a8c18903b0dec38e87310e5e305c3f787f30fea1fdc52387df15261e4c406884f103a1e6c4a488a712a2255c62cc1d710791e6e1bd89a3167e2de45868b3d0e4e1ca408681110f35315e00d801d10492ede0b588e111c60bd41af837b074a1fbc3fa8a4715261e2459f88f9176e1e2e47a8b0d0e5222bc0d1858b0b12031c0a8878b023531561d587ef0fe61fdc5238a4f0f26203442781f712e220f4580896298a7180c627c6ed09cd2c065bc8335066e2c044b5483d8a02017c311848d169e107425a85b0903b0dec59f8b79161a2cf419a87270e52042c0868111047609043cd894f168225523cdc47702d60bd41af88af06a2052429a828103260544034879f0f3620743bd883d0d5a016c0e9877d0926165260bc81b12a2255c4d3c1d706020eaa4cbc2f506be22bc1d281490fe2064c3e58069056d22be17a835f074a0d4c3f087f0914f0dec4a689ef137a0bd41af81d70a0a0e945f687ef01b21f7c54a81909147291c59f481b85ea206a123c9a7048e259445788b1114e228c1bd8c270bba265c5f74ac78e66310c2aa84f3183614545634beb839615542808c1716291f0e1c58beb161910a61d08429069a1f0c62788fe8f87) (ReplayFast.packedGroup 6 0x16c0ea849302761e543be806f00d628ca039cb0d02221f0c3bf8055103e121c2a8807307b21d6c22d426785f210cc4f288d51362099c06c80dd01ca065c0c8806902921dd43ea87e106aa09fc14087570e9e1d4a3bacb0d0f86049c09484930ee91d4e3ec87d711321ca42c4858f103e1d7c243805b03aa1df2133c8750f1e0be4219850113ca26c43a98215042217740ea87c316ce1f5c60a889904ce1ca42d486ca8ea71edc21985010df228543a9889f15322de459f83351406286c11d8b4313921e2e02f862304e11d4e43a87b70f1e27944d887290e4e162c34f86a31406286c2e4870904d609c4365823d00aa16a42ee47098dfe183c3118603080e2722300c6010e3d0dde2aa81cb086614043c7882d108e0ddc2ac85ad0b621f5c2c488990e4e1a842c78493159118064ac8693185d177609d813500b62d9a002c001000a30f22d3c2f700da0ada2d2c94b12ae1a2c15543778a02167c0e58c4a8557004c62b4079803620ea002c38b000a01e438e40ad803a006c009885c80f31ccc621872f130622cc4bc897f1286263428082f9086602b41bb8b79167e2c3419a89851316042c086823b047a2d044be805f0c46123403c85a50ec61e243be827105561b2a2d2c48d0a0221343ca889b0b622d3c39385490aa20394299c6a114650dde3ec87db0fae1e143cb884f113220f4394872712fa161c2c5869f0d462614600898b0a2a101c3198c52815b10cc17c897f12f222cc0e181d50efe02b45bc8b3f161a0cd43e18985180a262c085812b047608545a0897d0c462d1413880c58f82204a056c2f912fe25e43ec87d70f12226439487270b12162c2d4869f0d461a844c28c011316207c33a86cb0c1e188c30f897d1312101c5d9400587160a7c38e873313061ccc621872f12f225fc280898d06ee00142ee843312fe25e44598907018a2de459f8b0d066a26144c5810b04762d044be805f091a01e41818533169e03640c88197029201a41a987e1015914ce3c787950fbe1df41a9806917b901e602f8b0d022214043e18c0501ca01e2062c5010faa1f6c3eb85a50fc21e5c44c879f06a61ca40d0853501890016219897f1166072c0e181d50ef6023c3bf879f0f8a201c0028b79167e2c3419a8985080a262c085810d025608ec5a0897d168a20243ef8a9306a61ca429a8150800b1f543eb87e111320d4c1a887290e4e14d432b800486ef1ccc397898d0866310c280897f12f222cc29985a706ee177660d80e3158e155456d805100aa016c3e18a470fae30b444c86330e4e1a8c4c545a7886614044bf897911661fa43f588050b4a2de459f8b0d066a2614202898b0216043411d823d0e9e2d0402a80e512fa01e609d8079168916963ed87d7109e226439487270b1e1624350877b0ea6124c2a885b08a67072c0e181d506ee1f9c3bb443384821a9419a8a710e4d000600083db87420d3202cc10101de219a016c5110e21000601689f911fe25dc000895b06be016448f8c270392038c2ee878a80b305ac02c88fe81171be450b405986f6206c3f78a4716f22a4c02c8b0d115e1ca408681110a6a05442ca87a1108901661bd881b0fde291c3f9879315261f7c1af89f903ae14044f489b511b227e462680dd01ca306404587c280030dec47f89f90002016448f81c901c62d643f787f3148e1e4c5bc8b3f169e281450e8c01139607f6319811b8a2a1c4202cc53313f200041bd88ff13d226d446c805909e607f45bc8a050a2a14444e5811b141d0f4e02f83010c462d7a08dc1d700be0dec586811b066a0eac120823d0fe61fd43c9813b01b203940cb8b6700d2123c3be41fd89e60dec47f89e911b227e43ea87db0fae1f843cb880f113207f450785110a4e28144e5811317ca017c26f81370b0e04e41ff80d90b8607040e98191032e052403d808109421ae4169c72706aa0b4c32b808f10e21ab20feca470fde05ac1bd88ff13f2075c1d582ff05e20c043eb88990fb61e5c3ec87630faa1f8427989e9136a236439487270b16163c2c48a05011e1dec28a88710f3e272c062805f169e0d5409c80e50cae2d9c35681fd16690166000829f06f623fc4f489b511b201645bc8b3f1892300450e805f0a061c442ef862f0c1e285c51083d106022d7c50785c10b0e0dec59f8b79161a0cd412083db0ff20eaa02cc7d711320dec02c8729141e161c2e0400186f623fc000891f0392038c5ac87ef0fe6291c3c98b79167e2d3c58740018a661c3414f88ff00020dec59f8a1d16f2300450289e9136a23645868335021608ec1208b411396017c1e98a0f0e762884180862307b60eac3f787f315261e4c3dd8729169e09c42c380d9041e2e1427543db8a06017c088837b10150f4e1bd833504762c340858b3f16f230041d0859f03ae1d14317811b07561fbc54987270e521a7c2c387c68237140c02f837b066a09045868111167e2de417f82610f86301407289b680f31e143ca40018fae226452387ef0fb6203c3ec87850ec61f5441787e106f623fc4f489b511b21c9c394858700b2283c39d85bf1442120418086a50d461a841d581c103a61d9c047877b0efe1ff43e2883f100e00042ca881f09ee044c26f840300be188c1e6841c80b31f5c44c837b0e52161c3938a470fde1f6c3cb87d50fc205ac47f89e911b2075c280858b0b1e16241d58a0505fe)) (q (ReplayFast.packedGroup 6 0x9144b885c90c110eb64ba88b1041e08b411b82330446248c4a08961095233944bb834306922574471836d05ea2adc4b681d7075a1fbc3f987f710661e4c4278cef0a421c3c2858b6f081225c42e48cb299df25b445884d1099e0f942a389630a0a017c09c85ad19ce33b6085858712512ade107851d09a22ae41f2890512c6072467687bb0fe62ada676c05f0f162cd44b989710e76177a5b7c5250a42238c4b181d700be186c5b783ac99cb25d411b822312c212a4192896719ca159c2bc875b0cfe1c6c381890a99d71bc42674ce98af21d6a673c96b177e2f82672c4d30bc61c7a671c63d15c129364b88381149933863c487f499bf1bf42858a6499bb1e4c09d474d864e1d32653cb79194e2f9266dc73b0e2218bc322840a99b3213c42f4cd787020cda66ac24507020eac2fb87870fe929765278aea83ef293c0fb42438bee17d41218a5c975f1e5c4278135175e16b252eca5d0801334e28f86f10ae203e42674cd18f0e1f62667c4cd099e333601d83f699970154070813a99930a641064cc7842e2ce445187b6998b186c1228cc38bf2218454c8b3e998303fc5cc4cbf87ca17a465ec6ed09a132ee01d8960997321dc3614cb78f26212a65ac58b0e4932ce37d86090c0632c61728252805b1bf40164bd384662f4a657c5cd14b132b639d84990a4e171a32ac353018e0d441a9865502a21e8440f4cab81c607245a74ca9983e0ce2653c80f0fb5324e48c8101192532960778332989311c42398c490f1a106a540c3011501328e192832310cd32861c58c9f95da32765388b7899370e2c64ccb3f14e2001264bc4af192b0c94379438f829e0e3a649c91901de210a1bec5c914b106661be8199074d324608080ef110506660cc835280e7195c039438982220e22647c2f107060e92646c07d032d322e1c5872699131aa439341c38386044409c4c878d421c9a642c19f06a527662e4862b0bcd232e4ec89a511962b22582c6ff1609320e1c5833516f208ec5a18a04990308443a78b4b80aa2d2a63fc15106a50846108823d04d531f619a8c29066d31ee0e9875e98f317341e44c778b9a17aa63ac63b07e931ce20783f498e3015410c827098df01f401f4c6d84e207ec137438987120cda635c0dd146531a64f5801d0026006c4364c678d3e2f8a632c1d7074d10464e784108e331a1438c407998c201e2631c0ad0d1626320e3c05b038e04ea62fc68d0d2e317a630c6850d22317e4f1801d0026006c00f40799426276c345801d002601e2623c68d188d31764ab868512a5316e17c8301128531661c983910eed315e077810112c1315602d81d302751fa636587e909261dda629c36103a20e9a628c0ef020221a2626c5490b59312e02180410271312623884770d91114e22984510971311e3498a12988b0f1c1e486f2988311c423a85ae986f2cfc169495f8dfe18ac4af453783aa30da1c7c5490b1214da0d1c1a3071d066e0cd819d0e5130f623b84750e4930de02d830309261de2616c58f071d1fa636586c3090e1fa21c6c38d0d4a1c9a1bdc001124624c449f893d06f61c72615c1b30b3930864978c2086f7237c49388a9125a1ccc398872f124a24d449d81d706f61ec41af892117d22ffa613c69f0c092d5e5868acb16ad0dee0eb850106f60d84071855516b21fbc3f887f7148e1f7c54987a5109e0cd41a887290e4e06142ac85b105aa195c0518376961f044c2c58b0e8f630dec1d387ef148e1f7c5498b0d066a0d441a98c1b0e521c9c086811105aa07fc29a8151049a1ec43cf4c218026007400d883698370dfc0024bb58c462ed260cc6a30e49305e2d786bd0e5516a636485a90e5519a635086690d850e3e1c78728980b0f8431585e497ef1a3438f4bbd977a181204bc09701220c72550caa10d852fce33f871e97df09ec1594be98d261c7a5f3c37f10351046009841097bb0dfc5ac4749856e0abc03b82810e921dca056c98101592106009884090ff1a8c43f438587060e143af4bb78fde2a4c59e4b5f81c6155458a8791105e2d5259ec37f15d92c4e0eb81c9122926de18081d7136e0eaa0fec6fd03f9290e521826a961f14045ab8adb89ba2b1e419878e914b20bc25c487f891a1b24440887910fe1da44524a67909e21fa528ca67000927862e486290bcd274600c8011021126de3fb884f0fe620343c98c58934f180c304899785ca1aca4afc4070b922d0c30182e50d66094c32d82010bcd22be39288a794de136a422c5490aa2207a41fc69f0d8520f61bf83a5103b224c002480b8b9218a457147fd891e120c1bb47e98d4220023e3c5c90f0a1e2436586c90cce1a7c2f2860307960ff420a40058d461c9a000c001000a3084511479b8ebe2014201478d901a21e23bac51516a100160008005184625d23adc01318a101be3198604800b0004002838b00de1c723a9c68d0e411c2650a85c90e1118060098c4488b7023c3bd87c50f3e0a14039c15106a901be4fb88fd131e1ce45068737143e279446a89b10c0201cc48e8b9300dd0dde2c4858f1591099e02d81d5027501ce280836501c6072c2aa8377186e2742037c2f9086614044f288d51362099c5238a93161a0cd43948727021a08f42c486a100de036407281270252065c3e1875700d2124c40f877d0aa221342d8406f961a0434280806f0f860854039406f85f2) (ReplayFast.packedGroup 6 0x25d43e389690dee1be44bb896f19ca25d41a1863512da25ac52687c712d21be44b786f7075a04fc62b8905116225cc67d88e312ea33a449181f300022fac2c1896308ca18fc2f246358f8e25a437b897712ea18d45338bec92d71f1c4b486f912de1bdc4bb83ad027e315c67d897519d22adc31a873112d518d64ba8c230f8e25a437b89770df225bc31a8a6799f6238c674892307421f1c4b486f7149a1be44b783ad027e315c4828975116225cc584896d03e600045f5853b12c61bcc31f832f155929363e389690df225bc1d6813f18ae24144ba8cfb11c622c44b98ce9124617244b88cf712da072c1a18cd512b925ae399871719f922c64ba87c712d21bdc37c89771a0625ba43fc3f1007217b23e3c13f075a03cc0838960827f25d409f87c712ee1bd44b786290c7225c44b98c230dee25a41d680ff11c604144828ce91246072466a47c7827e1c2c3e347238a0a1c8a3e3c13f19d2248c3e38973116225a437c896f0c5218fc4b889630c6a25b41a4834311c621fc4ae49678aaa123427f81d114cd22c63e38973027e0eb419180ff11c62c2438d8967116225bc2e68a6b156d259e38d871d0d06259a458cc2319d2248c4a0821705f20eb407f88e3020a24140e48bf91162258c3198a4c916333a4491878b0f761fcc59147c7827e18e44b786f912d21c6c33d89670e3904fe09f8cfb11c504fe4ba813f19d2248c1d680d9116225cc3e389770dee1bd44b4896f066204142e68343120a17a44ae836f03920f9454089630fe6017c66e47c7916225cc09f8ce912460eb406c896b068625743e3873112da075c3918b6f12c51c8e0eb830100be1234311813b0f2a1e4c3c487f310961b241d587230b5d1f1e674892306022c241d680d90e2200b4285851512da25a44b181d70df2123443f8623169e25bc4b887c70f292fb6399895c92d725ac08988b112e62c2409f8bed0fb60cdc1c08c2297db25ac0898ce912460eb406c8797101e04dc673805f0e62258c2938710961333a449186fb0dfa25c44b581131523186412286a3067233442fb48b191622a444bb872f161225a437c8cf912dd2c26458813f19d2248c285851d0a4225ac4b1805f075a0d0c082895d1626044c66b4a91875a1bdc37a896912de13242e682230bd122c609f8ce912460eb406c88b10e221cbc39d873d12ee25b44ae86f70dea075c4b4896f1a1e0414657896517d922c66748923075a036437d86fd12e225ac1228113067233cc3ed89630f2e203c09a84dd19ce06f42c3873b161104fe67483ad116213cc682896312ea34244b48d0b12e6343c37e887b12d613ec4b6873b093210b4213813f1521343e4ba83ad0e221cbc4bb86f5066225bc2e68ad49a1734244b48d0512c60eb40828d0b120934362e6822315a9342e1a1895d03922dbe674892307022dba684c6f70a0213dc4bb896d12d6341e398802c9a0b140c28284fd12ea25a44b6896b005a1bf4252873112ee1bd44b78aa786462a9a674c34712e9259e4b3856719d132ee0e58134955b0eb437780cf064632ec2f443ad92ea2ab44ba8349075933165498aec96030ffc66243ad875a25a437b897712ea1be44b78b0112e6340e3978cf98d0a1c6a580c8e312ea0d0c4ae83811a0625c41d6896912ea0d0c4ae830119f225b40eb89b70756258c3f78a471601340e4ba834312ba33e44b68d0183ae335267fcb3f14920eaa66ac61906021a8c66a4cfd83e60dea43fc6190602075c43f4cfb869225d267cc3ad12d233de37b89770df225bc4ba8ce58e6218d25cacb9519552e863f983a28c6b1c7438d8563156d0eb64ba83ad12de1bd44bb863512da1d6e2b787310e3918d631a89750692238c252896b02260d1c491834312ba167c0eb84fb0eb6258c02f8ce48eb725d41d6896f0692238c1a389230dea25dc31a834312ba129c4b3852117421d6c2bc83df09a92e860eb8381174133be5508cb48c6b25d431a8aad868e248a533c5b114ce1b2a31ac9750c6a134429288e30a42258c02f83ad12de1bd44bb84d3155a25b42be89050396142c4b584f319dd18d64ba83ad12de1bd44bb8aad12ce18d429083df099e159c2be875b120a0d1c4918c2312da07441c08ba10692238a5d0cba116de25ca5d0c72f19e92dbe18083ab0fde291c5498b01000a25c231ac3cb12ea0eb44b786f512ee2ab44b6896316de2e842678bd50a8e25cc30e86350e6625741a383810692248c47183d38a0a0f4a31ac48d0df61c4431a83430692248c4ae88e300be075c282841d0b621e163c2884c977f0c043c54ba192ea142c4b5852511c60eb44b786f512ee2ab41a18bbf14e625725b7c975075a25bc37a8977155a22c44b8840b174233dc5b7896a99ef2ab437e850b09ce13b40db859a96df258c1d6896f079625b437a897712ea259c26b84f916de25cc3978adf0eb633d633d871a9743258c1d6896f079625d437a8977155a159c26784f30a162dbc4b9872f0e392dbe4b5896d091a2efc5d04ab792ce19fc348875a875b25d41d68ab70a3a2dba679c24519e30ffc6544ab7875a25b455b8b6f96de0cca66bc1390f1e291c66b4cef8226339609c878f1066339a58fcb1f06712dbe3788325064613441f88960956f25d461189750a4a238c285896b02261484458840912c6075c27983470e0e1c3c491805f02721e3c52383390476)))) (q (q (q (ReplayFast.packedGroup 6 0x378430f8623138537865098621138d377e1ef857b099937761f3810309a1376e38d846b0e393766482893a9baf06440ca80af010937561c58334958b11045624af982ba23a457c4dd38a42289a6e8c3f11129373e14c88b69b9b088c1994dcb83aa016c09c4dc9872a0a5c1ab4dc78b962b5263ac5eb0bce119463a4dc58cf2179a6e1c15d06b1370632f8356978712b45e14dbf81d6079c5d34d698ff23192579c9f51ad22bca6dec55b03a2162c27c8d249b771a1c33c8c6897431eec5d04cc3848a1854661421b864e174410d8ba89af3133c6bc8d76935f18844d74db582722b2c19d4bb98dfa2ee46da86450c7218bc2058a17069236dc6dcc6f913f136de2528a6519ba06dc6bb800f024136d637e871097731bf457986fd177229e44fc87110c72022a5dcc6fd1772102a6d9c23b184d19f6347867d18d136c6149867d0d5e19926abc15d0a8934fe65e85e49a632c1c1f285231979339e02d8ce694cf1bec5334cdb90f6336a467c015119d33262e98cc89a0b01340278606863f11ec23f860686370c6c049831e94fb1bfc53e4ce7892634c2543c58b150d0f561df83d48ffb11d43fe48358a0220d21fccce707f1267e23b8d0488e311c44cf4d2f808a34ba5e8c47517a10dde23a83769677095c1bd41cf839e2cea4cdc8a913352dd63088b749a6f18ac69b40b58c8a02d266dc04f19b52da62e48b6899930c9c6644ca5864a3292602c5c91809169662e85a4992335946ab4c618d0a34fa62fc1051921314607b8c5098bb1a0c62f4c478cfe31823bacc4718b9180637e87748557252c155411d93ce1802076c0ed023925861908960910b11a4442487b809e21ea206c04f0819102e027840a9b5f1864180826a9b5b1cbc5524dab8dce2fea55bc237156e1792561c0d9158536a6149835c9b4f02e40324da587ca13426d1c6830e3532ee08984fb19752d1e5a381349b4308e41994d9f83622cc26cec24519e1366e33387149b3315842b6801c9b2f1fcc1d5453f93ee129450141b9837214fc2cd4d95872a0d746aec2030535329e2c58ca6919f05941948019001e112c4678d5d06b9364e34982c89b23190c2f24d8f87ca2c6e3218b1a9b1b0fc42f5871f0b96159c2bc80129b1719fc38d4a678b92180c4d384410cb6299a204c04f0811362637884e6920b185c35189049b0f294c38a4d85879617a26c1c48f03b216c26c0c15903290f561e783d5146535fe01d83f49afb2c442784d7b8dba1b8c23080bd093d354e3728d530dc535b648b81011ad935e62bd8569002535de26884cf08ca0fda6bac369120d22360e5855b0b62223438a4d7390b21b0a53ec40717c629f42734cef8c221a8c677438387061aac3934d7188ce1b926b7c38b15d935b641d80ef122d2b861168ae09ad7283c3978a0a9ad327e439789f49acf359c39e87331441359e4c6872f1321359639d873f1319358e4c1873313f1358642e873d003d357e26784cd01e60f0a6aec2df0535356e2c58be49ab3197c14d4d57930e1cf45054d5582260e2c19e8a7115d9354e32d86b6906b155441a433d87160cf26a8c6110bed353e6a78d5113de13ec4f64d518a0213dc4fd4d4f91e223d427a88f29a9b075c6a3403180620fea6a5c6f9140d243e19083589083243c420490587fe13e42c58904999f1294283856f199d35264f3867f0d221802345c9e70d1619ec3004d4780be141409d4d4585be0b8c1064b6b88de2daa6a1c36506a535061f38b868a9b15342c485ac8b5712342d54d3f8c4e2ba21bec62706f934ee2bf868b0e3d07a60f48d3a9a7b1abc2e786049a77077404e4d398322063c23680849a6f17245a18cb117c52ade1fa8441156d34d6252850b099d34ce5498bf09a63075418181390d961e243ca4d2f848208f451f47dd8fba0ce2696c1b7024134ae10785e899e3044c27e8cf09a3f20e454c833892c30c8c192896096fb33742d984ce8a73091468f8004816b149c39d8499084e10b40188065016a02dc65685c50a722df2694ca9916f1349e0eb8aed02721da444f4d258e521d742d64d23894a142c37e8cdf14f233740db84cf1a4314e42cd4d1f94e20cea68ec73b0059346e08589289573041455c4d19879632f2550caa10e4d345e06e80e50e951e36365878d083934560828b851571344e0fb87b69a2300143518aa09a1f199c4f04d0b8df62ee2684c547099d2e0e5c1813a9a0b1a943508ac899fb0e9c5a381388d83123430b86c094b7072c52d45f58c221a8c2fa4cfb8c222baa5bac6a316e933de2cf874499e71ca453784e0955f18e45574ce986da0e92369c71d0da61c7a673c3f50d22119438f4ce5891a16ba66ec4ed09ce06dc065812099af2a4c0024cd18d7a1c9a53aca750b5d315e2e484410cfe299e4f0877394ce179203bc7670ee601da611c3ab19c21b1a5fcc38305e60eaa5f6c4a509992e560ec83aa96df1ddc3f383749613173c3794abf8ace133a4cfc493133d2ade31c85e508ba0b6e37286db05b61ada556c64502352a1e27d8c65150e1fba554c89314d1299e01e83f4949b044c1c08abf075525d653a83aa92df123431186c892d712344b149698cde1b0a3dec6fb0a421ef24b1c4ff0b61248e42c85f4920b17d442f880f09b5046e37e811a916318a401647c785ea331a31ac30116450eb61808aa8827f0c040e48b948003) (ReplayFast.packedGroup 6 0x20ea6d9c3010c461d8c3c4826b1b663862712c0f501d2219a51fc27f147d02fe05f86dc9c4715b408e4b218bd61a54340811d0ac22c82710c90b1aad3866180896e8947024c2514ccd894a33325fbc56117ed313e2878637080e313c3044e158d060472709c015001a210a708c56b0afe0472706c67f0bd538261aa827b058137ae2bc8d5c9bbf17241f28b07165a19fc3488d789b6f355c2f440af832206540d480af03e9366625285091bbd365625686f297ef15b42838bf70026006c1e28a649b1b12ac2a24d798026006c00e88509abb006c009801d10dd355e1f883eb089a006c00e83c29aa315a42bd811c9a5b1c746ed85670239318e4c6867b18c5012e025804f09d9347610082529a0315e40564cfb938a13f44ff4afb95f609ba53ac1d714ea0e9a670c4a51b6e13b2273cd2d09cd33362be871f13be133434b83f6937712944dd407980f2382257cc07915f10b9e03c82e6998f01e46bc4c1980f237aa45bc079116d2fde03c8d98976701e460c4b6b80f236320f4c07903d1004e03c8012803701e400d497b80f225ea185c0790615007603c801c902b01e440a4a3780f228da0f0c07903c106ae03c81aa956701e4559409d80f202720efc07903bd2cc62e48689160d05a60c781970a7a05a256fc0d313d72c4427549e780f22f1c00d8013089a31124f1c4ab1a91277e266803b099d276e2b385790239275e26684cf15be33324e9c5cf1b61273e1fe8a789377142451349818956355a4a5c03716d60fd2497c71d0ae6158c6d1811c91df18e468e48bd9446283c2888a04910f1cec5dc486b8eea256c3448a208fdb1cbc48d46479436280c4e48b43142916a64fb891d0afa288a2afc515179111fe2be85670af2210223eca2312b22fdc50f447b8c8e0eaa222c02514c1110e01e83f68877008c53040799c3201e44f3431f820201f40ca43198ce2157c38a41799b2a0d620b8c24519f5026e0bc81710b590266111823709520f1a04ac301107901e604c89eb00f2277c23f8e0c80f3025404c89eb129624bc03c409980f2026423f89df06321cc44eb80950686260464d83ad0002357468088ee81330c6439889d7012a252c03c834313020c0412b847b08fa276c30f866f0702331c4ef831f0c6626ec24686f90d96273c43a888119be2a4c51e89d3167a29a459180011aba23ba04ac319012a27ac39889d700f20d0c4c08301013602641ce83810876277c30c824519361a8c000890f0886276c6a8885b113216a2221cbe91662385a21dc31904ae1c2c18f409580f20d0c4c082570136383423f89df04aa0eb411988bd0886026404a844508760dbc1b18841000232941908e1702021fb4443886a925f1a8c30c82f90ce6216636185c590b228aa23cc2b906650c6623c89d70632274c03c834313020c041c08e110a332dfc534431980f20d0c4c0847b08fa337c4e783190a2a14644dd88ef070226da18cc6fd08f611f42738349063111e623d847d069211e44e986fd0a220c642734479869223bc1a1898104ae11e4293870f13760c7c6ce89de88f301e41c0830108f211f42e281bd08511cf61038252863311ec04c847d0631191e67086c888ff18a45d9407993ce01e4708431989d212b4090407993ce278c03c872f13d60c64706407993ce01e44f1847908fe1b6c323862f0c8a24bc4ef89bb0e7a36744e9473d93ce0c644ed847b08fa337c7094319812a01e44f1847908fe279c31c86df01361b6c39e8e150632260439d89d705d611ec23e87030e1a29641a486ed11de0e0427381d70756274c662ccc50fdd35764c08443088a10ec4a5836b1aba210270fc22505853576190809b0132111407b8333073a35741ab4e1d85ea2ce270bc23317312a2e122833a844f089c01982c88cfb09243a5407993ce38644f18443088a19f44ed80790d1236ec4a586391766277c1228e1d0d3b0bd41b68a8a8cfb38644f1867d1c2e1a7270ec3431301385e31789df1296385c1a182f51301385e4a583431c2e260234ec5d7088a10ec34e872f04ae026c04a847908fe1b8c1a18318863f11ec04d847f0df6180c18f85d104a519f64f1844318ba1bd433e4e1b85fe0ea270cce15125d2ece23d847f0df62eca5c0c1c91701385e1c08cc69c2b0d1c4f34e138df2273a708c34911dd383e08683389c1b1bd44ed4e0b8fc21f52704c57f0ad60072703c7311c0b15dc38e4a858c2219bc17e8a849c07149c28884089c0318cc5f14df98dee37d637a89f095f3306437a82e7983237d400b801115f20a3c1738df90dee27c2037c6fb00dd36e627b8e009833004400b8af9051e0b9c6fc8df5183237ac6dc8a169c03044c26f4c19851e0b9c10f82c697af293c54985f518320ff45eb45a98fe621e42d483aa85cf0b9c3a6421b849e086a6ffca151bfb1bd45114dfb8dea26226fcc221116e0b1a6fbc6f5142137d61938de89be724d41808a0a9be31bd45094def8dea24da6f6c78b091a303a6f3c6f5140d351635c8de10c3a24da45bc6811bcd0b9e147801700222be4193808100f6007455985d3116e06c41ce8d4505ce0afc3324deb8d2e1a0c00e4cf3926a24ac499893911be162c1ff811319e537a610f8a5e9bcf1a5400e4dd9926a24ac4998dd91271379649b86f5127d378e6f18de5142218645094de58c2a187c50c4de3926e24ec30889389bc3)) (q (ReplayFast.packedGroup 6 0x3a63758bb0809b27dc72c804d1cf1018e573823110cd01361c088d701ee00fc026858701d2000403186ff027a391c4ac881b0fde291c5868bb102160ccc2758223046e389a031c0e9000203dc1c08a1b167e291c3f7881b12b22b9c5b68233194a219c08f8063081503a607b80e906422f2673b8332809b0e040268c328ff31f5c44c8728809b04f40268e47000225643fc881a8f37291c3cd4bb18de22c065d883368f3728e45e4404d8b921bfc07b80e90642290c1998223046e0f141e3804d0f3506e65e48add01eb2c4437881b880c7018c07a450d815216c209ec4070dfe18ac2e4895f172a393a08fc6eb1b1103a6074811e807f04f4292803f141911f62b38dea807f04f4292898f027a149449e803f027a12cc28685230a4a394c1c0847d140627246de8a2288fb04f4292850d0a4600fc2598e5313920e045018b01143613cc0e883810b1625d46628a1f0e26314c28b800112b211f419084bb13b61b9c6d84975860225d4672413d869204f2524ca491ba939fe3898a0b1ad633e209ec13d14192f2e31585c915c9145e17a836b074904f609e8349131d051673d8988827b04f41a4893c827b0d2409e41419cb227da09ec03f09e60e044fb891d0aaa074409e8a030b16349209ec03f123a07444fb8555070213cc28b89c9075239e46928587028a25640a0837d16da102c37586f1027a13c20a2c38105ea0dac1d58cff0fa61fbc50d869f148e1bfc31385c901f32f2c30240df81ce037c6978334807f00fc2928a0d007e14944c7803f0a4a051449e852501f2148c1c08e7f1392288c5808aed1436227c51e8ce912b218d631a8e818dea285231ace1706fa000450f83630c6905160a2803e9cff14342928a02828b15f407c85230a4a051438f81971562394423787470cf639f459684d3003600742268013078d39f601b83f69cf71bec3148146823f0ca408f4a958642328c0008231167a2a544ac411f823e38e273ac3291c7139c650d8e3d8c36272201fc349007e2832674c2f519d132c60ae8e3c972b182430182011961290e19086f2807f0d2401f452b8e3a376c38d856b0cf630821f9c6830036004c41141478b9232cc304801104022ff201fc98f127a0e0401f84d70a56290c0a2814109e627944d881470642328c000802114de2cf408c889f147a2a641f982ff1729051e0a38e789c6308c41994a959126206a514c1970e3e11bc04243f3866a0cdc08b8d2e828f162c3158b6d0666256411b822305ea39cc1d287ef148e20cc54984db0e560ff419a869f0476181a01fc3811486051c0a2814109e62a54190832b13ca26c45148ca3000227240108e3112b200fc72383f29c63206c1af87ef0fee291c3ef8a93109e0cd419b8353185a052406381911a5e151c6c143f380fa0fca54ac13d028a05045018e7916da0ccc4ac823704460bd44338e73074a12b471c87ef01ae00043ef8a94807f01f40cb818f007e14f47184a439436263c521893d1ce20c841c08001167e29c459e4e719cf224f40a281411cea0e040a083ad143e39c42f04e7596da0ccc11b82231ce7219c4ac835f000205640c7819106b20d7423682df010a39be048839c9487286c5218a291391290e09e8145028213cc207852b081639cc4c78e79148624f26bec237044620da521c61b1afa1bac1c08245075a287c1998e71041e290c1d24d7d9afa1bc42788587162206442a383811cde1fbc42383a50b5639c450f4e739ce6263a5e7cbcf066539ce73a86eb1ce639e273ac40f081639d473ccc2f13ed39de11b822310cd39d66be86f106420c9419184f1162200040c7886706be01f44ac4e6f952639ba6bec333046e088c43384ad1afa035a739cb6d0666256411b822306be219c0008e39895a38e2738c2eb05ea25645b6868904660b2403e8ca29cdf1bc45f884f0846b35dc01e84d081eb0fa411a80f49cdb13d44fb4b9181f22e42735c5cb0cc939a627a8a969ccf27fc04a8a009a03159c6804e6584f60832731c543096139862c589fe9bbf18ac6ef41b983720d62723ca7b1c8e1d1a72fc3e50c76109a698c63b1a61397623f8910989b16246264e5b8dee27da72cc6f71445395e39383830d4e0dda72ac56b1ab9394e48e85251221394638f871d0d0a1d1a727c6850c76179a71ec56b03212f3e111823710b92146502885106da08c44a7479b8b922f3c71e860889b7162c26d447388e61e6a726c00d10a1392e5498aed1339391e7238be8870b1d7c1c282f10755391e7238e4588ca391225dc5670af212ec58486f3089a004c00e801b07913926724871c9283253c59e89409c931c7c346874680ff01fc0cb4e3d8c4e1d1c71e4e4798c21d1c53d41c5838a16b2722cc610d0a0fd401e8b6892cf03ac07d8866875328342aa898f03a2287c3a383010c462d6c4b388530cce28f41d4836f0e36288a537c58b15da29bc26e4e438dee2642533c62914cd39061bf8bb7976e314a1f9c197007e15fc1f94c85843a08ac4334655990a195271fc71d0daa1c7a57ac10515e938f6569871a9c7703cc0838c449c73056406b4e37807617a2714c013003a38a271ac6810bd503f61f880fc9c670c5c3724e3188ca1602717c3f1046a17aa716c6870cf20472637ce11123903d607a8c6e95c708a45714e2b8d2a1a0408e4e29803621a2713c4ad078d3866009801b003a) (ReplayFast.packedGroup 6 0x31345f388d50d7231941d581d905d626c44e48a0310021924227878306be000419088a70d16047438f898106ba05640c4884d990a0cca3c1c1c517ce095c5f8463187f6075c46a8e970a022d544298849109a28f44178c65075608a44ac82a70552047c692863109060f343c14b5587f6075c46a8e970a0216b42d88d83090618c64d88e57143618c473c422984520894188868d142a0b245aa807d01b2328c1994c8986be0bbc00087fd114e194469d811c905307145f84801892a20a4413880119121d9a74bcae106993a5646a87270d3e1b7c31389b11cae286a6d9c58f1a49305e0eb8c6507562fe417e8b6e97130eac1828c16930319ec5c448a78ad626021fdcae107f623ec3258d031875136e06980ae88e31a1438f43fb95c223d4325834711be11c46a784ff07f623aa238cae111ea192c1c084db0aaa23742a38db318a2040461d82078646095c1c086b917e6088c2e6863511f21bec4f08e4717fa1a442038e2911e61bcc2c588a70a8608ec103835d08e136ce57088f50c960e046d98c3a89b7192c57088f509b6353c27f88eb068e0fee7498c3a87c7237c37e86b90c6a23e4319840719ba1bb46598609134e00441f1844107f53a4e46f813d1d2318d447c44db8c962b847498e910c962b841fccc3b15c223d4198825701b21ae431a88f90c52391c2e483fd0bd20f2c01d84b907f220b44af883309b623ca748cae11d2230ea1fdc3fb00ca02e42134e918c962b847488e93868e237a748c64b15c223d46d9ce9106661bbc3758321064a0c8c31a800110d223e44f086290d2617a4470881b0fea0fa46d988ea9d230c0412b86b9046608dc11188e110d218d447c86fb0c52391c2e483fd1d220e943f787f5106636cc26d88eb027a23ca748c5c90df60c941af836b000223745218159128e12b41ae82df11e6128c129858b114d192e57088fc8237192c08d402b80aa00aa747c69701593a36348871e8ee3140425c85b1027602a42298413092a01843b8882a9d1715fc2b580ac9d0f1c9c743872884f31fbc3f98a470f260cd409d823b00a209e2744c055027529be0898a6e9c8b1c647228c6099331c4c6b58c989017202c50347ed8d060a4c16147cf8a8e15543f6871c860f1f3c18344878aa2121c2d84c17875636c42c78c169d0f163c4cf4e858e5e34ec38e871b0ad619ec7144e838afe395634b871e9c1b291c54983350e4e1a9c1264bf197e21c9a63cc63f0bda179c1f48c789a430f946908b2a9b5f0f945c38d218132134267fc2451b5d338e2528add15ed326638e8c991bb63952662c5cb1c1932663898a0b1ad633d255fc4a7157d0c3e341829303de0b0c187808295c30d1401f46318c622b82601c54709f113a630e866f091a300a07ac4ed01ea13a2570c5c915c107162c781c497e30eac2d882cf075107660ec83ab015616c2114c2290d261c7c70885cb14f6338c3a34be788ee11d43954b9b83a20dac1d3403f869200fa5c8c6f7141d18d61c08c98807f00fc50640e9948e03a431a833309d208c410f83c48c6b291c51c403f869200fa2d5c6fd1a6a13441f2840b19be13b40db8d2089f3162c27c85aa807f00fc4c744718ff200020b3c35702ce0d72076c4670d3100fe1a4803e80c71744026c3270de500fe02680ed007e24f45118a0307022bb444f8a3d1532018a07ec1d106de0e9a031c38119d2256407f8b3f0c6a286a01fc93d070203b4026803f140603f448e8bb7000203f448e81d10702331403142fb88e21ab440b887309121dfa031c91d0a2e0eac4ac82eb06023924031868d143d03f65c8857d094e0bec38e40ed927a03b402684a5007e0e0446b8a230dea03fc50a84d101fa0f946518af70fde33a44ac82331c2e297c0008c5312392bde5238a93066e29266768728936726cc275497794722b72162cce917ce25da076c93d009a00fc57b84a5123a0e0407f84cf13b603b450d86ff0b9e2c24521800118a61fbc5238a9317e22ec2076c567123a07441c082451cd233544ac8c5d19fe0bac0318a490001018e4ed80ff19820c84149806304620d5c16280ed173639ce049839c9cd30bd467f4e538ace355a727c6f71305391e31485c90df62e544d3867f13c1389e1f485ec914f18cc37d806f0c121a7c1fe88a70e5537ae19a8bbd84762ef240ec81d18a536f61c080049b63267c3934a499492314a0b3c1b102cd1fe63fc8dd49b131c746ed871b0ad619ec2084cd19132001259bc6fd161a3754085823b09d213ac20586ed166d31d60638246986725546d68a1895df284c6d689528947102473d43e3953a10b4215801107c6128c1294a95865205646d4801a809b0d24026898e8fa309146ea404d809a24f21d4c0ab011e33443e88306809b013473c40fb843e2bba026c04d070227dc37b8a230bae03ec3f787f7148e2a4c427858d14061c9c19a8b3f0d3e08ec50d86470dfe172427f83a90c4e18122c6c58b1cd103ee0e88c530a2e0eac00089590602385c1198693143e394407d89670b9a31d2026c91d127a01340a0411784a61812026c9f7009a03dc50184f5022e39e217dc71f0d161d1a08bc58b136227941c08aed113e227451e8a99101e213c2c684dd022e0bec1998ca3066a394401085471a5e07642d642fb952a088c119823712b20bd41d283ab037a39ca026c04d1279047e0ec82fb0755))) (q (q (ReplayFast.packedGroup 6 0x163c2c4847500120aa442388531092291c5498769105e1c9c09d84b9059e00941df875f0ede01843e1830680c30efc0128301133e0f3403042a9868e14040eb85b10086002400080a9075634942c7847505520b4c18382cf059a1c9c5388dd485a7075c05485011a4a163c23a81d707560bc43bd879f17ba16242808b57021a05440a9805502761e3c52387df152630da154c1d7075614046928475060220a45ab889f112e04343b4882f015604ec01284b8801300040eb80a917ba0eac2808d250b1e162423a80e501ba0d1c1548847148e1f7c5498727059e00243bd83010f3e266c0a88dd503fe0d52154c50103ae16c406e80e5000202a469280ab02a708a413f81d707560bac5ee858f0b1211d417883850ef61e7c0a8815284ff25146d689ac82a720142c5858f08ea09fc69787d50fb21f5c3f0878711320b4c1aa8e5704f6120c20085f90c2a2bbc3ba8d0306ee0b0c4ab40ab8b620eac692858f0b1211d41798301090e1af435f877f1336249c414881f112e0a0c32c40a98a0234942c7858908ea1fbc3f987f7148e1f7c5498793109e1c9c625818901c6039406e80a9068e00266ea82d504fe002421b845a81531c9c692858f0b1211d435284870d423a1c053c00908b5010e0eb85010152010c6d982a902a602ac0538b82875332dc09d42a9915a0d1c6d688a9060223420a9c0a900860d3c1a381d70a02054c42388531092291c5498769105e2f9c09d84b9077e0aa20a9c1d70a0231042d8818918ca054c4908dad12760bcc4b583a9113e225c3b4882f0276111425c415383ae140438982f106020f5c3bd87eb06ea054c218802b88a6114422b882d106200ac227ca4718f9054e3bf882b0a02054c24a813b16be1e5457787750ec6278459a8c328553009469287270b120b3c154875f079a1dbc63e806087af140438982f106021dfc3bd882b0fd60dd41bb8aef16be1254218845308a2115c41688310056291c13f43779a0608cc4ab41898a0216c462687ef0fe21fcc549882f0f2605f2021c1d70a020d1c153804103120bfc18282288083010c02080451b690a9e0eb8db283130c841a380e3069e075c38982a7108e214c5498a3d17ce305c0c48228854f0c8406c83470666038c1a781d70a0231042d685870b160624490893312022b9c1188e83114e2a5441b418981b20d1c07280e30e260bc4180877b0fd60dd41d387ef148e062413f40a98642075c28083ab0fde1fc43f987f7148e2a4c41787930f76213c62581c50b620a9c6c18493015204ec06c8189068e08a415ac27104d2091411e8d1710ca1be431242a78a0216c46268c4b054e05f2154cbe71b6209fa0bec50118962f9c09d84b908a60efc0be42a78a0231345f3832101b203941a3818904fe121c6d8427f98fa08a64908dad127504a6120826902520cea0c4c94516da1be44d240a1870202820a9c77f10560c1c02f84948143028448e855507f6038c46a89b113ca075c280815306d62e6c3f787f10fe61fdc54987a5105e1e4c4278185097204ec62681c50b621164036817d88263a1c400415382a61d1c4ac8a7b1cf1054e050891d0aaa0fec07188d513ca075c28086b902a6227c44b889d147a1da4417884f075604ec25c81c50b6207640128453082612543b8882705e21d9a0a9c6b9014224742aa83fb01c623544d889e503ae14040a987f10fe61fdc4178793109e12e409d8c4d038a16c405484530311054e35c8959014224742aa83fb01c623544f281d70a020eac724815310a621243b4882f027612e405283cb1a4a1c9c2c782cf060e017c0be89c907ae285431d8bd282fb23544d88e5714360df473c4153923a2f740eb855501c623544f28501189a2a5c2c681c50b6207642c38a030452113c241845708a6160c4e488310a761da43d3813502fa042c0638153160a1e7c50d83830ef508a628081d70aaa16c424081d9038a2a5c62683ab12b21a3435c88d5136227944008bf105d62d7c74a8a148313104c40040a187f602843a389b111aa287c08f895905fa075c1d581890a8e1c720c4c50103ae1fdc4278487189a1fbc54981c50b62124c6d8411f8e3a368c70840a1823e151c2388e7880d70adc157806b01420a0413f8c6b0275047e1fd81d711aa3a5c35c850115c2047c44f8897113a28f4417884f18ca0eac0ec8c41038a16b42d882eb0b0e162c2408a030312272432482b512b20d7c17780010ece209c69d849516e2036422941898b16280c4d88587045232244ac411f87f6075c74b86310312214c4248a3d18ca0eac17589c90c920ad44ac811f06be0a9c15482ef000234ec1bb87290b0e162c50188a70d160474393869f0dbe12043c083cb07ae2c6c50a43779362075c46a85011a4a2bb42c3837714061944453811c856b1924112868d0f060b2403e8ca30666063471f418997ce075c46a86b90a022b8462681c50b5a16c42c3858b090206243f887f30f9620bc3c989b11392280c324878312b22d54227848908ae115422980d901ca03745b8800106be1c9c15b82b5059e28fa5b8c321114e2134199811d04e62604069835c96ab26c45f381d711aa140440080a90156028c09d813901b2039406e810b109a00041af8727056e0ab43298b70909b0c8471c884c8f070894188868d05862604708871e831314040eb85b1090216b42c58587038a) (ReplayFast.packedGroup 6 0x26844ea8713057206f40e981c102620f5c4b6837b06be206c2a3856b0afe1fbc3f88d5d148e1f7c549882f0ca20e1c3e183530e5212e43bf853507b2207a1ebc9d5134224d417a89150572074c0e08131193218d45048d4b0df6326435c89351342275472385c907fa290c218843713f6044c1eb84df00aa20e454c8c7c886f18a409e84ab18ae3572218c57f1d190f5e089837589be0c1e5638136857326844ea83ab0fde1fcc52387930f760ae402d805518f90ae609c827104d2042c089823b048a27ec5048b4113821e2c3108e7f140d0a365a383aa8313291c19b4117926a25446d68a0b0c6a28246f982cd037a074c0e08189022e0ae41d241178df624544a88dad1416231c4ea87130e4e1a7c352877b0fd60dd41a7837b0ad615fc6ae86830b9e1c6c332870b05220a3408b4189913e1f040c4413181ca037409881271a5e0cec5448268859b18d450483ab05731fcc3dd81898f1627045e58d4a8253001c50640a1932a1652046c55501c60dfc0eb850100ee2d62004c55501c6075c280808c800f02841fd80090702075c280800701c61554046cb9b00ef0aa407a4007811a00040eb850106be0e9c3fb884f189a1fcc3c98c4b0fde2a4c3938c2d17ce1f7c5238b0d1baa0d441a982d50502001c08681510f3e1e843bd82a904ce01dc422400783ae0d7c1d387ef0fbe001c1a88a471baa07fc54983530a021fdc4278c4d0fe61e4c6258c2d01ca03740a884b70f3a04a43a78077868e249a003c1d70a020d7c1d387f7109e31343f9879318961fbc5498727185a2f9c3ef838d090e01dc00382670f61001e4cf877b000e1e7c63f40778a02075c1af83a70fee213c24382fd0fe61e4c62587f10f96039425b80430b6201dc35d82b6811b140404680d903120d1c0e28267034f14040eb82f5034d062604680d9161e075c28082fd07561fcc3c9813b026a042c0c480430926099c02e85470e3e199c61186a3068e06e6499892b060e24e20c4c0d9068e000a07ac7f7109e075c2808db3031102360eb8501068e03d404681c505ea099c0d3c3ab0fde1fcc3fb8a4715261e4c4278be7027604d402a81110312151c38e872f135a31f2046c50103ae0104587834706420ccc35c82fd07561fbc3f987f50fee2a4c3c98789109e2f9c09d8135189a042c0888003011a010c133805d0a8e249c480893312561c7c71c85150372199c6be8de30fd1000e0eb85010fe61e4c09a81110fee213c2438c4d0fde2a4c5f3880d148e01040c485470e3a1c346d883c10006249c4448cd5057103d61a381d70a0203940d38041038a0bd41d587ef0fe6291c54987930f7620340948547096a1c7439787030e1a26b4141805b1b96042c08982b51402123c20b83fd01e90a0e5f38c7c8253075c28082f507561fdc42787f30f761e4c020812900b6372c1348d830216044c11d8245056a26744c98b411351071649d89010e5e14aa094c501054e075c07282f507561fbc3f987f7148e2a4c3dd884f17ce04a46268c7d086210dc4d68d030df2232a0d3c34705fa12dc044c50103ae0eac3fb884f090e31343f9879318961fbc5498043038a16b44b585870b1602244938e8681132a4c31a8db1133a264c16689a880130e0405083fb15c200242a38283013e02241d481a6879b151c38e87cf0e5e0dde077837684cf075c13382ff05a71e4c6cb41a7869e1c4c1a3837b194207d40d681a70e3a0b4c39789568753075c280830507561fbc3f98a930f262bb460d87290b0e12dc09d813504ce01740858347125624e42af89328113151c000871d06421cbc38f80890a8e1c7c33381d70a020c1424983ab18461fbc3f987f70d461e4c42785af0b0e162c25b813b04ce01741a38939126624ac166c5150f3508a6114834f03ae0eac1758ca100820b3444f8769153204ec12f8dd4859b1ca42c382cd05a71c7c6d68c5d1b1a2802166c7270d3e1ca44a289571282395c3978955155a18bc6bd428395c20fec05080090a8e15542a88549059a0b4c053871f0df21dd2053c1d70a020a0c05381d70e260eac5fc82eb06020d1c1a7837b115224044908927125a062c5ab8111021a03bc0808e870ef620dc44f879f043e1f940a88e088507075c28083470506029e3f787f30fbe2a4c3c98be7185a1c9c1c68c4b1b621a8400380a68507075c28083ab17f20c044548921124e24b46508b57022204345738e871266042c564877b0ebe227c37e879f0ed21f940a8813b06aa0a0c3a7802100ae20dc4958325095a035c28a89ea85a7151c000871d06421cbc38f82d301131f3c4ab808915f20ccc65283778202007a169c1d70a0202941d587f30f260b4c09d43078a2a06e2169c1d70a0202941d587f30f26312c3fa87890fde2a4c52385470e3e199c2a48551068e1ca474383350b46249c13186ca814b00042aa80a506020d1c167c90112422be40778101106d0b361fd80a1096e002215ccb79066e31f4085899d132606e44d440a5868e15542a380010e3a0c84397871f06660224180890112422be415f82311b0220da044c7cf12ae0ae45178c5c8013075c280800901120aa405283a903b10aa63f987f70f26213c286813a811314040eb804301120d1c114805b05fe0eac3f987f70f76213c6c1827f0569010e182849316ca0eaa004c1d70a020104021800103ae02a41d585011a4a)) (q (ReplayFast.packedGroup 6 0x97412d869f0276039403984b70b6103961e083bf133a26a420c8e01035d01ce3a882fb0f3e01ca035c1690a02075c1c0834701ca0294000802b008229a440d826504b20bfc180827f1baa1fe46da806b0fb611d4086879703ea0f5c25b81530b6100a60b480a50002039428081d7068e0e0437b802b07422b8425980d90052151c2a88b3b03e6061c07487ef0fe6291c3c98dd504b604ea074c26714d2206c1808228814b03940b48501068e0e0437b802b041e0c8419980d904ce00a42a3871d0e5e029400187cf079a069c5d98956814b151c38e872f041e0c84199834f18ca29a415180a512ae1f3c57c83cc805314040eb80e9005204ec1df88a50f2103960b4850107021bdc015820f136a27a40358ca7140a04cc00081f501b203740728333096e1bbc00084370dfa075c2d6858703b21fbc5238a931baa2ec459f872704761c3c6138a1c83b327a44da88d903ae083c53482c503b20e14180895b0e9e28841098a57142d07d60eb850104ce10c4534826504b204ec5658dd482671bdc0b48381194e28140eb8501136a27a4015820f07422b84190833301b2099c01485470aaa247c218813318ca29a4151895a8053140413381d701d203d409d8a690f1e1e445238a93105e0bc401484b882d30e84570834711be1bdc47f83810056083c25981f511ba3a1447d8301040e000414883330dde0c94191826910d20eac40d81bd11c22cec741807d0ad605a471480970d060b22148c00111fe3a1447d863511f20c0410784b318a2174413483ab103606f44708b3b00f306342b5807918320a441634269886618d447c86fb11da239c45087ef0fe6291c549880d161a375459e8c2d0e4e1ca4085823b04ba096c479869f0d4216245a0860d05f623ac1fe84ff0835081e1d08ae1068e237c37b88ff03ea237474288fb0c6a23e4015820f09660c841998c5102022ecc470821711ee27845fe867f1d2601e46a7820683eb0e84570834711be23b447388a1070207442aa81f500020d846298bb70fde1fdc4798a470fbe2a4c1c7884f161a0e1c6ea8b3f06a230b4393810b047623e432b8b4105f6258c47541f58aaa07441d08ae1068e237c37b88ff070200ac10784b306420ccc0fa88fb06020eac3fb884f057225ac6a788eb1d2609a215cc55507422b8446f86f711fe12cc1fc42698a2a0f8a0facdad1a0607d20fec75d19c9029e2a383a90a921544053412f825e247a0fac8f7042e23820bec03707e9051e02c891c82532564134891c81d31404133826501ea29a2044c3a10c9500ae1d084b302521bdc1a383810252001c15c8ae1136a24fc0358ca7140a00ac04480e9144226dc31a89cb03fa2872074c555123e151c6538a05127e2ab45dc870f01d20bd417f895b02660004222837a81d324fc4e5805f194e281437e850103ae26d44f483ab0fe610c43dd880d04ce123c59a8271096a105c50e862107fa051c50b4089927e03a45108301011103a60eb89b511b201ac28085b10902329c50289e90d722ab45dc817d13961c3c17582f505fe0fec372895b08621a246328a1716be0e8a035c1d70a02211c4298a47152628f43b48a6907ae0bc2015c1290e061c2c38680070e8a24fc4f488d9136a0ae40eb850115c231340158001011a0fec2a3855106f601ac4ad8445013e099c17f81f501b20eac0d681a90fde13ac25680e8888b023448f895b0d7227a44da81d7086229a417586f9142e21ac11982b503160b2221bc38914e230b2218c5010fde1fcc227879307ad01ae17a82c506be1fbc3f887f3148e1f7c3e58793161a19541eb806b0e910fee046891f0d7223644da817d05ea256c37c8a17046632bc5e982b5194a00ec43642b596da1bbc52c402b8a02075c00387450d7204a438589e911b226d4570802b18ca1fbc3f98a4715261e4c1eb82f102fa151c2aa891f089e099c15a80d907f50bc617f8282805714040eb80070e8a1ae4094870b13d223644da8ae10862038c2aa80091b66099c2d8817d12b6120417582f10ece209c21b8331088a285c5af802b092911163448a590dbe0b0c1458bac886f385c0454431869e1ae44f488d9136a247c1d18547056a04ce57c813307f72be41908b99046221b40ac80af1c710b3657c8e1714b2040407783c8856b1ae44f488d9136a075c280895b05ea0eac3f787f30f261eec1eb844f04ce016c13882b501b218841668a1687af039474443a38a020a9c0be82f505fe0bc45b7417d8a020a9c0eb85b1189a0eac3f787f3148e2a4c3dd817d01ca0a0c02d8d83056905f63f987930fe220bc3f78a9303ae1404133817c859b0c841998237044621b40ac88cf1c7202bc6dd8581114611945748a1c85732b8400386f711fd09a657c8058826703bc097c10110d904a60038e58822f0d8c000400795c20fec0038129022e0e041a3812e8263165441087b2825f24d40e4813112a20dac17a83a30392038c3f98793169e1fbc52389a113aa04bc62a8ccb18f904c649a80e3039204c46d68df282631c4c1d587f30f262d3c4e0812f051a0b340898a0b1ad62ab44fd412f825e353a08bc12907020d1c003812907f62b8408b893505ea24540988d4f0a06270409783ab025a04cc0c48c990f6e18d41388a090c3e04f4503412f93821fbc3f987bb0312042c0978269047609145a08a08826324d417a8915118e) (q (ReplayFast.packedGroup 6 0x1cc42598259049a069c09f89c5075a271a126c731049909663988a7b044f3814113413f8e62381438d871d1bb619fc2b18c47027e2102051c0a3000e022c39886f904b108e61908e0516161c7438d8ddb0ac619ec00d8013003a08e408483328147001c045873104ca028c702871d0e36376c486856306d6252460c83f28147271c18089c31bc204bc003808b0e620e0459187ef0fe21fcc3fa8a470f4a1eec3c48c710602264c4dc8e050e3a1c6c48685470cce072407186cb030a028c63e4265825e001c04587310df2284c1328e050e3a1c6c6ed89170ac60dac70c868312a50996003813f1c0e245a117c96504ca1c74117871a84cb15cc34b8720825f0d2409742598e361c746ed867b0ac63862097c12f000e022c39884b31876093631c868511de28dc2518ab70bcd069e0d385de845f1a0c2b18840825f001c0458731096604bc0a182298692081a113c71b0e3a376c33f856310820dac15540a98fde2a4c39386a10fe2188c05487550cea28ca103ce9111f5050e45884a2825f0d2461d408b800e04bc37b808109ae0d2447f893f096602d44e58d9d143a128c04540818b3e22f44438a048063336c24c85270c8a109c21681430062117c6564029920224840dc82cf010200a20facbd109b902d62938cdb01690766489894f04660b346578ca51c9903961188b98810303946c08081152903d6190891901ea25520e0c7ef149e17e20c6c1c118f504be0ec86f7031a1bec003859f09660e0437c8a170c52081c3f787f3148e20cc54987bb03ea089c097800119061c9c3948b7909461a7c2c388bd166d089e2e48a21127e083c5ca8bbf07fa272c4af8db9140907d62598007031a1bdc0ec893f07021be410387f30f2632ac4e5852703e9081e50b8125144224fc18083ab037a072448f8207058a0dec4ad85650aea08cc634868113c1081e48f8a17074204bc1198331046e088c4368159031e06442368085012602441ce8946825f0c8448f8a170b9218a437d89e10bd20ccc233803b01de04bc5fe82e70de6257c34d844b096107ee5bf83a4825f247c077812e83eb1fbc5498a470e52161c3cd8b791409076637b834911fd04ce1908af9026507161a881ff049906e61678b9881d30c8448b895315f235b45cc823101d220ea0d3ce0314cd063637b8169927e288431a8a1c82a7017c137413386ee2e64118801f01d30054074411f85920b1c145831c81eb2be47098c93173208c442180e982b203946c0819100f606aa072c5650aea2a5206ec38116e501760e9805d172d02be2ba819681571c742b1868b0e3502a655087ef0fea1f7c54987891a861ca4365814f03421244242899e814f0bf44b440a59436103c30786130c2e285450f87350d0a029451b822f07ea110424b82da814b1cd431e8685146e1792046ca4302ce150c1ae40898462087c43340838b22280a03bc1cd1c3501ce0af809c8057321449e40298052089410e822b104900a64908231043e20da003c003141a000c00383471269001e0018a0d0006001c0148217140e083c1c082570dee283c73f8d030c6a282437d89e10c52172433f86911aba00ac000806b9036010e3f78041948e2a4c5de8dd480570c845218ad30a861814487835d05c61cf2014c0030dee283c4a88007041e36b4505863514121be44054007874212cc00180071721008e1118b02801305640578d8101ae02042578a94800700ac107800907421bdc1c0800300522b84511833306420d340eb88d50a0226c465180010042023421b891d00462564035835f0fde1fdc52387df109e0cdc19a8353189a07ec086839a8047047c724807d0e8e1c5c18882c88013002406c83a100561bdc1c080030052010c51181d711aa140410789b113ca24f448e805903f201044ac806b0fde1fcc0398a930f2615242a8813502760434011874b0e9e1eb440c87270d523832039c50103ae01da035c1d718ca0a8c1d54041823e1d1c34683111c920634164400981b200a40eb83810a02155400482eb00ee0eaa004c0290a02075c1c080d90aaa36cc1d08ae100561bdc0018043011a00240b584b31446235410789b113ca000449e89591c9201843468041143d018611382c905860424236808305160334048839d121d010e00183a115c2095c1a640298112000e014834702d20e0465389330dfa1bdc49f81d70056083c1d08ae100060004046890100c20ccc37883250646071441b87b100420d7c49080430a8e1c7418f870d15bd010e0eb808d0f620d7c21b892d124e22a449f85010082010c06e80a901562fe4423899b148e07ec6ea406180520d1c0b480030002023421b892d124e22a437b893f03ae0e0401583a115c212cc06c81c50f6201041af80a6800705a41c083470052329c37b893f0a02075c015820f06420ccc06c8061038a0b3c17e828d0756042c3f980030f260aa4249813b0a8e017438f81b90cce1a8c6114061925a249c45485010012155449082a71b5a24ec020c50103ae010c07a8bf90ece1db41d58d250b120104423885310922a4c3b4882f0e4e04ec03084b88083075c280804301ea2fe44b584871712227c3b4843b027500a60b4850103ae0e04015820f014a0004046802906661bbc0208ca7086e01ac3f787f30fee291c3ef8a930f2620344278b0d070e375459f8c3d0e4e0f5c626810d047a) (ReplayFast.packedGroup 6 0x2474003857714361ae425980610002306c44f8a3d144a2fa473c4061845200c40038025123a15dc50d86a301aa0e04064893d09661c7c333805705fa001444f889b147a1e241d586c30d8e06f405286110902272450a850f052e352202bc1df12b100960188a1b0702002c01280011836224c5ac4025801607240b580311436035426b8381019224f44f288d50452049425983a1004a140c6de889f113628f454c878704fe0eac5fc82eb05fa25641128b99066e04443bf8807080217d450a8be90d260182012c00b01c6072450d86a3000e24f44f288d5045212cc073830505e60bf44ac8dbd113e225c44d8769105e1e1c146813b022204343bb877f100e015c5308401004a17d425c82911429015e50d89b111aa029402b867d0bed039e00581c90702294206ac031000e0e0400580c9127a08a435c84b31406044c06a80e7123a15dc08a8001161a291c3f78a2502330a8c73c4115923a1ae4190871f15a604541998225190a08740ac894706ba0b7c6ac4115923a280c08984f700b2093c08a86370c0e0ff426f8d291071045620486070c5a30ba073c00b022613dc1c0828d0ed61e3a06ac031140600c400583811436327400240c98016095c09283a100620d32063c0d51cc502be1998e3717f502a60448b9880170e84057839900160e041148031000e000447e88d7123a079c2bb80b10fde291c3ef8a931baa1c9c11d869f01ee065c0c8814906a60d541af827b12b2079457380a9194a055415e82e9013902c635c8a2501ee065c57380a9194a0afc38f40af8016001c1148031074223f403f891c8153389412c407f8aee079c1908dbf01ee02a41ab871f19620ccc057807f04063562054c32101ee1c7c0cb8333032200d415f81571ce628a203ac1c51ba9002e005803104d1002e03a800106c200c44f289b111aa0e0418083a3074a1fbc3f887f5148e1f7c54987cb1baa2c341a883530e4e08f40d180c70cae053c05480e702de05b469787570016207c3e2848b050a1df433a825b0b4d02a6018807500020e041b08301074a1fbc54987270fbe0d4c0a7814906a2195c13d8a47161a031c6ea83a30c6a23f41d083990452001c37c8a1b02d628542e480a912b208cc34985eb058e0b0c058888481531fbc54987270d3e1ca42c381a3021608f411d87f1105e095c4f289b111ae235435c829f01520c6c32382e909b207840dd809d013e34bc5e8830f07b212e203ac03111fa01d41b580c881d7291c4d14075806223f403a80c992b200c4003822902d603ac617407587020f8c3f78a47006208a413489a30c6a286c180832115262f9c3fa87890fe61fc43e587a5000e05ec03a81bf039a046450180c901b20ccc61780df8dfe17246ca8e76819326c446a87bb0d72037c064817f030601c42a3854f0e3e199c56981150c3e1c2208cc5930232069208ac2110a661b0a064c11501910736523819f066d05ee19081cd00da037c06c8333041e169c156866704f61c7c1ae85470292060206fc18502f6151c0a4871f06ba199c5f7407593621fbc5498be7148e037c3f78a9311aa26c4187829f143623f41a287f1105e291c03a860f0c46187c4e48a15027a280c14383cb09721ca426c8336850f172457485e91a9202364678e7680eb1fcc3dd821114360c844d888d511fa1fbc5498be70fe21f2c1a7816b0966023c3e280750e5236c42c385310b2239e46a48a030b921c7c28986ff0ae62f0c08e8e77011a0a644b3833280eb10d433a8075050e0aca187c54f0aba36c20f7c1ef00660c3a1f1c3e306d605ac0038229006212cc47e89591cf203ae1908b6d17d203ac4b3856307e70a3c0b343e3870200c41d2830104d309a449e42a38c5a0a8a1e6c73719f10ea627d8d2685f711dc17d408d864202321d1c39108650c3e220830e871f0e2c3fc40ab8e6a02aa1c2cab11b110dde30a8a2a863f1bfc62742ff86c22e02178c04708e50b9e288888685bb189c59842db8ad62fa2167c56f08f90b362078d4485730c8c6f442ab9c06336a154c4691cf90a9e16e873c8547172457142978b2e16fa148c54717d1060e2ae8075030501fe14a82971c4a219c03f811c851b0724071813484ff074c18283aa83bf08940948b98815f2be446b8dc306ae251c145829310ce077c08e807d015d09a61a288fc82670dbc099891a849b33a41d283630499099e07a897084cb0dbc1264259832e01f4433413386da0d8c4ab813312e506e611981b8849b256400081291c2d02561b1809484531bdc0188a22814718d4499408b933e044419b4031868e00c4003808b01461cc438e871b1bb6158c33f8c20844f00145478b7481472ffc018c00701161cc40518527135600c45a9863f0dce2b9411387310e3a1c6c6ed85630cfe311c00e801b00260eb442140318116001c39880a30062049405a84b30452000413280070e62149c4d586f91422025450942298e62381438e871b1bb6158c190812f0d06006c0098167021211e2018c08b000e1cc40518527135600c468182288063001c05185270966093401880b4849b022c00380a3049a0004398825904cb0d84703822e84b3000439885271356099404a825884cb0d2447c4259869223ea126c7311c0a1c7438d8ddb0ac604bc34183491c5104be34c865f06420d740b3800f003203346d040a3825e001c04580a3027f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc02f89fd09fa14740f08917020a15c426a82a90702044c67e81bd032d07860e4838103bf044c67e41d18eca2de20e6c9df1abd071657b87ee83830c044448b5d14d106fe07e87650a32097c19d41bb8642297c08283a115fe2be4118811110dd06ae4868915034b017c07e41a386420e844a7891315f2297c082811110a104b619088bb1292243457c8a5f025a2ae20ccc321129e244c57c8a5f157212a4428418d899a277c07883c2830f24d44998183870204aa0bdc1d71ad233b467e416f9572246a0aac99d01fa268203ac51d00e904c628586fd19c104b62548231078d04ae2c58d68822b141427e89fa81fb0e0408983a881f300c46fa89f881cf172c6e240dd8ac2388a058c03d078502864d38603172a196c4f04089860227fc041c3810b9218a437d807f96461fbc5238a931bd501de2b78a3113ae199c37684a50d8610245e640758e76342a02cc73b156900fe1d0805900ea27dc47e80ff068a28ec01f8ae100fe287c0448a230dea285403b891d0ae2334c5318e7714bd01de4fb80ff074200fc570807f143e0224511859f0702279446a836f0162151c2b0856d023a194433c8d311392020c4ac837d1c2e286c7388001048a0e3c6ea87d50fb2291c3f087870fde0d4c2fc8077191e06640a783ff0141020e1c088d7136233a43f787f1148e2a4c52987290e4e1c5433b8335066e2cfc120810b1436205c6718082816327dc07f8a63099e39dc5c240a78532332433282e504a9022655f87350d1628c203fc3a115c203fc03f8a150112288c55f856f1a921c7a044c6351436235c07f8d211392188c18086b907422b841c087130e86022448e824d03ce15c43f78d330b8102261d086b90e261d0c180838113ca26c41b78b230fde1fc43fa8a470fbe2a4c0758a530f121ca439385870d420224338867312b2385c0008dd506a21d641a940898e2a1b2c2a384810b7901fe1d08ae1070203fc30f86f5144615bc53184cf09aa1bc41e5808912b2085c33780a70bb6247442b81e700fe28f4058408981120cca053c61f042e19bc28b8a550bb501d61a488f101f223fc05380751a0623ea03ac0a7069203f447a80f911fe0d1c46f86b9025a081c37d86291c8e17242ef804f00ea348420484a51a6a1c5c379832b13c101d603a8331065a008c56a85e90d2221f437940a7869203f447a80f911fe0e041a388df014e23ec073811517aa037447c40e79d0a23745cd8dad11c1029e1a488f7025603f447a80f911fe0d1c46f86b9040e04b455f80a711ba15f426784d5159e1bc4254871f14be119c01e8e2910d20fdc037c65b040201ba053c34901f223fc09580fd11ea04b455f834711be1ae410386fb06020e040e883ab0fde1f7c05388e115ce039c26784d10af238a45848683064a0c84195886911c600dc1b0835104f60b1a073c6f10952039c19940a78fe2215430f82170cde029c68c85da825b0d241a388df070213cc386850b0a4223cc475858b12ea074455888dc82570d2407e88f501f223fc1a388df020a01d419688dd025623ec397871d0af2159c67a8e28825707441c086b90602081c1d586fb0ba2029c47086f3094e130408ccc190e3d029e3fa87890fe61eec30f8301042e0324053826b11d61a7c11d806e822b04643f740fd869203e43ad88fe81f30d241c0834711be03e447a86f511ee03f4095812d11f618e408a86fb0b920df44708ce90fde2a4c57688f30a1612940258a7d15ed045631c88f9022a0ad4470412d91ea1c4c1c083a10d720c0459182070e8a1fbc2ef81199526142c57688f281fb0d241c0834711be041419888dd06de156c07e87ef0fe2291c5298b3f0e2a343c47c4111801215ec2b48a9481f30d241c0834711be14740888119025603e447d80b50e7618e447788eb0bbe1c4447988f90dce0ffc122861b14b223840e08ce881f31ae407c85c9040d04ae1b1836d11c6385c47041198a3a0d241a388df020a01d419888dd0b9a0dbc07c88fb0e76295c2ef88e111f20456122869c81f30e0435c83011646081c3f787d30df618a4523869f01f104461a486f511ed039e1188868819319bc10b87f10fe61fd442a87bb0f12176c13884130d9500fe28f803e80eb041c079886880c3081471d40598062002c50f80070dee02ac5114057948e1f7c5498dd506a21c9c16a865700ea1ab43da8872804b198c10585d48017032411484b3006224f4012800b05fa0182005c6b9001604941148031019224f400380d5004a039c48e8057000215dc37f838100b2227c44e8a3d15321ea451283ab161a3754151812b021604b411d8a150e3e1a0c34b811d0b2e12ac18f84f113920ff430e8bda80b31ae40058125045200c4064893d000e035401280e700ae00042f784b3071a0164030c11912b10166000838113ca235435c829f06be28943d887ef031a291c3ef87af00e9015e48e857711ae0c8402b871f053e2b4c02c81eb0356034c0c3884c80b315dc02c8c8506622e9a02cc5770e3e018419086ff066601642e8824f1486183466484e509c61a6423085be81cf00942f780d509ae001c2cf838100160324073800116b20d843f78a470fbe2a4c1c48353071a1ca40a7813100e9039e01280d50062032449e822900c230ba052c79b12ee161c3768c670e55018637f85c90c5a08b452189e30bcd00961148031004a) (ReplayFast.packedGroup 6 0x1f6c52387d70fc2203c3f7889909be0e9c1d2872707fe07240e982fd05de2474047820310e200045e086ac84070c8452f41e7810200fa0ecc10701e6219a0c4c36306da0992050c6770cda207a044c0591bfd020609283da80b30d1c02c8089141e272c46d8081007e049449f80a1031200041bf803113f2142c2528d2303d60ff420587ef03820b14510837d12b5062637e8125006227e42528202814300fc02c8089014202020c3cca1000102865078a050812272c02f850503ae028450e86fb0c521724304823b0702044c6da40a1940a36744e54089868e016401889f90a3a236c040803f127e0e0405084a50dfa23bc5108635143a17240448ab90002247c0a1c1eb028502261908088814324fc4e58409140a367450e86fb0c52172403a80a080b30d1c02c40fd870229ba04ac6870bc9016602c80fd010200fc09283a103120254000837f06c6061c37e8d23081618a42e485df0e8a0df4035804380863192035c37f126a01ac4a8418786c60e84204818703ce076204ac125012a081e25286fd0407348c20585c9148502561d08409012a079e37d86290b92177c3018b950e8a1b344f04095822a04941c08cf3025a327c08a8125070233cc04a812c822b04544e0811509f626fa0c4c05901fa020401f850b081206240008363030e076437d86290b9218245ca8cb30bd20824264833283b30d8c1bf812d18ca35a43f7858b148e2cfc4ff41898a1610240dc84f3024a0e040c48cf283731bec31485c9172a32cc25e804c83130e04285812d193e142c096838109e6049404ac9ff0146280431c809506da0dbc0d1409593fe230c0eb8c650fde1fc43fb8a53109e02540c481d8825b27044fd8d9d1411025654987270e520dbc2ad8e4b15da1c542d889ff137e194c1c187fc805b147425286fd19be2df40164089894a1bca03fc6170c3224aa02cc34701fa020401f807f00020d8c1bf851d0112016449d812d12721bec31485c900821fbc5918bdd05fa240404a892080b31474477805912661ba45bc8ab9148e24040a1c7ef16b104b61bf8005107a227c17e8a3d12422f741198d15120102261b1837f0a3a022437d86290b9201d410180410fde33a45ee8957123602561198d1481130d8c1bf851d0816050c04a8a1906022c8c3f78a47161a2de40858089180229e204ac363012a04b20a1c51d0c7223bc02c86e70dd2296455c8206825b102c4e382451b3a0e3c0a18e6680ff03f4040803f00fe0db41b7851d025a079c07a821d0371079e28e86fb0c5217240f389031572345425284091729087628e86351b3a066425288ef02dd01fe28e807f00ea18e447780590dce1ba452c8ab9040e24cc480838103922b02103c20712aa25246ce894e840f0bd40c48c01138a33ec48c811300be07245cb418987020bd42f0407f83121bec31485c903ce081c490893b05fa0e0403f42078a3a1bec31485c903ce080c4ab838105ea0e943f78a4715261ca439385870d3e180c3028d05081208ec2528d1b0675080e180808283cf0c841198e170bd2130c3794189831224ec49c86a307021c9c44f8a3d16460e9c17e81c9037306e449041898a3a06244e38a19048a0e046788a01094a05bc0c6c8a303922af20c4c3210602062431a89c512aa017c31182331c2e2c8c08380f30fe6210c3dd828f0b9a2bea0c4c3010ce618d44e289dd1352188c1c08b230fde1fcc3fa8a470f761e245a586cb092231f20a1c58719bd03f61a38143010200fc07e800106fe0d8c01889ef1262075c1d387ef148e2a4c57689ed0dfa06246ea8727167e27d411d869f13e618e453b40fd870200c44de89ef1262079431c80fd06da0dbc4a68911195e063207ec05f01fa27b428281d7064226644e68c6519fa1fbc3f987f70216291c3c98d4d01b2385c4a681e7122239d41998223046e220a0f3c2f50a0a075c02f8ccb039e31f20a1c081007e080c0008363068e00c44de8931031227d439d88ef0286079a101c3470406081601889308407079439d88ef028600c44de81e793da36744f941e5806227d40c4836d06de25344888af9031b317c70b418986020eb404189f282f7063426740f987962fb2040c17b03ce00fc09280f903ca05ec098840b07fa0e0428584a51396236c50b86210102283c0e08a2104021fcc4258a6905d60bd44ad81890a8e34d45f689df06620aa41fb868f0591062628281d700be0e042d685871252042c09c81890f1d0806282805f0f2620346a68ac3083102064e58621007e017c1c0850b094a135c46d80811572288448f830103920eac3f787f301921eec4ad8bbf04de083c11d81eb00020c845cc810701e621b42e88ba883d72a4c5238a49161907960bd81e503cf0d1c49f41e582f6272c01f8a0501f2017c0f280fd141d07964e58a051b3a2874089838100be13f428e807514420c040e281bd0392247c0828571032e078615484d4838b0b4c09c405d8c420e9402e87ef0fe6291c3dd8c7118f905ee37a81e501f20784252850b1386233401f812500be0e0409883fd0816071450385050382284c0bd836306da0dbc0008953122e274c0828cc6838b00fc252850b119a2ae4155891714260dbc0e28a8083c303e40f081e5868e24da0f0c9fd138600fc02f81e106c60db41b7800101d207920f0c9c3007e017c4fe81e103cb03f450341e19386)) (q (ReplayFast.packedGroup 6 0x256417e80c9037a072448e8105040606440ac8c8481db0c8446b822504361a0c34b8333023a041c07984468193009c5018a4d007d023e17a821716c1020601f8027010101ae0138e7880bb1ff41ea8414804f0d1c01340438cbe0d72013c02700ba016402180311262142c25288ab070200fc0928af5019224040a180008087009c37e805d00b2023c285803f0702049457a875b01920004691840b0c521724572806b12ca010a064c75b040d023e02e80591a0600fc02c802700ba023c1c080ed006227d44f783010c4612340e081d708f60ff43518a6713e5023e39888ef034e04fc030c9f30c6a27d202ec05d007e01641c08027011e22ac37e8125006224c42858061000203245ea840b19c103262858af512020d8449589350a0a075c37e893b059a12345ac8a750fe61fdc2c3880d109e29945ad83fd0a8e03e420a4061894a142c37e8321025e0184521408f8a221cc4096820480bb032402c805d004e00fc09281150a162f540474115819201741c08059007e045412741559b5a253208ac72f0e3619ec38e8dad0062017c4f889ef070a253472e81d706d60932064c059004e341c307805d0a222f54397803f024a04b40188dad137a08e44f9894d00be000417a8b6280bb00fc013838100b201740aa80011bc21bf408a850b094a2bd402580c91382243462981eb0fdd03262858af51626129437e805f0192282c48d850506c2314c67e87f30216273c10040c98a162bd409280c903820ff469140c98602017c58983ab0fe61eec1378045140e268448a83610191055637e81250642045428584a51486012c097806180c208d2097c50b0dfa129402583210666348c71d8063081504566f080ed0452017c005830113e222fc4cc89ef14d2075c282848d07a61fd45b0897508f60f3c2ec87890b1e162458b899e80bb009c1c08059007e017400085110e620454096c4a5199e15bc55584cc822b00c46f080ed13e227d445f899901920d840d240c987460c0402f8b230fde1fcc3fa80c9148e1f7c3dd8789161a0d441a98c7118da19a463a40ed937a002c4e3405d8e6238143ad871d1bb61c6c018856308221a0c09740278702016401f805d004d02f63978bd518c2131438c405d80ba24ac49984fd017a29bc49a40bd80621d6c498405d9a0601740f08d0300ba1024723812d1402367450c405d8e621d6c09f871d1bb61c6c2b1867f0821009e1c08059007e03b4000821d004e24ac4df80bd138e017465089c080bb1cbc2b7805d0ea62b4205ec30100ba27045548b3c80bb381c17f890c804f087402e8115004e1cbc05e8933126a075c2c58b3d1a4a227c2a38a3d0ea624841af83a6817b02f43978ab0817b017c08a8b13017a077c0d540bd92260d846d680bc804f017408a8027126624ec49a858b167a075c0fe402780ba045410e805f1bc2009c09d820f02aa2d8413881d70f6e1dac4fd4155860237cc6508a00827704142be83330de21c7403bc70d099d009e02f8b1303ce2d841d581c50fde1fcc3fb8a930f261eec4278be7027609bc013815500ee30a408984910ef227ec48981770b61079e1808df31402390448d40bd93fa09344a740779276280448d805f09fa044c0e48b9f1619017610e8e0701da01dc02f805d00ea079c0e48bdd017a1fbc4518cfa83cf244c6ce8918817b1cc405e83a716b208ba05ec56f0a3a1cc43f787f315261e4c394813b0b0e03642de8b33157e125c1fb8a310cf6004a03bc93312022f740898c130fdd01766f0851d0e62017427e8913140218d41b08cfb180201da02ec05f00ba28040f3891a80bb378402f87310602312405e81c91226245c484822f0226017205ec56f0a3a1cc41d587ef0fe62a4c3c987290276161c06c85c10b7a2ccc22e80bd09410876127821d04a9096601889ee84ab00c44f68ca113dd093e01889bc849b0bd45d089ae845300c44fa421d806224c44f6805f09fa381c48881e78392077e1b081de834b381c488407780be0c041d287f30fea1eec3c4826f047601da076c0ed09661d6c08a81a50d721cbc1c28ddb0e361c74589867b0ace006c0098c21003a35e42d2882300be044c17a81c4834b03b43ad81a5125607864df89c713820c0428c41a581da1d6c08a81a51562376c38d871d0ace04bc3418c5d03ce0b3a0d2c0ed0eb604540d289351be627ec02f8113038a06f4589857d020a065c38681e0834b079c49d81a51401079e16681e714de24ca0f3c1d700be0c043918b6101b2083c5cc412d822a3764096863503ae39844ba40ed824a00c449889ed137a367427e811300be27cc076852d13de2f540eb858b12ea27d2076c931024a1cc47038239122227d40e483010389023e2058d2281131294025857d199a05ec38f8bed009a174c0764059811201644e4808f09ae079c11489f70a7e0e04511818911ae23544d8822d03a61fbc3f98a471526203439487270b0e1a7c19b8af7066a042c279850704760b545068a8d1436102c35380050be617c427887fd143e1054373863d1b09074e01f8c65074e28340e481d284131a1c2f641e780b2079a0e9c91d0a0e2ae2047c059070200fc5118089031227245018113150e28340f3822d1cb227dc04789590ed61fbc1d381bd039224742b8810514be3234651408f93ee00fc4f283810312044c11684fd11aa29cc5bc85930faa) (ReplayFast.packedGroup 6 0x176039805d030627fa02ecb190145015e6b580378c6a2822018c02d000600a401b804f0a2a1bf401f82050e2600c404089ef15e618cc1c0830114d21fbc5238a930149013e3978aac806f00fc0148205005a096401889ed0702146418082f502aa08a2016c0290eb600a400185270e6226ac018803f024a02d40308204805300fc01b893f000600a409283a1005a0e0401889f91a460ff42038059143a330c50b402d806e000c014803f024a0b9c01889f9005a05a201bc037000600a401f81250742013c691805900ae0d8c1b6836f0002000c252851500ba04146cc8ddd1a6a15a437a895315f22a5441d405d8dea245a02cc407094a145430083e50b561d1408380f306622abc1e24057800600a428a8037007e013c25286fd1bce014e0eb8381074e35a43f78587148e2c02027c04f06c60004190836f06da00c44a6891115f2317c5b68df8809f00fc00180290a2a00dc018893100b227ba01bc0030052145401f8125004e00dc1b1836d06de04cc000804f094a2ae44808635005a03d2027c03f024a000c01380370266002c1b18001126207946fc4037800600a401f8125006e013c016c633080e00b2027c03f024a000c0138029006e014c28a804e80a7145437e84a5009618fc30089bb1b5e16cc5fb83311b8d013e6f784a5010628640b783810319007e00f821f12ad00de018803f024a000c0138029126227d41d689f312be37e2014c003007e04941d080370a4200a402e86330f7a1d14027805300ae283c54d8a04809f2cac0358331009d017600180370a4200a401f8125081a017402b80b900a50176507893f140a287427d82450702044c3b2833a80af00fc092836306da0dbc00081a30702044c02b84fb03a1015e0dd891480a700fc0298057141d00a600180370a42022c37d863300522cac2e48331172a013e0278d208053000c01b852100ba03a449f836306da0dbc014800081d30174001808b0c661bec01f8125004e00dc29080e911b62814510830107022dfc1d581bd0392247c68a8571020a2ae40c880d51716129c5ca841f185616fa074c36306da0dbc00086f501d1035637685d1039901766f2803f024a000c01380d5140a2884180805c81ab00fc0928003004e37c4180803f07021bd45918b7f13f9022e01f81250006009c01b8521081a035404580b98c7e01261f2842b084e012405c8daf020e019206ac169007e0d8c1b6836f0002099c0cc8381022604cc29c80299156248448080290ae20ae4253817a811705a46f78df101070eb46fb4037807e049401b803113da24c41c081130106353c0df8258810700c4498803f000604940138229060218d44f98df90106079408b408180620182039c183140101ae1f28e5f0856126c36a806510fe34fa02ec38103f501661c08c651ad21fbc2c3879b114627ca02bc1831409014e01f8de70dea0e0409589fc806f00c44fc4027868e02d2001c027139223544d88059007e0e8401b8a0d03ae1414040805d0702000c50a80d5045a014c000836117ba1fbc3fb8a470fbe2a4c4278dd506a20d4c394872705a205242c386570ffa2e342d88d490a8e1c7a029c3211ca20ccc4ed84cb1989000e013808100ba12cc12b8037141a01644e489e511aa26c4389803f074201cc000800312b201ac1c0850503ae0d845ee87ef0fe61fdc52387df152620344278b0d1baa0d4439487270a9a04340ff82d10cae015c1ea87fd048e156430e808b00a61072001c0730002009c040805d0702000c2528257006e28344e489e511aa26c401f835f03a61fbc3f987f5152620343c4872909d2162402b407380ba020401b80590006009c389803f024a0e84076816b00e625641128e49173207bc4ed40ed896624742d4810509b62132039c29f004e020402e832100b20e0401f89c9006e283428281d70006235c46a89b1024a0e840b58b9b03e61fcc3fa87f70f261e2442784e9143e03b42a3857913b616b42d886510b0e12043fe82cb01f20ccc1158c8504ee09cc13a808713020304039835c81f3129406c84c71a3604d2076c32100b2009c040838104ae00fc4e48037141a14140eb871d0e3e1b4c34586d7119e00ac19980d904f10356259871301d901ae2d48e4880bb009c01b800713ed015e54987270e52291c28280571baa2c3430983830be61a9c124810d00b900de02c800309ae009c46b803f024a02ac50f800b13ee14fc2b78507099a00dc5f98d570b2e2e340698928806f009c02c80ab143e002c4fb800309ae14fc283856f099a333c233871e800701ac0008037004e280c02c87130742035450680031c8203b62d48e5081ab016401b80270156287c06a89f70ade03b45f4895881db009c02c80ab143e01ac000837f140600fc1af82fd03f501ae01b8027139200fc50184fd00b21c4c1d0806b141a000c0eb858b13ee39442a389db0b5216b44298a3d07020eac5cd82eb12b208cc3f640c9800a286a035c02700b200dc01f80ab143e03544fb856f17d21c7c4ac8d4905fa233c73b8203123a07240644037804e272401f8a0309fa00dc50680fd007d00de02c802701560164035856f01da00041bf8081004e280c01f8b79148e1fbc5ac8a25123a089449781051a2a297c2dd8ca3112a00dc0cb40ed80b202040138a15139200fc50180ab143e03544fb856f0e3e0e041138a1b01da))) (q (q (ReplayFast.packedGroup 6 0x6066fd875b132102d649288e50e7602d4685897d02fb36744c5417b9bf626420bbc67306e21c520b7c6ff094a1bcc19181cc82d3162c2704155820a065a0a1c7e515320cd41a8823b1cc9050624686c10d460a94364413f81c632ea09dc8e5130e22d437d84a51a46142c52183fd080e00044be838b025d04ce14c8356825f07ac4048888825b08dc42e84a9192904ae292850b11ca04866ce8984823f1484039887b16a1045e3cc8906822b1c7438d8ddb0ace19fc05641118dea264207ec5cb053a0a6c16f835881f3142c20440f58f3225f2076c6fb03ee262a074c43f08961a6206ecc430e35032627d858b10722f8205cc69f0e4902560788094815703cc5cc40a99312250c10b8924814b08dc11183c681472cac11182370789027e2bd89e680af0c841198e1700ae080c0798e3b14d60fca02bc32100ae385a04ac3290221023e06981210352063a045c6971c29020e1908b990de60d741058e3a8103355c04a406f96f63392035ccf51a590186235869a80a722dc2f5404f90121062025ce2b12b100fe0808e30806f040411b83328063161c5f2402b88d205f2014c7730bcd001e1f082088007000c00f8029000e00ac50a83e5006e001c001801f005628541f28381007e12cc01487130062159c4ed856f0afa16a46a485cb198a363c589836b160e083c49e83a70c7618ac3f98a1f14361eec67f4031800e000c00f802b142a00a44dd8a03009600c4506404b8702327c01f40318a36289c38f84a71a9100ae00f8029000e12cc389803f024a0e8401589db0ade16a401889590d061c6c3a3804b06c20004149834d0622387a025c01f007e0e040148007005615bc50683a113b600c44ac86830e361d1c0928c650fde1f7c341834d0622089416187ed04f60d440004031800e000c00f803f070200a4015856f141a327c5018509096614fc2be8b130e2616a42a3836b17361fbc3f887f3148e1e943dd804b143600c449e804f030a060406c814909a20f9c6518333190a28e406b404f803e000c00384b3007e0e04014856f141a327c50185090e2616a45cd87ef148e012c50d89e5136201b40388335066e092c1248b668063085c70e402b8052001c00f8003007e0e040188a0d193e280c284871f0e3a0e843a386d70da61a2c7248959096614fc26780d903ae2bd4079891d06d62e6c3f78a470096286c3e3893d00561fc43d287ef15261ca413c85870b422e340a4817e806300a40038003003e1c7c28d803f024a0e840278053123a0dac1b0895900021a0c34b8321023a00c41a688c50022087c147874d073a024c1848aba80a7345455c834d09523212027c029000e000c00f80ab143e1c7c28d8381007e12cc02789590d061a5c08e84a7157224740e483a70fde291c549876b00960322027c029000e000c00f80ab143e146c1c0803f09660bf459187ef0fea291c3c48a8514361dac025ca030a7e25da01bc9590d2608cc66289db0e3d00d627d8a828017256438e8da313b5001e00f89f7000e00a400f89f7001602ac50f4029803e000c01f8a23005212cc01b8a0d006a06241f28381030631946b48a030a7e1fbc3f885870a1226ec5238a530f36151c50d80530e2a1b9c3338b3f1b2224f201bc029003e000c28d803507ca013c01b895904662c8201bc01f000600a401a804b143e288c0c4851b05fa2c8c3f887f514a61e2401b405d81e639da025c04f0a36126431d8e5f160e012c33c80dc809f146c37685cb01ba289a025c9bb144e10342548e77165500de33987150a8e289c37684a91cee2cac56a8aa3143500d600f8dfe8063235c0e686e9095238ec054402d804639dc71388668053050400fc347000600fc0928029005a00c4290801f0dfa013c2528d2307fa101c01a8935127224ec1c080370b5612940258af51202207400083211486015e2e68e3a806f24ec49c89370bea216c66840358006007c01f8125005a00c469184070a421bf4252804b005200d430089bb0b560cc438b80f318f100d601f802d005200c40018521003e2bd4589804f024a348c203803507fa129437e838100ae0c0401b8a6900021fbc5238a930e52161c4d940579426330c50c40379bc60e841808a690fde1fcc3fa87f7148e2a4c66b87bb0f1226a45088c710506027c02d8537162e023c5b080690cce2554107811e806b00dc505401f800600c4290802d005200fc02b801f17aa0e0401a8c9f1402017459583311bbd01761808519060229a43fa87890fe61eec3f78a93148e1fdc4fe899d0602075c1d0861f18e20a0c04f805b0a6e2c5c0478b6100d2199c4a7820f058e0b2416b831c806b00fc00180310a4200b402b801f070200a45ea89fb119237cc5bf83ab037a2c4c2be8105027603542678197157e1354254803507be1c7c437806f1ab9015e49a8a9b1265007e018802900ba007c35c872f0e3a1c6c2b3867b08fe0dac2d2401f807e000c0188521005a00a438980610afa041409d84cf09aa12a41f38ab100ae075c1c0806b143239a400f4061807e00b45898061070201ac5008a1909f6044c3b28a8a80d70c0431a8a6916fe27fa030c9fb070237cc214405d807e00c401680290e2601ac0308ab100ae075c02e40738a4202e2035c03f006200a4397871b0e3a376c33d8567059e060c6bc4061962601761c083a70fde2a4c02e8b7f13f5) (ReplayFast.packedGroup 6 0x1d40138059130a14142cf805f04ae049420788b312f20ff469189830012262c2028e7b100626240548219042600fc3a58d1712ba043460a40098c46091464d895d0012250c62d8141012b303405a4075804e01644c2848d0b3e188c12b8125081e01d44a18c5b0f161efc3dd87a910f222244b786cb07fa1a8c3378d23028a262a03ac02700b22614282848d00be188c12b840f116a22cc4bf829f007e257464d898b00ca260c5f58075111210741fe83d1028901d61d1838b1012204c52387df15261f0458683891baa1c9c394878b021a08f435085890606116a032c38b0b3e04942078d230a1612941fe812e807f1bf4013859f024a103c19080091306348c28584a508161c442fe86f280130c842cf812517d6241c57c803f10ba03bc0ac80091b523a2c72140598a0a167c02f8623024a22cc4bf8979022603246508c9f0ed21f044ae8393072204dc6e5813906421ddc06c81cb120e0ccc107878b04da316c11e80951a2e260a013c98d00ca0d1c492834911ca02dc4be805f004e02e44c18117130a102427e8d9d0226262c37d862f00ea261c2c58ca112ba016403a89870692239404a8907039604e46d687930262264202cc925131a36744c58b271942257419088b500b2241c1018b95148a1bb42e880b1193e134c1bc809e80b3162c08984fd00be072c56d8138804f0d1c492834911ca02dc4be898d0c72009c04c898b00b203d44c14059924a14742858987081202f40dc80591321047e3418e8e816f26340278645004e026428a85210a4e262c4c28983130e1bec6ad88390ed204fc721898d016e2c9c3578425165103d660e809913162634259840f009e39147214099804e02644be812b130602e64c686f90dee26246818990816f02dc48340998132013c122834911ca009c29085270a2a260c4c389850172241c05b8e428173044c09f878f148e0ce205bce8b0e3902d630d81528133013c4c68cf513220d2447280270132142c72740af979e307204cc9851b3a25f42908e4e804f0d24027898d11ca009c4be8d0b0241009e4c6802711ca013c4c68987068e342c5568925131626142c58245022602644c18d1f17c902660278065013226240888abf18c61c6a032c04f131a03d4057897d0c8a02d41a48027068e342c55688e5130e261420680b900ca02dc049849b1aa502e606c898d085602e408284cb120e1c740e58cbb13221e4c2ad884b006902e64c180b9153902d6057897d0a42260c4c6804f016a262405cc6f719f2264205ac0af12fa148409640af816a013c4c680b9131218e40578ae111ca047c2ef81218e22262c37e89851b3a048208fc989023e2632057c0b515c204844c680b5017226244728987130613fc31c840f01ea013c198832d015e2ff46d58d0301de0344065840b0e222644483852d162a13c43c985870263212c52d40b9816a261c20780d906922394098898508121be44c18105120e32ec3c78a93024203d4079885d0692239405a8987131a36744c586fb0c5e1744301858b017104c61a485d7081e013c4c6812d022f04c42858d0b081502d61a480b51306045c60e40b5822e263428e82ab081e04c405a8984822f26344778985022e260c28e8349016b0d1c05a4117868e12cc4c688ef130a0aac20789250692239473d817c81eb00ec01c80f51322045c083812d8df2260a08bc98d13122bf431c85ec81eb1bdc0838982809f359c0278e4e810703341ac404f9aca263457088e501ea32446b3808312ba32841c589851a460d1c1fe8925009e04b419880f310ba045c6fd412d87fa129428580991aee26242038cc31315013e252850b071622d4083809909a226241e583e712fa07ac282805f0c42013a041c72f0642020c09681071c61020e57080950642006414787030e1a059c10f88e5116a129c041874d1622034c1bc84eb193e2612096cae1012a0c8445a885d01e612a43868d5f09a22b1423280ad02ca182c5e38a4b051606d41ce409586420ae401f809510b9045e2e68a5681eb359c4a180f506e2241c72781851bf502be5e7885d0662173405740f59ace37ec6b2898d15c223946488d670c7204b40c2890703020364198810701e6045c42e8891068e17343b4892515aa03d20c2c10503031c3404c412d9c9e359a08bc105020e03cc483885d0ab6366c011405995c223944ae8ca1130a0e2c45a86f50a16348c252898900b202644be8af701b204143c7811682430d1c492411f8662041c07984c9155e217204cc347124a047c04c87030e1626446b38121099e1c5c68080230b9604b42f3411f868e24940c0834911ca047c2ef897d0816262c6ce81839a46261204cc703013104860c089870692239445a86ed094e12942548985014a13ec3858cbf0bd2179c4be83cb1aae199c340805f091a188c62d878c81331c4c0c088b50e8a1ae431c8347124a060c09084d1197a02642f4412183020d2447283f107ca355c4be84a702421724535832506463582090c98b0b5604820c1c6390b96039c111812c83030d2447288b5068e24940c081830e061c2c0c286ed094e12942548985014a32fc2f485e712fa10246ab865b1b3a2e8a0c2c4cf09a215841f88e21064a0c8c42e418383020d1c492834911ca047c2ef897d1316102c6ce89850dfa23bc69a84a5164a302c2b684d1193602b41f889611215)) (q (ReplayFast.packedGroup 6 0x7c404e42f7868627da176c0031305062e122805f027602d4604821505da0bdc0c543c38b16044c3ee43ad81260d9219ac3010dc10b66122813b15120cd2165c2ab0596102207bc31b05b203da1d5c54106c10ea617f837d85aa07c40f1837c874f039c6db43a5894e0c44513417f829a036c0bf40c58f160314444439d8a7614f42f4822304960c9406b4145837605121a6c1f1062e0ef200fc34d003e24920adc0810036056c2b48dd687330c8409640d58ffe0b6a05cc0d501710a76001898e851b0a7414640f5853a03d2044c29d0111028614e80a0871b0a745194389853a34ba121c29d04850e1e14e8c58870b0a745644383853a10e21bfc29d0efd0dee14e8c2885b70a7440c4289853a1d7a13ac29d0bb9062e14e8b66823f0af41bf40f7800602b205dca931add025e17d827480f30e0c001838501de040442e821f01ee12cc03c818b01de040442e821f0176025c08f8e4280f3390c57c80790e260dea0c5cc1d05b6390a04bc18b0592025c16340ed81da009a05dc6b9013d025e04b80bb05110e160018347131d0a26144809c8707000c4a140ff834a0ad405183e503aa089c2158427045a08dc07f8da6870306940c18b0686ff0b64390429d853a0d0c4f2434585a21c720d6c345066e06b40f8837d813a08ac0df86e28277186c09d4081887e02021b7c59f0a5d0db62cf858486d7167c2c143658b3e127a1b0c59f0b3509d62df827486bf170c13a43558b8209d21a2c5bd04e90cde2e3827483e307c413a41e383c609d218fc59704e90c762b282748637158c13a43118ac209d2187c50704e90c2e2878274861316d413a43058b7209d2180c49d04e90bfe24c827485fb16dc13a42fb8b3209d2179c5b304e90bbe24b827485cf15b413a42dd8aea09d216cc57304e90b5e2b8827485ab1d0413a42d38a3e09d2168c56f04e90b3e39a8274859b1cfc13a42cb8a2209d2162c51d04e907b60f68274857f1cc413a42bd8e7209d215ac51b04e90ace33f8b0683cb1a440f242ad835207040c642a389f60a8a155c52704e90a8e08984e0853b000c4bf40f983de03e4388429b8906155c2d842978dfa32844c241438716050a020c38b0081039608380e4852306a40e08cdc84eb09d4506428d990209bc02d875e850f18ec56a428385b2347213fc5cd049909e630c867305f2344213bc4a9014a12f213ac003180d028e05180f3044d09ce0cd835884e32d343c2888882cf00641478af902cd09b625281a90de5014e1a18a1e801b003402940a5801a029205cc00d0171013e006804e816300340584057801a015a06ac00d01a9073600681cc844f00341134269801a31e2133c00d1b5d09960068e3a84bf00346af41e9801a07a212dc00d18890966006888e84ab00344744251801a0c2a127c00d0785093600683c8849700342234249801a1122123c00d078d08e6006860a846b003421e422f801a24a2115c00d1029066e0068ab2813b003404e408986ca02220b7c183036a17a200bc58f033616b200ac4e709d900360068017002a000c42e834311ad00962f78024817305bc05c40a3814602e2020c0410171035606a80b881bf037c05c40a78bde029a114c9ab0171089e69080b880c7018c05c42259c8a02e210ec4bb0171086e5ca80b884332f2c05c42139cf602e209ec13d0171082658480b8840f0b7405c420586fa02e2100cbe3017107fe4d380b883fb2ba405c41fb9a6e02e20fbcd3d017107ce5b480b883df1ef405c41eb98c202e20f3ccb30171079660280b883c3276405c41df93c202e20ebc95f0171075659580b883a72d0c05c41d195ba02e20e4c5df0171071612880b88383101c05c41bf8d6202e20ddc6af017106e62e880b8836b18a405c41ab8bfe02e20d4c6ff0171069e37d80b8834b18ac05c41a38c0e02e20ccc6050171063630480b88313180c05c41858bde1ad20c1c5c9017106062f7840c82fb17bc35b41738bde102a0b2c6270171054e2f7864c829717bc38041458cf21b6a0a0c173027104fe23184a08277017c5ec41318466172c71a412f83aa16c2096c3b306b10486399871c8173048405c412b864a29fa090c3431435045e3398c10822b0be45a540eb872203aa07ac6ad10e616242c782fb102e155c2d881d50efd03260898ad8817b15545bb4053894e130c02940b98006262a05bc8b718ed014e37684a900a60f1a04fc027131d02662a08a2c81130d4c1a8814b029a30d203ac11f12850196226801d0026006c1e183c70999016635189230d85002600487310229002602c86410c7e002202cc059068e1d6c004405980b21bb42e58d011ba501661f28b0715aa19fc1988d0109a9002602c80270d7224947238009081101664be8ae1130e009c4c5840b120a060a027c38b03d500264c3897d15c2239428280270a16129435c86fd116a017c0328d2312ba0ff45a28813101a1da4425804f00b2241c0448745001101663cc81cb01b234245a6404f95c2009c2e4813a807f1a5434080ac804f013c0134009804e1234311825700ea083c0048889101a21e401f894318b602a40a086cb1a1e262a01fc50500be009c004888910261da40e1880d1096202454987df148e01644c288b5116625fc4bc829f007e25741c58065161a0e1c6ea87270e52260c086823d0d4216245f5845b03aa0f5c2438a328013) (ReplayFast.packedGroup 6 0xb341a588f702ae07220cfc003080a00f20adc03d0d72056c0c3c003004d056e1a1803c82af095c16582ab058a084c475862111ed05562c584f5115d05460898b7909ee307a0a3c867084e2ea206bc0030682263a061c38b06ce2c34705835281430364082843113ed00f601e8a151bfa00f450a861f143e000c4c780698e6e01ac73c403d8c1e09140c180d7087e112c0c38713007a287c31189c900d20a7c34d8b071cb501a6200823303aa011637b82f6807b061c06b82450306183c11d8257007a011421480010006263c307829f00d2396c01cc183074a0c4425380a107e217a401c84d281430c4416a843f04aa09b420481570346021c0df86d10d9e078c19b835f05a60bec03383d480d30a7c034406d85aa0df4372835f05f608aa034c08d07b5011601e818701ae09140228a47161a000c0a3898e808b0e2c01e86b9030e035c298843f048a060c2eb8003131e26c4130825d0c1e01143c787c914b210041b38147161a1f543eb87e111320d441a982810292028403482b70cce19dc01183db05b639dc40884af0c4a103c0148311039901a61c58003131e26c4036806903da2472050c187071609140c1860f14b210041b3835302920d44140803d0d72035c298843f0006263c130825d047a090402280a1056e01a4182837c814313cc0c185d71362183c33380a10cee0f6c3d082db102e39dc408872d018618940d081510eae103c1bf8029038e0b4c47e4069871626c4034806d123a0c740c941478216051c50181a909560c7c275830f1cb5051e0898434807b1ae40c380d70a62112c21f82450306175c001898f1362098c130825d0c1e090411d804514b210040f2800106ce067c48e803d028e1f2444582af056e1c5413d80690a8e154c4fb815507620edc17481e8828f2a4c0208d6f0352280a01ec91d0306183c52c84010d72175c4d886670cda19dc01181fd07b60b6c0a3803d1cee20440ad8c730c49067e1c5855b04320284336867705b6205c4088727113e227454c87e50c4a073c5868d43033e0dfa10cc36707161c5444588910fbe1f3403682b683cb100419088cf1cee0f6c1a083330cce23f406c86f713ee04140ea891d13921e641b8855b1b0e1e420c3c003131e288c1e685d71446035c001898f04c6091411d8a1f0c46191c4e481e513ee089c1f484330b1639b410c83411946061c47e833302262f9406c83068867288c001836b131d089e12280d70476175c50f86230c8e288c001898f044e0dae15e831b86361c72113ca230c1e060c2f286930bd2061e001898f068239dc47e88cf030d079650f86231392288c22581830c1e129c4ed8ad507ca017426940d78c1e091411d81e503ee287c06b8623144627246a4838083ef060c7168b0703ed035e21981e50bae091411d8a1f0c46191c4e483811c560f940c1860f15aa1c4c2598003131e088c11b8e77048e0764651822709a6234c294836d11fa328406b41e593ee1bdc001898f144607941e68a1e83cb288c6a4860f048a175c2198003131e08ec3118647139207941a0802d0e3e23f41b58c9f19420de44a38000886710cc4fb84370006263c37b8a23057a1c6a21bcd491cb1035e06b8000886b0d0447e44338c1e091411d8433143e03fc71681f783fa355c0fb81bb035210240d144338c4603fc4e443c5846e328a110c2210801007631189ca80270074009801b078910c627b83748853296420044278372093211ac6fd04691096089834304690d9630f8364883709bc606896e858f085c31082f9091a106a11cc58b0d462f9453688991969045e339811710ee1c52032cb9901ca02ac2638065051e08e41b6846b08da0b1a202c34911c90f761c58350877f069c0da840487130e4c19cc38906710dde18a840086cb35cc1bb42798d461864122867305f209e43618391072621d44408a470f82383c14640d5877e03541ee40bf817e0d9220fc50511f9106e3378c0f0f150f9e2c5838e875312443654133864e04ca13acccb04e90a462528291157e06da168c3e7020e13420eec73705a20ea40ee41b7835206da1d5c4a5061e133a1d2c2b5074906ce0d983aa882f134c4698443066501362e6804c882b060c2f485eb02ca1a6a117c0d3045d104e052833285d306fc17441b7894a14240db440d857a0d121f0c3e109a9102e17f82b501fe060472f41b7838207440db8a64880310044ac44078c3213ba202c18306c306240ff821b0cb6077a0dbc1b706c108fe11f8aea8803000c618408981f2086a038c2ab045101b6038806d01110ffe19f893c87f71a7c0cc43f98602030211ac00313090196124824b046a0db4032408997ea02221f1c6e707c50fce16a8a1e87c738dc6d542478952091a1f0c4a907ce091a0eec2b505fe0cda04cc0990321055e16b81ed03ba08ac0ab83e083bb0b5416b81ed03ba0ef40cd830106be16740ae83e1820a06421efc37d06bd058e0b1835a819f148c5134083819e020a1edc1830bcd0f66079810704690f5e65b8ce486530c946ca41c781c2071a0afc32904e6057c04e43d5818202721e9c1b5030606620bcc6f1064a0052091c64315a9035e0ac894702f20d7406b83970cc2080409143d185960aac10943cf83360d5a0eec1dd072e0ef20a6c14d029e0e321e4c18303c2252c2f543c7835207045dd42f780060bdc4c141e383c6)))) (q (q (q (ReplayFast.packedGroup 6 0x12942848da4816f0f941d280b6839330fc001892480e30afc03841b387061f120d8c2d7021d061e17c8673176905ee0f6810f821e24720a8c23b07f504661478327079e098c160408f894e023a087c003184903de5eb887481bb1a8c30c885881a701dc03540d1875a1b7a05bc221016d032e08383890dde0ce205ec32501e60ce2055c10f01b604d203cc241058101de35c8343030d00460f4828b0bd500161a18003000a26440088044800b000c008800505ee090c60e400580220d241a1870d0e161c0c1a3807701b2001400182ed124a101401380790a022744483855503962fac01a897d130a00bc42e80cb01a207442768baf0d46186412283fd10be17ea017c501007600bc215842f07fa0704240840719b202f204cc97d0e66272a03bc343000600444c1807703d2026203bc011130601dc04cc6f902b501de008898306661bbc37b899104861c2c18340758c7e2d22032c895007e134a012cb4d196e351a008c06500ea1c743868011065a33aa008c06500ea1c74381870d00220734132803e8023000c1a1806500ea1c7403b830502b61c0c1a48347003e009c008821f0232129c535871f0372082c33386a319360d9400082eb004a0d5c16981b11ce501d61a180650006159c68080750e361c0c04c82db0646174c26086f2813302641a180650006159c03a85790e361c34004815b0e0634041a48347003e00140138405048e21741928209193605c40008861004a0ba454c80d303660de454584eb08490266001834300ca159c03a871b0e061c343858005080a15f448381cb0a8e0d241a3801f004e041c11880e501320ccc000897d0dde326c02080dc80cb0d0c03281e9000605ea032c003000a03dc190834701ca080c6608b99015601941a18925120e036442e8027080a26440e586b90ab633dc0e48035130a08d438884a5099a33741fe842302a100d60e58035196e32ea0e4c0270d721c1c2858521097e1c3c4c2840912fa24140dc820903fd03de1a18001000600140138349080a0a5c35c8cf701ee241c1a38a5f124a1bc464d8ca103de26144be850b02f2141402f804f07fa20245a2415184e225f207bc405039626442ad80270d7233dc0008349068e007c6508c9b130a07bc252850b12fa013c06ec8471699026608382311a8101de0828077020a00fa047c0e502ce091a01fc2db007e0cca02bc3e1099d00fe1188246800b000c1a18347000a009c202892500ae264401f86e70dd6069c382823519361bd40898d9d0002056c29c897d03d20ce42f4837907d2020c18a885c807f0d0c0028057132200fc727407d9936000202bc71d01ee0b2406e403f8686001401f8345132100fe1a18005058a0a7c1a18347124a009c0e48c9b00ae0002002c2bf059a00140008003132200fc4c1870300ae0a7a01fc2bf059a000c721400580060afc1668991007e061c1c586f705da0ae4079810706620d8c42e86f50646056c00685cd0286227c00281a70de500fe1a382cd00060afc4c8803f03d20a7a01fc2cd0006061c1a789251936069c1c582bf132210141a4870b0e1a00fc1b1833305b60ae465286ef0de2079c4c1885d07fa054403e8985011e13ac17982fd013100fe386870b057e0b340018991053e069c0c181df0082199c01f888b0e2a1bdc2a38a9f05d90d8e1b18d74877f0c742f342b9858a0efc16b810505721bc425484d501620cca1dfc2d7020a0b14267429f8dea056a0abc1570801051e0a38400811b0a7c0464039853e00e2032c065080103a614f80e8877b0a7c20a43b19b2610021cbce5508010e26717840086ff2a9420040e581ca10020b3c16708010036006840086fb368c2004205840a1002103c2070801018614f806086eb0a7c522403f807e100207ec29f01f9046608c840081530a7c054408b8116100202bc05708010d2e70b840086732db4200431d916e100215cc2b908010c563a6840086270a7c467430795ca1002182cbe908010bee14f8c5a85d325ec200425184a2100216dcae708010b4e55d840080f701ec20042bb85761002043c29f010d0a4e149840085970a7c34d42c98d061002161c681080101f603e8400851f0a3c2004085853e0212160c2c308010ade164840085171a4c200421f843e1002118c2310801098e189840084c3372c19c425d87120cea07dc0fb080109563eb8b0c848729ec20042418516100211ec2c1080102de05b840084670c8c6e640258642290c012835c844f213c601422585f225a210cc6670ce617ac0f4c2330801079611b81a51691074e15a8a26826304c420041cf8d1210020e3c6eb0dce069c1368a0283431a8c5278a930e4a1864351848d0926162c2c7824282c70e5c0b14157862a0ef201ec1eb0e32394c1124037807a0d0c01b415587a2072201bc03d030e0554122803d034e098c11d82570d72187c311815b07a60efc1fe800312fa074c4c2811302ae260c27b837509be03640718839120e1da454c8139161a06f44ae83211c2e2f3c01b801902b22eac69c835b012639ba0aac03d02aa000c202415b800626220aac03d02aa056c1228257069623ec30f862311ee23ac0cfc07302af1484051415582b600f4001815511f60d2c013415582b6091401e823b04ae187c311819f02ae05541a588f682ab069c1e9869f06960efc1fe88f111d6075c0aa88f282af) (ReplayFast.packedGroup 6 0x55611083be82970d1c0aa41458de2104a09fc6eb02f103f610580fc827b0c9c0b34129800a04a209bc24704bd01b62e5806c800f18ec003408f8642023a00fc347003d03e603b8e2c81c3069c1e940d18006358a067c00501ad02ce059813e81470f6446940a18cfe39aa046c9c900ee271a044c8fd00ee23ea040c9b100ee26b201cc579072d008e01183f104c62852011c297010224f408f8a2319460fdc0c1808d03b213242658023044638b40d686cf007206a418f8088811b0a5c04083f719460ccc73b82970bc61b7437280d1037e0c041888a9f013a0c240a2408185de35c2038c4410101016e1d282b507ca0bfc31d8e5f163a004c04086ed0365015616a834c807f1bc401f403d851e0d7201bc197021d007601b803d003a39e201ec077068600dc001898d0c3e262201bc003006e00f403b8343017d00f601b801d13ee00f400180a3131d00de00e80030c1e02340388037019e03e412b898f11fa03840b0818303ca328c08989f709ee103c0a58e7710ce0ccc06c89d102d601541fe84030346201c15387ab01421f6c3cb880f026e04d45f2805b033a162c0ed40a19baa04f419d4055822613dc4d884df014220e402d80551532383c12e414b91fa044c27b82570032052c12981ae8297060c0f28ca311fa044c27b809302960b8c16f81988297044c27b825702960a9c0d7c1a307fa32a20a5c18303ca328c72c814b06ae35240008ca106d506660d183fd079e137c0008839153237520b0c18303ca328c47e89f70d3e05841708e5902962b4c0008dd514e2322a0b0c18303ca328c47e89f70d66196c3308e5902971c6c15e8d55193e04f65e2800081c3060c20785d71406191c10082e501c103e603880d681c31acc32d82571a3a0f6a067c0710006263c1a0840f011a175c35c862510c61fec2018071006e00744fb88fd019e280c27b81131951033e12b813d1cb101c6046825700ee075c0018343003a260c04680cf00e2390a067c343000626141a488e5003a02340d3818303ca031e6508c9f000225841bc8a43018e0d62046c6190006027c1a1808c814b0c4c00040a3879a3962046c619143e000c04f83cd1446007472d405d893638ca00ec0030c1e007407c898f00ba185430c8a15143e0f9458e825706820f3468688fd144607640e881811406102c024827709a601fc6a8810e80ff26c401a405d81f201fc00e805d056a000c4c7860f04ae023450f861f142a028c024408d81fe033c50a407f81f2035a035ce2d0701017607c806b1446007402e8e8107ca07541c082070cce01fc716405d81f2007450f861f142a01740ea8183011a1bcc25480a4811b060c0f28ca280d7017407c801d00d6287c30f8a1507ca060c0ea83811a92129c596832f0de501ae00180f900d6263a02ec00301f2263c00e860f00ba023450a861f143e3a04511806b8e6e01aa01ac55b0b1613ec0898035193e296c07080db0726211c4298a470ed20982067c1dd1bf9023607f838103aa071c37486e7131e052c51182b3051635244ed80cf11fa3284046800082970e0433381d507ca071c37486eb0e260d040f4822300fe23f40ec8e2d1942327c269800106f23704030405d81f200743078615142a1b9c56a86e9029601746d2414b8a12052a07cc0770006302c00e800304ae186430f8343069201ce2908989014601ca05fc98d0c4625f200ec01d007a000c605801d007a188c0d7406d85860e2201ec9c90c46287a00ec03d0c1e01dc71e801d03fa0fc41ed80030d72027c12b82231cee091c0ec80bf05aa034418884cf075601b41848409060203e40df809d028b05842a240f98dba0a0c0d140d185aa07f41ed80771aae07dc0dd82830db902fe01e80771c7a183c00e83db044607f41f882471946060c2148257017e023400080370de60f9c0e340bf80ee0f6c0fe83eb1aae07dc05dc1bb0506034468e409986ce000201cc0770812280c0d1823b007101fe2538183046e088c0468ca303b2000426983670a8e1c54379888b0176071a00ec03d00ee38b425381cf1c7a060c00186b9013e0074307807f0dd6071c01b80390bc608dc111808d03b2000426984d106220e74279810b0eca0cf201cc1830bd20fc403b8e2d1392095c04c834100ce23f427e805f0072000451a8a408073060c2f483f1039e1a1c1018039010e0a9c0b183cf045607c41fc40998b160e3c00082030682043c47e83330ab6036401a407f807a01dc71684a71c7a060c03f86f281130f7c18786cf039a0d540cc81c503c501fe01e8e3d0306183c03f85e9192e39da03fc03d07e2328a01ecde100ee27243108a14803b00f403f8089003a288203fc2570c3601fc4e34089807a000c307818301120f6c33f80990c46287c6b380be8133272404c80bf834e03e40ff4089830600f4001860f04ae02fc31189c90132022205fca1f1ace02260d38088807b000c30786b900ee027c71e8a230e6e047c0f58685007a0fac0dd80bf02890a7e2b5810e850b15a4087422f863e08bc2a241b385ce2cba0a7c35106a60a140a781b2852f01dc16a829c84e301dc08f8e5884c7047c6fe421f837e1b7208fc11f059e0c6a08fc077053a0b3c67a80770d16047c08e40c1877203020efc97d03be2642014c6ef0bca0fbc01441ed85ea0bec4c641df830e2632082c105021d007e1a1801e83a3)) (q (ReplayFast.packedGroup 6 0x1dc04f8a22806f1c4c084800313ee034438e837d006d040e00180e08203056448740b9817204f2078c23102020cca05cc0b901b9015e09b810700ad023e001871f011e099420b40e98336055a063c38b00be13f40898a4116f21f543ed87e10f2e0d4c0b68138818b0b341f940b9818a1bd40018005081a288a054c303075101a60788102806f05e408f40199b9e367c0994003800600641a180771cf2000c00c8a23081a000c00c80c5006e01a435c80b901d2085c33782f90682046a01bc09f018a1bd40a08069000600645118e79081a0314074861f05f223544d88037081e19bc0548341140623f42c584fb0226072c64f8ce707220e4c14482f1018e20e4151414180d203a417c80c50cde1a8c1b241098df20312074c00307fe006201bc0770006006401b813d081a036e1a18a22815b080406d8997055900de00180190686000c00c813d020a12cc03486b9144616a40568a030682042438f88fd01d2327c650837900020c846e083bb023a11bc01b413d800600641a18e78813f000c1a1801880d3000c04f805300d201de37a80c480d301dc001809f00d20442018c031140500a650f802913ed049e082818b07da0192081c10310cd048619f81c880df042c093806e823f0a7c208411b91fa37b44e44111944601dc51041098e2616a438e40fd81de0404124403f800a276c10484c1007d03de1e58547112903b6089802f09fa0502070c005019e23f206ec003003300644c740db8cba196c100401f864e007a013c15d004e064c0cd80d385760d6a066c73706fd03160628a14818f1f043b482111902036c13a40c5818a0d0c4c440c58742056a05fc30f140502e650f8a150c3a2722057c4170e3d02b60cb8105171d02a628480b9078e06da04dc2a9006d02660ac81908123132c6bf405b823e01dc02d809880e701cc0484099944601dc740407380e619e408f80771bfd01ce235831100e5005618781a90029024e0be86e2812309c417b4055812602441cf805480f71b9c19883e3099617a203ac099144501ce03b811c80a31424148404d861a087a01dc73719f201dc03440298e6e034a004c1210011009e03d8192803f0a3c09e815d06b900661a4801f080a00140048991004e25e4459801904f2069a00cc019000a01dc0f680091322009c33980dc8033095c1a4801905da009c03b8029017e187c039402f89fa2e92014c257069200641768029005e26240da8183033e001403b81ed001226440138673080a25f40ef805f091a1414440878d0f820f2c695878a805f0024088402980122644202801905da00a402f802e805300244c8801905da00a4017c97d01fe37ea014c00500ee07b412b80091322009c339840f0dea26240da8183031e1024014895d00820e2c3db8aa104de1a7c11d80e0805300641768183064209b2004c01905da009c20280290012148428582c512fa26142048905034e06d40c18277031a290c11d8d5512b900a62028029057e00bc0138989000a0d1c1638924805f00a415f8027000a2624337840506920064176807712fa14840178347124a02a40f6861f00760a444c2403b8e2625e4459858b09f6327c0898ca106f20e4c1c88ce712ba0bc41c3832106ae05a43f3827b107220cc3b487cd0f82211c15782b104220dcc04d817504e900be01482bf131200141a4802700ee00bc00f866f03da33ba017c0270d4600641768521000a261411a84a5068e249407b816080532624002834900320bb40138077005225f40f7802f130a046c00f80a903da05c45ce8b38805f1014089801905da07bc1a480271522007a014c989080a0d1c492800500320bb401382c7068900660148331068e3074014802f034e101425981b503060f6c0b7846700760fd400c818f0382261437b8991018e0afa00cc03b08ce0fd40c181b5034e00141a48077045210840f381890032196c08481a3059500a60178405000a12cc013807700a20d1c1998925064a0c8c0f6885d183a01340da802902de25f410980bf0cce0f2c281805f07fa1064409880d0f8221e4137823b107e0382028c32b015e0d1c107802f034e00142598375036a060c10d83fd00a2052c15f8e4280a300640028077124a07b4202802f004e03144be81fb080a26140178183001e069c25980c6809b0ccc11986ef064a01d442e402f80a2009c2028501033a00141a480770472261411a8515068e24940f686190dee326c12286f9132225744c483210c7e01342aa81cb01c600bc1998bcf041e12b41358baf0f7d00be19084b3005e042406680ed06510136190800501fa2f3c198810104d2096c348867f009a12ac05640fd86420ca40ac80ed81fa0d72028c349003e1014002802712f222cc02882bf04f22642028c0270c32001403b81ed0d46067415582450df2262431f8b5110f603b43db887504d609bc107805115ae1b1421641a38e3a376c6c5829f015906761a3892512fa1014002807703da009c1228d130169063e0c181b5034e01dc1b0416b82d60db2084c16b0211021e0b58086821f063c08741938326043a0cac195021d06460c8810e83330b74087407b80f6043a081c103021d0406080810e832f15f408740f181e2043a077c0ef021d062e2bd810e82f315fc087415d82ba043a0acc159021d059e30d818a814f174c0534119844204620b0c61f0449) (ReplayFast.packedGroup 6 0x1c638f802102f20f2c048841d015e013c4044065853a019401f829f02ba0e6438e4065939200244fb829d068223f4280803b143e1c7c2a3817900ca280c27c876101910196190808b03520ca40328a43015e21f40104023853a025c19f834111fa00ec00489f700e2008c501858b1942327c41a800106f2243c0ae8159007e00b204fc1290085025e51180091cb5010606c8042804701040114077819a1c6c00480c7012e0ee40544041811601c4056402f80560ada011c1a9011601c40e0821b00ed0026004834901ae002604f89b10011004606680c101ee0042004c009053a1034004829d0076287c47e80f901160ffc00e82f9014a2724011820f01da046c3c5826d17261efc1138a0280470a741ff80a51392017c282803b143e008c501858b19420004190833301b2041401781cb07ad008e04581a9094a09b40698ca303b2008c0208b2d007d029600580a500e2039401f81d9165903fe253830f045d03e6063808b019a030401080f7819a02f438f824f09960b6a004c09f001103d618b83f8800709fc001407b80f6000a003c007000503b61e2800281cf06cc00140a18142000a072cd0d0005037e11980028197032c00140bd817a000a06ac1d1000502de05b800281a72a9c00140118022000a068c3390005033e07c8002819b0a2c00140c783d2000a061c243000503061c48002817f055400140bb8262000a05cc219000502ce0e98002815f051400140a98762000a052c3810005028e6c58002813b0e94001409b8246000a04bc3c90005023e14380028117060c001400d801a000a03bc1e1000501c60d2800280df2bc4001406d98ee000a035c90b000501260248002805b00b4001406981ce000a032c0df0005018e73b800280a3099c001404d9aae000a025c9bb0005010e1a5800280832dac001403f9a92000a01ccbdf000500de11b8002804f18ec001402387e2000a010c5eb0005007e2e68002802b073c0014013845a000a005c3e50005002606e8435144603741ff80030012235400e8257024a060c259800b01fe272402f802101b2076408381f904460c8c033802706e2008c33982f9002a14fc501830f002600041c58143009e2a8444088910f6e1a840548319022a09bc0a6837b0185004e0ec832301e6049400f8012802b0be4339837100be13f4089802f0f1e1e443ca883301d6294c3c4831901521b0c35081f48027000c18784a5035200540d9890b0025007e00186b903b20c8c111810701fe27240c1843f08960c442538087077a0b2c00f8aa7079613241ed8a03035613f4106878d052a12040f18097066e030404e40238006076411180ff0306287c0628165074e07cc2f48311094e132401186d90359009e00181d90646088c0fc80f3020e03fc4e48183040a003450f802700020da41c58143018e0e8c448889f1406071c18c8acd190e0c3c2c3814f09d61f8c0858254804f000c1478119028e0c740e2831102c6078c18a835d04a20ecc2a0823d01660d7a010c00301fe272402f8257046600841b88037004e0be401c878b041e0ccc1908ca300020fc406380bf170d00e63dc87bf14a61e5c0bb854701da0eac5014027943e0314013403780060c4425383ab09a6280c1f880c7014a219a013c00302ca07dc07c804d04a500860018233017a0ce443380cb1ba20c44025400b8006060c01a8a0300160764191826c8017000c46a8035038e280c2ad81cb003a095c092818303a2272402f841f00420dc40058a1f02ca009c000838b008234943c787a30f6e211c4458589199605fc604829b0e2a19b41c640218006049420f82330306081405e834b143e219c000848d07e20da410c888c8017272417c8673003a046c20f848d041e045c3c680f7066500260018029020a00240d8817b0756064450181490226030c000832102b22f22004c0090052007409284b3004219cc17c803700ea0004650838b14062a8400586a11392046c02f848d083e085408b878d0a96155c06a4037800600a417c86b9020a08cc00e83210666083c73b811b095205641c080a300860b2a014c003020a08cc05e833910ce01b46e88127023d008600181050466007412b81250306287c0b28205004e01d40008ca11406071c005804113921e3c3db884700be107c0e18c0900421f8c3f087d7112e37540a88c8a8043000c1c58a1f040a23541ee8353050209f401087d71132322c07a8acc8043000c0a4816511aa3754586823b021604340fb812b0a62092c010839a804f000c0b2818300e2081419083331cee0c4c0fb806b023a03e405d401f8006060c136400b800606dc14289ba8013175c001c13d01ba0424001800507fe002403b8a230052326c00080e50642002c01c83b3121e007c1ab40098006001407080b900ee288c0048a031942327c000837901ca0c8448783570072007e18a825905260472004c0b901ba000c0028109005203841ff80090396033c25281a900a22724282805f003e1e3c40488470f3204e444483fd00dd007e25281a9003e0004001800501ba03341ff82570c9e013c02086ef0372099410e80ae803f000c1908063007e023a004c0dd0172034400180370012040c6508037032e000c00281050e3a280c03283bb171e026a004c1970742000438e80090e3e007c0458069004e05741da80d30329047e142811c81a3))) (q (q (ReplayFast.packedGroup 5 0x3e0038005018e01dc50f8029002a0ddc007402780560082011c279000a272200ec007003a0d04475401d8012001c19f892b1172264c4e4808d04f20012007c02f0041002e247812e800f0d0c1a08007011623f400480070076287c351800b13ee14044d888d50032072c2aa80e3001e0cfc49e8619004e0be43c787b7108e21d46658135042215342ac86c3021a19ac1c6400f8012001c01d8a1f019a030c19f800f00fa24f200cc0090076287c0908023193600041908097007e1c7c6378dc9030a028414c80fd06660ecc080806280170024003800b0396004401d8a1f07fe0be400e89b111aa091464d80010032280c52e8c9f0f1e1edc1c98391051a13ec0554019800e012c06a89db00320762008c0cd002202f406580028017002c0cb81050122134a013c0090c32072c52781a101d608fc2d88cb704e9001e1a18a230682001c72d401383c60edc03c400f818e2e641d983b9056e03ec019808310cd001e00483ff001e060400982b5067e0124307805b013a002c00380270a8e0b9c50f86a3005a19cc01840278012004c1ff800f03020ad419f80490c1e002c05980570dda02dc01380b905f2016402383c104f223f2007c00900260ad404e800b000e129402580d501ce151c16880f30006003c0e480270d46186405c802d006305dc17c8cb8805b02ec08e402780b6287a009c3430682288c19f8013000e280c47e807f1279004e5118e5b0012001c00584a50096035428482d101e6000c007893d03b2328c031808f00da287c235816b089614f40308c9b007a0002007c0130135001e1a1834100a223544d88a2311fa0ffc0328007143e09e4004400780a223f4032800700ea002403280070002009c1ff806f13ee05ec02a87d107161f543ed87e1101e0d4c0a48031033201cc016800f01de024a018c2ff052e0cdc1af830b0061001e013829702f6001c01b8063066201c40ac810f033201cc02e808480cb0ffc04f80650002287c64d800880df0ad40d8810500dd0196013806480a30d040284093810a043a034c009048a2c7a003c0090642009c0348007023a057404b835904e60e541d7849b012501de03b86ef003e03c412640519cb201444fb40978642057409640518012041402880d509e623f41ff8a03048a0f0a048c4a9015d002606e83430011008e011871c8013002414e809701170af41b5803f0e3501de19280ef01a101c6077809880cb0b5417f8377002a1b92011c0a318dd002604b800913ee022c14e803b143e0d0419f807711fa24f428082f9004627241b7848d0c46017c5f580650002328450181a90652018c0388667007e1b2c255804f10e9) (ReplayFast.packedGroup 4 0xc3c25281d9002601cc11780ce802700240038321066601b4053804d099603fa005c17b00160112007c009018a00140638a1f002a0ddc16082b704f6003c00980010fa20da43ea87e107b9004e0048015018e0ddc160801304820a4c074817d0669003e0638005000e01dc014802680170c840d8810500e2037c04883330162134a001c34100120074090861b001e156c001848d00160dc408b400b8012000c007855b0242007407081cb19360094020800080070024007855b02420074001837101020224122800b027602d40b382a500d21c52005c0090a0a156c30d87b70f7e293c5498797109e005c0058a2a800700240078121003a001c0b98005018e03840408a1f006a00541bb8a0305820adc001836f005604fc01c802101a21bb466e400381c2031c0028007017a032c25280031946219c01080d1051e132406c80010f32013c3c7400b80121a9c355855b0396312c005829b0a9a0e12007c009003a048430d800f0d46006c2e281868037001437b802905ed003e00e8121011214140078713068600b400d8e5a805b0024122800100ea1f441c587d50fb20b643f0876307ba0a8405a401b801204141228cf11406129402f83210666083c0318b35062605643db87bf0256291c3cb810b02720cec0de837900e223040c5806b0035)) (q (ReplayFast.packedGroup 3 0xec029400186820024090800b0c321a8c0078001041e031c33982f90d8622043e0813b1871000600481210016003c12286b904ae000c0038013000a03840a98c9b19e2000450180431cb60024002800702e60c3c0ec8107001a337400f80bf00f603fa009c009001e091430c86a30ce60be436188810f820d0c05a88fc801f002400389931172008c475400b86820024090825700061c4c003808d011236740078343143e280c016800b002600dc0318067008a0c4c2568321061e039c043811d1b92078c07a815e8027002400181210112003c3898007011a0d0c0168d9d1406287c02283210666048412b8003000e) (q (ReplayFast.packedGroup 1 0x1a8c00380050686002412286a311fa00645f589f700220be404a896e800b002430c8245144623fc002805f05f2106a003c00706862722001c0010222) (ReplayFast.packedGroup 0 0x6e834100060004090800501b60d0c04540058012)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h58 h60 h63 h64 h90 h92 h94 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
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
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4143,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1787,Z2636⟩,⟨⟨Z293,Z3832,Z293,Z293⟩,Z1032,Z2011,Z2786⟩,⟨⟨(R u90 Z483 90),Z3960,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1200,Z2236,(R (R Z3050 u91 91) u127 127)⟩,⟨⟨Z676,Z4069,Z676,Z676⟩,(R u63 (R u27 Z1560 27) 63),Z2376,Z3392⟩⟩,⟨⟨⟨Z35,Z3672,Z35,Z35⟩,⟨Z897,Z4163,Z897,Z897⟩,Z1846,Z2663⟩,⟨⟨(R u7 Z335 7),Z3895,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1077,Z2060,(R u63 Z2808 63)⟩,⟨⟨(R Z540 u91 91),Z3980,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u121 (R u90 Z1268 90) 121),Z2263,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u7 Z720 7),Z4089,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1606,Z2436,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3755,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u27 Z922 27),(R u101 Z1892 101),Z2688⟩,⟨⟨Z386,Z3922,Z386,Z386⟩,(R Z1123 u94 94),Z2150,(R Z2880 u64 64)⟩,⟨⟨(R u92 Z588 92),Z4001,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u92 (R u90 Z1432 90) 92),(R u101 Z2317 101),Z3310⟩,⟨⟨Z764,Z4107,Z764,Z764⟩,(R u37 (R u1 Z1672 1) 37),Z2484,Z3515⟩⟩,⟨⟨⟨Z164,Z3792,Z164,Z164⟩,Z977,(R u101 Z1934 101),(R u101 Z2742 101)⟩,⟨⟨Z451,Z3941,Z451,Z451⟩,(R u71 Z1171 71),(R Z2195 u59 59),Z2909⟩,⟨⟨Z638,Z4052,Z638,Z638⟩,Z1503,Z2356,Z3333⟩,⟨⟨Z791,Z4124,Z791,Z791⟩,Z1750,Z2583,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3652,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z4148,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1813,Z2644⟩,⟨⟨(R u7 Z303 7),Z3868,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1050,Z2026,Z2792⟩,⟨⟨Z488,Z3966,Z488,Z488⟩,Z1209,Z2251,Z3095⟩,⟨⟨Z685,Z4073,Z685,Z685⟩,(R u27 Z1565 27),(R u63 Z2385 63),Z3405⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,Z1866,Z2675⟩,⟨⟨(R u7 Z341 7),Z3899,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1091,(R u121 Z2100 121),(R u63 Z2821 63)⟩,⟨⟨Z548,Z3986,Z548,Z548⟩,(R u121 Z1280 121),Z2269,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z736 71),Z4093,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1630 u64 64),Z2444,Z3460⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3759,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u27 Z932 27),(R u101 Z1899 101),Z2692⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3926,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R Z1128 u94 94),Z2158,(R Z2884 u64 64)⟩,⟨⟨Z599,Z4005,Z599,Z599⟩,(R u92 (R u90 Z1436 90) 92),Z2330,Z3318⟩,⟨⟨Z770,(R Z4111 u60 60),Z770,Z770⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),Z3527⟩⟩,⟨⟨⟨Z247,Z3803,Z247,Z247⟩,(R Z991 u28 28),(R u101 Z1938 101),Z2754⟩,⟨⟨Z467,Z3947,Z467,Z467⟩,Z1177,Z2218,(R u121 Z2937 121)⟩,⟨⟨(R Z651 u69 69),Z4056,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1510,Z2362,Z3339⟩,⟨⟨Z798,Z4128,Z798,Z798⟩,Z1754,(R Z2591 u122 122),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z865,Z4153,Z865,Z865⟩,Z1830,Z2648⟩,⟨⟨(R u71 Z320 71),Z3879,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1056,Z2030,Z2796⟩,⟨⟨(R u27 Z499 27),Z3971,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1221,Z2255,(R Z3099 u122 122)⟩,⟨⟨(R Z701 u94 94),Z4077,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u63 (R u27 Z1571 27) 63),(R u63 Z2394 63),Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u90 Z907 90),(R u37 Z1874 37),Z2680⟩,⟨⟨(R u71 Z363 71),Z3908,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1099,Z2112,Z2839⟩,⟨⟨Z557,Z3990,Z557,Z557⟩,(R u92 (R u90 Z1328 90) 92),Z2276,Z3302⟩,⟨⟨(R u71 Z745 71),(R Z4097 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u92 Z1638 92),(R Z2461 u64 64),Z3503⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,Z956,(R u37 Z1906 37),Z2700⟩,⟨⟨(R u65 Z422 65),Z3931,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1141 7),(R Z2167 u122 122),Z2889⟩,⟨⟨(R Z621 u5 5),Z4010,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1469 u25 25) u61 61),Z2340,Z3323⟩,⟨⟨Z774,Z4116,Z774,Z774⟩,Z1726,(R u121 Z2529 121),Z3550⟩⟩,⟨⟨⟨Z264,Z3824,Z264,Z264⟩,(R Z996 u28 28),(R u37 (R u7 Z1962 7) 37),Z2767⟩,⟨⟨Z473,Z3951,Z473,Z473⟩,Z1187,Z2222,(R u121 Z2944 121)⟩,⟨⟨Z664,Z4060,Z664,Z664⟩,Z1520,Z2368,Z3359⟩,⟨⟨Z804,Z4134,Z804,Z804⟩,Z1758,Z2601,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z4158,Z880,Z880⟩,Z1842,Z2654⟩,⟨⟨(R u71 Z331 71),Z3883,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1067,Z2054,Z2802⟩,⟨⟨(R u27 Z512 27),Z3975,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1229,Z2259,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z707 7),Z4085,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1601 u91 91) u127 127),Z2412,Z3439⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R u65 Z69 65),(R u65 Z69 65)⟩,Z913,(R u37 (R Z1888 u5 5) 37),Z2684⟩,⟨⟨(R u71 Z367 71),Z3915,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1109,(R Z2139 u41 41),Z2859⟩,⟨⟨(R Z571 u28 28),Z3994,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R u101 Z2304 101),Z3306⟩,⟨⟨(R u71 Z751 71),Z4103,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u92 Z1650 92),Z2479,Z3509⟩⟩,⟨⟨⟨Z157,Z3784,Z157,Z157⟩,Z971,(R u37 Z1912 37),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z440,Z3935,Z440,Z440⟩,(R u71 Z1161 71),Z2177,Z2901⟩,⟨⟨Z631,(R Z4014 u60 60),Z631,Z631⟩,(R (R Z1496 u94 94) u125 125),Z2344,Z3328⟩,⟨⟨Z778,Z4120,Z778,Z778⟩,Z1730,Z2560,Z3577⟩⟩,⟨⟨⟨Z284,Z3828,Z284,Z284⟩,Z1019,(R u101 (R u71 Z1988 71) 101),Z2780⟩,⟨⟨Z479,Z3955,Z479,Z479⟩,Z1195,Z2228,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z671,Z4065,Z671,Z671⟩,Z1553,Z2372,Z3385⟩,⟨⟨Z811,Z4138,Z811,Z811⟩,Z1762,(R (R Z2618 u49 49) u59 59),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z4144 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1788,Z2641⟩,⟨⟨(R Z295 u69 69),Z3854,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1041,Z2022,Z2788⟩,⟨⟨Z484,Z3961,Z484,Z484⟩,Z1201,Z2238,(R u92 Z3085 92)⟩,⟨⟨Z677,Z4070,Z677,Z677⟩,(R u63 Z1562 63),Z2377,Z3393⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3674,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z899 90),(R Z4165 u60 60),(R u90 Z899 90),(R u90 Z899 90)⟩,Z1847,Z2666⟩,⟨⟨(R u7 Z338 7),Z3896,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1087,Z2061,(R u63 Z2811 63)⟩,⟨⟨(R Z544 u91 91),Z3983,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u121 (R u90 Z1270 90) 121),Z2264,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z723 7),Z4090,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1627 u28 28),Z2437,Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z924,(R u101 Z1895 101),Z2689⟩,⟨⟨Z387,Z3923,Z387,Z387⟩,(R Z1124 u94 94),Z2152,(R Z2881 u64 64)⟩,⟨⟨(R u92 Z589 92),Z4002,(R u92 Z589 92),(R u92 Z589 92)⟩,(R u92 (R u90 Z1433 90) 92),(R u101 Z2320 101),(R Z3312 u127 127)⟩,⟨⟨Z765,Z4108,Z765,Z765⟩,(R u101 (R u65 Z1692 65) 101),Z2485,Z3519⟩⟩,⟨⟨⟨Z182,Z3793,Z182,Z182⟩,Z980,(R u101 Z1935 101),(R u101 Z2745 101)⟩,⟨⟨Z453,Z3944,Z453,Z453⟩,(R u71 Z1172 71),Z2198,Z2910⟩,⟨⟨Z641,Z4053,Z641,Z641⟩,Z1504,Z2358,Z3335⟩,⟨⟨Z794,Z4125,Z794,Z794⟩,Z1751,Z2586,Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3653,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z856 65),Z4149,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1814,Z2645⟩,⟨⟨(R u7 Z304 7),Z3873,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,Z2027,Z2793⟩,⟨⟨Z493,Z3967,Z493,Z493⟩,Z1210,Z2252,(R u92 Z3096 92)⟩,⟨⟨Z689,Z4074,Z689,Z689⟩,(R u63 (R u27 Z1566 27) 63),(R u63 Z2388 63),Z3424⟩⟩,⟨⟨⟨Z61,Z3696,Z61,Z61⟩,(R u90 Z904 90),Z1868,Z2676⟩,⟨⟨(R u7 Z344 7),Z3900,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1095,(R u121 Z2102 121),(R u63 Z2824 63)⟩,⟨⟨Z551,Z3987,Z551,Z551⟩,(R u92 (R u90 Z1316 90) 92),Z2270,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z739 71),Z4094,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1631 u28 28) u64 64),(R Z2456 u64 64),Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3760,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u27 Z935 27),(R u101 Z1901 101),Z2693⟩,⟨⟨(R u65 Z415 65),Z3927,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1129,Z2161,(R Z2885 u64 64)⟩,⟨⟨Z602,Z4007,Z602,Z602⟩,(R u92 Z1439 92),Z2332,Z3319⟩,⟨⟨Z771,Z4112,Z771,Z771⟩,Z1712,(R u121 Z2519 121),Z3528⟩⟩,⟨⟨⟨Z259,Z3820,Z259,Z259⟩,(R Z992 u28 28),(R u101 Z1939 101),Z2757⟩,⟨⟨(R u90 Z469 90),Z3948,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1182,Z2219,(R u121 Z2938 121)⟩,⟨⟨Z652,Z4057,Z652,Z652⟩,Z1514,Z2365,Z3341⟩,⟨⟨Z799,Z4129,Z799,Z799⟩,Z1755,(R Z2592 u122 122),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3660,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z4154,Z868,Z868⟩,Z1831,Z2650⟩,⟨⟨(R u71 Z321 71),Z3880,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1058,Z2031,Z2797⟩,⟨⟨(R u27 Z503 27),Z3972,(R u27 Z503 27),(R u27 Z503 27)⟩,Z1222,Z2256,Z3158⟩,⟨⟨(R Z702 u94 94),Z4079,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u63 (R u27 Z1572 27) 63),(R u63 Z2401 63),Z3434⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u90 Z908 90),(R u37 Z1875 37),Z2681⟩,⟨⟨(R u71 Z364 71),Z3909,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1100,Z2117,(R Z2856 u127 127)⟩,⟨⟨Z564,Z3991,Z564,Z564⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),(R u37 Z2278 37),Z3303⟩,⟨⟨(R u71 Z746 71),(R Z4098 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u92 Z1639 92),Z2464,Z3505⟩⟩,⟨⟨⟨Z152,Z3764,Z152,Z152⟩,(R Z964 u91 91),(R u37 Z1907 37),(R u37 Z2703 37)⟩,⟨⟨(R u65 Z424 65),Z3932,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1145 7),(R Z2168 u122 122),Z2896⟩,⟨⟨(R Z625 u5 5),Z4011,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1470 u25 25) u61 61),Z2341,Z3324⟩,⟨⟨Z775,Z4117,Z775,Z775⟩,Z1727,(R u121 Z2532 121),Z3572⟩⟩,⟨⟨⟨Z266,Z3825,Z266,Z266⟩,(R u92 Z1007 92),(R u37 (R u7 Z1971 7) 37),Z2768⟩,⟨⟨(R u90 Z476 90),Z3952,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1191,Z2223,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z665,Z4061,Z665,Z665⟩,(R Z1523 u26 26),Z2369,Z3372⟩,⟨⟨Z807,Z4135,Z807,Z807⟩,Z1759,Z2613,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z891,(R Z4159 u60 60),Z891,Z891⟩,Z1843,Z2657⟩,⟨⟨(R u71 Z332 71),Z3884,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1072 u69 69),Z2056,Z2803⟩,⟨⟨Z515,Z3976,Z515,Z515⟩,Z1230,Z2260,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u7 Z713 7),Z4086,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1602 u91 91) u127 127),(R Z2432 u127 127),Z3443⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,(R u101 Z1889 101),Z2685⟩,⟨⟨(R u71 Z368 71),Z3916,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1112,Z2144,Z2862⟩,⟨⟨(R Z572 u28 28),Z3995,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u101 Z2307 101),Z3307⟩,⟨⟨Z754,Z4104,Z754,Z754⟩,(R u92 Z1651 92),Z2480,Z3510⟩⟩,⟨⟨⟨Z158,Z3787,Z158,Z158⟩,Z973,Z1931,(R u101 Z2729 101)⟩,⟨⟨Z441,Z3936,Z441,Z441⟩,(R u71 Z1165 71),(R (R Z2191 u41 41) u59 59),Z2906⟩,⟨⟨Z632,Z4015,Z632,Z632⟩,(R (R Z1497 u94 94) u125 125),Z2345,Z3330⟩,⟨⟨Z782,Z4121,Z782,Z782⟩,Z1735,(R Z2564 u49 49),Z3578⟩⟩,⟨⟨⟨Z287,Z3829,Z287,Z287⟩,Z1023,(R u101 (R u71 Z1997 71) 101),Z2781⟩,⟨⟨(R u90 Z480 90),Z3956,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1196,Z2230,(R u121 Z3027 121)⟩,⟨⟨Z673,Z4066,Z673,Z673⟩,(R u27 Z1554 27),Z2373,Z3386⟩,⟨⟨(R u1 Z814 1),Z4140,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1763,(R Z2619 u59 59),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z4145,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1791,Z2642⟩,⟨⟨(R Z296 u69 69),Z3861,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1046 u5 5),Z2023,Z2790⟩,⟨⟨(R u90 Z485 90),Z3964,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1202,Z2241,(R u92 Z3087 92)⟩,⟨⟨Z678,Z4071,Z678,Z678⟩,(R u63 Z1563 63),Z2379,Z3395⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u90 Z901 90),Z1849,(R Z2668 u60 60)⟩,⟨⟨(R u7 Z339 7),Z3897,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1089,(R u121 Z2093 121),(R u63 Z2815 63)⟩,⟨⟨Z546,Z3984,Z546,Z546⟩,(R u121 (R u90 Z1271 90) 121),Z2265,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z728,Z4091,Z728,Z728⟩,(R (R Z1628 u28 28) u64 64),Z2439,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u27 Z926 27),(R u101 Z1896 101),Z2690⟩,⟨⟨(R u1 Z392 1),Z3924,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1126 u94 94),Z2154,Z2882⟩,⟨⟨(R u92 Z591 92),Z4003,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u92 (R u90 Z1434 90) 92),(R Z2325 u125 125),(R Z3314 u127 127)⟩,⟨⟨Z768,Z4109,Z768,Z768⟩,(R u101 (R u65 Z1698 65) 101),Z2486,Z3524⟩⟩,⟨⟨⟨Z188,Z3794,Z188,Z188⟩,Z982,(R u101 Z1936 101),(R Z2748 u125 125)⟩,⟨⟨Z455,Z3945,Z455,Z455⟩,(R u71 Z1174 71),Z2207,Z2911⟩,⟨⟨Z644,Z4054,Z644,Z644⟩,Z1508,Z2359,Z3337⟩,⟨⟨Z795,(R Z4126 u60 60),Z795,Z795⟩,Z1752,(R Z2588 u122 122),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R Z4150 u60 60),Z859,Z859⟩,Z1817,Z2646⟩,⟨⟨(R u7 Z305 7),Z3874,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1053,Z2028,Z2794⟩,⟨⟨(R u27 Z496 27),Z3968,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1217,Z2253,(R u92 Z3097 92)⟩,⟨⟨Z696,Z4075,Z696,Z696⟩,(R u63 Z1568 63),Z2389,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u90 Z905 90),Z1869,Z2677⟩,⟨⟨Z360,Z3901,Z360,Z360⟩,Z1097,(R u121 Z2106 121),Z2829⟩,⟨⟨Z553,Z3988,Z553,Z553⟩,(R u92 (R u90 Z1317 90) 92),Z2271,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u71 Z740 71),Z4095,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1632 u28 28) u64 64),(R Z2458 u64 64),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3761,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z940,(R u101 (R Z1904 u69 69) 101),Z2698⟩,⟨⟨(R u65 Z418 65),Z3928,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1135 7),(R Z2164 u122 122),Z2887⟩,⟨⟨Z605,Z4008,Z605,Z605⟩,(R u92 (R Z1445 u91 91) 92),Z2333,Z3321⟩,⟨⟨Z772,Z4114,Z772,Z772⟩,Z1723,(R u121 Z2523 121),Z3534⟩⟩,⟨⟨⟨Z261,Z3822,Z261,Z261⟩,(R Z994 u28 28),(R u101 Z1940 101),Z2762⟩,⟨⟨Z470,Z3949,Z470,Z470⟩,Z1183,Z2220,(R u121 Z2942 121)⟩,⟨⟨Z653,Z4058,Z653,Z653⟩,Z1515,Z2366,Z3351⟩,⟨⟨Z800,Z4132,Z800,Z800⟩,Z1756,(R Z2593 u122 122),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,(R Z4155 u60 60),Z876,Z876⟩,Z1839,Z2651⟩,⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1060,Z2034,Z2798⟩,⟨⟨(R u27 Z505 27),Z3973,(R u27 Z505 27),(R u27 Z505 27)⟩,Z1223,Z2257,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z703 u94 94),Z4080,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1581,Z2404,Z3436⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,Z909,(R u37 Z1876 37),Z2682⟩,⟨⟨(R u71 Z365 71),Z3910,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1101,Z2135,(R Z2857 u127 127)⟩,⟨⟨(R Z569 u28 28),Z3992,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R u37 Z2291 37),Z3304⟩,⟨⟨(R u71 Z748 71),Z4099,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1642,Z2466,Z3506⟩⟩,⟨⟨⟨Z155,Z3776,Z155,Z155⟩,(R Z968 u91 91),(R u37 Z1908 37),(R u37 Z2710 37)⟩,⟨⟨(R u65 Z431 65),(R Z3933 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1148 7),(R Z2169 u122 122),Z2899⟩,⟨⟨Z626,Z4012,Z626,Z626⟩,(R (R Z1473 u25 25) u61 61),Z2342,Z3325⟩,⟨⟨Z776,Z4118,Z776,Z776⟩,Z1728,Z2537,Z3574⟩⟩,⟨⟨⟨Z267,Z3826,Z267,Z267⟩,(R u92 Z1010 92),(R u37 (R u7 Z1973 7) 37),Z2769⟩,⟨⟨Z477,Z3953,Z477,Z477⟩,Z1193,Z2224,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z666,(R Z4062 u60 60),Z666,Z666⟩,(R Z1525 u26 26),Z2370,Z3382⟩,⟨⟨Z809,Z4136,Z809,Z809⟩,Z1760,(R (R Z2615 u49 49) u59 59),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3668,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 Z892 90),Z4160,(R u90 Z892 90),(R u90 Z892 90)⟩,Z1844,Z2659⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3885,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1074 u69 69),Z2057,Z2804⟩,⟨⟨Z520,(R Z3977 u60 60),Z520,Z520⟩,Z1233,Z2261,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u7 Z714 7),Z4087,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1604 u91 91) u127 127),(R Z2434 u127 127),Z3445⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z919 27),(R u101 Z1890 101),Z2686⟩,⟨⟨(R u71 Z369 71),Z3920,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1114,Z2145,Z2869⟩,⟨⟨(R u92 Z582 92),(R Z3996 u60 60),(R u92 Z582 92),(R u92 Z582 92)⟩,(R (R u27 (R Z1367 u25 25) 27) u59 59),(R u101 Z2311 101),Z3308⟩,⟨⟨Z758,Z4105,Z758,Z758⟩,(R Z1656 u94 94),Z2482,Z3512⟩⟩,⟨⟨⟨Z159,Z3789,Z159,Z159⟩,Z974,(R u101 Z1932 101),(R u101 Z2732 101)⟩,⟨⟨Z444,Z3939,Z444,Z444⟩,(R u71 Z1167 71),(R (R Z2193 u41 41) u59 59),Z2907⟩,⟨⟨Z635,Z4050,Z635,Z635⟩,(R (R Z1498 u94 94) u125 125),Z2347,Z3331⟩,⟨⟨Z787,Z4122,Z787,Z787⟩,Z1737,Z2568,Z3579⟩⟩,⟨⟨⟨Z290,Z3830,Z290,Z290⟩,Z1025,(R u101 (R u71 Z1999 71) 101),Z2783⟩,⟨⟨Z481,(R Z3957 u60 60),Z481,Z481⟩,Z1197,Z2232,(R u121 Z3028 121)⟩,⟨⟨Z674,Z4067,Z674,Z674⟩,Z1556,Z2374,Z3388⟩,⟨⟨(R u1 Z817 1),Z4141,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1765,Z2623,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z4147,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1799,Z2643⟩,⟨⟨(R Z298 u69 69),Z3866,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1049 u5 5),Z2025,Z2791⟩,⟨⟨(R u90 Z486 90),Z3965,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1205,Z2250,(R u92 Z3088 92)⟩,⟨⟨Z679,Z4072,Z679,Z679⟩,(R u27 Z1564 27),Z2382,Z3397⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R u1 Z43 1),(R u1 Z43 1)⟩,Z902,Z1865,Z2674⟩,⟨⟨(R u7 Z340 7),Z3898,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1090,(R u121 Z2096 121),(R u63 Z2817 63)⟩,⟨⟨Z547,Z3985,Z547,Z547⟩,(R u121 Z1279 121),Z2266,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z733 71),Z4092,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1629 u28 28) u64 64),Z2442,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3758,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u27 Z928 27),(R u101 Z1898 101),Z2691⟩,⟨⟨(R u1 Z398 1),Z3925,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1127 u94 94),Z2156,(R Z2883 u64 64)⟩,⟨⟨(R u92 Z592 92),Z4004,(R u92 Z592 92),(R u92 Z592 92)⟩,(R u92 (R u90 Z1435 90) 92),Z2329,(R Z3315 u127 127)⟩,⟨⟨Z769,Z4110,Z769,Z769⟩,(R u101 (R u65 Z1703 65) 101),Z2487,Z3525⟩⟩,⟨⟨⟨Z191,Z3795,Z191,Z191⟩,Z986,(R u101 Z1937 101),Z2753⟩,⟨⟨Z458,Z3946,Z458,Z458⟩,(R u71 Z1175 71),Z2217,(R u121 Z2936 121)⟩,⟨⟨(R Z647 u69 69),Z4055,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1509,Z2361,Z3338⟩,⟨⟨Z797,(R Z4127 u60 60),Z797,Z797⟩,Z1753,(R Z2589 u122 122),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z4151,Z864,Z864⟩,Z1818,Z2647⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3875,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,Z2029,Z2795⟩,⟨⟨Z497,Z3970,Z497,Z497⟩,Z1220,Z2254,(R u92 Z3098 92)⟩,⟨⟨(R Z699 u94 94),(R Z4076 u60 60),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u63 Z1569 63),(R u63 Z2392 63),Z3432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,Z906,Z1870,Z2678⟩,⟨⟨(R u71 Z362 71),Z3902,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1098,(R u121 Z2109 121),Z2833⟩,⟨⟨Z555,Z3989,Z555,Z555⟩,(R u90 Z1322 90),Z2275,Z3301⟩,⟨⟨(R u71 Z742 71),Z4096,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u92 Z1637 92),(R Z2460 u64 64),Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3762,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z947,Z1905,Z2699⟩,⟨⟨(R u65 Z421 65),Z3930,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1139 7),(R Z2166 u122 122),Z2888⟩,⟨⟨Z609,Z4009,Z609,Z609⟩,Z1447,Z2336,Z3322⟩,⟨⟨Z773,Z4115,Z773,Z773⟩,Z1724,(R u121 Z2525 121),Z3545⟩⟩,⟨⟨⟨Z263,Z3823,Z263,Z263⟩,(R Z995 u28 28),(R u101 Z1941 101),Z2766⟩,⟨⟨(R u90 Z472 90),Z3950,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1184,Z2221,(R u121 Z2943 121)⟩,⟨⟨Z657,Z4059,Z657,Z657⟩,Z1516,Z2367,Z3353⟩,⟨⟨Z802,Z4133,Z802,Z802⟩,Z1757,Z2594,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z877,Z4156,Z877,Z877⟩,Z1840,Z2653⟩,⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1064,Z2051,Z2799⟩,⟨⟨(R u27 Z509 27),Z3974,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1228,Z2258,Z3198⟩,⟨⟨(R Z704 u94 94),Z4084,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1582,Z2409,Z3437⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u90 Z910 90),(R u37 Z1883 37),Z2683⟩,⟨⟨(R u71 Z366 71),Z3914,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1102,(R u58 Z2136 58),(R Z2858 u127 127)⟩,⟨⟨(R Z570 u28 28),Z3993,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R Z2299 u41 41) u61 61),Z3305⟩,⟨⟨(R u71 Z749 71),Z4100,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u92 Z1649 92),Z2471,Z3508⟩⟩,⟨⟨⟨Z156,Z3783,Z156,Z156⟩,Z970,(R u37 Z1909 37),(R u37 Z2716 37)⟩,⟨⟨Z436,(R Z3934 u60 60),Z436,Z436⟩,(R u71 Z1158 71),Z2170,Z2900⟩,⟨⟨Z628,Z4013,Z628,Z628⟩,(R (R Z1495 u94 94) u125 125),Z2343,Z3327⟩,⟨⟨Z777,Z4119,Z777,Z777⟩,Z1729,Z2541,Z3575⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3827,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u92 Z1011 92),(R u37 (R u7 Z1974 7) 37),Z2773⟩,⟨⟨(R u90 Z478 90),Z3954,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1194,Z2227,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z670,Z4063,Z670,Z670⟩,(R Z1526 u26 26),Z2371,Z3384⟩,⟨⟨Z810,(R Z4137 u60 60),Z810,Z810⟩,Z1761,(R (R Z2616 u49 49) u59 59),Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3670,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u90 Z895 90),(R Z4162 u60 60),(R u90 Z895 90),(R u90 Z895 90)⟩,Z1845,Z2660⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,Z1076,Z2059,Z2806⟩,⟨⟨Z523,Z3978,Z523,Z523⟩,Z1234,Z2262,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u7 Z716 7),Z4088,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1605 u91 91) u127 127),Z2435,Z3446⟩⟩,⟨⟨⟨Z87,Z3754,Z87,Z87⟩,Z921,(R u101 Z1891 101),Z2687⟩,⟨⟨(R u71 Z370 71),Z3921,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1121,Z2147,Z2875⟩,⟨⟨Z583,Z3997,Z583,Z583⟩,(R u92 (R u90 Z1431 90) 92),(R u101 Z2313 101),Z3309⟩,⟨⟨Z761,Z4106,Z761,Z761⟩,(R u37 (R u1 Z1666 1) 37),Z2483,Z3514⟩⟩,⟨⟨⟨Z161,Z3791,Z161,Z161⟩,Z976,(R u101 Z1933 101),(R u101 Z2736 101)⟩,⟨⟨Z447,Z3940,Z447,Z447⟩,(R u71 Z1169 71),(R (R Z2194 u41 41) u59 59),Z2908⟩,⟨⟨Z637,Z4051,Z637,Z637⟩,Z1502,Z2349,Z3332⟩,⟨⟨Z788,Z4123,Z788,Z788⟩,Z1749,Z2580,Z3589⟩⟩,⟨⟨⟨Z291,Z3831,Z291,Z291⟩,Z1028,(R u101 (R u71 Z2000 71) 101),Z2784⟩,⟨⟨(R u90 Z482 90),Z3958,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1199,Z2234,(R u121 Z3039 121)⟩,⟨⟨Z675,Z4068,Z675,Z675⟩,(R u63 Z1557 63),Z2375,Z3390⟩,⟨⟨(R u1 Z823 1),Z4142,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1773,Z2629,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
