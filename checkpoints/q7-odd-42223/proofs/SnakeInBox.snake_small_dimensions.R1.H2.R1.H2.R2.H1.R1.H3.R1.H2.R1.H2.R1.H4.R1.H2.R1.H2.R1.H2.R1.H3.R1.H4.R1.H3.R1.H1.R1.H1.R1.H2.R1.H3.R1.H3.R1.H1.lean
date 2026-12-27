import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2444493 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3342667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8264866511433774596240) (lf 126458199326806) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 876611) (lf 131407143297191)) (node (node (lf 1302673) (lf 3391869) (lf 1302673) (lf 1302673)) (lf 32438747504683) (lf 12544200349672429731860) (lf 140203773485287)) (node (node (lf 117108525670533) (lf 98966515908636) (lf 117108525670533) (lf 117108525670533)) (lf 1499191) (lf 6241869907) (lf 2056315)) (node (node (lf 87421711769747) (lf 12482895930) (lf 87421711769747) (lf 87421711769747)) (lf 12819325103) (lf 140202699612375) (lf 3244303))) (node (node (node (lf 4630814725) (lf 3277149) (lf 4630814725) (lf 4630814725)) (node (lf 29140078338083) (lf 16913399932) (lf 29140078338083) (lf 29140078338083)) (lf 7315497029) (lf 8255299691)) (node (node (lf 14026940553) (lf 12080021511) (lf 14026940553) (lf 14026940553)) (lf 11068532859376786243596) (lf 9002984002601856041108) (lf 1007715)) (node (node (lf 84023517546408279781031942) (lf 98967589650476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9076653869361651925158) (lf 53332555816989) (lf 2072701)) (node (node (lf 10478164980977407000588) (lf 14228676692) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12819308705) (lf 123709890961569) (lf 3195163))) (node (node (node (lf 581639) (lf 3359079) (lf 581639) (lf 581639)) (lf 12148056197) (lf 1712335) (lf 68726792429645)) (node (node (lf 7748434236364146507923) (lf 14362402902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1071961176664260774) (lf 9076770979996205891734) (lf 2056419)) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (lf 11584834533905444192282) (lf 139103053766869) (lf 1148555360443678942)) (node (node (lf 4228112407) (lf 14227767368) (lf 4228112407) (lf 4228112407)) (lf 46734143692805) (lf 15772459235) (lf 3522861))) (node (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (lf 15503581351) (lf 5704933395) (lf 139104127590605)) (node (node (lf 46732801187861) (lf 100065759117336) (lf 46732801187861) (lf 46732801187861)) (lf 12550824099) (lf 5973385289) (lf 974951)) (node (node (lf 119307280490633) (lf 12214362166) (lf 119307280490633) (lf 119307280490633)) (lf 1482925) (lf 9298167940976408625308) (lf 3326211)) (node (node (lf 10625756950164884652048) (lf 15435874383) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1035941177349128326) (lf 134706081079461) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 6644080675) (lf 125359358771296) (lf 6644080675) (lf 6644080675)) (lf 1679555) (lf 1108012517094375590)) (node (node (lf 1433759) (lf 3539325) (lf 1433759) (lf 1433759)) (lf 129204361732267) (lf 119311307530437) (lf 9372022478413690945710)) (node (node (lf 7822230220957885309074) (lf 13087506460) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11437260579116744491030) (lf 6107586587) (lf 8523833403)) (node (node (lf 120409073901723) (lf 123157785346106) (lf 120409073901723) (lf 120409073901723)) (lf 12819292319) (lf 9371954918371161129118) (lf 3358995))) (node (node (node (lf 13221568645) (lf 3293535) (lf 13221568645) (lf 13221568645)) (lf 55528894341157) (lf 15906513101) (lf 15906726115)) (node (node (lf 1543675923) (lf 12482723847) (lf 1543675923) (lf 1543675923)) (lf 1062944631225090188) (lf 52232641470487) (lf 811059)) (node (node (lf 100615985504407) (lf 13087637548) (lf 100615985504407) (lf 100615985504407)) (lf 9076653868811560468630) (lf 53332555767885) (lf 16980484317)) (node (node (lf 10537312397) (lf 15033983072) (lf 10537312397) (lf 10537312397)) (lf 565315) (lf 1013431976714764448) (lf 3522845))) (node (node (node (lf 1630343) (lf 3506535) (lf 1630343) (lf 1630343)) (lf 125906229436549) (lf 1712209) (lf 13429720636300764741676)) (node (node (lf 46730922074131) (lf 15301927012) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 53332287348821) (lf 1859763)) (node (node (lf 10330573015638421454868) (lf 12080185396) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11585104749883086422042) (lf 123709890928797) (lf 1148553160883421374)) (node (node (lf 12819112095) (lf 15435874376) (lf 12819112095) (lf 12819112095)) (lf 55531042021381) (lf 15772442787) (lf 3473717))) (node (node (node (lf 9887797121270329483268) (lf 3539315) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12416508069) (lf 14430150867) (lf 9298240007368015970476)) (node (node (lf 99516071190675) (lf 10201137176) (lf 99516071190675) (lf 99516071190675)) (lf 169328347856932) (lf 53332287234073) (lf 8523800663)) (node (node (lf 6789122479188201341064) (lf 13893025846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 2072749) (lf 53332690034719) (lf 3457285)) (node (node (lf 10805829785) (lf 16913129596) (lf 10805829785) (lf 10805829785)) (lf 57729259986953) (lf 1062975421309026468) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 139653010145376) (lf 11208532131) (lf 11208532131)) (lf 1925327) (lf 57731273498697)) (node (node (lf 2214731785) (lf 3441023) (lf 2214731785) (lf 2214731785)) (lf 1053944579064430763) (lf 121510599237829) (lf 132507124990160)) (node (node (lf 1237015) (lf 116558702215196) (lf 1237015) (lf 1237015)) (lf 11437512784544503480342) (lf 16846135515) (lf 16980599019)) (node (node (lf 981886983952621714) (lf 138550948364346) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911309487) (lf 106389051217826615441096736) (lf 3211543))) (node (node (node (lf 11074183301) (lf 3228003) (lf 11074183301) (lf 11074183301)) (lf 10773348923200854310916) (lf 15906611405) (lf 16846282987)) (node (node (lf 10134659219) (lf 589831) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 103367511432038939215052822) (lf 2056437)) (node (node (lf 118208171532435) (lf 116559775957036) (lf 118208171532435) (lf 118208171532435)) (lf 1515703) (lf 68725718556749) (lf 8523604031)) (node (node (lf 8117288054694580748428) (lf 1966147) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1614019) (lf 1859683) (lf 3457315))) (node (node (node (lf 40133852209157) (lf 3539307) (lf 40133852209157) (lf 40133852209157)) (lf 56628540137507) (lf 132506252353741) (lf 139104127639781)) (node (node (lf 15944596496389) (lf 1966215) (lf 15944596496389) (lf 15944596496389)) (lf 3959840803) (lf 6510288983) (lf 16980549845)) (node (node (lf 88520954929301) (lf 117659824472116) (lf 88520954929301) (lf 88520954929301)) (lf 1532077) (lf 139103053717709) (lf 211114689265760)) (node (node (lf 12819095703) (lf 14227767375) (lf 12819095703) (lf 12819095703)) (lf 954875284410613892) (lf 55531981545509) (lf 3408183))) (node (node (node (lf 918828891648401540) (lf 3424633) (lf 918828891648401540) (lf 918828891648401540)) (lf 101166211170440) (lf 14430134419) (lf 13503516619794991923246)) (node (node (lf 117110136283283) (lf 117657945423896) (lf 117110136283283) (lf 117110136283283)) (lf 169328347742228) (lf 119311441764505) (lf 7986667575)) (node (node (lf 7969822190145161576584) (lf 125356540198966) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16979959965) (lf 105785658228184424664121374) (lf 3522821)) (node (node (lf 123705863938201) (lf 123159530176596) (lf 123705863938201) (lf 123705863938201)) (lf 99135754527523827993837576) (lf 1892455) (lf 3375433)))) (node (node (node (node (lf 2483101701) (lf 3473751) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 139653278580836) (lf 15235080355) (lf 15235080355)) (lf 1053962173398220994) (lf 7449976939)) (node (node (lf 5436219409) (lf 10469212167) (lf 5436219409) (lf 5436219409)) (lf 59926403964965) (lf 121510330671253) (lf 1007735)) (node (node (lf 47832447000599) (lf 126454307012636) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 14967070875) (lf 17114816731)) (node (node (lf 51129237020685) (lf 647235) (lf 51129237020685) (lf 51129237020685)) (lf 140200551833759) (lf 123710025179345) (lf 3375385))) (node (node (node (lf 1105927) (lf 3424613) (lf 1105927) (lf 1105927)) (lf 125906229436579) (lf 663631) (lf 1941613)) (node (node (lf 10403111059) (lf 1695879) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 122609976631495) (lf 2056439)) (node (node (lf 7895918115861830975622) (lf 126455380754476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416622745) (lf 105180088500219139439820828) (lf 140204578824383)) (node (node (lf 6375612447) (lf 17046683715) (lf 6375612447) (lf 6375612447)) (lf 1613893) (lf 7181492323) (lf 3211559))) (node (node (node (lf 9731907717) (lf 3285391) (lf 9731907717) (lf 9731907717)) (lf 11745419427) (lf 1080978823360118928) (lf 132507057823917)) (node (node (lf 46730922074117) (lf 17046757502) (lf 46730922074117) (lf 46730922074117)) (lf 12148170899) (lf 5973401625) (lf 16443416757)) (node (node (lf 119307817394327) (lf 16107601972) (lf 119307817394327) (lf 119307817394327)) (lf 12550840477) (lf 8265136760400524181660) (lf 3252619)) (node (node (lf 1318945) (lf 15033172047) (lf 1318945) (lf 1318945)) (lf 56630687899719) (lf 13134550210374361710628) (lf 3522871))) (node (node (node (lf 647199) (lf 3539321) (lf 647199) (lf 647199)) (lf 12349390984) (lf 51132995625029) (lf 132507192090799)) (node (node (lf 99516071190661) (lf 16107372568) (lf 99516071190661) (lf 99516071190661)) (lf 12148056213) (lf 123159866687640) (lf 16577781975)) (node (node (lf 32437539397651) (lf 139650191573046) (lf 32437539397651) (lf 32437539397651)) (lf 34638576148511) (lf 123710025195679) (lf 3211529)) (node (node (lf 10805780625) (lf 138552693194836) (lf 10805780625) (lf 10805780625)) (lf 745549) (lf 108203214782563847118798918) (lf 3162443))))) (node (node (node (node (node (lf 1106053) (lf 3440973) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 16107880534) (lf 1335331) (lf 1335331)) (lf 876635) (lf 1108016365720846534)) (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (lf 58827026571307) (lf 12544182333624451366932) (lf 140203773485231)) (node (node (lf 117110136283269) (lf 100066027552796) (lf 117110136283269) (lf 117110136283269)) (lf 34638307680279) (lf 6241869851) (lf 8389615723)) (node (node (lf 120407194837147) (lf 13893058618) (lf 120407194837147) (lf 120407194837147)) (lf 12819325087) (lf 140202699612319) (lf 3260687))) (node (node (node (lf 78582687194285503361908741) (lf 3211615) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 55528357404707) (lf 17047617662) (lf 55528357404707) (lf 55528357404707)) (lf 100344827939109294114897932) (lf 7181459499)) (node (node (lf 14027071633) (lf 12080701492) (lf 14027071633) (lf 14027071633)) (lf 15906218155) (lf 9003002017000365523092) (lf 1007699)) (node (node (lf 87421443301523) (lf 100067101294636) (lf 87421443301523) (lf 87421443301523)) (lf 9076653869361651925142) (lf 68725718605909) (lf 8389615725)) (node (node (lf 10478164982626875768844) (lf 14362001475) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1515681) (lf 123709890896033) (lf 3244315))) (node (node (node (lf 1122439) (lf 3408231) (lf 1122439) (lf 1122439)) (lf 15369412773) (lf 1695943) (lf 68726792429613)) (node (node (lf 1220629) (lf 15033171975) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 9076798002144061472918) (lf 2056403)) (node (node (lf 18143619768341) (lf 102266661453876) (lf 18143619768341) (lf 18143619768341)) (lf 11585104751532957909034) (lf 121510733455517) (lf 1148555360443678910)) (node (node (lf 6375596055) (lf 14362001480) (lf 6375596055) (lf 6375596055)) (lf 55530236715013) (lf 15369789603) (lf 3375413))) (node (node (node (lf 24740957921293) (lf 3391859) (lf 24740957921293) (lf 24740957921293)) (lf 15503646887) (lf 6107619411) (lf 139104127590573)) (node (node (lf 46732801122309) (lf 102264782405656) (lf 46732801122309) (lf 46732801122309)) (lf 12550824083) (lf 48933972287513) (lf 974935)) (node (node (lf 119309428007061) (lf 13087719478) (lf 119309428007061) (lf 119309428007061)) (lf 1482909) (lf 1826911) (lf 3350935)) (node (node (lf 88521357631641) (lf 1966159) (lf 88521357631641) (lf 88521357631641)) (lf 48933166964805) (lf 130307497435301) (lf 3277119)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 126458870415456) (lf 2886000675) (lf 2886000675)) (lf 1794253) (lf 1108016365720617126)) (node (node (lf 927837191354318982) (lf 3359103) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204361715875) (lf 121510330785989) (lf 132507192107217)) (node (node (lf 7822230218758660702340) (lf 10469572636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11437512784544503578662) (lf 104576584825608357357961242) (lf 8255266875)) (node (node (lf 120409073868947) (lf 125356808634426) (lf 120409073868947) (lf 120409073868947)) (lf 17114325175) (lf 9371950412022486253726) (lf 3522835))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (lf 55528357404677) (lf 14832738501) (lf 16846266603)) (node (node (lf 1812111379) (lf 12483354682) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 103367511432038939215151174) (lf 679987)) (node (node (lf 118208171548823) (lf 11543314476) (lf 118208171548823) (lf 118208171548823)) (lf 12416639157) (lf 68725987057749) (lf 1139548161054703836)) (node (node (lf 121506572181645) (lf 15301640259) (lf 121506572181645) (lf 121506572181645)) (lf 581699) (lf 1013431976714698912) (lf 3178785))) (node (node (node (lf 1122313) (lf 3539303) (lf 1122313) (lf 1122313)) (lf 8412526040113556504708) (lf 53331750395977) (lf 132507057873125)) (node (node (lf 29139004465171) (lf 15435874311) (lf 29139004465171) (lf 29139004465171)) (lf 3557187603) (lf 48934106603593) (lf 1728691)) (node (node (lf 10330573011789929414664) (lf 12080242740) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12819325099) (lf 139103322218701) (lf 1040509)) (node (node (lf 14966595743) (lf 1966152) (lf 14966595743) (lf 14966595743)) (lf 97926681115943859833552900) (lf 1876069) (lf 3506485))) (node (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (lf 11208532105) (lf 14698586323) (lf 9298226494919463764140)) (node (node (lf 117108257235091) (lf 10201194520) (lf 117108257235091) (lf 117108257235091)) (lf 169328347856916) (lf 6510288921) (lf 8523800631)) (node (node (lf 7969714099905612644488) (lf 116560447045686) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 2072733) (lf 69825498701855) (lf 3482023)) (node (node (lf 123705863954585) (lf 17046683727) (lf 123705863954585) (lf 123705863954585)) (lf 44535120437257) (lf 1099004218327990436) (lf 3342661)))) (node (node (node (node (lf 1597603) (lf 3539285) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 126459138850916) (lf 12013838499) (lf 12013838499)) (lf 1794243) (lf 7047274569)) (node (node (lf 3288473609) (lf 3277185) (lf 3288473609) (lf 3288473609)) (lf 1053944579064422562) (lf 134705007239381) (lf 132507124990160)) (node (node (lf 30238247673875) (lf 117658213859356) (lf 30238247673875) (lf 30238247673875)) (lf 93696104730988573316399126) (lf 14832853147) (lf 16980599003)) (node (node (lf 1286173) (lf 139650460008506) (lf 1286173) (lf 1286173)) (lf 140200551866551) (lf 123710025212121) (lf 3227927))) (node (node (node (lf 13221666949) (lf 3342691) (lf 13221666949) (lf 13221666949)) (lf 11611185315) (lf 14832738445) (lf 16040943787)) (node (node (lf 10403094675) (lf 1105992) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 103367511432038389123694614) (lf 2007267)) (node (node (lf 118209782145171) (lf 117659287601196) (lf 118209782145171) (lf 118209782145171)) (lf 12416639129) (lf 51132995575837) (lf 69826438225983)) (node (node (lf 2214846491) (lf 1966275) (lf 2214846491) (lf 2214846491)) (lf 1630403) (lf 6913040483) (lf 3522851))) (node (node (node (lf 40133852274697) (lf 3178861) (lf 40133852274697) (lf 40133852274697)) (lf 56628540203047) (lf 132505178579089) (lf 139104127639725)) (node (node (lf 29139004497941) (lf 16912449543) (lf 29139004497941) (lf 29139004497941)) (lf 3959840787) (lf 53332287348761) (lf 16980549813)) (node (node (lf 84122774184073) (lf 123157382692916) (lf 84122774184073) (lf 84122774184073)) (lf 1532061) (lf 121510330736797) (lf 3162371)) (node (node (lf 14966579351) (lf 14228774996) (lf 14966579351) (lf 14966579351)) (lf 1026932878448541828) (lf 59930430971973) (lf 3424567))) (node (node (node (lf 918828892453732493) (lf 3449251) (lf 918828892453732493) (lf 918828892453732493)) (lf 12349391012) (lf 14698569875) (lf 13503584176538449985582)) (node (node (lf 86321931657349) (lf 123155503644696) (lf 86321931657349) (lf 86321931657349)) (lf 12148170917) (lf 123709622509721) (lf 17114783975)) (node (node (lf 7969822190145161560200) (lf 126456051843126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1135009372759752860) (lf 105785658223678075989245982) (lf 3547567)) (node (node (lf 10805813393) (lf 125358553464916) (lf 10805813393) (lf 10805813393)) (lf 99135754527527676485877768) (lf 61029942616103) (lf 3408201)))) (node (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 16108011622) (lf 12013887651) (lf 12013887651)) (lf 1679437) (lf 7315742819)) (node (node (lf 9731940489) (lf 10470088732) (lf 9731940489) (lf 9731940489)) (lf 59926403915789) (lf 9003002018649834406084) (lf 974947)) (node (node (lf 47832446984211) (lf 16107405340) (lf 47832446984211) (lf 47832446984211)) (lf 135802505322663) (lf 9224371956933029675162) (lf 17114816699)) (node (node (lf 10477894764999764770828) (lf 1597519) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 9371806279240076607646) (lf 123710025179297) (lf 3408153))) (node (node (node (lf 73735) (lf 3457381) (lf 73735) (lf 73735)) (lf 12148121765) (lf 647239) (lf 68726792478821)) (node (node (lf 12013723795) (lf 14227767303) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 9076798002144061571270) (lf 2023651)) (node (node (lf 7896026202252887867526) (lf 16107536428) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12416622745) (lf 123709890978005) (lf 140204310388959)) (node (node (lf 2080595991) (lf 17047249022) (lf 2080595991) (lf 2080595991)) (lf 46734412161093) (lf 6913024035) (lf 3227943))) (node (node (node (lf 10268778629) (lf 3309935) (lf 10268778629) (lf 10268778629)) (lf 12282290339) (lf 1728595) (lf 139104396091597)) (node (node (lf 46732801155093) (lf 85772107743256) (lf 46732801155093) (lf 46732801155093)) (lf 12550856883) (lf 53332287332425) (lf 1135041811574325428)) (node (node (lf 119307280507017) (lf 138550545711156) (lf 119307280507017) (lf 119307280507017)) (lf 16980074677) (lf 9298167940976811344028) (lf 3285391)) (node (node (lf 18144022470681) (lf 15034081376) (lf 18144022470681) (lf 18144022470681)) (lf 98530627489893313900199942) (lf 13134568224772871192612) (lf 3359035))) (node (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (lf 12349374600) (lf 46734814781461) (lf 140203907735783)) (node (node (lf 117108257235077) (lf 138548666662936) (lf 117108257235077) (lf 117108257235077)) (lf 16443154597) (lf 123159866671256) (lf 16577781943)) (node (node (lf 50031738724379) (lf 12482797626) (lf 50031738724379) (lf 50031738724379)) (lf 69823216705591) (lf 140202833862871) (lf 3195149)) (node (node (lf 123705863905425) (lf 139652204838996) (lf 123705863905425) (lf 123705863905425)) (lf 876621) (lf 108203214782563847118798886) (lf 3195211))))) (node (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 138552827412566) (lf 2617548835) (lf 2617548835)) (lf 12175328519692063703106) (lf 1108016365720846502)) (node (node (lf 1302663) (lf 3441021) (lf 1302663) (lf 1302663)) (lf 32438613270563) (lf 12544200349672429617172) (lf 140203773452463)) (node (node (lf 6641530511650192507012) (lf 102265050841116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 30239992635415) (lf 8255168603) (lf 8389615707)) (node (node (lf 120407060603027) (lf 116560715481146) (lf 120407060603027) (lf 120407060603027)) (lf 17114325179) (lf 140202699579551) (lf 3293455))) (node (node (node (lf 10000343173) (lf 3244383) (lf 10000343173) (lf 10000343173)) (node (lf 55528894275619) (lf 139654889193596) (lf 55528894275619) (lf 55528894275619)) (lf 14027432133) (lf 109412288176133265261609002)) (node (node (lf 936836693155217544) (lf 12214255623) (lf 936836693155217544) (lf 936836693155217544)) (lf 11611185293) (lf 9003002018649834291348) (lf 1007667)) (node (node (lf 100615582834835) (lf 102266124582956) (lf 100615582834835) (lf 100615582834835)) (lf 9076626847213796245654) (lf 51133398294557) (lf 1711436586065690716)) (node (node (lf 10805813397) (lf 14362894422) (lf 10805813397) (lf 10805813397)) (lf 12752191648) (lf 123709622460577) (lf 3326235))) (node (node (node (lf 1237127) (lf 3424615) (lf 1237127) (lf 1237127)) (lf 15369281669) (lf 1827023) (lf 59930162339885)) (node (node (lf 15944596496403) (lf 15033491552) (lf 15944596496403) (lf 15944596496403)) (lf 3691421747) (lf 9076798001593970114710) (lf 2056371)) (node (node (lf 13745439023113) (lf 12080144436) (lf 13745439023113) (lf 13745439023113)) (lf 11585104751532957909018) (lf 123709890928845) (lf 1148555360443547838)) (node (node (lf 6375858207) (lf 15033172040) (lf 6375858207) (lf 6375858207)) (lf 55531042086981) (lf 15772475619) (lf 3391797))) (node (node (node (lf 24740957888517) (lf 3424627) (lf 24740957888517) (lf 24740957888517)) (lf 127005338427555) (lf 5839151123) (lf 130307497500845)) (node (node (lf 83418980732527781374738436) (lf 10201096216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 6863008549520194945170) (lf 5973385241) (lf 974903)) (node (node (lf 119307817394313) (lf 12214403126) (lf 119307817394313) (lf 119307817394313)) (lf 2072757) (lf 53332690034775) (lf 3416479)) (node (node (lf 10805829789) (lf 1966287) (lf 10805829789) (lf 10805829789)) (lf 57729259987013) (lf 1099008066820260036) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 6644129827) (lf 16107962464) (lf 6644129827) (lf 6644129827)) (lf 1925325) (lf 9076870067985174806694)) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (lf 837765199746654370) (lf 121510330785941) (lf 132507124990160)) (node (node (lf 7822230220957683957892) (lf 10469629980) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437512784544503578646) (lf 14967087323) (lf 8255135803)) (node (node (lf 837756402579759250) (lf 126456320278586) (lf 837756402579759250) (lf 837756402579759250)) (lf 17114325167) (lf 1843297) (lf 3178773))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (lf 55528894275589) (lf 15906480325) (lf 15906726059)) (node (node (lf 1812127763) (lf 1105987) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 103367511432038939215151126) (lf 13651140118577370775602)) (node (node (lf 118209782161559) (lf 11543371820) (lf 118209782161559) (lf 118209782161559)) (lf 12416639157) (lf 53332555767837) (lf 2089087)) (node (node (lf 14832345237) (lf 15302418532) (lf 14832345237) (lf 14832345237)) (lf 680003) (lf 1013431976446263456) (lf 3244321))) (node (node (node (lf 13745036271621) (lf 3359083) (lf 13745036271621) (lf 13745036271621)) (lf 1368103) (lf 44535388905489) (lf 139104396091627)) (node (node (lf 46731190509587) (lf 15436144742) (lf 46731190509587) (lf 46731190509587)) (lf 3959873587) (lf 5973401685) (lf 9224480056518695862450)) (node (node (lf 10330573015638421454856) (lf 13893009460) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 9224227823600260169882) (lf 123709890863261) (lf 1040481)) (node (node (lf 10671579287) (lf 16912449608) (lf 10671579287) (lf 10671579287)) (lf 125908377247941) (lf 59930430972003) (lf 3522869))) (node (node (node (lf 112711552868493) (lf 3375481) (lf 112711552868493) (lf 112711552868493)) (lf 12416508041) (lf 14295916691) (lf 1957999)) (node (node (lf 99516339626131) (lf 13892780056) (lf 99516339626131) (lf 99516339626131)) (lf 1387137825643986964) (lf 5973286937) (lf 7986798679)) (node (node (lf 7969822190145161576596) (lf 117659958689846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16980025517) (lf 69825364418591) (lf 3490053)) (node (node (lf 15100813471) (lf 17047347326) (lf 15100813471) (lf 15100813471)) (lf 57729259970569) (lf 9003074083391570215076) (lf 3211591)))) (node (node (node (node (lf 873787397950718084) (lf 3359063) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 16107995236) (lf 11476983971) (lf 11476983971)) (lf 1925315) (lf 7047258185)) (node (node (lf 5435957257) (lf 10200743943) (lf 5435957257) (lf 5435957257)) (lf 1417261) (lf 121510599237781) (lf 16175186128)) (node (node (lf 47830433718291) (lf 123155772080156) (lf 47830433718291) (lf 47830433718291)) (lf 105015642841255) (lf 14967070931) (lf 16980598971)) (node (node (lf 15944730714125) (lf 589891) (lf 15944730714125) (lf 15944730714125)) (lf 140200551866527) (lf 123710025212113) (lf 3293463))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (lf 12148056227) (lf 15906480269) (lf 16846250155)) (node (node (lf 12013707411) (lf 647175) (lf 12013707411) (lf 12013707411)) (lf 11745452199) (lf 122610110881991) (lf 2007251)) (node (node (lf 118209782210711) (lf 123156845821996) (lf 118209782210711) (lf 118209782210711)) (lf 12416639129) (lf 68725718556701) (lf 115457101795695841518534718)) (node (node (lf 2214846487) (lf 16912449603) (lf 2214846487) (lf 2214846487)) (lf 1728707) (lf 7181475939) (lf 3178789))) (node (node (node (lf 9739988966106397196292) (lf 3211631) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10846928735012479320070) (lf 132506252353681) (lf 139104396091621)) (node (node (lf 46731190542357) (lf 16912539772) (lf 46731190542357) (lf 46731190542357)) (lf 12282405043) (lf 5973401673) (lf 16443547861)) (node (node (lf 119307280507029) (lf 125356405981236) (lf 119307280507029) (lf 119307280507029)) (lf 2072763) (lf 139103053717661) (lf 3195139)) (node (node (lf 14966841503) (lf 14362001487) (lf 14966841503) (lf 14966841503)) (lf 8412670172895966150788) (lf 13134568226422340206660) (lf 3473719))) (node (node (node (lf 918828892453707908) (lf 3473785) (lf 918828892453707908) (lf 918828892453707908)) (lf 11141415048) (lf 8043744303020015894674) (lf 132507192090855)) (node (node (lf 99516339658901) (lf 125354526933016) (lf 99516339658901) (lf 99516339658901)) (lf 12148170901) (lf 123709622493337) (lf 17114783959)) (node (node (lf 1269787) (lf 16107618358) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 123710025195735) (lf 3383707)) (node (node (lf 123705863938193) (lf 126458065109076) (lf 123705863938193) (lf 123705863938193)) (lf 99135754527527676485861384) (lf 57731273252903) (lf 3457353)))) (node (node (node (node (lf 2483200005) (lf 3539287) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 138553901154406) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6241787981) (lf 7315742763)) (node (node (lf 14026940557) (lf 11543085063) (lf 14026940557) (lf 14026940557)) (lf 11068532859376786292748) (lf 8117540287063797563540) (lf 974931)) (node (node (lf 47832447049751) (lf 138548935098396) (lf 47832447049751) (lf 47832447049751)) (lf 135802505322647) (lf 1810525) (lf 16846250171)) (node (node (lf 10478164982626875818004) (lf 1695939) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1564857) (lf 123710025113761) (lf 3490073))) (node (node (node (lf 188423) (lf 3506533) (lf 188423) (lf 188423)) (lf 11611185285) (lf 778319) (lf 59930565189677)) (node (node (lf 14161207443) (lf 14228185172) (lf 14161207443) (lf 14161207443)) (lf 16040452263) (lf 8191327264458147414166) (lf 2023635)) (node (node (lf 7896026205551489900678) (lf 138550008840236) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1515673) (lf 139103322218715) (lf 140204310388927)) (node (node (lf 4228112411) (lf 647240) (lf 4228112411) (lf 4228112411)) (lf 55530505183301) (lf 106993846205060452603936802) (lf 3309863))) (node (node (node (lf 10268844169) (lf 3342703) (lf 10268844169) (lf 10268844169)) (lf 15503515811) (lf 5839167571) (lf 139104396091565)) (node (node (lf 29139004465157) (lf 94568200896536) (lf 29139004465157) (lf 29139004465157)) (lf 12282388643) (lf 6510288981) (lf 2023543)) (node (node (lf 88520954912905) (lf 139650057355316) (lf 88520954912905) (lf 88520954912905)) (lf 16980074669) (lf 9298167940976811278492) (lf 3293443)) (node (node (lf 18143888220177) (lf 15301640271) (lf 18143888220177) (lf 18143888220177)) (lf 98531217785703672605851654) (lf 13134568226422339960868) (lf 3391803))) (node (node (node (lf 9961593105864873607174) (lf 3219847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1400875) (lf 51132995510293) (lf 132507192058031)) (node (node (lf 117110136316053) (lf 139648178307096) (lf 117110136316053) (lf 117110136316053)) (lf 16443154581) (lf 1794139) (lf 16577650871)) (node (node (lf 10404368998033204142098) (lf 13087752250) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11732696719070832476190) (lf 123710025162911) (lf 3162383)) (node (node (lf 15100813465) (lf 123159664394326) (lf 15100813465) (lf 15100813465)) (lf 745551) (lf 108203214755541699262988326) (lf 3244363))))) (node (node (node (node (node (lf 1335429) (lf 3342675) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 139652339056726) (lf 2885984291) (lf 2885984291)) (lf 1695949) (lf 1071983720075411622)) (node (node (lf 1433735) (lf 3473789) (lf 1433735) (lf 1433735)) (lf 58827831877675) (lf 121510599237843) (lf 8855513644349823500462)) (node (node (lf 7822122132367603810436) (lf 10469531676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 34638307581975) (lf 6376087579) (lf 8389615675)) (node (node (lf 120407194820755) (lf 117660227125306) (lf 120407194820755) (lf 120407194820755)) (lf 12819292335) (lf 8265145767599913156766) (lf 3326223))) (node (node (node (lf 11074084997) (lf 3277151) (lf 11074084997) (lf 11074084997)) (lf 29140078338053) (lf 14832771277) (lf 16040960235)) (node (node (lf 1204243) (lf 12214919222) (lf 1204243) (lf 1204243)) (lf 15906218125) (lf 1761367) (lf 811091)) (node (node (lf 118207768879251) (lf 11543273516) (lf 118207768879251) (lf 118207768879251)) (lf 9076653869361651826838) (lf 68725718605853) (lf 16980549869)) (node (node (lf 14832378013) (lf 15033172035) (lf 14832378013) (lf 14832378013)) (lf 1597507) (lf 1013431976714764496) (lf 3490077))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (lf 125905692565637) (lf 1958095) (lf 68726792233005)) (node (node (lf 29138736029715) (lf 15301640199) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 1777753) (lf 1859795)) (node (node (lf 18143619751945) (lf 13087703092) (lf 18143619751945) (lf 18143619751945)) (lf 11585104751532957843482) (lf 139103322218709) (lf 1148555359906676926)) (node (node (lf 10805829783) (lf 15301640264) (lf 10805829783) (lf 10805829783)) (lf 46734412128261) (lf 15504007331) (lf 3424565))) (node (node (node (lf 42334217805837) (lf 3506547) (lf 42334217805837) (lf 42334217805837)) (lf 8486322024707295297670) (lf 102157552558725185994768402) (lf 139104127393965)) (node (node (lf 86321931657363) (lf 13087473688) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 6510288969) (lf 8523800679)) (node (node (lf 119309428007049) (lf 12214460470) (lf 119309428007049) (lf 119309428007049)) (lf 1417373) (lf 69825498701915) (lf 3449251)) (node (node (lf 123705863954589) (lf 16912449615) (lf 123705863954589) (lf 123705863954589)) (lf 40136939708425) (lf 1099008066820260004) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 87650737709102135901454371) (lf 138553498501216) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1794255) (lf 7047274597)) (node (node (lf 1140957193) (lf 3408255) (lf 1140957193) (lf 1140957193)) (lf 1053937981860438178) (lf 117112149942421) (lf 16175186156)) (node (node (lf 7822230220957885309060) (lf 13892812828) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11437512780695877238806) (lf 14832853203) (lf 17114833147)) (node (node (lf 981886983952629915) (lf 16107651130) (lf 981886983952629915) (lf 981886983952629915)) (lf 17114325151) (lf 53332690051105) (lf 3162391))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (lf 10773132750418740527108) (lf 13758931085) (lf 16040943843)) (node (node (lf 82814444134824463330082835) (lf 1597575) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243495) (lf 103367511405016791359471638) (lf 2023669)) (node (node (lf 100615985488019) (lf 13892943916) (lf 100615985488019) (lf 100615985488019)) (lf 101717107974297) (lf 53332555702301) (lf 8523735135)) (node (node (lf 14832345229) (lf 15436636262) (lf 14832345229) (lf 14832345229)) (lf 811075) (lf 1013430876934635680) (lf 3359011))) (node (node (node (lf 40133315338245) (lf 3441003) (lf 40133315338245) (lf 40133315338245)) (lf 30239724199971) (lf 53331750363153) (lf 132507057873069)) (node (node (lf 46732801122323) (lf 1966087) (lf 46732801122323) (lf 46732801122323)) (lf 3691405331) (lf 48934106603545) (lf 16980549861)) (node (node (lf 10330573015638421438472) (lf 116560312827956) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1532085) (lf 139103322218653) (lf 1024097)) (node (node (lf 12819095707) (lf 17046683720) (lf 12819095707) (lf 12819095707)) (lf 125908377182341) (lf 57731139264581) (lf 3359031))) (node (node (node (lf 918820095555379332) (lf 3408249) (lf 918820095555379332) (lf 918820095555379332)) (lf 12416491657) (lf 14698602707) (lf 61030076833839)) (node (node (lf 117108525670547) (lf 116558433779736) (lf 117108525670547) (lf 117108525670547)) (lf 1387137825643986964) (lf 123709622509781) (lf 7986798647)) (node (node (lf 7969822186296669536392) (lf 123157516910646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16980025501) (lf 105784551419033653416149022) (lf 3514795)) (node (node (lf 10805813401) (lf 117661971955796) (lf 10805813401) (lf 10805813401)) (lf 99135754527527676485877828) (lf 1099008066820014244) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 138553766936676) (lf 12013854883) (lf 12013854883)) (lf 1925339) (lf 1925227)) (node (node (lf 5436088337) (lf 10201653272) (lf 5436088337) (lf 5436088337)) (lf 24741897609229) (lf 119311307415701) (lf 16175169744)) (node (node (lf 30238650343447) (lf 125354795368476) (lf 30238650343447) (lf 30238650343447)) (lf 105015642841239) (lf 16846151899) (lf 17114816747)) (node (node (lf 51129237069845) (lf 1597512) (lf 51129237069845) (lf 51129237069845)) (lf 140200551833775) (lf 123710025212065) (lf 3326231))) (node (node (node (lf 7231862348606289805445) (lf 3391845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15369281699) (lf 8707854109071898083468) (lf 9224444023324234498218)) (node (node (lf 14161191059) (lf 1105999) (lf 14161191059) (lf 14161191059)) (lf 12819226795) (lf 122610110881943) (lf 2007219)) (node (node (lf 6715326495144419672198) (lf 125355869110316) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1515701) (lf 68725718491165) (lf 140204578824415)) (node (node (lf 4228128799) (lf 16913031292) (lf 4228128799) (lf 4228128799)) (lf 1859779) (lf 6778806307) (lf 3227941))) (node (node (node (lf 9740205138888510980100) (lf 3244399) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 10847144907794593103878) (lf 1008921229322190992) (lf 132507057823949)) (node (node (lf 29138736029701) (lf 17046683655) (lf 29138736029701) (lf 29138736029701)) (lf 12148170915) (lf 48934106505241) (lf 16443547829)) (node (node (lf 88520954929289) (lf 126455917625396) (lf 88520954929289) (lf 88520954929289)) (lf 12550840493) (lf 9298167940976811344076) (lf 3227907)) (node (node (lf 8191210140627843104918) (lf 14362992726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1630279) (lf 13134568226422340206628) (lf 3506487))) (node (node (node (lf 647185) (lf 3506553) (lf 647185) (lf 647185)) (lf 101166211170440) (lf 1744981) (lf 140203907735787)) (node (node (lf 117108525703317) (lf 126454038577176) (lf 117108525703317) (lf 117108525703317)) (lf 12416622741) (lf 119311374647448) (lf 17114783927)) (node (node (lf 32437673631771) (lf 138550679928886) (lf 32437673631771) (lf 32437673631771)) (lf 34638576148527) (lf 140202833862875) (lf 3178761)) (node (node (lf 15100813469) (lf 16107864148) (lf 15100813469) (lf 15100813469)) (lf 647245) (lf 56631493189671) (lf 3490121)))) (node (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 6241755205) (lf 7449960547)) (node (node (lf 10805715081) (lf 11543830572) (lf 10805715081) (lf 10805715081)) (lf 11068532857727317475340) (lf 9003002018649834406036) (lf 974899)) (node (node (lf 84023517438318590189256710) (lf 139648446742556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7010591510958326464662) (lf 53332555817045) (lf 16846119099)) (node (node (lf 10478164982626875817996) (lf 14227767363) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1564833) (lf 123709890961617) (lf 3522841))) (node (node (node (lf 319495) (lf 3539301) (lf 319495) (lf 319495)) (lf 15369347237) (lf 909391) (lf 68726792478765)) (node (node (lf 12013756563) (lf 14362001415) (lf 12013756563) (lf 12013756563)) (lf 16040583343) (lf 9076798002144061571222) (lf 2023603)) (node (node (lf 7896026205551422750854) (lf 139649520484396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1531963) (lf 123709890977949) (lf 140203773386943)) (node (node (lf 6375596059) (lf 1695816) (lf 6375596059) (lf 6375596059)) (lf 55531042054213) (lf 15504023779) (lf 3326247))) (node (node (node (lf 684626317392527492) (lf 3482023) (lf 684626317392527492) (lf 684626317392527492)) (lf 12282355879) (lf 6107603027) (lf 132507057627309)) (node (node (lf 46731190509573) (lf 98966247473176) (lf 46731190509573) (lf 46731190509573)) (lf 12282388627) (lf 53332287332377) (lf 1040503)) (node (node (lf 119307817394325) (lf 102266795671606) (lf 119307817394325) (lf 119307817394325)) (lf 16980074653) (lf 9298154428528259072156) (lf 3318163)) (node (node (lf 53328528777241) (lf 15302516836) (lf 53328528777241) (lf 53328528777241)) (lf 963883583311200390) (lf 130307497681061) (lf 3440955))) (node (node (node (lf 1187975) (lf 3375485) (lf 1187975) (lf 1187975)) (lf 25841543503907) (lf 12544200349672429731908) (lf 140203907735727)) (node (node (lf 99516339626117) (lf 94568469331996) (lf 99516339626117) (lf 99516339626117)) (lf 9002839869819446395028) (lf 6376104027) (lf 206716105719896)) (node (node (lf 10404369013426501148690) (lf 12482838586) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819325111) (lf 140202833862815) (lf 3211535)) (node (node (lf 15100813457) (lf 125358687682646) (lf 15100813457) (lf 15100813457)) (lf 876623) (lf 108203214782563847118569510) (lf 3260747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x289e4f784d113e1 0x28a626884eb11e1 0x28ae4fe84d51389 0x28ac26884e71385) (w 0x12b4355830c9457 0x105620a8014945b 0x2614517c3bf08fd 0x9e2518c97f1316)) (q (w 0x98c4e44a3384c6 0x1c6420c4a358c1e 0x1d3c4e64a378e2e 0x28ee44187c49473) (w 0xe3c0454a3d90de 0x2906441886e947f 0x11540454a439102 0x26fc3a789c5071e))) (q (q (w 0x28413a4a459166 0x43b18760948f 0x292622a86948ec3 0x99a525c7670f8d) (w 0x293613c827b0422 0x293e22a81ff0b59 0x157a528c4c71456 0x21bc37f4a53882e)) (q (w 0x220452bc76514ab 0x291434a4a598e4a 0x2522522c747071a 0x5a4061836505d6) (w 0x23a419e81f900ba 0x1f1418681110232 0x21bc3ba87650f9e 0x294416686ff10da)))) (q (q (q (w 0xe341c2808b12fe 0x1b7445989bf071e 0x1bd44e1874706ea 0x27343a086f712ca) (w 0x151c3954775948a 0x1d5c43587fc94a3 0x1a3a52dc001080a 0x183c4e38a5d8caa)) (q (w 0x272452289cd0eea 0x10623bac7410de6 0x202a522c53d0a96 0x109c34b4a5f9106) (w 0x298e088830c94c3 0x154420c4a65898a 0xb141754a678a82 0x29ae23784c494d3))) (q (q (w 0x21bc3b287c505d5 0x20ea537c6ff14db 0x29ce3e48a7190be 0x43acc7590ead) (w 0x1d5443e877e94eb 0x5dc53bc00100fa 0x68c0ce806502f2 0x9ec050869694f3)) (q (w 0x1f3a53ec24314f7 0x22344204a7f911a 0x21b2540c8351083 0x11542d54a8394fe) (w 0x2a1e12182fe950b 0xbaa440c8831101 0x1dbc4084a89858e 0x2a3652588849517))))) (q (q (q (q (w 0x9e2547c38b0e89 0x19642f34a9180ba 0x22c02e8a4c9527 0x21e2526c33d071e) (w 0x2a563e686ff0ee6 0x22a54bc6390e49 0x99a54cc1ed03fe 0x8a41744a9b842a)) (q (w 0x7a40fc808a953b 0x1f43b18786953f 0x1df443d87768f0f 0x532550c07d00ae) (w 0xe92551c1d90096 0x2a7c1d24aa583d2 0x1ab2553c339153f 0xe2c5264aa990c2))) (q (q (w 0x26fc19e8a9f1557 0x11b424f49bf9166 0x19ec4df4a9f81d6 0x1f2a3bac7750cfe) (w 0x220c3cd49bf9516 0x52c557c7c5155b 0x2ace34585aa9563 0x1f3255ac4690975)) (q (w 0x13644e14ab78ee6 0x153429f84189573 0x2af60e7851a9577 0x1f4a40bc873102d) (w 0x2e409b4abf90e6 0x21044364ac1839a 0x2b162df86049587 0x2242563c87310e1)))) (q (q (q (w 0x222a564c84510e6 0x1dcc3ec488b911a 0x211643988448fb3 0x20b2565c4690981) (w 0x151c24f482d905e 0x2b3e1bd8964959b 0x122636384890bd5 0xc8419281d10271)) (q (w 0x1dfc43e87fa95a3 0x1e62569c07d080a 0x17aa56ac7cf111a 0x1b242f54ad78b86) (w 0x1e3e43d878e95b3 0x2b6e36986d913f1 0x282256ec4dd0909 0x22ac00a4adf83fa))) (q (q (w 0x21cc41c4ae192fa 0x2b8e23680c09073 0x22a572c0eb0029 0x1762573c8bd13a6) (w 0x1ab2574c5b30c1e 0x268400a4aeb88ba 0x2bb611d89369343 0x120c577ca5f10dd)) (q (w 0x2bce19e827095e3 0x1bfa56ec52d15b9 0x2bde2428af595de 0x1c923d0c87d0f41) (w 0x1bd425f4af98a6a 0x2bf622e848295f7 0x2b942504aff899a 0x2b9636a86c70b86)))))) (q (q (q (q (q (w 0x1e52580c1fd02d5 0x11ac24f475f8ebe 0x9e4108824a8f2b 0x220c41b4b0384f6) (w 0x29065208836960b 0x9e23d4c7730f51 0xe1c18f4b0784be 0x96c16e831e9613)) (q (w 0x2c3635f83269617 0x97c584cb09070e 0x20ec42f880e961f 0x2c4e1c1808a9623) (w 0x2c5637282c50615 0x1d0a539ca730bb1 0xbb258bc38b0dee 0x9641384b19858a))) (q (q (w 0x2c7612c82749637 0x176258fc85f110d 0x1c6c1a64b219502 0x2c9633d87429647) (w 0x22a593c70f0e55 0x10ac3954b298cfe 0x197434b4b2b885a 0x2cbe28e872a965b)) (q (w 0x1792598c6550bcd 0x26fc1774b338b7e 0x2cde11f827a966b 0xc9259cc25f0115) (w 0xdfc1914b3b84b6 0x9e4108827a967b 0x28fe1c68a3e8423 0x2cfe38887130831)))) (q (q (q (w 0xc8a5a0c6c7093d 0xe045894b438726 0x1d8e3b188009627 0x2d162bd86f50e89) (w 0x1e9a5a3c6f70645 0x1fec20247a78ede 0x2d2e2e185e69693 0xd125a6c6fd0645)) (q (w 0xaec13c4b4f86f6 0x2d4e0fb83a496a3 0x2d56375837b0619 0x2214406c8731019) (w 0x2d6615e827896af 0xd0a5adc67f0d29 0x1aac2414b5d8e12 0x2d7e06d84e305d6))) (q (q (w 0x2d861f8809507dd 0x17525b1c45d0959 0x63230cc6190c3e 0x94453b4b65839e) (w 0xc34185811b04a6 0x2da62d985d696cf 0x151446d84e51221 0x11442d685a703fa)) (q (w 0x11542d64b6b898e 0xe3c527808a96db 0x28dc3a087450cfe 0x243c484889b16d6) (w 0x1bd42bd891b098e 0x2dae32d8418949f 0x293c48a84e71215 0x1cac3268b6a949f))))) (q (q (q (q (w 0xe925b5c6d10a8e 0x13544854b6f867a 0x293e37f8a4f1226 0x242a5b8c4e11215) (w 0x16a40fe88db09da 0x131c5b889110a8e 0x1094388841896e3 0x7f424d8b6b0b5e)) (q (w 0x1b442a384690aea 0x13b4488891311b6 0x243c48484e109aa 0x24744858b71098e) (w 0x1d343a589151236 0x293e37f8a4f123e 0x246c33d838b0e91 0x1b7c48f86dd0af6))) (q (q (w 0x1b8c48986e11232 0x2dae52786e51206 0xe2c592c70f1649 0x24543a7891d1236) (w 0x247c48c890316d6 0x1b7436f86e10dca 0xe2c3a14a4f949e 0x245c30a890a96d7)) (q (w 0x242a5b8c68f0caa 0x2dc433d89190c26 0x2dc43a6891e96e3 0x1b043a14b71949e) (w 0x2dd63a7891c96e7 0x98c3024b7196e2 0x3ec2504b778cf6 0x2dc65b8891a96f3)))) (q (q (q (w 0x2dee32585c10bc9 0x1d025bec2370bcd 0x17143014b7f8aee 0x19343464b818cea) (w 0x2e1632586969707 0x2ca60f681ff1651 0xa325c1c6771705 0x9741308385047e)) (q (w 0x18143a186370bce 0x1c3c2df86810ca2 0x19ec34a4b878d9e 0x4ec007828e9713) (w 0xcdc1b981d7069a 0xe9428986bf0dee 0x7b41c785ab0e8a 0x1d2c48e413b8aee))) (q (q (w 0x1a5c48f86551717 0x185448b891b1712 0x293c48586131232 0x2e3e09584be971b) (w 0xf7a5c8c57b0e81 0x28dc30187410af6 0x1caa5c9c67b0de6 0x19d452284190e26)) (q (w 0x247436786550d1e 0x11445c9891f0e96 0x185448b85bf171a 0x242c48d86131232) (w 0x243c5278b71122a 0x17aa527c89b1212 0x2dc636a8245079e 0x1e325c6c46b0945))))))) (q (q (q (q (q (q (w 0x4072875310f6 0x1e0c42c87e281cb 0x1f8e0fc8b6e8f1b 0xbc25cac88d1029) (w 0x15045c64b9781b6 0x2e6e51e82e89733 0x123c1e84b9d949e 0x1b9427386fe973f)) (q (w 0x2e8e09683249743 0x17ac216802907a1 0x2dc412282770bce 0x2df62df8b7c974b) (w 0x2e9e39286a10bad 0x1d9c3b588851076 0x1caa3b3c7c70f92 0x1b3c36085c1148a))) (q (q (w 0x1e76417879c948b 0x2ea615a82150525 0x1d6e202875b0ffd 0x96c19047ff9042) (w 0x2eae0ab82709043 0x1a5a5d6c36b123d 0x184c37f4baf8cb6 0x2ece37084e11763)) (q (w 0x17945dac4250d2d 0x185450c8a230cc2 0x27b459f86c10d62 0x17925dbc70f1376) (w 0xefc5dcca190cc2 0x1bfc34e84830772 0x20444e784e1176e 0x1f2c3b2876f10de)))) (q (q (q (w 0x247c07082eb0f8a 0x27b459f86c10d62 0x1c544c982c71376 0x120a3b7c70f12ba) (w 0x1b8450f4bbb81b6 0x1dbe1b5876e977b 0x2bf25dfc3bf0909 0x158c2c84bc1877e)) (q (w 0x2f1626d8bbe9787 0x2f1e2ec86a70905 0x247a5e4c52d1789 0x5225e5c93f06e2) (w 0x2234430458f8b1e 0x1bb42418aeb1012 0x1752430c5b308ba 0x2ab44054aeb8b66))) (q (q (w 0x202c41b8bc6955b 0x2f1e37286fe906f 0x25e25e6c7fd0809 0xd943b74bcf8dca) (w 0x2f4609983248edf 0x1a742ec8b110905 0x1d9443786ff0d36 0x2bbc2404837906e)) (q (w 0x2bbe371845d0dfe 0x1bfa5e9c2630641 0x2a0c37f4bd590da 0x2f6609380c097af) (w 0x2f6e2d784250935 0x2f7636186b109ea 0x1ac424d81630945 0x1ac45ed41638d86))))) (q (q (q (q (w 0x77c5d64bdb8d86 0x1ac430a8bb897bf 0x26ec4f68b3f0d82 0x2a244ae4bb98e1e) (w 0x29ba5f0c0c305ee 0x2ee419b895d058e 0x13bc4e78a070dc6 0x30c47e8bdf1422)) (q (w 0x126c2518163098e 0x1c544c986c30d62 0x26ec3b789fb14ce 0x2ee638789ed0e22) (w 0x23f45d0833512f1 0x28443b28bdf10de 0x125c5f085af0f8a 0x27b421281d914ce))) (q (q (w 0x28644e786151376 0x8a45e54be1879a 0x1f1417582e901a6 0xcc44bc4bcb858e) (w 0x1d9443786ff0dca 0x131c19e88fd1796 0x264c3618be1093e 0x1ac43888a670e2a)) (q (w 0xf3450c89cf0c2a 0x2cfc3b789fb1772 0x2ee638789bb13da 0x2ee45f0c36512b9) (w 0x2edc37f4bb98e1e 0xbac3e2876510de 0x247c4ae80d3058e 0x131c4c9836b06ca)))) (q (q (q (w 0x13bc50386e3139e 0x2f7c50881d917b6 0x2cfc3b789fb14ce 0x1c4438a89bb13da) (w 0x2e6c37f4bdf8e1e 0x2f8e34b8a229737 0x2e6a5f2c3750749 0xda449f8be78452)) (q (w 0x281c50c8bb70dc6 0x131c27883cd139e 0x299c361849f0946 0x26ec4f68b3f058e) (w 0x1ac438887151326 0x1dbc4fd8bdf11fa 0x10945f14be98e1e 0x55459d4beb885a))) (q (q (w 0x3ac00a86c50d72 0x55646c89bb01f6 0x25e40aa8beb0935 0x2fa435886c31742) (w 0x23f45ee8a111772 0x1c4453381d917be 0x27b459f876f13f6 0x29b259dc70f1376)) (q (w 0x30c59d8a6d858e 0x2edc38a899317d2 0x1c3c5f0870f139e 0x2ee60fe8bdc9677) (w 0x281c1dc84f10935 0x2e6c34d86e30bb2 0xba43e4876b1076 0x128a5eec6c30d62)))))) (q (q (q (q (q (w 0x1b0c358849b02aa 0x2f7e2d985f882ab 0x2574163822917b9 0x2edc38a899306ca) (w 0x299c5dc8a1109ce 0xda449f89cf0e22 0x27b459f876f13f6 0x2e825eec70f1376)) (q (w 0x554061897914da 0x28641e684a302c6 0x2edc5dc8a1117ba 0x1ac44e7836512ba) (w 0x2cfc38a89930d86 0x26ec3b789fb14ce 0x55638789ed0e22 0x58e33083cd0bc9))) (q (q (w 0x25e4536c3311465 0x1bfc37086e5143e 0x1e6c0a7804b10de 0xb1c17587c50eca) (w 0x23f427587151326 0x2cee59d870f02aa 0x2eb25dcc615139d 0x273c5db8b3b01a6)) (q (w 0x2f84387815511fa 0x1dfc03e4b3b8e1e 0x1dce3b9879e8eff 0x281c5db86e314dd) (w 0x27ec26384ef139e 0xb1c59d8a110ede 0xd944ae87151326 0x2cb449f479f8e1e)))) (q (q (q (w 0x1a6c2ec82291446 0x1dac437883b0dfe 0xbac3e287c90eca 0xb1c47e84ed176e) (w 0x273c4ae87151326 0xd9424d84250772 0x1ac459f871114ce 0x27b44dd86c302aa)) (q (w 0x1dbc4fd80c30f3e 0x295c5e547658e1e 0x273c5038bb70dc6 0x1d9424f84c709de) (w 0x1b0c358836512ba 0x27ec53387151326 0x27b438889bb0ede 0x2cec508815511fa))) (q (q (w 0x58c50c41558e1e 0x2cfc36086b102aa 0x27b44dd876f13f6 0x2c7c41d41558e1e) (w 0x17e4336869282c7 0x1dae1ec85fc8ecb 0x1e7e08c86f10619 0x120252bc25b15a1)) (q (w 0x1202533c72516ae 0xefc5754ad18d56 0x2c7e126832495d7 0x2cb608b811314ed) (w 0x120259dc2c505d1 0x16ec52d4b3f8d46 0x58c2eb4bb78b72 0x58e35286a90e4a))))) (q (q (q (q (w 0x12925e5c6b90641 0x53a24ec49d0d6a 0x1b2c25044a581b6 0x1c925eec6d905fe) (w 0x20ec28e885f110e 0x221e2a0851a9077 0x126a5f0c0d305d5 0xb141874be98d7a)) (q (w 0x53c55782ea97d7 0x2fbe26f80db17db 0x2fb2400c8010809 0x18cc3494bf181a6) (w 0xbac4df848097e7 0x940ae805e97eb 0x18e45f14bf7813e 0x2c3a5f1c7070e4a))) (q (q (w 0x196c3954b0f8662 0x1bcc2e386cc97f3 0x1bcc33d860297f7 0x2ffe08884ae97fb) (w 0x2600c1190295 0x12aa601c87b0ea6 0xbba2b2c4630aca 0x19f43024c05858e)) (q (w 0x301e35786b304c2 0x1a22147c633051d 0x28da319c5bf0b82 0x25c2604c71b12fa) (w 0x1aec35786f70bce 0xe3c455808a9817 0x1d043a2867f070a 0xe92605cc091816)))) (q (q (q (w 0x25e45898c0d8662 0x165460588d91326 0x110422a85a308a2 0x2d8c5014c0b8d2e) (w 0xc8c2b1857b0222 0x1c6c37b83310e8a 0x263c4ba8a2306fe 0x223440a874b1816)) (q (w 0x299c24086391012 0x1aac162821f0452 0x2a24161869f0d4a 0x205628e82eb05e2) (w 0x16542bd86971405 0x303e2df8bfc9817 0xf7c4e186131402 0x27fc4d288c113ae))) (q (q (w 0x28dc33d874093af 0x12ec02283b307c2 0x1104228859f097e 0x275c34b8c118dea) (w 0x263c105834293af 0x1d141ba83850616 0x6d42f281210d62 0x45f6814b0b7e)) (q (w 0x184c1e083ed1436 0x36c27283a90772 0x272c50186f5119e 0x1ff443587570f26) (w 0x275c4f18a15080a 0x12fa0dac3a91816 0x1be408886970b3e 0x184c1f68a1f0296)))))))) (q (q (q (q (q (q (q (w 0x116c242879b139e 0x220c437869d0dfe 0x120422e8a070f8a 0x36c3e5882f1022) (w 0x1a5a3abc4e50a3a 0x6d451187570b2a 0x18e432186470c7e 0x117c37f87250e96)) (q (w 0x1a74351845d08c2 0x1214240845b0d56 0x1e6c43788851022 0x21cc41787cf0fb6) (w 0x1f1c3e5888d1106 0x147440a87c30f8a 0x2fd20dac0db09ca 0x155a3abc69f0d3a))) (q (q (w 0x27122abc58114c2 0x19ec50587939766 0x1a5c2138a370e82 0x27f431c86f50aae) (w 0x1204351845d0e4a 0x20bc43788851022 0x1f1c3e5888310e6 0x26a423b87210f8a)) (q (w 0x14743a58a1113b6 0xd4c0e982008aaf 0x1d1453d8323074a 0x1c6c31c86f70662) (w 0x2624533896f06fe 0x1a9435582c5043e 0xbac1788a890586 0x28343a58a110aae)))) (q (q (q (w 0x36c0da851d0e9e 0x161a0dac14109ca 0x4b409487450a1a 0x1bdc19083270d8a) (w 0x97c552808a864f 0xcf41c587e3064e 0x1584205855a864f 0x156e0f783a48aaf)) (q (w 0xcf439084770aae 0x1c9414c8b3a8ac3 0x1f7c44287c30686 0x1f4c3e78873111a) (w 0x6b40b48111061a 0x2624045870700ba 0xdd41c2838d071e 0x25bc37282c50ac2))) (q (q (w 0x231428e833d064e 0x11dc2ab81ef13b6 0xc9e0da88f30e42 0x84409382450029) (w 0x158602e816904f6 0x1f3e13086850c09 0x12ba3fec6431429 0x1acc2f449db88ba)) (q (w 0xe141d245ef8bde 0x111c220869494c3 0x16fc1ef8bfc9827 0xe340458a4d0ac2) (w 0xcf41d2838f0716 0x10c0b445619826 0x6b42b08a4d808a 0x1d3c1934561867a))))) (q (q (q (q (w 0x294e2068a52864f 0xdcc04581ad1499 0xe941c2838d071e 0x13845774a4d867a) (w 0x184c29f88db01c2 0x1bd447b841911e2 0x1d1c3a2867b0cee 0x225c4748a37147e)) (q (w 0x11442ca8a4d11ce 0xb9c22084550b46 0x4ea60ac51d0e42 0x1a5c21884190a7e) (w 0xdca09dc7450dea 0x305e38d8a370a9a 0x19fc33b808b0276 0x1d2435c87468277))) (q (q (w 0x22a09dc13b0e8f 0x4ee09d857f16b6 0x1a5421886770831 0x23b4473850d0d2e) (w 0x1d1437a84f68e93 0x16b434b8431146e 0xa54173813b03fe 0x4ee476889711ce)) (q (w 0x236c3e680e11029 0x1064444853f0fce 0x18e421886770e4a 0x16b426386970d2a) (w 0xe344718a990e0e 0x23b43a4813b070a 0x11dc39088e7112e 0x4ee14a8c150a3a)))) (q (q (q (w 0x19aa3a4c05d0149 0x10444ce86930ac2 0x6bc3a48a4d088e 0xe941c283730a9a) (w 0x305409d81fd067a 0x6d414a872105ce 0x2794526413b864e 0xe141b981af0e92)) (q (w 0xb9c0fe833d074a 0x26cc20c44118e42 0x20565ca886c8ac3 0x4ec19382950821) (w 0x104609d81b511f2 0x23b62d184411499 0x5cc1c281ad06e5 0xcf4476805d0fc6))) (q (q (w 0x1c84173859f0b46 0x6d420888f9052a 0x22a09dc13b064e 0x1a1a193c3970732) (w 0x1b14318832104c6 0x1bdc3a38745088e 0x168e1c583a48823 0x11542ca8a3f0e8d)) (q (w 0x23b62ca86928c63 0x110c5c484511725 0x18145fe80470766 0x267633d86f30b7e) (w 0x18c633d86311711 0x58e0b1876705d1 0x22a3b3c3531205 0x2ef251bc389070e)))))) (q (q (q (q (q (w 0x143425d4a4d8dbe 0x1d2c5114b938a1e 0x43260ac13b177b 0x7f42ab4c198062) (w 0xdfc1b94c1b83de 0x10c43138418983b 0xc8260fc6950d2e 0x11543a44c2184be)) (q (w 0xe241b9808b035e 0x6be0fe837f070e 0x21cc3478885152d 0xc341cd87d3057e) (w 0x1c1c0b6811103a2 0x6b460f89930b3e 0x27b428e853f06a6 0x7f41d283751376))) (q (q (w 0xb403a47d392f2 0x11543a4827b0866 0x1f4c1b98b1300ba 0x7f419e83a5035e) (w 0xb1439089ed11b2 0xe940d789790dca 0x236447e81fd067a 0x1d3c3a58a1113da)) (q (w 0xb614a872105ce 0x2ce20d7c21f0bdd 0x1f4e19183210252 0x120254bc0290bd5) (w 0xb460a4b3988ba 0x17a2016c1b50276 0x12fa09dc23f0b7e 0x11ec2ec41b5824e)))) (q (q (q (w 0x48c0b645e98d4e 0xdd45314c1581ce 0x308e1b3855694c7 0xc3a612c23f0bcd) (w 0x1abc6124c278222 0x19fc3a34c258d76 0x165c0ff8a99147e 0x1a8c2e987249853)) (q (w 0x204437f8481090a 0x21cc417886f110a 0x1f143e387cb1106 0x38416286e505d6) (w 0x19dc32786929857 0x30be0708bf4985b 0x2412618c1930abd 0xf524bec97d1576))) (q (q (w 0x1b944b643d58762 0x13344fe4c338dc6 0x13944794c3589ba 0x1b7c5e74c3789ba) (w 0x19ec5b98bfc979f 0x1e0e42c878296e7 0xdf61be878d00f9 0x101e203840f0abd)) (q (w 0x130a207c24d0615 0x1d0a25ec4bd0d7a 0x2041cd44c38d02 0x8fc2f7478d8106) (w 0x1be456248598cb2 0x1df443d87aa9873 0x138426e89c48efb 0x1df63be807c8f57))))) (q (q (q (q (w 0x308a61dc67b0d1d 0x9e2611c4770e42 0x1d3c49a4c3d849a 0x11fa611c02d1846) (w 0xee409d4c3f8bd2 0x290e52187249883 0x2ecc2428c41143d 0x220c417886f1022)) (q (w 0x28643e287cb0cb2 0x247c0708c2b05d6 0x28c2621c4e1058a 0x202c39286a30e0e) (w 0x21bc4398883110a 0x18c4509487190e2 0x21c437f8bb30c2a 0x147423b86390cb2))) (q (q (w 0x1740b44a3189c2 0x311e22a8696988b 0x21bc5d94c49947e 0x36c19e88da9897) (w 0x1f9c3e682eb01c2 0x1212626c2c510f2 0x17bc41783b91022 0xbac50987cb047e)) (q (w 0x293c30a80e10c62 0xe9462686ff1766 0x14746148a311892 0x101c27082c50dca) (w 0x2332518c72108ee 0x1f144ce88831896 0x38461582eb1192 0x13846218a311136)))) (q (q (q (w 0x275a518c2c50a3a 0x120422d845d1816 0x1b9428e8c2b0dfe 0x1b0c60849d781c2) (w 0x23a42bd87750b5a 0x131c26684e51386 0x2044392863913ae 0x21cc417886f110a)) (q (w 0x1f143e387cb1106 0x30a438380e105d6 0x22cc4bf890b139e 0x11dc203851d1462) (w 0x275e1a882c50e42 0x121450d86391881 0x22144088bb30e4a 0x220c439882f10de))) (q (q (w 0x28543e287c70f96 0x13840708c2b05d6 0x263c4e5891b0e0e 0x1474162835113ae) (w 0x2ecc31889729023 0xbac3e2888310de 0x85c3664631914e 0x18c2518c21913af)) (q (w 0x3841a8895f058e 0x25944ba89791206 0x1d2c1b384071022 0x18c661184770e42) (w 0x1bfa408c74b127d 0x24dc4388c0b8c2a 0x21c649586390c96 0x28fc620c4550d25))))))) (q (q (q (q (q (q (w 0x19dc43888ed0e8e 0x24ec1a9874b127e 0x1b9444f851d08ee 0x2aec49584e11246) (w 0xb4318892f1252 0x312c49c48719846 0x24ec3e2899d1106 0x1d2c1758937127e)) (q (w 0x21c447f80e11856 0x248c49582c509c2 0xb428e8c230c62 0x21c632c85ee8c63) (w 0x308e21384310d25 0x18da615c6770e85 0x30ea621c6c70d86 0x19fc3494c4b8c72))) (q (q (w 0x1a241538692989b 0xccc22a8a330e92 0x2ef402e83870716 0x306c2038a530aae) (w 0x294e1c5872108ee 0xc021810d02d1 0x28da627c00b008a 0xccc627840714a6)) (q (w 0xb9c23b87211836 0x11dc60d8333074a 0x22145f14a538e42 0x115454487c710e6) (w 0x23f44c98a3701b6 0xe2c3a58bbd11b2 0x101c2ab851d06fe 0xc823e3c72108ee)))) (q (q (q (w 0x1d1412f8be38d8a 0x1bdc19444118822 0x313e022804711b2 0x202c628cad105d5) (w 0x1f9c44187cd1017 0x202a3e6c87910de 0x14343a247c58f8a 0x1f3437f480b8a22)) (q (w 0x294c3e38c0c98a7 0x220c3cd814898ab 0x36c58787c50222 0x236447e8a9909ca) (w 0x97c54c47c583b2 0x1d143628c4f0642 0x165c19887c50dee 0x294c3e3874b18aa))) (q (q (w 0x11dc20385570a3a 0x1b143a244078e42 0x1bf409a83228f8b 0x18c41b3840694a7) (w 0x313e1c58810880f 0x305c49d8c2b1575 0x1d3c49f89350dee 0x24a439082e70e96)) (q (w 0xe9255dcc4f125e 0x305e60d8333183a 0x202c2af8427183d 0x1d2c49f86f71276) (w 0x1c841738c170f8e 0x2aec497892908ee 0x10cc01580748abf 0x1f1e02e874902e6))))) (q (q (q (q (w 0xb431884070abd 0x1fec43e8854805b 0x1e8a203c4050ce2 0x157e0be80010eb2) (w 0x48e09184730181 0x1922318c88d1551 0x10143fc887b10a6 0x1d4c43d87b48c93)) (q (w 0x18123a9c0010462 0x170c10e47598d82 0x1f6e44687da8ff3 0x1efa3fdc3450f86) (w 0x1f82202c4050ec6 0x29c42ee47638fce 0xefc1f747e190ea 0x1d563aa800090a7))) (q (q (w 0x21ee3cb87e510b9 0x12b23c1c78300f9 0x16a2554c45d0232 0x184c4bf4abb8af6) (w 0x16cc2fd4c17931a 0x2b060228ac09837 0xa3a5fbc04317ed 0xecc1f0428f8572)) (q (w 0xf8622386888573 0x161a1efc3b307bd 0x11142c54587888a 0xf4e1d883d28b17) (w 0x162223ac3b508e9 0x30d45134589888a 0x99e02382668d13 0x2a6a343c4470d0d)))) (q (q (q (w 0x11409e42b5856a 0x4de0228136827b 0x4e209fc045027d 0x110422b4139808a) (w 0x1106220845888af 0xf4202fc04300bd 0x1b445cc43d18762 0x18ce223863288b3)) (q (w 0x48208fc03d023d 0x1041ed4121807a 0xf7602083dc87b7 0x15a02ac03b00a9) (w 0xea41e540578076 0x15c621e85708797 0x15ca2b7c43d0add 0x10fc3384573887a))) (q (q (w 0x19ce21f86728ce3 0x119a2dec3af0b79 0xfc12b4467875a 0x95601f825484af) (w 0x2c1a513c6151469 0xb345aa4a358662 0x2c1e3078b689537 0x221a5aac3b1173d)) (q (w 0x260c4be488788d6 0x2da637987ce92fb 0x2a920f1c1e31829 0xedc5224aa5867a) (w 0x2e662a28bda948b 0x2aa2252c4e50949 0xec5504aa9899e 0x2b961db8ae49543)))))) (q (q (q (q (q (w 0x2eda577c4cd15dd 0x10fc2034b9f875e 0x2ede2ca8c10880f 0x2e925c3c6f3170d) (w 0xf45964ba58012 0x1f4e19a87d2965b 0x25b3c6ed16cd 0x1db401140018eba)) (q (w 0x1da63b480228ebb 0x1f2011c7710045 0x1e1403e476d8f02 0x1dc63c480ae80fb) (w 0x83a057c78b015d 0x1ebc10747818f62 0x83e3d9820e8f0b 0x108a3c4c8050845))) (q (q (w 0x201c23344239006 0x142e40f850a88cf 0x16f23c5c8330b79 0x214431245bd9062) (w 0x1ec642686248f5f 0x1ab2312c84f0c49 0x219435647b390c6 0x201643486ac9007)) (q (w 0x1dc2356c8670d59 0x22343c24771911a 0x142e446850a8f0b 0x1fd23d8c88d0f61) (w 0x217c42347f590be 0x1da642f8768900f 0x1e223c0c85f0f01 0x20bc3fb478990be)))) (q (q (q (w 0x206e417881a8fef 0x1f723aec82f0eb9 0x220c3d947dd9106 0x200e43988028f67) (w 0x8a3e0c7e70f81 0x1f9c05740238fce 0x83e3f3820e815f 0x1d523bdc87d0ef5)) (q (w 0x21f45a4475590fa 0x1ede43587b68fcf 0x16f23ddc86b0f75 0x20ac41445bd90d6) (w 0x64158000903f 0x1e5a03ec82b00f9 0x1f943d247978fca 0x1efe3f287be8f4b))) (q (q (w 0x521dbc3b70029 0x102400a43b18762 0xed61da80148813 0x521d3c3a70029) (w 0x104c00a43b38766 0x1f964cd80148827 0x52414c9970029 0x26ec00a482b9252)) (q (w 0x20c64d68014905f 0x52419c9090029 0x269400a4847935e 0x213e4a38014909b) (w 0x52428c9630029 0x26dc00a485f91ce 0x21964d4801490c7 0x106200ac9b30029))))) (q (q (q (q (w 0x2420c40118022 0x4e00984188013 0xf6a20cc8af0831 0xeac1ee43db8756) (w 0xf6e21d83da8757 0xae21d5c43b0755 0x110c1ef42b98886 0xad602382b487bb)) (q (w 0xeca1d3c8ad074d 0x22dc3f243b38092 0x106645c841887bf 0x221a221c03316a9) (w 0x22cc41447e58e26 0x20ae44f882a9053 0x20c2417c8d9105d 0x226c41948319192))) (q (q (w 0x211e46688469067 0x2682426c8c11099 0x228c4274867917a 0x21464538850909f) (w 0x218a42fc89710bd 0x2314432486391aa 0x56468801490cb 0x2aaa434c6f11551)) (q (w 0x44433486b871a 0x62e0c5841290e7 0x181e30386bb0c15 0x128a305c2c50619) (w 0x4fa43ec6b70d96 0x220e0b9816909e2 0x128a443c6d50bd9 0x29d2446c431085a)))) (q (q (q (w 0x104a44dc2c90596 0x2c8a170c2e305c2 0x1b32171c2db0726 0x22b636a83938b82) (w 0x12f425f86f90571 0x13ac27388e8915f 0x23cc27689c49173 0x13b447848bd9172)) (q (w 0x2ae447448e789aa 0x13b44e748e791ce 0x2382494c8fd1213 0x146a4a3c96509da) (w 0x28ec3e849638e3e 0xb1430582eb132f 0x27f426c88f29337 0x13ac42f49a19452))) (q (q (w 0x13ac50849a590ca 0x136442649a991fa 0x1acc5a049ad90be 0x1a042e28636935f) (w 0x5ac136816c9367 0x26de126830f0222 0x127a4ddc4550b5d 0x4fa514c6b10d86)) (q (w 0x180a554c1cd0172 0xc2a555c6f30d02 0x10b41e846eb8dd6 0x121255cc5eb0bce) (w 0xa0453b4b238782 0xdd42b1874494ef 0x21ca5a0c79f10d2 0x4441948738026))))))))) (q (q (q (q (q (q (q (q (w 0x445704b498026 0x4c4154b558026 0xa1c52d4bdb8022 0x305616b88629823) (w 0x213a60ec0db05d5 0x213e00980110012 0x2f6a60fc0111061 0x24ec32d8bdb8012)) (q (w 0x44c3b84c2b925e 0x16ec3c2477188c2 0x15ac5694785850a 0x245aa45678ace) (w 0x21a42c784808ad7 0x2d562d985fc8b1f 0x2e543ce8a8b0b1d 0x117426f87c30f96))) (q (q (w 0x14b4240458f8232 0x1e6226fc4df01aa 0x444284799972a 0x21464b480130012) (w 0x52a4b4c6270d0d 0x25344274c358222 0x253641f85d8909f 0x52a627cb050fe5)) (q (w 0x1a5a62ac03d0076 0x245a44c5788a2 0x31660bc83489693 0xda439c00910e5) (w 0x68c24280610772 0xeb41d7863080c3 0x1df63be81e098b7 0x317622f84ff0901)))) (q (q (q (w 0x317e1d683a90905 0x142a630cc5d0add 0x117c0bd852518ba 0x31763aa87b88a17) (w 0x318e240841f0905 0x10842424c658fce 0xed41db86cc8843 0x198e3318a1498cf)) (q (w 0xee01e803b0299 0x3072634c6e51281 0x195448b4c6b858e 0x195449b4c6d9236) (w 0x1b8c5b14c6f9276 0x198e32e866298e3 0x196c0098009183d 0x15824efca1513be))) (q (q (w 0x1954330856193ca 0x19743338560983f 0x277e60f89de8ccf 0x31ce36786550e55) (w 0x218a439c9d310e5 0x27a400980090022 0x27a61bc830c93a7 0x53a63ac2cd0689)) (q (w 0x11bc3664c7780a6 0x31ee1c58b4498f3 0x27744d588c715a5 0x315462f8ad298fb) (w 0xeb41d4847e98bf 0x3b407f886498ff 0x6ec1a240ed922a 0xd8c1b088fe81ff))))) (q (q (q (q (w 0x2d1e1c58b469903 0x270229cc7ff0a71 0x16dc53a47ff89da 0x1c5c3a04c83979a) (w 0x1a9c2fe4c858cee 0xb3408b89e8990f 0x32262da85d493d3 0x1eca645c1b30689)) (q (w 0x1a4a646c2d10b6e 0x20342424c8f8cf2 0x1ad42f24c91910a 0x11cc16c86cc9927) (w 0x195c325856a992b 0xde41bb876c992f 0x187e30f863086f3 0x2bf264cc4cf1671))) (q (q (w 0xd9c4904afd899e 0x206c3eb4c9b9202 0x5f43d28800993b 0x2b41a183450c3a) (w 0x1a9c23f461d868a 0x1a0c3a147a58baa 0x327e2bd8ab48d07 0x19fc2bd8a990b59)) (q (w 0xb7416f83b09943 0x118c2328a5a9947 0x14ec2bb85a8994b 0x32a605d813e994f) (w 0x32ae2a284510b5d 0x127c656c03307a5 0x1f52658c49b195f 0xb6c59e47d5900e)))) (q (q (q (w 0x28ec52f8b5e967b 0x1e7c64e886896bf 0x1d543f683da993b 0x1a7422e84610bfa) (w 0xaec15e874287b7 0x32ce12185ea8fdb 0x32d64af870712ed 0x15aa65bc3cf0761)) (q (w 0x5546394cb98aa2 0x32f62df86089977 0x2f7416c82d7196d 0x206c4244cb785fe) (w 0x33060ef8148997f 0x32e64c185411971 0x11fa661c6310f85 0x33162ea8b119622))) (q (q (w 0x1f5a663c0db1335 0x2b540a54cc99516 0x140874ad5861e 0xd41e841098212) (w 0x332e42085f8821f 0x32e633b8cb90e55 0x127a2edc6a70bb5 0x17143664ccd8a82)) (q (w 0x334635385f8999f 0x126a669c04b07e5 0x335e28e8cd588d2 0x17e466cc8410fe1) (w 0x11742554cdb87de 0x2c7e1618b1e99bb 0x179266fc3b90bc9 0x10ac1ea410f821e)))))) (q (q (q (q (q (w 0x74c058813687ab 0xc8a670c4c10976 0xee42ea47c58f8a 0x339607e8bdc99c7) (w 0x9da673c0c3093d 0xee425142778062 0x71c0e587c499d3 0x33ae403880e8f8b)) (q (w 0x1282676c1d3027d 0x170c1334cef8d7a 0x313c1f74cf18b7e 0x8a44924c4f8baa) (w 0x33d632f856a99e7 0x1d5267bc0c514e9 0x276a67cc0c901b2 0x33ee377811907b2))) (q (q (w 0x12ca67ec6ab095d 0x12ce08c879f0d56 0x11c409b81d10e89 0x15ec25d84bd0d86) (w 0xc3c35485fc897b 0x207440c87d9100e 0x1f542fe48078dde 0x12bc35586a7061e)) (q (w 0x46426b83d9100e 0x115c34b47d58dde 0x20661dc849a900f 0x1a5c123842507a1) (w 0x91e32c85e50bce 0x2a62674c51d19d1 0x208c2b84cff871a 0x36c5588c1c9a03)))) (q (q (q (w 0x2ac62678119058a 0x340e1ba81d90749 0x1d1a682c3eb0ba9 0x33d2594c3a51652) (w 0x13da67ac983185a 0xc32553caa7168a 0x21bc53f8a5f15a2 0x13145d9811110da)) (q (w 0x11dc47184f701aa 0x21ac370897f09c2 0xdd41c5873d12be 0x30242b5850f154e) (w 0xb4218897d1286 0x2a642d585ad0a3a 0x263415c86770cfe 0x22ac5c486950d2e))) (q (q (w 0x263c3a789891306 0x2a9e23b874b1326 0x2e5467d833d11c5 0x26344af8bb310da) (w 0x2d1433d86f7130e 0x302459487470e8a 0x2a9c22a8451147e 0x260c455897f09c2)) (q (w 0x264c4c7874f1312 0xf646274aa78e96 0x263460b83bf0b66 0x1d0c32586f31316) (w 0x30242b5867f0d1e 0x11542288a3f0116 0x13344c188ab0892 0x21b45d94ad192fe))))) (q (q (q (q (w 0xf642558b9519f7 0x25fc5688b89131a 0x1b8c2bb857f0ac6 0x15ec4c3845d099a) (w 0x263c3a78989154e 0x1c92553c74b1326 0x22042fc8ad18d42 0x341e436886f1082)) (q (w 0x15ec27782b91569 0x290437f4d098dea 0x16aa686cb071a17 0x15dc29d874719fe) (w 0x325e4c18c9699ff 0x260c4558cff0d26 0x1a2c66f83ee99ff 0x158c36a85ab0892))) (q (q (w 0x16cc28e84ab1316 0x341c54c85b10d4e 0x1b84336867f0bf2 0x25fc1ec84d5182e) (w 0x264c2f88d09130e 0x1d3c4c4898f0e96 0x21045ca88ab1306 0x261443b87f710da)) (q (w 0x1a943cf4cdf954e 0x147427a872511c6 0x2a6422a8a850b5a 0xe2c1c68a3f12be) (w 0x260c455874706ea 0x264c4c7874f1312 0x341e55389850e96 0xc1c25980fd11c5)))) (q (q (q (w 0x1ee436c82550946 0x81411487551286 0x2c1c49283b90786 0x1a4c4c58cf50baa) (w 0x29fc454897b19fe 0x116c258886f160a 0x17e42fe82b108ca 0xf645ca84ab0d4e)) (q (w 0x1b8437f886d1082 0x17c4684898709aa 0x1abc24d44b39156 0x28fc60483b90e86) (w 0x1154228859907de 0x1c9428e84b30892 0x15dc255845b0d46 0x1fdc66f8d070ac6))) (q (q (w 0x21dc53f8b951102 0x1b8437f886d10de 0x25fc1ec84d5182e 0x26142f88d09130e) (w 0x263c3a58993154e 0x22ac4c1874f1312 0x30242288b888967 0x1bcc33d89830e86)) (q (w 0x28fc22a8b889153 0x22ac259898d1152 0x263c3a789891306 0x3122259c74b1326) (w 0x22a631c89831156 0xb1406984ed14dd 0xcdc19e894311c6 0x2a642ce8c4c954f))))))) (q (q (q (q (q (q (w 0x1d1a594c3a51652 0x2a6433f86930b3a 0x313633f868e9893 0x15fc0454cdf8c72) (w 0x33d6349874708aa 0x337c2bf8c470115 0x1d3c4c484b30c72 0x264c4c788ab1306)) (q (w 0x60c28d4cff8e96 0x24144be86bd1a0f 0x30242b58aa70e8a 0x1a5c228897f182e) (w 0x19ec67f8c470116 0x1b9466f8cf50cee 0x22ac594833112be 0x12cc45486391306))) (q (q (w 0x26244c7874b1326 0xcdc4a144b38e9e 0x25f60f2808a9153 0x2a9e33a85c50c09) (w 0x25f2604c33704e5 0x1b3c2f2497d83e6 0x2bfa66fc5bf182f 0x89453a4cf5877e)) (q (w 0x2c963798b2499ff 0x342619286cb15f5 0x2942687c6f50975 0x12cc4c84a518da2) (w 0xee453982f09a23 0x344e24f849b0186 0x28ca68ac6d10a8e 0x4a40b84d17866a)))) (q (q (q (w 0xe343a14d19866a 0x29042eb4d1b8d0a 0x347e33b8b169a3b 0x34861df84e1106d) (w 0x257c4c9815518f5 0x1b8c37286df130e 0x21e455b82f098f7 0x8a41b489249a47)) (q (w 0x348e0698d231a4b 0x1b442a38a290e55 0x175c4c2863909ea 0xbc435480c301c2) (w 0xda4492822905d2 0x21bc5828879156e 0x349c69188e29a4f 0x349e30a897e9a47))) (q (q (w 0x261a691cd111a46 0x15d4694c97f09aa 0x25fa695c4c70b52 0x34b60fe88e309da) (w 0x19342b5853d1a56 0x346a697c9830cb6 0x2aec6944d1b8de6 0x22ac4c18a99098e)) (q (w 0x1bfc697898e9157 0x14f46954d2998f6 0x1a5c33a84510ad6 0x34b44c1898f0d1e) (w 0x34a663d86ff1a52 0x11a41b48cf31a29 0x139426c8985130e 0x348c69386ff098e))))) (q (q (q (q (w 0x22aa679cd1118f6 0x11ac0ea858b071a 0x151c68a85a908d2 0x13844bf48ab898e) (w 0x249411488ab130a 0xcf40fe8369074a 0x26342d98cf311c6 0x348c69386ff1a52)) (q (w 0x2622455cd1118f6 0x2b2a63dc8ab0e9e 0x33ce09686fd09e2 0x9c22dac5b51905) (w 0xb145f34c83849a 0x257c4928be78dca 0x25fc5b5865d0c2a 0x554379867b1876))) (q (q (w 0x1d344c98c7b1322 0x34564558989131e 0x31ec4c88d2505d1 0x32e45b54d23858a) (w 0x2c1c4af86390dee 0x55451d8b051a46 0x2494114874d1326 0x26244c786d106d2)) (q (w 0x2dae63d89911156 0x2614070852d0f99 0x183c37f886f16d6 0x262468a898d0dc2) (w 0x139c4bf4b6b9156 0x22ae455898916d6 0x1a7c3548d1d0dfd 0x120c35385d496d7)))) (q (q (q (w 0x32e60708aee98f7 0x2420c82e518cd 0x1b945cd4d158022 0x240824d1d858a) (w 0x2cc28d4d238022 0x4c68a40b388e6 0x11437a8a6a9a2b 0x29ae209884d0766)) (q (w 0x31e638c86f518f1 0xb1c38387fb05d1 0x1b442a38cb08ff7 0xc7a692c46909de) (w 0x243c5a4431f961a 0xba43528724921f 0x1822586ca3b1102 0x16fc12282370766))) (q (q (w 0x2f4616f8bd09693 0x349e07080d311dd 0x3262694c2dd0765 0x940b84d2b8a6a) (w 0x1c643a24d2d82da 0x13bc5664d2f8aee 0x4be0978322959b 0x1d12698c62707c1)) (q (w 0x22c51f83a50396 0x111c22287409a67 0x4be097808a888b 0x4ba69ac2d9105d) (w 0x1d0a097c2df146e 0x9e269bc38d0cfe 0xec269cc043008e 0x34ee24f849b01e2)))))) (q (q (q (q (q (w 0x156269ec2431661 0x9044174d3f882e 0x91413d4d41846a 0x351613183249a87) (w 0x128a643cc87095d 0x351e5b881010d8e 0x9ea410c2dd1041 0xb7452b4d49847a)) (q (w 0x18be31786cc94af 0x352e139802704f1 0x1a8c2fe8cbf095d 0xc8265fc6ed0d42) (w 0xc921cbc25f072e 0xf4a6a6c045008e 0x353e250849f0856 0x17042a985430011))) (q (q (w 0x351e5b883cf1a8e 0x354611a82410769 0x11b46a886cb05fd 0x1d040ea85869aa7) (w 0x12d43a04d558e86 0x355e5fe867b07ba 0x221440688390f49 0xb7c09c4d598e4a)) (q (w 0x357601482709ab7 0x299a69fc40d1a7d 0x357e22e853501aa 0xe926b0c2870c49) (w 0x34c434a4d638e7e 0x10a405184569a63 0xf426b2c68f0d2a 0xf0c52d4d678066)))) (q (q (q (w 0x113c1fa4d69877a 0xa456c82fe9ad7 0x16cc3b54ad9804a 0x4cc262476b8c22) (w 0xf4c2514d6d88e2 0x1ec614387b09adf 0x2d5252bc00f14ad 0x3545e44b558c22)) (q (w 0x35ce02c827a9ae3 0xc826bac6cb0975 0xe4616d825f0722 0x294e51b8a530115) (w 0x35de041805f1469 0x9ca1eec04907b9 0x28d412f8d77004e 0xdfc16d83209aef))) (q (q (w 0x35ee1df84829af3 0x35f613186fb1979 0x35fe35d86af0bcd 0x2e544208cd1095d) (w 0x16cc30885d699a3 0x360e21284409b03 0x27b40098011105d 0xf0c11685d89b0b)) (q (w 0x14ec2a280129b0f 0x17409f81709b13 0x134c6604d8b8102 0x90417f44d38232) (w 0x120a6c7c0f91b1b 0x132c1df85fd19d6 0x120e2d9845d07b2 0x2012675c50d0b15))))) (q (q (q (q (w 0x3612402c79f0fb2 0x18da4f6c9ed0012 0x1ae435d82b7057e 0xae602482b89b0b) (w 0x2f6a2b5c9830ad5 0x1714555492f925e 0x26ce38b89b29307 0x307a331c66318dd)) (q (w 0x194c3334aab8ca2 0x199e6408c9a8ca7 0x35b25edc65519bd 0x1bf45e84c6f8dfa) (w 0x30ae3298c2a97a3 0x2cc2638c4cd18e1 0x16fc2f34b318d9e 0x2e4637a8b909937))) (q (q (w 0x2b321cbc6f7072d 0x18445754acd8da2 0xb3e167877095d7 0x2f823b8c2d10f09) (w 0x1bcc5b94785858e 0xe661cc87c496e7 0x351a3e2c3311aed 0x3452b4be18daa)) (q (w 0x32de36a8cb694af 0x4ba652c3ad1949 0x1b6469d412f8016 0x33463768cd09a77) (w 0x142a2b3c43d0acd 0x1bc4516450b8e1a 0x351e1d48d68945b 0x355a222c4451a65)))) (q (q (q (w 0x1a9c1ed4d338de6 0x11c024860687b7 0x2b362348acc9aaf 0xe62064c0c9059d) (w 0x111c65042cf8dee 0xeb61d683da8733 0x1caa1edc33d1889 0x55436884478a82)) (q (w 0x1b1e3638c92988b 0x38422e84c917e9 0x193c4e94c938a5a 0x13cc2d44ca18cbe) (w 0xccc1914d698af6 0x195c32589d29adb 0x6d623881b49aef 0x161a6c8c64d10a1))) (q (q (w 0x1d3c4bb4d938dea 0x301454687249b2b 0x192c2f34a8d8e0e 0x190c1148a8c980b) (w 0x36661df8d589b2f 0x1b043a24d9b8c86 0x367e03e885a9b3b 0x31ea6d0c6770e8d)) (q (w 0x1a4a63dc3bf09c2 0x25da6d1c64b0cee 0x29c45834da58e96 0x1b5436384a29b4f) (w 0x36a615c84c48d8f 0x36ae34a84290d1d 0x34da6d6c71b1a6d 0x109424e4daf8d8a)))))))) (q (q (q (q (q (q (q (w 0x15042a888509b63 0x1bae1bd86ea9b67 0x1dda6dac2c50f3d 0x1ba44a84db79806) (w 0x36e62bd83dc8dd3 0xc22557caaf0291 0x522184c3110d3e 0x369c3e443118382)) (q (w 0x36ee1218c089b4f 0x2baa4f2cc1313c9 0x1bd425e4c13960a 0xefc3f086fe897b) (w 0x13c455a47e189c2 0x1bae16686ea9b7b 0xed25f8c1df17e1 0xf642554dbf88da))) (q (q (w 0x370e08c8cc69b83 0x371606380d70ec1 0x243a6e3c3bf1775 0x37262aa85410aa2) (w 0x24742a9854313a5 0x19645104dcb93f2 0x2cf26e6c663127a 0x26fc60e4b3d8222)) (q (w 0x374605082789b9f 0x32b26e9cb4904e5 0x32b624d849f1656 0x375624d8033093d) (w 0x138c60e89bf1b8d 0x22e4f2808a9baf 0x2c4a435c9e510d5 0x279454c4b1393ca)))) (q (q (q (w 0x29164f28a449533 0x30a23e9c9e50fa5 0x279451f4c2993ca 0xc9e4f28326947f) (w 0x4a51bc9e5146d 0x2794008401393ca 0x264f280088023 0x31224bec9e512f9)) (q (w 0x27945944c4993ca 0x2f864f28be09653 0x4ba529c9e514a5 0x279468a412f93ca) (w 0x348e4f28d229a2b 0x8724f2c9e51b11 0x16fc54946358c6a 0x138c6e34a93847e))) (q (q (w 0x371e33d86049b13 0x282a6ecc1c10299 0x28226edca0915d6 0x27c46e789f11b12) (w 0xc7a6e7c69d0d3e 0x1a7c5f84ddd808e 0x37760228ddc97e3 0x22a6efc2b90975)) (q (w 0x1242604de18cfe 0x34c48c4de3808a 0x379e55b82e89bcb 0x20a26f4c2db0d99) (w 0x1c6c6f44deb8026 0x2c40d281049bd3 0x2b3457d8dd50b52 0x15ec23484ef0a8e))))) (q (q (q (q (w 0xb6c5a141a58da2 0x2d0e33d8b9085b7 0x19961e686650bdd 0x23fa6f6c5c30d99) (w 0x1a0458b4def81a6 0x37ce3308b269be3 0x211a6fac6d50aa2 0x37de00880130012)) (q (w 0xec26fcc67b162d 0xf3420c80110026 0x37e45014dfb879e 0x282a6fec6e31866) (w 0x21926ffca1d0e9e 0x380600880090026 0x2400880131099 0x1b3c2a58df29c07))) (q (q (w 0x34bc3408e029be7 0x30cc500838b162e 0x381637186e10dba 0x146c703c0bf0319) (w 0x214429e846f18f2 0xe144b985bf0d02 0x2d143a0838b071e 0xdac6f98e050af6)) (q (w 0x1b9437086dd0d9e 0x6c41a981909be7 0x22b42a28d149c0b 0x2a6405d8abb194e) (w 0xe3c1c2838d026e 0x378c36a8b450716 0x3826277857b15f6 0x382e2778dfb19a9)))) (q (q (q (w 0x1282706c0110029 0x15242778dfb1a46 0x1c5c6f84d238a8a 0x36c66d885ae9be3) (w 0x2400883b31569 0x383e2a284ef13ca 0x1b32694c2df1a51 0x15044f64e1188e2)) (q (w 0x2fc45d64e138aa2 0x26a450882790096 0x2f3c19882630282 0x28924d4c6df149a) (w 0x28444d48bad8e9e 0x37ec2f549a98dbe 0x22a70ac71917e3 0x37246e54e1784be))) (q (q (w 0x34a465e4dc988ee 0x107c1f74e1984c6 0x285430a89ca9c37 0x387e2a88e009c3b) (w 0x16fc5b88e190d99 0x388e38b88ac9c43 0xcc419086c51bf9 0x1b7461982630716)) (q (w 0x73c7034e259352 0x38641904e278e8a 0x38a6131838b0662 0x16043f282e11c4d) (w 0x2e1c6fa86cd10a2 0x25dc453870f06d6 0x16fc36a8b711c52 0x352c6944e2788d2)))))) (q (q (q (q (q (w 0x34a636482630c12 0x9c42a880090495 0x160425b809f195a 0x37c43a283a50402) (w 0x2084234836b06d2 0x4d419086c50d6e 0xcc4131838b063e 0xc843628df91442)) (q (w 0xb9c131838b0662 0x38943728e270282 0x34526f8c6dd1352 0x19343a083850b02) (w 0x19ec5928c3b1b56 0x25dc38786d112ea 0x26a417386dd1be2 0x37c63a786e51c4a))) (q (q (w 0xc843628df91419 0x25bc131838b0662 0x26a436e86e51be2 0x1b843718a009be3) (w 0x389e32885ec9c4b 0x211c1e782450012 0x44419186c905be 0xbac3e5879d0292)) (q (w 0x24642c080d303be 0x1c3c1b58df50e8a 0xe2c4108e250d3e 0x37fc36a83310dba) (w 0x13ac37289731352 0xc8e6f886e11416 0x18e42c8851d164d 0x289c2ec85d707d6)))) (q (q (q (w 0x524088831f1392 0x1f243ce882d14e2 0x8a41758bed0f96 0x24e42b180d303be) (w 0xdac1b487451232 0x1a6c34f870f0da2 0xcc436e838b09d6 0x37fc37286e112e6)) (q (w 0x1b8450583231426 0x522191c9a91be2 0x2e743e580d30f3a 0x27c138821f05d2) (w 0xdac04583a503b2 0x1a7c68d874503a6 0xc7c022811109d6 0xe2c19883210d8a))) (q (q (w 0xfae36e82631352 0x36c3ab852b1441 0x1b146fc83eb13ee 0x98c1c583310642) (w 0x13ac19189a90dba 0x25dc1b5890287d7 0x1d5c295852d1353 0x13ac1f5896b01b6)) (q (w 0x373a1f5c6e50646 0xcc45e889c51ba6 0xfac4fe896f04c6 0x1b9437183230dba) (w 0x2c001884687d7 0x2e761b58918944f 0x1d5c295852d143a 0x27d450580db09ca))))) (q (q (q (q (w 0xc8e19186e107d6 0xfae34085c50c19 0x2e42295cd231c15 0x19ec303460d8eb2) (w 0x1d6629d8e0e8eaf 0x18323ffc4e50ffd 0x1c64295460d8cf6 0x14ae70486d50e2e)) (q (w 0xe2c1988be30e89 0x7b409b4be384c6 0x147424e8abb0162 0x22142ea87250772) (w 0x1a643e48a4b14e2 0x13bc23484bf0d36 0x2aea34cc6dd0af6 0x348e27781f70a92))) (q (q (w 0x356a6e7ca3f0e8d 0x2f8c18f83210afe 0x37c6131838b0662 0x37fe1cb8a990b45) (w 0xcc41318bd11ba5 0x1a7434f8dd69c13 0x281c7048a19139e 0x2f3c36e8a4d0dc6)) (q (w 0x2842d64e098dbe 0x98c5198d4b00be 0x382e3e28a990662 0x382c655857513d9) (w 0x288c55387c51532 0x98c70489fb09de 0x23645e78a4d140e 0xc8c36f81410dba)))) (q (q (q (w 0x37c46194e098dc6 0x375c4b84df18dba 0x1c3c0d28df312d6 0x2594173869d0d3e) (w 0x38246f8857b17c6 0x1b740a083230dca 0x25d46258698834b 0x25c4069861505d6)) (q (w 0x11a4691852b1206 0x25dc4b282e70d3e 0x37c42bd8be3034a 0x1b7470483230282) (w 0x26744ba41a58dca 0x1f2c5458d8912e2 0x25940d2896b183a 0x1b746f8857b17c6))) (q (q (w 0x1b940a0869d0d3e 0x37fa0d2c3231c12 0x1d1441086c5144e 0x25cc2bd838b0662) (w 0x1b9470481a51c4a 0x69636e83230dc2 0x5ba191c5810e89 0xc9213bc05b04ee)) (q (w 0x14ae19a82631a52 0x1a6647886ed11ed 0xdd433685630e8d 0x22b64568dfa8d3f) (w 0x26766a683270fa5 0x20c2513c7191bf5 0x2f8e00480110026 0x22a625c21b0c6d))))))) (q (q (q (q (q (q (w 0x5b40b9812b00ba 0x3536008885e8257 0x1d026c4c2610115 0x353a6ebc7190b02) (w 0x37ce2508df18052 0x37fe0fc81e90115 0x130a704c5850115 0x1c6419144c38e2e)) (q (w 0x2de61e78b788647 0x382e19a8263063d 0x2f3c36e812d0a55 0x1b8c50381a511fa) (w 0x1b545bc452b8dbe 0x1c5c38c801296f3 0x240098d4c9c1f 0x23846fc88f89a9b))) (q (q (w 0x24f41b3891c9c53 0x38b63a788fa9c57 0x1d3c5024e2f91e6 0x15446a64e3193fa) (w 0x382e0968e0a9c67 0x1b241318ba51c31 0x8a449a4ba58d6e 0x382e1c58e0a9c33)) (q (w 0x1b940d28e291bfa 0x1a3a6fec52b0e1e 0x19ec6d58dd71b22 0x382670487449c53) (w 0x38a44ba4e358fc6 0x1b9436e8dfd1866 0x1b8c7188dfd8a56 0xfc45b080549c53)))) (q (q (q (w 0x38a47058e2e9c63 0x382e6fe852b034a 0x382c4b78dfd1b29 0x54c2604dfd8dca) (w 0x1b244ce4e0b84e2 0x98c33d86051492 0x1b744788a03066a 0x37f429586e3034a)) (q (w 0x18340d288f89c53 0x14ac6fe8e2904c6 0x13cc6844e2f8dba 0x15ec717812d066a) (w 0x14ac36e82631c52 0x2e3c0454d099bfa 0x29243a386c30576 0x15ec33d8b430c1a))) (q (q (w 0x2384453897509e6 0x14ac6fe8d091866 0x14ae37281a50dba 0x37743628b0f1c69) (w 0x1b741c583331ada 0x69447b812d149a 0x389437086e512e6 0x1ba44ae41a58a56)) (q (w 0x40c633452b834a 0x1c4466746e981e2 0xbfc1208d4e949b 0x3fc30e4b438db2) (w 0x18764df82f081ff 0x2e3e07380f310cd 0x30ce07380f310c5 0x19541e880351935))))) (q (q (q (q (w 0x30fc5e24d0997b6 0x2f161df8b0514be 0xeda5c7c0f7171d 0x106400480130022) (w 0x15442438a4d0d9a 0x3422526c6d10a82 0x276c45f4c3f8856 0x262a6b6c03d0082)) (q (w 0x38459c4dfd9156 0x196c4274b398a5a 0xf402084b09c4b 0x38be1ec890a9c53) (w 0x314651d8a5f18a1 0x16cc1df8b110bb1 0x92411c88649623 0x377470b831e9c6f))) (q (q (w 0x385e3a78a1c9bbb 0x95271cc8150961 0x219271dc7550f72 0x12ba71ec2350482) (w 0x19ca71fc4650152 0x1b3c2f54e4190aa 0x391613e821c9c87 0x12aa723c35d1241)) (q (w 0x241e84e4988b6 0x12c41ec89c09c97 0xec42504e4d98e2 0x363c02282351aa2) (w 0x3f436c816f05fe 0x1fd63fa88749b1f 0x8d41218dbf1a9d 0x10c07e86d905fe)))) (q (q (q (w 0x8a41784dbf80b6 0x353c01a84a09c9f 0x394e1df8ae89ca3 0x395649b83bf1255) (w 0xc2272bc02f07a5 0x29a272cc03d007e 0x150470f4e5b81c2 0x35d635f8d749c3f)) (q (w 0x397611c8249108d 0x21ca72fc46117e9 0x15046fd4e618c9a 0x1ab654586ac9cc7) (w 0x2f7a72fc0cf1cbd 0x16fc69e4bdf8c1e 0x20342ed847e9a7b 0x32bc66a45db9072))) (q (q (w 0xbfc1218b42995f 0x36fc6c7846d1687 0x1b646a94d8f81fa 0x36fe3b084669aa7) (w 0x3336368846b1999 0xbfa713c5c11c4d 0x1752732c2d901d2 0x1b2417f4e67906a)) (q (w 0x39ae3fb83f29cd3 0x30de2758c3711dd 0x5f272fc2cb1cbd 0x2f6a736c45f08c2) (w 0x17ea61fcc73187e 0x19543484e6f855e 0x29e403181a28d23 0x90411a80149ce3)))))) (q (q (q (q (q (w 0x11c409984be9ce7 0x39de32c86969ceb 0x2d2a73cc02f07a1 0x11840bf4b4b8472) (w 0x1bec5e9417f8a12 0x1174266848097a7 0x120e30884829cf7 0x39f632a8a451661)) (q (w 0x39fe22e84cb1b81 0x11fa740c6bb0c6d 0x218a741c533078a 0x2c7c3184e85846a) (w 0x2c7e42085b316aa 0x1b3c32a8a450bc9 0x3a2602e81729d0f 0x8ac02880231299))) (q (q (w 0xebc2ea402380ca 0x82c12b43a98752 0x37aa745c343129b 0x24ba6f5c0110012) (w 0xb1460e4e8d8cc2 0x2e545ff8b1e9d1f 0x11745e0880907b2 0x29a44df8bc0963f)) (q (w 0x1bf45d14bc18996 0x3e407488629747 0xb2e16582ea97ff 0xd6c7234e91819e) (w 0x391e02e827086b7 0x35da72bc42f1cad 0x19746504d778caa 0x37362e58dcc9943)))) (q (q (q (w 0x130a1f5c6f307d5 0x1bdc16d44c38de6 0x375e37a8dd685b7 0x387a713c6cf1c4d) (w 0x1b5c5a54e1f8a8e 0x30de2c68c369697 0x182a73ac6fd1ce9 0x7e41ed460b834a)) (q (w 0x37a637b8de887b7 0x12225d2c6bf1749 0x1bb43b544898daa 0x34f63678d3c8ed7) (w 0x390a73fc6ed1cfd 0x6946634e438b7e 0x120e3768482998f 0x18326e1c6f11b85))) (q (q (w 0x15146d8460d8dea 0x34a635f8d289b63 0x34224cec3351339 0x6945cd4d098d9e) (w 0x266e0d2899a9737 0x3882374c6d90dd1 0xebc2da4e218df6 0x39363768e4c8b6b)) (q (w 0x32b26c7c33b1b1d 0x1b645a14cad8da2 0x38d637a8e349687 0x2012011c3c30045) (w 0x39645b348058de2 0x267637b899c96cf 0x388259cc4c91671 0x1b646c74e218daa))))) (q (q (q (q (w 0x1f8630a87e09b1f 0x2f12588c6111621 0x3440114bc589b6 0xd7c1ae88fe8047) (w 0xd7e1e3848486bb 0xb343848e8b0dd5 0x1ef43af811e878f 0x240098c668ebf)) (q (w 0x2d361968b4c98cf 0x351619686fb1a89 0x17f2320c6410ba9 0x3a12020c041007e) (w 0x183c4e34e598482 0x16c6a74e858c26 0x3a4e07d80149d17 0x126a6c8c65b1b21))) (q (q (w 0x3845e04e959bf6 0x3a6601a83b09d2f 0x12aa602c5c11809 0x5227fc4ff08c6) (w 0xec274dc10301e2 0x3a7624d8dd501de 0x1e7a74fcdd51a75 0x1e647144cfd99fa)) (q (w 0x197c34b403b8076 0x3a7674e849e9c53 0x33f2750c0d31335 0x33f608c8a7f172a) (w 0x2192751c71f1bf5 0x1792752c10301e2 0x18fc4004ea78cae 0x2b0428d46478c8e)))) (q (q (q (w 0xb343cf4ea9898a 0x1c443898e949d57 0x2b40a44e958d86 0x9445964ead818e) (w 0x2cb6185830d04a6 0x217a665cccb10d9 0xba2757c00b0006 0x226e53a889b0442)) (q (w 0x3ac6071822705e1 0x3ace389853d18e5 0x3ad626684e11385 0x330e1638cc31511) (w 0x315c087c10f0bcd 0x39e62178e789d6f 0x3ae6168828516b9 0x2d1275dc5b50bb1))) (q (q (w 0x158c4344ebd8e36 0xd7e06c835e90d3 0x22fe4d188bf15a5 0x2d324d1c6d71571) (w 0x15fc6f04b4d8266 0x27526f0c7450e86 0x36a275fc43b19ba 0x36a62bd86b90d86)) (q (w 0x3832556caad1931 0x1c5c38c80091c1e 0x383608c8aae9933 0x3b0606d8e8f099e) (w 0xc4245fc9d5117d 0x1e6462a4311836e 0x1e6626784a71ada 0x672229c4531c51)))))))))) (q (q (q (q (q (w 0x15345074c558a5a 0x446334e29923a 0x3b0e22f848098cf 0x2e6a633c41918cd) (w 0x198466f4ec596d6 0x290463d4b2b9656 0x2fd2520c6150dfe 0x13dc2d44cdf858e)) (q (w 0x208c67c8c649d8f 0x6fc311820d0ae2 0x28434a41bf8a0e 0x6fa106c24304f6) (w 0x206c1a183451ada 0x10f41d787dd14be 0x327440287d10fae 0x129c08c82cd061a))) (q (q (w 0x1bc438384cf08ba 0xebe2c18744837f 0x33f2267c7071985 0x193450a48058de2) (w 0x2832632caab13be 0x3aa264ece010c9a 0x257a661c46f0b02 0x131267cc2c5058e)) (q (w 0x378267ec11108b6 0x34aa193c6f7064e 0x2ab42694d2b81aa 0x2b0e56186fe955b) (w 0x3a3c6b6c9971629 0x284c36b89569d53 0x13ee27d8dde9d93 0x162a6efc5150b15)))) (q (q (q (w 0x2d7c43745178a2e 0x139430a83bf0dfe 0x160425f4b5f834a 0x193449d4ecb88de) (w 0x1e7a329c6531856 0x3aea541c6ff1506 0x11f6294851f08fa 0x33fa28fc5831a0d)) (q (w 0x38345344529845a 0x30ae2778c9e8b07 0x327e14382851a8d 0xb9267fc2291b01) (w 0x1c3c6394d078426 0x3aee39f8a849c1b 0x3852766cdfb0bc9 0x9ca70ac6d50d82))) (q (q (w 0x98c3ab4ecf846e 0x3a9e6fd8ea68eaf 0x3b4608885630961 0x2aea769c0d314d1) (w 0x2abc5344ed589de 0x3b5e2c087e4955f 0x183276cc6570d2d 0x71c15c84551b12)) (q (w 0x32143ac8ed50b4e 0x2bec37a8de31856 0x1836277857b08d2 0x362621f8d9f0ce5) (w 0x13543708ac30ed5 0x6de0db8dd89587 0x367e16a832b0641 0x1b8c1ec86130bf9))))) (q (q (w 0xc9c36283969bb3 0xc9e2d181ff1532 0x6426f1c24304f5 0x146a76dc46d08d6) (w 0x1c5c6674edd8e32 0x71e0e38138999f 0x3b7e423860f1061 0x1b6416a832d1b19)) (w 0x1dc3 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,131952268165252),(17,257522057164194992526507319301),(22,121504424173621),(29,35666780062882016161636359),(32,13208400238713586335751),(42,1188963496839159812),(43,1188989885118226436),(47,83572548509828),(48,3791513271771204167127573205377947127421050900),(62,14942214005766452543494),(69,95668115996806),(87,130869245464505973024653331),(89,9224371956933029175443),(100,15237393441090730926099),(114,1703885825068828578298268649308164),(118,8264956585624875040796),(127,3501383072076922303766703468608220092350824471),(132,954862087519273109),(135,9003074083391570346188),(143,10256777031044749778962),(144,10256777044239291965458),(145,66195256380948201331654803),(149,534855083523274098506038673542),(151,9076626847213527654544),(155,819742003801809042),(156,963857191877664914),(157,1062976521021980845),(158,963870386419859607),(159,963870386419851410),(170,16980598910),(177,37782916828106975730901028),(191,10404346509174138716187),(197,8080516166485946712196),(210,974901),(215,129757741613093),(218,9076798002144061104275),(219,10330573032681254363144),(223,2555893124087361605546061244850201),(227,963858841145106578),(241,7969822189595674222739),(262,8892402626145748951185),(263,130869835760325128897200163),(264,12349366408),(291,9003096601389707198637),(298,1324087980348203042),(299,1324114368627269666),(307,1035927981531652258),(315,7969822193443696459909),(327,131403183644834),(346,126456052408487),(348,1884359),(357,169328347611155),(359,1148519072331473055),(365,1148520721666203798),(368,986391134744920196),(369,1148520721598988442),(388,1396149973036613654),(392,10330573032681254363156),(399,855785096552431766),(401,1148553159608295614),(403,9408924968809475268742),(429,139100770697260),(430,139100770631708),(431,102762089264516544027893765),(444,119686534117683002794442758),(446,311984466277949301900057903110),(456,1107988325019869359),(457,75566940623006105582846130),(459,1148519072331612335),(460,631422266634732817517339345030),(467,89070240825411),(468,1603340847951945795),(469,179227241021511),(470,59485062437015105915108400262820184068),(471,9408965512753342562463),(472,887298196832829572),(473,109412279795844),(474,950348591616016516),(475,1022406185653944452),(483,6369444227231715122961091739967534),(485,11953940565911115702276),(488,116561924366468),(489,125358017388676),(490,1026942225304035460),(493,84122707067025),(494,1753287),(495,89070240825423),(496,1144045712696983726),(501,1148547113099509926),(514,10884056434532395089986),(515,33551602663466231138893870),(516,923326993851793540),(519,11437733491713040113714),(520,77078097879502844098707639),(521,986377388634980484),(522,1058434982672908420),(524,128657491853447),(528,102762716471831098466869268),(529,126941195970631135958433804),(544,131955422757008),(545,116012168552597),(546,77078245480456139744346246),(547,9335178535360133816533),(553,132504909881489),(555,123159329734800),(556,1139531116543770772),(563,15052948535398095282194),(570,981902380739747986),(574,3969674219586561100392815582411545615609675780),(577,31133566489239492302782484),(580,1031443625975373988),(590,990910679573102740),(594,10330559516384881221640),(601,12483272762),(606,77077323008161509486805144),(609,140203505017022),(615,37783285735956404582653972),(617,84628386433217747979804692),(623,12544222866021097381913),(637,609136020828176198778798882968),(639,103367511427536988922372166),(645,1022641234502095135462077472788),(651,1144052309028421790),(655,77078245363381793302241437),(660,119989614136321549866778630),(661,139652339499127),(668,2150173130585465956269840052797468),(683,1135030266232471708),(685,104465953955993),(687,1825580282690812405835944039596036),(688,131957100593356),(690,103367511445551387431854150),(691,2576128492272046993798200480104454),(693,1053962173263855674),(695,12913153249393756520478),(696,12913288357932669026334),(697,12913288357382577635358),(705,26599578012717786016718868),(707,1008928926708973726),(708,1144037465621479582),(709,1144036915530088606),(711,93393098625440303915671572),(721,140200082071712),(730,250093812170447533423001124868),(734,14647192232167689969698),(749,1042378157802076468892043608100),(756,107598235323379625314517013),(759,129757741613220),(771,130857387475110),(773,1396149973036736534),(774,1148550411231879381),(780,13134581738870691110980),(782,187470289600532),(783,124826092412250233525387314),(786,126941712560545388294848554),(791,75566940623008305008754866),(792,15237560108916392214578),(793,1144045712361414830),(794,75868766168444007664091299),(800,107599010100150317097787460),(803,123315045777652445849600045),(804,269902968788186869195566759980),(809,139104127500332),(817,139104126533676),(818,1031441426414936228),(819,3490021404),(824,1648378493627318318),(825,1648386740300103726),(833,9408965512754416304303),(835,1080995317913796782),(836,123159665344601),(840,1139543212849668304),(844,1035945572240908312),(847,140195182403647),(854,12581228962302216781874),(867,8707894648066151055508),(884,619044376439724661944037318790),(885,1396185707433091110),(931,140203706269886),(932,936836693692129420),(937,247607956756579826726766428164),(938,14499438098204019703812),(939,1148550411634393271),(940,74357571995958167096451285),(941,14794766178158820032578),(942,129659803073003585993244677),(943,10883966329550874533906),(944,15089733908562725355524),(945,3547451),(946,7261699396540531299345339366785094),(947,102816551452700),(948,128450877253388956818538501),(949,13208332683068834390054),(950,14610172612439680614406),(951,139105066270805),(952,124825391170226766032961571),(953,3547417),(954,9408965510004764516424),(957,3219725),(958,237708063293524588113074192390),(959,14462598659850004201478),(960,128451984121095870547787811),(961,14794640053176776130566),(962,1387141124380139545),(963,15089787958356128956422),(964,128452353245149422426816524),(965,15053020601789300105250),(966,1144019321196298385),(967,3186967),(969,1693476612106616917),(970,9003002020299303198868),(971,3350807),(972,4353823461293957480455),(974,3514649),(975,11437373172956055093273),(976,3219739),(978,7221379650771543236788617971671108),(979,3514653),(980,3547421),(981,15033114709),(983,130568490019389275818967082),(984,1022575348745992497062811754541),(985,15385134061506068627506),(987,3252517),(989,3252519),(991,3350823),(992,3547437),(994,12282355864),(995,4482947375374922244458048463773841),(998,13909259411126936313876),(999,1148553160413692079),(1001,74355948493304302486552710),(1002,31435871731112846156939289),(1004,3547447),(1005,3383611),(1006,3416379),(1008,4353918045686252249124),(1009,12751937681),(1010,1139532766214004890),(1011,14499618272979467206722),(1014,1148555360443162791),(1018,3088713),(1019,3514697),(1020,8449410519962276364451),(1021,4611965274043434958874),(1022,1080989263283986477),(1023,14227808281),(1024,15053020595190753755202),(1025,15532708014095745040434),(1026,124824837894019089818902553),(1027,1085497267602423952),(1029,1148553159742546110),(1030,3449173),(1032,139649520476204),(1034,3088727),(1035,3449175),(1036,9003002018649834405957),(1037,3514711),(1039,3318111),(1040,1107989974287311011),(1044,89070240825416),(1045,774708206148550700),(1046,3514721),(1047,1144003375592931454),(1048,1026909785281298532),(1049,729668911339962396),(1051,31435797948646748888268820),(1052,3449189),(1053,1607906571395743852),(1056,3383655),(1058,3449191),(1059,1035916984536039526),(1062,963859390498111574),(1063,1053962173263806516),(1064,1053962173263822902),(1065,812120101569158107083519369286),(1068,132506520682669),(1071,729666712316706840),(1072,2474709017822220544144454808125460),(1073,1134996176338190460),(1074,1008895386771816544),(1075,954852191243370580),(1076,12618577296968697438233),(1077,1148544361635717254),(1080,1085493417432424612),(1081,1053962173800874068),(1085,3006743),(1086,990909029164671124),(1088,3416445),(1089,4320608862524291282464005604655240),(1091,8707894651364685938852),(1093,3383679),(1094,9003078578194030895252),(1101,983017480915911197966488092676),(1108,102266996998196),(1109,837725059920863261),(1110,619044377030187124733630783666),(1111,8191327264458147020934),(1116,10201342041),(1118,15033630809),(1119,529870376669163829950157144080),(1139,14362542169),(1142,8892402629996791455965),(1156,139646433173529),(1159,1053962173263609884),(1172,139648178307161),(1175,1053962173263740972),(1187,100065759404086),(1190,1324114368627302439),(1201,8191345281055680061594),(1204,1080995318115123374),(1214,95668317429894),(1217,140203505017030),(1227,2548021),(1229,279253417023684628),(1230,1148518522240049296),(1232,123159664853081),(1233,8449626715835140964484),(1234,8264871011734195830873),(1236,100063880069148),(1238,7895936130260004798553),(1239,1022438076189417620),(1241,1148547663124029610),(1243,6288081817707545731848874188267570),(1245,8892344074404938121361),(1247,2793781),(1257,1135035763589218428),(1259,75566940623001156505100451),(1261,103367511405016791560798230),(1263,1139541013557887076),(1266,1053966022695624867),(1268,11437512782895235981337),(1270,1144042962843959422),(1299,9408970009756571443397),(1300,1130524467246309524),(1301,15034138713),(1302,846844682090604492249562013718),(1303,102762421323925919114084425),(1304,9224480056517621768355),(1305,127005942538376),(1306,12282355848),(1307,105015642554502),(1308,16912228424),(1309,3416373),(1310,3088693),(1311,140200551514246),(1312,841834894010688850359902347284),(1313,1697925787183579228),(1314,1139540463466602721),(1315,114910106517649),(1316,132507124899985),(1317,3449141),(1318,626473226818966870711997210802),(1319,25234210844),(1320,1139548160517742805),(1321,64986552030362043277246598),(1322,228706338275416),(1323,9076761955752708694168),(1324,37783433399995283477856344),(1325,2150158270771006118228631549427716),(1326,139104396099813),(1327,3416405),(1328,140200283406496),(1329,11437841596249796960306),(1330,51512574859138353339984231542609600562),(1331,309521886043754414385807376404),(1332,169328482099220),(1333,77077212341178725563400278),(1334,15503646856),(1335,4353900024138769514516),(1336,3481957),(1337,11400556267445663858724),(1338,14647012050793696116740),(1339,106179065807071620372715647736749119029252),(1340,25942680003081725013854013281011702741382419578886),(1341,1085497264917741713),(1342,8892393618946494210193),(1343,3383607),(1344,2941285),(1345,292185284589678529463749853209),(1346,8892344075504718184593),(1347,9003042533452146950292),(1348,169328750534676),(1349,3514709),(1350,37782916774040687840886804),(1351,1148555360443547831),(1352,101166211080337),(1353,1099010815733571757),(1354,169882466189400),(1355,9003042556540749947013),(1356,123706736386182),(1357,1396185707433091094),(1358,1387164214124494893),(1359,9003002018649833939091),(1360,23576710020813959689478148),(1361,10330901836139807842326),(1362,12751986841),(1363,1108018015256764582),(1364,117659959255191),(1365,139104127590618),(1366,240188176125331214833752940564),(1367,26598397412078324008796180),(1368,3210116305033915211784),(1369,72846599242925462586622112),(1370,9076798002144061595846),(1371,3547445),(1372,9003042556543971393668),(1373,9408852908468806017184),(1374,75566055071195379099230367),(1375,3449143),(1376,100065961246871),(1377,3837386693624382169126),(1378,1108016365720871078),(1379,3449209),(1380,3137895),(1381,9076770979996407218326),(1382,1139534415213011092),(1383,819724956002148411),(1384,1711436585126092892),(1385,2150158270771006118235229424582662),(1386,2393542227302386202213211216969736),(1387,1099004216314462371),(1388,73752924434039986877177989),(1389,134702322122836),(1390,12544222866020157857812),(1391,1026909235994984544),(1392,837758600931737658),(1393,7859114700806403817619),(1394,567045152502920110435027959940),(1395,954858789118541908),(1396,1603338098971279396),(1397,13134568225872584286281),(1398,1026920231916568620),(1399,468424944620576788),(1400,13909241395078958186516),(1401,91270472212616),(1402,187474652233816),(1403,35667149015778442175086612),(1404,14020088513050138288157),(1405,9408839395470833500310),(1406,12544177830023884120084),(1407,1531271707766587412),(1408,8302007694811517321352),(1409,8412544058910582046852),(1410,3416421),(1411,1603340847884836900),(1412,828762948495523990),(1413,855785096552407190),(1414,15385147566806989709348),(1415,12282355862),(1416,255046176864330879080394727460),(1417,105015910989958),(1418,1396149973036736550),(1419,140204511707319),(1420,1387138925356941332),(1421,828758549710790792),(1422,96218274619528),(1423,2743242137649885606854581325556615383649689620),(1424,13245230674816619020324),(1425,102762089264516543759417349),(1426,1148557009375518910),(1427,1148557009576886492),(1428,77077913394049357761151110),(1429,9335178535359798354125),(1430,421969743184182849975524084990973204103172),(1431,1139548161054703709),(1432,1139543212245663908),(1433,1099008066954502340),(1434,1535756613347213332),(1435,125906430828680),(1436,12544222867120810532893),(1437,169328482099236),(1438,1107988325019869207),(1439,12544339963460102823956),(1440,56830784998207272559928974162472091673),(1441,65289853518022464668844180),(1442,1148555359034204350),(1443,1148519072331612310),(1444,9076838541684244783250),(1445,129757741490339),(1446,7932955736241769693331),(1447,94905362862214706264162330),(1448,105015709917320),(1449,123707810316445),(1450,108203214751036998446268454),(1451,3121493),(1452,131403988983944),(1453,140203907481775),(1454,11585127269531094761514),(1455,454910296507981849),(1456,99135754527523827993837585),(1457,103367511432038939215175702),(1458,860289793879400594),(1459,421967250557172199599835663569579493425156),(1460,140203236540591),(1461,3984965149813752881188),(1462,8892344075504449749137),(1463,12751995033),(1464,125909249728645),(1465,1148550411634393278),(1466,138548934877212),(1467,9408947495606859612343),(1468,8449581680390569140357),(1469,1099010816002007236),(1470,1099008066954502307),(1471,9408965512754617917659),(1472,1108018015256764614),(1473,1148557009375551696),(1474,132506923606224),(1475,1148557008972865765),(1476,140203907670224),(1477,138548935122972),(1478,9003002020299101733012),(1479,729669461565677652),(1480,1148555359906701527),(1481,9076793500193768792262),(1482,3383639),(1483,1387155418031357977),(1484,9261278953679904940192),(1485,468422743315333156),(1486,139103656787996),(1487,255045572327589054522597621764),(1488,1693410641006108727),(1489,7932928714643804045465),(1490,1040457420353495219),(1491,940942028867007175288410570788),(1492,128655344099495),(1493,6789149506834017755287),(1494,139654889193569),(1495,139104395854029),(1496,1693418337990279241),(1497,206715098931273),(1498,132506990518469),(1499,77077913344507564514754769),(1500,139646433304677),(1501,102761941677051505598177305),(1502,17047617661),(1503,102762421323925919114010644),(1504,30528587061584316315639828),(1505,106393699810843989130215456),(1506,1032473428561996332260836057124),(1507,206715166064695),(1508,102762421346442267177754644),(1509,9261121310098747441318),(1510,14610298737421724516418),(1511,17047142519),(1512,968375087236694163),(1513,1040435979876753586),(1514,226507315019864),(1515,170981977817176),(1516,64987511238522682488291475),(1517,1139543212379906244),(1518,65289853454972069885542548),(1519,13208400242012121243718),(1520,125908376854661),(1521,1053967671761666148),(1522,12349341759),(1523,3837377679276154200109),(1524,9113790571682373214404),(1525,11437512780696078565398),(1526,26598323611591230288461832),(1527,29319587310865558299418632),(1528,73753109104167449840492708),(1529,1085497268340654251),(1530,27808540860944495759736852),(1531,10805747849),(1532,9335178535360469369037),(1533,77078245471474781429055651),(1534,1148550411634622662),(1535,9297974253752878801020),(1536,84628054391824420939399176),(1537,14351864145614343290884),(1538,1099010816002007204),(1539,134706349531311),(1540,12148064420),(1541,1693418337856061513),(1542,12752183456),(1543,1148550411634647238),(1544,122514613606123305572604533166443140792324),(1545,15385071002865149583433),(1546,9297974263098257735804),(1547,1139540463466594500),(1548,7822230225905956069522),(1549,108203214782563847118823462),(1550,1387155418031472665),(1551,1139541013557977306),(1552,9076653869361651925167),(1553,132507124867277),(1554,135805525598381),(1555,11437661434118532382758),(1556,9408924968811958116486),(1557,9408947486809692741830),(1558,1148550411902910637),(1559,27808540860944495759736861),(1560,9298154428528259072029),(1561,9297888682611179692156),(1562,10330856773201271357448),(1563,116558433886297),(1564,1071983720276877478),(1565,140203907711207),(1566,12349145127),(1567,76473782561672965809545428),(1568,1085498367919530129),(1569,1071986469458567338),(1570,1139540462795399294),(1571,132506990682257),(1572,77077913394049357760962694),(1573,75566645439072129009475747),(1574,140203907711151),(1575,2190757759251544668352068463411268),(1576,15384998937023700443156),(1577,35667149015778442174963732),(1578,85837312243812533516058644),(1579,132506990682317),(1580,94905178111042243969392659),(1581,1860053724232704050),(1582,10883876259756947587076),(1583,31060032041904160473561125012703293039438213578768),(1584,7099685189522523655457626275430420),(1585,12544182333624451440660),(1586,139104127500388),(1587,75566940623005555088785586),(1588,100067638698036),(1589,1387155418434150425),(1590,1139541008322428956),(1591,999917328065290387),(1592,1540282755446382614),(1593,1139548160853319900),(1594,11585104751532957949978),(1595,84628054328761381772492817),(1596,9408938480160462266546),(1597,881516070650823149021578207252),(1598,564532698138107373520033136656),(1599,1531274456747122755),(1600,12147064860),(1601,101166076723239),(1602,1148553161084854494),(1603,59489889687644719326815724927050891286),(1604,13134568228071808999492),(1605,94905178124557991190732831),(1606,126035018231859363464044579),(1607,1085497268340654255),(1608,14056833363716612849684),(1609,3579060210200035606557),(1610,75566940623001157109194899),(1611,8892398122548403322938),(1612,140204578832588),(1613,1099008066954502308),(1614,9335119977568653639776),(1615,16783329056789603116392428547187294214),(1616,1085497816955330684),(1617,887309743919513732),(1618,262469585527588075253608267780),(1619,9408852907919050186912),(1620,963870387829194903),(1621,8892344072205713907872),(1622,76473782489603825892761810),(1623,604183656060523896177241505996),(1624,73752887702700670785831116),(1625,1099004218327990453),(1626,1135009372893569078),(1627,567041827846105093127747567750),(1628,3837337146331765317661),(1629,1139543212245614718),(1630,1108012517295702182),(1631,304564685535939171768556896278),(1632,84628386437707053687554068),(1633,5172633493307874108342654270357656),(1634,2190757759251544686370865824809028),(1635,3136225745947647483926),(1636,2793783),(1637,113945612425733335698653254),(1638,1139531116745236628),(1639,77078097897524392185446578),(1640,1022571721747150195846537592854),(1641,99136972084698533870510150),(1642,9003002018649968648388),(1643,9002984003701568995421),(1644,2941257),(1645,19608344260406572436250161416688418884),(1646,103367511432038939215175750),(1647,27808540860944496162414612),(1648,609131789255712101706524459157),(1649,13134969048988400787554),(1650,65289853454972069885542553),(1651,9003002018649834405909),(1652,9002970490149544894533),(1653,1144036915731415198),(1654,1004420376862843026),(1655,9113790569483148492948),(1656,1031449121452834983),(1657,968391031162069145),(1658,12544240881519320178708),(1659,982944339723124794798035222532),(1660,102266795630643),(1661,226506308231241),(1662,9076798001593163866135),(1663,107598382906348209667743789),(1664,14462814860124271362078),(1665,12348547105),(1666,881445952805698035491350847497),(1667,6863008549520194969746),(1668,9335137995816192082124),(1669,196270745256024),(1670,35667296643782474791059492),(1671,9408839395470833500358),(1672,16912957498),(1673,40545916536407217510339082344980717604),(1674,5071211541165355067697820354396340),(1675,127005875183752),(1676,7969817686545936883848),(1677,140204511649967),(1678,468422743449575460),(1679,1148555360108110007),(1680,3837377677628094578708),(1681,1148541614467752093),(1682,9335079445721561866444),(1683,954846687443263509),(1684,127005942538419),(1685,12544348967910376710169),(1686,7969822190145161576581),(1687,1148553160010981566),(1688,9372031487262213144750),(1689,77078245457963983621005446),(1690,9371761239394169684094),(1691,1148555360443703471),(1692,1507463),(1693,544758907139085341769740632196),(1694,1139543212379906229),(1695,1058469072567173276),(1696,1144013822228578430),(1697,125906430525573),(1698,1040432131384688790),(1699,2150185509078721673959301611405318),(1700,101166680703109),(1701,12349390981),(1702,1053962173263577112),(1703,73752887684684622807072900),(1704,950359038251647110),(1705,7859263336088861835398),(1706,77078245480485829914345686),(1707,15973802119),(1708,2535603290470878943056946906439748),(1709,7896030720696392024215),(1710,887310292803158149),(1711,309521886043736399437541646361),(1712,1039906509295987820911399493677),(1713,1148549311585779872),(1714,132507124891809),(1715,116561924366485),(1716,9408852908468738457753),(1717,812120101421584147895967424520),(1718,1391646373409366054),(1719,604183656060510382628975837316),(1720,102762421346442267177754649),(1721,101166076797061),(1722,999917878962077875),(1723,1085497817693896828),(1724,1107988325019869350),(1725,102762421305909871135760404),(1726,127008962560183),(1727,135805525598372),(1728,13134568225872584187940),(1729,131955422699664),(1730,1112518866104737967),(1731,107598235323386771469148165),(1732,38085258972452033805811718),(1733,534854781291855223645763944593),(1734,9002839869819446263941),(1735,972894629648547993),(1736,9335137999113988522038),(1737,9408951989860101210270),(1738,138550679707702),(1739,37782658519623655907237908),(1740,2535603290470878943056946906439753),(1741,2535603289261842402443279603408941),(1742,1148553160145223870),(1743,1107989974220185766),(1744,1148550411903025342),(1745,1148550411903082704),(1746,138550679953462),(1747,1391671665398423588),(1748,9408970007557279768726),(1749,16175186125),(1750,1148553161084461231),(1751,1148553161084395695),(1752,8302007727800557240468),(1753,9335106465120168362038),(1754,11437373172956055117849),(1755,9777071615334374490116),(1756,140202833862855),(1757,15369412774),(1758,9076798001594171441305),(1759,1825629815405912092242252031639556),(1760,846786653983331405525146026057),(1761,3210116308882340356121),(1762,123615100264523036400721926),(1763,9408947495606859612326),(1764,1053963823134769180),(1765,9298212976966775767068),(1766,130307496837164),(1767,1148548761762529414),(1768,114911314493585),(1769,9076838541685452750994),(1770,9003002018649834406021),(1771,140203706245335),(1772,13208332681419566948390),(1773,881482829618542760213879627849),(1774,7010591510956984156304),(1775,1144036915261628574),(1776,631424986976153430005078163590),(1777,125906430894216),(1778,8486204891526913531925),(1779,238047824592932),(1780,9408938480159858057399),(1781,128657491853384),(1782,75566940623002805772632227),(1783,6346382552037966684181),(1784,604183655912936430038829662345),(1785,73752887684684622807072905),(1786,1148557008570065101),(1787,1053968771273293926),(1788,1148555360108077239),(1789,1053968221517553861),(1790,1026922973514604573),(1791,95668317397126),(1792,1053965472738410592),(1793,1053962173935091798),(1794,544759509646406076895413289100),(1795,837767947586076827),(1796,631424986976036317172239302790),(1797,40878142403238244656586332739084689557),(1798,1148557009375502556),(1799,140204578537635),(1800,75566940623001156840734867),(1801,9372085528807870210174),(1802,9408970009756571443364),(1803,138553900974177),(1804,8264916019689566937125),(1805,812120101274010199155186147398),(1806,16107995241),(1807,1139539363417989216),(1808,9224412494277075681463),(1809,77078097856988695796269234),(1810,76473450488750592482508852),(1811,1139539913710534820),(1812,9298154421375527026716),(1813,138546786959388),(1814,138548666441752),(1815,702618172557680668),(1816,6653284013773808845578436851466244),(1817,76473192162267170082062360),(1818,77078245340847849830817926),(1819,8449617691592382103648),(1820,113945612353666944493731862),(1821,163424407381511107640194809860),(1822,1008905833407463520),(1823,103367511405016790553763859),(1824,1765480330611736622),(1825,1139537714687279268),(1826,8338730053320861573163),(1827,828753601908383889),(1828,103370942634526338850676806),(1829,1053962173800874181),(1830,103370979460460491859222550),(1831,1387164214124453908),(1832,73752887684684622807212180),(1833,13134545706773861965860),(1834,1026915278745280556),(1835,15302434957),(1836,1135006622973837436),(1837,1387155418165714973),(1838,8486533697737938059366),(1839,414379549934395411),(1840,76473450488741795987030100),(1841,9335106469518751998149),(1842,9002839869818506780819),(1843,15200603562677809987652),(1844,9003033526252892094612),(1845,129661131472797063147208712),(1846,10404346509172259651611),(1847,886400735498763035597200678959),(1848,3166831055063687135480226230592248869797658630),(1849,131953543389330),(1850,999917878961954963),(1851,132506520780973),(1852,14228693133),(1853,1531274456680013844),(1854,1139543212245655716),(1855,12618036868861838139465),(1856,9224484556820459643050),(1857,102762421305909871135793181),(1858,15301681255),(1859,1139543212245655748),(1860,7969822190145161560209),(1861,604183655912936430035876872329),(1862,76473302901284455144849452),(1863,1387155418165714969),(1864,169330495365139),(1865,8855396511171925418130),(1866,76473819455154515420578005),(1867,30528587061584316315639837),(1868,887299847174111366),(1869,1080981020705308821),(1870,604181238061297200778131513478),(1871,604181238061297200779406622854),(1872,2287643992258494275606),(1873,9261319493223376789691),(1874,8265100711259184210016),(1875,604187585586005030628732084429),(1876,3136225745947647590425),(1877,11437373172956323569689),(1878,84628054238689389359341587),(1879,89070643503128),(1880,1387155418031431685),(1881,1139543212245655771),(1882,14362026069),(1883,73753367390111328970219732),(1884,11585127269531094720547),(1885,631422266634732819714751594641),(1886,1148541614467563707),(1887,103371053314990781107970127),(1888,3210116305033915269145),(1889,12544200351321898524692),(1890,3984965149813752897572),(1891,68010268698601198112211096),(1892,1103508359388889140),(1893,9408947483511224983702),(1894,73753182913663392619905237),(1895,125906430771363),(1896,103371385505016089722675270),(1897,1387138925356883993),(1898,9408852908468738891936),(1899,9408979008708549451930),(1900,132506520781005),(1901,959382731590189211),(1902,9408839397670125191322),(1903,8486529183691675041897),(1904,959367338091774085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444493,get4 s2444493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128c7118a270d99 0x127c3658d8e944f 0x2d3616a8b4c9b1f 0x38c582847d1789) (w 0x1bfc41b886f019e 0x6941df84db0c2a 0xac09f83da819f 0x1bdc5bb402b800a)) (q (w 0x12c440a86fe81c7 0x2dde2768b9a88fb 0x151c24d4bc58c2a 0x3b9626a86fe9dc7) (w 0x3b9e20584170cd5 0x3342774c4ef19a9 0x371a399c4b10e66 0x13b46054dc78de6))) (q (q (w 0x3bb627586fe9dd7 0x3bbe2a38e9518e5 0xd2e1a582b70519 0x2a1a778c0d509a5) (w 0x2a1e36b82d5065a 0x2dfa779c2c71539 0x15047194b7f8e32 0xd0c1268e449c67)) (q (w 0xb343b187d90616 0x3bd6148821c9c8b 0xbba38ec71d1d45 0xdd458a4a7394e6) (w 0x334434f84b09d47 0x1a7e08c8b95100a 0x2e3277bc0910ef9 0x61c0eb4b8d8772)))) (q (q (q (w 0x36606c8b229df3 0x9ea591c57b1909 0x12d41ee4efb843e 0x3bf63838630896b) (w 0x1d0c77fc2b70c6d 0x127c35e8c669e03 0x126a781c6d1199a 0x2400883b1076a)) (q (w 0x872782c4190026 0x2542783c5c90c5a 0x3a82784c1a50dc6 0x1c5c3414ea18232) (w 0x3c2e67c82e88d07 0x1d0a5f4c6af17d1 0x2d0a317c7170c5e 0x3102786c2d901e2))) (q (q (w 0x47a787ca3f1d76 0x706187830b0382 0x2a063b58a811b01 0x118c6528d470c81) (w 0x109c22b464188ca 0x5dc0bc8a76994b 0x29de384834516ba 0x3c461cf831d02d9)) (q (w 0xf3c1248e69110d 0x49c26048878db2 0x34a45e9412788e2 0x3c4e1228d729cd3) (w 0x69416387090c61 0xb2e06382ca9e2b 0x333a78bc3750c15 0x33a42ee4ccf8de6))))) (q (q (q (q (w 0x2c144408ba699d3 0x184c1ec869e974f 0x2d646b2469f8dc2 0xe9404581fd02ca) (w 0x2d664358aa50fc6 0x1d662bd8b230eb1 0x2c8e32586570011 0x2a6278cc04b07e9)) (q (w 0x1c5c6fb4f1b8cfe 0x1d2c50f4f1d8e32 0x286a790cf1d1e3f 0x3c84205840d1d4e) (w 0x2872790c6b10d82 0x3c962a38f238e96 0x3a5674a8c731435 0x127c250853b1bf5))) (q (q (w 0x3c8a711ce231e4f 0xc9c50d4f2986ca 0x1d2c3a78a1f1416 0x19aa795c32b119a) (w 0xd9450e4f2d911a 0x1bd43a14f2b9e56 0x3cc63a68a1e9e5f 0x3cce38987111bed)) (q (w 0x16d41a48c9f0ba9 0x1c9429b8527032e 0x21bc3ed8b051102 0x1c1c30a8eeb10da) (w 0x327e06880c50c86 0xb344f088cb1392 0x340c0a44f358dca 0x29fc3b9879f1e6f)))) (q (q (q (w 0x2724775886d10f2 0x280408c84d91e6a 0x263416683631232 0x3cac4b986e5069e) (w 0xd8449c8365143a 0x30ac52089f49e6b 0x21bc50f8a5f0dea 0x27242768eeb0e96)) (q (w 0x272464f86430572 0x24644f088cb1e6a 0xb341b0893906c6 0xd3c4c68365143a) (w 0x232e79589730dca 0x1d1a4f0c4ef0979 0x19dc31b88ed0696 0x3c9c35d86b90c96))) (q (q (w 0x9242368d3b1c46 0x32dc1798e5d0472 0x37da179c361119a 0x151429d859f1b46) (w 0x192c2bb8df6993f 0x28fc7878a850cae 0xe9269dc8cd073e 0x2a641d24e238b36)) (q (w 0x34ec71187470cfe 0xbcc64fcc9f1c47 0x233406180d513ea 0x3b2450983631232) (w 0x327a72ec2e71196 0x1a2c6244c9f919a 0x3c9e2d485a70e8e 0x2ca432b864b1bed)))))) (q (q (q (q (q (w 0x233469d8f270aee 0x279432585ec9e4f 0x211c2e18f270932 0xbcc17c810301e2) (w 0x2edc1cc42f3993e 0x3c74500845b1722 0x18e432b8d5f14ce 0xe921ccc535119a)) (q (w 0x27962d68455147e 0xe644f28d6311d9 0xe664668f271852 0xe924f2c6bb1b39) (w 0x27d427283990b42 0x39741738ec905e6 0x263438388cb1426 0x24641b28a1d069e))) (q (q (w 0x29fc5324bb786c6 0x1c94533887f08b6 0x280415c8a7d0c72 0xdd451f873d037e) (w 0x1b9416688cd176e 0x14d43968f2b12e6 0x27d427283990b26 0x39741738ec905e6)) (q (w 0x1c1c50588cb1426 0xd9450e834f131a 0x2e4243fc3631232 0x6fc6118a011e3a) (w 0x164c43f874706ea 0xe643968f2b12e6 0x3b2417989f509ca 0x232c5098e5d05ce)))) (q (q (q (w 0xd3c4c687071416 0xd8c48c8365143a 0x27d427283991c46 0x24644668e5d05e6) (w 0xd9450e870706c6 0x3b24509834f131a 0x3c7c1738a0b1196 0x28743a78365143a)) (q (w 0xd9470b41bf86ca 0xe94466886a85e7 0x23dc7948a1f03fa 0x286c1798a0b037e) (w 0xbce1c28ebc837f 0xe6608b81db0291 0x52418881b91459 0x1dcc4368b9514fe))) (q (q (w 0x1d120dcc11710f2 0xc4637a857b1b52 0x32243fc81f18c1 0x22410040c982f2) (w 0xcdc0df42018106 0x232e2a38e94837f 0xc32532c6151391 0x11745174a7d86ea)) (q (w 0x280443584fa945f 0x43c64986bb13ca 0x3114286850f13ea 0x32ec33b84271bee) (w 0x1a5c2c688cd143e 0xd544c682c70d1e 0x1d3c50e86550d9e 0x284c3a681bf12ae))))) (q (q (q (q (w 0x2ede163834893cb 0x30a623484f1093d 0x279448c836b1c2d 0xf6c075810e93cb) (w 0xf843198a37081a 0x2c3c6ff85a3074a 0x195434786cf024a 0x358e12d8ece993f)) (q (w 0x115a6a1c05b1a85 0x39dc11f842514f6 0x36761b9865910b2 0x1f8c6ff8daf1339) (w 0x267619885a30dee 0x3cc26d4c8cd1e62 0x2f126d4cda90716 0x24e470bc2c70452))) (q (q (w 0x255c1a98367131a 0x388e4e488f7037e 0x2f1272ec3551319 0x18e45b5c61516d6) (w 0x27c0518efb0d2e 0x23dc19881bf12ae 0x189c4034e959392 0x22c16783e1081a)) (q (w 0x388c1008d651d2a 0xcc44f2858d119a 0x36a447b89c909d2 0x28477d8bc48403) (w 0x23dc198869709d3 0xb1c4668a371392 0x6fc4ab837f131a 0x272427488f6900f)))) (q (q (q (w 0x263416388cd146e 0xe940df895706fe 0x27946d483310402 0x36a44f288071a62) (w 0x8041d283870b46 0x19fc6b242018662 0x233443583a51bfe 0xcf43a68a1f0b1a)) (q (w 0x1bd451f8e0889d3 0x8a45e289c8900f 0x23dc1b489391a63 0x27943a78a1d09d2) (w 0x255c1008973058a 0xb1c1744201837e 0x19a6216866889d3 0x5666ff8159161d))) (q (q (w 0xf2c00f802105dd 0x8061008a1a8043 0x2796248849902e5 0x2a3e37b870f151d) (w 0x8045058b991e39 0x255c1638e5c9733 0x2d7c4e44da9837e 0x23dc0df89571426)) (q (w 0x388e6358e5c9c13 0x44453f8ea30621 0x2ac456a87c31402 0xc9c4b982c51d1e) (w 0x80450581a5119a 0x13940df895701b6 0x9340258f1f11ee 0x39f450e827304f6))))))) (q (q (q (q (q (q (w 0x38241008a0b1436 0x19545228eb68623 0x28fc5944ad58d9e 0x14d45464b29988e) (w 0x62c0c2898d1232 0x37dc2bb84731dba 0x2ca431c864b0cae 0x2874016874b143e)) (q (w 0x80450588cd15aa 0x23dc0df895701b6 0x91411b8847043e 0x286c4fa8e090622) (w 0x280426c85828623 0xc9c1798a8d92e6 0x28743a58a1b143e 0x80450581d906aa))) (q (q (w 0x23341a9891901a6 0xbce0df895711ee 0x29863a58a61143d 0x298653083551439) (w 0x109479942f385e6 0x19547438c730d2e 0x27247758a131653 0x1e1451d886f1436)) (q (w 0x6942a3836b1232 0x255c47b82011416 0xbcc4c68311037e 0x24e47798a129cbb) (w 0x15241b38a3b1a76 0x3a843cf89190fa2 0xe944b98a0106ea 0x286c50f83270c1a)))) (q (q (q (w 0x233472e8a1d0e96 0xc4447b82011416 0x255c179898d058e 0x18345464d3b837e) (w 0x1d2c50d8a1f064e 0x34c0ec8311119a 0x282c69d81f71232 0x6fc4ab88f70402)) (q (w 0x27247758a12951b 0x23dc0d28cbb1a77 0x282c2a381bf12ae 0x34c45094cbb8402) (w 0x28741b48939058e 0x23dc0df8957151a 0x286c59482f3131a 0x282c5468a1d0a8e))) (q (q (w 0x3142179c3110402 0x2b5450543118a6a 0x21bc23b8d3b0402 0x255c47b81a51476) (w 0x25ca546ca1b037e 0x388c4ab4b298662 0x2a3654688f7037e 0x34c648c83531319)) (q (w 0x2d146fb85771d8d 0x28fc33b8f1d1892 0x1a5c623868f08a2 0x11dc1008a0b119a) (w 0x1d2c50f8a1b005a 0x2a3450e81bf12ae 0x1d1c78d8ec69893 0x2a1451f4d3b968a))))) (q (q (q (q (w 0x37dc2bb8d3b0742 0x233432b864b1e3a 0x11dc17982011416 0x287c50d8e09005a) (w 0x28740df89570e96 0x211a546cc49151a 0x2dc428d8237030e 0x35fc39d8df70116)) (q (w 0x19dc33f86bb0d7a 0x1a3c79084511bc2 0x3bac5098697188e 0x80450581a5119a) (w 0x27d40df895711ee 0x379239dc9c9151a 0x25cc0458a690a3e 0x1d1c54286f70cfe))) (q (q (w 0x11ac38c85771a5e 0x23dc1008a0b119a 0x2a344fa81bf12ae 0x16ac2288df6908f) (w 0x311e1008a0b1b42 0x31261008c571415 0x1af42cc8ce714d1 0x1d0c34989730d5e)) (q (w 0x3c746fb8677162e 0x255c4238c471892 0x282c54689f5037e 0x1cec50e48478402) (w 0x211c51d886f1976 0x1cee54689f50e5a 0x2daa423cab30e8d 0x2ace50989390452)))) (q (q (q (w 0x6fc4ab86570cbe 0x2aca623c63911ee 0x311c6fb864b0c9e 0x1cec31c88470aee) (w 0x255c76a89c911ce 0x2a344fa88f7037e 0x1a5239dc2011416 0x37dc33b8da10b2a)) (q (w 0x2a344fa85450a76 0x1a52423c2011416 0x2a6433f87470b3a 0x282c46688470e76) (w 0x3aec34a473b8402 0x28ec3c289190a92 0x1834500879f0fa2 0x263467c845512e6))) (q (q (w 0xe841c28a3f0716 0x23dc466873b06ea 0x27d417981bf12ae 0xe861008a0b151a) (w 0x3c8a39dc2bf07c1 0x2adc53480c3159a 0x255c1008a0b10f2 0x211e54689f5037e)) (q (w 0x1d2c5098d770d1d 0x6fc4ab81a51dd6 0x211c5944a9991ee 0x22c6fb86791532) (w 0x16a422a857d0aea 0x233427785af1956 0x27241d08a1f05e6 0x8045058a8d13ea)))))) (q (q (q (q (q (w 0x2a6c0698d30908f 0x23dc55b87d914d2 0x3a9a3ecc1bf12ae 0x19545228f330e22) (w 0x287436a8c731d66 0x21e4775874b1426 0xcc44b981190fb2 0x6944e488471402)) (q (w 0xbcc0df895711ee 0x8045058a8d13ea 0x282a3ecc3a1143e 0x2a344fa82011e4a) (w 0x1f621d0c3a1143e 0x286c17983a10746 0xe862358df685e7 0x16a23ecc1fb16d9))) (q (q (w 0x2a5472d48478afe 0x282c0fe8a6091ef 0x2986179833d0402 0x16a450e8b591e3d) (w 0x337450d85631d0e 0x2bfc37f83b907ca 0x28ec5ca8a8b10de 0xbac28e87c30f96)) (q (w 0x7f40d288cd19be 0xb1c19e84cb08ba 0x8045058a61131a 0x27240df895705e6) (w 0x192c33b868e87cb 0x329c6558df714c3 0x7f43a58a1f1436 0xbcc1008a0b09ea)))) (q (q (q (w 0x282c27a88ca951b 0x232e36a82f30402 0x27d44658a8d1439 0x1d6455d43e587ca) (w 0x1d2c50f8a1b0dea 0x7f44658759943a 0xbcc1008a0b09e6 0xb46b48a1e9533)) (q (w 0x7f40df89570e96 0x2ace1008a0b05e6 0x282c5598ad51439 0x286c54c89f50402) (w 0x28fa1f2c3e51402 0x1dbc2bd8b450fb2 0x282c27988cd143e 0x347254cc2f30402))) (q (q (w 0x27245328abb89c2 0x23343ec8a3712e6 0x8a41008a0b05e6 0x47a3ecc1bf12ae) (w 0x6ec143867110f6 0xd141a18735015a 0x1f0c4cd87db1116 0x26341558b190e12)) (q (w 0x2c4c045897319f2 0x5040d288cd146e 0xf94509822905e6 0x21ee1ba81bf12ae) (w 0x16bc2a7833d0f8d 0x158c2be887b08aa 0x129c14a81fd0fb2 0xbcc1008a0b09e6))))) (q (q (q (q (w 0xf945098a1b1532 0x1a4a3eccab3143a 0x7f45b7487b8e52 0x80450582f3131b) (w 0x34923ecc7d91533 0x151c2d78ee9084a 0x282c27981fd0da2 0x27d43ac82f30402)) (q (w 0xbcc0fe84f30fb2 0x1d661f282011416 0x25cc68e84d51391 0x32ac6fb8677162e) (w 0x286c5cc8a65194e 0x7f450e874b143e 0x13d40df89570452 0x1f6617982011416))) (q (q (w 0x2944656864d0741 0x13d40fe8cab1e66 0x804505854705e6 0xe8650987d91436) (w 0x204c55b8da905dd 0x284c11489c919ea 0xe844fa81bf12ae 0x1f661f287591402)) (q (w 0x28743218a651d89 0xe844fa84cd0fb2 0x284c11487591402 0xf960df895707ca) (w 0x2e445008a8d0741 0x2e646538df70cee 0x36c43a58a1f1436 0x282c17981fd09ea)))) (q (q (q (w 0x1d661f280c30402 0x232c56683a11401 0x8045058759143a 0x2e721d0c3e50186) (w 0xf941d089f501c2 0x2d4a3acc1bf12ae 0x1d2c50f833d10d6 0x80450582f3119a)) (q (w 0xe844fa80e11232 0x255c3ac8a1d07ca 0x3a0469b43a1837e 0x3c7433b864f0512) (w 0x11442bb808b1bee 0x16bc2d488471376 0x282c17981fd119a 0x287c1d089390402))) (q (q (w 0xe92144ca1b0e96 0x1b478780a502ce 0x30b42bb8df70cbe 0x7f44668455150a) (w 0x287c1008a0b05e6 0xe8449c8a1b0e96 0x28fc54c41678512 0x1d2c50f88cd02ce)) (q (w 0x23b46208dce82cf 0x15146fb86770c9e 0x59c01689f50a76 0x23343a58a1f1436) (w 0x80450581bf12ae 0x28720b3c3a11272 0xe8449c816706d2 0x348c3a588d882cf)))))))) (q (q (q (q (q (q (q (w 0x6fe53f879f1182 0x11c021833104f1 0x154420c4201914e 0x1abc35a84c08513) (w 0x11c021827485e7 0xf9637a84c48743 0x1d66023804315e5 0x116c22e83e51181)) (q (w 0xbca1f2c049008a 0x2c02179c049008a 0x34c573889709ea 0x1fc021804501c2) (w 0x1f660618087010a 0x52a423c5231d85 0x22dc01c81491dee 0x229e21a86968073))) (q (q (w 0x102c22881910362 0x646468800b010a 0x22de379867b16fd 0x87c34f8759112d) (w 0x184c37f8d1d10da 0x22cc45188b702ce 0x29ac2d48363098e 0x23440c884190aee)) (q (w 0x804372874b105e 0x34001800b06a6 0x1d661b588d48323 0x1c470241918322) (w 0x1fc001800b06ce 0x64420b840d010a 0x232460788cc80ff 0x23044598bc11766)))) (q (q (q (w 0x1240068b8f1ad2 0x8040fb807f0186 0xddc08c8038810b 0x27840df88c1135a) (w 0x214757810b13d2 0x28ec53f879d10de 0x228c53487c30f96 0x1d2c41788d106c6)) (q (w 0x2b84166836b11aa 0x12400680030016 0x64c10086e50602 0x7dc03f80c30b1a) (w 0x1a7c67d403986a6 0xd8c451407f89ca 0x2c2a48867005a 0xc2a788d5001a))) (q (q (w 0x192c34640398072 0x3b7c33d8d56810b 0x21943a787588217 0x34001800b0072) (w 0xda412583a08073 0x3834001800d06ca 0x133417988c08323 0x64446841bf898e)) (q (w 0x34743048ede8323 0x219c46481bf0452 0x1b4c36886cf1146 0x12402386b30d5e) (w 0xc005800d0402 0x172c1258274837f 0x11c021800d0006 0x10c56a88c88087))))) (q (q (q (q (w 0xbce1b48365008f 0x19547598a451d99 0xd9417980431192 0x23141b4889f037e) (w 0x64446c874d11a2 0x6462a082888087 0x10c21384310d2d 0x228c1628c2e8513)) (q (w 0x1474419820106ca 0x20bc1f284dd0072 0x143429e88650e9a 0xc021819110ce) (w 0x42a021c00d0016 0x42e00680030016 0x234414480430831 0x8a42638d1c8087))) (q (q (w 0x3554464810b1596 0x228c31b86bb0b82 0xd541b2889f051a 0x20bc326867706d2) (w 0x16343a68d3f11a2 0x3400180450016 0xe410080870092 0x1160218711082e)) (q (w 0x23142a38369008d 0x13946294045808a 0x1161b28044808f 0x2342043c63110d9) (w 0x6fc3954045808a 0x1c441b4864d113e 0x10e46880450086 0xb1454e82291b4d)))) (q (q (q (w 0x131c25e89ac808b 0x20bc10083010092 0x34001800b0e96 0x10c46a874f118a) (w 0x6fe19b8d388323 0x303c0b386131165 0xcf40c886ff0216 0x1d2c41786e50092)) (q (w 0x29a451d886f11a2 0x20cc3a788c50fb2 0xc005800d0072 0x228c100804311aa) (w 0x59a001cd39037e 0x17c415c400b9466 0xe62f883e0801b 0x59a021c5bf02cd))) (q (q (w 0x19ec0b340498b8a 0x64630181668217 0x59a0dfc60902cd 0x181c0b342018c0a) (w 0x99e2f882668513 0xad2146c5f10d0d 0x1bec0b342b58be2 0xbce2f8886a8573)) (q (w 0x59a1d0c6f902cd 0x98c0b343e18de6 0xf962e3816684c7 0x59a20cc67502cd) (w 0x1a140b344bd8d02 0x171633e81668b7f 0x59a12ec25d02cd 0x9840b345c78c02)))))) (q (q (q (q (q (w 0x996132816684c3 0x59a300cb8702cd 0x2fec0b3460396fa 0x181e5c481668c0b) (w 0x59a09dc13b02cd 0x301c0b3460996d2 0x19ee4c181668ceb 0x59a33ec9b302cd)) (q (w 0x303c0b346819876 0x1a1e5ed81668d0b 0x59a379cb2502cd 0x2a9c0b346f99936) (w 0x1d665b981668df7 0x59a3eccd3302cd 0x2d240b348339a36 0x225e65e816690d7))) (q (q (w 0x59a44fcdd302cd 0x37e40b348a394da 0x22de71081669167 0x59a1f5c3eb02cd) (w 0x130c0b348c19666 0x231654981668987 0x1a62464cd2902cd 0x17c46ed46998be2)) (q (w 0x23365d281669197 0x59a468cac502cd 0x29340b348d59a12 0x23b669e816691b3) (w 0x59a48ccc3f02cd 0x35f40b349399c86 0x25ce5e9816692af 0x59a4c1cd4502cd)))) (q (q (q (w 0x345c0b349ad9702 0x26ee61c81669367 0x59a4e4cb2b02cd 0x17c427d47578eae) (w 0x25a62f8896889f7 0x59a4f0cdc702cd 0x39a40b340e381c6 0x2806667816693eb)) (q (w 0x59a3e7c7cf02cd 0x17c45ac416797fa 0x284e2f88c9e9417 0x1c922f8c5f10e75) (w 0xe343a3473b967e 0x1b447714a1b8cfe 0x131c27289a510ce 0xc42f83b1076a))) (q (q (w 0x26962b1873490bf 0x287615c8263037d 0x158250fc0d31981 0xf2c22c8e270836) (w 0xf2e50a89f70772 0x3ba2519c4e50dfd 0x25d2522c6d10a8e 0x694372895905aa)) (q (w 0x299626a8bb0949b 0x14d4266845d17e9 0x26345064a6b81c2 0x28824c6c8f90e9e) (w 0xc0454a6d8e9e 0xbce00182f28117 0x2c4a542c00315c9 0xc3e94a8d8006))))) (q (q (q (q (w 0x28fe0018a3e8fa7 0x22ba51bc003146d 0xc20448af8006 0xed600183b48813) (w 0x104a20ac0030829 0xc1db44138006 0xec600183b0876f 0x62a170c00305c1)) (q (w 0xc65b418b8006 0x2a660018ca29527 0x11124bec00312f9 0xc52944458006) (w 0x1f6600187d894a7 0x1ba2553c0031aa1 0xc71a46e98006 0x4ae001812a9567))) (q (q (w 0x354a562c0031bfd 0xc74f4acd8006 0x2b960018e9c95c3 0x3a62193c003064d) (w 0xc5054ae78006 0x284e0018a129417 0x201a4cec0031339 0xc0ac48078006)) (q (w 0x5665de8a208007 0x2c062a885410ac1 0x2c4e305811107b5 0x2c965ca8841190d) (w 0x24ea594c3651441 0x3f46144b2b86ce 0x2d1608c8a9a9667 0x2d261b48e1914e5)))) (q (q (q (w 0x27125a9c3330b45 0xe2c4ce4b598c2a 0x23545da8686933b 0x185450488d58caa) (w 0x21bc37f89c50c26 0x69472d87ab1476 0x2da61b5891513e2 0x28da5b6ca370749)) (q (w 0x228e45189f500ba 0xc45818a1310c9 0x9e4108831907b6 0x1744d9833d04f6) (w 0x26ce1b482e7146e 0x377404581571469 0x26cc3f18aa5074a 0x26ce19e8b6912de))) (q (q (w 0xc2c1268a91147d 0x2da619e81a506ea 0x283c47989b31419 0x28cc2fa83e09367) (w 0x21bc5a0830f13b6 0x1f0c51d8a7f172a 0x32725b9c11909ca 0x42c3408dab1bae)) (q (w 0x2dfe30989c496fb 0x21bc4fe8a3316fa 0x2df63878a3b16e6 0x29a25c0c60f0d01) (w 0xb1406d81a516fa 0x2e1e55b8a6896fb 0x14cc1af4b8990f2 0x208c53a87e706bf))))))) (q (q (q (q (q (q (w 0x142c1438c61104a 0x44c75c83430e6a 0x1f6c4458a8b022e 0x1f0c3e58dc31336) (w 0x24d448a870906f6 0xda41b589891d1e 0x2764347866d06aa 0x284416288c3134e)) (q (w 0x69406d84e516fa 0x2e3e77589c496fb 0x2e245be86551412 0x30d25bec0db034a) (w 0x232400583250096 0x2dfc005c2630572 0x1e744378a331193 0x26243c287cb1476))) (q (q (w 0xdac198891506aa 0x283c5068b7d12de 0x27c427280db034a 0x42c52e49b39366) (w 0x1b44389844694bb 0x2df651e8eea888f 0x346794b918f0a 0x2e761b48a0e9733)) (q (w 0x58407d82110811 0x380424d84a301d6 0x1b4436187111c3e 0x2b140b84ba5867a) (w 0x1b445fc8a0c97a7 0x389c5044bdb974a 0xb1468e8a9d043e 0x69437f8879156e)))) (q (q (q (w 0x2ff664e872a97f7 0x2f6e5d286d117b6 0x2b140fc83870fa5 0x1f4a603c6bd0d96) (w 0x5cc02e87d3946e 0x1af4243848d180e 0xe92243c33d0d96 0x2c2e19e8b0b02a2)) (q (w 0x2b14603c05d02e1 0x2c2c1c38a37063a 0x21942e482dd0d9a 0x1b4425080eb01f6) (w 0xb762438e1f067a 0x17e253bceb914ed 0x205c42284b10e5e 0x219400b8a770fbe))) (q (q (w 0x184c1ec85b10b92 0x49418b88d90d9a 0xf6c1638111063a 0x28dc5088989011a) (w 0x27641ba838b06fe 0x1b440d288c3134e 0x121c2aa89151c3e 0x27f44e28495098e)) (q (w 0xb7400183a509e2 0x1a1c5044003867a 0x271430a8613141a 0xc5e2638bfb05bb) (w 0x193418ec4190d1d 0x155633c808a890f 0x18e432880451411 0x205e11b8e268e5f))))) (q (q (q (q (w 0x2d2450683e30ec9 0x329440b8a090b66 0x21943e188410fc6 0x30c07580fb14d2) (w 0x271451584690942 0xb1436881a50e5e 0x25bc18b82dd17f6 0xb7670f8ba50006)) (q (w 0xb741f1c4871419 0xf8c70f42dd9c3e 0x1bd46c2839a8ecb 0xd5445784c103aa) (w 0x1284061899b0222 0x2fec0068a2b08d2 0xdd43b2872f16fe 0xc4b7831705ba))) (q (q (w 0x1b445d28bdb1c3e 0x1a445064003926a 0x329451f839b057e 0x5b402e8e8b03a2) (w 0x1b441aa839f13ca 0x122c2488499067a 0x155434942dd8602 0x329450687e3154a)) (q (w 0x1cbc16e83178fc6 0x1b445fe8003126a 0x2ff216ec711081a 0x1556388840d0da2) (w 0x97c16086791419 0x3a2c4f28ac5073e 0x122c2488499067a 0x1b3478883168d23)))) (q (q (q (w 0xcf42e08b791532 0xc5e24584910932 0x97c1458ae704e1 0x27940b78ac5024a) (w 0x1b4418b8e8b0d22 0x122c3948711067a 0x5be2aa84990922 0xc0b782dd12dd)) (q (w 0x1a5c506416f87c6 0x5bc700842d084a 0x2e7450789b30006 0x22f446486fe8007) (w 0x34c3c287cb0f3a 0xdac1aa89151312 0x5be19888f3034a 0xd5448a87851311))) (q (q (w 0x5bc43c8ab706d6 0x2dfc20c416f91e6 0x2aac639868f1c3e 0x387c5fc8e008517) (w 0xa2c504860f090e 0x2f144e2428b8da2 0x38047538a090452 0x1b4414586c10e22)) (q (w 0x21bc45e86fe8517 0x24540698a691476 0x23cc0d2828b06d6 0x5bc506896f058a) (w 0x24d44d98a0f0006 0x131c40c4003973a 0x29c45ac8ec50bba 0x26241148ef30f92)))))) (q (q (q (q (q (w 0x31cc1aa86391412 0x1c4c3688a0d0e56 0x22a0b7c46b0a82 0x24d2145ca3f075e) (w 0x26cc5ce800302de 0xd944a94003941e 0x1d02001ca0f0006 0x2bc437f416f8216)) (q (w 0xb5c16c886485bb 0xebe24b82fe862f 0x1b321f1c5351b35 0x36ac33544918086) (w 0x234402485558d02 0x1a461f089e10216 0x181a397c09b04f5 0x1bfc04e8a110c26))) (q (q (w 0xe8c0d880710e96 0x5344e2804b04f6 0x30147008795098e 0x1b5400181a517c2) (w 0x6cc4f880e5141a 0x157c20d85310376 0x140c0cb8801122a 0x2ac39287610a3a)) (q (w 0xd1414c828702ea 0x269c46187070686 0x1e7444087dd13b2 0x282453f886d0fae) (w 0x884113821f153a 0x28ec17580c305d2 0xc49a82c50fa2 0x22f46148a2a832f)))) (q (q (q (w 0xf8408587428367 0x27140d98bb08a07 0x2b120d9c1a50daa 0x2a341d28d65057a) (w 0xcf4139827b00ba 0x195c2a986c68ecb 0x24522a9ce011bf6 0x1d9447980d306a6)) (q (w 0xba410f82eb141a 0x262416287d11476 0x10c4f04197832e 0x29c45ac85d68d8f) (w 0x190c1148a9d0f92 0x1b1c4f08a090b62 0x284240bc2c50006 0x283440b88198e96))) (q (q (w 0x27c240bc24d0006 0x1eac515800d1596 0x2062464c4c70222 0x23660018a2b0dea) (w 0x190c02248c99192 0x283e69b808a9367 0x19fc578cdab1c01 0x19fc6eb86838d06)) (q (w 0x2d265bf86fe9617 0x2cec51d886f1192 0x65c1868b15102e 0x232649a81a5058a) (w 0x1c5c70a858509f5 0x1bd4403808b0d86 0x206437a8a3f1616 0x36d459689fd011a))))) (q (q (q (q (w 0x269c139833d11e6 0x26cc504824d13b2 0x6941628b15102e 0x87c1138a0d0006) (w 0x65e49a81971192 0x2fd227dc5c3076d 0x15522c2c0e10a6a 0x1d2c508810b0986)) (q (w 0xc3908a091366 0x24d40cb8a0d06ea 0x130c38c8af08aab 0x37ea40bc10b0a06) (w 0x205c40c48c998f2 0x1d2c0014af18006 0xdd45788a0c9617 0x205c5084af1832e))) (q (q (w 0xcf43b28d9c96ff 0x2a7c07b83b1046e 0xb9c390849b1852 0x11a45bc86d50006) (w 0x1f8c341808a8ecb 0x284446c880b154a 0x1d9445e80030e96 0x65c1ba88bd1456)) (q (w 0x23662638a0d0aaa 0x27c2191c6f50645 0x156a46cc8d90f56 0x2dcc60e455b867a) (w 0x29ac48a855b11e6 0x69438c832313fa 0xc162874b1422 0x28ec43787928647)))) (q (q (q (w 0x1a0a3c9c2c5183a 0x1f8c0458a1b1b26 0xc8c3c988f3154a 0xc8e001874b1422) (w 0x1bd42508b931bf5 0x1d2c1758a110186 0x21e410f8ab7180a 0x184c37f8d1d0eca)) (q (w 0x11a427889c5001a 0x1b541628003034a 0x1d9615986728d07 0xfec2d8874b0bf2) (w 0x38c41dc80210bd6 0x300c42b87790fd2 0xbac71f889b0eaa 0x1fdc10f82270442))) (q (q (w 0x34745ca8841156e 0xf64436887910ee 0x27f44e28a650c26 0x269c46181410d06) (w 0x172c1628003034a 0xdd419189f10daa 0x24542a185528043 0x21b434f89c487f7)) (q (w 0xfec0d9454391e6 0x87c06180d3180a 0x1b541628b3b05d6 0x1340a541b391e6) (w 0x209c53a878301ae 0x11940e28571104a 0x17d425784b108c6 0x1e7418782af04a2))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c3e58a7f172a 0x28442a186ff0366 0x6944ec89a71186 0xdd419189f1058a) (w 0x236401088f30232 0x65c506855515e2 0x16042a9404d926a 0x301470a89150e8a)) (q (w 0xbac10f80c301a6 0x23cc36a82c51676 0x21bc5a441b38dea 0x1344fe81b31476) (w 0x27c40108b0b1422 0x155457888d90646 0x24d40cb8375141a 0x2e416d4021834a))) (q (q (w 0x3c4c1b982e310ca 0x3594045897d051e 0x168c6b182cf0f8a 0xc17387210662) (w 0xc40c802112de 0x8a45b589c4809b 0x24d40268a090c86 0x22f450688f30006)) (q (w 0x1344ce8a0c809b 0xc40c802112de 0x13616a89828043 0xcbc16a8b471031) (w 0x2e6001802112a6 0x65e010836312a5 0x11fc0d9c3bf1389 0x190c3928885101a)))) (q (q (q (w 0x1a24504853508ba 0x27f436c86d713e2 0x844a980b9025a 0x24d40018197122a) (w 0x1d2c2d18a10832f 0x844a9832f02a2 0xbfa0a8c0030172 0xcbc0cb81511c7a)) (q (w 0x254c05c812505aa 0xd3c4c440b98042 0xc05c81518e0e 0x9ea05cc02112a6) (w 0x2064001419780ba 0xb3e6eb83dc838b 0x14740a8c1510e49 0xc36c8acd093e))) (q (q (w 0x54400142db9102 0x16c42d9816682a3 0xee430a82e38baa 0x13c425183dd138a) (w 0x14d44f886d9159a 0xc5068363122a 0x5ca191c51d0676 0x1a5451f839f0142)) (q (w 0xcbe506810b102e 0x19ac31586290fb1 0x1c8408586811b56 0x282c1fdc003141a) (w 0x254c19d81c5141a 0x3a222a1c5cb0042 0xb3477e455383f2 0x11ec29a8e708aab))))) (q (q (q (q (w 0xaac5ee880313e2 0x7641dc82cd0e0e 0x88c4c4808b122a 0x156c1d285d5043e) (w 0x16cc583834f154a 0x150c2a9832f147e 0x222444287a91072 0x24d44ec89a71186)) (q (w 0x2e44b786e50006 0x254c0e2833b16b2 0x21bc532447b8042 0xc8c1fd8b05138a) (w 0x2b34614849f13fa 0x245429a89f10db2 0x25bc372800306c6 0x71419d85cb0172))) (q (q (w 0x254c23d81510a3a 0x16c13d40b98042 0x90c17f83170647 0x844a9833b0dae) (w 0x282432180b888f7 0x2e649a800308f6 0xefc2428b5702a1 0x14d406189c50f56)) (q (w 0x3f44f880f5122a 0x190c01089530172 0x2ae223dc003126a 0x170c71b86d701fa) (w 0x3a4432847b1412 0x844a980b901f2 0x1b6475282fe8173 0x1b245b8831688f7)))) (q (q (q (w 0x254c121833708f6 0x3cb434b45438042 0x168c097862f0146 0x11ec1cb8acd1c7a) (w 0xb5419586f70716 0x1b6450680030e42 0x4be01089531d4a 0x4bc4b786e5171d)) (q (w 0x1d2c50880b911e6 0x128a097ca090006 0x147430785b319c6 0x2b3416d815107f6) (w 0x282475286d9066e 0x4bc4378881160a 0x254c3a58a110a86 0x22f2097c0030042))) (q (q (w 0x3408542db8172 0xbfa1fdc4bb0e8e 0x11ee16b8235066e 0x1a0e1f2825d13c1) (w 0x1a260108c0912a5 0x46411585271b7d 0xc3c58387250226 0x29fc3188b051102)) (q (w 0xb3437f886d10de 0x1a24126825b12de 0x1a0c370860f0b66 0x8d41a789890e0e) (w 0x23cc4d388c305b6 0x254c23b8a0d0172 0x80c49a80030042 0x302216dca09025e)))))) (q (q (q (q (q (w 0x71211ac23504ba 0x8d44a942db85b6 0x31e44fe46838042 0x25bc3a587d51422) (w 0x17ac6b1824d1bf6 0x184c6dd8337180a 0x8e42e18683138a 0x23cc09782d705b6)) (q (w 0x254c36c8a0d0172 0x150a097c0030042 0x18e401089531696 0xc49a86431412) (w 0xd8c48a412f825e 0x4be0108953025e 0x54444281b30bb5 0x87c1218a090c86))) (q (q (w 0x24d405c88f309ca 0x254c09789f10a6a 0x11120d9c0030042 0x1d2c5088d371ae6) (w 0xbfc35f86c5062e 0xcdc1b189150366 0x844a98a0d0006 0x245429a81508367)) (q (w 0x22040a8c00306c6 0x27c427286ff10de 0x1b5c5048643025e 0x1b9400189350366) (w 0x2e4479802112a6 0x6cc36b8a0916b2 0x38f216dc02112a6 0x287460483dd0266)))) (q (q (q (w 0x844a9898304c6 0x25bc0d986b70d66 0x22140a842db85b6 0x190c09789f11072) (w 0x1b5c5048003126a 0xc5e01089530366 0x27c418b88cb1389 0x1b5c5048643025e)) (q (w 0x254c00189350366 0x1cea0d9c2db0042 0x220452f82db8a6a 0x284433f8444862f) (w 0x1b043a5868f14f6 0x190c50485e71afe 0x283449a80030c72 0x6cc17e82f9066e))) (q (q (w 0x20622a1c02112a6 0x41c70080b30b02 0x17bc01286c10cae 0x28346f185eb180a) (w 0x155c17e82f9066e 0x1c1c6af89fd0e42 0x12141dc834f1312 0x150c0a88885101a)) (q (w 0x23cc27281b30186 0xd8c48a85350172 0x4bc4f8802112a6 0x93460442fd8006) (w 0x175c1e48223075a 0xbf450488cb0c1e 0x1a9c4068839090a 0xc5c53388851086))))) (q (q (q (q (w 0x1c1c29a854302a2 0xd3c1b18989122a 0xc49a88c305f2 0x254c09789f109ca) (w 0x30c05c88f30042 0xdd45bf41518366 0x25bc372830b0e96 0x28340a8824d04c6)) (q (w 0xd3c4a942fd8006 0xae46bc43ad8042 0x155e0a882628a87 0x18e418b87d105f9) (w 0x284411a80ed0d02 0x155c4b7874b059a 0x27c42728a0d0006 0x23cc0108953025e))) (q (q (w 0x5440d980c30172 0x2842010c3ad1312 0xc390874b0d22 0x860108151141a) (w 0x2e616a832d05fd 0x27f2076cba90551 0xb02097c24d1586 0xc2c1a1824d04fa)) (q (w 0x5463ed8a7f059a 0x820d9c3670041 0x1c6414542fd86a2 0xaa45d482748517) (w 0xa2c04ec09d0142 0x35fc21286771c02 0x21c473b8c4d0d1e 0xbf4010823f0cb2)))) (q (q (q (w 0x2adc3c243ad838a 0xd8443c89530aaf 0x2a9447989c51dd6 0x19dc04e8a3f0116) (w 0x313434786970dc2 0x6cc48a80210d02 0x28240e282fd1312 0x28f43c2409d875a)) (q (w 0x1a0e1b089528bb7 0x26845f48d37100d 0xee428e89f1098e 0x17543928af90dfe) (w 0x28ec538888510de 0x23cc3c287c91496 0x1b8431c80030e0e 0x28fc28185b30c1e))) (q (q (w 0x193c32f8e010e32 0x4bc16040038042 0x22c50d867f0b02 0xc55282a3138a) (w 0x140c1b0860f12a6 0x26240d98915147e 0x1c641d68a0905fa 0x274327865f1c02)) (q (w 0x2e42001c1c50042 0x23cc341809d834a 0x245401089c5032e 0x282417e89890366) (w 0x2712001c003075a 0x254c04ec8f3013a 0x24540018337067a 0x282417e89890366))))))) (q (q (q (q (q (q (w 0x27448a4003875a 0x254c1d68a090366 0x262400180210476 0x34197409d85fa) (w 0x27c437a812701d6 0x1bfc26387ab1456 0x21bc04e833d16b2 0x21940d284e91476)) (q (w 0x8cc11d823d12a6 0xeb45048003043e 0x71417e89890042 0x2eac5874003941a) (w 0x33ba010cac504be 0x1c082409d8d5e 0xb1c5cd412f801e 0x10ec21f85f88367))) (q (q (w 0x8f626a8dc0838b 0xc9a17ec4ed1761 0x26f2193c9670662 0x279a197c1a505fa) (w 0x18344f5874b1dde 0x27444ea86d509ea 0x6944de8bb314ca 0x2b121d6c32f11d6)) (q (w 0x19541d2868f0cfe 0x279c4f5833d05e6 0xeb4001874f0e9a 0x279a197c32f11d6) (w 0x184c4de43ad8e96 0xcbc4368841038a 0x26f2306c9e3034a 0x33fc49646839766)))) (q (q (q (w 0x29441b48639137a 0xda4496468982aa 0x259c1628a9d0d23 0x1bd469b8ac516a6) (w 0x3bb426888eb13aa 0x2adc0aa86890006 0x27444218b051096 0x278c37f89eb0d06)) (q (w 0x183c0e2884110da 0x1a0e0d2860d13ba 0x154c344ca3f0749 0x34c475833d03fa) (w 0x24341938a690186 0x8a42eb432786ce 0xc193892d0c86 0x27ac34189e70e9e))) (q (q (w 0x210c582884b156e 0x21b437f84c713c6 0x183c0d281c51082 0x2602193c60d13ba) (w 0x212c55b8ef306aa 0x277430781a5038a 0xc9c1d686910c1a 0x21e410f8de6864f)) (q (w 0x1aa42d8832f1662 0xcbe19385b313ba 0x2992306c9e3075a 0x152341c23d102a) (w 0xfcc00e87550ef2 0x1fdc1758c1d1d22 0x21e443b8b9b156e 0x30ac4e88bb309c2))))) (q (q (q (q (w 0x184c34189d50dea 0x10e40d2800d137a 0x1dc45a843d0876 0x16ec35386a91332) (w 0x156193860d13d6 0x278a193c74f13cd 0x1540018327065e 0xcbe35381c480ab)) (q (w 0x18365ca88410956 0x16cc30883bf19b5 0x1a4621f843b0872 0x126a3c9c7f50dfd) (w 0x29142a389d51c92 0x1b4421e843b09ea 0x1eac3a680028f57 0x278a3d5c1a5075a))) (q (q (w 0x1543a789e70d0e 0xefc3c983ee8fb3 0x6943ec89dd0c2a 0x1e4e273843b0872) (w 0x1f6627381a50dfd 0x260432e8ef31259 0x279c37983850d02 0x21e455b80550e9e)) (q (w 0x278c30a89eb0fb2 0xf746eb80108fd3 0x1a140858b7b0cae 0x230411b83df13c6) (w 0x10c36a8b710bd6 0x1e4c4e887e913ba 0xc9a3c9c9eb00aa 0x1fd41f747e994ba)))) (q (q (q (w 0x139c21d84390fb2 0x27723c9c7930772 0x1543c986150fd2 0x1e4e3a689e313d6) (w 0x3acc2438dfb15a9 0x18544f389dd1d0e 0x37ea3ecc6ff0e96 0x1fa656a8e871d66)) (q (w 0x8a4355814505d9 0x275449684ab0962 0x1eac522836911d6 0xfbc1dc83bf13a2) (w 0x1fa44ee861507e6 0x10f421d8439090e 0x1fdc43c8ab7172a 0x1f6443683ad10ee))) (q (q (w 0x69402a87930006 0x1fa4692414593c6 0x7f465583ad090e 0x138447589d513a2) (w 0x51426384ed09aa 0x1544f187930006 0x1d646dc8746828b 0x42c5248a3f0216)) (q (w 0x1544f1814513d6 0x1be20a2c7930006 0x26f23c9c6d5047e 0x241ef47ab828a) (w 0xa3ecc0130022 0x151c00141f783ee 0x13d627a80028a8f 0xa2c9c5930005)))))) (q (q (q (q (q (w 0x7d4001454f8a9e 0x7c60f8800283eb 0xa2a4c5490005 0x1534001454b8a96) (w 0x15162a280028a9b 0xa228c4510005 0x15dc001457b8af6 0x15e62bc80028aef)) (q (w 0xa2bfc57f0005 0x1654001457d8afa 0x165e2cb80028b2b 0xa2cec59d0005) (w 0x1694001445588aa 0x167e2cf80028b4b 0xa2ccc5990005 0x13bc00144f389e6))) (q (q (w 0x166e2cd800289df 0xa0fec1fd0005 0x14ec00145a18b42 0x14f629e80028a77) (w 0xa29fc53f0005 0x7b400145758aea 0x7ae0f5800283db 0xa0f3c1e70005)) (q (w 0x7ec00141ff83fe 0x16be2d7800283f7 0xa2d3c5a70005 0x16ac00145a98b52) (w 0xe2d680028b57 0x16222c3c58d0b0d 0x163422b45898b1a 0x13e62c684f888af)))) (q (q (q (w 0x15722acc58d0ab1 0x7e43a4455d8b1a 0x154e19e85528b1b 0x29922d6c6111585) (w 0x1bb46e047e98dda 0x205619e88a28feb 0x133a010c33d0041 0x102c75344cf834a)) (q (w 0x206601f8e3a902f 0x33a341c6ed0d05 0xcf450940cf828a 0x1a7e26b869e9097) (w 0x2c7a1e3c37b078d 0x1bbc59648658dda 0x228e0fe85ae90e3 0x22d604585c50d29))) (q (q (w 0x169c2d781cb03fe 0x230e2bd8740917b 0x1eae3d583651295 0x333424f85890a8d) (w 0x12842c384f48b13 0x15ec45f48cb88b2 0x210419787f491b3 0xcbe376843d172a)) (q (w 0xcbc479c86d0fd1 0x184c4ea84d5065f 0x10f421d860c921b 0x184c197460d8dda) (w 0x1bd42bd8c84865f 0x16a405185a6922b 0x1f6416b8a00925b 0x3c42a2853b07be))))) (q (q (q (q (w 0xee4250849b0206 0x254e3a589ea926b 0xcbc3d589e70d0a 0x18344368eea865f) (w 0x3baa306c6150dc6 0x1d5c4b3496f8dc6 0x12c41d6811913d6 0x25bc3abc86d172a)) (q (w 0x1b8c19789dd0c1a 0x275447589bd07ba 0x10ec26384ef09ea 0x259e4f187ab087a) (w 0xfbc22d893513d5 0x2e543fb84ab075a 0x10ec21c886d10ee 0x252c36c87ab087a))) (q (q (w 0x28fa255c4d5028a 0x25f63a3893588aa 0x27ac0fe810b0006 0x12ac4b7874b11d6) (w 0x278c30a87ab13ce 0x15142d3496f92ce 0x32144a9498188a2 0x1eac4f3853b0fb2)) (q (w 0x260e4f189671302 0x27aa4c4c469195d 0x260c4c44999875a 0x1dc4b788bf0742) (w 0xff41fb807b00f2 0x252c36c898107fe 0x27744b389e3028a 0x375c3ec496f937a)))) (q (q (q (w 0x27ac45f8c850216 0x25bc36e86df0dc6 0xfdc03d807900ee 0x259c4c083ff07fa) (w 0x210447946dd93c6 0x183c2d986e1038a 0x22fc2348d0e838b 0x27ac4de81c5001a)) (q (w 0x1ec03c8077075a 0x1eac1ff83fd07ee 0x1b764ee86dd12ce 0x127a1d6c7ab0759) (w 0xbde235853b05ee 0x32141f086f51219 0xeb44f582f70fb2 0x259c36e86d51302))) (q (q (w 0x301217bc9bd13c6 0x29844a948bf8486 0x1b744f187ab13ce 0x127c5fb8de2921b) (w 0x1f64235853b0b52 0x5144a582f7121a 0x260436e86d5137a 0xfba17bc9e312ce)) (q (w 0x184c2ff83b919b2 0x97427685eb0dc2 0x23ac1ef824d0432 0x40c07e80f104e6) (w 0x10fc21d84391526 0x5144a582430daa 0x51419b894a8433 0x12d419789d487bf)))))))) (q (q (q (q (q (q (w 0x862197c4c709de 0x86617b832f07be 0x1b7c37188d913d5 0xfdc03d807900ee) (w 0x26f2197c3ff07fa 0x5b210cc9e30432 0x12ac37f43df83fa 0x27744de84d5038a)) (q (w 0x275417b832f0432 0x18343ab86fe838b 0x13d425a88eb137a 0x10ec4ea81c5098e) (w 0x8644ee87ab087a 0x7164f182f7065e 0x7142bd83ad13d5 0x18544de41c585ee))) (q (q (w 0x71610c89dd038a 0x232210cc60712a5 0xbde2348a010086 0x714193c7ab064d) (w 0xcbe1218e64838b 0x90c255c26304e5 0x1a141678b228c1b 0xeb44f589e30216)) (q (w 0x10c1218ab90bce 0x5144a586d7038a 0x8644f34145937a 0x32143ec42198f56) (w 0x3afa1d6c57b1bae 0x274421e89d50dc6 0x42c1d6443d838a 0xe8410c832708a2)))) (q (q (q (w 0xfbc3f88b95087a 0x7144e883bf0876 0x5144ee89bd0c2a 0x5163d589990872) (w 0x27440a284e11379 0xe920a2c9e3038a 0x39ac424421983fa 0x9346f185ff0096)) (q (w 0x10ec21c83371b76 0x184c02a894b087e 0x1b84270869118fa 0x1e40e289d1028a) (w 0x1dc03d83f707fa 0x22a02ac9bd07fe 0x90c576407783da 0x1cf41068a6c80f3))) (q (q (w 0x123c70785af0d9a 0x2ae42168499092e 0x11ec2e18b4b0bd6 0x27c050836505ae) (w 0x3c4c139827b04ce 0x28fc1c6838b066e 0x21e203dc2430dae 0xc3a0a2c6ff1c8a)) (q (w 0x46431884af0bee 0x29fc37284e508ba 0xc146ec41c5972a 0x277c2f243058d52) (w 0x1c4c6fd86c10b96 0x307a193c6cf0e22 0x4121d6c7130e22 0x307446d43f78326))))) (q (q (q (q (w 0x38448243fd9222 0x3844b543ff930a 0x1b143e944399206 0x19842f3443b8d72) (w 0x17b221ec6c10d9e 0x4c00483b113be 0x1b3c2e5843d0022 0x10f638987110d82)) (q (w 0x89c0bd81791821 0xbbc1a283431d72 0x1541638ab70ec6 0x17b6121843c887f) (w 0x440098ae70bc9 0x1c4c38886c10d9e 0x23422fbc3ad087a 0x2f441ee45ff84c6))) (q (q (w 0x292330c95704c6 0x10ec02e842f084a 0x1d3447c81fd182e 0xb1c330861316ee) (w 0x1b0419889cb131e 0x10241d6821f0e2a 0x55421e8245046e 0x27dc55d89748813)) (q (w 0xa1c20283c6885f 0x142c3758343055a 0x1f0c4098a7f0fb6 0xdec07082ed087e) (w 0x233c4d8891b09c2 0x27dc4c7893b12ea 0x15467c842f0c26 0x1c5438084091396)))) (q (q (q (w 0x10f410f832702aa 0xbb61b4836b0836 0xeb43608bb5182d 0xc9c1768958864f) (w 0x16a2176c5ed0bee 0xb1c1ff432783fa 0x16ba1d6c2e905e2 0x15f42d543ff88a2)) (q (w 0x102627086fe880b 0x2a82217c05514f1 0x1545b3443b80aa 0x10fe02a8b9e887b) (w 0x2f322f6c0550ed9 0x15403e45f780aa 0x1a4602a877e80fb 0x1e1a35cc0550f05))) (q (q (w 0x15440046dd80aa 0x1d5e02a87e68e2b 0x317a3adc0550eb5 0x15429c476380aa) (w 0x192602a86488a73 0x1df23b6c05515a5 0x1541bc477d80aa 0xdf602a837c86f3)) (q (w 0x351a07fc05501fd 0x1542da477f80aa 0x1e0e02a88708b6b 0x191a3c3c05514b5) (w 0x154320464780aa 0x15602a8a768c83 0xee410f861d0909 0x18763678c170bce)))))) (q (q (q (q (q (w 0x2ac41bb80910ef9 0x27a42c7879f1d82 0xb1c17587c314fe 0x29d42f6458f834a) (w 0x1bd438b83928efb 0x5be1f0816e8727 0x1b32042c4190109 0x6723d5c2d50572)) (q (w 0x27b23e9c179018a 0x2fc23ecc5450a76 0x22d23f3c6d5180a 0x2f723f8c1ff03da) (w 0xce472881731be2 0x1f62400c0fd0db2 0x1a3a438c5af010a 0x5b245ac08b0cf2))) (q (q (w 0x17fa464c0fd0672 0x195c43945ff8572 0x15ec3a248d98c96 0x1a2c4be48eb8dea) (w 0x1fdc6698270921b 0x1fa42d68877049a 0x21ca4a5c4d507b2 0x16aa4a9c65f0c9e)) (q (w 0x29624b3c1f70a7e 0x16945b6496f8e0e 0x1d3c0fe497d88aa 0x26661b289f89307) (w 0x260e19c83a51306 0x27e24d0c4550005 0x1d2c4fd49a78e9e 0x2cea4e2ca3f137b)))) (q (q (q (w 0x196c73049d18452 0x27661768c7293ab 0x27760f681ff0115 0x175c58385b10f55) (w 0x7dc2bd85aa93c7 0x27ae2bd84ba93cf 0x1e1a4f8c67f0115 0x15ba4fec17902f6)) (q (w 0xd143de8507103e 0xf1e1668709078e 0x44417c8c830625 0xdd41cf817102e6) (w 0x141e2d689f28627 0x260c10f8e471389 0x24c44cc86431b02 0x207e19d89f306c2))) (q (q (w 0x17624c1c11b095d 0x23ba500c22b0786 0x21bc34f8b05103e 0x141c12687e910da) (w 0x1d2c4cc450792d6 0x141c504c9fb103f 0x282e3a589f88a0f 0x17541118d610efd)) (q (w 0x19b432189851502 0x1d143a389f90e36 0x158c2318465151e 0x2c1440d8e4d095e) (w 0x32fc4218849108a 0x4446cf824d1bb2 0x1bdc1958b470716 0x141c16a881f13f6))))) (q (w 0x24c445d84d507b2 0x183c2d986e106c2 0x286c529450793e6 0x27e43a7857b03fe) (w 0x282416a85a306ca 0xcb428389ef13ee 0x108b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14942159955973048942596),(1,999917878492004448),(4,128657491853445),(5,84631596599057980152029204),(6,1630311),(8,128657491853459),(9,128657491853475),(10,131952268165252),(16,100616321114265),(17,257522057164194992526507319301),(21,64684246675878354619572357),(22,121504424173621),(28,1144045712696524903),(29,35666780062882016161636359),(32,13208400238713586335751),(33,15369789542),(34,3984960646211910934573),(35,35667149015776790759809044),(36,15772442726),(38,100617461874790),(42,427415755685924351888863206407067406483460),(43,1188989885118226436),(47,83572548509828),(48,3791513271771204167127573205377947127421050900),(59,95668317323360),(60,99516876095532),(61,1148543811880132711),(62,1823983139865886726),(63,77072821421571695779962905),(66,1085496718182187110),(67,13909394535609304498226),(69,11678236816),(78,1112507869512106132),(87,130869245464505973024653331),(89,9224371956933029175443),(92,1098978926540390548),(100,124824727087445609443172371),(103,30528955996465790372315142),(108,102762089264516543759458309),(113,1148550411298725990),(114,1703885825068828578298268649308164),(118,71335257271254267033059468),(127,427414925790639929054189556803002207272983),(132,954862087519273109),(133,140203907735654),(135,9003074083391570346188),(143,10256777031044749778962),(144,10256777044239291965458),(145,66195256380948201331654803),(147,9076770979995400216723),(149,65289927187899670227787924),(151,810737553594581141),(155,819742003801809042),(156,963857191877664914),(157,1062975419295572070),(158,963870386419859607),(159,963870386419851410),(162,307644838346153365677335136592705228333111),(168,8377224483197273067725780792336439),(170,16980598910),(172,17047716080),(177,37782916828106975730901028),(179,1148550411298848870),(183,1148555360108003430),(191,10404346509174138716187),(197,986391133604241540),(200,1108016365385072742),(203,101166076862609),(210,974901),(215,129757741613093),(217,468422743718010916),(218,9076798002144061104275),(219,10330573032681254363144),(220,113944505517479178828718100),(223,1108009766435995750),(224,6288235307460345269194200354848786),(226,1022575348487643492341189591065),(227,963858841145106578),(241,7969822189595674222739),(243,88521357631584),(245,88521357598816),(246,10805829728),(248,88521223381088),(250,88521223315552),(251,10805813344),(253,88520954880096),(254,10805780576),(255,10805715040),(256,1108016365384810598),(262,8892402626145748951185),(263,130869835760325128897200163),(264,12349366408),(268,104465953923168),(282,12148039782),(286,103367511472574634396368969),(291,9003096601389707198637),(298,1324087980348203042),(299,1324114368627269666),(302,11208515686),(304,11745419366),(305,12282290278),(306,96218475946086),(307,819750800901554279),(315,7969822193443696459909),(324,130855172620390),(325,1148553159607959696),(326,1080995317913337959),(327,131403183644834),(346,100067035111527),(348,16577388646),(357,169328347652115),(359,140203706245319),(365,940937193163728707974544465940),(366,35667148997762394196836372),(368,120409074065540),(369,881490385884413603972895252548),(374,16980599013),(377,140200551587943),(379,631423172960117609368279990374),(382,1693418337990156313),(386,108202661276641798750887959),(388,1396149973036613654),(392,126035128777207018860814356),(393,51511966310088591108962114346198425650),(395,126035128867280662823149588),(398,132506990764134),(399,855785096552431766),(401,101166076862597),(403,999920078052073568),(407,9003042533452146745491),(421,105014904578210),(429,139100770697260),(430,139100770631708),(431,102761941677048754201632773),(444,14610105065593773359110),(446,38083487868848175575072774),(456,1107988325019869359),(457,77078024070012401092280498),(459,1148519072331612335),(460,84628054247696038992486420),(464,16577650790),(467,89070240825411),(468,1603340847951945795),(469,179227241021511),(470,11364149214791137140772),(471,604180331256179953477579325604),(472,108312768168068),(473,109412279795844),(474,116009349562500),(475,124805442584708),(483,3501638967407853273494117010178284368358129694),(485,6572127181784619995299661658759172),(488,116561924366468),(489,125358017388676),(490,1026942225304035460),(493,84122707067025),(494,1753287),(495,7969822186296669536352),(496,17114783846),(497,2535603289261842384427231020949533),(498,15235047526),(501,1148547110884655206),(507,6641512495602214141981),(509,631423777865780801299763839166),(510,93095110232458807612948508),(511,8892321554207039815776),(514,8117535780712035377248),(515,33551602663466231138893870),(516,1693418338057363529),(519,11437733491713040113714),(520,77078097879502844098707639),(521,120407396073604),(522,129203489095812),(524,132507192090726),(528,102762716471831098466869268),(529,126941195970631135958433804),(535,3166831053069703132748883200831401373210902534),(540,7822239228150562594837),(541,2656538328690782707716),(542,51509674140276182596399989975869947908),(543,31133492715769044853112836),(544,131955422757008),(545,116012168552597),(546,9408965512750993621136),(547,139104060399829),(552,132505178579040),(553,132504909881489),(554,132505178087520),(555,114912656490593),(556,1139531116543770772),(563,15052948535398095282194),(570,981902380739747986),(573,134152566628500),(574,35667149024785641564061718),(577,31133566489239492302782484),(579,139104396075110),(580,1031443625975373988),(584,75566940623002805772632166),(590,990910679573102740),(594,10330559516384881221640),(597,101167352021094),(601,12483272762),(602,14967054535),(606,140203773485158),(609,140203504681062),(615,4612127416274806808596),(617,84628386433217747979804692),(623,12544222866021097381913),(628,169328750534692),(631,119311441764448),(633,119311441272928),(634,119311307055200),(636,119311374155873),(637,125909316288644),(639,103367511427536988922372166),(641,1148555360107741286),(643,68916593952729279050186825),(645,1022641234502095135462077472788),(651,1144052309028421790),(655,77078245363381793302241437),(660,119989614136321549866778630),(661,139652339499127),(668,262472305979671137239836409884),(669,121510733455456),(670,139103053766752),(671,121510732996704),(673,842274297670320230),(674,121510330736736),(675,139103053717600),(676,121510330343520),(677,139103053652064),(678,121509793472608),(679,139103053258848),(681,118757524668561),(682,124826203092707527279206455),(683,1950091077801451545),(684,8154442781860312612961),(685,12751970457),(686,9298154428527721807969),(687,1825580282690812405835944039596036),(688,131957100593356),(690,103367511445551387431854150),(691,2576128492272046993798200480104454),(693,1053962173263855674),(695,12913153249393756520478),(696,12913288357932669026334),(697,12913288357382577635358),(698,122610245099616),(699,140202699612256),(700,122610244640864),(701,140202699579488),(702,122609976205408),(703,140202699120736),(705,26599578012717786016718868),(706,37782178872765186451062813),(707,1004422578033639521),(708,5152358510740105907345586495144084),(709,1144036915530088606),(710,114359478132876),(711,1764780103158059061400207181905926),(713,122610379333728),(714,122610379268192),(715,122610378874976),(716,122610110832736),(717,122610110439520),(718,122609573568608),(719,121510599204960),(720,121510598811744),(721,140200082071712),(722,119311038685280),(723,999920078052524128),(724,999920078052130912),(725,999920077515260000),(726,463926292795432998),(727,990910679237263456),(730,30529029805961730265759748),(734,14647192232167689969698),(735,140203772993638),(738,132507191599206),(739,131404995551334),(749,1697889498668703769),(756,107598235323379625314517013),(758,1783450743219552262),(759,129757741613220),(760,1144045712696664167),(763,1783483732595408962),(767,130857253134438),(768,1148557008972849254),(769,1099008066819743846),(770,77078245471463234409357414),(771,140203907481702),(772,140202900578406),(773,1396149973036736534),(774,1031425482020003942),(780,13134581738870691110980),(782,5132034006641756832386793865650196),(783,124826092412250233525387314),(786,126941712560545388294848554),(791,77078097897524390775996594),(792,15237560108916392214578),(793,1144045712361414830),(794,75868766168444007664091299),(800,3969702804136291953267514457869339968411844612),(803,15053106174029839482925),(804,32947139744651717296799788),(809,139104127500332),(816,1031425482019725414),(817,139104126533676),(818,1031441426414936228),(819,3490021404),(820,9298240007368015913132),(824,1648378493627318318),(825,1648386740300103726),(826,134706349072486),(829,140203504746598),(830,1148547663123529830),(832,140203907711078),(833,463922444504809545),(834,1148550411500175462),(835,1139543212245418086),(836,140200081883280),(840,1765436344710070278),(844,963853891127795736),(847,124830999178606649434103833),(854,12581228962302216781874),(860,1805968741356404742),(867,1148550411499913318),(878,1841997538375368710),(884,75566940483364826897465493),(885,1396185707433091110),(889,1148557009375182950),(892,1099008066819752038),(893,1108018015256232038),(906,1837526928123854914),(910,1130529414847176891),(919,101166076797069),(921,562203297226368351743966718439428549238806),(925,940937193163728710173769506836),(931,140203706269886),(932,936836693692129420),(937,247607956756579826726766428164),(938,14499438098204019703812),(939,1769972933713297474),(940,1148550409419735142),(941,1806001730732261442),(942,129659803073003585993244677),(943,10883966329550874533906),(944,15089733908562725355524),(945,3791507817615253964057754444230164371015368720),(946,1648386740300103743),(947,102816551452700),(948,128450877253388956818538501),(949,13208332683068834390054),(950,262470491963644309505084358662),(951,139105066270805),(952,124825391170226766032961571),(953,3547417),(954,9408965510004764516424),(957,3219725),(958,163421989087109479419942584324),(959,262473817026188621641226010630),(960,128451984121095870547787811),(961,6287802012729674287392267459231748),(962,1387141124380139545),(963,262470491963644302907209203716),(964,128452353245149422426816524),(965,15053020601789300105250),(966,1144019321196298385),(967,3186967),(969,1062975420436422758),(970,9003002020299303198868),(971,3350807),(972,4353823461293957480455),(974,3514649),(975,11437373172956055093273),(976,3219739),(978,7221379650771543236788617971671108),(979,3514653),(980,3547421),(981,75566866754951270469378150),(983,130568490019389275818967082),(984,1022575348745992497062811754541),(985,15385134061506068627506),(987,3252517),(989,3252519),(991,3350823),(992,3547437),(994,12282355864),(995,4482947375374922244458048463773841),(998,13909259411126936313876),(999,1148553160077729894),(1001,85837127659278206108901395),(1002,31435871731112846156939289),(1004,9371999953267587006560),(1005,3383611),(1006,3416379),(1008,4353918045686252249124),(1009,12751937681),(1010,1139532766214004890),(1011,8892362092102117138596),(1012,206715098947657),(1014,1148555360443162791),(1016,1085481870210941024),(1018,103366958029716727928602697),(1019,3514697),(1020,8449410519962276364451),(1021,4611965274043434958874),(1022,1080989263283986477),(1023,14227808281),(1024,68916741670855886983397529),(1025,15532708014095745040434),(1026,124824837894019089818902553),(1027,1148555358362779792),(1029,1148553159742546110),(1030,3449173),(1032,139649520476204),(1034,12282175590),(1035,73753367381104129715380429),(1036,19949268479188367631859716),(1037,3514711),(1039,116560380289108),(1040,1107989974287311011),(1044,89070240825416),(1045,774708206148550700),(1046,3514721),(1047,1144003375592931454),(1048,1026909785281298532),(1049,140204511191142),(1051,31435797948646748888268820),(1052,3449189),(1053,1607906571395743852),(1056,3383655),(1058,68916593961779360332152905),(1059,12544348970109601751060),(1061,76473450452693753554690151),(1062,963859390498111574),(1063,1053962173263806516),(1064,1053962173263822902),(1065,812120101569158107083519369286),(1068,132506520682669),(1071,9334782168009349824601),(1072,2474709017822220544144454808125460),(1073,1134996176338190460),(1074,334868425006089547084445215388860987023380),(1075,954852191243370580),(1076,12618577296968697438233),(1077,9076829499850306502758),(1080,42207877493927386863481213422842724448),(1081,1053962173800874068),(1085,1139543212849602768),(1086,990909029164671124),(1087,8215217717723365528774725096161300),(1088,3416445),(1089,4320608862524291282464005604655240),(1091,71335072925416768129892485),(1093,3383679),(1094,9003078578194030895252),(1099,1108011415703437414),(1101,983017480915911197966488092676),(1103,9076829509745978261606),(1105,990910679237206112),(1107,132505111470221),(1108,102266996998196),(1109,837725059920863261),(1110,619044377030187124733630783666),(1111,999917878962176150),(1113,1148555360107683942),(1114,1085497268340244624),(1115,9224403478281526370406),(1116,10201342041),(1118,8892321554207240667232),(1119,1099010816002007221),(1120,1099008066820014182),(1121,9408965512754617835616),(1122,1099010815598895206),(1124,7969952806079697199254),(1125,42041784826827198400054165761296638100),(1126,1031425482019987558),(1128,1108016365586137190),(1130,1139543212245549158),(1132,8892398122548403535956),(1139,14362542169),(1141,1148555358362910816),(1142,1139543212245295206),(1145,226506308247625),(1147,35667148997762392384774173),(1156,139646433173529),(1158,9408924975409095385184),(1159,1053962173263609884),(1162,1148550411902967904),(1164,76473782561672965675188326),(1172,139648178307161),(1174,999920078052008032),(1175,1053962173263740972),(1178,1148550410157940832),(1180,1139536612960796774),(1187,100065759404086),(1189,455611504253010834583422894153),(1190,1324114368627302439),(1193,8892398116500686610516),(1195,125907370434662),(1201,8191345281055680061594),(1203,999919527759421536),(1204,1080995318114664551),(1207,37783285781004497699143739),(1209,855785096552530022),(1214,8892308039558457909344),(1216,8892330561406831796320),(1217,846786653429897554816791928851),(1220,73752887702700670920073420),(1222,131954147041304),(1227,2548021),(1228,116560380264532),(1229,279253417023684628),(1230,140203907276953),(1232,8892330561403274535008),(1233,8449626715835140964484),(1234,115460643593078191449555006),(1235,138552692973652),(1236,100063880069148),(1238,1108018015256494182),(1239,1022438076189417620),(1241,4612149944718035689517),(1243,6288081817707545731848874188267570),(1245,1071982619825324134),(1246,139652204830804),(1247,2793781),(1250,954868134027698260),(1252,9335178535359663939686),(1256,1387164214258737197),(1257,1135035763589218428),(1258,9335137999113988767828),(1259,75566940623001156505100451),(1260,139104396026076),(1261,103367511405016791560798230),(1262,11678261344),(1263,1139541013557887076),(1264,1148550411298586726),(1265,59155717019007883790944285068599533604),(1266,66801010733993954571919496),(1267,9408830387721352749152),(1268,11437512782895235981337),(1269,77078097771412606093410400),(1270,1144042962843959422),(1272,1148550412170936464),(1274,104465954168934),(1278,2150123604822501335320604474130436),(1280,107598235323386771469082629),(1285,138552693219412),(1287,9408965512754818695312),(1293,140203907596463),(1294,124258102992998),(1295,84628386437720248095547414),(1299,42374132442590650273090883088098410644),(1300,1130524467246309524),(1302,846844682090604492249562013718),(1303,102762421323925919248326729),(1304,9224480056517621768355),(1305,1693418338057363481),(1306,12282355848),(1307,12819292304),(1308,16912228424),(1309,3416373),(1310,3088693),(1311,17114325136),(1312,841834894010688850359902347284),(1313,1697925787183579228),(1315,114910106517649),(1317,3449141),(1318,16107593847),(1319,25234210844),(1321,7932928714643804110992),(1322,228706338275416),(1323,9076761955752708694168),(1327,3416405),(1328,140203907703013),(1329,11437841596249796960306),(1331,309521886043754414385807376404),(1332,169328482099220),(1333,4612077878327770497053),(1334,16913399905),(1335,4353900024138769514516),(1336,3481957),(1337,257522057164172478927826354196),(1338,14647012050793696116740),(1341,1085497264917741713),(1342,11437841578103627202582),(1343,3383607),(1345,292185284589678529463749853209),(1346,69219378967641615043338372),(1347,125906363785364),(1348,169328750534676),(1349,3514709),(1350,12819325072),(1351,140204712902839),(1352,101166211080337),(1353,69218973125745250625945748),(1354,169882466189400),(1355,9003042556540749947013),(1356,108314177724548),(1357,1396185707433091094),(1358,1387164214124494893),(1359,9003002018649833939091),(1361,10330901836139807842326),(1362,12751986841),(1363,116010624786578),(1364,117659959255191),(1365,139104127590618),(1366,240188176125331214833752940564),(1367,26598397412078324008796180),(1368,3210116305033915211784),(1369,9408965495708966043801),(1370,9076798002144061595846),(1371,3547445),(1372,9003042556543971393668),(1374,75566055071195379099230367),(1375,3449143),(1376,100065961246871),(1378,11678261401),(1379,3449209),(1380,3137895),(1381,9076770979996407218326),(1382,959382731456159892),(1383,819724956002148411),(1384,1711436585126092892),(1387,1099004216314462371),(1388,73752924434039986877177989),(1389,134702322122836),(1390,12544222866020157857812),(1391,1026909235994984544),(1392,73752592536779443454517410),(1393,7859114700806403817619),(1394,73752592536779443454361757),(1396,1603338098971279396),(1397,13134568225872584286281),(1399,468424944620576788),(1401,91270472212616),(1402,187474652233816),(1403,35667149015778442175086612),(1405,9408839395470833500310),(1406,12544177830023884120084),(1407,1531271707766587412),(1408,1139542662825353429),(1409,8412544058910582046852),(1410,3416421),(1411,1603340847884836900),(1412,828762948495523990),(1414,15385147566806989709348),(1415,12282355862),(1416,255046176864330879080394727460),(1417,93697396390432779767570485),(1418,1396149973036736550),(1419,140204511707319),(1420,1387138925356941332),(1421,828758549710790792),(1422,96218274619528),(1424,13245230674816619020324),(1425,1085497817693896837),(1426,8376927351593282970459234346778646),(1427,1148557009576886492),(1428,16107610236),(1429,16107413548),(1431,1139548161054703709),(1433,9003002018100078354585),(1434,1535756613347213332),(1435,125906430828680),(1436,12544222867120810532893),(1437,169328482099236),(1438,1107988325019869207),(1439,12544339963460102823956),(1440,56830784998207272559928974162472091673),(1441,65289853518022464668844180),(1442,11437553330685313736729),(1443,1148519072331612310),(1446,968378385771700371),(1447,94905362862214706264162330),(1448,105015709917320),(1449,140200014774425),(1450,108203214751036998446268454),(1453,140203907481775),(1454,11585127269531094761514),(1455,454910296507981849),(1456,99135754527523827993837585),(1457,103367511432038939215175702),(1458,860289793879400594),(1460,93701159719882998069764146),(1461,32644723768254779986575385),(1462,101167351988368),(1463,12751995033),(1464,125909249728645),(1466,138548934877212),(1467,3837251559244798656537),(1468,8449581680390569140357),(1470,1391677162822115353),(1472,1148550411969175653),(1473,1148557009375551696),(1474,132506923606224),(1475,238047958835220),(1476,207261633257492),(1477,138548935122972),(1478,9003002020299101339717),(1481,9076793500193768792262),(1482,3383639),(1483,1387155418031357977),(1484,968391030155190375),(1485,468422743315333156),(1488,1693410641006108727),(1489,7932928714643804045465),(1491,126035128867289459990429732),(1494,139654889193569),(1495,139104395854029),(1497,206715098931273),(1499,11585104749883287748634),(1500,139646433304677),(1501,102761941677051505598177305),(1502,17047617661),(1503,102762421323925919114010644),(1504,30528587061584316315639828),(1505,106393699810843989130215456),(1507,206715166064695),(1508,102762421346442267177754644),(1509,9261121310098747441318),(1511,17047142519),(1513,7969822197841742971016),(1514,226507315019864),(1515,170981977817176),(1516,64987511238522682488291475),(1519,13208400242012121243718),(1520,125908376854661),(1521,1053967671761666148),(1522,12349341759),(1523,3837377679276154200109),(1524,1112510068736827588),(1525,11437512780696078565398),(1526,26598323611591230288461832),(1527,29319587310865558299418632),(1529,1085497268340654251),(1530,27808540860944495759736852),(1531,10805747849),(1532,9335178535360469369037),(1535,9297974253752878801020),(1536,84628054391824420939399176),(1537,14351864145614343290884),(1538,1099010816002007204),(1539,7969822190145161576593),(1541,1693418337856061513),(1542,12752183456),(1545,15385071002865149583433),(1546,9297974263098257735804),(1547,1139540463466594500),(1548,7822230225905956069522),(1549,108203214782563847118823462),(1550,1387155418031472665),(1552,9076653869361651925167),(1553,132507124867277),(1554,135805525598381),(1555,11437661434118532382758),(1556,9003002018100078125204),(1560,9298154428528259072029),(1561,9297888682611179692156),(1563,116558433886297),(1566,12349145127),(1569,1071986469458567338),(1570,1139540462795399294),(1573,75566645439072129009475747),(1575,2190757759251544668352068463411268),(1576,15384998937023700443156),(1577,35667149015778442174963732),(1578,85837312243812533516058644),(1580,94905178111042243969392659),(1581,1860053724232704050),(1582,10883876259756947587076),(1585,12544182333624451440660),(1586,139104127500388),(1587,75566940623005555088785586),(1588,100067638698036),(1589,1387155418434150425),(1590,1139541008322428956),(1591,999917328065290387),(1592,1540282755446382614),(1593,1139548160853319900),(1594,11585104751532957949978),(1595,84628054328761381772492817),(1597,881516070650823149021578207252),(1599,1531274456747122755),(1600,12147064860),(1602,1148553161084854494),(1604,13134568228071808999492),(1605,94905178124557991190732831),(1606,126035018231859363464044579),(1607,1085497268340654255),(1608,14056833363716612849684),(1609,3579060210200035606557),(1610,75566940623001157109194899),(1611,8892398122548403322938),(1612,140204578832588),(1616,1085497816955330684),(1620,963870387829194903),(1622,76473782489603825892761810),(1624,73752887702700670785831116),(1625,1099004218327990453),(1626,1135009372893569078),(1628,3837337146331765317661),(1633,5172633493307874108342654270357656),(1634,2190757759251544686370865824809028),(1635,3136225745947647483926),(1636,2793783),(1637,113945612425733335698653254),(1638,1139531116745236628),(1640,1022571721747150195846537592854),(1642,9003002018649968648388),(1643,9002984003701568995421),(1647,27808540860944496162414612),(1648,609131789255712101706524459157),(1650,65289853454972069885542553),(1651,9003002018649834405909),(1652,59155595247797978153627314209654808612),(1653,1144036915731415198),(1654,1004420376862843026),(1656,1031449121452834983),(1659,982944339723124794798035222532),(1660,102266795630643),(1662,9076798001593163866135),(1664,14462814860124271362078),(1665,12348547105),(1666,881445952805698035491350847497),(1667,6863008549520194969746),(1669,196270745256024),(1670,35667296643782474791059492),(1672,16912957498),(1673,40545916536407217510339082344980717604),(1674,5071211541165355067697820354396340),(1676,7969817686545936883848),(1678,468422743449575460),(1679,1148555360108110007),(1680,3837377677628094578708),(1683,954846687443263509),(1685,12544348967910376710169),(1686,7969822190145161576581),(1690,9371761239394169684094),(1691,1148555360443703471),(1696,1144013822228578430),(1697,125906430664837),(1700,101166680703109),(1701,12349390981),(1702,1053962173263577112),(1703,73752887684684622807072900),(1708,2535603290470878943056946906439748),(1709,7896030720696392024215),(1710,887310292803158149),(1711,309521886043736399437541646361),(1715,116561924366485),(1717,812120101421584147895967424520),(1718,1391646373409366054),(1719,604183656060510382628975837316),(1720,102762421346442267177754649),(1722,999917878962077875),(1723,1085497817693896828),(1725,102762421305909871135760404),(1727,135805525598372),(1728,13134568225872584187940),(1729,131955422699664),(1730,1112518866104737967),(1731,107598235323386771469148165),(1732,38085258972452033805811718),(1733,534854781291855223645763944593),(1734,9002839869819446263941),(1735,73752592536779441508130964),(1736,9335137999113988522038),(1738,138550679707702),(1739,37782658519623655907237908),(1740,2535603290470878943056946906439753),(1741,2535603289261842402443279603408941),(1743,1107989974220185766),(1744,1148550411903025342),(1745,1148550411903082704),(1746,138550679953462),(1749,16175186125),(1750,1148553161084461231),(1751,1148553161084395695),(1753,9335106465120168362038),(1754,11437373172956055117849),(1755,9777071615334374490116),(1757,15369412774),(1758,9076798001594171441305),(1759,1825629815405912092242252031639556),(1762,123615100264523036400721926),(1764,1053963823134769180),(1765,9298212976966775767068),(1766,130307496837164),(1768,114911314493585),(1770,9003002018649834406021),(1771,140203706245335),(1772,13208332681419566948390),(1775,1144036915261628574),(1777,125906430894216),(1780,9408938480159858057399),(1781,128657491853384),(1782,75566940623002805772632227),(1783,6346382552037966684181),(1785,73752887684684622807072905),(1786,1148557008570065101),(1789,1053968221517553861),(1790,1026922973514604573),(1793,1053962173935091798),(1795,837767947586076827),(1797,40878142403238244656586332739084689557),(1798,1148557009375502556),(1799,140204578537635),(1800,75566940623001156840734867),(1801,9372085528807870210174),(1802,9408970009756571443364),(1803,3726571098101277630489),(1805,812120101274010199155186147398),(1806,16107995241),(1810,76473450488750592482508852),(1812,9298154421375527026716),(1813,138546786959388),(1814,138548666441752),(1815,702618172557680668),(1816,6653284013773808845578436851466244),(1817,9335106465120168116248),(1820,113945612353666944493731862),(1823,103367511405016790553763859),(1824,1765480330611736622),(1829,1053962173800874181),(1831,1387164214124453908),(1832,73752887684684622807212180),(1833,13134545706773861965860),(1834,1026915278745280556),(1835,15302434957),(1836,1135006622973837436),(1837,1387155418165714973),(1839,414379549934395411),(1841,9335106469518751998149),(1842,9002839869818506780819),(1843,15200603562677809987652),(1846,10404346509172259651611),(1847,886400735498763035597200678959),(1849,131953543389330),(1850,999917878961954963),(1851,132506520780973),(1852,14228693133),(1853,1531274456680013844),(1855,12618036868861838139465),(1857,102762421305909871135793181),(1858,15301681255),(1861,604183655912936430035876872329),(1862,76473302901284455144849452),(1863,1387155418165714969),(1864,169330495365139),(1865,8855396511171925418130),(1867,30528587061584316315639837),(1869,1080981020705308821),(1872,3210012722242485723161),(1876,3136225745947647590425),(1877,11437373172956323569689),(1878,84628054238689389359341587),(1880,1387155418031431685),(1882,14362026069),(1884,11585127269531094720547),(1890,3984965149813752897572),(1893,9408947483511224983702),(1896,103371385505016089722675270),(1897,1387138925356883993),(1899,9408979008708549451930),(1900,132506520781005),(1901,959382731590189211),(1904,959367338091774085),(1906,1693418338057379913),(1907,1135037413527871660),(1909,1693418337855938585),(1910,1693418338057461785),(1912,84628386433234242399084569),(1913,1387164214527172653),(1914,4746643452373866307779312733159587),(1916,67103463518288104781955219),(1919,75566645439072129009574063),(1920,631424986976139925256530575535),(1921,5132068670473793295138974252548244),(1922,73753109063630655013429452),(1923,8744815134718435819683),(1924,14362771575),(1925,1387210952025743396),(1926,7969952822024226644115),(1929,125906430599301),(1930,15237582615918338859061),(1931,1396220891536728086),(1932,99136972084698533870510148),(1943,1148555359906619582),(1947,84631596171194570847207444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444493 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2662424c08d0f05 0x2a8c1d24a098e9e 0xc34126837504e2 0x116c2628111061e) (w 0x261416687070c62 0x27ec1a786f50af6 0x190c6c0874b043e 0x342d983611262)) (q (w 0x13b428389ef066e 0x21e43b9886d14fe 0x27cc775886f160a 0x2664422896b0dc2) (w 0x26f2422c8ef1412 0x11544e249bd8af6 0x7f41d289bd0006 0x21144cc8a0909e6))) (q (q (w 0x27dc28389ef066e 0x152c43945079382 0x1d3c2bd48458a7a 0x19ac642867b07ba) (w 0xf8408586811b56 0x27dc1b0874b13f6 0x141e4cc87210a0e 0x19ac22a8a3f0985)) (q (w 0x1a040858dab0d2a 0x26660cb808a8cf7 0x23b628388ed1415 0x27ec342810b059d) (w 0x90c37c88d911da 0x5ba167c5070dae 0x7c40b948d98aee 0x1a3c15e863291db)))) (q (q (q (w 0x14742d546338bce 0x27e04f8de2937b 0x22c50d859d16b5 0x27ec04f874f03da) (w 0x141c1b289f9103e 0x271603d83a4813f 0xb3c40f89fb013e 0x1a3204fc3370a0e)) (q (w 0x350a167c5e5084a 0x27c4fb45078676 0x1fa41ec8cca813f 0x151c395481f8c26) (w 0x11a46564a098da2 0x13544fd8a070a8e 0x170430e4a0d89c2 0x3cc073882e8c3b))) (q (q (w 0x1b5c19d832e9423 0x20bc2e18ab8865f 0xcbc12186d70a0e 0x1ca45d64a1388ee) (w 0x20bc44383cf10fa 0x2a4c17f84f505ae 0xcbc50989fb01fa 0x21f619d86d70486)) (q (w 0x2892443c74f09e9 0xc8c4174a1386ca 0xcec73282ff05ae 0x3942191c6d901fa) (w 0xd945128887910e 0x3f419d8acd10fa 0xbfa191c3230db2 0x2c143d24a2b85ae))))) (q (q (q (q (w 0x88c3c347a594be 0x118406f85e9148b 0x2c1423f848508be 0xb545d14a4994be) (w 0x1b8c5e78263140e 0x67a528c33b0dc2 0x296614d822313fa 0x27ea52dc2630df5)) (q (w 0x286430a83230812 0x247a204ca5110fa 0x264c49f870707c6 0x18541a7836306c2) (w 0x27ec270887d1432 0x14cc38a4a518646 0x33423f87610a4a 0x322435385b7003a))) (q (q (w 0xefc2ea8c7b0bba 0x29222dbc4e10c2a 0x18e4322863d165e 0xdbc49f891f0b6e) (w 0x2894369876f06da 0x21bc52f8b0514a2 0xefc30a84e10812 0x21f450c89b911ae)) (q (w 0x2912191c32313f6 0x247a1b6c6450c7a 0x98413c440986c6 0x2916230878690fb) (w 0x273a476c0f511d9 0x18646c443238646 0x17e45b081c30562 0x1fdc73f89db0ed6)))) (q (q (q (w 0x21dc5ca8841160a 0x16cc1df886d10de 0x14d4509461987b2 0x23f420480d5090a) (w 0x273a204ca5f0646 0x1c143924a519dd6 0x23f45e78a5094bb 0x1026204886f0646)) (q (w 0x102620483bf139d 0x1a740a78d030615 0x1c1c31c804b14ce 0x9343198de30a6a) (w 0x3541b28dbb144a 0x264c1668363123e 0x23f419b86d7069e 0x1e6c3e882430646))) (q (q (w 0x18e416d4a659446 0xd946dd8a250c66 0x299452f88811446 0xd8c48f80d50486) (w 0xc8c47e8a190dae 0x23f427289790812 0xc8c49442db8646 0x1c941dc8cd68813)) (q (w 0x21bc58288810baa 0x190c30785b30dfe 0x17c01c820c94cb 0x36ec6f18259180a) (w 0x83611a83370db2 0x29fc3b98f370619 0x281c43688790232 0x28643078a650dfe)))))) (q (q (q (q (q (w 0xd8449f86d9041a 0xd3c4c98707059a 0x102419b82f90186 0x2f3c4bc832311fa) (w 0x3c4081882f046a 0x52a106c2db13f6 0x2c144a581191a0a 0x21bc4e78a070ee6)) (q (w 0x1d3c37f84ef10f2 0x966321860f0b66 0x125c12c8ad71431 0x24fc36c8235041a) (w 0xcdc17c80c306c2 0x10240788103105e 0x2f3c4bc832311fa 0x83651182db13f6))) (q (q (w 0x34406285b50ba9 0x76450c81490c2a 0xdd412683a51b76 0x273c08c879f061e) (w 0x127c1dc84ef140e 0x147429385370946 0x1dcc58288810e4a 0x21b443c886f14fe)) (q (w 0xb341b1891f11ae 0x24a43a78acd0e0e 0xd3c4c986d9041a 0x23f416d89fb066e) (w 0x3465e789790646 0x90c1e78d3505fd 0x128c4e78eeb1432 0x2b3436c832311fa)))) (q (q (q (w 0x22fc5dc8a1884b3 0x9642a2853b13da 0x2f3c3a780d10dfe 0x288c494847b066e) (w 0xb6c4fd86d9041a 0x18cc6dd40d18646 0x190c50c820d8486 0x1b6451180d10c72)) (q (w 0xb6c4fd8361127e 0x1b5c10640d19426 0x83631c86431432 0x1154148862d17e5) (w 0x9c410e805f0106 0x20bc52b825b0d76 0xc8c05c810301e2 0x1b6406882d5065a))) (q (q (w 0x128c41d89e2843b 0x22344f683d30c56 0x18544be86971dce 0xbe450c846d1a9e) (w 0x87c12182411a82 0x357c4fd86d9043a 0xcb419188fd094e 0x10244e7872101a2)) (q (w 0x1d3c49f820d0e0e 0x19aa106c9931446 0xe7c2d785451e0e 0x40c417882104b6) (w 0x13bc7868b431a82 0x18541f189fb08d2 0x1c8416a832d1432 0x34437e89cf127e))))) (q (q (q (q (w 0x1f1401c8694843b 0x87436b88bf0c1a 0x1024068832d0646 0x11543e28a52843b) (w 0xb541968323043a 0x3084529421d81a2 0x1a5a12cc6fd146e 0x87412c82db88aa)) (q (w 0x288c1b0820d140e 0x1c1c06882d5065a 0xd3c48f89930e9e 0x3461b18365144a) (w 0x1b6400280f11add 0xf6471f80e4841b 0xc8e336881e843b 0x28ca204c6750115))) (q (q (w 0x14d402345378f9a 0x2572023c0d3034a 0x6945f545b581a2 0x18b616c8e108c1b) (w 0x22c1ba81ed0749 0x352c1268261162a 0xc744f6483b9e26 0x196434748bf9646)) (q (w 0x278c0c4837293c7 0x11bc0c184c50b8e 0x75c2d58451117e 0x27b245fc3a10afa) (w 0x16ac21a89e38aea 0x115405280850d2e 0x98413688bf0116 0x22c3458404917f)))) (q (q (q (w 0x171401480590bde 0x281c45f89bb04ea 0xc3c1ba81110232 0x257416281a5162a) (w 0x101619e88fd048a 0x26ec2ba868b0b55 0x2ac42f78a071646 0x93413a804b0052)) (q (w 0x1f0c53f8245080a 0x257419e88fd1d1e 0x12c29a8060880b 0x7dc0a7891f0212) (w 0x1e9c545840503b2 0x3a3c3e58bbd0f3a 0xcf447e84e501b6 0x257401684770e42))) (q (q (w 0x26ec1ee4061848a 0x22c2e282610512 0x25e2202c1ff03da 0x3443a7833100c2) (w 0x1d2c0218b7113f6 0xdd4754897880c3 0xe94126826311fa 0x25740308d4b1a86)) (q (w 0x1d3c5de840501a2 0x1d2c0218b7113f6 0x1d843c587b280c3 0x89c103828708ba) (w 0x13a41a189fb140e 0x28ec3ee84f509e6 0x22c3e880a703c6 0x9741308b15105e))))))) (q (q (q (q (q (q (w 0x6944dc88d7049a 0x1c1c068895d058a 0x18c473689fa83c7 0x1efc3c584f50f42) (w 0x82c143816d0f72 0x4440dd8281129a 0x1f6c58a860b0686 0x1fec50887c314fe)) (q (w 0x9cc10f823705d2 0x1e3449f870703c6 0x64c1a983671326 0xe941ba81a50b96) (w 0x25744bc82c5067a 0x11441e841e381a2 0x216473b8793040f 0x10d403a478b8cb2))) (q (q (w 0x115402e80a50d2e 0x78c3c58373151a 0x1c8419e8815074a 0x1843a7840501a2) (w 0xdf2030c74b177a 0xe640a58aaf0122 0x34c53487cb0f3a 0x150a048c307055e)) (q (w 0x2daa0f1c33104c6 0x25621bec2290c86 0x262a1b7ca2106de 0xc0c256439986aa) (w 0x1d2c4ad43038d56 0xcf413082728a87 0x119408d84ac8f17 0x16ac0ea858a8f27)))) (q (q (q (w 0x16a23dfc40b08a2 0x3ac74947fb89ee 0x19b42f989ba917f 0x184c4e545f3849a) (w 0x1b3c55586f91427 0x29962bb85a894a7 0x110627a84410b4d 0x22a533c46d0769)) (q (w 0x27aa0f5c1fb03d6 0x27ae27784690dea 0x2a7c6148333027d 0x28436a817302d6) (w 0x10946c183d30102 0x1745b64a77893a 0x2a063a68a2294f3 0x28dc19a80210749))) (q (q (w 0x3ec431402180ba 0x14342c34aa193f2 0x2aae19a83a49547 0x1efa558c36b1865) (w 0x9ea3dfc0750866 0xc7a010c3350042 0xcd4135805d146e 0x6a43df426b8042)) (q (w 0xc44be8749054a 0x2b1419a826b02d2 0x6a651b8021161e 0xcd45878ac502d1) (w 0x2aee5878bd28f7f 0x2b0e09280eb0f7d 0x2b4e0fe84f502e5 0x2b561de8645189d))))) (q (q (q (q (w 0x7f23e3c7c70b5d 0xcd420883a50b0e 0x104637b838b133a 0x1f8a4cec3351575) (w 0x2aee04582790632 0x2b1419a899d1a32 0x1044417499d946a 0x20545cc84130e9a)) (q (w 0xe241d244119586 0x28d456283350822 0x842208c99d09ea 0x4a455d499d866a) (w 0x1044094c0310f7e 0x267451a8021066a 0x8419a81288823 0x13cc0d44129946a))) (q (q (w 0x2aac4fd89f70e9a 0xb7c0928171168e 0x2674208812910ce 0x49619a8a35158a) (w 0x4a612f8ac51555 0x28943a6897d1441 0x1d3c4be8bbc8353 0xda415287490352)) (q (w 0x97c5628021066a 0x152c29e80108353 0x2a042ef85c10e56 0xbb4367884b0d9a) (w 0x205460c80b706e6 0x2ac205bc02105f2 0x2c0c05b8a110e96 0x96c09284770352)))) (q (q (q (w 0xcd412f8ac502e2 0xdfc1c58a370062 0xbe4094831b062a 0xe92010c0210f7e) (w 0x97c56280210632 0xcd413c4021866a 0x55c53c40218042 0x86010833504d6)) (q (w 0x1d4a05bc05b1a91 0x4966ec876b0b76 0x3b2094c2b11031 0x3b6206842d00da) (w 0x6a602e81fb02e1 0x9ae1a086a5068d 0xc560bd81770ed9 0x16ba18cc7571a01))) (q (q (w 0x2940b987c70356 0x3bd20d5c1fb00ba 0x35720fdc3e507d6 0x22341064335806a) (w 0x2d1c0e98a8e841b 0x172431a86cc8683 0xe940fb8372868f 0x92c02f82708823)) (q (w 0x71c0ff8005001e 0x71e198831f074a 0x1a5434b86270be1 0x16841d245df88aa) (w 0x17c60ff83a48b43 0xe9231ac22914e5 0x2b2a03bc5f100ee 0xb3402a47bf89de)))))) (q (q (q (q (q (w 0x205603280630f8f 0x11d21efc4f507bd 0xfac25c8aa30a8e 0x86c0078605042a) (w 0x19f43a081d50696 0x105c1f084c3097a 0x32b210ac7290e22 0x86e2a0871308d6)) (q (w 0x15942fe811b087d 0x1bc45ca8841164a 0x14f42a5892e8237 0x16ba23ac72b042a) (w 0x152466a8989084a 0x194474644b983ee 0x19463a7893c8c0b 0x24aa248c6cf0921))) (q (q (w 0x295c374467d89c2 0xcb455382ff01fa 0x11b435e86d905aa 0x24ea196c6c308d2) (w 0x4a440f46e99c1a 0x311449741298b5a 0x212e49f86551bea 0x952433c74b1279)) (q (w 0x17f43dc888d8562 0x17f24cec7550bf2 0x28222fec5f9111a 0x13bc66a488d8ca6) (w 0x93460d826294af 0x24bc2a8872a94f3 0x24aa553c6d10ca6 0x1604555c933103e)))) (q (q (q (w 0x212c49b85b3154e 0x1bcc58b866d0cee 0x1cb40d2870f151e 0x15dc3288ab18716) (w 0x1bdc1c587190e8a 0x23ac5554abb9262 0x2b0e3a78aab8a06 0x2c5c49b866d0b66)) (q (w 0x69435886d50a06 0x2b5e558893d0716 0x38a573c7171a3d 0x16c45614aed8d82) (w 0xe2c558893d034a 0x24ca561cb170cda 0x24ac22d84690d06 0x158c2818ac31bd2))) (q (q (w 0x2b0e37b838b0e8a 0x15fc045806b06e5 0x24aa578c7451a6e 0x13d454488dd16fa) (w 0x694251849b0186 0x16cc3368aaa95f3 0xe2c0d28503162e 0x1cde39b86929557)) (q (w 0x2c2e50d89dd0b55 0x195c2168af9126d 0x1b0c38d8737124a 0x10b62a284511616) (w 0x195c5618af1086d 0x10b455589371bf6 0x24bc3a7854508a2 0x24f455d8ad715ce))))) (q (q (q (q (w 0xe2c17389311562 0x131c53744378dee 0x694251849b0186 0xcc41c8807694df) (w 0x24ea1c8c6f70716 0x13d46734437886e 0x11ac16388dd05d6 0x23fc30289250f0a)) (q (w 0x151c1b5872b06aa 0x97c03b4aab8da2 0x2ac619882730e9a 0xbf255dc4371021) (w 0x27d449288ff0bb6 0xcc41aa836b11ba 0x24ac2edc1a50042 0x23fa55dcabb127a))) (q (q (w 0x2b5e3c28ac386d6 0x11542d784f511ba 0x24ec3a6854713ba 0xe1c43c8867156e) (w 0x24fc1bf8925146e 0x24dc2638c0a95e3 0x69422a89d90b5e 0x24ec3a5893d0a8e)) (q (w 0x24ac578874d13ba 0x24fc55d8387146e 0x24f221bc931086e 0x24fc3a58abb86ca) (w 0x10dc578c9210716 0x2c7e1cb807695f3 0xb543a5874f127e 0x24f457c832b164b)))) (q (q (q (w 0x10de21b892106ca 0x2be616a874f163d 0x2c961b28b251279 0x24ec37b8dad00ed) (w 0x24f43a5874f127e 0x194c5934b2d86aa 0x14740888b470d6e 0x15dc4998e7b18e2)) (q (w 0x2a3c2b1843711d6 0x194c2f78936965f 0xee428185810c1e 0x2ce456e893b1266) (w 0x55421b8a8f165e 0x23fc1b98ab1127e 0x1f2c54587c3172a 0xbac51d886f0dfe))) (q (q (w 0x6945968925058e 0x1042558cb251242 0xdac49e8b2f8e9e 0x3845584b31965a) (w 0x2c944908b3111fe 0x26942d54ab1886e 0x1a5c34a87290cda 0x38417587c31116)) (q (w 0xdac49d88ff08aa 0x10dc16388670e9a 0x269657887090dbe 0x28dc49f8925073e) (w 0x2ac41ba838b06fe 0x2bc633e84369563 0x184c37941b38366 0xd5449281b31276)))))))) (q (q (q (q (q (q (q (w 0x2ac410f874f127a 0x24fc1c5892b15e2 0x2be449e41b38e9a 0x24fc592c38b06ca) (w 0x6ce0d989210e9a 0x11d25a3c38b0431 0x1dbc36782fd1b9a 0x24dc1b9886f0e42)) (q (w 0x2d7c5968b311476 0x2ac410f8437172e 0xe2c396892b15e2 0x2c9449081a50366) (w 0x248221bc02111ba 0x1d2c49e83650bb6 0x11d621b893f1256 0x28dc4ee89a51249))) (q (q (w 0x11d41ba838706fe 0x6ce0d98437127e 0x6ca210c5310841 0x6bc58c41b38662) (w 0x24dc31c81b31246 0xa2c49741af8c76 0x2c2c50d845508a2 0x24fc21bc6f50af6)) (q (w 0x11743a5874f1266 0xb40d787c30c62 0x6cc49186e5058a 0x24ec30d87030c2e) (w 0x248403c85ee835f 0x18ec49b8639035e 0x1b9417e8680835f 0x24ac49d81b31246)))) (q (q (q (w 0x21bc3a5893f08eb 0x18e421085db94be 0xfd400c822e8c37 0x24ac1df8b5f1ca6) (w 0x19b422485fb04a2 0x21043db868f0d2e 0x1fdc4378b0510da 0x248c37286ff10ee)) (q (w 0x1a045c085b30366 0x249c2fb86390c92 0x1d2c49f893b0c36 0x24cc28e84368033) (w 0x11d2117cafd090a 0x24ec1178a5f10de 0xee43a5893f0e9e 0x6be31c8617035e))) (q (q (w 0x6bc00c85db108d 0x1e42f340198c72 0x16c42e689370dae 0x24d41fd40798c72) (w 0x13cc37a857b0006 0x18c422d845d1266 0xd3c49282cd00f2 0x1c8c53481fd1242)) (q (w 0x6cc49186e50dfe 0x202449d801911ba 0x297c4378813156e 0x14d41b188fe80f3) (w 0x6be2e58e55090a 0x20dc49084610a51 0x39540d78d7b0c2a 0x172c493889d1256))))) (q (q (q (q (w 0x211c21085f70c92 0x1d3c493893f00f2 0x6be30a892a80f3 0x18203cc74b00f1) (w 0x6446e86390d02 0x24ec03c863b126e 0x2a944f8868e80f3 0x2044117c2f30fc6)) (q (w 0x6446e863900f2 0x14d464040199276 0x2204534873b1242 0x21e44378ab714be) (w 0x6600c81b31246 0x42c6eb8dab125d 0x245449580191766 0x2ecc342867a80f3))) (q (q (w 0x1c8449583dd0032 0x21a43fd401980f2 0x24ec00c881080f3 0x16c6f140198e9e) (w 0xb6441580d511ba 0x1b5c17f847b0cce 0xb9c00c80c30486 0x18643f44437866e)) (q (w 0x356431c869688eb 0x28fc72a853508aa 0x24fc49b82190cce 0x320406a88dd035e) (w 0x24ec1a789250e0e 0xb9c00c874f0e96 0x6be21b8937066e 0x181a21bc57b127d)))) (q (q (q (w 0x156c51f82f308aa 0x36c46e874f1276 0x24fc00c80e111fe 0x660d789210e96) (w 0x6be1ba8b13147d 0xbce0d989230ab6 0x1a7c30682af04ad 0x29fc16281190f3e)) (q (w 0x15ec27783fa84af 0x95c49984690dea 0x35c06387550f72 0x249c44e82f311ba) (w 0x24ac06181b31246 0x29fc00c89310e9e 0x24cc08c88dc818f 0x115408889e707be))) (q (q (w 0xdd451f839d0c16 0x95e2a481b31246 0x1ac438c842d125d 0xabe3a785030986) (w 0x24ca179c6f50f7d 0x44417983fb9bb2 0x9442dd800d0c1a 0x210412b80c7055e)) (q (w 0x30c0d9892314fe 0x64498874f1256 0xabc49a8606818f 0x31c43686ff0c26) (w 0x24c4372874f1256 0x31e0d989230032 0x2c5412686c70cf5 0x95e0d989230e42)))))) (q (q (q (q (q (w 0x1b0451484b502cd 0x95c1ba85030e8e 0x95e06189310216 0x13d4499869f11b9) (w 0x10b60d9892309de 0x23ac499869f0439 0x249c44e842d1452 0x24c40d989230dca)) (q (w 0xfea10ecb950186 0x28a4102820911d6 0x30c498842d043a 0x24ca10ec01d1082) (w 0xbcc07283fb8d3e 0x182c10281110152 0x3410e8375162a 0x22742a482571256))) (q (q (w 0x248c00c8931124e 0x7453f81930366 0x301470a8742843b 0x17ec36a83750cda) (w 0x8141048937162a 0x6cc49186e5044a 0x15ec1ee4209843e 0x95e08587470eb2)) (q (w 0x24ba179c4e10031 0x321408589811bae 0x24ba2ddc6f50af6 0x176e2a285cd8a76) (w 0x2ad400685bb1275 0x139c263857b0dea 0xbcc49884d51266 0x151c49e85bb9022)))) (q (q (q (w 0x24b4220460789ce 0xf3450486050aea 0x1b4466a89d905da 0x262421288a28883) (w 0x24f43688cd50882 0x24cc46e86070b76 0x131c26a84ed09ce 0x16ee5c486fe8883)) (q (w 0x30a406180fd1242 0x6cc49186e50da2 0x1d2c21b85a68c0b 0x114449d44378e9e) (w 0x24f4278874f086e 0x110449b86150c0a 0x115451f88ea8c0f 0x1d3c3a58437127e))) (q (q (w 0x1ac4302893d0c33 0x185427886071312 0x181649d8441126e 0x1d2c30c8e0f127d) (w 0x20ac49d89d9127a 0x2de466a8a9f079a 0x11a427886050daa 0x24fc3f486848c0b)) (q (w 0x29a451d874b10de 0x181e0d989230186 0x16a422d85630fe9 0x1d3c27a81fd093e) (w 0x2e5430289330882 0x181449987e910da 0x1a1440846198daa 0x24cc1ee86070c32))))) (q (q (q (q (w 0x363a303c93d0c0a 0x1b543a6861989ea 0x158c341461b81fa 0x1af41e6892f190a) (w 0x127c24e879508b6 0x24fc342874f09ea 0x181c49080fd0c36 0x18141ee89330daa)) (q (w 0x1b6430c4607927a 0x248449e874f01fa 0x32c6db8e308c33 0x31c0b388ff07b2) (w 0x13d44d7849d0772 0x1fdc1ee8141124e 0x29a400e80c310ee 0xba43a5893f044a))) (q (q (w 0x185437f8879156e 0x24dc30c82c50882 0x1814499893d0c0e 0x22740d989230dca) (w 0xb8a0b3c93d0e9e 0x18e432984590772 0x2232171c6d1164e 0x1d3427a8a290436)) (q (w 0x29a406182e3127e 0x21e44378ab7160a 0x276449b86150dfe 0x11040d989230dca) (w 0xb8e0b3860507ba 0xb8c490836502cd 0x29dc2d741679276 0x85c363893a85c7)))) (q (q (q (w 0x3417b80bf1056 0x160437a851b1986 0x1b540d9816709f2 0xbde38c846b079e) (w 0x248c3cf83750e89 0xbf444b46058366 0x85c3028a7f10da 0x1b942e18a270586)) (q (w 0x6cc491816711ba 0x21b417e42c38daa 0xb34302804314fe 0x62c05f8925144e) (w 0xf7437282c31056 0x1c6423585770a36 0x1b543ca84ef1266 0x6cc491816711ba))) (q (q (w 0xb0e4ec893a817f 0x6cc49186e505f9 0x1814216886c8c0b 0x1e5417b80bf07c2) (w 0xf3c36a816711ba 0x1194028877c817f 0x1fdc257814b16c2 0x21dc0dc8b950ee6)) (q (w 0x94c302886d10f2 0x4641ec87d504a2 0xf8437a86131266 0x248c3728927113a) (w 0x38e417e41b98366 0x24cc2b1811907b2 0x344158ce10166 0x110437280430b86))))))) (q (q (q (q (q (q (w 0x6cc491816711ba 0x1d3c53240b388d6 0xdac49e8aaf03b2 0x4dc76589330232) (w 0xb5c49081050a3e 0x2cc36680b51056 0x2fc06184970372 0x59c46e84410e32)) (q (w 0xee436a81b31246 0x24f2059c46b079e 0xd7205ac74b0586 0x24fa05fc35b1da6) (w 0x2ce05980b5816a 0x15d44578ac112c5 0x37ea0dcc46b09de 0x10c2f540b38166))) (q (q (w 0xd6e34f886c85ef 0x24cc1ee868505fa 0x24f43a78a571276 0x59c46e86e50dd2) (w 0x2cc36a81b31246 0x13bc25c40b3816a 0x21e455b8ad6816b 0x237437289371dd6)) (q (w 0xd760d9892302ce 0x2cc1ae83651241 0x2fe05f8924892f 0x3bac43c8ab7092e) (w 0x237437280b3126e 0x125e0d9892302ce 0x2ba225cceab1249 0x187a28fc60f1a16)))) (q (q (q (w 0x137400c46058c42 0x11a4277849e8c0f 0x23ac1fd85028c33 0x26042e685a687f7) (w 0x2aaa2d3c57b122a 0x1d2c49e82ed0e9a 0x24f43a685468b9b 0x2fc46e461b8e96)) (q (w 0x173430d816706ba 0x110437f8879156e 0x6cc49186e51256 0x2a9a05fc74b127a) (w 0xbb44ec84870a82 0x185430989371276 0x1d2c49e80bf1256 0x24ec300884a817f))) (q (q (w 0x24fc30a8613126e 0x24bc368821486bb 0x252a10ac5410aa2 0xcf43a987870896) (w 0x4941ec82050aca 0x248c3728927113a 0x3cba2b2c21f0366 0x1bd42788acb14c6)) (q (w 0x24ec33b85651266 0x24bc30b8215001a 0x59c2a085470aa2 0x34c06e80cb11ba) (w 0x2e544208ab714d2 0x2e6c436887914fe 0x1c3c47f835d0dfe 0x248c16286e506d6))))) (q (q (q (q (w 0x110405f893f0366 0xd7632882159256 0x1a0c11886a70c81 0x1d0460185630f6a) (w 0x29fc493889d0412 0x21bc582886d1082 0x1b9422086130dfe 0x5aa104c1b31246)) (q (w 0x112402580031da2 0x822118c3ef07e2 0x8c438b83b9013a 0x237449981fd07b2) (w 0x32c30b89150cee 0x14ec47f892f01a6 0xd74216821d0a8a 0x21b45ca8215127a))) (q (q (w 0x7406188770fee 0x1bfc43c8ab714d2 0x11043098b9b0dca 0x6cc49182c51256) (w 0x7605f893f1276 0x59c0638def11b9 0x2fc49f893b003a 0x2adc5348215127a)) (q (w 0x110430986ff10f2 0x6cc49186e51256 0x28fc22a8694803b 0x85449e874f055e) (w 0x24fc00e893b0216 0xe1425c401d817e 0x2760d9892306ea 0x2fe2368469027d)))) (q (q (q (w 0x74c05f8b851001 0x151429d8003125e 0x59c27a81fd07be 0x24ac0d9833901fa) (w 0x24bc6d1893e817f 0x24f42a2853b0e96 0x31e00e892106ca 0x2cc4ee864b191d)) (q (w 0x31e49580c70b5e 0x162c315869f1065 0x19e44c486931266 0x3bac436840d082e) (w 0x248c37289371256 0x1a7c12b41d38366 0x10dc49f8933147e 0x74c24b893d0e96))) (q (q (w 0x7fc0f689dd0b2e 0x24ac775886d0db2 0x2fc46e86e5126e 0x140a0e9c1b31246) (w 0x24cc34f809d813a 0x1d2c49f85a70e2e 0x151429d893d125e 0x29fc0e985af0a8e)) (q (w 0x31c49b8eeb10da 0x2fc46e892b0dca 0x6cc491801d1242 0xdec1a78924818f) (w 0x6cc49183eb127e 0x140c36089e083a7 0x125c49e874b127e 0xf64187824d03a6)))))) (q (q (q (q (q (w 0x28b425883750606 0x248c3728a7f172a 0x24cc2b184410366 0x2cc775893683a7) (w 0x2ce0d989230dca 0x3bac49f8685126d 0x248c372874b0fd2 0x21b455d82098366)) (q (w 0x12d4499811903a6 0x24ac06384ef0b26 0x7449080bf11ba 0x272063c1b31246) (w 0x1d2c49f8717085a 0x24f4104886d14fe 0x13bc1ee893306ca 0x7449080bf11ba))) (q (q (w 0x2c2c408409d9256 0x2fe1b2893d0bb6 0xc4ee8a1b1021 0x24f406380bf013a) (w 0x27600e892106ca 0x1d2c49f8a3f1b41 0x24841b2893d0b2a 0x2fe04e8455003a)) (q (w 0xf74281835b0411 0x245438b8a3f1266 0x204449581b31246 0x24f405f816711ba) (w 0x74490892b06ca 0xfea05fc09d08aa 0x24fc4368a3f0e32 0x59c46e874b0166)))) (q (q (q (w 0x115405f85db125e 0xd9449e809d08a2 0x7449081b31246 0x2aec3a7893b1256) (w 0x24aa00ec01d1242 0x24c41b2893d05e6 0xc9c46e409d803a 0x181c26384e50af6)) (q (w 0x74498802d0032 0x1a02059c09d1242 0x2e845d986150cc6 0x2adc72d8ac2817f) (w 0x24c449d80bf10f2 0x248c04e8921003a 0x5bc49d40bf8366 0x396c51d886f1766))) (q (q (w 0x2fc2bd836b11fe 0x2cc49e876f1256 0x274490801d1262 0x2ce49f81b31246) (w 0x2fd449b851d0585 0x248416280e11782 0x11740d98923013a 0x24c42668019127a)) (q (w 0x6449e8ac3003a 0x24c40598933099a 0x187200cc92b003a 0x198c47f892f01c2) (w 0xdac28e854b0a7a 0x7449882c30e9a 0x24dc00c809d1242 0x2fe51e8e5a8167))))) (q (q (q (q (w 0xdac30a88f711fd 0x2cc00e89310dca 0x27449081b31246 0x74498867d1256) (w 0x161a00cc01910ce 0x763a08743071e 0x131204ec46909f1 0x98413840b39582)) (q (w 0x27424e40c78496 0x6f42af409d8946 0xa1c3858bb70686 0x6820b3c2c70806) (w 0x88c322829b13fa 0x29c47298aeb0456 0x1214409880f0f52 0x11fa0b7c3bf09c2))) (q (q (w 0x27f20d9c45f0a4a 0x6f638483451d72 0x18541df8c7f1491 0x74e322863d14be) (w 0x362442a85690ead 0x17e415885670ce6 0x8262d9804116aa 0x8f210ac2b31cdd)) (q (w 0x119403e84af0386 0x1042fe88190f7a 0x1b841ec85f90562 0x1f630a8a008083) (w 0x87631e86450ead 0x8c647784ef11e1 0x1fd2157c4ef1569 0x2e5423186310a0a)))) (q (q (q (w 0xfcc04b814c8567 0x1fdc43c877300a6 0xd544a1409790ee 0x393a179c95b0587) (w 0x1e146fe430381a6 0x24047798018864f 0x621adc36506d2 0x324c4fb435d86d2)) (q (w 0x621efca031236 0xd4400c43eb88a6 0xfc62a88bf886a3 0x227a1f9c64d1c49) (w 0x24621fdc66104c6 0x13b44a4440385da 0xb341bd8b5c885b 0x11063538682886f))) (q (q (w 0x114e4aa86151291 0x243a231c33d0431 0x38a224bc9d30a9e 0x99a24bc4970a96) (w 0x20c05084b98422 0x36ac282c4571ba2 0x8fc00c45258d2a 0x157e1638c92847f)) (q (w 0x28522b2c3e5076d 0xf8408581bf0086 0x2400883b28acf 0xf7414445698026) (w 0x169e37d84190742 0x209c78a84a90add 0x101c3ad85bd0e6a 0x1cd2203c88b0bee))))))))) (q (q (q (q (q (q (q (q (w 0x100a254c7dd111e 0x1a1c36789d91cc6 0x15be29f84968807 0x13cc0fe84691001) (w 0xf8438784908b7b 0x19bc14186248923 0x1b442a88b268507 0x176e3708bde8b9b)) (q (w 0x23ca303c53b109d 0x151c6b7461b8d3e 0x93c58a461d8da2 0x196400c461f86ee) (w 0x11444c488e68c43 0x23e2312c4c70b5e 0x1b7c47e86e101c6 0x38c36088b281c7))) (q (q (w 0x1b8447c86df11fa 0x18ee2a58d4c81c7 0x22ca167c657059d 0xc8c6d5464195da) (w 0x110419146498b66 0x192447a86570d26 0x15dc4788d4d08a2 0x190407185630af6)) (q (w 0xcac2d140e395ce 0x1514477802d11be 0x27746a684511616 0x38c3a28a1b0e32) (w 0x1bdc3a7838b15ce 0x38e0718a8e8647 0x18d2220c427175d 0x16cc1df88e3058e)))) (q (q (q (w 0xda447a801906aa 0x23bc69384411c1a 0xd942e688db11be 0x1904309865b06d6) (w 0xefc1148b208883 0x642ed88ef0b66 0xf6465688df11ea 0x13e41b28e0d06d2)) (q (w 0x14542c0880b11e2 0x19b407184411a9a 0xe2c5478ae7162e 0x1c3c32086130dee) (w 0x11063e68bb281c7 0x38c47d451589c2 0x14f431d40e38646 0x23a45d986808647))) (q (q (w 0x236a2d1c8ef11fa 0x21e41b88ab71cb6 0x23845f385a30032 0x183c47484e101c6) (w 0x1a0447786d311be 0x23d43968a09164e 0x24321b8c70f18e6 0x196c3268d4d0aee)) (q (w 0x19346a685771616 0x23d21b8c3710cb6 0x1abc087861308ea 0x23a464284cb0d76) (w 0x1a0447886990b2a 0x23bc32689151706 0xdc42a585470646 0x23d21b8c8950e5a))))) (q (q (q (q (w 0x2254472816f021e 0x237c69388e911de 0x121c191447586ca 0x11d42e088f48b47) (w 0x237c69385a302de 0xda41b288e30032 0x147444a88e506aa 0x23bc2a788db0a96)) (q (w 0xc8c32686170a8e 0x185457b432391d2 0x237c47a8d27077e 0x1b7c19186d30d9e) (w 0x14741b888fd09c2 0x151c477854f11b6 0xe8c063432391d2 0x4bc5fb85b313ba))) (q (q (w 0x127c6ea8d130c4a 0x239c47784690da2 0x18545cd84c709c2 0x238c163836b11d2) (w 0x276447a822906aa 0xd9446f83690032 0x7b40c640c78646 0x11bc73a851b0b52)) (q (w 0x15d42d4412f8aea 0x31e06388f88647 0x161a23ac2cd0c61 0x18bc395855908d2) (w 0xa344b4840d082e 0xa3638787450e86 0x1d3447e80e311d1 0x29e2071c0c711f2)))) (q (q (q (w 0x112c56a454f9592 0x286c2ce87368b0f 0x274a2d1c9dd1a6e 0x151464c45cd8a8a) (w 0x18d604f894e8c5f 0x6231dc6551411 0x2c40b9464186c2 0xd940ac464982e2)) (q (w 0x236c08c89128ca3 0x1bd42bd84be8ca7 0x237a32cc46909de 0x23ac4ae442d885a) (w 0x256c1ba874f0e96 0x1282184c60d0612 0x37541d846618762 0x13c42348cd5153e))) (q (q (w 0x2240f4812a8cc7 0x207425741e9867a 0x5e40628465015e 0x1d3c1b740af85a6) (w 0x19ee1b380188cdf 0x233c33780cf0452 0x274400c40cf9396 0x2e8443c8ab706ce)) (q (w 0x25d42e58e1d1396 0x69c4f2466f8042 0x2b34250849f1d16 0x27dc33789590db2) (w 0x2562067c5cb019e 0x152417141a786c6 0x16c2e5836b0db6 0xb9c06781f102e6)))))) (q (q (q (q (q (w 0x2d4501466f834e 0x2f9c27084d513ee 0x172c70e83670032 0x844ba866f1396) (w 0x86205ac0cf034e 0x69e1ba80cf8e9e 0x19be01089750c16 0x226c29185310bed)) (q (w 0xa64055872501ca 0x1c1c1a18345050e 0xba4110822705d6 0x1f7444081a70157) (w 0x263c33787d11476 0xd9c1a98a210032 0x64c4d888cf06d6 0x25d416281110282))) (q (q (w 0x69e0f7816d0042 0x543a7805b11d9 0x1b5c17f82d706de 0x69c4ac832f0486) (w 0x104205ac0b5142a 0x6fc126830b06ea 0x184c53f804307c2 0xba45cd87c31c3a)) (q (w 0x69e16286e5043e 0x69c10c8197147d 0x272c1ee8bbd06a6 0x1c8405a84c709e6) (w 0x256414a802112ea 0x2d633d874f06c6 0x2d40cbc36b1441 0x29fc5b48bbc816b)))) (q (q (q (w 0xdac1758a210f86 0x844ba82c50186 0x86405a80f512b2 0x2d43a78196816b) (w 0x15ec2d440b5867a 0x17aa0d3c4ef01eb 0x225c13486f90cd2 0x186c02183e10986)) (q (w 0xf741be8a150daa 0x136400c8a211396 0xcdc4ac81a71406 0xe740ac833112ea) (w 0x2d447c854903ee 0xdac510874f06ce 0x10a421288c0837f 0xe7447586b11932))) (q (q (w 0x28cc4e58e1d05fa 0x2ef4501886f13ce 0x2a243a7858f1476 0x6940c988cf005a) (w 0x27dc06d833112ea 0x256405a88f9037e 0x65c1a9898f066e 0x28843a781f6837f)) (q (w 0xe2c208426986d6 0xa541b18b2e86cf 0xdac19f8a211656 0x1cbc0d8436f837e) (w 0x13a41a2821f02ea 0x1f440618a3b0fba 0xdd451f8db51336 0xd9c4ba811906de))))) (q (q (q (q (w 0x1d3c2a481a71406 0xa541b18959058e 0x23e419f87071656 0x288413481bf016a) (w 0xd4c4c7426986d6 0x9346e8426984d2 0x10441ba8a3f0616 0x25d42c78a0313ce)) (q (w 0x1d3c0168a7f06ce 0xb1c6358a210f86 0x2cac4c7829506d6 0x25640d280db06a6) (w 0x233c13489f706c6 0x6fc05a88f90326 0x56205ac197177a 0x13bc57d41978da6))) (q (q (w 0x25646288842837f 0xc841b286e114f2 0xe2c510866d12e6 0x14b4540874f162e) (w 0x8447c80d509ca 0x1ac435780b51236 0x1adc70e8a150662 0x1e1451e8a3284d3)) (q (w 0xcc41c58b1e86cf 0x2562214c6b706df 0x288c36f8367032e 0x246c70e82690852) (w 0x263c01088f9016a 0x1d3c2148bbc832f 0x65e0cb86cf1442 0x28d40ec804b0949)))) (q (q (q (w 0x1e741988077074a 0xd944ac87850f96 0x246c4c7836f02b2 0x9a601088f9016a) (w 0x5dc02a835f0ec5 0xd1404682870502 0x9a41ba8a370686 0x1f6c3ce8a8b0a16)) (q (w 0xb1c3c287c30f96 0xda41b2801912b2 0xdbc51181590e12 0x35427289b1119e) (w 0x2d448d802111f2 0x25d43a78269931e 0xd04146849086bf 0x116c37e838b072e))) (q (q (w 0x1d3466f83df1446 0x28841b28959058e 0x263c134852d06be 0x23e406a84e50662) (w 0x65c05a891b0042 0xd9a0cbc9f712ea 0x293446689591426 0x2d448d819705aa)) (q (w 0x8447c8331131e 0x272a0cbc9f712ea 0x23e416a895916be 0xd9a134ca150042) (w 0x19444ac435f834a 0x8447c835f06cf 0xf7e05a891b131e 0xd94510874f06dd))))))) (q (q (q (q (q (q (w 0x38741af895907be 0x8447c819704d2 0x246c4c789f712ea 0x86447c4197816a) (w 0xf8c03d8a1484d3 0x2d448d89cb09c2 0x1ee1b0801913ee 0x142c31f80630ec5)) (q (w 0x297c18b89e90346 0x21bc53f87730f52 0x354519886d10f2 0xaac0ec841b09ca) (w 0x1dc1d28c9911f2 0x65c37288eb0432 0x2d448d8535131e 0x35457743df93ee))) (q (q (w 0x1ec1ef8a0304d2 0x1c1c19b83610032 0x246c5108535131e 0x3d203dc9f7016a) (w 0x23e450181fd09e6 0x25641af802d14d6 0x27dc05a891b00f6 0x28844c78197059a)) (q (w 0x34ac0e2880880f7 0x1ee509807a81eb 0x21bc134cbb31395 0x256472d83df9476) (w 0x65c05a891b06ca 0x9a203dc9f700f6 0x246c29680e10f9a 0x27dc03d84dd016a)))) (q (q (q (w 0x106e1b28a6c84d3 0x194403d826912b2 0x3841ef82ea80f7 0x2d448d807b12b2) (w 0x263c0cb82cd13ee 0x9a61b2895880f7 0x246c50a8e1d07c5 0xf7e4e584e1016a)) (q (w 0x90c02185071571 0xd8400c83df0dae 0x1c1c1b28a2113ee 0x1ec4c783651442) (w 0x121429a8b2887bf 0x3bac1df886f14be 0x2d448d80d509ca 0x27dc3728a151396))) (q (q (w 0x10a60cb83df11f2 0x1c1c29a8c910e49 0x18e41b283b91442 0x90c37c80430bd6) (w 0x139406a84290dae 0x2d448d83df11f2 0xf7e03d89f7131e 0x2343c3861f0db9)) (q (w 0x201c06c863f0c8e 0x182435889cb0032 0x285402188c10276 0x121421083b90ba6) (w 0xd7c06489e90a16 0x1ec4d888cf09ca 0x1f2c54587c314fe 0x5645358a030dca))))) (q (q (q (q (w 0x14d439286390e42 0xbac52588850e0e 0xb3405a891b01c2 0x25644fb898f032e) (w 0x13cc2d4413b87be 0x4ec47c81fd0853 0xb450181590af6 0x27dc3908a6b0e9e)) (q (w 0x263c05a891b059a 0x4ee0cb83df12b2 0x148e3878b6911d5 0x25340bb81790ebd) (w 0x2a6c21b8345055a 0x288c384837b0dd6 0x29fc03d84a70a46 0x38417587c30fb6))) (q (q (w 0x65c16680b51236 0xf7c4ac89f7131e 0x5e647c813b1442 0x4742e78623080d) (w 0x10dc78a82ad0416 0x1c241bd86eb1536 0x1da08ec7db14fe 0x288c3b7883316d2)) (q (w 0x142c37f8c63023a 0x280c266845d15fe 0x1ec37289b102f2 0x1f2c54587c314fe) (w 0x3841758a3b10de 0x65c16680b51236 0xf7c4ac89f7131e 0x23e419e813b1442)))) (q (q (q (w 0x20cc5b48ab282f3 0x157c511876f1406 0x1ec47c81790e9a 0x38417587c314fe) (w 0x65c16680b51236 0xf7c4ac89f7131e 0x36da0bcc13b1442 0x23c21d80570c3e)) (q (w 0x2fbc0d183ed0036 0x1e9c2968add03be 0x3241af87cb1516 0x1f0c53f86e513d2) (w 0x82e16680e105d6 0x1c2c4498c630eb5 0x10dc1a187510d46 0xb341bb830b055a))) (q (q (w 0x1ae404688068617 0x20cc5a088931406 0x288c3b7875107c2 0x1cd2203ca21119e) (w 0x280c1e38e1d0be6 0x1c241bd86eb1d42 0x142c105830b080e 0x5e4272835f13d2)) (q (w 0x2e544458a8b0276 0x1f0c3e58a7f0fb6 0xf7c4ac80e105d6 0x65c37282cd00f6) (w 0x246c4d888cf13ee 0x22ba03dc98f016a 0x38742f987350ac6 0x21bc3e1888b0dfe)))))) (q (q (q (q (q (w 0x11a427782eb1476 0x5e627689ca8277 0x3a840888a030276 0x1c241bd86eb1536) (w 0x1f0c53f86e500f6 0xb3405a891b05d6 0x18bc0d3413b931e 0x2abc1ba81d911d6)) (q (w 0x15ec0df81111336 0xbf44e5419788d2 0x184c30a8566837f 0x82e3a389cb07ba) (w 0x12c41f485f50755 0x2e543f7820b0ac6 0x21bc37f8a230f86 0x82e1268a031476))) (q (q (w 0x77410583770db9 0x160c1ba830f0296 0x65c501879f0232 0x27a409d8a2302f2) (w 0x29fc372807b119e 0xbac3e5879d0f86 0x263c16680b51236 0x29fc5b484628277)) (q (w 0x377a0bcc2eb0f86 0x126c1d281d514ae 0x151c2d485af1b06 0x4440d481590da2) (w 0x7f40bc8a231536 0x4ec47c84f5067a 0x1ec17587c314fe 0xb8a09dc98f059a)))) (q (q (q (w 0x5e60fe84f50a8e 0x154c1d28a3f02b1 0x2b4c02d817909ea 0x34c47c81fd067a) (w 0x4ec06180b51236 0x90c549413b80f6 0x65e566880082f3 0x82e4ee8bf71635)) (q (w 0x514309825d04e5 0x13b410583a506ea 0xbd42e188f91396 0x1c1c3728e9b01fa) (w 0xcdc03d83651442 0x4ec4ac8243131e 0xb645b88014828b 0x51423d82ff0d92))) (q (q (w 0xcdc03d86d90486 0x2b4a0a2c13b12b2 0xdd403b42e380b6 0x280c34f879f1066) (w 0x2204392851d0c32 0x3bac436886f14fe 0xb3437289cb02b2 0x1ff450a898f0e0e)) (q (w 0x28841b08019028a 0xb8c47c86c506ca 0x1b6423d82d9002a 0x1ec09d8959066e) (w 0x2c146748ba682b3 0x221c47c8eeb10de 0xbfc10f89cb1c3a 0x28543728acd02b2))))) (q (q (q (q (w 0xd8400c81450ffa 0x1ec1b28a210db2 0x56609d8959066e 0x9741f087cf03f5) (w 0x280c1ee861b0aca 0x2204392851d034e 0x272c1058eeb10de 0x40c3fe87070dca)) (q (w 0xbe417a8e9b01e2 0x3f447c874b1446 0x640a28a1502b2 0x1ec1b28a2106c2) (w 0x263c09d8959066e 0xbf445b8a148277 0x1e1451d886f1dd6 0x1b2c16a8a4d12b2))) (q (q (w 0x263c05a891b0d8a 0x51601088f900f6 0x28540acc2b907f5 0x28ec4378eeb05fa) (w 0x23e405a891b0f0a 0x263c19889cb0042 0xdbc1b38a230dbe 0x4ec4ba89cb028a)) (q (w 0x5160a289ca8277 0x9e20d3c41b05c9 0x2b143a68a230fda 0xcf436286bf02d2) (w 0x7ee09d807b117e 0x2240b28aa3093d 0x1b2c35b8445074a 0x1b1435f8a3f0e8a)))) (q (q (q (w 0x129c044c74d1446 0x82e09d833d00f6 0x353c2c4800d0c01 0x7a426084bf1602) (w 0x82c501866309e2 0x143a78a2103f6 0x4ec36586bf0d6e 0x69c03d88bf07b6)) (q (w 0x288a0fdc13b028a 0xcf40ae874d0d12 0x85c1098af300ba 0x227a0aec13b03f6) (w 0x13c42608d4f001a 0x2bcc02e815d0112 0x3c00382170426 0x1afc35b807b03f6))) (q (q (w 0x22619e813b0d96 0x21b453f8f170749 0x28846668a531742 0xb5c10989590e9e) (w 0x16c0ad80151a9e 0x1adc03d815302ae 0x272c0a289750d96 0x2ec088833d0276)) (q (w 0x85c0d340158112 0xcf409d814504e2 0x5600a80890176 0x540a28e731a0d) (w 0x381a00ac0890176 0x15844038ed70102 0x285430088331bea 0x21bc5018eeb05fa)))))))) (q (q (q (q (w 0x1d3451d85831446 0x1b1403d878501a6 0x23e43a78a2103be 0x139c0a28975002a) (w 0x263c526813b1396 0x288413480b51236 0x4ea00ac13b0e9e 0x122c78140898836)) (q (w 0x18044e489390912 0x647798a150922 0x1b4400a870f06d2 0x263c274821f00f6) (w 0x387205dc08912b2 0x38720a2c0150922 0x7425e85611bea 0x4ec0a2846908d6))) (q (q (w 0x76387807b07c2 0x51609d8ba11395 0x2adc53480c30175 0x288400e814510f2) (w 0x256409d874f1502 0xe4c580401d8112 0xf6450184691852 0xf2c27386131c62)) (q (w 0x1d543f587791396 0x87c1108a150ec2 0x3bcc06180cb01ba 0x2adc3fb8a6909d2) (w 0x26c4467887910ee 0x11dc4c780b51236 0x2244ac80150276 0xda400c807b0da2)))) (q (q (q (w 0x2a04509814511f2 0x4ec536801d0276 0x28ec43781be8177 0x246c00e80bb0f0a) (w 0x25640d2898f016a 0xa344b9401d8112 0xe2c37b83970682 0x1d345108a230da2)) (q (w 0x744ba83310e9e 0x2d403d813b002a 0x183200ec355002b 0x46404887c314fe) (w 0x233c4ba8a691d42 0x246c0698015067e 0x280c1c884d9016a 0xd3c1c288eb12b2))) (w 0x1d3c5de874b0e36 0x263400e8a21002a 0x543a58a23070a 0x2b)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14942159955973048942596),(1,999917878492004448),(4,128657491853445),(5,84631596599057980152029204),(6,1630311),(8,128657491853459),(9,128657491853475),(10,1966205),(12,1409068),(14,2072816),(16,1499289),(17,257522057164194992526507319301),(21,64684246675878354619572357),(22,121504424173621),(28,1144045712696524903),(29,35666780062882016161636359),(32,267918644873482092288531064701640340582887857500323844),(33,15369789542),(34,3984960646211910934573),(35,4612154439521435623449),(36,15772442726),(38,100617461874790),(42,427415755685924351888863206407067406483460),(43,1188989885118226436),(47,83572548509828),(48,1144040209702166630),(59,104465954095200),(60,465542836058688493325156816799059006644249),(62,13134536697924534247429),(63,77072821421571695779962905),(66,1085496718182187110),(67,13909394535609304498226),(69,11678236816),(72,20937125941655522748955155648575905798),(75,933438224939442465862746030097),(78,73752592523259294830985313),(79,14228562004),(85,34714165522853760187993618421665220377762028781574),(87,2393542236974530723470984396062739),(89,609133602644441523650286543000),(91,101166680842373),(92,1098978926540390548),(95,1697903792454279197),(99,139098422247448),(100,124824727087445609443172371),(103,104465953923197),(104,17047134334),(108,102762089264516543759458309),(113,139100503080984),(114,1703885825068828578298268649308164),(118,61964717110179436422267025),(122,2535603288959094407162216759664665),(127,427414925790639929054189556803002207272983),(132,954862087519273109),(133,140203907735654),(135,9003074083391570346188),(141,4605245458076990846494016517830145034728554500),(142,2531777676972659701928832710046582346218326269880474984501),(143,10256777031044749778962),(144,10256777044239291965458),(145,66195256380948201331654803),(146,487301465005980005183746575038735158657028),(147,9076770979995400216723),(148,160630393045894718059925197096458960125956),(149,65289927187899670227787924),(151,5071147160726861759024745025863776),(155,819742003801809042),(156,963857191877664914),(158,963870386419859607),(159,963870386419851410),(168,8377224483197273067725780792336439),(170,16980598910),(172,125906430910566),(177,37782916828106975730901028),(179,427412432615927460145371988204940930629636),(183,1182079708640664092088310837836760895400869894),(188,8449581680388824539284),(191,10404346509174138716187),(197,986391133604241540),(200,1108016365385072742),(203,564565947767534332577680924820),(210,974901),(212,7969822186296669511776),(213,65289668933481538312609888),(215,93701159719883004310904885),(217,12544195846072802246685),(218,9076798002144061104275),(219,10330573032681254363144),(220,544759813907250543135219187808),(222,3501389877225516240667385718849260093448437764),(224,6288235307460345269194200354848786),(226,1022575348487643492341189591065),(227,4624919285400123750185995680809056),(233,69288220313027234383694908344546598918),(241,12550856806),(243,88521357631584),(244,972895727683575956),(245,95668317397088),(246,10805829728),(248,88521223381088),(250,88521223315552),(251,10805813344),(254,10805780576),(255,10805715040),(256,1108016365384810598),(259,8892285521561193054304),(260,32702415023542671729334193538237551685551069347856),(262,4949494795786518098501908158382227),(263,130869835760325128897200163),(264,12349366408),(266,108203214755541699262930991),(268,104465953923168),(269,1139536064748912853),(270,14499631789826468495405),(279,1148550411969568871),(280,8006571527915635900440),(282,12148039782),(286,103367511472574634396368969),(287,15369281580),(291,9003096601389707198637),(298,1324087980348203042),(299,1148550408882143328),(300,968375087236792464),(302,11208515686),(304,11745419366),(305,12282290278),(306,96218475946086),(307,819750800901554279),(309,1414164371814563866),(315,7969822193443696459909),(321,1039906509222196338817910562861),(324,130855172620390),(325,1148553159607959696),(327,131403183644834),(343,9076798001594171441248),(345,8376927351290867061626189736648754),(346,100067035111527),(348,16577388646),(353,139100300984372),(357,169328347652115),(359,9003096606337710964941),(365,132506990026848),(366,35667148997762394196836372),(368,120409074065540),(374,16980599013),(377,98964368474164),(379,1099004216314462310),(382,1693418337990156313),(385,11363649242107526488089),(386,108202661276641798750887959),(388,767598995907911901809861771286),(392,126035128777207018860814356),(393,51511966310088591108962114346198425650),(394,2150123604822501389363800002658310),(395,126035128867280662823149588),(396,311992929976338370547667189790),(398,132506990764134),(399,855785096552431766),(401,8117553799512282366048),(403,11364221272378262659097),(406,117112149827765),(407,125906229338259),(410,108314244726917),(419,609140252474319156062939545763),(421,105014904578210),(424,1531948),(429,11364333845879493976092),(430,2072620),(431,3837305605739063255065),(438,2211032737889233837254991509766148),(440,9408979020798948540440),(444,14610105065593773359110),(446,37782658501616953979150361),(456,140200283398240),(459,1148519072331612335),(460,139103522553914),(464,16577650790),(467,89070240825411),(468,1603340847951945795),(470,11364149214791137140772),(471,604180331256179953477579325604),(472,108312768168068),(473,109412279795844),(474,116009349562500),(475,124805442584708),(488,116561924366468),(489,125358017388676),(490,1026942225304035460),(493,84122707067025),(494,1753287),(496,17114783846),(497,2535603289261842384427231020949533),(498,15235047526),(501,132504909652012),(504,9335178535360469311693),(505,9335137999113988505652),(507,6641512495602214141981),(509,1108011414764052582),(510,93095110232458807612948508),(511,8892321554207039815776),(513,1139543212581232742),(514,1085493415083032672),(516,1103514410461298790),(519,11437733491713040113714),(520,76169337236240345477775456),(521,120407396073604),(522,129203489095812),(524,132507192090726),(528,102763306844202650837819412),(529,126941195970631135958433804),(532,8191345278853301084256),(534,98966247776308),(535,3166831053069703132748883200831401373210902534),(539,1414200105942573098),(540,7822239228150562594837),(541,2656538328690782707716),(542,51509674140276182596399989975869947908),(543,31133492715769044853112836),(544,31133234452349765158346772),(545,116012168552597),(547,139104060399829),(552,132505178579040),(553,125356406022196),(554,132505178087520),(555,114912656490593),(556,1139531116543770772),(561,12751937632),(563,15052948535398095282194),(570,124826092412243085021896759),(573,134152566628500),(574,35667149024785641564061718),(577,31133566489239492302782484),(579,139104396075110),(587,8634071641868808749084),(590,990910679573102740),(594,10330559516384881221640),(596,95207594317150802842206270),(597,101167352021094),(601,12483272762),(602,14967054535),(604,6789221569926016335975),(606,140203773485158),(609,140203504681062),(615,4612127416274806808596),(617,84628386433217747979804692),(623,12544222866021097381913),(628,169328750534692),(631,119311441764448),(633,119311441272928),(634,119311307055200),(636,119311374155873),(637,125909316288644),(639,103367511427536988922372166),(641,1148555360107741286),(642,7711657858301860569185),(643,125906229338245),(645,1022641234502095135462077472788),(650,3800443657084029280276),(651,1144052309028421790),(655,4353895527688316682276),(658,8892402601406602469473),(660,119989614136321549866778630),(661,139652339499127),(667,292185284737256998297302933524),(668,262472305979671137239836409884),(669,121510733455456),(670,139103053766752),(671,121510732996704),(673,138550545735732),(674,121510330736736),(675,139103053717600),(676,121510330343520),(677,139103053652064),(678,121509793472608),(679,115761399488597737513746533),(681,118757524668561),(682,124826203092707527279206455),(683,1950091077801451545),(684,8154442781860312612961),(685,12751970457),(686,9298154428527721807969),(692,128657491853511),(693,1053962173263855674),(695,8634071608333704101916),(696,12913288357932669026334),(697,12913288357382577635358),(698,122610245099616),(699,140202699612256),(700,122610244640864),(701,140202699579488),(702,122609976205408),(703,140202699120736),(705,26599578012717786016718868),(706,37782178872765186451062813),(707,2109620692289971016173861495947309),(709,1144036915530088606),(710,114359478132876),(711,1764780103158059061400207181905926),(713,122610379333728),(714,122610379268192),(715,122610378874976),(716,122610110832736),(717,122610110439520),(718,122609573568608),(719,121510599204960),(720,995414827412684896),(721,9408947495607194624096),(722,119311038685280),(723,132506923090022),(724,999920078052130912),(725,999920077515260000),(726,463926292795432998),(727,990910679237263456),(730,17046683700),(731,7221379650771432484256134839115782),(733,4353900024138903756820),(734,8412683688641576509536),(735,140203772993638),(738,132507191599206),(739,131404995551334),(742,76170960707363512788156512),(749,1612349146651205702),(751,9372031461967740592224),(756,107598235323379625314517013),(758,1783450743219552262),(759,129757741613220),(760,104465953857632),(761,1031442519617773607),(766,7261830582517546880698291272990754),(767,130857253134438),(768,1148557008972849254),(769,1099008066819743846),(770,15237542090670196015154),(771,70730314867715269238456372),(773,1396149973036736534),(774,1396146124611698710),(780,9003002018100078084192),(781,9408303396187145691161),(782,626466576509379296444051128416),(783,11437247068318063779875),(784,132507057823788),(786,4949504699306832381516617614098521),(790,75566940623001156840759443),(792,15237560108916392214578),(793,76775792642134190792695972),(794,14227767348),(797,9335178533710396563552),(800,1482796),(803,15053106174029839482925),(804,7969822190145161552008),(809,7895909108656132816919),(812,1148536116774879328),(816,604180029024783584518598705284),(818,1031441426414936228),(819,3490021404),(824,1648378493627318318),(825,1648386740300103726),(826,134706349072486),(829,1286188),(832,140203907711078),(833,463922444504809545),(835,1139543212245418086),(840,1765436344710070278),(854,12581228962302216781874),(860,1805968741356404742),(878,1841997538375368710),(885,1396185707433091110),(889,1148557009375182950),(892,1099008066819752038),(893,1108018015256232038),(906,1837526928123854914),(910,1130529414847176891),(921,562203297226368351743966718439428549238806),(931,140203706269886),(932,936836693692129420),(938,14499438098204019703812),(942,129659803073003585993244677),(944,15089733908562725355524),(945,3791507817615253964057754444230164371015368720),(946,1648386740300103743),(947,102816551452700),(948,128450877253388956818538501),(949,13208332683068834390054),(950,262470491963644309505084358662),(952,124825391170226766032961571),(953,3547417),(954,9408965510004764516424),(957,3219725),(959,262473817026188621641226010630),(960,128451984121095870547787811),(961,6287802012729674287392267459231748),(962,1387141124380139545),(963,262470491963644302907209203716),(964,128452353245149422426816524),(965,96218274537574),(966,1144019321196298385),(967,3186967),(969,103367511432038939214929939),(971,3350807),(972,4353823461293957480455),(974,3514649),(975,11437373172956055093273),(976,3219739),(978,1032474637598514425730978979908),(979,3514653),(980,3547421),(981,75566866754951270469378150),(983,130568490019389275818967082),(984,1022575348745992497062811754541),(985,15385134061506068627506),(989,3252519),(992,3547437),(994,12282355864),(995,427415755685924351889047673847804501999620),(998,13909259411126936313876),(1001,85837127659278206108901395),(1002,31435871731112846156939289),(1004,9371999953267587006560),(1005,3383611),(1006,3416379),(1008,4353918045686252249124),(1009,12751937681),(1010,1139532766214004890),(1011,8892362092102117138596),(1012,206715098947657),(1016,1085481870210941024),(1019,3514697),(1020,8449410519962276364451),(1021,67103500519891230627397728),(1023,14227808281),(1025,15532708014095745040434),(1026,124824837894019089818902553),(1027,1148555358362779792),(1030,3449173),(1034,52174774864004437486456014873999548422),(1035,73753367381104129715380429),(1036,19949268479188367631859716),(1037,3514711),(1039,4353927053985891147849),(1040,1107989974287311011),(1044,89070240825416),(1046,3514721),(1047,1144003375592931454),(1048,1026909785281298532),(1049,140204511191142),(1051,31435797948646748888268820),(1052,3449189),(1053,767592042149109561914800136245),(1056,3383655),(1058,9335106465120100548692),(1060,6287906010875685696251216376569860),(1062,963859390498111574),(1063,1053962173263806516),(1064,1053962173263822902),(1065,812120101569158107083519369286),(1068,132506520682669),(1071,9334782168009349824601),(1072,2474709017822220544144454808125460),(1073,1134996176338190460),(1074,334868425006089547084445215388860987023380),(1077,9076829499850306502758),(1080,42207877493927386863481213422842724448),(1081,1053962173800874068),(1085,1139543212849602768),(1086,101166814920806),(1087,8215217717723365528774725096161300),(1088,3416445),(1089,4320608862524291282464005604655240),(1093,3383679),(1099,1108011415703437414),(1101,983017480915911197966488092676),(1107,132505111470221),(1108,102266996998196),(1109,837725059920863261),(1110,619044377030187124733630783666),(1111,999917878962176150),(1114,1085497268340244624),(1115,9224403478281526370406),(1116,10201342041),(1118,8892321554207240667232),(1120,1099008066820014182),(1121,9408965512754617835616),(1122,1099010815598895206),(1124,7969952806079697199254),(1125,42041784826827198400054165761296638100),(1128,1108016365586137190),(1130,1139543212245549158),(1132,9408965510004562772064),(1139,14362542169),(1141,1148555358362910816),(1156,139646433173529),(1158,9408924975409095385184),(1159,1053962173263609884),(1162,1148550411902967904),(1172,139648178307161),(1174,999920078052008032),(1178,1148550410157940832),(1187,100065759404086),(1190,1324114368627302439),(1193,8892398116500686610516),(1195,125907370434662),(1201,8191345281055680061594),(1203,999919527759421536),(1207,37783285781004497699143739),(1209,855785096552530022),(1214,8892308039558457909344),(1217,846786653429897554816791928851),(1220,73752887702700670920073420),(1227,2548021),(1228,828757999954935961),(1229,279253417023684628),(1230,3991994021096221501340137090413143547923447812),(1232,8892330561403274535008),(1233,8449626715835140964484),(1235,138552692973652),(1236,100063880069148),(1238,1108018015256494182),(1241,4612149944718035689517),(1243,6288081817707545731848874188267570),(1245,1071982619825324134),(1246,999913477223743581),(1247,2793781),(1250,9408870903073756938343),(1252,9335178535359663939686),(1256,1387164214258737197),(1257,1135035763589218428),(1258,9335137999113988767828),(1259,75566940623001156505100451),(1260,139104396026076),(1261,103367511405016791560798230),(1262,11678261344),(1263,1139541013557887076),(1265,76775423626176376758845536),(1268,11437512782895235981337),(1269,1148536116775272544),(1270,1144042962843959422),(1274,104465954168934),(1278,2150123604822501335320604474130436),(1284,1139548160517644384),(1285,138552693219412),(1286,5152358512553679104160430945935433),(1287,9408965512754818695312),(1288,9371675658906017898622),(1293,140203907596463),(1294,124258102992998),(1295,84628386437720248095547414),(1301,9002839869818506862740),(1303,102762421323925919248326729),(1304,9224480056517621768355),(1305,1693418338057363481),(1307,12819292304),(1308,16912228424),(1309,3416373),(1310,3088693),(1311,17114325136),(1312,841834894010688850359902347284),(1313,1697925787183579228),(1314,2150158272886884602024854072377348),(1315,114910106517649),(1317,3449141),(1319,25234210844),(1320,13873095527012087144473),(1322,228706338275416),(1323,9003002018100078477408),(1324,212523987742993233192314330481493000021097504961511428),(1325,1108018015256371302),(1326,1711436585126035547),(1327,3416405),(1328,140203907703013),(1329,11437841596249796960306),(1331,117112149655684),(1332,169328482099220),(1333,4612077878327770497053),(1334,16913399905),(1335,604181237950603217836517531698),(1336,3481957),(1337,257522057164172478927826354196),(1338,14647012050793696116740),(1340,108205613116006305171832933),(1341,1085497264917741713),(1342,11437841578103627202582),(1343,3383607),(1345,292185284589678529463749853209),(1346,69219378967641615043338372),(1347,125906363785364),(1348,169328750534676),(1349,3514709),(1350,12819325072),(1351,140204712902839),(1352,101166211080337),(1353,69218973125745250625945748),(1354,169882466189400),(1355,9003042556540749947013),(1356,108314177724548),(1357,1396185707433091094),(1358,1387164214124494893),(1359,9003002018649833939091),(1360,76168304069934186304077908),(1362,12751986841),(1364,117659959255191),(1366,240188176125331214833752940564),(1371,3547445),(1372,9003042556543971393668),(1374,75566055071195379099230367),(1375,3449143),(1376,100065961246871),(1378,11678261401),(1379,3449209),(1381,9076770979996407218326),(1382,959382731456159892),(1383,819724956002148411),(1384,1711436585126092892),(1388,73752924434039986877177989),(1389,134702322122836),(1390,12544222866020157857812),(1391,1026909235994984544),(1392,73752592536779443454517410),(1393,7859114700806403817619),(1394,73752592536779443454361757),(1396,1603338098971279396),(1397,13134568225872584286281),(1399,468424944620576788),(1402,187474652233816),(1404,9408695262688423878781),(1406,12544177830023884120084),(1407,1531271707766587412),(1409,8412544058910582046852),(1410,3416421),(1411,1603340847884836900),(1412,828762948495523990),(1413,9408924967162623950944),(1414,15385147566806989709348),(1415,12282355862),(1416,255046176864330879080394727460),(1418,1396149973036736550),(1420,1387138925356941332),(1422,96218274619528),(1425,1085497817693896837),(1427,1148557009576886492),(1433,9003002018100078354585),(1434,1535756613347213332),(1435,125906430828680),(1436,12544222867120810532893),(1437,169328482099236),(1438,1107988325019869207),(1439,12544339963460102823956),(1441,65289853518022464668844180),(1442,11437553330685313736729),(1443,1148519072331407456),(1446,968378385771700371),(1447,94905362862214706264162330),(1448,105015709917320),(1449,140200014774425),(1455,454910296507981849),(1457,103367511432038939215175702),(1458,860289793879400594),(1461,32644723768254779986575385),(1463,12751995033),(1464,125909249728645),(1466,138548934877212),(1467,3837251559244798656537),(1475,238047958835220),(1476,207261633257492),(1477,138548935122972),(1478,9003002020299101339717),(1481,9076793500193768792262),(1482,3383639),(1485,468422743315333156),(1488,1693410641006108727),(1491,126035128867289459990429732),(1494,139654889193569),(1497,206715098931273),(1500,139646433304677),(1501,102761941677051505598177305),(1503,102762421323925919114010644),(1505,106393699810843989130215456),(1507,206715166064695),(1508,102762421346442267177754644),(1509,9261121310098747441318),(1514,226507315019864),(1515,170981977817176),(1516,64987511238522682488291475),(1520,125908376854661),(1521,1053967671761666148),(1522,12349341759),(1523,3837377679276154200109),(1524,1112510068736827588),(1526,26598323611591230288461832),(1530,27808540860944495759736852),(1531,10805747849),(1535,9297974253752878801020),(1536,84628054391824420939399176),(1538,1099010816002007204),(1539,7969822190145161576593),(1542,12752183456),(1545,15385071002865149583433),(1546,9297974263098257735804),(1547,1139540463466594500),(1550,1387155418031472665),(1552,9076653869361651925167),(1553,132507124867277),(1554,135805525598381),(1555,11437661434118532382758),(1560,9298154428528259072029),(1563,116558433886297),(1566,12349145127),(1569,1071986469458567338),(1570,1139540462795399294),(1573,75566645439072129009475747),(1576,15384998937023700443156),(1577,35667149015778442174963732),(1578,85837312243812533516058644),(1580,94905178111042243969392659),(1581,1860053724232704050),(1582,10883876259756947587076),(1586,139104127500388),(1587,75566940623005555088785586),(1588,100067638698036),(1589,1387155418434150425),(1590,1139541008322428956),(1591,999917328065290387),(1592,1540282755446382614),(1593,1139548160853319900),(1594,11585104751532957949978),(1595,84628054328761381772492817),(1597,881516070650823149021578207252),(1605,94905178124557991190732831),(1606,126035018231859363464044579),(1609,3579060210200035606557),(1610,75566940623001157109194899),(1611,8892398122548403322938),(1616,1085497816955330684),(1620,963870387829194903),(1624,73752887702700670785831116),(1625,1099004218327990453),(1626,1135009372893569078),(1628,3837337146331765317661),(1634,2190757759251544686370865824809028),(1635,3136225745947647483926),(1636,2793783),(1640,1022571721747150195846537592854),(1642,9003002018649968648388),(1647,27808540860944496162414612),(1650,65289853454972069885542553),(1651,9003002018649834405909),(1653,1144036915731415198),(1654,1004420376862843026),(1656,1031449121452834983),(1659,982944339723124794798035222532),(1660,102266795630643),(1662,9076798001593163866135),(1670,35667296643782474791059492),(1672,16912957498),(1673,40545916536407217510339082344980717604),(1674,5071211541165355067697820354396340),(1678,468422743449575460),(1680,3837377677628094578708),(1683,954846687443263509),(1685,12544348967910376710169),(1686,7969822190145161576581),(1697,125906430664837),(1701,12349390981),(1702,1053962173263577112),(1709,7896030720696392024215),(1715,116561924366485),(1717,812120101421584147895967424520),(1718,1391646373409366054),(1720,102762421346442267177754649),(1722,999917878962077875),(1723,1085497817693896828),(1725,102762421305909871135760404),(1727,135805525598372),(1728,13134568225872584187940),(1730,1112518866104737967),(1731,107598235323386771469148165),(1733,534854781291855223645763944593),(1734,9002839869819446263941),(1736,9335137999113988522038),(1738,138550679707702),(1739,37782658519623655907237908),(1740,2535603290470878943056946906439753),(1741,2535603289261842402443279603408941),(1743,1107989974220185766),(1746,138550679953462),(1749,16175186125),(1751,1148553161084395695),(1753,9335106465120168362038),(1754,11437373172956055117849),(1757,15369412774),(1758,9076798001594171441305),(1759,1825629815405912092242252031639556),(1762,123615100264523036400721926),(1764,1053963823134769180),(1765,9298212976966775767068),(1768,114911314493585),(1770,9003002018649834406021),(1772,13208332681419566948390),(1775,1144036915261628574),(1777,125906430894216),(1781,128657491853384),(1782,75566940623002805772632227),(1785,73752887684684622807072905),(1789,1053968221517553861),(1793,1053962173935091798),(1797,40878142403238244656586332739084689557),(1801,9372085528807870210174),(1803,3726571098101277630489),(1805,812120101274010199155186147398),(1806,16107995241),(1813,138546786959388),(1814,138548666441752),(1815,702618172557680668),(1816,6653284013773808845578436851466244),(1817,9335106465120168116248),(1823,103367511405016790553763859),(1824,1765480330611736622),(1829,1053962173800874181),(1831,1387164214124453908),(1832,73752887684684622807212180),(1833,13134545706773861965860),(1835,15302434957),(1836,1135006622973837436),(1837,1387155418165714973),(1839,414379549934395411),(1842,9002839869818506780819),(1843,15200603562677809987652),(1851,132506520780973),(1852,14228693133),(1853,1531274456680013844),(1855,12618036868861838139465),(1857,102762421305909871135793181),(1858,15301681255),(1861,604183655912936430035876872329),(1863,1387155418165714969),(1864,169330495365139),(1867,30528587061584316315639837),(1872,3210012722242485723161),(1878,84628054238689389359341587),(1880,1387155418031431685),(1882,14362026069),(1884,11585127269531094720547),(1890,3984965149813752897572),(1897,1387138925356883993),(1900,132506520781005),(1901,959382731590189211),(1904,959367338091774085),(1906,1693418338057379913),(1907,1135037413527871660),(1909,1693418337855938585),(1910,1693418338057461785),(1912,84628386433234242399084569),(1913,1387164214527172653),(1916,67103463518288104781955219),(1919,75566645439072129009574063),(1920,631424986976139925256530575535),(1922,73753109063630655013429452),(1924,14362771575),(1925,1387210952025743396),(1926,7969952822024226644115),(1930,15237582615918338859061),(1932,99136972084698533870510148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444493 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5600a801d1441 0x6200ec6f51185 0xa9400c407b8476 0x2d611980188113) (w 0x6205dc65d0031 0x193c00c413b8cbe 0x54e14a8372828b 0x620abc2950495)) (q (w 0xaa400c406d80da 0x57614a829082b7 0x1ca038c29500e1 0xa543354073852a) (w 0x6fe1518018834f 0x1d20fdc2a70031 0xa545814075852a 0x84e59b80188417))) (q (q (w 0xa3a10bc3570031 0x91c00c4233852a 0x91e65080188477 0x62125c8c50031) (w 0x216400c42698cca 0xa3e73b8018851b 0xd2a148c2951dcd 0x254c00c42a3852a)) (q (w 0x3b60768018854b 0x6aa0e3c295038d 0xa5420841ab852a 0x2de05b8018852b) (w 0x2a0a00ccc250031 0xcc1ea42a78dca 0x8445242a98932 0xa4c0ad42e3912a)))) (q (q (q (w 0x12e413c4293800e 0xbd6010896c85cb 0x163a185c1850361 0xebc2f5430f81b6) (w 0xd2e36e86468683 0x14d424289bf1d1d 0x1d9c67c435781b6 0x393c1a84361858a)) (q (w 0x296a1b3ca19064e 0xd4c48f43698572 0x264c1aa8a2486df 0xd9a1b9ce1706fa) (w 0x19ec48f436781a6 0x21e455b837306ce 0x24240d285cb1dd6 0xbf41254367939e))) (q (q (w 0xe4e0d28a3b10de 0xe4c54483511325 0x273c33d891f01a6 0xe4e1b38a190daa) (w 0x9ea1d5c0d306dd 0xebe0a7804b0662 0x1e7443b82fd03c5 0xbc44bc821f075e)) (q (w 0xebe48481a514d2 0x25e40dc8583140d 0x1f1403b41b98282 0xdfe1bf83c78662) (w 0x1f644f683ab0372 0x24240a086570c96 0xd320dcc3671432 0x1c746fd818b05c2))))) (q (q (q (q (w 0x230420c8b710466 0x2a3417e80430c06 0x1a5c51d845510de 0x273c0d2868f075e) (w 0xe4c1b38a190daa 0x22d20c5c3ab0372 0x37ec2d5864b08aa 0x17c58e41b98b16)) (q (w 0x20bc22a82370116 0x6e428c818512ce 0x2f840fb8edb0946 0x8ce36a85490c32) (w 0x20bc2e182370fcd 0x2f8411981830302 0xd362288ed88467 0x53425883e90dfd))) (q (q (w 0x29fc3ce881b10da 0x93408c860d0fae 0x178c45b827512f2 0x145c32584a30072) (w 0x1a5c34a85631bbe 0x20422a809b0b56 0x8cc0d880710106 0x7dc5f08619140e)) (q (w 0x30c069891f0a92 0xd3436a81a50282 0x255c4bc409b939e 0x8ce50383dd0b06) (w 0x22c4f682610df5 0x22bc22a857d0aea 0x13bc23483a110e2 0xbf408884050466)))) (q (q (q (w 0x28ec3ce886f0292 0xd3404d82eb0f96 0xe4c0c58993058e 0x6944e783671432) (w 0x984468409b9212 0x1ac428d418b8b8a 0x21ac4f6810f030a 0x26ec13a86fb0d16)) (q (w 0x75a1b3c3a10086 0x2c544f683750306 0x98c34789790c96 0x13141b3824d0b8e) (w 0xe841a6857d0b56 0x2144f185aa8727 0x62c1c9808b08aa 0x116c28e8535123e))) (q (q (w 0x2eec2428a250742 0xfb446a84050466 0x12c1a689cf1766 0x1f0c53f82c717da) (w 0x28ec43786ff1516 0x1e740a48111034a 0x27ec06d8c6b0f96 0xdba119c9090136)) (q (w 0x23542428a250a6a 0x129437f8bb307da 0x28ec3ce8a8b10de 0x36c48481a50f96) (w 0x8cc4c9809b13f6 0x264c4e783af139e 0x26c4fd80db0466 0xdbe5af89ce8467)))))) (q (q (q (q (q (w 0x26c4fd82331432 0x8ce0d28a508137 0x384c24382fd139d 0x21bc1198a1918e6) (w 0x8ce0aa81a51476 0xeae3c283551325 0x1e3c0bf861f0241 0x1de43bb87a10eaa)) (q (w 0x68c04780570876 0x3ab40dd83ed0036 0x2b7437f852d1672 0x287c2528c5509be) (w 0x1e9c545886f13f6 0x28ec1198a7f0f3a 0x235c1d587c30f96 0x26c48481a51372))) (q (q (w 0x2eb41b5891f01a6 0x257200dc5b50136 0xd9450c89cf06e6 0x1b441ae863b0c4a) (w 0x5540ec81410a8e 0x6c1b5891f03be 0x3441b7895c811f 0x110204dc08f13f6)) (q (w 0x31cc4e788d50a3a 0x3444ae809b1432 0x23c4fd84e501aa 0x23e1b5891f02aa) (w 0xbc404dc21f1809 0x48648f80d30daa 0x28ec43782fd0639 0x1f644e7864b0242)))) (q (q (q (w 0x289401689fb0a92 0x4862da81a5011e 0xe840bfc18b0115 0x60c4b387fb08aa) (w 0xcc01781b10a32 0x7640a08ab905ee 0x11dc02181210036 0xbe32b864b13da)) (q (w 0x16bc2d5857509ed 0xe841c9817e8067 0x2c44c9858f140e 0x17fc0d8897906a6) (w 0x1154345805f00e2 0x20bc23981850066 0x1f0c53f8237048a 0x27b4017821f05e2))) (q (q (w 0x235c0a086570c96 0x36c090801b03b2 0x8ec48f80d112ba 0x43a017c4770086) (w 0x11dc021802f069a 0x25e41bf8992805f 0x2a058ca691512 0x17c61e400b8662)) (q (w 0x20ec1ba878d162a 0xc220bfc353074a 0xe4c1b38111049a 0x6162be85ab12ba) (w 0xa42f7868b1375 0x61402f826f04da 0xd34045857d0b56 0x21401989ec830b))))) (q (q (q (q (w 0x61403c8a068467 0x25e40bf823308aa 0x1ad433a834d0016 0x21bc17e802f0d62) (w 0x28ec53f8b950f3a 0x36c05887c30f96 0x504068895d034a 0x484047801b03b2)) (q (w 0x273c48f84e508ee 0x9fc1278780805f 0x17bc3c38763043e 0xa3439286390c7e) (w 0x1a9c22f8a8b110a 0xee41e083bb0d46 0x16143e587c91496 0x25e41628e8f06ae))) (q (q (w 0x397c3cd86130016 0x3444ae8311008e 0x77406a8535139e 0x235c272802f03b6) (w 0x23c512801b1372 0x15e44b18152805f 0x1154008808b030e 0x20bc53384190b8a)) (q (w 0x344301868f0d2e 0x2dc436a824b069a 0x15e477c40478086 0x22c417811106ea) (w 0x98412e860d162a 0x1e602f8275049a 0x13bc0258c01140d 0x76422a85af014a)))) (q (q (q (w 0x27ec49481210036 0x54a052c141005e 0x3a843068091067e 0x178c52b8a070232) (w 0x192c4f680a500f2 0x92c5b88075008e 0x1e7443782fd0086 0x1f0c3e58a3b14fe)) (q (w 0x235c0c980d314d2 0x1b54090801b03b2 0xbc4fd8929139e 0x25741a686e50282) (w 0xc2a023c08f01a2 0x97413a407981de 0x6040dc40a5846e 0x1e427784a30362))) (q (q (w 0x20bc5338ae501de 0x1b5402f8071014a 0x78203ccbe1069a 0x226c3d683791916) (w 0x28ec3ee8a6901ae 0x225c126860d0fa2 0x29c0778ae30d7e 0x225a052c707058a)) (q (w 0x8dc12e87f90d7e 0x264c0ae80a5105e 0xd4c09e85190232 0x13bc25a858b140e) (w 0x11542d785ab010a 0x1e404680830102 0x7644dc88d70282 0x2f8418081210036))))))) (q (q (q (q (q (q (w 0x27ec023891f0cf6 0x2894068895d005e 0x15c42584079811e 0x13f450381b707b2) (w 0x27b441286190c16 0x226c06181470286 0x89c53482cb180a 0x2e5455b8773043e)) (q (w 0x21b443c8d1d14fe 0x19ec03c82fd0c26 0x25741a68047123e 0x6c4dc88d701a2) (w 0x24a44e786d50242 0x1b940a0802f13f6 0x28dc2ef81588037 0x6c4bc8331078e))) (q (q (w 0x155c4c9401b8282 0x19ec1a88879123e 0x273c494837d1dd6 0x6c50c81a50282) (w 0x23c51280d112ba 0x6c0478bac8037 0x2adc779835c8037 0x2404017ca4f10f2)) (q (w 0x2402023c90506ca 0x11c48b407986ca 0x18cc139404786aa 0xcf448d8c6d045e) (w 0x2adc1fe82e9043e 0x172c23b8a4f10f2 0x241402382c70d9e 0x11e1b2890106aa)))) (q (q (q (w 0x21e455b802107f9 0x2161638477149e 0x2d4c48181af08c5 0x30c0fe874b123e) (w 0xb1c54483fd0e9e 0x29fc023891d08ee 0x293c43c8ab710da 0xff41c88360811f)) (q (w 0x11dc5278879156e 0x1d2c48f838508c6 0x247404789050e9e 0x11e4392408f808e) (w 0x16cc32185d50c62 0x2c1443686e10c1e 0x245a052c86f1102 0x7f452780a5138a))) (q (q (w 0xb34023891d0e0e 0x241419c8b471206 0x29e0478901069e 0x2c61c5832b15f1) (w 0x286c32b8577121d 0x4861d280770b46 0x240402380b11239 0xe7c09040b1811e)) (q (w 0x245c37a8915138a 0xb340e280a51226 0xcdc1a789050e0e 0x293c43680b11206) (w 0x23c48080a711b6 0x29e023891d1236 0x199a058cc711225 0x247c3a7808f014e))))) (q (q (q (q (w 0x24743a58047123a 0x70c18c4047808e 0xa0462e894c811f 0x10dc75c8eb11d22) (w 0x29fc3ed8ab70dd6 0x2264527886d10f2 0x29e1bd8047120e 0x2342b188070161)) (q (w 0xc341ba83790e8a 0x21b45ca8a7f1132 0x2c60238833149e 0xa2a017c02f1209) (w 0x27240888d1507b6 0x20cc3008a750162 0x247c11080c307c2 0xff41758e911d62))) (q (q (w 0x240c55b80a705d2 0xd74527808510f2 0x11c23b89071132 0x241416381a505ce) (w 0xbc48b86cf05da 0x243a017c35500f2 0x1e628184c30e32 0x21607c805b02e5)) (q (w 0x1152053c02f1715 0x1a5403c8a3f0e9e 0x29c48f810b1b56 0x11c48d802f123a) (w 0x14e420e8e1a805f 0x23c257404789fe 0x23e16b8dec80f3 0x2414163809b05d1)))) (q (q (q (w 0xd941aa8dc91202 0x2adc390891b13b2 0x244436a8a4f10f2 0x298448f409b805e) (w 0x26c48e891b0e96 0x2c600689ea814f 0x14ec2bb890d1615 0xbc4888657121e)) (q (w 0x246c3a5891f0e9e 0x29e053809b123a 0x244c1e3861b1205 0x115405888db147e) (w 0x1a5c340822f1216 0x247c3a7802f1222 0x26c48e891b0e96 0x36bc1cb409b814e))) (q (q (w 0x1bdc1c5833100ee 0x2c47178912814f 0x1d1c336810b0bb6 0x21b4420802f1222) (w 0x2c604d8917149e 0x13642588e2f04ad 0x158c2bd89130ca6 0x2e5423188db0162)) (q (w 0x240c3728a4f10da 0xcf460340b1814e 0x196432940f989ea 0xb34186811101f2) (w 0xe3451f890513ba 0x1b940588375070a 0xbc48880a71206 0xbe527886d14fe)))))) (q (q (q (q (q (w 0x29e017835d16e9 0x3bcc480836516e9 0x293c43c8ab7014e 0x29e017809b122e) (w 0xd5448e874f005d 0x2472017c0a7120a 0x1d2c48f40a786b6 0x21e455b80a7005e)) (q (w 0x26e04d8917149e 0xbc48f83551715 0x2682017c09b120a 0xbc48d409b83fe) (w 0x29e45588a8805f 0xba058c1f7005d 0x21bc3f440f981a6 0x23f400d80148243))) (q (q (w 0x4f64bc80210037 0x273a0a1c549005d 0x2a7451d886f1742 0x3444ae813d058a) (w 0x1d3c512835d1772 0x87c6028e12828f 0xb1472d82e913f6 0xbc4ec86cf027a)) (q (w 0x566068895d06d6 0xaf458a8ac517c9 0x2a4422b415d849a 0x1a3c213815d067a) (w 0x1f4432a833d0d2e 0x544ec81591476 0x1d3c51281471432 0x51e09e80d112ba)))) (q (q (q (w 0x152c4f685c1021d 0x31cc31d86550a7a 0x5417686cf028e 0x2f9c2638a0c82b3) (w 0x5541ae89cf0c2a 0x3444ae81591432 0x119a0acc147027a 0x16cc08f84cf0f2e)) (q (w 0x1e2c0bd8177015a 0x1c1c05a839b068a 0xbc0a9882f0afa 0x3ac23488af1326) (w 0x281c54680c301ee 0x6a413b816d13f6 0x44412684e109aa 0x21bc3058b150dfe))) (q (q (w 0x1f0c51d8a7f0fb6 0x4f41628301034a 0x56451281470282 0xdd419e80d112ba) (w 0x119a0aec9cf0c2a 0x1fa41a287b302f6 0x1e2c3ee886d0b66 0x182c1cd87d114fe)) (q (w 0x1c1c08881d10ec2 0x264c0b68e5b0196 0x8b411280c3005e 0x29a433d8351043e) (w 0x235c0ae89d105d2 0xb1418081a51372 0x25740ac8a25027a 0xe941ba89cf01a2))))) (q (q (q (q (w 0x2a341cd415d867a 0x5b42a982bb03a2 0x29a410f80c304e6 0x4f4162830105d2) (w 0x5fe19e80d112ba 0x8fc11b8a1102a5 0x6a40b68273151a 0x182c58a8111049a)) (q (w 0x28640bf87c314fe 0xcf41d2837502ba 0x51c09e80d112ba 0x18545f3415d82b2) (w 0x2adc44080aa82ff 0x21b443c886f0fb6 0x5fc50c80611766 0x156c4c983750cf6))) (q (q (w 0x281c535802f06a6 0x131c27a84f313f6 0x26e446b89cf02ba 0x51c0a0813d058a) (w 0x3444ae8159144a 0xc8a030c14703fa 0x18400d40ab8a7a 0x18633d802e8037)) (q (w 0x3460178a6715c9 0xa07bc0f7005d 0x362a09ec5af19d6 0xba0a3c05d0c92) (w 0x16cc50e415983e2 0x28f4727415d8b62 0x1d541e487688303 0x47c0178791102a)))) (q (q (q (w 0x273405681bb06d6 0x1c243a583451d72 0x5c4546804b12fe 0x266c3ed81110352) (w 0x2c641ba87c30f92 0xcf44b28219058a 0x7f44ca88b10042 0x131c26e84cd09c2)) (q (w 0x55a056c2290282 0x9cc0b6810d001e 0x266c12681111a96 0x86453f8375162a) (w 0x2c643a687c303fa 0x64c11485cb05ce 0x2a2c6bd411f867a 0xbbc53987cb0d4e))) (q (q (w 0xd544bb4171877e 0x5c43528cf907c6 0x8408f89650c2a 0x3c5208fc22908ee) (w 0x117457f897f0b9e 0x13cc4e689c306aa 0x61630a874d0e96 0x6145f3817112c9)) (q (w 0x2a2c3e1811f0042 0x5c611482ef0f96 0x16da0c2c8d90035 0x5dc1a541af83a6) (w 0xd14392828102f6 0x1c1c3ef88850686 0x13141288c26836f 0x69463441b98f0e)))))))) (q (q (q (q (q (q (q (w 0x1b240138a968377 0x12dc67640278d6e 0x6a0e2c17302d2 0x64c2b741d38e96) (w 0x14f42a58e0283b7 0x1acc3578f0083c3 0x165422a8b270116 0x1a4c2bf864d0e1e)) (q (w 0x28fa0f8c64d0cee 0x19dc0f887470136 0x26c2cf86928137 0x7c43a086af164e) (w 0x26e38786770c9a 0x2c9a0f8c6cf021d 0x1d143a386af0d16 0x1b8468641f78e1e))) (q (q (w 0x283a119c60f045f 0x2c9c0fb86af0afe 0x93e22a8a3f0e1e 0x2a3c6f5807f10a1) (w 0x165429e884503c2 0x28fc37988eb049e 0x282404d845108aa 0x1fe1b886970e1e)) (q (w 0x213c3098cb903c1 0x211437988eb0eea 0x14742ca853d092e 0x114422a824f147e) (w 0x28241b2807f0d2e 0x1fe04d870f0e42 0x35429b41e18e52 0x95e1b2884e849f)))) (q (q (q (w 0x277c136c6151bd5 0x24d40fb426f8cb6 0x3b120f0c1e11616 0x5fa0fbc22909b2) (w 0x37ac6c8827789aa 0x7dc06381fd16a6 0x380c4ef83f304de 0xd940f0857b0aee)) (q (w 0x1fc31c865b0176 0x1b44782407f8136 0x37aa04dc54709ea 0x6c36f82290fc2) (w 0x277c05d863900fe 0x95c32d809b13aa 0x8a412b41e18cb6 0x277c05d8639045e))) (q (q (w 0x4c00881e110be 0x28720fbc65b0012 0x4c00883b3076e 0xfca117c65b0012) (w 0x8bc6c8836517ce 0x440f0885f03ee 0x2ec4ef80130012 0x2f9c1ae40bb8cb6)) (q (w 0x4c008885f03c3 0x13840f041f78012 0x21440fb809b10e6 0xedc3438a1d17c6) (w 0x2400883b10766 0x2eca0f0cdeb0026 0x214401780bf817e 0x26c010836b10e6))))) (q (q (q (q (w 0xdac07c8a6883ef 0x15ac3c2802e81f3 0x21e455b835506d6 0x7840fb80c705fa) (w 0x37ac03f801b0dbe 0x8a468941e1909e 0x271c36884690b66 0xbf426387ff11ce)) (q (w 0xc9c51d886f0dfe 0x1a5a0fbc6df018e 0x2ee0f080bb08a2 0x78635b86c50e55) (w 0x1f6c21b82870379 0x1bfc1bd82cd10da 0x22844a286df1282 0x2ee1b280ba845f))) (q (q (w 0xd0c1a282810629 0x9fe06a850a84af 0x7c2145c7db086d 0x7c6326840d0b82) (w 0x27ca184c6791dfd 0x27bc0f889c104ee 0x1c441b28a09129e 0x13344e142778c9a)) (q (w 0x28ec43786ff1766 0xc2e0708cf905d6 0x16cc043c0870dfd 0x133422e81f112aa) (w 0xbcc4a88709059a 0x1b7c39082770616 0xdac017835506ba 0x19343888a0906ca)))) (q (q (q (w 0x25c213bc07f0036 0x1334185c1f102e2 0x25ac4b680e119f2 0x1fc00d82771282) (w 0x19343888a0906ca 0xd741aa836b005e 0x43213bc0bb0042 0x4b4093816d1a5a)) (q (w 0x6f2093c6fd0666 0x1f243ed8a711b0e 0x11477986450f86 0xdec0f889f30b66) (w 0x26144e082c712d6 0x185c4a788bb133e 0x6cc522412d86ca 0x10dc3ef880d1006))) (q (q (w 0x2bac11182990c8a 0x138436f8e5300fa 0xefc2d982cd0e12 0x37c027875c80fb) (w 0xa6432281bd04ae 0x95a18ac3bf0e12 0x1d740b7804f0a66 0x108a027c3bf01be)) (q (w 0x6f404c82578a66 0x1c24150804f0f8e 0x10dc40a8315077e 0x95a027c2cd06f6) (w 0x8ac3e381bd089a 0x10dc40a8315009e 0x20f441c87db0f82 0xefc03e8835107e)))))) (q (q (q (q (q (w 0x7c4166837b12aa 0x251430b872105e6 0x271a027c0bf1142 0x21bc37f80ad03e2) (w 0x25240708a691476 0x13e36f8365009e 0x13841b2830b1281 0x250421c8cf912ca)) (q (w 0x34093812d009e 0x9dc279802f06ca 0x1c44504807f0036 0xdac1ae83550c9a) (w 0x2ec24381fd0176 0x1cd42a78324809f 0xdd43368563096e 0x17c434985ab0b5e))) (q (q (w 0x254412c845503fe 0x8bc357833110ca 0x147429981e10e56 0x1c242d9816f0046) (w 0x250c4a4895501aa 0xd9431a89451142 0x1ffc03f801b0dbe 0x2a54193407d9412)) (q (w 0x7c43ff807d0133 0xd7402780c7090e 0xdac01786df06aa 0x185c32687111412) (w 0x13e03f801b0176 0x271c22881f11bd5 0x184c3078c650d2e 0x9b45f1407d809e)))) (q (q (q (w 0x13c34b88d508a2 0x121c137807d090e 0x187203ec04f00fa 0x24008809b020a) (w 0x282422886c306ca 0x13c243826f0d2e 0x1f42a389d906d6 0x1f42a389d91d0a)) (q (w 0x13cc095404f809e 0x8ac1b6407d83d6 0x297c58281ae8137 0xa1c3c340ad89c2) (w 0x66414f80bb850a 0x3a0c23f80df019a 0x20f43e08a8b15fe 0xefc27085dd107e))) (q (q (w 0x4d40c6410588ba 0x49e37e84c518de 0x13c29e89d90435 0x27fc5a289708257) (w 0xdec6da412d9316 0x22ac30a89651386 0x1bfc742800b025a 0x28ec53f879d10de)) (q (w 0xc9c06987c30f96 0x1b7c1aa836b005e 0x14f44ec807f0036 0x5742ea4135809e) (w 0x10408a8096831b 0x1dac5ca86150252 0xf64775886d1082 0x5743b58d81040a))))) (q (q (q (q (w 0xf0c22c80c30016 0x2d144a0818d0772 0x29fc4208773160a 0x1854436887910de) (w 0x250c4a489511dd6 0xf7409a894512aa 0x282431c812b098e 0x6c36f80c706aa)) (q (w 0x2764389836500fe 0x2622020c04f0a7a 0x14f44ec840b09de 0x10602086d1009e) (w 0x276402084f50435 0x1c52020c04f0a7a 0x1d8474185b70c7a 0x33452f8b05191a))) (q (q (w 0x1bfc16e886f01be 0x133422e83bf0c2a 0x250c4a889490e12 0x251445089550c6a) (w 0x3ad4070811e812f 0x27bc30a8ee4823f 0x28ec437811f1382 0x47e0178229075a)) (q (w 0x1714094c2610511 0x271c4ff845d0d06 0xd5404b811f13e6 0x1fc29584fd0036) (w 0xbc045856307ba 0x15e42d7845506d6 0x1040fe80ab0b52 0x14f44ec835d06ca)))) (q (q (q (w 0x4744b840ab809e 0x8457f8bb30dfe 0x1f2c51d8a8b10de 0x337c17585330f86) (w 0x117407089ab058e 0x27cc4e389ff0732 0x1044ec84fd0036 0x2ac279852b098e)) (q (w 0x13c29e836500fe 0x27040708170823b 0x22ac1638b9b0c2a 0x6c08e822906aa) (w 0x131c020835d00fe 0xd5404b411d8156 0x276427e801b023a 0x13cc295804106ba))) (q (q (w 0x14f41b2807f0156 0x15e455e40ab809e 0xdac055802e823b 0x354069894e8157) (w 0x27bc08c896a823f 0x4d6534896a8257 0x97c0e3415d929e 0x255463d894882e3)) (q (w 0x276474287f0831b 0x14f402080ab0066 0x7dc0c64199809e 0x297c582815d06aa) (w 0x1bfc43c886f156e 0x1a5c3f886390f8a 0x47c36f835d13b2 0x1ffc1b2836b005e))))))) (q (q (q (q (q (q (w 0x277403f801b018e 0x14f402080ab0066 0x2b020c6c199009e 0x2522093c4c5024e) (w 0xc9c0ae895510a6 0x21e443b8ab70fee 0x5763ff811f0dfe 0x18543848acf0689)) (q (w 0x1c245a74199814e 0x1f6c0cc898b12e2 0x114c1938cf90f86 0x1dc194815d82ba) (w 0x19d4045811d039a 0x1044ec868f0b8e 0x6c36f80c706ca 0x11240ba802f00fe))) (q (q (w 0xf5c0f0818d08aa 0x1abc1aa8127001a 0x14f4389851b0e56 0xdac027857508de) (w 0xcc44be411d8156 0x14f4389836b025e 0x49e1aa818d009e 0xaec002805f04f1)) (q (w 0xe740e78b650736 0x18d46098948825f 0x1bfc0fb886f12aa 0x31c3ff86df1d0a) (w 0x13141eb815c8333 0x4bc1d281990742 0x2b0445785a506aa 0x115408e8639024e)))) (q (q (q (w 0x146c0ba818d0892 0xd744ec857508de 0x1c4c29e83650082 0x1b7c05580c7009e) (w 0xdac017807f0036 0x22c0cc8128823b 0x16bc3fd868b0af2 0xd744ec807f0036)) (q (w 0xbc027853d06ca 0x10405584f706d6 0x49e31c811d07ba 0x33e45f6804b10f9) (w 0x276427e80970332 0xbc08f86df06ba 0x13c29e836506d6 0x6c05580c70ffe))) (q (q (w 0x4a608e804100fe 0x7644ee83a302e2 0xd744ec8639024e 0x2ac027853d06ca) (w 0x7846104127823a 0x1c4c29e872b0d5e 0x270a097c9dd009e 0x18542e9812b15fa)) (q (w 0x21bc09681490dfe 0x28ec53f879d1516 0x25c19387c30f96 0x27741d1812f0252) (w 0xd744ec84fd03b2 0xdac017811f0dbe 0x1ffc027853d06ca 0x1fc00d80ab018e))))) (q (q (q (q (w 0x1a3a094c11d0082 0x21bc37f8e850b8a 0x22c04b83271476 0x49c09487fb0af2) (w 0xd941ae89d909fa 0xbc36f804f0a7a 0x2ac06387ff06d6 0x474020807f0036)) (q (w 0x1bfc7428288824f 0xafc15d8a3b10de 0x15e404b808b064e 0x13f4093839f0ff6) (w 0x14f41b2835d13b2 0xdac01786df009e 0x6c05580c70ffe 0x4741ee804100fe))) (q (q (w 0x11540ff813c809f 0x47427b807f0102 0xd5402780410156 0x1fe2ba8428809f) (w 0x7204bc14111cd 0x1d1a00ec717097a 0x16a451f89dd0b7e 0x15146f540ab925a)) (q (w 0x3400e80ab0a76 0x25c2bd87ff13d6 0x7627684eb098e 0x272a04bc33104b1) (w 0x10627587ff0082 0x1044e6801d03a5 0x1062be808a803b 0xba055c04f1399)))) (q (q (q (w 0x35dc510411d83b6 0x15044ec412798ca 0x1bac4cb8e5a8253 0x4be16d8a368257) (w 0xa2209ec63d0f61 0x21820aec5c50576 0x5aa0b8c3bf0996 0x14ec24f416b9552)) (q (w 0x31620bac46b09ea 0x1db453a828705a6 0x13c50b418d8bda 0xba0ccc74d0e96) (w 0x1b145e541af86d6 0x71e2bd801a837b 0x69438382c718b5 0x74e3a6804e839b))) (q (q (w 0x13c00a41db802a 0x444061899a83c3 0x7de1ac802e83e3 0x56a049c0931ad5) (w 0x1834452422f856a 0x205a01ec03d007e 0x68a01fc6d5081a 0x27f212bc0d503be)) (q (w 0x6760ce81a300ca 0x68e06e80cb0f0d 0x92a12cc5770035 0x13b400e424b8daa) (w 0x9b61ae8e2a803b 0x3b82137c2ad1299 0x188400c42778206 0x9e636c8b328033)))))) (q (q (q (q (q (w 0x1f12093c5cb024d 0x1b6457042858042 0x36627180d8850f 0x212150c6f10f25) (w 0x1b441f840858676 0x23e36b808e855b 0xc42169c46d1e19 0x1b8417e42db81c2)) (q (w 0x8f6371823c85bb 0xa0a167c043059d 0x1c2c09e42838b72 0x95e2968256827b) (w 0xaa17ecacd1685 0x13b45b5402b8042 0xc46376881e8617 0xf1a057c115015d))) (q (q (w 0x136415341158042 0xc562708a40854f 0xaca192c6d11195 0x1b5c1a042b38dda) (w 0x93e272824e8653 0xc4a0b3c40102cd 0x18441044313873a 0xcce38d801a8413)) (q (w 0x6a19dc6f70035 0x1c5c00d43418dea 0xd5e38c801a8697 0x6a1acc3e10035) (w 0x1cfc00d435b8e72 0xdae39e801a86cf 0x6a085c10b0035 0x19fc00d436d8cee)))) (q (q (q (w 0xdc61c5801a86df 0x6a1b9c3850035 0xe3400d437d8b02 0xe161c7801a86ff) (w 0x6a1c5c3950035 0x1d1c00d438d8afe 0xe463a1801a871f 0x6a1c9c7450035)) (q (w 0x1cb42c5401b8e82 0xe63968038872b 0xba1cbc72d0735 0x1ac01741838306) (w 0x3be077802e80d7 0xba073c0e7005d 0xd4c017436386c6 0x7be0f7802e86a7))) (q (q (w 0xba0f9c1f3005d 0x40401741ad835a 0x3ce079802e8203 0xba0f2c1e5005d) (w 0x153401743998a7e 0x7d60fa802e8737 0xba0f3c1e7005d 0x64c084402f8362)) (q (w 0x63e0c9818e8213 0x1ca037c19300dd 0x64c03a40738326 0x4360c9810c80eb) (w 0x54a083c193020d 0x64c2ae41538326 0x64e0c985588363 0xc421d5c36f0115))))) (q (q (q (q (w 0xeb6336810b0b66 0x1a4a1d7caf508fd 0xe642d543c1828a 0x79c04541f583ea) (w 0x26620f3c5a9125a 0x98610f827304c2 0x30021e1c66d071d 0x50c24e43c789ae)) (q (w 0x14d465c43cb81ee 0x13bc0e388ae87ab 0xcc44fa43df88d2 0x38459a8bc887c3) (w 0x195418e43e38452 0xef43c443f18806 0xff6322852f00ce 0x48a1f2c3e513ad))) (q (q (w 0x2382091c011030e 0x25044b5897116be 0x35b4534418792ca 0x4144a844019a4e) (w 0x22844a2895508a6 0x100431a89491286 0xc40e28459030e 0x9ec002821f006a)) (q (w 0xf74144824d0416 0x28468a84fd06fa 0x1a5431c864d0e4e 0xdd400d868f1b56) (w 0x22c1f8837106e6 0x6bc1ae838506fe 0xe441cf839d06ca 0x74c1ac81550216)))) (q (q (q (w 0x4162b48190806b 0xd6436083570696 0x82e3a58a16838b 0x39ea1f8c74b13a5) (w 0x281406a8b451992 0x1d2c47d89771322 0xcec1b883928803 0x115401c86948807)) (q (w 0x1eaa203ca37070e 0x6a205c6d70086 0xd2c5f1440d8676 0xdbc1c7441186ae) (w 0xe9403b85970837 0x35d404b441d86e2 0x3402f80050272 0x165c12f8b0904e2))) (q (q (w 0xe9403b81ff03da 0x17a1f0c3e10b42 0x10a634a827b08aa 0x7140c283590209) (w 0x6c2ca8694820b 0x13cc09f443986b2 0x9c4018817302d2 0x65a018c00500b6)) (q (w 0x65e1b18c3101fa 0x10ee1c2837f0115 0xd8c0cb84f51861 0x33920cbc04f03fa) (w 0x3f436c8acd1ca2 0x90c0d3807a8883 0x111627d89a280f7 0x113627a80fd1525))))))))) (q (q (q (q (q (q (q (q (w 0x54c22a81fb0b19 0x7ee02783730876 0xe4172805d0875 0x11342224453857e) (w 0x1b5c13d8e6500b6 0x113603d8272888b 0x1384001850d1bd5 0x304c4e64459898e)) (q (w 0x11b603d844488cf 0x19040d38627009e 0x11ce2188627009e 0x4427d82430fcd) (w 0x19040d3853b0012 0x11e6313804f0862 0x28aa243cc3106c5 0x1b5c08384130472))) (q (q (w 0x42c1338dba820f 0x19040d3841d06de 0x8e6313804f0862 0xe420ec2bd1b75) (w 0x32541d084008913 0x1b5c24480430816 0x19040d3851d0472 0xe642878511013e)) (q (w 0x189c2398479090e 0x3c1a7804f0862 0x41c00382388803 0x11e424383990802) (w 0x10c432081a708e6 0x378a11cc627009e 0x1b5c01c82f70052 0xe6420081070492)))) (q (q (q (w 0x69c2398479090e 0x189c02784310c82 0x19040d3841d0472 0x41e313804f0862) (w 0x19820f5c1eb08b1 0x240098011076a 0x14ec27a80fd0db2 0x41e19b81068473)) (q (w 0x41c02783f10209 0x4c0048011076e 0x1bfa124c4310a76 0x26b412443f191ce) (w 0x394419b827a8803 0xf9420a81031be6 0x1b641ee84ef08d2 0x192c08384010402))) (q (q (w 0x80612486290c56 0x8d420a81031b19 0x80435f86d9066e 0x167c34a42018492) (w 0xb64078833705fa 0x10a2100c1070402 0x9ec36b82f70052 0x190403d81a7088a)) (q (w 0xcdc1b18c31082e 0x8040838431009e 0x1ffc27088e880f7 0x21bc52f83148403) (w 0x285c4e686ff01aa 0x119c50b42fd91f6 0x13c37f874b10de 0x80403d86e70c72))))) (q (q (q (q (w 0xc5603d8e8508ee 0x90c6f18ad90851 0x41c18a86d7066e 0x68414b826a862b) (w 0x2e41f080c306ea 0x2e619b821f0a3a 0x2e46d2837b18e9 0x175438483bd13fa)) (q (w 0x1f6c3d48b051322 0x21b443c886f069e 0x3bac01186170446 0x7474285b30466) (w 0x285c4e689d3048e 0x23ec46989b5024e 0x1b6437384310c72 0xc5431a853b0286))) (q (q (w 0x1d2c027807b05ce 0x105c23682908173 0x192c11c4297809e 0xd8c14b8c31032e) (w 0x190419c8431009e 0xa9a05cc0b90473 0x1a8c5214297859a 0x37ac70186830fd2)) (q (w 0x158c28681c713a6 0x41c03d80b9071e 0x10c431c851d009e 0x2dbc1fb42e78c96) (w 0xe3c2cb85930942 0x21cc3a581430daa 0x274c01683b50762 0x213c00480130022)))) (q (q (q (w 0xb9c027864b0862 0x27e4070851485cf 0xc5628e853b0732 0xf862cb841b13b9) (w 0xf960e38341055d 0x29d412a84651305 0x8ac5ca88570f76 0x81443682b10ce6)) (q (w 0x1fa41ec83110466 0xf9450284d50b5a 0x10e400685b30dc2 0x13c46989b5139a) (w 0x1e434142058c72 0x1b8c26a83d9077a 0x1e41a7894880f3 0x1a8c38387051a22))) (q (q (w 0x17541d487250452 0x2e545828881174e 0x185c31c886d10de 0x7ec1d242558b66) (w 0x8e40fdc1fd067a 0x1474742825507e2 0x129c0278431034e 0x189c10284390dc6)) (q (w 0x10c40d386170c56 0x58a12ac143009e 0x1c1c52141638452 0xd3c11c898707e2) (w 0x3a141f2816312a2 0x95421c800d0dc2 0x185c31c851d040a 0x10c40d386270c56)))))) (q (q (q (q (q (w 0xdcc1c74163809e 0x1c1c3418d110ac6 0x21bc44087250d46 0x341f289ff0fd2) (w 0x58c50b89c70872 0x14740d3862b0c4e 0x58e02784310c72 0x175403c810b0871)) (q (w 0x1a8435187030e0a 0x2c1444087250e02 0x1bfc436886f172a 0x213430a86e309aa) (w 0x446f583e5074e 0x2f8c2b480090026 0x14740b18145048e 0x1e629d84310c72))) (q (q (w 0x58e0e383410035 0x816371845d075d 0x1bfc34d869d1989 0x13841df87a510de) (w 0x273450b89f90c2a 0x18d41df8cc48473 0x95634d869d034a 0x18e428e8ad10ba9)) (q (w 0x2b42158c881160a 0x68a1d7c6390a3a 0x25ac3928a690e06 0x143428883990806) (w 0x8a411282a509fa 0x18d445d83af0bae 0xea415883bf077a 0x21bc55b8b051102)))) (q (q (q (w 0x147412a86ff10f2 0x10ec1c741a38c72 0x71c001868b08aa 0x138447789ef03fa) (w 0x68c263801d09aa 0x147431c80790472 0xd2c6f541a3809e 0xdbc0f5425586ae)) (q (w 0x270c0b186270d16 0x9544e084cd0402 0xb44a441eb8862 0x18e411c8107054b) (w 0x68c4e0804f0a3a 0x85c4bf42b180f2 0x16cc4b289490aaa 0xe640c2840d07aa))) (q (q (w 0x8e40d38deb0a1a 0x270428e845d0c72 0x270c37186ff10da 0x10c412a82b102c6) (w 0x13c03c81a303d6 0x15540fb897e842f 0x1e1a0fbc40d12ca 0x158c25680a914ba)) (q (w 0x26542e8822303ee 0x58c4e1845d1162 0x2a65ca83c5003e 0x8e4054823300f5) (w 0x27041028aef0c72 0x21bc440886d0a3a 0x58c4e186e30dfe 0x68c0f582550562))))) (q (q (q (q (w 0x105c61881450c2e 0x13c03c8431042e 0x8e40d189c1054a 0x13c28e863900f2) (w 0x2a60e2843880f7 0x10c403d8e850216 0x10c474280a880f7 0x10f4046843a8153)) (q (w 0x70c1ba8971060a 0x158c257838f081a 0x210421c8e7f07b2 0x7c4368a7f172a) (w 0x2bbc22e82050dfe 0x14740b189ff0dc6 0x271c05484e11356 0x1ec208807913e6))) (q (q (w 0xb6c43740a98862 0x2f8c4aa8bb30732 0x2a431381070216 0x1ec4e389f309c2) (w 0x147402780790472 0x1f203cc4310c72 0x237c1888951067a 0x1c94061811f0d42)) (q (w 0x14741cc82db062e 0x21bc44084e108ee 0xb4427407b9766 0x192c218863900f6) (w 0x41c3368079054a 0x256a03dc10b06de 0x2a64e68127062a 0x2adc53481fb1a4d)))) (q (q (q (w 0xc26386ff10f2 0xe6420189dd12d6 0x1b8428685110a76 0x380c58681208347) (w 0xedc3f383e5043e 0x2c8c43980130022 0x10c431c851d0346 0x18d2090c6130c96)) (q (w 0x14ec6f541a38c0e 0x68c09081f79382 0x42c00680a900f6 0x13c345810706de) (w 0x1ee03c864b0862 0x2343f48ac7036d 0x10ec4f7898519f2 0x267c45d837506e6))) (q (q (w 0xe3c20681630c6a 0x144429d8399030a 0x1ec310851d0a1a 0x10c403c864b03ee) (w 0x1c1c1b98c96820f 0x21bc440872505ce 0x1e431c851d0fd2 0x380c082812180f6)) (q (w 0x4c00883b707ca 0x41c59188730ad2 0x1e432581f700f6 0x14ec4fc41078862) (w 0x1e40278107024e 0xc143028318820f 0x10fc4ed83110386 0x1a0c1dd8b951082))))))) (q (q (q (q (q (q (w 0xf64436801f019a 0x184c577845d040a 0x25dc5028bb309c2 0x1b8446989b5139a) (w 0x1c1c1b98d10803f 0x2ecc43788810e4a 0x1c1c1b9897e8347 0xee465941c38e4a)) (q (w 0x203472d847f1292 0x70c4448885156e 0x7ac4b289c308ba 0x1aec357801f0346) (w 0xe3c00d840d02c6 0x14342888399030a 0x18e428e804f09fa 0x41c23b807b00f2))) (q (q (w 0x13c09089d2803f 0x192c218801f1bd6 0xdc409b410780f2 0x1314279838f03a2) (w 0x15a40e383410976 0x41c08241218022 0xedc1da81211c06 0x7c59180130022)) (q (w 0x10c403c864b00f6 0x27741bf83e0803f 0x2a343e38d1080f3 0x1ee04581d706ea) (w 0x1fe43c3827d0f5d 0x9d402c83b30406 0x18e436680c10bc2 0x914170815280b3)))) (q (q (q (w 0x1ec02c86b705ee 0x167c34a866d0b8e 0x77408884c5097e 0xfb40c584a50296) (w 0x3641d083b90776 0x1f6c5458a05090a 0x2adc35186a708ba 0x396c5fa87c30f96)) (q (w 0x10140058da5058a 0x10c72f8c510f36 0x188405480d5049e 0x8e447d810912b6) (w 0x2e446989b5139a 0x13c50582010e96 0x7c36f86390a3a 0x144c288850d09fa))) (q (q (w 0x2e1cc853b0a1e 0x1d454684550b19 0x8646a1805982a6 0x7c21880b9067a) (w 0x13c11c8621009e 0xe6429d86390a3a 0x2e00f874b0016 0x6aa03dc74b003d)) (q (w 0x8640a98a8d08aa 0xc2c26388fb067a 0x2e44ad82291d8a 0x273411c86150286) (w 0x91c00f86390a3a 0x2c03d8127142e 0x1064347800b809e 0x1514054c53b13a6))))) (q (q (q (q (w 0x109c3464105809e 0x1b0c1ab834b0242 0xefc1028a0502c6 0x14744e6861509c2) (w 0x13c08289f90016 0x118404d85e8820f 0x2c1423f848508be 0xefc37f886f14be)) (q (w 0x273411c861509c2 0x234c28e81070dbe 0x4144fc85cb136a 0x2b452a4107809e) (w 0x4744e6861509c2 0x41c08584190dbe 0x234c28e810513f2 0x2812082c04f136a))) (q (q (w 0x27e4457823502e2 0x1104074850f0826 0x6b41548153032e 0x114416687090186) (w 0xc4c8816d1a5a 0x7541c2838303a2 0x844bb89cd0b96 0x7f419e83a5009e)) (q (w 0x22c15f868e820f 0x7f41d2810988aa 0xe541b3411d8016 0x2c00186930a1a) (w 0x7f41d2811d0243 0xe5c0d58350823b 0x1a4c0e382bf0116 0x8640fe800b0006)))) (q (q (q (w 0xe940058109026f 0x42601081fd067a 0x190423484710219 0x7a469688af04da) (w 0x4240ea81d1020e 0x285c0fe833d074a 0xbac4ad4109809e 0x5b432082cd0186)) (q (w 0xe0c0e881071322 0xcf41d28109023a 0x285c010897703fa 0x28bc5024107809e) (w 0x131c27a84f313f2 0x273428e8a5f020e 0x1a5a083c04f142e 0x2812084c00b0b3e))) (q (q (w 0x844bb86e51dca 0x285c43789cd0c2a 0x3c64189410d809e 0x845e38976823b) (w 0x285c43789cd0c2a 0x15f409b414b809e 0x182c08888af0b2a 0x27e42de846912b6)) (q (w 0x424086814b09c2 0x844bb89cd0fa2 0x7f419e83a506ea 0x28ec0834109809e) (w 0x2a142f241078212 0x54a084c6d50932 0x81c2f7828d0486 0x7440b681ad0212)))))) (q (q (q (q (q (w 0x10ec54682bf072e 0x11542cf868f1a86 0xcf41d281070d2e 0x7f4005804f0042) (w 0x42624c8d66820f 0xb144c881e312ed 0x2cf44c8410d858e 0xcc447d8785143e)) (q (w 0xdc41d241378042 0x5b608583908297 0xe4a0c2c53b0b99 0x33dc2174197838e) (w 0xd120d1c37706f2 0x70e3c389fd0e1a 0x6a0ebc44b07f9 0xb6460a41e38216))) (q (q (w 0x19b42ed810a83d3 0x71c1f2838f07ae 0x10ec0e2816c83d7 0x22b20b6c3590216) (w 0x7de24583cf1532 0x7ee1b8833b0721 0x1a52102c1db0a85 0x10ec22a85ab06ce)) (q (w 0x237c08c847c840f 0xf6423182179282 0x158c1c881fb06b2 0x71c4a884d51e12) (w 0x213c4a4834b071e 0x8e61c782591b56 0x55474281e31c39 0x7ce0f9808a83c7)))) (q (q (q (w 0x367c12f89dd0295 0x1d2c3a783710676 0x71c0dc424592e2 0x27fc31f845b0682) (w 0x9fc39284210902 0x35407a80d90192 0x26ac463820b0a6a 0xb3437287070e42)) (q (w 0x29fc006801d1316 0x21bc4408a5f10da 0xf9206cc9c705ba 0x158c1e140f58e96) (w 0xdd42588cd10373 0x4b408c879f07b2 0x3644f980f513fe 0xb744368a7f172a))) (q (q (w 0x271c00e8e85001a 0x262c16686e50602 0x1d3c1b1834f0c82 0x11540b640d9848a) (w 0x3d608586951b56 0x28543a780d90e96 0x2f8c02486cc81b3 0x1a4a096c3590822)) (q (w 0x36203dc5ab00f6 0xce406740d9866e 0x1d2067c0d911ea 0x6ac279802b114e) (w 0xd8c3a784550e92 0x10ec1c281f90c82 0x36447a8339019e 0x3661b385aa819f))))) (q (q (q (q (w 0x16ba067c74b019d 0x33c50a41218242 0x33c1b28a16819f 0x6ae0278a14819f) (w 0x6aa105c1991429 0x337c4c542458e9a 0x384296845d0992 0xdf44f989ff06aa)) (q (w 0x25541228403188a 0x6ac38981af019e 0xd041be81e2848f 0x324c3e689ff0dfe) (w 0x25c416281a509ba 0x33c4aa80e1048e 0x6bc62289f30a5a 0x314a0f1c2450356))) (q (q (w 0x33c4aa80e1034a 0x137450a80351d0a 0x91e0d781ab0a5a 0x1544395819902a9) (w 0x27cc36881e317c6 0x1a3a0ccca15048e 0x6643a681e386da 0xe4a0ccca15009e)) (q (w 0x9443b8424786e6 0xe4c229801a849f 0xd0401a864d06fa 0x324c4ff8a1518ca) (w 0xcf40aa81ab0332 0xd544aa802119f2 0x46a13ec0cf035e 0xcd41f7824d0896)))) (q (q (q (w 0xee41e983d90fee 0x27fc4368877044e 0x13c437f8b9b14de 0x271c10d8e8509ce) (w 0xd432d8c6508d6 0x1c9c13e89f3142a 0x25c467c835d0e52 0x231c010833d06aa)) (q (w 0x33c0cc8955034a 0x3a1477641998356 0x28ec50a886f006a 0x23d41aa81af064e) (w 0x33c4aa81a50332 0x285a0ccc2450356 0x4b20d5c1990e9e 0x1ac22e80bd0d06))) (q (q (w 0x4fc654856304b2 0x1f42d5874913fe 0x10ec1bf845507b6 0x271c50a8295070a) (w 0x1d3c016833d06a6 0x66450b80610db6 0x7bc4f980cf12aa 0x974548843a80d7)) (q (w 0xcf45d98353052a 0x3cc0738831138e 0x30c5348a3b10de 0x33c4aa819900c2) (w 0x66450b806b0e9e 0x5aa035c9f312e2 0xf4c0e3802f00b6 0x28541ff85a91cae)))))))) (q (q (q (q (q (w 0x56427a81430796 0x1ae0d5806b01ee 0x285405ece8501e9 0x307451d886f1466) (w 0x23d416281a513e6 0x3342079c0cf12aa 0x46415383d90eca 0x4b61f289fe81ef)) (q (w 0x3d442b800d01ee 0x2adc165889b02ce 0x21e411382210fb6 0x2f437f8d1d10da) (w 0x271c00e83531316 0x26ac46380f3142a 0x23d41628061034a 0x1ac0d580cf12aa))) (q (q (w 0x3032035c20b12e2 0x6ac03580b106e2 0x138416d406b8416 0xe942a9843a817b) (w 0x27cc19e8adf09ea 0x30c06980e111ea 0x3ce03580cf12aa 0x2fc3f4812d13e5)) (q (w 0x28ec43789c7001a 0x255403580f314d2 0x25c450a80f5019e 0x100c0e3813880d7) (w 0x2c3c19081bd05be 0xcec0f689dd04be 0x52c1b883310042 0x82c03580cf8662)))) (q (q (q (w 0xe2c045406b8356 0x29f41c840f3857e 0x31e06388fa825b 0x4e61a5836d02c5) (w 0x69430a84e118a5 0x58c07983928297 0x3ce0e383410666 0x7aa0b1c36f0029)) (q (w 0x5ae37283df14c6 0x69406d8799061d 0x6ae19982468333 0x232404085bd027d) (w 0xffa09fc1fd09ea 0x13544e641bd8a8a 0x16a20f6c1c7140a 0x239a0c2c1ed030a))) (q (q (w 0x7b626385a9038e 0x27e20f7c60f01e9 0x61626384e5030a 0x17620a3c33d028d) (w 0xf9c35383790a52 0x12b4258805307d2 0x46426b83c70542 0x14d46cc420b8de2)) (q (w 0x682122c9ef1386 0x149c0bd8d9700d2 0x1dec413857107f2 0x14c02886910d72) (w 0x2e5406983c70416 0x29c43e587a70f3a 0x29fc0d289e90f92 0x1461bb8ed30f86))))) (q (q (q (w 0x1154349801f040d 0x10ec1b381ff002a 0x5ee27a814680d3 0x5427b84550241) (w 0x7fc0bd412183fe 0xac21a807482f7 0x6b40f341a18e92 0x20a20d6c4f300fa)) (q (w 0x4c00887071b36 0x50c00488730ad6 0xdb4263851d0736 0x1ec00185ab03ea) (w 0x18400a81ef08aa 0x10ec0ff837300d6 0x28c4133420780d2 0x22468a82710a1e))) (q (q (w 0x5ec3a486db00da 0x3452036c1ff00ba 0x22629d84930a8a 0x250a036c06d0241) (w 0x33f418641219156 0x29fc09082cd0aaa 0x13cc0c386ff10da 0xe74320808900da)) (q (w 0xdac1b684c7001a 0x16cc00185ab06b6 0x7bc22a807b0dc2 0xdd4035801501ea) (w 0xe141bf837106e6 0x81c034843b03fe 0xdb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14942159955973048942596),(1,999917878492004448),(4,128657491853445),(5,132507057758304),(6,1630311),(8,128657491853459),(9,128657491853475),(10,240),(12,135805861142572),(13,1126035162746568830),(14,729113),(15,1085497817156272224),(16,1499289),(17,257522057164194992526507319301),(19,125906094989445),(21,7895918116411184095365),(22,121504424173621),(23,8117288053044910587932),(24,455616946706852102073964601440),(25,66499000707586370342944864),(26,16980516966),(28,1076488965479981159),(29,35666780062882016161636359),(30,170436516552711),(31,1085493419446018253),(32,1004420926081728608),(33,15369789542),(34,3984960646211910934573),(35,255944744802643971817753734555442347929794781079158812),(36,15772442726),(38,100617461874790),(39,16980516960),(40,94295812735351172149733924722626788805635079546281990),(42,427415755685924351888863206407067406483460),(43,1188989885118226436),(44,41875570433076598926880834240962207773),(47,83572548509828),(48,360476),(52,122608365322336),(53,1867876),(54,76170739211276056011735084),(55,918813498284212253),(56,918813498284212269),(57,918813498283499549),(58,918811848412078109),(59,104465954095200),(60,1085489017036718176),(62,7932928709694323851360),(63,8117553798958835507296),(66,972877036053012613),(67,36876591398275828505264178),(69,11678236816),(71,9224480048271284674723),(72,20937125941655522748955155648575905798),(73,812120101421584147895967686673),(75,118209782366352),(76,564556877318645509749393825817),(77,269901457261869364899290955782),(78,73752592523259294830985313),(79,14228562004),(82,933444573054509164713440854061),(83,837771242294951965),(84,623994625734883699415694753888),(85,132499473432648),(86,8458014896419112340029594753277958),(87,292180448849430019954954149907),(88,10805313564),(89,609133602644441523650286543000),(90,11074297900),(91,101165338501164),(92,8892398118147873300576),(93,1825605051164074658084740332044292),(94,15385147554161330921501),(95,3800412125288359960605),(99,83571205996568),(100,124824727087445609443172371),(103,12281954400),(104,73752592536779440232890396),(108,72241435226220261983371360),(113,139100503080984),(114,1703885825068828578298268649308164),(115,84122639949852),(118,61964717110176137685901356),(119,117107988783132),(121,968376733886562400),(122,132499607699552),(123,4605602077819237059190709537260050524292923417),(124,1387247777142448153),(127,427414925790639929054189556803002207272983),(128,117107988668444),(130,72845934651164423063601197),(131,1085489016499830880),(132,121509726691477),(133,132507191197798),(134,1134975282663825459),(135,9003074083391570346188),(138,12752183392),(141,4605245458076990846494016517830145034728554500),(142,245467057969766285962016014220984094489054417623900210),(143,954862078995406869),(144,837768493515882525),(145,70729687520766035332595859),(146,487301465005980005183746575038735158657028),(147,130307497607292),(148,1139543212245606613),(149,38386530984999625062400029),(150,6288166021509379645558305377894422),(151,1085497265387659360),(154,11364149212587282046996),(155,51180957536404419064320065958266183709),(156,1085496717241991264),(157,132507057627180),(158,124825649640847370432765997),(159,564565039929457962842823204960),(161,121510329843740),(162,132507057872940),(163,7969957310229080383633),(165,3726656680789191073812),(168,8377224483197273067725780792336439),(169,1135009372758712349),(170,16980598910),(171,8412526036265064235053),(172,88520954478620),(173,1062942981554798636),(174,1085476374666666086),(177,16040452222),(179,52174369198478483303354660162113683460),(181,59489240955104203887514852900060192818),(182,1085479670047031398),(183,1182079708640664092088310837836760895400869894),(184,302088503152122026567689191444),(186,9002997513396912554080),(188,8449581680388824539284),(189,7896165830334144979040),(191,3726638659792403865645),(192,1697912588413018132),(193,120407194820636),(194,623992507863804739672148221977),(195,8412670160800197050422),(197,1108018014853652582),(198,234973840184036239229271054241237722562697313996816388),(199,981886983952621597),(200,1108016365385072742),(201,8154442781860312129565),(203,9224480040573360652384),(204,26297272788853333315256345),(206,3166850113202586542088909032765238270226497542),(208,4807460977272306322950323016409117),(209,212522434451436936734087828373704863760043704976457732),(210,974901),(211,9298226494919463764013),(212,7969822186296669511776),(213,135254829916286),(214,67103315917321613519618076),(215,2072604),(216,9298154428527721324573),(217,12544195846072802246685),(218,9076798002144061104275),(219,571695147480755868290649956702293539815430),(220,104462061264991),(221,12215287927),(222,8892303538159262892128),(223,15906201644),(224,6288235307460345269194200354848786),(225,3501361288521887063642556414527506987639422980),(226,1130534362044940390),(227,122609975935072),(230,1860055370077528117),(233,16980516991),(235,128452095013248739093880861),(237,2072703),(240,2072672),(241,132506990764158),(242,10805829660),(243,8191345279403995955228),(244,1135006623913246844),(245,886437913842023381113347285088),(246,8117288051943922204761),(247,1085436786476097632),(248,680125461510414389),(249,95668317437980),(250,8191340771404375916572),(251,619044377030200638281493291191),(253,137454926880894),(254,10805780576),(255,10805715040),(256,116558433820757),(258,12080635956),(260,3991994021428528507722167613644032620240584720),(262,4949494795786518098501908158382227),(263,130869835760325128897200163),(264,12349366408),(265,125906430525484),(266,108203214755541699262930991),(267,30243588114204932501018310337507147828),(268,104465953923168),(269,1139536064748912853),(270,14499631789826468495405),(279,71333338724297258704887852),(280,8006571527915635900440),(281,486445391383560228),(282,12148039782),(284,596759037032393828156041855028),(285,9003096601389707198508),(286,12618036868861838114889),(287,15369281580),(290,35561149067604359798115180408134615069),(292,596758736424437098403834151008),(293,1085493418572693548),(295,124825391170232264060862499),(298,138002400526408),(299,10478187529762070798348),(300,122610244370528),(302,11208515686),(304,828749203123257381),(305,12282290278),(306,96218475946086),(307,819750800901554279),(308,1031441426414862380),(309,1414164371814563866),(310,8321859612),(311,161635054739495),(315,117110270763141),(316,990910129817165977),(319,1022641234502095135462077472793),(321,126941712551537639015440429),(322,1499311),(323,8117540287063797440674),(324,130855172620390),(325,1860056469052252202),(326,132506520682540),(327,132506520780844),(328,1135037413527871533),(329,584378427566119457483572420652),(330,76169337236240345477152813),(331,3837314614587988303897),(337,105014837395501),(339,3837314614587719827481),(342,1139548160853188813),(343,9076798001594171441248),(345,1022569605905550898165438816306),(346,100067035111527),(348,16577388646),(353,139100300984372),(357,169328347652115),(359,9003096606337710792806),(361,972894629849899155),(366,206715098832921),(369,3624075271),(370,828762398672355431),(374,16980599013),(377,98964368474164),(378,117658012532790),(382,41875306632985735574408286781594837021),(385,11363649242107526488089),(388,75566756119536571266883759),(391,215427258686286506518579978246),(393,6288081824961875412781147967905842),(398,132506990764134),(399,855785096552431766),(401,8117553799512282366048),(402,5132001815666784505083005192315028),(403,11364221272378262659097),(404,567044850308358688329963028644),(406,117112149827765),(407,125906229338259),(409,16845856894),(410,108314244726917),(413,16577388670),(416,16577650814),(419,609140252474319156062939545763),(421,16846250110),(422,132506520756320),(424,1531948),(425,1531932),(427,16846119038),(428,16576921702),(430,2072620),(431,3837305605739063255065),(432,100059115315228),(433,1482780),(435,131406606360702),(436,132506923229286),(438,132507192090750),(439,132507191599230),(440,12819292286),(441,12819325054),(444,14610105065593773359110),(446,122610245099646),(447,12819226750),(450,12819095678),(454,122606217838688),(455,130856783429758),(456,1126035162746306686),(457,1126035161672564862),(458,1004422578033639551),(459,7047494005754975993983),(464,16577650790),(467,89070240825411),(469,1085498912440189054),(470,8892407073114956685385),(472,108312768168068),(480,1085498367852281900),(483,84628017435285878737109000),(488,116561924366468),(489,125358017388676),(494,1753287),(495,968391027940376672),(497,250093207523047754730945486877),(498,968391031161602144),(501,132504909652012),(504,1693471117836992616),(505,9335137999113988505652),(509,1108011414764052582),(511,8892321554207039815776),(513,137453853139070),(514,1085493415083032672),(515,72846414568296046511579232),(516,1103514410461298790),(519,11437733491713040113714),(522,129203489095812),(524,132507192090726),(529,126941195970631135958433804),(534,98966247776308),(539,1414200105942573098),(541,12818972798),(544,68916741670848190603501721),(545,116012168552597),(547,139104060399829),(550,76171071446367051674198182),(552,132505178579040),(553,72241951658489285371437159),(554,132505178087520),(555,114912656490593),(561,12751937632),(570,124826092412243085021896759),(573,134152566628500),(577,31133566489239492302782484),(590,990910679573102740),(596,95207594317150802842206270),(597,101167352021094),(601,12483272762),(617,84628386433217747979804692),(628,169328750534692),(631,119311441764448),(633,119311441272928),(634,119311307055200),(636,119311374155873),(637,125909316288644),(642,7711657858301860569185),(643,125906229338245),(655,4353895527688316682276),(658,8892402601406602469473),(668,262472305979671137239836409884),(669,121510733455456),(673,138550545735732),(682,124826203092707527279206455),(697,12913288357382577635358),(698,122610245099616),(700,122610244640864),(702,122609976205408),(705,26599578012717786016718868),(707,2109620692289971016173861495947309),(710,114359478132876),(715,122610378874976),(716,122610110832736),(717,122610110439520),(718,122609573568608),(719,121510599204960),(723,132506923090022),(724,999920078052130912),(725,999920077515260000),(727,990910679237263456),(733,4353900024138903756820),(739,131404995551334),(749,1612349146651205702),(759,129757741613220),(761,1031442519617773607),(766,7261830582517546880698291272990754),(773,1396149973036736534),(774,1396146124611698710),(780,9003002018100078084192),(784,132507057823788),(790,75566940623001156840759443),(792,15237560108916392214578),(794,14227767348),(800,1482796),(824,1648378493627318318),(826,134706349072486),(854,12581228962302216781874),(885,1396185707433091110),(892,1099008066819752038),(921,562203297226368351743966718439428549238806),(938,14499438098204019703812),(949,13208332683068834390054),(953,3547417),(959,262473817026188621641226010630),(961,6287802012729674287392267459231748),(963,262470491963644302907209203716),(974,3514649),(980,3547421),(992,3547437),(1001,85837127659278206108901395),(1002,31435871731112846156939289),(1005,3383611),(1006,3416379),(1009,12751937681),(1010,1139532766214004890),(1011,8892362092102117138596),(1012,206715098947657),(1019,3514697),(1021,67103500519891230627397728),(1026,124824837894019089818902553),(1036,19949268479188367631859716),(1040,1107989974287311011),(1046,3514721),(1051,31435797948646748888268820),(1052,3449189),(1056,3383655),(1060,6287906010875685696251216376569860),(1063,1053962173263806516),(1064,1053962173263822902),(1073,1134996176338190460),(1077,9076829499850306502758),(1081,1053962173800874068),(1085,1139543212849602768),(1087,8215217717723365528774725096161300),(1088,3416445),(1089,4320608862524291282464005604655240),(1093,3383679),(1101,983017480915911197966488092676),(1114,1085497268340244624),(1116,10201342041),(1118,8892321554207240667232),(1139,14362542169),(1187,100065759404086),(1207,37783285781004497699143739),(1209,855785096552530022),(1220,73752887702700670920073420),(1230,3991994021096221501340137090413143547923447812),(1233,8449626715835140964484),(1235,138552692973652),(1236,100063880069148),(1238,1108018015256494182),(1241,4612149944718035689517),(1243,6288081817707545731848874188267570),(1245,1071982619825324134),(1246,999913477223743581),(1257,1135035763589218428),(1260,139104396026076),(1262,11678261344),(1268,11437512782895235981337),(1278,2150123604822501335320604474130436),(1285,138552693219412),(1305,1693418338057363481),(1307,12819292304),(1308,16912228424),(1309,3416373),(1315,114910106517649),(1324,212523987742993233192314330481493000021097504961511428),(1327,3416405),(1332,169328482099220),(1334,16913399905),(1336,3481957),(1338,14647012050793696116740),(1340,108205613116006305171832933),(1341,1085497264917741713),(1343,3383607),(1347,125906363785364),(1349,3514709),(1350,12819325072),(1357,1396185707433091094),(1358,1387164214124494893),(1359,9003002018649833939091),(1360,76168304069934186304077908),(1362,12751986841),(1366,240188176125331214833752940564),(1371,3547445),(1372,9003042556543971393668),(1375,3449143),(1378,11678261401),(1379,3449209),(1381,9076770979996407218326),(1382,959382731456159892),(1389,134702322122836),(1390,12544222866020157857812),(1396,1603338098971279396),(1397,13134568225872584286281),(1410,3416421),(1411,1603340847884836900),(1416,255046176864330879080394727460),(1437,169328482099236),(1439,12544339963460102823956),(1442,11437553330685313736729),(1446,968378385771700371),(1448,105015709917320),(1455,454910296507981849),(1457,103367511432038939215175702),(1464,125909249728645),(1467,3837251559244798656537),(1475,238047958835220),(1476,207261633257492),(1478,9003002020299101339717),(1481,9076793500193768792262),(1482,3383639),(1485,468422743315333156),(1488,1693410641006108727),(1497,206715098931273),(1503,102762421323925919114010644),(1505,106393699810843989130215456),(1508,102762421346442267177754644),(1514,226507315019864),(1515,170981977817176),(1516,64987511238522682488291475),(1523,3837377679276154200109),(1524,1112510068736827588),(1531,10805747849),(1535,9297974253752878801020),(1538,1099010816002007204),(1547,1139540463466594500),(1550,1387155418031472665),(1553,132507124867277),(1563,116558433886297),(1569,1071986469458567338),(1573,75566645439072129009475747),(1587,75566940623005555088785586),(1589,1387155418434150425),(1595,84628054328761381772492817),(1624,73752887702700670785831116),(1626,1135009372893569078),(1634,2190757759251544686370865824809028),(1635,3136225745947647483926),(1640,1022571721747150195846537592854),(1642,9003002018649968648388),(1651,9003002018649834405909),(1656,1031449121452834983),(1660,102266795630643),(1672,16912957498),(1678,468422743449575460),(1680,3837377677628094578708),(1683,954846687443263509),(1685,12544348967910376710169),(1697,125906430664837),(1702,1053962173263577112),(1709,7896030720696392024215),(1717,812120101421584147895967424520),(1720,102762421346442267177754649),(1723,1085497817693896828),(1725,102762421305909871135760404),(1727,135805525598372),(1730,1112518866104737967),(1738,138550679707702),(1749,16175186125),(1753,9335106465120168362038),(1757,15369412774),(1758,9076798001594171441305),(1759,1825629815405912092242252031639556),(1762,123615100264523036400721926),(1765,9298212976966775767068),(1768,114911314493585),(1770,9003002018649834406021),(1772,13208332681419566948390),(1777,125906430894216),(1781,128657491853384),(1793,1053962173935091798),(1797,40878142403238244656586332739084689557),(1803,3726571098101277630489),(1814,138548666441752),(1816,6653284013773808845578436851466244),(1817,9335106465120168116248),(1823,103367511405016790553763859),(1824,1765480330611736622),(1829,1053962173800874181),(1833,13134545706773861965860),(1836,1135006622973837436),(1842,9002839869818506780819),(1843,15200603562677809987652),(1852,14228693133),(1855,12618036868861838139465),(1861,604183655912936430035876872329),(1863,1387155418165714969),(1867,30528587061584316315639837),(1872,3210012722242485723161),(1884,11585127269531094720547),(1897,1387138925356883993),(1909,1693418337855938585),(1910,1693418338057461785),(1912,84628386433234242399084569),(1913,1387164214527172653),(1925,1387210952025743396),(1930,15237582615918338859061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444493 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131c28e896f1a21 0x115437080030b56 0x190c00a80f503de 0x10ec0ff806900da) (w 0x2522001c06b06e6 0x254410b806987b2 0x1b842b181c700db 0x1ee32182330452)) (q (w 0xd042ed806912a1 0x1ec1c783930cda 0x8cc43682291082 0x3d437081ef0dfe) (w 0xcf41a886430666 0x26cc4a34069869e 0xcf41a88069085a 0x1ea034c34f01ea))) (q (q (w 0x3cc1c7807b91ce 0x1dc10c808306de 0x3d41a7806906a2 0xf94477406983de) (w 0xb400688e7003a 0xcdc07a842d03da 0xeb44744089867a 0xeb44a840f391e2)) (q (w 0x1ac07983271292 0x22c22a869501e7 0x7b61c6833d066e 0xf643b583070961) (w 0x23c447088e902a2 0x1b20a8c841172a 0x7b41b78151064e 0xcf403080a70ac6)))) (q (q (q (w 0x21e455b886d066e 0x1b8403581ef0dfe 0x3cc1c7406d81ea 0x18419e833700da) (w 0x7bc37f8879156e 0x1b607a86e100d6 0x8c446f80bf11d1 0x18d429a8bbe81e7)) (q (w 0x3cc193811f1292 0x176c1eb84bb030e 0xe4c1c786c30cda 0x129c1a081c703d6) (w 0x210455b8a5f00da 0x1bfc436887910de 0x3d437081ef0112 0x29c383833d066e))) (q (q (w 0xe8c030806b00d2 0x8e4336813c80db 0x29420f85010a72 0x1c1c16685550e4a) (w 0x25144a189410baa 0x21bc1148b051102 0x54c37f823310da 0x16cc37081ef0112)) (q (w 0x190c19b806901ea 0xe3c0e3807a8113 0x1b404489dd06de 0x3d40018337067a) (w 0x1b6035801503de 0xe9c01d8051052d 0x4c42880111bd6 0x24701884f1a9a))))) (q (q (q (q (w 0x19041e0813b0242 0x1a407a86e103de 0x71c47382590ac6 0x542004c693071e) (w 0x126a008c8e30e0e 0x1c1c22d82450db2 0x21b44b689870aaa 0x21bc58285d50772)) (q (w 0x126c36183908027 0x34ac04f86d917d2 0x17541dc80110026 0x21b44378a5f160a) (w 0x1ac2d986e107e2 0xa54473838f0ac6 0x167434986390012 0x1e41c781c70b36))) (q (q (w 0xe941b781d90162 0x1a403680770432 0x1ac00a80f503de 0x274a001c0cf0006) (w 0x71c09c83eb03ea 0x7bc22a82a7140a 0xcf447d806b002a 0xc19b895b058a)) (q (w 0x2732004c43b06ea 0x264447d80119c2e 0xee77589cc8027 0x1461938a3b10de) (w 0x1b941b980130012 0x23ec19b895b00d6 0x52004c003067a 0x1b65f3806983de)))) (q (q (q (w 0x65a03cc95b00c2 0x28141a5807b8682 0x2c403c84d9030a 0x1b941a8805080f3) (w 0x23ec004807912b6 0xc4bb8337067a 0x3d400a408980d6 0x28140b58014814b)) (q (w 0x1b427284d913f2 0x1b63e18a7f1082 0x1e4069808914d2 0x256c47d82c50012) (w 0x25dc0358337067a 0x71c0d640098006 0x2f9c00984c7028e 0x25dc1b1826d12b6))) (q (q (w 0x1a40ff837f06e6 0x3a5c4fc40138876 0x3a84063817b139a 0x6a203cc977140a) (w 0x1f6279807d03e2 0x1f447d801d0131 0x25dc372895b00f2 0x1a41bf837306ea)) (q (w 0xc00480130876 0x1a4c00a408980d6 0x7fc1b385990342 0x26632083850876) (w 0x16ac015843300e9 0x52015c1ff0b1a 0x51c04c802b08aa 0xdd450282a7018e)))))) (q (q (q (q (q (w 0xdcc4c882cd03fe 0x4c1c2806912ee 0x27e2015c43b0c82 0x27343e8851d015a) (w 0x6d418985a9027e 0x234c035805d09e6 0x7fc4bb86e5136a 0x26c69040758c82)) (q (w 0x234c03589cd05fa 0x23ec4fc80d5136a 0xf7c4fc827f0133 0x297c18681110226) (w 0x1bfc436886f14fe 0x71c03a88fb003a 0x224320802b0682 0x264416680690026))) (q (q (w 0x1b941ba83730876 0x24035800312ee 0x7f402888fa8027 0x1841a883a512b6) (w 0xc4bb86e50c82 0xae009800900d6 0x1b6162806d1539 0x27e456d845b19cd)) (q (w 0x1dcc5b184ad0292 0x1bfc4368879172a 0x1a40ec85970b36 0x1a626c8563074a) (w 0xe3c1d2816313b9 0x1b9408c806900eb 0x1d2034c06d12b6 0x23ec0348a05038e)))) (q (q (q (w 0x24009802b0432 0x33c035800312ee 0x356c18f400383c2 0x136c58840098642) (w 0xae02d88628027 0x146a034c4f91961 0x2cc3f2406d8306 0x34034834106fa)) (q (w 0x2592034c6d10006 0x2d4417240758042 0x7440e481688113 0x15cc04a8590814f) (w 0x15e3bc882300ae 0x25614f81950691 0x19e033844b0845 0x88c14e80930319))) (q (q (w 0x2540ca8177042a 0x19c05d83490686 0x1f045458bc901be 0x1a8c22f84610fb6) (w 0x20d441f883d1072 0x14b42d98aeb198a 0x1c343564067877e 0x95a049c45f0366)) (q (w 0x29c472985d50536 0xefc409880f0f52 0x51a059c5b31ae2 0xa8a079c02103f2) (w 0x1aec4418637001e 0xf8c35580128277 0x4b2009c2290a5a 0x2b2c6f5811106da))))) (q (q (q (q (w 0x29fc22382ad0682 0x1f0c31c89c11386 0x11426384dd09a2 0x8a45f382c51e16) (w 0x252403a802106aa 0x554370860f001a 0x1f8c1d58390825b 0x9c209fc155154a)) (q (w 0x14007815704ce 0xdfc1cf805d1106 0x4fc002c3850876 0x8f2007c33d0042) (w 0x18c351870b0412 0x161c05d829f012a 0xd0417a83d90566 0x30c06e80cb001e))) (q (q (w 0x210455b87c105de 0x20d441f87db172a 0x8a437085b30bae 0x25ac4b0814105c6) (w 0x4b400984e717ce 0xc30781af0242 0x541aa8cf900d6 0x312c36640958042)) (q (w 0x105407985c90682 0x3ac07d8495091a 0x37409d800e81bb 0x28404081f90fc6) (w 0x21441b6869308ae 0x25431c84470e56 0xcf44b586d1055a 0x139c5f381550042)))) (q (q (q (w 0x183c0d7812d0026 0x4e0358003002a 0x394c128820f107d 0x37c04d87870176) (w 0x191431e816f019a 0x24c42187f300ce 0x16cc29683bf015a 0xb3427386e10c1e)) (q (w 0x10ec06e884e80cf 0x3c10d83670e52 0x13c46de8989027e 0xab4368800d0682) (w 0x174172409382aa 0x256010843b06fe 0x57c5f4836f10f5 0xe9409f84570116))) (q (q (w 0xf4c04a8aa50fc6 0x554156800301f6 0x160108004812b 0x93408d86391ccd) (w 0xee41e98017066a 0xdbc1c78693064a 0x2a943f184570116 0x25400786bd000a)) (q (w 0x24c4a883d90b0e 0x2504033894f055a 0x22844a282f30042 0x4b42738013067a) (w 0x16cc0018015035e 0x554390806b0c1e 0x27344d98074800b 0x840bf8d94801f))))))) (q (q (q (q (q (q (w 0x256a007c00f09ce 0x1400780138e9e 0xd94002c00300d6 0x110421581b0801f) (w 0x13c413c8dbd06fa 0x5e19c80030682 0x87c1388e650055 0x21046ec8233049a)) (q (w 0x1ca015c4e70b66 0x9c421982670106 0x128c431805b006e 0x175410f83b91cca) (w 0x16cc0158835160e 0x26d44bb806715b6 0x1ac307874f11a6 0x3902015c0fd159a))) (q (q (w 0x37642ed821d04a6 0xf642d988410566 0xac5ea80378c7a 0x3f423d8017140a) (w 0x19c166809f15b6 0x234c4da89771322 0xd3c51c84e70e9e 0xce4006800306c6)) (q (w 0x1ac307800f000a 0x2592002c0210dc2 0x213a007c8e91da6 0x78c6a6401786da) (w 0x30dc31c82ad088e 0x38c4708be7008a 0xae00a81550c1e 0x13ac06981810dfd)))) (q (q (q (w 0xae370860f0056 0x2cfc03182830319 0x3541e2827f033a 0x2b1c0ef852d04ae) (w 0x21e43d4886d0fb6 0x5a033c86f14be 0x68a00bc68f088e 0x27f40e1819f00c6)) (q (w 0x213c28e86170fa6 0x251445084470e56 0x21e43d4886d0fb6 0x1a2031c6d1059a) (w 0x18c39483f308d6 0x21d40ef894903ae 0x27a4033894f055a 0x8ac4368a7f1282))) (q (q (w 0x2c142ea8b070446 0x183c77685b310de 0x251421688df0dc2 0x140d7802b1142) (w 0xb0c0aa806b0006 0xc00281af0056 0x87402b406380d6 0x2b7413f814f0792)) (q (w 0x14b46b88ef101aa 0xab400b405783be 0x5544f48057129e 0x1dcc4368a7f128a) (w 0x20b44378a5f10f2 0x1b843078eed10ee 0x250403182c30c72 0x6bc01588df085a))))) (q (q (q (q (w 0x18e001800500d6 0x213c0a482ad023d 0x2418f837d0222 0x19b41b681cb14f2) (w 0xcc40fd8403074a 0x1dcc031833b06e2 0x3bb443688791082 0x10b40aa86e10c1e)) (q (w 0x6bc01588df03be 0x540358003000a 0x264418183528013 0x3bb443c8ab71de6) (w 0x1b84307874f11f6 0xc03580090026 0xae1b28009800a 0x70c1f383070299))) (q (q (w 0x16cc09e85fb0bf2 0x21043ed82cd0dde 0xde43c140638c22 0x2f0c1c74069859a) (w 0x1d653a806880e7 0x194119822300cd 0x35412b8057090a 0x21e43d487730a5a)) (q (w 0x21dc416886f14be 0x1bfc4368a7f13d2 0x15e37084eb0c1e 0x234227843b00e5) (w 0x18c53a866d00d2 0x18e53f81df0fa6 0x335406184d31409 0x14c03a4065893a)))) (q (q (q (w 0x30c0a4814f0226 0x19427c84690946 0x27340eb80630a3a 0x1754111822b0772) (w 0x234c0ef85b30466 0x29fc43a874f136a 0x21e43d4877310da 0x21dc416886f160a)) (q (w 0x13ac370860f0dfe 0x147c127806280cb 0x21e43d4877310da 0x1b8437f8877105a) (w 0x183c2d9802309d6 0x21e43d481df14b2 0x191427586e10dfe 0x183c2d980230c7a))) (q (q (w 0x44c101877e80c7 0x3c4081814910c6 0x234c1dc84a30186 0x27f4062819a80cf) (w 0x2ba4111829b0136 0x18c28e852100ce 0xdc0118a0508d2 0x194322863d139a)) (q (w 0x2c1402b8adb013e 0x21e443787730f52 0x16cc16686ff10da 0x1d3c4da88d303be) (w 0x1b843078e2d09d6 0x2d3427c403786c6 0x27c13b886305a6 0xdc441089cd0166)))))) (q (q (q (q (q (w 0xcdc307874f0676 0xdc1a7899080af 0x38b43a7805712ee 0x24002800306c6) (w 0x52002c06b0056 0xae0028009806a 0x43430a84e71735 0x8a43a78037939a)) (q (w 0xac002800300d6 0x1401a895880af 0xc02b801300ae 0x15e0f281f2806b) (w 0x90417d862d0829 0x26b4024827b07ba 0x69c0b681c50142 0x42c3478dab0d2a))) (q (q (w 0xcdc0028359046a 0x160158015006a 0x212421d402b80c2 0x141ae403586ea) (w 0x3840a589cc8093 0x4da031c95b0a5a 0x27e2032cab70ee6 0x1ac015804900c6)) (q (w 0x2e844e640638006 0x28ec43780370c1e 0x25dc1a8899109d2 0x1ac00280030042) (w 0x127201bc04912b6 0x1a4c22b84251846 0x5941b782c1037e 0x17421d83a5158a)))) (q (q (q (w 0x702033c33d04e2 0x1e44033824d024a 0x29a406180cb0eaa 0x21e453f8841156e) (w 0x273400a8ba110da 0x6944da88d30c1e 0x87c0108977058a 0x256c47d8225045a)) (q (w 0x984040816c80cf 0x288419e810b1b56 0x23ec01b88fb00ce 0x124015806b0006) (w 0xea01bc00500c6 0x1ac024895b034a 0xd44193403b806e 0xdc01d8879156e))) (q (q (w 0x124015895b000a 0xc3a780050c82 0x161b7868e8007 0xd041ab837d0725) (w 0x26242be84088057 0xee3a68002806f 0x182c1a2850901fd 0x1c2478a8a7f0fb6)) (q (w 0x26443e1864506ea 0xd4c54e80450432 0xec02789b5067a 0x16cc01083611352) (w 0x11600a800300d6 0x28144fc8455006d 0x13842d783ff0b52 0x27340bf84c709aa))))) (q (q (q (q (w 0x13c01081071352 0x1ac022803b02b2 0x444c84037802a 0xec02780c706a6) (w 0x1d2c01b801500d6 0x1d2c00140118006 0x25640e9895a806f 0x4601b80110006)) (q (w 0x2a341c0807d00f1 0x25dc0a9821906ea 0x54010833d009e 0x1d2c01d801100d6) (w 0x3bac05540458006 0x1b7c1818a3b10de 0x54063806b0006 0x1d2c02280110076))) (q (q (w 0x13c2a140118006 0xc01d801112b2 0x11638484748023 0x36146218e0b05fd) (w 0x2bac5748639043e 0xaec15b82bf077e 0x29fc3fb811c8093 0xc22031c835107a)) (q (w 0x12431c86b30d62 0x7a4045806315d6 0x112422a89d30afa 0x16bc1ff85a9010a) (w 0xce40fe84f300fe 0x844bb82cd08c6 0x138430a834f1322 0x3402789cd077e)))) (q (q (q (w 0x11740434049820e 0xb342d98049140a 0xd3c4c8802112ee 0x13c4e684e10c2a) (w 0x3a42388bd88093 0x15f40f48863031e 0x13cc03f85a9010a 0x30435e89ac80c7)) (q (w 0x16c0f488630246 0x16ac2288bff014e 0xe5c0ea81d1039e 0x8d403183dd02ba) (w 0x841b184630092 0x7f436f806b020e 0xd3c4c887090672 0x440638003009e))) (q (q (w 0x2b3474540498076 0x13d407e817301fa 0xce40248adb013e 0xec00880c703fa) (w 0x18c422f80988093 0xb34519886d0192 0x1c240a0804f0dbe 0x16cc27284770006)) (q (w 0x9aa02dc06b0c1e 0x1a4c4fe866d0952 0x191431e82230532 0x1b7c2ea8ae90c72) (w 0x183c2d980030e12 0x1aac6bd406380d6 0x20f43ed8a8b00aa 0x156001806b106a)))))))) (q (q (q (q (q (q (q (w 0x18f42b189bd02dd 0xdd402a85d500c6 0x20c0ff845500ee 0xefc30785b3011a) (w 0xb4440c405580d6 0x5c424182ab015e 0x28dc502807707b2 0x27340118055012e)) (q (w 0x183c02d897705aa 0x234c36f806b0b66 0xd3c4c88709136a 0x12406a84e5009e) (w 0xc008833706c6 0xa6414540558076 0x28cc41b82fd10da 0x13940a080030dbe))) (q (q (w 0x27341df861501aa 0x4cc27b405b80d6 0x113472c800b07fe 0x134255839f025e) (w 0xb544b9826306d2 0x11dc02a805b12ee 0xd8c4c880490282 0x4419b834f009e)) (q (w 0x44c6df404d8076 0x2a6c75c83450a12 0x21b453f87db008a 0xb341bd86ff054e) (w 0x274a022c7090dbe 0x218c0de825b068e 0xb4c2ba81ff1cb2 0x13bc37e82af012e)))) (q (q (q (w 0x9dc16a8337009e 0xe43494055865a 0x16e00184170522 0xe542d580b9025d) (w 0xe241c3845500b6 0x13c00183a5146e 0x16e008803b066e 0x15402d828513b9)) (q (w 0x34011804512ee 0x234c03585b30c1e 0xd3c1b18991136a 0x27c4e68049003a) (w 0xc008804d15b6 0xa1a011c03b009e 0xa9c50284ef08d2 0x124166837b020a))) (q (q (w 0x273430a834f1322 0x1ac027804d013e 0xec0018023046a 0xbe410640458022) (w 0x12ac431812f0492 0x9dc196897306d2 0x8d4022897705aa 0x13456d809f0046)) (q (w 0xec0278011066e 0x46001874b002a 0x1ac1a8805100c1 0x19044ad80030dbe) (w 0x13c47d804f0022 0x218c05a82728047 0xc41e9849d01d6 0x75422a808b0576))))) (q (q (q (q (w 0x6f42d483a50b5e 0x7f419e8021020e 0x13c008802309ea 0x8e001874b002a) (w 0x218a018c1450639 0x272a022c0ef0202 0xd744bb40498156 0x1461ae895a809b)) (q (w 0x15603586150091 0x12402a84e10b75 0x14401080e1009a 0xc36f80110e96) (w 0x1460f0895a809b 0x13600886410099 0x1ac0288b5f0091 0x190401b804d018e))) (q (q (w 0x13c4fb40378022 0x8c5058023006e 0x182001c003006e 0xe01d80030022) (w 0x1d3c07a40118496 0x250a011c0150e96 0x424143403786a6 0xbfc194825d091e)) (q (w 0x17ac0f48273079a 0x1b545b88243066e 0xa01dc0030086 0xec4ad404d980a) (w 0xd2c427403b8046 0xcc41fd405586ae 0x27202dc0030572 0xa031c0030daa)))) (q (q (q (w 0x1b3c00140678daa 0x1ce36b800280d7 0xa03ac2430005 0x188400140798caa) (w 0x2162e0800280fb 0xa043c5c30005 0x179c001408d8bde 0x25632b80028127)) (q (w 0xa04bc2370005 0x192c00140998bd6 0x27610980028137 0xa04fc9d90005) (w 0x21ac00140a78476 0x2b66bf80028157 0xa057cd770005 0x2ae400140b39b76))) (q (q (w 0x2e60878002816b 0xa05dc28d0005 0x378c00140c1851e 0x3265438002818b) (w 0xa066c6f90005 0x10c00140d5982e 0x3764dd80028087 0xa06fcd430005)) (q (w 0x1f9c00140e3865e 0x3be202800281d3 0xa078c5070005 0x17cc00140f385da) (w 0x3ee134800281eb 0xa07fc2cf0005 0x8fc00140198032 0x40e0bc80028203)))))) (q (q (q (q (q (w 0xa047c08f0005 0xd3400141058652 0x4360c580028213 0xa087c1270005) (w 0x4a40014027804e 0xfe01f80028223 0xa089c9a30005 0x7dc001411b89f6)) (q (w 0xe6788002823b 0xc8a008c0110029 0x4340f3412189de 0x48e1d084ef0aea) (w 0x4965a283531a21 0x5f4338856d0e69 0x10dc1a281670502 0xd4c4c8870906f6))) (q (q (w 0x371453a885d0f46 0xb2c17480d70442 0x28ec3ee889114d2 0x281409287d1157e) (w 0xb1446981a50246 0x372c27e88fb0076 0x19c3a6804d08ee 0x35e4bb804301d2)) (q (w 0xf1c39883e90961 0x34c0d281191d42 0x48c0908a048247 0x2e543ce886f0dfe) (w 0x1f0c3e58a3b01de 0x1d34069800b14d2 0x3a44e6801d01ae 0x6940218067019a)))) (q (q (q (w 0x1d2c4bb88fb0022 0x186450240118076 0x25c53f8045024a 0xb1403382e90f86) (w 0x23ec0a1821f12ee 0x115402040458e9a 0x43405488bd0b52 0x3bc50283a109de)) (q (w 0x2ddc5ca879d0246 0x1243e187cb003a 0x87c022874d05d2 0x23ec021803f0022) (w 0xec3a58977058a 0xa22008c74b1442 0x15e41ee808b04ca 0x16a422a868b1542))) (q (q (w 0x5d445e8a9f00fe 0x11dc06680e90016 0x7f427a804300ce 0x26dc2d340419442) (w 0x25dc021803f13a6 0x19c0ba81fd09ea 0xba43e18a7f1442 0x87c4bb82c5034a)) (q (w 0x25c550403f8082 0x1d34020803f01d6 0xec23b80110e96 0xee1be801a8023) (w 0xf72008c1db0021 0x6c0c8810f06fa 0x42c07f81c50d1e 0x19c1ac80431442))))) (q (q (q (q (w 0x4600480230022 0x8c00880091369 0x42c00a401180b6 0x8e0e6897a8037) (w 0x1a3c0e2803b021d 0x1d3c510810b1b56 0x6c0c8403b86b2 0xec1ac804307ba)) (q (w 0x1cd2004c0090e9a 0x9bc07a87bd10fe 0x21bc37583431466 0x29fc3ed888b1516) (w 0x1f2c51d8a05022e 0x3a3c0cc8cc70f86 0x80406d837b0e12 0x27e406389771322))) (q (q (w 0x242a18cf90e96 0x6e1a980110376 0x4341cb81d50359 0x844431403b8742) (w 0x16a401780e702c2 0x2040ea81cf00e2 0xec1ee815d072e 0x41c1d2810901be)) (q (w 0x54030833d0162 0x241a9801b0e96 0x29200dc009014a 0xee2a1802f8012) (w 0x42410c80df00b1 0xd44149403f867a 0xc433a8e7907a2 0x29c084807d0176)))) (q (q (q (w 0x5408080110086 0x146c0c481528063 0x4c4055808c8083 0x121425f85c70772) (w 0x10428e859f1726 0x1ad404589d30afa 0x2e422a84190d62 0x27e402186970d1e)) (q (w 0xe8408681090022 0x1c7c0958990808b 0x22c06e8041049a 0x15d423784550d16) (w 0x11400580af0066 0x48c50283a1021a 0x1bfc077803f018e 0x1e74545886f002a))) (q (q (w 0x1f0c3e58a3b172a 0x2734270803114d2 0x1d2c4fc897701c2 0xec00d81bb0012) (w 0x312005c02f0022 0x26400881130052 0xcdc03980750086 0x16c00481e10016)) (q (w 0x1b240428c668013 0x23a005c6bb0d82 0x14045401186ae 0x16c431c8092800b) (w 0xbe15e80388037 0xab406a84470015 0x2e079806b00f2 0x47c4a78aad1281))))))) (q (q (q (q (q (q (w 0x1a5c21385048063 0x2400a8079013e 0x34201dc33d0073 0xc6c1d2404180ce) (w 0x47422b80a31ba2 0x444156800b0d2e 0x3cc00a8079013e 0x3b41e8400b8662)) (q (w 0x9cc014835100be 0x5408080bb013a 0xc52340298662 0x1a3c049845706de) (w 0x19c08080c101f6 0x1d344d3801500fa 0x29ec07d84568087 0x1f419881010182))) (q (q (w 0x10e5368043134e 0x27344ad80bf12ed 0x2402180610e9e 0xa602184770052) (w 0x14c6b583b900c5 0x29d402680691b96 0x87c11382210186 0x264468e8a690596)) (q (w 0x2adc4368a7f06a6 0x1bfc43b87f710f2 0x26d445c86e10c26 0x244fc806711f6) (w 0x29fc01e874f12ee 0x28e430986ff10da 0x4c45c86e10052 0x307447d40298012)))) (q (q (q (w 0x2adc00a80290e9e 0xd8430986ff10f2 0x22e437080131472 0x3b4c4bb40298012) (w 0x21e455b874f11f6 0x4c51c86130dfe 0x2445c86e10052 0xe9414280568053)) (q (w 0xa43a683710662 0xb7403288788087 0x4c51c874f11f6 0x22e4014833b0086) (w 0x114a009c0090e9a 0xcf41d2852506da 0xdbc56240298012 0x2419e80290a4a))) (q (q (w 0x84009874d002a 0xac4a840138026 0xdb400b884f0062 0x1a5c347839d084e) (w 0x1d3403c81af0072 0x237c009809f0a3a 0xac4e14017802a 0x28ec43782dd1bd6)) (q (w 0x34c0ef80f90b06 0x2fc47740298012 0x2401488e91c66 0x184c1af896a8053) (w 0x2594470895f1b66 0xe74213836d0052 0x6bc01c86970d1e 0x2403c8355013e))))) (q (q (q (q (w 0x1d3400a88b9002e 0x109c0c940178026 0x1e40d7800b0d2e 0x5c201850d013e) (w 0x1d340798015013e 0x4c01d800b8026 0x3a2005c00b0042 0x1042ba8087012e)) (q (w 0x11a40a18dd50b52 0x1ba009c06709de 0xaf4133815b000e 0x27413a8331056a) (w 0x112422a83f50096 0x40434781090772 0x2403e80bb0182 0x5e3a58a04800f))) (q (q (w 0x21e455b83611839 0x2402789cd1766 0x101c04d812e8053 0xa4018c1150012) (w 0x4c3a588fb13f2 0x5410280b1009e 0x2e2416e40138016 0x273447d897701a6)) (q (w 0x2c02780310e96 0x5410280130012 0x2c00a804f002e 0x274c2be88b48027) (w 0x41c03f85a9021e 0x17408484f3009e 0xcf41d280210112 0x543a5800903fa)))) (q (q (q (w 0xee027803e8073 0x13c0098039002d 0x23ba009c00b002a 0x31da00bc01d0402) (w 0x2e54399403983ba 0x1fa4162886d054e 0x25dc08c861307b2 0x1d2c4ad80c70092)) (q (w 0x129c47386e10062 0x54004800b009e 0x1bc11740318026 0x2dc084845504e6) (w 0x184010833d0202 0x54004807d0182 0x29fc2078272807f 0x1fa45cd886d043e))) (q (q (w 0x8644bb836106ea 0x1354010833d0076 0x8143a580490c26 0xfc3708015009e) (w 0x2c00980310012 0x2c00380608027 0x213c22a81f4800f 0x71c03d81390876)) (q (w 0x19b411c402180aa 0x46414b8cd106ea 0xdc010895107b2 0x33c4a089490c26) (w 0xb340db40218012 0xdd429a80391286 0x1ec4a7811f0356 0x341f281c70682)))))) (q (q (q (q (q (w 0x244a488a1128a 0x33441ba81b88063 0xf6408c8805042e 0x1c010803112a2) (w 0x21dc56387730fee 0x250416e886d10f2 0x184c0848055019e 0x1b844a4842d11be)) (q (w 0x2400a800b0026 0x1b043588092800f 0x10ec002838d0726 0x30400c810108aa) (w 0x54005801300fa 0x16ac34580ac800b 0x96400cc38f0726 0x50c010c04d1bd6))) (q (q (w 0x89c4e0803500ce 0x2adc59d8c6b043e 0x2654436887914fe 0x2c4162810904aa) (w 0xc6004835312fe 0x11546f5806d0115 0xe3c2d5836d06de 0x12bc258845b0ac6)) (q (w 0x29fc5ca860d0bea 0x2412a807b1386 0x2cec10f8020806b 0x19c0a180350f86) (w 0x270c08c830f1382 0x95445886e100f6 0x362010c009003a 0x115434b8695003e)))) (q (q (q (w 0x1bfc010801f8876 0x2c41a9897f0062 0x2400e81090dc2 0x54c19f80908043) (w 0x1c8408c8ea10c1a 0x7fc22a80328063 0x270421d8deb005a 0x270c1f2807b0272)) (q (w 0x3c3e18a7f0062 0x259412a801d0042 0x42400688e91162 0x3e004800b0026) (w 0x1b043588e4b0131 0xf9403d81390056 0x62010c009001a 0x134701825906ae))) (q (q (w 0x31ac4f780670286 0x6601084b311e2 0xb473f85630ff5 0x59c07b80e508ee) (w 0x38fc44d88570966 0x184c370801907b2 0x8c5ca87db0162 0x89c175835310da)) (q (w 0x87c01088e70442 0x42443c8ab705d2 0x6c2fe40198012 0x11c3dc80670e4a) (w 0x31ac0b3875512d6 0x257c65a83d90596 0x239c00c896d11c2 0x42439086e10042))))) (q (q (q (q (w 0x21045ca87db0c26 0x220400a83530046 0xf443b87f710de 0x89c10f886d14fe) (w 0x21e455b82e90442 0x5a00cc00906c2 0x2400688e707ca 0x2c400f8018802f)) (q (w 0x1b8430986ff002a 0x21ca00cc009002e 0x6e1f281390056 0x3534718853b1719) (w 0xf643aa804d0ef2 0x23c406180cb00ce 0x89c11088e511de 0x34747698a69043e))) (q (q (w 0x21dc3fb8879156e 0x184c37f886f017a 0x2672010c0090dc2 0xbc435482c9044e) (w 0xb2c06983d905d6 0x84470896112da 0xf443c8ab71082 0x184c37f886d14fe)) (q (w 0x4d2010c0090dc2 0x2f401083e51a4e 0x21e44378ab70032 0x3400786130dfe) (w 0x1400380170dc2 0x5400580130212 0x4c00580cf0012 0x442d80f6800b)))) (q (q (q (w 0x89c1108a0502ce 0x42478582cb0036 0x28840308029003e 0x234c0588017001a) (w 0x33e44c88977136a 0x184c4ad801306a6 0x21e455b886d0fb6 0x31c0d789cd05ba)) (q (w 0x6004800b000a 0x13c43c8b8712ed 0x184c06980150dfe 0x5c370804900a2) (w 0x2c00280c70026 0x33a000c0090002 0x600080130016 0xcf400a801f0749))) (q (q (w 0x2c000801303fa 0x40c16b81048003 0x26405a83b101fa 0x1d403980f10236) (w 0x16000833901c6 0x1baa003c02f0011 0x744c8824d17ae 0x23ec309834f0166)) (q (w 0x1b9c0008365139a 0xd944e6400b8012 0x1d2c005400d8002 0x3e1b289768017) (w 0x143a5800b0002 0x4e1cf801e8017 0x2fdc02f802705fd 0x4c03b83a50106))))))))) (q (q (q (w 0x1cc03a8337018a 0x543a780138002 0x110c00840178016 0x26423d80af012a) (w 0xc13383410126 0x14943ea836f140a 0xcdc03a80b3049a 0x54309836511f6)) (q (w 0x2c0008073001a 0x52001c009002e 0x3c00580030026 0xe0028001002e) (w 0x9434a80a100bd 0x2cc06280c9000e 0xcac0398075009a 0x1400a80010006))) (w 0x3245fb83a4800b 0x4001832b018a 0x1800506e2 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h28 h56 h58 h60 h64 h84 h88 h94 h96 h100 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444493 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3670,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z806,Z4142,Z806,Z806⟩,(R u37 Z1883 37),Z2639⟩,⟨⟨(R u71 Z320 71),Z3874,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1025,(R Z2140 u58 58),Z2843⟩,⟨⟨Z484,Z3962,Z484,Z484⟩,Z1341,(R u37 Z2281 37),Z3105⟩,⟨⟨Z626,Z4054,Z626,Z626⟩,(R u96 Z1581 96),Z2420,Z3385⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z869,(R Z4163 u56 56),Z869,Z869⟩,(R u37 Z1911 37),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z367 71),Z3903,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1102 u30 30),Z2167,(R u57 Z2923 57)⟩,⟨⟨Z519,Z3999,Z519,Z519⟩,Z1389,Z2333,Z3158⟩,⟨⟨(R Z677 u30 30),Z4086,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u96 Z1638 96),Z2474,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3784,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z904 84),(R u101 (R u71 Z1988 71) 101),Z2770⟩,⟨⟨Z436,Z3924,Z436,Z436⟩,(R Z1177 u88 88),Z2220,(R u121 Z2939 121)⟩,⟨⟨Z546,Z4017,Z546,Z546⟩,(R Z1468 u30 30),Z2361,(R Z3258 u128 128)⟩,⟨⟨(R u7 Z722 7),(R Z4105 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1727,(R u121 Z2519 121),Z3534⟩⟩,⟨⟨⟨Z247,Z3833,Z247,Z247⟩,(R u84 Z950 84),(R u57 Z2074 57),Z2796⟩,⟨⟨Z459,Z3943,Z459,Z459⟩,(R u121 Z1279 121),(R u60 Z2237 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z587,Z4036,Z587,Z587⟩,(R u96 (R u94 Z1537 94) 96),Z2381,Z3327⟩,⟨⟨(R Z782 u32 32),Z4122,(R Z782 u32 32),(R Z782 u32 32)⟩,(R Z1814 u100 100),Z2585,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z821 1),Z4147,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u101 Z1890 101),(R Z2644 u116 116)⟩,⟨⟨(R u71 Z330 71),Z3879,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1053,Z2145,Z2858⟩,⟨⟨Z489,Z3967,Z489,Z489⟩,(R Z1362 u28 28),(R u37 Z2294 37),(R u57 Z3118 57)⟩,⟨⟨Z641,Z4058,Z641,Z641⟩,(R u96 Z1585 96),Z2432,Z3401⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3755,(R u65 Z65 65),(R u65 Z65 65)⟩,Z882,(R u101 Z1934 101),(R u101 Z2732 101)⟩,⟨⟨(R u1 Z389 1),Z3907,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1125 u88 88),Z2183,(R u57 Z2927 57)⟩,⟨⟨Z525,Z4004,Z525,Z525⟩,Z1393,Z2340,(R u94 Z3204 94)⟩,⟨⟨(R u94 Z695 94),Z4090,(R u94 Z695 94),(R u94 Z695 94)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2484 u128 128),Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3791,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z910,Z2011,(R Z2776 u56 56)⟩,⟨⟨Z444,Z3928,Z444,Z444⟩,(R u57 Z1244 57),Z2224,(R u121 Z2943 121)⟩,⟨⟨(R Z569 u28 28),(R Z4022 u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1472 u30 30),Z2368,(R Z3262 u128 128)⟩,⟨⟨(R u71 Z739 71),(R Z4109 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1732,(R u121 Z2532 121),Z3568⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3841,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z998 84),(R u121 Z2093 121),Z2803⟩,⟨⟨Z469,(R Z3948 u100 100),Z469,Z469⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2241,(R u57 Z3011 57)⟩,⟨⟨Z593,Z4040,Z593,Z593⟩,(R u96 (R u94 Z1541 94) 96),Z2386,Z3334⟩,⟨⟨(R u96 Z790 96),Z4129,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1828,(R Z2590 u116 116),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4152,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 Z1896 101),Z2650⟩,⟨⟨(R u7 Z339 7),Z3883,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1073 u69 69),Z2154,(R (R Z2908 u88 88) u116 116)⟩,⟨⟨Z493,Z3971,Z493,Z493⟩,(R Z1366 u28 28),(R u101 Z2310 101),(R u121 Z3136 121)⟩,⟨⟨(R Z651 u69 69),Z4063,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1590,Z2457,Z3424⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z887 u20 20),(R u101 Z1939 101),(R u101 Z2740 101)⟩,⟨⟨(R u65 Z415 65),(R Z3915 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),Z2195,(R u121 Z2931 121)⟩,⟨⟨Z532,Z4008,Z532,Z532⟩,(R u96 (R u84 Z1425 84) 96),Z2346,(R u64 Z3221 64)⟩,⟨⟨Z700,(R Z4095 u56 56),Z700,Z700⟩,(R u101 (R u65 Z1692 65) 101),Z2488,Z3483⟩⟩,⟨⟨⟨Z156,Z3809,Z156,Z156⟩,Z932,Z2051,Z2784⟩,⟨⟨Z451,(R Z3932 u56 56),Z451,Z451⟩,(R u57 Z1253 57),(R u60 Z2229 60),(R u121 Z2978 121)⟩,⟨⟨Z573,Z4026,Z573,Z573⟩,(R u96 (R u94 Z1528 94) 96),Z2372,(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩,⟨⟨(R u71 Z748 71),Z4114,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1760 u100 100),Z2551,Z3574⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3860,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u84 Z1017 84) u88 88),(R u121 Z2106 121),(R Z2829 u56 56)⟩,⟨⟨Z476,Z3952,Z476,Z476⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2253,(R u57 Z3015 57)⟩,⟨⟨Z597,Z4044,Z597,Z597⟩,(R u94 Z1546 94),Z2406,Z3338⟩,⟨⟨Z797,Z4133,Z797,Z797⟩,Z1842,Z2594,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3721,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),Z4157,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u101 (R Z1904 u69 69) 101),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z344 7),Z3897,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1083,Z2161,(R u57 Z2919 57)⟩,⟨⟨Z503,Z3975,Z503,Z503⟩,Z1384,(R u101 Z2317 101),(R u121 Z3143 121)⟩,⟨⟨Z670,Z4081,Z670,Z670⟩,Z1598,Z2466,Z3432⟩⟩,⟨⟨⟨Z88,Z3778,Z88,Z88⟩,Z899,(R u37 (R u7 Z1962 7) 37),Z2753⟩,⟨⟨(R u65 Z424 65),Z3920,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1171 71),Z2207,(R u121 Z2935 121)⟩,⟨⟨Z541,Z4012,Z541,Z541⟩,(R u96 Z1432 96),Z2351,Z3252⟩,⟨⟨(R u7 Z714 7),Z4101,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1712,(R u57 Z2499 57),Z3500⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3823,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z944 84),(R Z2060 u100 100),Z2792⟩,⟨⟨Z455,Z3938,Z455,Z455⟩,(R u121 Z1271 121),(R u60 Z2233 60),(R u121 Z2982 121)⟩,⟨⟨Z579,(R Z4030 u56 56),Z579,Z579⟩,(R u94 Z1532 94),Z2377,Z3322⟩,⟨⟨Z758,Z4118,Z758,Z758⟩,Z1773,(R Z2565 u58 58),Z3579⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3864,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R u84 Z1021 84) u88 88) u116 116),Z2122,Z2836⟩,⟨⟨Z480,(R Z3956 u56 56),Z480,Z480⟩,(R u94 Z1331 94),(R (R Z2274 u100 100) u124 124),(R u121 Z3039 121)⟩,⟨⟨Z605,Z4049,Z605,Z605⟩,Z1565,Z2412,Z3352⟩,⟨⟨(R u96 Z801 96),Z4138,(R u96 Z801 96),(R u96 Z801 96)⟩,(R u37 Z1875 37),Z2615,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3674,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R Z4143 u56 56),Z811,Z811⟩,(R u37 Z1885 37),(R Z2641 u116 116)⟩,⟨⟨(R u71 Z321 71),Z3875,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1027,(R Z2141 u58 58),Z2847⟩,⟨⟨Z486,Z3963,Z486,Z486⟩,Z1353,(R u37 Z2285 37),(R u57 Z3110 57)⟩,⟨⟨Z629,Z4055,Z629,Z629⟩,(R u96 Z1582 96),Z2424,Z3386⟩⟩,⟨⟨⟨Z61,Z3752,Z61,Z61⟩,⟨Z871,(R Z4164 u56 56),Z871,Z871⟩,Z1931,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z369 71),Z3904,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u94 Z1111 94),Z2168,(R u57 Z2924 57)⟩,⟨⟨Z520,Z4000,Z520,Z520⟩,Z1390,Z2335,(R u64 Z3160 64)⟩,⟨⟨(R Z678 u30 30),Z4087,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u96 (R u94 Z1644 94) 96),Z2476,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3786,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z905 84),(R u101 (R u71 Z1997 71) 101),Z2771⟩,⟨⟨Z440,Z3925,Z440,Z440⟩,Z1235,Z2221,(R u121 Z2940 121)⟩,⟨⟨Z547,Z4018,Z547,Z547⟩,(R Z1469 u30 30),Z2362,(R Z3259 u128 128)⟩,⟨⟨(R u7 Z723 7),(R Z4106 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1728,(R u121 Z2523 121),Z3563⟩⟩,⟨⟨⟨Z261,Z3835,Z261,Z261⟩,(R u84 Z952 84),(R u57 Z2076 57),Z2797⟩,⟨⟨Z460,Z3944,Z460,Z460⟩,(R u121 Z1280 121),Z2238,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z588,Z4037,Z588,Z588⟩,(R u96 (R u94 Z1538 94) 96),Z2382,Z3328⟩,⟨⟨Z785,(R Z4124 u56 56),Z785,Z785⟩,Z1820,Z2586,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z4148,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 Z1891 101),(R Z2645 u116 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3880,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1062,Z2148,Z2888⟩,⟨⟨Z490,(R Z3968 u100 100),Z490,Z490⟩,(R Z1363 u28 28),Z2299,(R u57 Z3123 57)⟩,⟨⟨Z644,Z4059,Z644,Z644⟩,(R u96 Z1586 96),Z2434,Z3410⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,Z883,(R u101 Z1936 101),(R u101 Z2734 101)⟩,⟨⟨(R u1 Z392 1),Z3908,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1129,Z2191,(R u57 Z2928 57)⟩,⟨⟨Z526,(R Z4005 u100 100),Z526,Z526⟩,(R u96 Z1421 96),Z2341,(R Z3205 u128 128)⟩,⟨⟨Z696,Z4091,Z696,Z696⟩,(R u37 (R u1 Z1672 1) 37),(R Z2485 u128 128),Z3469⟩⟩,⟨⟨⟨Z141,Z3792,Z141,Z141⟩,Z915,Z2022,Z2780⟩,⟨⟨Z446,Z3929,Z446,Z446⟩,(R u57 Z1245 57),Z2225,(R u121 Z2944 121)⟩,⟨⟨(R Z570 u28 28),Z4023,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u94 Z1475 94),Z2369,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u71 Z740 71),(R (R Z4110 u56 56) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1737,Z2541,Z3569⟩⟩,⟨⟨⟨Z288,Z3854,Z288,Z288⟩,(R u84 Z999 84),(R u121 Z2096 121),Z2804⟩,⟨⟨Z470,Z3949,Z470,Z470⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u60 Z2242 60),(R u57 Z3012 57)⟩,⟨⟨Z594,Z4041,Z594,Z594⟩,(R u96 (R u94 Z1542 94) 96),Z2392,Z3335⟩,⟨⟨Z791,Z4130,Z791,Z791⟩,Z1831,(R Z2591 u116 116),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3715,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z4153,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 Z1898 101),(R u60 Z2655 60)⟩,⟨⟨(R u7 Z340 7),Z3890,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1075 u69 69),Z2155,(R (R Z2909 u88 88) u128 128)⟩,⟨⟨Z496,Z3972,Z496,Z496⟩,Z1367,(R u101 Z2311 101),(R u121 Z3137 121)⟩,⟨⟨Z652,Z4064,Z652,Z652⟩,Z1592,Z2462,Z3425⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z891 84),(R u101 Z1940 101),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z418 65),(R Z3916 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1149 7),Z2196,(R u121 Z2932 121)⟩,⟨⟨Z535,Z4009,Z535,Z535⟩,(R u96 Z1426 96),Z2347,Z3231⟩,⟨⟨(R u7 Z707 7),(R Z4096 u56 56),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3486⟩⟩,⟨⟨⟨Z159,Z3810,Z159,Z159⟩,Z935,Z2053,Z2788⟩,⟨⟨Z452,Z3935,Z452,Z452⟩,(R u57 Z1254 57),Z2230,(R u121 Z2979 121)⟩,⟨⟨Z574,Z4027,Z574,Z574⟩,(R u96 (R u94 Z1529 94) 96),Z2373,Z3317⟩,⟨⟨(R u71 Z749 71),Z4115,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1761 u100 100),Z2553,Z3575⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3861,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R (R u84 Z1018 84) u88 88) u116 116),(R u121 Z2109 121),(R Z2830 u56 56)⟩,⟨⟨Z477,Z3953,Z477,Z477⟩,(R u94 Z1319 94),Z2256,(R u121 Z3036 121)⟩,⟨⟨Z598,Z4045,Z598,Z598⟩,(R u94 Z1551 94),Z2408,Z3339⟩,⟨⟨(R u96 Z798 96),Z4134,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1843,Z2601,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R Z4158 u56 56),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1905,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z361 71),Z3898,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1095,Z2164,(R u57 Z2920 57)⟩,⟨⟨Z509,(R Z3976 u56 56),Z509,Z509⟩,Z1385,Z2325,(R u121 Z3144 121)⟩,⟨⟨(R Z673 u30 30),Z4083,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1605,Z2468,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z901 84),(R u37 (R u7 Z1971 7) 37),Z2758⟩,⟨⟨(R u65 Z427 65),Z3921,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1172 71),Z2217,(R u121 Z2936 121)⟩,⟨⟨Z543,(R Z4013 u56 56),Z543,Z543⟩,(R u84 Z1434 84),Z2356,Z3254⟩,⟨⟨(R u7 Z716 7),Z4102,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1723,(R u57 Z2503 57),Z3501⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3824,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z945 84),Z2064,Z2793⟩,⟨⟨Z456,Z3939,Z456,Z456⟩,(R u121 Z1274 121),Z2234,(R Z2998 u124 124)⟩,⟨⟨Z581,Z4032,Z581,Z581⟩,(R u94 Z1533 94),Z2378,Z3324⟩,⟨⟨Z759,Z4119,Z759,Z759⟩,Z1787,(R Z2566 u58 58),Z3589⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3866,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R u84 Z1022 84) u88 88) u116 116),Z2126,Z2837⟩,⟨⟨Z481,Z3958,Z481,Z481⟩,(R u94 Z1332 94),(R (R Z2275 u100 100) u124 124),(R u121 Z3040 121)⟩,⟨⟨Z609,Z4051,Z609,Z609⟩,Z1566,Z2414,Z3373⟩,⟨⟨Z802,Z4139,Z802,Z802⟩,(R u37 Z1876 37),Z2616,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z4145,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2642 u116 116)⟩,⟨⟨(R u71 Z327 71),Z3876,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1028,(R Z2143 u58 58),Z2850⟩,⟨⟨Z487,Z3964,Z487,Z487⟩,Z1355,(R u37 Z2290 37),(R u57 Z3111 57)⟩,⟨⟨Z632,Z4056,Z632,Z632⟩,(R u96 Z1583 96),Z2427,Z3388⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3753,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z873,Z4167,Z873,Z873⟩,(R u101 Z1932 101),Z2722⟩,⟨⟨(R Z386 u88 88),Z3905,(R Z386 u88 88),(R Z386 u88 88)⟩,(R u94 Z1119 94),Z2169,(R u57 Z2925 57)⟩,⟨⟨Z522,Z4001,Z522,Z522⟩,Z1391,Z2336,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u94 Z690 94),Z4088,(R u94 Z690 94),(R u94 Z690 94)⟩,(R (R u96 (R Z1657 u88 88) 96) u128 128),Z2479,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3787,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z906 84),(R u101 (R u71 Z1999 71) 101),Z2772⟩,⟨⟨Z441,Z3926,Z441,Z441⟩,(R u57 Z1239 57),Z2222,(R u121 Z2941 121)⟩,⟨⟨Z548,Z4020,Z548,Z548⟩,(R Z1470 u30 30),Z2366,(R Z3260 u128 128)⟩,⟨⟨(R u7 Z725 7),(R Z4107 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1729,(R u121 Z2525 121),Z3564⟩⟩,⟨⟨⟨Z264,Z3837,Z264,Z264⟩,Z956,(R u57 Z2080 57),Z2798⟩,⟨⟨Z462,Z3946,Z462,Z462⟩,Z1282,(R u60 Z2239 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z590,(R Z4038 u100 100),Z590,Z590⟩,(R u96 (R u94 Z1539 94) 96),Z2383,Z3331⟩,⟨⟨(R u96 Z787 96),(R Z4125 u56 56),(R u96 Z787 96),(R u96 Z787 96)⟩,Z1821,(R Z2588 u116 116),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z830 1),(R Z4149 u56 56),(R u1 Z830 1),(R u1 Z830 1)⟩,(R u101 Z1892 101),Z2646⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,(R Z1070 u69 69),Z2150,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z491,Z3969,Z491,Z491⟩,(R Z1364 u28 28),(R u101 Z2304 101),(R u57 Z3124 57)⟩,⟨⟨(R Z646 u69 69),Z4060,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u96 Z1588 96),Z2435,Z3412⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,Z884,(R u101 Z1937 101),(R u101 Z2736 101)⟩,⟨⟨(R u1 Z398 1),Z3913,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1141 7),Z2193,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z529,Z4006,Z529,Z529⟩,(R u84 Z1422 84),Z2342,Z3211⟩,⟨⟨(R u94 Z697 94),Z4092,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2486 u128 128),Z3471⟩⟩,⟨⟨⟨Z152,Z3801,Z152,Z152⟩,Z917,Z2024,Z2781⟩,⟨⟨Z447,Z3930,Z447,Z447⟩,(R u57 Z1248 57),(R u60 Z2226 60),(R u121 Z2945 121)⟩,⟨⟨(R Z571 u28 28),Z4024,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1499,Z2370,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R u71 Z742 71),(R Z4112 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1755,Z2542,Z3570⟩⟩,⟨⟨⟨Z289,Z3858,Z289,Z289⟩,(R u84 Z1004 84),(R u121 Z2100 121),Z2806⟩,⟨⟨Z472,Z3950,Z472,Z472⟩,(R (R Z1312 u28 28) u58 58),(R u60 Z2243 60),(R u57 Z3013 57)⟩,⟨⟨Z595,Z4042,Z595,Z595⟩,(R u94 Z1544 94),Z2401,Z3336⟩,⟨⟨(R u96 Z794 96),Z4131,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1834,Z2592,Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3716,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),(R Z4154 u56 56),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 Z1899 101),(R u60 Z2661 60)⟩,⟨⟨(R u7 Z341 7),Z3895,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1076,Z2156,(R (R (R Z2910 u88 88) u116 116) u128 128)⟩,⟨⟨Z497,Z3973,Z497,Z497⟩,Z1378,(R u101 Z2313 101),(R u121 Z3138 121)⟩,⟨⟨Z657,(R Z4079 u100 100),Z657,Z657⟩,Z1595,Z2463,Z3428⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z892 84),(R u101 Z1941 101),(R u101 Z2746 101)⟩,⟨⟨(R u65 Z421 65),Z3917,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1167 71),Z2201,(R u121 Z2933 121)⟩,⟨⟨Z538,Z4010,Z538,Z538⟩,(R u84 Z1428 84),Z2348,Z3237⟩,⟨⟨(R u7 Z710 7),Z4099,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2493 57),Z3488⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3820,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z938 u20 20),Z2057,Z2790⟩,⟨⟨Z453,Z3936,Z453,Z453⟩,(R u121 Z1265 121),(R u60 Z2231 60),(R u121 Z2980 121)⟩,⟨⟨Z576,Z4028,Z576,Z576⟩,(R u96 (R u94 Z1530 94) 96),Z2374,Z3319⟩,⟨⟨(R u71 Z751 71),Z4116,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1763,(R Z2562 u58 58),Z3577⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3862,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R u84 Z1019 84) u88 88) u116 116),Z2112,Z2833⟩,⟨⟨Z478,Z3954,Z478,Z478⟩,(R u94 Z1320 94),Z2262,(R u121 Z3037 121)⟩,⟨⟨Z599,(R Z4046 u56 56),Z599,Z599⟩,Z1553,Z2409,Z3341⟩,⟨⟨Z799,Z4135,Z799,Z799⟩,Z1844,Z2604,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3724,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,Z4160,Z859,Z859⟩,(R u37 Z1907 37),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z364 71),Z3901,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1100 u30 30),Z2165,(R u57 Z2921 57)⟩,⟨⟨Z512,Z3978,Z512,Z512⟩,Z1386,Z2329,(R u121 Z3149 121)⟩,⟨⟨(R Z675 u30 30),Z4084,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u96 (R u94 Z1633 94) 96),Z2470,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z902 84),(R u37 (R u7 Z1973 7) 37),Z2760⟩,⟨⟨(R u65 Z428 65),Z3922,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1174 71),Z2218,(R u121 Z2937 121)⟩,⟨⟨Z544,Z4015,Z544,Z544⟩,(R u96 (R u84 Z1437 84) 96),Z2358,Z3255⟩,⟨⟨(R u7 Z719 7),(R Z4103 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1724,Z2511,Z3505⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3825,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z947 84),(R u57 Z2067 57),Z2794⟩,⟨⟨Z457,Z3941,Z457,Z457⟩,(R u121 Z1276 121),(R u60 Z2235 60),Z2999⟩,⟨⟨Z583,Z4033,Z583,Z583⟩,(R u94 Z1535 94),Z2379,Z3325⟩,⟨⟨Z769,Z4120,Z769,Z769⟩,Z1788,(R Z2567 u58 58),Z3591⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3868,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1023,Z2135,Z2839⟩,⟨⟨Z482,Z3959,Z482,Z482⟩,(R u94 Z1333 94),Z2276,(R u121 Z3041 121)⟩,⟨⟨(R Z621 u5 5),Z4052,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1577 u32 32),Z2415,Z3382⟩,⟨⟨(R u96 Z803 96),Z4140,(R u96 Z803 96),(R u96 Z803 96)⟩,(R u37 Z1879 37),Z2618,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3706,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z4146,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 Z1889 101),(R Z2643 u116 116)⟩,⟨⟨(R u71 Z328 71),Z3877,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1032,Z2144,Z2855⟩,⟨⟨Z488,Z3966,Z488,Z488⟩,Z1358,(R u37 Z2291 37),(R u57 Z3112 57)⟩,⟨⟨Z638,Z4057,Z638,Z638⟩,(R u96 Z1584 96),Z2430,Z3390⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R u65 Z64 65),(R u65 Z64 65)⟩,Z881,(R u101 Z1933 101),(R u101 Z2729 101)⟩,⟨⟨Z387,Z3906,Z387,Z387⟩,(R u94 Z1122 94),Z2170,(R u57 Z2926 57)⟩,⟨⟨Z523,Z4003,Z523,Z523⟩,Z1392,Z2339,(R u94 Z3202 94)⟩,⟨⟨(R u94 Z694 94),Z4089,(R u94 Z694 94),(R u94 Z694 94)⟩,Z1659,(R Z2482 u128 128),Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z909,(R u101 (R u71 Z2000 71) 101),Z2773⟩,⟨⟨Z443,Z3927,Z443,Z443⟩,(R u57 Z1242 57),Z2223,(R u121 Z2942 121)⟩,⟨⟨Z557,Z4021,Z557,Z557⟩,(R Z1471 u30 30),Z2367,(R Z3261 u128 128)⟩,⟨⟨(R u71 Z736 71),(R Z4108 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1730,(R u121 Z2529 121),Z3566⟩⟩,⟨⟨⟨Z267,Z3840,Z267,Z267⟩,Z969,Z2086,Z2799⟩,⟨⟨Z467,Z3947,Z467,Z467⟩,Z1288,(R u60 Z2240 60),(R u57 Z3010 57)⟩,⟨⟨Z592,Z4039,Z592,Z592⟩,(R u96 (R u94 Z1540 94) 96),Z2385,Z3333⟩,⟨⟨Z788,Z4128,Z788,Z788⟩,Z1822,(R Z2589 u116 116),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z833,Z4151,Z833,Z833⟩,(R u101 Z1895 101),(R u60 Z2649 60)⟩,⟨⟨(R u7 Z335 7),Z3882,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1072 u69 69),Z2152,(R (R (R Z2907 u88 88) u116 116) u128 128)⟩,⟨⟨Z492,Z3970,Z492,Z492⟩,(R Z1365 u28 28),(R u101 Z2307 101),(R u121 Z3132 121)⟩,⟨⟨(R Z649 u69 69),(R Z4061 u56 56),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u96 Z1589 96),Z2439,Z3422⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z885 u20 20),(R u101 Z1938 101),(R u101 Z2738 101)⟩,⟨⟨Z410,Z3914,Z410,Z410⟩,(R u7 Z1146 7),Z2194,(R u121 Z2930 121)⟩,⟨⟨Z531,Z4007,Z531,Z531⟩,Z1423,Z2344,(R u64 Z3219 64)⟩,⟨⟨(R u94 Z698 94),Z4094,(R u94 Z698 94),(R u94 Z698 94)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2487 u128 128),Z3477⟩⟩,⟨⟨⟨Z154,Z3805,Z154,Z154⟩,Z928,Z2029,Z2783⟩,⟨⟨Z450,(R Z3931 u56 56),Z450,Z450⟩,(R u57 Z1251 57),Z2227,(R u121 Z2977 121)⟩,⟨⟨(R Z572 u28 28),Z4025,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u96 (R u94 Z1527 94) 96),Z2371,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R u71 Z745 71),(R Z4113 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1758,Z2544,Z3572⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3859,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1010 84),(R u121 Z2102 121),Z2819⟩,⟨⟨Z473,Z3951,Z473,Z473⟩,(R (R Z1313 u30 30) u58 58),Z2250,(R u57 Z3014 57)⟩,⟨⟨Z596,Z4043,Z596,Z596⟩,(R u94 Z1545 94),Z2404,Z3337⟩,⟨⟨(R u96 Z796 96),Z4132,(R u96 Z796 96),(R u96 Z796 96)⟩,Z1839,(R Z2593 u116 116),Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨(R u65 Z851 65),Z4156,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u101 Z1901 101),Z2700⟩,⟨⟨(R u7 Z343 7),Z3896,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1082,Z2158,(R (R (R Z2911 u88 88) u116 116) u128 128)⟩,⟨⟨Z499,Z3974,Z499,Z499⟩,Z1379,(R u101 Z2316 101),(R u121 Z3142 121)⟩,⟨⟨Z659,(R Z4080 u100 100),Z659,Z659⟩,Z1597,Z2465,Z3430⟩⟩,⟨⟨⟨Z87,Z3776,Z87,Z87⟩,(R u84 Z894 84),Z1957,Z2748⟩,⟨⟨(R u65 Z422 65),Z3919,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1169 71),Z2203,(R u121 Z2934 121)⟩,⟨⟨Z540,Z4011,Z540,Z540⟩,(R u96 (R u84 Z1431 84) 96),Z2349,Z3251⟩,⟨⟨(R u7 Z713 7),Z4100,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2497 57),Z3491⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3821,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z940 u20 20),(R Z2059 u100 100),Z2791⟩,⟨⟨Z454,Z3937,Z454,Z454⟩,(R u121 Z1270 121),Z2232,(R u121 Z2981 121)⟩,⟨⟨Z577,Z4029,Z577,Z577⟩,(R u94 Z1531 94),Z2376,Z3321⟩,⟨⟨Z754,Z4117,Z754,Z754⟩,Z1765,(R Z2563 u58 58),Z3578⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3863,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u84 Z1020 84) u116 116),Z2117,Z2834⟩,⟨⟨Z479,Z3955,Z479,Z479⟩,(R u94 Z1326 94),(R (R Z2273 u100 100) u124 124),(R u121 Z3038 121)⟩,⟨⟨Z602,Z4048,Z602,Z602⟩,Z1564,Z2411,Z3351⟩,⟨⟨(R u96 Z800 96),(R Z4136 u56 56),(R u96 Z800 96),(R u96 Z800 96)⟩,(R u37 Z1873 37),Z2610,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,Z4161,Z864,Z864⟩,(R u37 Z1910 37),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z365 71),Z3902,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1101 u30 30),Z2166,(R u57 Z2922 57)⟩,⟨⟨Z515,Z3979,Z515,Z515⟩,Z1388,Z2330,(R u121 Z3150 121)⟩,⟨⟨(R Z676 u30 30),Z4085,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u96 (R u94 Z1635 94) 96),Z2472,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z903 84),(R u37 (R u7 Z1974 7) 37),Z2762⟩,⟨⟨(R u65 Z430 65),Z3923,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1175 71),Z2219,(R u121 Z2938 121)⟩,⟨⟨Z545,Z4016,Z545,Z545⟩,Z1447,Z2359,Z3257⟩,⟨⟨(R u7 Z720 7),(R Z4104 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1726,(R u121 Z2516 121),Z3506⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3830,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u84 Z948 84),(R u57 Z2070 57),Z2795⟩,⟨⟨Z458,Z3942,Z458,Z458⟩,(R u121 Z1277 121),Z2236,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z585,Z4034,Z585,Z585⟩,(R u94 Z1536 94),Z2380,Z3326⟩,⟨⟨Z771,Z4121,Z771,Z771⟩,(R Z1813 u100 100),Z2574,Z3593⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3873,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1024,(R Z2138 u58 58),Z2841⟩,⟨⟨Z483,Z3961,Z483,Z483⟩,Z1338,(R u37 Z2278 37),(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨⟨(R Z625 u5 5),(R Z4053 u100 100),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u96 Z1580 96),Z2418,Z3384⟩,⟨⟨(R u96 Z804 96),Z4141,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u37 Z1880 37),Z2619,Z3666⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
