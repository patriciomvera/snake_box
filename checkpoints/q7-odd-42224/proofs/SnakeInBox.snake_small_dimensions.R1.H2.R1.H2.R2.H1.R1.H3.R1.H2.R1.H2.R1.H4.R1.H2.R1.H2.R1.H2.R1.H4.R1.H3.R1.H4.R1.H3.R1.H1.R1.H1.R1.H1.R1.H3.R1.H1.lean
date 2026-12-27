import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2266235 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3440955) (lf 286725) (lf 286725)) (lf 106113677893785) (lf 12953510047) (lf 108203214782563847118798886)) (node (node (lf 774704907479523460) (lf 3506533) (lf 774704907479523460) (lf 774704907479523460)) (lf 1035927981531652258) (lf 128106595147973) (lf 69826572574767)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 8707709976289488437388) (lf 1008921229187940496) (lf 8523833403)) (node (lf 981871590655615122) (lf 3959840787) (lf 1008927827197264028) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (lf 87650737709102135901454371) (lf 35738221944865) (lf 62129454243913)) (node (node (lf 2214731785) (lf 3211631) (lf 2214731785) (lf 2214731785)) (lf 101716705222823) (lf 181426532859980) (lf 1144046262788374702)) (node (lf 118208171548823) (lf 16040452263) (lf 186923151294484) (lf 14093884496544902529118)) (node (lf 8117288054694580748428) (lf 11437512780695877238806) (lf 140202833862815) (lf 3244315))) (node (node (node (lf 40134926016521) (lf 3342673) (lf 40134926016521) (lf 40134926016521)) (lf 335909) (lf 106115557105825) (lf 7449976939)) (node (node (lf 14027202705) (lf 3252619) (lf 14027202705) (lf 14027202705)) (lf 58827831877675) (lf 14027432133) (lf 13577312604388730732592)) (node (lf 1261021641035644936) (lf 62126769446953) (lf 123709622509721) (lf 1157564758318907584)) (node (lf 10671579287) (lf 11585104750433446215706) (lf 1585320401457250336) (lf 3326247))) (node (node (node (lf 1155085) (lf 3211615) (lf 1155085) (lf 1155085)) (lf 56628540153895) (lf 56630687899719) (lf 62129722466349)) (node (node (lf 172051) (lf 102265050841116) (lf 172051) (lf 172051)) (lf 1417261) (lf 53331750363153) (lf 1007715)) (node (lf 7969822190145161576584) (lf 132504104607917) (lf 1810525) (lf 3522821)) (node (lf 35736342732817) (lf 11658630518499585654812) (lf 7181492323) (lf 3309873)))) (node (node (node (node (lf 1335429) (lf 3326269) (lf 1335429) (lf 1335429)) (lf 123708011454621) (lf 12550856879) (lf 131407277777095)) (node (node (lf 253969) (lf 3424615) (lf 253969) (lf 253969)) (lf 26940786663433) (lf 128107668906183) (lf 13503521126143666995246)) (node (node (lf 30238650343447) (lf 1638472) (lf 30238650343447) (lf 30238650343447)) (lf 7449485359) (lf 745555) (lf 2105565)) (node (lf 18143888236557) (lf 169328817618980) (lf 69825498701911) (lf 3490067))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (lf 93469629776035) (lf 1441187618913386528) (lf 7584161833)) (node (node (lf 5436088337) (lf 3342703) (lf 5436088337) (lf 5436088337)) (lf 128105521225897) (lf 15705260236) (lf 62129856946257)) (node (lf 118209782145171) (lf 35737416622125) (lf 12618104422856248672278) (lf 17114718431)) (node (lf 8117414157133615890572) (lf 101167352037526) (lf 1144037465621479582) (lf 3440925))) (node (node (node (lf 9740205152083120300036) (lf 3473749) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 303109) (lf 5167980613) (lf 7181459499)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (lf 10994736874783114616866) (lf 14832738501) (lf 132507057856721)) (node (lf 119307280507029) (lf 91882494582086001678942224) (lf 123159866687640) (lf 3227907)) (node (lf 14966579351) (lf 103366643761306) (lf 123710025212065) (lf 3457321))) (node (node (node (lf 24740957888517) (lf 3342687) (lf 24740957888517) (lf 24740957888517)) (lf 10846928735012546469922) (lf 127008023060679) (lf 132507057873069)) (node (node (lf 1677893637) (lf 139648446742556) (lf 1677893637) (lf 1677893637)) (lf 90673421238059478307651620) (lf 12396716473473078755344) (lf 811059)) (node (lf 32437539397651) (lf 132503030800529) (lf 6510321741) (lf 3227913)) (node (lf 53328528744465) (lf 12685107373) (lf 7046996005) (lf 3424565)))) (node (node (node (node (lf 872488965) (lf 3440961) (lf 872488965) (lf 872488965)) (lf 123708011454609) (lf 17114292383) (lf 1071984270166769830)) (node (node (lf 1302673) (lf 3359083) (lf 1302673) (lf 1302673)) (lf 10920940892388331929636) (lf 128107668971721) (lf 132507192090799)) (node (node (lf 47832446984211) (lf 1835104) (lf 47832446984211) (lf 47832446984211)) (lf 11142328842871013457958) (lf 6241804357) (lf 140753327849660)) (node (lf 85837127663780156267462668) (lf 169328817504276) (lf 69825364418591) (lf 3326231))) (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (lf 2751766563) (lf 12953559217) (lf 132506789404841)) (node (node (lf 10805715085) (lf 3457393) (lf 10805715085) (lf 10805715085)) (lf 8560081976655523119240) (lf 7315529805) (lf 62129856716849)) (node (lf 963870386419859607) (lf 62126769446959) (lf 122609976533143) (lf 17249067201)) (node (lf 6375612447) (lf 106115288604825) (lf 53332690051153) (lf 3522847))) (node (node (node (lf 92919001325701) (lf 3408215) (lf 92919001325701) (lf 92919001325701)) (lf 92370051022980) (lf 5167947781) (lf 16040943787)) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (lf 102815948431523) (lf 14832738445) (lf 8892402629997261095088)) (node (lf 88520954912905) (lf 132503030849709) (lf 6376104027) (lf 3293443)) (node (lf 35736342749213) (lf 35738222026781) (lf 8302034753247350751392) (lf 3244331))) (node (node (node (lf 9887797112474236461060) (lf 3473761) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127004935774371) (lf 1646665) (lf 132507057627309)) (node (node (lf 237589) (lf 131952938975276) (lf 237589) (lf 237589)) (lf 130304812884139) (lf 132506252353741) (lf 8523800663)) (node (lf 10404368998033204142098) (lf 450611) (lf 12839366271999406604316) (lf 3195149)) (node (lf 87046200935750735069642768) (lf 12953559197) (lf 1603338648525766692) (lf 3359031)))) (node (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (lf 2885984291) (lf 1144019870952046750) (lf 1908841)) (node (node (lf 1187857) (lf 3195245) (lf 1187857) (lf 1187857)) (lf 97318121824421) (lf 8560262138234951729288) (lf 140203773485287)) (node (node (lf 10256777044239291965458) (lf 139654083887216) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11745452199) (lf 186923151409220) (lf 1720444884832141422)) (node (lf 121506572230797) (lf 1396180759362289702) (lf 140202833862875) (lf 3473689))) (node (node (node (lf 40133852209157) (lf 3440973) (lf 40133852209157) (lf 40133852209157)) (lf 3020234789) (lf 17248559289) (lf 131957033582760)) (node (node (lf 11879456905) (lf 3359091) (lf 11879456905) (lf 11879456905)) (lf 1400875) (lf 7315628109) (lf 13577312605488510992432)) (node (lf 13745439023113) (lf 35737416605713) (lf 118761685827734) (lf 17248952545)) (node (lf 10551960966121102983190) (lf 105565532782744) (lf 1585320401457348688) (lf 3211559))) (node (node (node (lf 110512261177481) (lf 3539287) (lf 110512261177481) (lf 110512261177481)) (lf 30239321546787) (lf 13691846853) (lf 62129722712109)) (node (node (lf 1677893651) (lf 3539327) (lf 1677893651) (lf 1677893651)) (lf 837765199746654370) (lf 53331750395977) (lf 1007735)) (node (lf 6789122479188201341064) (lf 106114751766697) (lf 14967087323) (lf 3424517)) (node (lf 53330676293663) (lf 4362575917) (lf 9445746396616225063072) (lf 3522861))) (node (node (node (lf 95118293082253) (lf 3375461) (lf 95118293082253) (lf 95118293082253)) (lf 100617059360931) (lf 99135754491495030974873608) (lf 62129856929895)) (node (node (lf 85772108734610) (lf 105565599039546) (lf 85772108734610) (lf 85772108734610)) (lf 6936768500368374268044) (lf 123709085524113) (lf 7986667575)) (node (lf 102814874558611) (lf 3959873587) (lf 15101305037) (lf 3211535)) (node (lf 106113677910169) (lf 12953542831) (lf 57731273252903) (lf 3506487))))) (node (node (node (node (node (lf 286739) (lf 3473723) (lf 286739) (lf 286739)) (lf 123705863938201) (lf 17114341559) (lf 108202919607636519910162470)) (node (node (lf 918820095555379332) (lf 3539301) (lf 918820095555379332) (lf 918820095555379332)) (lf 1384489) (lf 119311039013063) (lf 69826438324327)) (node (node (lf 17044108140563) (lf 1572928) (lf 17044108140563) (lf 17044108140563)) (lf 1433647) (lf 1080978823225868432) (lf 8255266875)) (node (lf 981886983952629915) (lf 4094058533) (lf 1826911) (lf 3375377))) (node (node (node (lf 11074084997) (lf 3375433) (lf 11074084997) (lf 11074084997)) (lf 11208532131) (lf 1441187618913386528) (lf 62129454243881)) (node (node (lf 3288473609) (lf 3260783) (lf 3288473609) (lf 3288473609)) (lf 128104984289447) (lf 1794253) (lf 1144046262788341934)) (node (lf 118209782161559) (lf 1958063) (lf 1761367) (lf 141304358887647)) (node (lf 8117414157133615939732) (lf 12416639143) (lf 140202699612375) (lf 3277083))) (node (node (node (lf 40134926082057) (lf 3375445) (lf 40134926082057) (lf 40134926082057)) (lf 2751766533) (lf 9445602263833815416992) (lf 7315742763)) (node (node (lf 7674638256168252833928) (lf 3277175) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32438747488291) (lf 14832771277) (lf 132507192107241)) (node (lf 1261025489527668744) (lf 62125695639569) (lf 119311441666201) (lf 3162371)) (node (lf 1302683) (lf 11585104749883086422042) (lf 1585320401323032608) (lf 3375401))) (node (node (node (lf 24740152582149) (lf 3244383) (lf 24740152582149) (lf 24740152582149)) (lf 30239724199971) (lf 179226167279687) (lf 7315497005)) (node (node (lf 15944596496389) (lf 105563585773596) (lf 15944596496389) (lf 15944596496389)) (lf 59926672416811) (lf 62128917192721) (lf 1007699)) (node (lf 7969822190145161560200) (lf 132503030833297) (lf 6510321755) (lf 3547567)) (node (lf 53328528777233) (lf 106115557187757) (lf 6913024035) (lf 3326257)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (lf 106113677861009) (lf 12550856863) (lf 131407143297191)) (node (node (lf 385041) (lf 3457383) (lf 385041) (lf 385041)) (lf 57727112241161) (lf 128106595147913) (lf 13503584176538450182190)) (node (node (lf 47830836387863) (lf 131955757547606) (lf 47830836387863) (lf 47830836387863)) (lf 3154468903) (lf 679955) (lf 2105533)) (node (lf 51129505521691) (lf 169328817618964) (lf 53332690001951) (lf 3211543))) (node (node (node (lf 13221601413) (lf 3490121) (lf 13221601413) (lf 13221601413)) (lf 1351717) (lf 175926222913568) (lf 7047028777)) (node (node (lf 5436219409) (lf 3375473) (lf 5436219409) (lf 5436219409)) (lf 128105521160329) (lf 1679437) (lf 62129856946225)) (node (lf 118209782210711) (lf 62125695688749) (lf 12618104419007622332438) (lf 140754603065566)) (node (lf 1302559) (lf 106115288719529) (lf 1144037465621446814) (lf 3490077))) (node (node (node (lf 84122371432581) (lf 3490133) (lf 84122371432581) (lf 84122371432581)) (lf 95119098552483) (lf 598085) (lf 109412288176133265261609002)) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (lf 10994736881380318601250) (lf 15906480325) (lf 132507057660081)) (node (lf 119307817394327) (lf 91882494649641645491191824) (lf 119311374549144) (lf 3252619)) (node (lf 1826975) (lf 1548349) (lf 123710025179345) (lf 3506473))) (node (node (node (lf 42333143932933) (lf 3375457) (lf 42333143932933) (lf 42333143932933)) (lf 10847144907794660253730) (lf 14362935495) (lf 15906726061)) (node (node (lf 204821) (lf 1376296) (lf 204821) (lf 204821)) (lf 90673421184014633310388236) (lf 123709085556937) (lf 679987)) (node (lf 50031738724379) (lf 132504104607889) (lf 6510321693) (lf 3293449)) (node (lf 53330676293657) (lf 12685107357) (lf 7315431461) (lf 3473717)))) (node (node (node (node (lf 2483101701) (lf 3473729) (lf 2483101701) (lf 2483101701)) (lf 8264866511433774596240) (lf 17114259631) (lf 127558852591782)) (node (node (lf 1433745) (lf 3441003) (lf 1433745) (lf 1433745)) (lf 89464347790445215167578120) (lf 8560262142083443769540) (lf 140203907735783)) (node (node (lf 47832447049751) (lf 139653010145376) (lf 47832447049751) (lf 47832447049751)) (lf 11879702695) (lf 6241804309) (lf 2089087)) (node (lf 85837127663781805736230924) (lf 1499191) (lf 12913153249393756520478) (lf 3375385))) (node (node (node (lf 7231862348606289805445) (lf 3260747) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3020202019) (lf 12953559201) (lf 128108608430249)) (node (node (lf 11879456909) (lf 3482023) (lf 11879456909) (lf 11879456909)) (lf 8560118005452542083208) (lf 6241755205) (lf 62129722499121)) (node (lf 963870386419851410) (lf 35737416605737) (lf 122060287959238) (lf 141304358904033)) (node (lf 2080595991) (lf 105565532897448) (lf 53332690051105) (lf 3178785))) (node (node (node (lf 110511187370117) (lf 3424599) (lf 110511187370117) (lf 110511187370117)) (lf 94569074278532) (lf 5167947781) (lf 130857723322538)) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (lf 129204227498147) (lf 15906480269) (lf 9445818464107209818288)) (node (lf 119309428007061) (lf 106114751783081) (lf 6241869851) (lf 3326211)) (node (lf 53328528793629) (lf 4094124077) (lf 9445746397716005191840) (lf 3309867))) (node (node (node (lf 9887797121270329483268) (lf 3490145) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 100617059377319) (lf 44535120453641) (lf 15906480301)) (node (node (lf 172037) (lf 1409068) (lf 172037) (lf 172037)) (lf 130303739125901) (lf 123709085556881) (lf 8523800631)) (node (lf 87421711769747) (lf 483379) (lf 15101305051) (lf 3244301)) (node (lf 88521357631641) (lf 12684992669) (lf 1603340847549022244) (lf 3408183)))) (node (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (lf 6644080675) (lf 1144019870683611294) (lf 7584161895)) (node (node (lf 1140957193) (lf 3244397) (lf 1140957193) (lf 1140957193)) (lf 101716168335525) (lf 8560262142083443769480) (lf 140203773485231)) (node (node (lf 100615582834835) (lf 2080894) (lf 100615582834835) (lf 100615582834835)) (lf 1433771) (lf 186923151409172) (lf 1720444884832141406)) (node (lf 103914386137229) (lf 1396180759362289686) (lf 123710025195679) (lf 3490073))) (node (node (node (lf 40134925950981) (lf 3490125) (lf 40134925950981) (lf 40134925950981)) (lf 24741763391493) (lf 17248559281) (lf 128108541313192)) (node (node (lf 14026940553) (lf 3391859) (lf 14026940553) (lf 14026940553)) (lf 32438747504683) (lf 6241755149) (lf 111225344864161882050265136)) (node (lf 18143619768329) (lf 62126769446957) (lf 999917878962077846) (lf 17248952513)) (node (lf 10805829783) (lf 11584825526706189451290) (lf 12986944728738600452128) (lf 3227943))) (node (node (node (lf 110512261243017) (lf 3359067) (lf 110512261243017) (lf 110512261243017)) (lf 56627600613411) (lf 13423386756) (lf 7315742765)) (node (node (lf 1677893651) (lf 1245208) (lf 1677893651) (lf 1677893651)) (lf 1053937981860438178) (lf 62128917192781) (lf 974947)) (node (lf 7969714099905612644488) (lf 97318390276241) (lf 14832853147) (lf 3449251)) (node (lf 18143888220177) (lf 4362575901) (lf 843875) (lf 3359023))) (node (node (node (lf 95118293049477) (lf 3391845) (lf 95118293049477) (lf 95118293049477)) (lf 127005875298467) (lf 12101532526851584983048) (lf 69826572574827)) (node (node (lf 83572884127876) (lf 123157785346106) (lf 83572884127876) (lf 83572884127876)) (lf 8707709976289488486564) (lf 132505178546321) (lf 13798732086115580952630)) (node (lf 120407060603027) (lf 3691405347) (lf 123709890863261) (lf 3244303)) (node (lf 123705863954585) (lf 12953542815) (lf 61029808365639) (lf 3522871))))) (node (node (node (node (node (lf 141839281831940) (lf 3522875) (lf 141839281831940) (lf 141839281831940)) (lf 106113677893777) (lf 17114341551) (lf 108203214755541699262988326)) (node (node (lf 918828891648401540) (lf 3359079) (lf 918828891648401540) (lf 918828891648401540)) (lf 22542605918217) (lf 128107132035271) (lf 69826438324271)) (node (node (lf 30238247673875) (lf 139650862661696) (lf 30238247673875) (lf 30238247673875)) (lf 3288719403) (lf 1080987069898653840) (lf 8255135803)) (node (lf 981886983952621714) (lf 4093943829) (lf 53332690034775) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3408201) (lf 13221568645) (lf 13221568645)) (lf 11476967587) (lf 175926223011888) (lf 57731273269289)) (node (node (lf 5435957257) (lf 3285391) (lf 5435957257) (lf 5435957257)) (lf 101716168335497) (lf 1925325) (lf 1144045712696983726)) (node (lf 100615985488019) (lf 1450033) (lf 52232641372183) (lf 17249067247)) (node (lf 8117414157133615939724) (lf 12416639127) (lf 140202699579551) (lf 3326235))) (node (node (node (lf 9740061028098951421956) (lf 3391829) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 368677) (lf 1613893) (lf 7449960547)) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (lf 58827831894059) (lf 15906513101) (lf 132507192107217)) (node (lf 84122774184073) (lf 62126769446929) (lf 123709622395033) (lf 3187075)) (node (lf 14966579355) (lf 12685107371) (lf 123710025212121) (lf 3408169))) (node (node (node (lf 24740957921293) (lf 3277151) (lf 24740957921293) (lf 24740957921293)) (lf 56628540137507) (lf 179227241021511) (lf 13429734148749316948012)) (node (node (lf 1946361877) (lf 131951865233436) (lf 1946361877) (lf 1946361877)) (lf 59927477755949) (lf 12396644407632368042000) (lf 1007667)) (node (lf 1269787) (lf 106114751733905) (lf 53332555816989) (lf 3178761)) (node (lf 53330676293661) (lf 12953559227) (lf 7047241797) (lf 3375413)))) (node (node (node (node (lf 10872832132) (lf 3375425) (lf 10872832132) (lf 10872832132)) (lf 123705863905425) (lf 17114292407) (lf 130857454854342)) (node (node (lf 385055) (lf 3506535) (lf 385055) (lf 385055)) (lf 57727112224777) (lf 128107668906181) (lf 132507192090855)) (node (node (lf 47832447000599) (lf 1753174) (lf 47832447000599) (lf 47832447000599)) (lf 7449468971) (lf 6107619411) (lf 1941725)) (node (lf 85837127537679366701088780) (lf 169328146415636) (lf 69825498701855) (lf 3227927))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (lf 24741763391523) (lf 1441187618913386528) (lf 62129453998121)) (node (node (lf 82209907429036952849055752) (lf 3408241) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 6789194545579406164104) (lf 5436448837) (lf 62129856913489)) (node (lf 819742003801809042) (lf 35737416622121) (lf 12618104422856248573974) (lf 17249067249)) (node (lf 2214846491) (lf 106115288719513) (lf 1144036915530088606) (lf 3522845))) (node (node (node (lf 92918464454789) (lf 3539285) (lf 92918464454789) (lf 92918464454789)) (lf 95119098552453) (lf 4899512325) (lf 16040960235)) (node (node (lf 82814444134824463330082835) (lf 3359103) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102816082665643) (lf 13758931085) (lf 9445818464107210014928)) (node (lf 101715094462601) (lf 97318524526761) (lf 123159866572952) (lf 3260675)) (node (lf 1318945) (lf 4362575931) (lf 123709890961617) (lf 3522857))) (node (node (node (lf 42334217674757) (lf 3408225) (lf 42334217674757) (lf 42334217674757)) (lf 10847144912193109418018) (lf 15436677319) (lf 16175177933)) (node (node (lf 1946329093) (lf 102266124582956) (lf 1946329093) (lf 1946329093)) (lf 90673421238059478307602444) (lf 132505178579145) (lf 13651140118577370775602)) (node (lf 50029859659795) (lf 7084346957107568115856) (lf 53332555702301) (lf 3326217)) (node (lf 53330676293649) (lf 106115557073053) (lf 1603340847951921220) (lf 3506485)))) (node (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (lf 1335331) (lf 17114259615) (lf 1071984270166769830)) (node (node (lf 1433759) (lf 3506539) (lf 1433759) (lf 1433759)) (lf 10920940888539839889416) (lf 7969930299079227113608) (lf 132507192058031)) (node (node (lf 10256632915856673923090) (lf 1884262) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1450159) (lf 5570600981) (lf 69827243663455)) (node (lf 121506572230805) (lf 65424633159703) (lf 12913288357382577635358) (lf 3408153))) (node (node (node (lf 1122313) (lf 3293515) (lf 1122313) (lf 1122313)) (lf 3020202019) (lf 12953526449) (lf 132506789159081)) (node (node (lf 14026940557) (lf 3506545) (lf 14026940557) (lf 14026940557)) (lf 8560118009301034123400) (lf 7315497029) (lf 62129454063665)) (node (lf 1253401) (lf 26941055115281) (lf 999917878962077846) (lf 141304358904001)) (node (lf 6375596059) (lf 105565532897432) (lf 53332689952801) (lf 3359011))) (node (node (node (lf 92919001391241) (lf 3473751) (lf 92919001391241) (lf 92919001391241)) (lf 94569275629700) (lf 565253) (lf 1941613)) (node (node (lf 84672462880915) (lf 3473791) (lf 84672462880915) (lf 84672462880915)) (lf 129205167038635) (lf 8707854109071898083468) (lf 9445818464106941382832)) (node (lf 119309428072601) (lf 132503030849705) (lf 6376087579) (lf 3350935)) (node (lf 35736342749209) (lf 4094124061) (lf 9445746397716005126304) (lf 3440941))) (node (node (node (lf 86321394720901) (lf 3514795) (lf 86321394720901) (lf 86321394720901)) (lf 127005338443943) (lf 12101532530700077023300) (lf 1080994218401956012)) (node (node (lf 86321931657363) (lf 102266795671606) (lf 86321931657363) (lf 86321931657363)) (lf 103915460010125) (lf 132505178579089) (lf 7986798679)) (node (lf 102815008792731) (lf 417827) (lf 123709890977949) (lf 3293453)) (node (lf 106113677910173) (lf 864795044787617948) (lf 1603340847951675428) (lf 3424567)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3227975) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2886000675) (lf 1144016572148727966) (lf 7047274569)) (node (node (lf 2214731789) (lf 3309933) (lf 2214731789) (lf 2214731789)) (lf 92919941079177) (lf 8560262142083443753096) (lf 140203773452463)) (node (lf 118207768879251) (lf 16040452267) (lf 186922480205844) (lf 1720444884832075870)) (node (lf 121506572181645) (lf 11437512780695877238806) (lf 140202833862871) (lf 3522841))) (node (node (node (lf 22541666230281) (lf 3178833) (lf 22541666230281) (lf 22541666230281)) (lf 3020234789) (lf 17248559265) (lf 131957033337000)) (node (node (lf 11879587985) (lf 3424627) (lf 11879587985) (lf 11879587985)) (lf 32438613270563) (lf 7315496973) (lf 13577312605488510795824)) (node (lf 10330320810210796666888) (lf 62125695672337) (lf 122060220711062) (lf 17248821441)) (node (lf 1319071) (lf 11585104750433446281258) (lf 1585320401457348640) (lf 3260711))) (node (node (node (lf 756688309946753156) (lf 3391835) (lf 756688309946753156) (lf 756688309946753156)) (lf 30239724216359) (lf 13691822212) (lf 7584194637)) (node (node (lf 1946329107) (lf 139648178307096) (lf 1946329107) (lf 1946329107)) (lf 1053944579064430763) (lf 53331750395921) (lf 974931)) (node (lf 7969822190145161576596) (lf 132503030833321) (lf 14967070875) (lf 3482023)) (node (lf 35736342732825) (lf 35738221912093) (lf 876643) (lf 3178801))) (node (node (node (lf 112710479093893) (lf 3424613) (lf 112710479093893) (lf 112710479093893)) (lf 819750800968704162) (lf 12101532530700077006856) (lf 69826572574823)) (node (node (lf 85771907383428) (lf 131953878499386) (lf 85771907383428) (lf 85771907383428)) (lf 8707709976289488486540) (lf 132506252353681) (lf 8523833451)) (node (lf 120409073885339) (lf 3691405331) (lf 15101304989) (lf 3260687)) (node (lf 123708011454623) (lf 17114341563) (lf 61029808136231) (lf 3359035))))) (node (node (node (node (node (lf 1204357) (lf 3244349) (lf 1204357) (lf 1204357)) (lf 123705863938193) (lf 17114341535) (lf 108203214782563847118569510)) (node (node (lf 918828892453707908) (lf 3408231) (lf 918828892453707908) (lf 918828892453707908)) (lf 57727112241189) (lf 114912455614601) (lf 69826438291503)) (node (node (lf 47830433718291) (lf 131954818023496) (lf 47830433718291) (lf 47830433718291)) (lf 3288719399) (lf 712787) (lf 2105581)) (node (lf 1286173) (lf 1387141673934684180) (lf 69825498701915) (lf 3358995))) (node (node (node (lf 10000375941) (lf 3424585) (lf 10000375941) (lf 10000375941)) (lf 11476983971) (lf 175926223011872) (lf 7584161865)) (node (node (lf 3288604689) (lf 3309935) (lf 3288604689) (lf 3288604689)) (lf 128105521160357) (lf 1925339) (lf 1974385)) (node (lf 118208171532435) (lf 26941189365801) (lf 12618104422856248672326) (lf 17249067231)) (node (lf 8117414155484147122316) (lf 12282290327) (lf 1008928926708973726) (lf 3391773))) (node (node (node (lf 9740205143287027277828) (lf 3424597) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 3020201989) (lf 5167980613) (lf 7449960491)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (lf 58827831861283) (lf 14027432077) (lf 132507192107185)) (node (lf 101715094462613) (lf 91880723694654925561987088) (lf 123159866687688) (lf 3195139)) (node (lf 1302679) (lf 12550758555) (lf 123710025212113) (lf 3424553))) (node (node (node (lf 42334217707533) (lf 3318163) (lf 42334217707533) (lf 42334217707533)) (lf 56628540203047) (lf 179227241136199) (lf 16175177963)) (node (node (lf 1946361877) (lf 1277980) (lf 1946361877) (lf 1946361877)) (lf 90671650296583557193433100) (lf 12396716465226405969936) (lf 811091)) (node (lf 32437673631771) (lf 132504104607913) (lf 6241869853) (lf 3211529)) (node (lf 35736342700049) (lf 103916399599773) (lf 6644342821) (lf 3391797)))) (node (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (lf 123708011454617) (lf 17114292399) (lf 130857454854310)) (node (node (lf 148437157003280) (lf 3539303) (lf 148437157003280) (lf 148437157003280)) (lf 57727649128457) (lf 119310502109321) (lf 140203907735787)) (node (node (lf 30238650327059) (lf 131956428636256) (lf 30238650327059) (lf 30238650327059)) (lf 7449468967) (lf 5839151123) (lf 1941693)) (node (lf 85837127663781805736280084) (lf 1387141673934684180) (lf 69825364451415) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3195211) (lf 13221666949) (lf 13221666949)) (lf 2751766563) (lf 12953559225) (lf 132506789404873)) (node (node (lf 9731940489) (lf 3441009) (lf 9731940489) (lf 9731940489)) (lf 8560118009301034123428) (lf 6241787981) (lf 62129856913457)) (node (lf 963857191877664914) (lf 62125695688745) (lf 122610110881991) (lf 17249067233)) (node (lf 2214846487) (lf 101717107875993) (lf 1843297) (lf 3440927))) (node (node (node (lf 110510650499205) (lf 3359063) (lf 110510650499205) (lf 110510650499205)) (lf 94569275629730) (lf 630853) (lf 15906726059)) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (lf 129204361732267) (lf 15906611405) (lf 9445818464107210014896)) (node (lf 119307280507017) (lf 106114751783085) (lf 1794139) (lf 3285391)) (node (lf 18144022470681) (lf 35738222026797) (lf 9445746397716005191888) (lf 3195179))) (node (node (node (lf 42334217805837) (lf 3440993) (lf 42334217805837) (lf 42334217805837)) (lf 100616656707747) (lf 15436792007) (lf 16175177901)) (node (node (lf 1946329093) (lf 105564659515436) (lf 1946329093) (lf 1946329093)) (lf 130303739125925) (lf 114912724066449) (lf 8523800679)) (node (lf 50031738740763) (lf 8855301943827497287824) (lf 6241755165) (lf 3178765)) (node (lf 87045020344130017658339344) (lf 12953559213) (lf 1603340847951921188) (lf 3522869)))) (node (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (lf 2617548835) (lf 864793395251757214) (lf 130857387475110)) (node (node (lf 11678236816) (lf 3178861) (lf 11678236816) (lf 11678236816)) (lf 10920940892388331913224) (lf 8560226109437932765320) (lf 140203907735727)) (node (node (lf 10256777031044749778962) (lf 1966192) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16040468655) (lf 6241689621) (lf 14093884496544902529118)) (node (lf 103914386186381) (lf 1396146124410372118) (lf 123710025195735) (lf 3424537))) (node (node (node (lf 22541666164741) (lf 3342667) (lf 22541666164741) (lf 22541666164741)) (lf 303139) (lf 12953526433) (lf 131957033582792)) (node (node (lf 10805715081) (lf 3539313) (lf 10805715081) (lf 10805715081)) (lf 8560118009301034107016) (lf 5167947789) (lf 13577312605488510992464)) (node (lf 18143619768341) (lf 62125695672361) (lf 122060287959190) (lf 141304358772929)) (node (lf 6375596055) (lf 101717040758936) (lf 53332555735073) (lf 3522851))) (node (node (node (lf 110511187435657) (lf 3490135) (lf 110511187435657) (lf 110511187435657)) (lf 1368103) (lf 112713432342661) (lf 7584194667)) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (lf 129205167022243) (lf 1712209) (lf 9445818463007429755056)) (node (lf 119309428007049) (lf 132504104607919) (lf 104576584825608357357961242) (lf 3416479)) (node (lf 53328528793625) (lf 33539064438813) (lf 9445746397715736690848) (lf 3457325))) (node (node (node (lf 95117487743109) (lf 3539297) (lf 95117487743109) (lf 95117487743109)) (lf 127005875314855) (lf 12101424440460528091144) (lf 1957999)) (node (node (lf 86321931657349) (lf 1490998) (lf 86321931657349) (lf 86321931657349)) (lf 130303739076749) (lf 132506252353737) (lf 7986798647)) (node (lf 120407194837147) (lf 417811) (lf 14832853149) (lf 3162383)) (node (lf 123705863954589) (lf 12953542839) (lf 1892455) (lf 3473719)))) (node (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (lf 6644097059) (lf 1581121) (lf 7047274537)) (node (node (lf 3288473613) (lf 3162479) (lf 3288473613) (lf 3288473613)) (lf 128104447402149) (lf 876635) (lf 1080995317913796782)) (node (lf 100615985504407) (lf 1433767) (lf 1531274456344330260) (lf 1720444884563640414)) (node (lf 6936696433977169445004) (lf 1396180759362191382) (lf 123710025162911) (lf 3195163))) (node (node (node (lf 40133852274697) (lf 3293521) (lf 40133852274697) (lf 40133852274697)) (lf 2751766533) (lf 106115557171377) (lf 1925227)) (node (node (lf 14027071633) (lf 3539315) (lf 14027071633) (lf 14027071633)) (lf 58826892337187) (lf 100344827939109294114897932) (lf 13577312605488242360368)) (node (lf 1261025489527685140) (lf 35737416572945) (lf 123709622509769) (lf 141303419248833)) (node (lf 14966595743) (lf 11585104750433446281242) (lf 12986944728738600452128) (lf 3309863))) (node (node (node (lf 900803498022609028) (lf 3277149) (lf 900803498022609028) (lf 900803498022609028)) (lf 56628003282983) (lf 1630279) (lf 7584194605)) (node (node (lf 1946329107) (lf 94568469331996) (lf 1946329107) (lf 1946329107)) (lf 1053944579064422562) (lf 62128917192777) (lf 974899)) (node (lf 7969822186296669536392) (lf 106114751766673) (lf 122060556427418) (lf 3514795)) (node (lf 53328528777241) (lf 4094009373) (lf 811043) (lf 3211569))) (node (node (node (lf 112711552966797) (lf 3457381) (lf 112711552966797) (lf 112711552966797)) (lf 1035923583082487970) (lf 119310502125765) (lf 62129856897071)) (node (node (lf 85772108734596) (lf 1523770) (lf 85772108734596) (lf 85772108734596)) (lf 8707709974640019669132) (lf 1080987069898653896) (lf 8523833435)) (node (lf 120409073868947) (lf 3959840803) (lf 14832738461) (lf 3293455)) (node (lf 88521223381137) (lf 12953510063) (lf 108203214782563847118798918) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p2266235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b5e20083ff012d2b561b8895895a70d941a94ad18826105404b4acf89f2175a566c12302c12b2e02a80c295931b8c28c4ac78dba146a562c5070a552b0e36f86dd15452b060808536957f040455ec5830a6d2aee32882da9573092c16882f8956f092c13882d104512ad613a86950c1d2ace1b48ab180b20ad2557c6930c5e183a286c50d0b0a149a555c07915552ab64f589f9155707fc0d44743918e1d0c0024aa9860e0e62553c3070d712a9602d82b48ed323043b449a78d261832429c9a710a52a8e1c58aa192ca146a54fc4d1010520de41b84a0953b25242134a9b81d62a5254cc2410c520a5a54bc5db0c3e28d453585ee952b050c4b4838a95270dcc1e6838a95230ea418f87e8951f141c225851d10fe17b2546c6e30a352a2e0848105127d2a2612089ba94d3112c5344a87871a2a16375851a8f93160c29e47a98f521f22541c10d0df20e6a540c4610c0929fe1af834f012d0d1e1a3892b9256023a3cec1df0b851e5e46287968ec71d8c3ce47798ef2023a53ec969028529ee2308a798bb617fa53bc93d071d07160e281848ebb1d743e44a758ce6291a3e3c8c50f8d294e0738a5294e725f42e14a7189be170a537c129075129b61e88966906320c4250496783ba109a422c967108929ae43d87c494d3176c2f64a67824614e2532c5b3027d298e22586270be929860f5813e9483034c5204a5f81e229762b58a5494b7182c24b4a598be21b9c28e4a578896264252ac44b0a41294e0ef8a518086050a527c22b07192936075851c89a70fc4100871109a606a2525c3670dad292631a86d690670f3c212474f89421d3c4194a4780fe0c02522c25d0731290e18c822705bd29060e081848f3721d43cd49458752040409f8423128a1e5a51fc67708be185a51dc3d3147528f61f482d505fd28ee1b9895892c307ec4b04a3982460ea251bc6f704c20e6251ac61f04c20a424b5c6e50dbe25aa519c2610c4a0a52427c0eb07210956467884e849f093c0048254946306fc05e8096945f16743954a2d824214da515c68f1453199c3664a278d1a1832512c5970a65233646688cf0fc90d561aa8096944709dc3094a2188d2183250fc531092928761b58357012d20b627d80968e8b1d1441684a09437048c4e04a198cfa162438e4a1786e60f341c44a158bb617ba509c39b073204441338a1184ca24fa507c8c90e8d28361a28a0b89c61b02504c46f0c6611aa503c64d06461a82502c0a3014210aa322c6410c8a17b2501c1c50aba16a2500c5070a5127fe23d80a508e91c7e075838b0dd6147238ec71f0db21c724fec701077927ee36f86e50e3527e603c89ea93ef1b8437289f58be227ce49e8388908f231442349f186b227624f7c6f3073527b61a682ac93d71024205809693d30c7c15a49e78cfa1ada4f2c4690a79278e4d786c08f5720bc250475f8ebe1eaa4f0c3cd0845277e2078411012d27763f7838e93b7092c11449d984960ab24ebc2d107911d563c884a10eaa20da4dac3f9136927562c4871a93a70f244e1c1bd1385274620688fe939f13ac2ec49cd89ee15142ec48ed87b20f3447649cb880a101c04b49c9856a088c15b49c792ca14724e2c965071d270e18d80968f4f232c3d349a593360e423f3c35d13491d5e1c887e70eae203c216481f914a207a4e0c4690a71252e4a58604937f06f422149bd84de0ea24ddc371071926e649e85f0936f0dc41cc49b587f6025a43fc87f116621224d9c3150fd306f404b47a98eba1faa3adc56b03261ea43ad87e9108e0e3c375851e8f5b1d8c3d647d791661f5a1a9c353012d26c636085f5135f22b443dc8cb10f526b615b82b50446094a4d5c49b0932130422e49a98ad625ea4d3c75b10dd269633786d6934711a430949a18f1623243cf499f8fd223143ea497b8b8624064bd884491df23bc1ac835d120123be477836711e126761ed8999070e266e496880e93330f6c211499791921f3a4cac4f70935264e1d889029323141c28e498f85da17cc3ea887d918a21f24c6c54312191ef645287bc92d725ac212498b8e2e26264bc886a930f251c3e14985827e1fc63f888cf0f25260e04784a10ef22324417498182ca03524bfc10101a925f640a887390ea21ca4bdc8cb10d925ae38c896b1199222646288888ff71d8c3fd4979919e23324bbc1c101a604b24bac5890b7925ce46987f5918a1fd24b8c52912df234c4b6c8c510a525ae467880c8fdf1d8c3f749698fce259e465879492cb212c3f6496384560ada4b0c20d012d22e645c86ec92bf023c0248777118e1d924aec0790601256e4108781811e1d543c0495984720e224abc07901852556122838892a707f4108809692a30da402a82b4929f09041c4484b8ebe212a112c30105fa089416f494d89fa175244bc8970cc9252e43c8885919e22124a4c80d128f233c3f84945918a20424a1c193031e01a44a0c16902ce24fe002808f0e8e23243bc47738326063c03981690ee61d2e00287498e961d2249ec7eb127722cc43f493986e20e2a40bc763102d24de2128519101e24d64658844926702440498416926300142508749118220c2497c75b0fd124b646587e692571ddc46387dc92530f9c1e382fc924f081c0fb8096924b1ca436949238c6209dc15a49218896146248fc2670cfe18022b6c4db0ada170a48ec33b0849) (q (ReplayFast.packedGroup 6 0xf0a146c0eb06f21954120838d0fd61d7449d8b46847703ac1bc87e5027309041c641378b0e16344c1406d807a07a40a140678e021bcc1bc83d701ce077c2b58ac7143e04fc465814280c70cdc1bc870116821bcc146894712f227bc1cc871b0e32041412c85870cf6018c06b80e9026e04e40d48b290ea601842718837015a15a443885c280c727bc0828063165208ec0364063866e00f40f484e302861e64056806700c624c2036c9ef02122ca43c08037106e136c2b4806d08a21d4425f428d866e0de43808b410de60a3406b80db01d206a40d1806102ca1ddc3f987ff07860af416087530e961fc23bbc9ef165204dc09c84e30eed1fc63fb87f511a61c6c2c3858d106e1d6426d803d03d202b2146c8ab0f260cdc1bc870116821bcc588823b045a2d2c0f48b2915161fd43f888d3051a1c6c2da86c08087010c3168296958f15ac0ef8b410de61e4c421886b158e15b42de85c30fea161c46987190cf6163427189829697050c09f803d15152c46455887910861f0c31483790e022d043798b470bea17bc3fa844f0dce234c28d871b0ac616342d88b1092830af42f18782819b142c08280cc870f0de407283870fd61f5c3f287fd05da0ba40328069057a2a2c42d86d912820efa5a4c33500ca0bb24a1cb3701d6077c2b5894290771bcc4db825d13de04240828379146e2a0c380871307a627f41df82c10d1220ec2aa88650f46164c0b88ac78b5e077c5634b478c5217d422a8b29007a0d0c14b4b458a16146a5a1c55502e12d06379825d0d020e6459fc9730e31250e3f6875f0fca1ff40c7819302ce05ac032806f0f02250c41b82bd0e060ef259ec8db11fe03ac1e68a93125a203c5368833084a109c47388f3068207ac1f98917122219bc39c8710967700a40064b39901e24b44ac4b3781d60e2a59ac65f14c5229e380871907860c34323c647011e229c3444b338f6e1e62598c10113dd2cbe26d8982962718ac5894b2d800a1f4c1644b2b82e2268408b4833866620ca594c6f306f227bc4648398964f27044844ac781ce050c09f8037007a2c9c2b588c9158e0e62593c913117e232612e88c8964b158c2ca4b1b8aaa1d2250fc3790f261e544a387fd0f4e0e6445e819304b201944a148cf857624fa465c03d006e0de44a387fd073222f4464c25915151fc60a087f113dd231e19b86c0918b256c23348c386761b02460c23d052d22fe3798398917b0de412e82bb07321b641de41c18d321832069c1c101a604ca45dc3e700f20be2459c3e712b922c634c8652914b0b44125826f0451228e1b8885b0716227e49687f29133165c2af4895943e1742449c05709f6030a448c37506ee1d2a445c04d018521d61af89b490cf177445c485d8bbe22e242dc371073505fe0bf800c90af0bf433484a890171be458d475390161d4a404c80b10111f8e40587e28f83202c3e047a590161e923c8c80b0f211db6405876c8943219c250408f90ce023a002c867000920fe433883e8eeb219c3ba476b90ce1daa3a6c8a50e9920ee45288a28f7723043dd478d91821e3240ec8c110391eae46487aa8e8f23243a34839919222623b8c8c90ee11d8646387609033231c44f4221903208820dcc8190371007640c801c8f9b20643e647d990321f623dac8c50f691d464628750904f231441347b191961ec23c3c8cb0f0d1ffe46587fe8f0b21d43c2477b90ea1dea41ac87510ad20ae43a882a815b22cc0564829916622c23edc8b311151ede45988288f13233c3c44557919e155a188c8cf06211e0e4678782819b233c06646fb91861bea376c8bf0dd91ed645e86ec8f6322ec376464b9126192a3d7c8950c951e26448864a8aaf216c2ab478790ba155a25fc839097d1e1641d84be894320d425043118fb60c42110c7b704411e0e3da822083731ec40dc477f8f5e06e2066c78701991dee3c480cc815b1e1405647778f0602b2047c77f011d1d863bb808e8eb31dec047401d8ec200723a8c759003900163a880048e9b1d3400247538ea60012509c6f51425250e1eb894296470f9c556475b81e21d6a269c57f09a5247e37b891e956718d45594a3d8cd628f2515c72d145527be1bc89ee956b18c455a4abb863a2aea590c4f9012d2c7e33e8b1d8bb6180258dc507021a14a258cc78f0efb1df40474a0f822e0014507878a8e8f1d1c0024b17809a0ab258ac7ff11962342589c44b08f52c4635b86c10cf60d0c4c14b0f85a60bea402c81910091ff646787fc936702f44d94b0d8dd217ba585c5ef16131ba41c64b078b3a13dc582c53f0b9d22e646788b886a30d8c1a8809692af038449f482f80ae255a3d0c2d304511d260b880050e921e823e7c4a10d1220bc46488a08f3f160c299400391921e7c3e7817100060b22542ca850715133e26784d105f92c0e34b86d29603048c29a4aff80b6058a57ec4c3099e1b4a57dc5150a311ece3d9808e95f319dc30b41ef811e07bc3d9c777118e1eca155c2ab09292bde26b86770d7d14ee234853a8efb22943be4af586e228da4abc4fb12ad2bce03c819e95e319c43694aef8c5e1a4c36a4aed8762110a575c4690a652ba61c687a905212b9e0e380d48a2b1b9c28a85f095cb047429b4ae38a0e146a570c6d50dae133c32684a895bf00b407e4add838e025a56dc5590a652b6626484c309250d4e22181c706a5) (ReplayFast.packedGroup 6 0x1b0435c84db10e12e163808b838d021c625c0c51d08aa1d1a5bfcb8f0bea113c3d5406380c623aa5b6c6770c1d2da63da88d2969b095c57c4a5381d619661e68b6c8adb197441844e587de2dba031c06311b623fc47b80eb06e6196427289170ada246c52983cb071624b4407840312062da40758b8494a70dcc388866f048223cc1c6892d101e100c41989028adb139448b865906e6236c07588f70e02294c5a683cb071624b4407856d12062da61998a6d16a323cc1f988e6969b0c9407587110caa19bc12088f3071a0ccc3f287ed0fd6240c4bc884b1276110c05683a312122dfc5ad891494a7139448b865906e6236c0758b4d07960e2c496880f14a610944814a5391b615b6075837307960e2c48b828d11e608e42b689110fd624ec3f6884b0fca25e4380891701d602b448484f70baa17642c1853f16a224322b6c3f111ce03ac1e5838b0fda21cc425875f0f3615b40368a531652077c2b585890b1a142c09f81931706170a5a6c70106e603ac38886550cde199c336824111e612a41c683d30a9e1f943f5877b0ffa1f5c47382ed00c206940b283be89cb236c07584e5170e240a272c8f709ca1d56201891a8adb03ac1e583f10716239c3f681df16991396353865906e6236c07588f70e261c042b6891109ca0c9419b88f307de1c4422186550cd60ffc56b83a304821a841c687e50fd625e449d879914c62454484860f0c2e13e45c044e586e603ac3aa83cb07de0fc41c588f311ce1fac11c875d0086139241fc67d0dde1c5a272c38b0fd620a449d87d7047218a432f85f50bde1b045a484e48eab0dcc07587110caa0904314838d0fd61d7449d88291532010c2fa85ef0d8200f4272c44f0bb6177c5c484e5107e1efa2b6c7010e261a9c32c837311b603ac47b856d064a0cdc47983ef0e22110c33583ff07460904350838d0fca1fb43f58979109624ec3cc87f1015a2454486890908d2185a2b6c8db06e603ac3aa83cb07de0fc41c588f311ce15b43f6475591b619641b980eb0e2219541208629071a1fb43f5884b127629645c98b8f0bde113c41b85db0bbe1f045c4465991b603ac5c589170e761ce44818b69122115b60ef856b0f361d7c42588730ada04fc0c7851b1726059c0b485070ef6046432c87549717236c5c588f6972f034407d4b8b81d62e1c481873d12221cc448d8373048218a41c687e50fda1fac4bc879b109621cc49d806d14b2113c5c98b8b065e2e3c41b81370f02075c5cac5c10d621c725c7c6570bba17ba5c5c38d0fda1e6c03687eb10521f944bc862915d22e2c12b883717222e3c080813e972714242b1851a972310e41d44b8f83ae1e043408b8d8d7e16d438e4b8b8cf6195c35c4b89871a1fac41486b915d20c3c1364b87879a0d045c2ca93125a203c2124b7f8c5e2dfa5c1c06f09ce04643c888409703122423485d1121a160c5a84b7f8c1e184c33b84690e322df6378890c96f705942c1855e96f300d40a14b778e5e24425bac99b07112dce2f8888311021fbc425838d0dd629323bdc239109e1fac3eb87ed16920bb4174806f00d21dea5b8c2ed05d201c416087450edd2dbe221840114fd1dee0758373057a0aec1608831106e1d2c3c0850b02d2040c3bd4b6d96ca2a4a5b5c44b109624ec52c4b6995260f345b3c1eb16cb266c2134b63901a2d864bc871c96bf20744488463071a17fc5aec7db0fd51d5e11c875696b7176c30f85ee96b3139c3a2883c96af17c45aac87b10492d4e44185f096a31bc438d4b4f847a17ba097c3a9038e033c0974b4d8ad621cc2de4b4784aa1e4a59ec9af0d7122d643988b49653039c2b5851a96230c7c13f4ac78e021fc2532c7010f3128be22285f0943f0384079893093ab1c5c4b7852693630cdc32f84df1361255e22585f092871d4c465c5630ad220da45ec1ed045e08fc4ab48718cf61eaa41dc45f08e91fc637889d48f331bbc33e87188eef1d6440e8464870f043428387e50fda09543cd884b070d1d6e2ed86048ea304041cb43879016299428d40ad8c56112c52c406391fe2cf446d890306f20e4c03180ad12361d6c4798387122e1d441e583f111ce28ec3f289470ffa2a0c51b88bd121a24544a18693145e24421c3c3930eb623cc46d83370eee0f2c1f888e7047228ec3f289470ffa22f432f83868eef0e4c3ad88f3066e236c1bc87110caa090431480eb07a628ec4e58ae90fd6026412e82590eba24ec54c85ef006e1b6c54588a28eb70fbc1db844306be272a056c8db0de61c040568917051a23cc51d87e50fda251c3fe89790f36212c38d883b0e311d4638886670cda12a41db8443143a11460e181cb0abd0a361f7823b8cde1c42056c6f311b602b4479833701d60f4c51d88a30fca1fac465875d153102b61bc83ef0e220904075828d00d7227c1c640678caa1c42031c8db12060de4398873d0e76246c48889170de61c045a080eb00d6019c51d88e70fca1fb41f8806312f21e6c32c86610e3601b409b406b81d60de43808b410de608ec4a387fd12f227bc4db871b0e32041412c85870cf601ac01e834303d2138c03687510f2a1e6449680ad071a12f400b893080d7161c37989b704b227bc08481050e020de45948137097e08fc035845107aa077c3ad47518686138c03687950f3224b4414838d050e1b0225fc08f0efa1f4c3d182c902e2))) (q (q (ReplayFast.packedGroup 6 0x864182893e99cf1df43d1898302e21c0c1df4ce581ee01f40d04a5183d62942671c60f0912185a162c831058a1d62670c68d0c2d337e13d83a899bb05740108160961b2c341c74025804a117263dc62b18f517462d685d099b7001c005825099b3316c2dc4cd78682109261cc4610de2162461c86e10dce275266ac66d0cce12a230ac63308d218525e0c6e31782157a669c31b063e08a2668c3d7077d333e068855e961f19a45874285850a0e7206cc24106ee03641c64ccd8a3a332e37385ec999317ac5e185090a3915962b285870b79331e13b83a8998b095c1564cc382360ea2660c4df0b712f7e2ee8bde997f19f43004cbd86ca2b5a65dc5650b0e16e265ccc95143a10144164b09961217c265bc257056132d61d7811f02c106ee1d78277056a058c0af81bb06a932ce3dd875899630c241838600995f09dc1d78a3881bb08dc12488910e8e03741c54cad87121ba42f84cab846e1d2a654c0f114ad329e12085f4994b1a4c64b4c9b840a326a651c68d14413286346860e993f117c62b4c9d86ba291a64dc1f5012d20b65778c951059326605180a50d812bb61008aec992f1674399872a992b1a4c0e5872a8143029405085c0992728dc13086e90c0132461b88388991f0d743674c8d84ba096449f4285850a0502645c59d0a65262638d89890b7932260a08c8781b603a43a34b3f8de6184c30682570cee2cfc4db4b558bda2d5423a4c858b1616144c14c838fb62122640c1010751300e2c18c0298ff03940ee8a7d94fa0e4263ecb0d071131ee2258b7298f30d0463bc62904820a4263ac9c7072131ce340867b130531c6010802d056531be26f862113cd193e126807b06020be432782de97f32fe423e4c6d905611f2635cc3f10d931a6063811494f3186c377867d14f12c7e30d8b1e94f71bc433e8a7a98cf04040e6816098cb137c2e04985930a216a620cc41177d318e264845c98c31e6437085fe98bf1ac459786fd0e3121c6408886f115e234c215871d0fe207640f686810cf61bfc4c18871165e12e42dc4c478ff21fd441a88d3188d240648085bc92e30ea408089710e3931763b0876f00e104ce067813298b7240428c4c4f8dfa313a62cc6810e39315e283852698ab0cc4215456d8cae15b2629c10102c1314633e87990e3a1bf409b4c4f8dfe260a626c6ff0e2d2cbe2718b2e92c7258c2f84c4b821a2a0c375852898931b9c2f943178dae1b3418b86a496b709045ad4c478a521b8c3f84a1f8ac615a450f48558c3a176c42a4c4589be18b435f4c4383ca03c42168c4193360e2a35cc65f0d71253e1b8894e987f24d428d4c3d81e624fa61dc1eb08552156428885510f61edc3ed85f108f60a143024c398bfe2234444883511a6149c61bc6e3180103fe4b28a5481f303e400380fe986b0814619c365088514b62da852c986315ac617c5070a36149c616c93510a130ae0758387151130a641a87ec984f212c3fc4c2581d6228a611c87f0a312dce0758b72984322e43f24c1f83be04fa602c4611809010e1a080429807300c3954c1d83b2109a60dc16102be07fc07e4c1992ca0e2a60bc1eb1535305627684d4981b112c3158a5510fe17d216dc31905b50056124838c8027004c00a8c0c97fb2a0c5fe880a98231bcc0788c1085b7089c16d435586d20d52609c0e703ba0f6c09f871f0f2930461ed88a2981f112c2ed86f508c22a3c4c88843109222143db85ff0d5211d238fc92d126a1c7a5b9c24116e61ba43738c0d938e0e32605c463103a20c25b9c24116e5256e30085ff04be256c2314c0989ee1272590c5d30bb216845904c078dca1c625f8c65b17e10b5e16b8228952f08f419b865f152d301637b8625180a1ba43738a3717fa149a602c6f704c21814447888d0ff620d451b86eb0a4d2bc61b184f515e1300e33b85fe98031bc42c48716908b1474422814097ff17b437385188f4b0efc06583bd077e190c0b887a5106d2ff641a87f89317262c2dc4bfb825227025fcc7b710912fde0b381cf031d25ce1bc8a3712e629925fac16b173925761af895c97e7142c28e4bf18bba2d3a5f7c1af036e16f25f5cbeb084d0e061c0850b0f612fb6187830905212fae0d683be97d30c243e74be78bba17b2522c37914892f961bc810907352f8e373860497c31a3c3954bdf9062177c3a54b839706260a5eec9970ef12f6e3178bd984f6183a5ebc67b0e312f560d983be8463177c1184bd38cf217fa5e8c22d04b20a425e7c39911920e6a5e6c1e70eb12f2e01b8243052d2f2637187030e0a2f1e3a7883696ff2e3c5bf865d0f552f1613682909787197432b85eb106e1d4c28580db0a392f062c1871a977f07ac2134bbd86820f342124bbb866a0a5a5dcc03d03b6050a5dbc4f70ba92ed6059844297670dcc59b4231846217ba5d8c1e30b8521c6360887109c61de25d7cba30a362eb63a7857092271cc439e8912921f1cbc396890e97570cbc35f86c1061e17ac148485d906e1d4c1bf885c90bf136c2b485b88e9f146c259851c8ae31d3c42f857097531d1c3dc45578a1205ac2b38ba30aad2e9e196842497371c045cc8b9b027d2e960ea81b7027d2e8e28485510a352e860758a92973f162408c4b9d8a12158c2c3855697371c040db871a973306c438d4b8786fe2e1a5c5c7011713163438d4b878462177c28a88b890e3) (ReplayFast.packedGroup 6 0x205c2158427064a0f6c1ec88e711e62adc3378dbd1b7f22cc4f54dbd8dbe08ac126838d001a035c6cb4dbb889629326dcc3cd084d311e2c48c469b6f29a44d786b69b6b03c45494db3888a125a48ec3d912392ec62718bb09b6320241f04daf8ea620826d6c10d184936ae23085269b5301ec0d34da7902e10926d2c4af13052c7e1308b1e81db03b41c84cb3996609b26d1c6e3107d25a60a0896915113686113827c92d70f644b58b390849367e3a386811ad536762be83eb0e21366e2c487f113f61b841c685170be1366644887589b2f05e41d280d49b2b07b43c04d93849a35826c8c24d004e0c0245fc379117d0a5612082949297176c230894b14d1363e1b888be9b1b27cc2f74d8b866608e41744d8984822d6c49e8a169b0709044f98b5a9b0315fc6bac5770951278e31384df13c535c61ec83711a3a09144f94b3d8cbe347430d8b3c9ad3344c67dc409012d2f66531862710fa22bc26f86b6946b35a467c4987933624e21cfc98714690e5e1cf86df072d275e54488f686df35d44eb885706dd2afe3148d6916b5174643d8b5a89031ba436d839888b7251c4bc8d51157e1c6a1b7c2d11ae20f9c17e8875122e240c1f382d11ae20bf443a82ff04960c541b780c101720f240e189b30012275c19282230456002c6c181a90e22035c07d88eb0c52120420d87411236174431c86a3122a194c2ed84a909aa111422d85f10a8a126c43c845f19f5174648d85d10c7a24245ec8613089619dc23581230a8214dc2c1871d11b223443f7887b161117462a28a1b0ba11206004840d0e4a360447b84a906e21354574845b04c2245430784810c2d360e1f382d11ae20bf443a82ff04960c541b780990792070c0b283250456275c10a85610afa15fc25486530cee18fc47589110c52360448d841b0d46360c3e187e5101a210c45582971876311454380f301c2011c6c3c7430ec9360e3148979173a1c742c4890d171a24bc423887d1b06204c4148c451212286c5438d8581d6236a6c1cc3b11b62a1c50d80e10a2a24242248518971b20444578b8d0855360620688b111ee24546bfca35130e2bd26bec37111ed35ee17e82f90caa08ac2f74d79890a183c2374d77838626cc18a80970172056c0b183a501a535d616883e70792070c6b889d706a219c26b9c371150535c616889d707ce01fc03c84a9136a277c1e481c313d6106c669832305ee194a42bc6730cd612a2338c2fd0ce2215a6b7c4251336253a076c0ed1121275e1f3817d13ad35b61f681a500f2272a664c0eb002a33241c6471781d6146a06dc0db16891aa637f85870e2e1aa42dc4d6b8f7209b26b4c67d167926c622589b09acf1b5426286ce9acb05f40d24d638cce1c426b0c07b0601357e49a8a869abb0a9c3674d5b85fa0b542544d5988860c5405c8adc9aaf1194023876d10411ece2ce85410ba507c63d981f09aab27ec51b48c18c5623025aec61f16b9354e3fd88829aa31bcc42d4b5d8bb61bdc1308a8916ba18125b6c25716d9353e1b88c409a9b0b54334868d0ca5352e2b580f10a0e2a8a6a4c17d0abd2e0e3798b82936308f44d840cd81b60332438c58910e11dee1ef877a92e31bc44b84c378dea30da0ddc6310375310e1ed8c42975718a45d549b18c5a26c269dc6f51a75351e1d583a897831b745e04bf98c4e2fe2625c6f91895324e37b8c92802703cc00945578e0a155a4eac6f113a9225629f8894986b0eac61a464f8012193a63fc3db18fd32e63968cb8981f18846074d458506018a50dc543143529ee30d8a7a993b19c464e4bf58e0a2fd24a0c37f128103361be80cc962f0d6c58b4a698c3a29a2678c6f319e12e7637f8b9c92bb0fb44ae4ca38c5e328a146c73b05192f4e0b2819907860ae417e439d8a12142c3a98821106e118c5e9406b86e203ac035839c9a872a0c6a0c7fb0dd934fe2ac85ac8f531ea41c44d3d8bb6141c230844b0c0a320e641851c9a77118428385db0c3a112c2f8887911020954415884b0a5611ec28e8101006a035c0af4aa181e215ac550838e9a730b541e44d37879a228a54eca9d136d34d622682490be134ce408842a9a63176c30e85ee9a5f0fcc33587109a5b0d946754d2b848a23ca694c44b0a392c5e1268b169a4f0fdc47f44898a7a122429b4d259a120abc125800c934709dc31989a2981716242c38c0a986b30d456b4d239112234c5324cc9846e3322690c65f1a3a26bc4f34d1f87e215fc3884d1d848a197c67c4d1b86ca013415b4c398c4219f461c497b83be15ac4bd80e714b93466138860e99cf0ca4673475b8c3a1d6a3c4c2c10f11345e094853c89c313840f685c29a2b0f9c0bc81a6950318742ed8a808893112422689309a27071c1d44d11839614f25fcc44b09be2fe452a4d0f906a2202686c65f048a29dc67c4d0b934e1a4c235852f0e55342615780230569341e1ad804d1a0b093415b4be397c614aa681c44509ae00d424b4d018dde1a1c38c4c6b83ca15ac6354cff8996117267ec6770c2133be28386f50b1233bc33e825712e133be33e86f119de22244698a1899f7221453c4b898de62e243bc4cf98bb6186c2f74c6b98d616f267bc6ef163d33d625b898299e719343524c378b1219f4677888d111220d44698c370a5133c61bc83a099df176c30d860099db016c15b4ceb80b20ada674c1ed077a)) (q (ReplayFast.packedGroup 6 0x7ac1778b65166d0bbe6e289111206276c47b86f9121a04d41da81eb01d60e5436e86db0dbe0f2c1ed83d9079a239c47988ff13be0d6c17789091b76112c42688490fde1d8c49d838d028608ac01a88b3056e195430c85ec85df277c03c835b156e18cc02c84691a0e0adc0e0800d1b0234540bc83c9019e0bbc4f287270e2137462bf84a893b7269c4ed4cb9921a1bd448a4c8b848a0cec40c439591d632e41ca8dc51b9e24342018c7b11ee242437b853f191624526e7c6f91b9b100c47b4cb992223704075804f12360e5436e86db0dbe09041c687ed0fd6212c49d8b290e2e239c2b0873107e21c4432a85ef16b618a448b8cb91229268627b89a095d714fc5754dcb8a7e322e2348c8a9af713c42544b058af225162b984a8872b1b7c47582411af6371439780eb071a1fac49d87ed109631ec48486dd0db61c5c2b08395122e13dc4a285ef0caa268448a86f5121a167458249a18d2618bc36649458e5e186430f89150d261cac366859919a90e5647589031af6371439782410dbe03ac1c687eb12761b743f6884b0e2e15846e5875d0f3631ec484813507720d044d08c7711e6095c4e783f311ce077409f89450729372e1e583d90e2223cc33789cf122d3726349862f144135ee6e286dd0dbe23ac481891103d603ac1208c7b071a24243f287ed0fd624bc3fe879b10961d7449d88111756050c59488e7072a269c6bd8c7911e535ee36d86d90dbe0fcc20688ff15a2108c1de8079064a0a3c15c8d7a98f30ccc21149a7879a27421cac8eb11ee1bdc37c8395122a243423489a718f2245a6e3c66d09da1b324d3c62f134d3716027891a9b7f195c4a14a4f924e2c823d4c23906661ea24eec6930c1d276e36f8b67166d156e0cf81a90ab606124a9ca030a6d1ace58b89db0019013e6df89030d661bcc47b8a4f0dde245402788eb04ee0ffc4a98d1315a61bc448689a312121b7436f873d088613940758dbb079623cc426824513b936fe02788eb0dde245437988f7149e1bc4486827714de36fc4d189090dba1b7c4228b369b7f09dc1ec83cd11e623fc55b89eb1b7b2c5c00646b39222013c47586ef122a1bc448686f311ee268c4848277149e0ea408086dd1b7621343b18bab0d66240a5d5c0eb14c12e462c1871c949f293c02788eb0de623dc1d589030dde2454378890d1346242409a86dd0db61b7c0758dbb0896213442487ef12762cdc1c68a9307960f641ed822b11fe23cc473857d1722186415485ed0caa36fa5c8c40904ee27e44f5892706b606940d482b101a2008407d4a4f809e23ac37988f70756240c37789150de224344d18909026a1b7448881eb0a9a03ac5298dbb11fe2134423876310de298408085370b0631946de8916908b25946dd46b381d61bcc47b86ef122a013c47582770de2243436e86df0752344c4d1810115a624242258dbb108a213401a87ef149e0ab21a7c3f1088504e605d80c10569013e02786f10de61bbc36e86df1206245448688f701d604e41a789110d6623cc11c838d0fda1fac425893b1652239c1f88c7b1212268448b873b0c5e11a451086130d2a326c1d1844293431b6c4d046b38482013c48183ef01d61b7436f838d0fda1fac425893b0e2e15841468917139e0d3c48886dd0dbe03ac1c687ed10961c5c3a78a4d0fd620a449d875d10e61e6c37988f70de224343778915009e240c36d8c7b0c5224242f78b8f175604fc08089e51722160c12b85c10d6631da5d5cb9300da075c2db8bab1305273e36d87110caa172631485ee869f03ac37988f70de224343778915009e240c14181350db61b7c39e834f11e60fbc120838d18f61fac484893b08d214fc4e789c10a66245c31485ef0caa1c442e483a509c90d3e07586df1b8904e607586f311ee1bc448686ef122a013c48186df027224441a788f31b8b08e41c6804f12061cf4378890d0dde24543f5893b050604d436d8c7b1212273c48b89a18cbe18a45a7434f98f6242429f89c1025629fa09cc0eb009e240c14181350dba1b7c4d088ff1b8a23cc1a781390e2d0d3e1a785610ad6018c64d88e69b8b0c94075804f12061b7411c83d314762b0c3f687eb0ac215a42b585630f36212c3eb806d149a239c1f8845516e2195432f87110e76245a4d0c6f311ee013c1fb8902827321343f7813882e3032c0b889a10231273e234853f0c5e328c27b8a251b8a12a424d84570992273c6e1c0b700b92fee32a8b759b3a23fa273c45f08f5013e6e186f311ee1bc448686ef122a139c4888b751b8e0f2c1ed83cd07b2239c47f88f308120dbc63d8927121227ac5fd846909f201e400681a9009e00bc24a4dc78dba1b7c59b87ed1096371c2228a4c9b8f1b7c59b892f10221bc448686ef122a139c4888c7b121211a46e28cd7122d371631784f70925370e378890d09ce244429f8dc198f624225bacb750ac215f447380eb07b62b0a3d4c6df0f520a5a5bac91109cf09042734a518e821c4241ec4a7039616a2273c0eb09cd206636f8b750859139e0f584e70dbe0e344978d3289cf139c36e86df01d60e343f6884b0e9d12be2de84af0b81139e19f8341065a07ac37886ef0dbe03ac1c687e50fda1fac4bc879b10e624ec528813f0286040414784e71032160c48a890d13ca242240cc6db0e3a19042f744e7826e170438e84e70d12206441e4dbd8fde) (ReplayFast.packedGroup 6 0xebc65c89f9023e2b4402a88f9122e09dc08d87a911e6083404987750dbe058c06b838f0fd624ec44e8b35121122763978633164231c42be80fc829f013c46d8cb9029e1dd613b83af075209dc1d7811b15a201543d48d2a829f013c46d8cb9134e09dc1d788e313f2047c08d814f15a21ea4479889d0eea245c47cc3551245227602788db075e09dc08d814f0f5223cc04c814b0292269c36e86df0c6623e455982b5122e0c9444e49f993f232e2471ccb904ee013c46d83af0db61b7c5688aaf00aa242423588e3089617c444188810fde212c1c78a5f01ae2d5c4734aaf809e236c65c827715a20ebc36e86df0c66016c15a8139017a12740b1844501ae2a864e3838e93b30ebc1d4489d8166197c401882d9542239a401c6d90dbe061c6c081a1035205941f588ff1482153c416838f01e60efc36d8801100621f43eb882f8be6113c5b8482d8db21b7c3f287fd077d206625b801918b91dd648484df0c4e197c3ba47a9962e0d6c4ec800c8eeb32e436d85ef10fa22bc35b86fb8cee276a25ac903072a20b437d804f11b6048c47589a7155e12d4488859d0a8214d42098ad108da258456744b5922a1b7c120861f13ea360c1c48819096a1f943f687eb0ffa1d7c49d8ad1099611543d488e703ca15ac078877511e60ccc4ce47758326026436c86df05c201cc3ba889d0cca190c20683bd11fd1ea602788db1212026436f8389125e20443f5875d1032245c1b188f306661ea4148804704be1d943b081d908450d8e1b181ff105d2abe4d388eb0e5a245c12088198dbe2aba37dc82d11d6240c1ca8819134e148c1c987130bee1bec3de86d90dbe09046978389122e1f943f5869315a21ff43ae872b081a168c47f8cd5077a0ae445884a915e213d447986cd06660aec15e86191789372e3668dc581821b3a416c903072a206447582411972013c46d86df1a5e245c128841307121fac497893b1022132c484882d1adb0c942124d2f84821b7c4d38aae9033240c47583950482013c46d86df0e5e1cb44888917068220644738709155e0f641e68aad11e623fc07b80f506de0032557c389125e2aba556c3cb07b20f344798aad11fd345613d861299fb11b45334ce980962d5a663c44b13eb1b6c36f89f49937015c5ab4c3583b233a25fbc057012d2d5e0ff816295870d046224aaf9022335a1cac39512361bcc47b49218dba248240cc3db03ca20621cac04f072a246c46d86ef0de20ebc48a890d04ee28e24fcc3af198d1cde0288cdd02be26cc01682ac872b240c4758395009e236c48d86f1121a150409186ef122a1b7c39b824107121fac49d84f289971b6c265473787960f6c1ec83cd11ce23cc47f89f9040615f41b781a5035205e407b800c872b246c378890311d6013c46d86db0dbe0e54128824107121fac49d8737009e236c378890d02461bbc48a84f38db6270427943959236244437886ef122a23ac02788db0db6245c1a082410c520e544c689090c7a137c22585f11106220443e87cd105622bc63b8475188a257612b845f19f90e5648b86290482244402788db12361bc448681230dde245436d853908be11a448484df07291cde4c684f39212132e315895684a30f2c1ed83d9079a239c47988ff06de19bc4f5836300f222cc17e82d51b022aac07b8250872b112c5ab847482e31cc448d404f8996013c48d8171122a1bdc6e64171899605c4027891b072a04d436e86df12ba372c4848dbb109a1fbc59b83cb1236167439b8a09080a1a6434983fd139623fc27983d511cd25766e7890c8997257448a86f711ee240c0b8804f123632e42ce84cb0dba1b6436f872f081a104c56880eb166e23fc04c87e50fda24bc3fe875f109620441df83bd1b76242429f84f90bae173c0e689270ac215e42b9842311ce147c254830517ee05ac227863f130525764ae84cb02e21b7c59b87ed109623dc37c890d009e246c36e8dbb1b962422504c72f0e55276e30b8a090c1d257648181711b8a1cbc1ca827709961b7436c86df01d62cdc56187e50fda24bc2b087fd109620445268445081a2b4447f83bf02ca2574319805909f2127455788f90c1e245c39485d50abe073405884a908461354339833b11e5257636e8dbb121123e634c8ce291c7186431386110d26245a470c6990c2d132e0b888e1009e132c48d48e1809e246c397890311ee0f6c1ec83cd0df2239c47988ff121a15f46978d9d0b3a1d463398d49095107060e0864f87b60f3447044f38afa249c38885d509e6030405a8675035206943278b968997269c48141c191f20f5447141719b8a070448a86f711ee05c4201890285df0fc461a41718382245437b88f71972148c6e280eb12221b6436f89a7166e2b0c3f287ed0ad6158c3fe879b1756103447f83bf036605c20e0cdc501d624441ca86dd0dbe0bbc4ae8b3715861f943f6856b128e212c4738dbb0e620fc44848405186a18cc47b86f9121a11a40e086130996095c3a8853c92bb0e546e280eb05de100c47b86f9121a04d436e86db0dbe276c4848dbb0896213442487ef12760e34115824511e60ff44e588ff07aa239c4ae86550cde17b4313891693b710141e5863308d2070420383fd13962b4c47f83d507a6239c4798c9b1b02193c03c8d6d172e06a2265c5a50b46025c254805909de125c26584c90e210bbe48886df1206)))) (q (q (ReplayFast.packedGroup 6 0xf2c52f892111ce15841fe89cb11fe2aac1e988f289e7004c02788db0526053c2028019083e264c47582410cc223dc37c890d0f661b6c20383fd139610bc36c84cb09e6242408e8147029a372423489170c5217c42228533139e12542d184ef016a156c2c046d980260a4c1fe88ff086a10bc4e5804f11b6101400c841f132623ac12086d90dbe21e444187fd0fde0e241c68a3b07aa035c47988e700f22aac0cf870d17a513ce27988ea916326bc35d46618026100c14942e381e2239a037c66100de0bb2149c14f009e236c00986dd0dbe246c37986f111ee24341d6812307ee23fc40c84e511e60f4c12282930a8624242258ad7069e2a82149c2450026013c46d86f311ee0eb4378890d07ee23fc1e9812310321b6c36f816102ba2b5c01a805501ae015c47583a9071e242412b87e50fd618ac3fe875d127617bc4fe82e3052520661058ad68e170dac36b434f81ae03c40ac88e701720d3a0a7c013029e24543778170829f004c398814e896b09dc65e82b4872b0dbc47f414f80261cf402788db12361bc4486814f0a86242448880130e76245c26f804f11b61bcc47b86f1121a048c1d686db0896189c21e8395110217c412088eb04ee351a1cac6dd1056212c23e851d006a035c0ac414f9222004c02788db12361bcc47b83ad0de224341fb88ff02461b7436f8ad7087a05740b08cdd01ae015447583a904f6003407a88e70ad60f5428d884d0fde09041c74019841607e404b4013809e0e54389801911b6240c47b86f70df22454486814f1032150c2a089091222004c48b86931a16218c4588cd507960f643888a4711e5004e22586f90dee1b6c36f84df0c4e12d4009892d126a21ec4718c9107161c2c4904819829e006447b86f9121a1bdc48a804f11b60e5440c89110f67167450486990d3a258458287b2958718c464748638b461caa40cc863029e006447b86f9121a1bdc48a83951032245c3498c950e56168c66a88b10c1e1b34367831f0182025a458c01911ee1bdc48a86190c6218bc47589090482331a40cc863029e006447b86f9121a1bdc48a8903072a20644798b5711622c8447383f31b021c42523cc950d2622c41a88afd095127e66c088e691631a6433588b10c5a1cac16781cb082d218e0a7801911ee1be448686f7122a240c1ca83cb07b60f641e688e711e623fc431866f1642245a431cacf0e21053e00c88f70df2243448186f7009e236c1ca87130dba1b6c36f8ac30506053c2a1854112122444225872d122e189c26f8013125a24d443d88e319220e2c28c870b8bda34d411b80e11b7d004e02786dd0dbe2094436847508fa119c0098821103a1db443180450112138459280a0829f0e540a78b768547115c254414f92060e543968917029e23cc1ec8818829f0e5439689170e0e1c2c561801911ee1be448686f7122a240c02788db148e2d5c47389f90a7214cc0a7811d0e46185c13882a3053e358400649f9803223dc37c890d0dee245436d845f08d2242431384df089627d44d3847516aa092411b80e1104a195c3a989f8948f0e5439689170e0e1c2c561801911ee1be448686f7122a240c02788db07b60f3447388ff06de18b45b285390a66053c08e85a30e4600342548617054609345234b65803223dc37c890d0dee245422f84691212189c26f844b11c6209423a48198db61b7c122865f19160cec1c481d903da07943f5892f0fae24ec40882ed0be62a3c40c4b578dbe07940788b6507152c8636d86550ce619ac25485a30a66117c23489090c4e137c578c44b16a92b3e3168d8095872b0c48488eb003223dc37c89030dee0e54397872d122212d448b4ac3803223dc37b89150df22434234804f11b6150c1ca87270a652abe0ae81630242015404b4a8f866210924fcc8cb126a24824d3c6dd0dbe271c1c5498f83fe025a0a7c14f0c19238e36e86db126a21ec28e83850be118b616a88b0896b137c12083410c5a112c26588831102205c3e6882b18ee2a6423a825d008212d4462489d868218b43ae882905222db456144b583b210aa0a7c7230a6500661ca804f11b6240c25a83af029e048c1d4801904de013c46d814f195e24541d78123081a23fc2a185411212244456883cd009e236c36e86df0132015440188e703ca03c42b5851b109621343f688810f5a0e3c0c9801714d2091411b84bd0ee5200e0ff860382b20b1e07b80f50019006602788db029e048c1d78ad100aa058400c82c5841a244200cc04f11b6053c5688caf003233f2161ccd50da5006602788db075e053c091805b02c207340af80d704ae32bc48a840d11fe0f3404c80bd03fe239c00c822b056e186431a891714ce15ac22f8a930dba1b6c3f287ed110a1d7c4258603031e064c28f867f0cf205ac0b38cf48033013c46d83af0246016c0b081ff11ce02f405f8099039a057c06b826f04ae1b7436d86d90dbe0e3c3f287ed0fd61ff4442875f109624ec401800d018a0efc1de856b02d6059c28f8193096e0064162874b05860b1c4c1480381ae016c016802f056e12542b586190c6a117c0c789170c0605ac0b3867f0eeb2dfc3bc414f829e244402788db19721dd413b890d075e1b6c4d389f9023e046c568809900aa08343d488f911e6245c19d889d0a8a0524484846b11c2189c32f844b151e263c07880611006239a44ec04f11b6) (q (ReplayFast.packedGroup 6 0xebc06487c90292040408d811f029624544c68589140225b44698ac711fe33ec3018a19122d180e02d863506aa224c4e48b3b056d052613f87c900b626342c4821b11ce0ebc1d4814904de180a3e4c0c904fe2d8c2a3812308da239c3e4834e971b1c646808683026d0d3e2b581e513121b8c1a74b638a8e048c1d78b63170f03d45b2c0f7075209bc0064b638a8e11b409183af0752052418f815900aa344404b4b118bb6112c61185f084ff240c13f8910957f308450b485588962152542cb11075109fe48d88eb04fe25661b188e703ca15ac0788871101e109a438c92d126a2a121b1c3db11cd09fe13f8b870a8e2634419836311fe1c041b9887086c726342c480c9170e0d8c479883d8666109441e880c86c724544f5840906c6245c3518341157e19545b28a50907b203c4bc892d13f6256213fcb87019220f413f88ff0e02150c48489150c4a11b40918b630f921c6a5b1c9cf11a109fe48a840b04fe23cc199823908122c944b58097101a203c343809912f224b44ac839106ea0ddc4fd80f30dbf1d1c2c6877884ff048c36f854306de102413f83a902a62d8c4c04b8781921d0648a83cd11fe0f641e5825111e6245c3a0840906821a8c55f86550e222d965b28d808143028414b4b7d8e020dcc1e68db9174e2fac0f880a708492db61ec8d8a96cb0b5432944af885612bc2e0833f16b12bce0bc8af3012d2d8e236840b0812025c03a819f140614f25abc57703452c961ec833308492c862b580f115c52bee5ee82c895df07440f08758959f162462b4aa18ce6294208ac377022903b60768388948f1d64196842a897f285c5498425047e12fa50fc5a90a79273e225887b126a09044e748bd917a2a4a4facc350849273e2f889cf015a17742ef8a1e939f112c43d893515f6295237dc1d90b79032637d80c8935f09dc318861292e3211c4378a708df70ebc13b8a3912222434283891b0b120ebc13b86fb12e1269e120844b18e924de5de889d9336285a438cac711b2205c3f788051b7210945498a1701c203cc61a414982961b6a064c0c91222240c48d88eb121a16240a4883305ad0526488891b019224342c4890302920b5e473821b8a0e0d3a0a4c21b02a6052444e421b920623ac48d89110192243428382d711fe1c041b983cd158e236446888170fde20143d88ba71b722a4c1c48beb043607b40708c3c85af151c238890d0a0e2444481891b11d616242fb813505ae003c49b8251122e0d044f580990c5221c43e3896d1532355c2934937921a162416b8471126e23cc4f583631556245c6c083410cd60b5432984250cee2d8a49bc90d0b1224dc0808a0104aa238a49bc333121a141c2c485f70dbe27ac03a88e30352067c12a85611b020594293863f173a119440d87ab089e24da16bc98111e60f6416b498186de27ac00681ff00f205e40cf42d786660b5c0808a011b4e216216bc5070dbe27ac02b815911c60954293845f05ae365c00648e38666203421242d784f60dbc30b88f30cee0ccc4b540c98246150c488890311d6242441e80c902a60b5c44ec0f501ee337c006483d879620cc47381e501e2196447f83e911e61d5e199875690670fcc1f588f311fe1ece11c8832897f038461a40c9920623ac2a189091222032416bc8e311cd0326484844b11d618ac120891b1222048c0c382d7049e0b8425f88ff0e020dcc1e68a170fca1fb43f5892f0ffa25e4425875d127620445f589fd077e1c6438d8bed015a2e1c06485f0897f2424475862b123624440918b230e1a360441e8d4d05aa14f448b863d0ca6117c1a084df113a19dc23a88d5104e2e3216bc909134e0b5c47f870106e60f3450b88330fca23cc3fe84bf077e260400642d793d607fc16b84f300190b5e13d822905ae0f1c3d949a7809627ac47f8373079a285c41987e5125e23cc3fe881100f627f421282b9064a0be2025c1ff009520ce50b899b1065012e0258075124306a4019857f08b1238e1ed87a48f6736040d147a581e2090452f896507211b7e0aa86db83fe2a42324c3db072112fe225862b13ee0b8410a818706de23fc1b98a170fca1fb43f5892f0ffa25e4425893b10220efc5f589fd0e3602b42f88ba70193109c2aa80c90c9207b425f439587b60f341ca88e68db32f543d246618252254c06a4023804600c424b455b96fa246a279c17901a9132e23d89ff00890d3e0788c6a809f03dc02581ff02b5004e009804f122a1bbc37b82939b9a246a0a7c4fb15dd013e0a7804f11b6004c14984050032198447b86f9121a13cc265898d1212112c20383fd13961b6406b80f1069e239c08e83f1176a156a36cc14f00261b7436f851d109a1fbc54488eb15a6110c1e583ef1a560e3a265c013009e236c0a78293080a006433088f70df213cc48687b312221b7c20389cb0db2047426588eb15a62abc22180d707960fbc1f888f311ce03f4122802d071e346c3f686331096297c48444cb8026013c46d8293029e101400c866111ee13cc4e586d902021b7c12084cb07120e341e580d71ab2058a265c6f9121a1f943f5894712760e5c2658257121211a430b87290a651b660a7804f11b6004c0b0834f0172015c22189090796112c4d344f3809e236c149814f0cc223dc37c890d0f662444009841f132623ac12084f302a6263448484cb089618ac44089f51096) (ReplayFast.packedGroup 6 0x1fcc46889b7169a1c72256c90d0b1224546028624865b23ac45e832d07e60dee479837110650cb645e8017076616dc1208371106623cc1bd8471095a2454234832d11fe13cc1b7800d01ee014c2998c9b02c6280c4e9432d86e21c041e68a170a5624dc25f8d6f0fca07640f688d9065a251c3fe877d114e281c38d87a301962d0a256c2610c3e2bd42ed87f30fee1fe44a387f5126a21ec3ed8873101a234c5ad85f10c0a18042568641089e302a1bdc01709b20dea503c3970736095c3728af90e31260607b8da892e3095c51f44f381ea13ca256c71b0e3a1b8c37e86ff0d0e19f425781d9095925660788938924307646ca48bd802e23da2dbc5b712211d0625c855117bd16de2db88ea89e7047427945b792061d042db84710bee005c4c688f70b12090445e87f30fee1fe43fa8c47125a21ec3ae883510e6234c0898acf0e3a117c33b860d0c32238e2c4871d1b362fb42de81ed0eed22f62c484710bee216c4db811104ae096467186770e3a236446b87ef106a2a2456780f3107b36bc23245b78a8e1d0426cc909002e23dc29185f70c56112c4e7880f0fe6209443688d110b626dc080825704ba13642db845f0c2e14f433b8b908b6f11ec23a82890b6e10aa26cc4e117de231423d8475051213642158c4f0b6a1c6a419c3d90f672ce459247a5837a106a3a0c0170e8211c420c86258b1223dc283891515ea18943fa8c47101a210c43588d302261fc450c871d0dfa1bfc34384af095b07b43c08c4f119616e425685188e83005c1bdc241122a0dec4844737897217d236fc17d16ad121e05384868db70e641cd8111191919c603d89208cb311542f846478ed211540234625928e25e46aa4419931a24221bdc62511ee112c2ed85f110f2220c4a3888512f21f3451b8c9314660dec1be89fb0d0e00ec02086de872b09141c84017802e246a1a7c3af06aa0da408f8a9119690b5e0f28970832b186415b40c99b4614a200bc9111206005c064834f072a0b5c0648017069e0ebc1ca827713b6344c1918097083201540ff83eb11f2058c50386a114a219440ca83c8872b09dc1d7812314de26f439b800c869f005c064839511ce0b5c09185370b060d3a1cac915075e191c4868cef122e0e5402d863517a619c21cac3af19de245c48483951a76102432c46718db60582323c3af157a03d4323465984560914205835511e6025c33788b285af24342c482d68c8f0ebc0918b6515790e564848bb511fd0cd650b87e5125e1ff44088b7c84f30dcc55f404f8dca1b846c640179222240c4758017122a09e4473804f01ae03dc07a800d112e23cc1b7839511fe1c041b98659152612fc0ec81ed0fca24bc46c87fd10221c641de8ba7177a191a13cc3db04f2286c61042798f4a2422027c8eb0192013c47f8701106612fc48688d9024619c2027c8eb002e2454064827907d624342c4804f130223cc1ec883c809f24342c483350e82203412a8a010202013c4f54741964a335c4798917164635346c0433587d62ab41ec8d8111e60b54335807b079235dc494427987d6102c0918409012e07fc0ad80af12a6067a00bc0171221086e5d38aef084d028619a80a0802f240c00b88e311fe1c0447580d70bee1d0454984bf06e61ecc32c89590fca23640ec81ed01ee03d43fe87191a02023c00689fd0d061f4c10a82c8802f238c00b85f7019209e4486858911d6086c45e88e684f3048c29c8a85075211b4005800904f2102c04b8bf71835238e00b80c911c623ac47f8833157a2432471c01701922af44718c21921a162410d48e38192005c55e85f711d61d04473890d07d6102c2c48c210202280412a88e311e627ac67489809843057c0ae8409016e025a55ec12302be057405b8a908e8323ac1ed874111cd121e05585c0802f240c2438147019223ac00b88ff0e0220cc25f890d11b219c200bc8eb090e035c45e801711cd22f606b80f701ea00341b788f3112f0f6411c8391125e1e9e4088b24890f121c48140178ad60f6c0f2840b0812109c04b880d101e02644bc87a7125a064c1c58391002e1b944fd88911a0216343ac44bf879a0dcc40b87ef100a12fc2134671957a1c6a243c3a5090e162416b8487019223ac419867111fd20ce1e68ac711b2205c3f78db9174e307445e8a168ce323ac419840b0812025c0ff815b00ae02bc05c8909033e30e4230817d078e245c567867104aa23cc1ec88e2890f121c486448b8e8a225a243c9590192048c2458c31090d22763da88008cc31b5448b4487819217dc67e8c2100a6121c3308bf719a60032243c0c90bee33f4091822b113a121c618c1cb0a6d121e09180c90a722fdc24383150646102447588ff0f6624dc47989170cde1b4244ec22b0246056c0e681f303fe14ac44e809698470f6463c448b819217dc67e8c210916299a610c0c90246056c0e681f303fe025c20488eb11fe0904295489d881223fa295c89d1b71031e28780c70a550326064891a97bb092c1568bd5869a0d6c04b4bd3823e016c1d78355074e0ad253dc5070896320c53d4bc581e230c24b8c56b12e2297a5dacac708c2235c41a8ace96c701443e4834d049a2cee13982ac81930324488460384fe180a4c7c97904aa149c449c6e30e35032606489028f93014407b827f02b2180e0f9809684ff01540ff8158829307cc4c740c984fe))) (q (q (ReplayFast.packedGroup 6 0x239c12283eb192223fc26c87e4811b158c046858d0545012e21583850b85005e45e804b065a005c1b884af11ce02ac48685890a0e25c40888113020208cc479826302aa1f94406884310d613742b085690ac6116c23b88fe89bb146c28c85bd01ae112c0e6890900b6056a0aac32d0a0e162445e8017128e09544bc8d8f159e1c6c38e8ac70bfa1bf437f830f11fe13740aa845b121215842258cd884671624119894704aa25e436d8d8f159e1c742fe89150c6618c448489e3122d13661e6870106e2251c3fe89791aa20efc5c5871b0196155459541178fca203449c8c1d01c208ca055c8bd095e239c1b8804b065a005c09a860311e602ac2b085690ac6045c3f2880d002a116c47f8a930a26038423bc70117be227423b445b82aa0dbc32c800d00a2093407b807b0066116464e8aa0822f005c4a38d510202116c38088ff06de196408b426381e611544e38014822f00344a98980815723cc29184af11ce0dc431281170fca2034411884310d6229c25f80ab0fe6098c3ff815508ee23fa055cd510156363a25fc58d0df511de38083cd1b7227d450b42638fea234c3f987ff114e0dc431288f3095e239c141890908962954270851901ae1b8c284871b0e32160c29b811d02960734131800d042a0dbc3a388ff17120f341de83050849098e028824d0ce1052e21585c30612136208bc3710c4a23cc29184af11ce251c4bc8d511b1e052c43b886d10de205c3f78935104e229c055858d03b22e2c3f088ff0896055448440ab826a045c3c5878f0f1a1d1c40f8263042e09943ac8a1708ce07b450288ff085605540558909089611da0a5c9471b1e35444bc83710c4a04d425f814a8c4b03cc22a801512ca148225fc9471aa22fbc6c7897911e612bc47383710506031407080cb114e121c5ce884d079a1fbc47f89bb02aa0dbc115800d00a203dc33881cd0b8612fc1c2c30709b1052e5f781010a46052c1c2826509c22c9c48a46038a460f641228c910fca1fb4497894712f2212c4088d51084a109c60e860306720ca4070850b114e1d3c5034603884a307419c83291632045a243c0e10c490e160a5811704c62c62151c71d11960a8c3f189210cfa10ac2438348854715a438e88cb0f9e248449b401581e60052025c04b120506560708bf282971d4c3a687470f1e045c046808917de2e2437e88ca80972ab445e8371065a005c0258547131a12bc4b8811111ce055447f8701079a2b1c0a588d90492205c4028425186a36e20aac3f300b60dbc32c800d049a01ec51e8d81130205f407b82a30065052e50b88cd158d012e45e8aad065a005c09a85230a86052c25788e7046e09240aa81951b1e1fcc4a3804b125a203449c8c1d01c2283a0cac1011212112c141813504ae27b40ca89390fca1fb449789791096204452a851d084e16cc449419586e2038400287530e9a1efc3c78117011a163460e81d904d61f8440885db0a26232c37e87b482ab092411b8909089612bc473885b0fe6251c3fa8935101a234c02588a3183a109421380e103da1d2c3ac83090e3a294438c404b8fea234c3f9887b126a092411b890908960fcc11583cd070a23fc5c98a550a3a0dbc32c85610ad21b8c285800d13021c643a5805101ee012c0ba88310ce2025c3228155069a0652257c1e5095d052e2a189090a4622f45568371065a005c0a581010efa363c3f9892d126a32441c68a1714be0f2c06b88ff11ce0dbc32c800d00a2093403d86710c0600ca3bec1011212112c09a825713da32443f6892f1096204460e8425084e0c1c0f6877c93db0f2c1ed83cd11ce23fc1b78659001a014412680f713d9052e1b88c1110b6239c3f983f3125a0e3450b80d711fe0dbc32c800d00a2093403d86710066052c301c1550c0611641a68a7493db19c40aa89ed0c052ab645e832d11e6240c5568547131a16244b88113022208cc4a3825512f21b6c6c78acf0e3a18cc55f423387b21f94406893919221094079823306720ca449f46db8b12251c12a89790db6363c567871d157f17f448a4aad87b204d42918543121209142258c910fca1fb44978947109620446a88d8f183a109419c83070efb1df43c7811711c6038428e4a518b662b2251fc0c50019139e1598613006a139a36fc3eb0dbd28ce33e8b3c93c7091432f833b13c62cd2503c5b3189e1c6a196c32d122126ae2ac8ae4930f162466047a58f4a0f2226ecb2f0d121f3c45484dd0f0112c6258848a92e3311c42d46db928e09544bc86da92bb31cc6278718926f2e5421548e38a0e142c08b48a781c22d123fcc8430a3108ee1f9823a8fc326242de86e318b51e960e181808f4719cc26a46db936e2b3c4ae871c8cb30fac07a817907920b5416687a5033e068c03f8d748c8305e469c84a88c4b142c55145b780f628f2196c32d120514ae1308b1c89e7301c1cc44d98156023c62f87e1069112fe40b842a865b0cb40f288bd095f0f6c0788987084d0cb619688e6895b26ac01884988487090c32c432d91d60cb445e8017076616dc4868589095a17dc12084bf08e213643e187e5101a21ac43c8a8901ae03cc27987f90fea311c41a88d30202044c56787f102ba238c37e86ff039a18a425744f386e23544080811302ba1b6c0e6833f085513662c4894704aa25e44db8acf12e21c7225fc90d0b1211ac484862b139e) (ReplayFast.packedGroup 6 0x24e445ec96514ad22ce49689351991079e0ea81e6913b0dc459b40dd81e2037442688d90f321b9437186fd0dfe0e2c4978811084a109c1a2833103a2260c227856f0a3d037640b87ef084a109c1a2833101b9224e2bc86730e2121de22583331182198c2118041035e07c44c180f110ed22462be83f30e2121de2b3851e90e306c40f84841848218a407583410f861f143e38979125a21ec06c838d0dca1ba41ba871904861d2c3408d3303aa2f32413c4f913d51ffe66b899b109d1fd61de821d04d51d460bc875103451f8e28d86e70c011d462ba857b0c810a663118750848f09cc14c86d50dae199c352401d80d2091c01c801d16a51f8631a83550fba09cc1574125824a05cc06a47dd8c6a0d5467580968f9f150423589ae828b09dc1d48d13028a23e23c5c54500b61e2c0af812308dd0d3e1a789ac8f7b332c28f475b82420582134c05502c504562ed84610a0e0e4c4428979117204543ad8d0106ea1e3c3de82688f231b844428791131d1ed630e8914822b141c1c98255131e22e4562859102291ebe26b84948f4715144b0815d02c6047c5fb47918e2a17fa3c5c63513291df62838daa8ec3187469e4751847a197c51a47378bb6187c5a74021804200bc60441e783ce1de238bc7130df7107c26e46db92de27ea267c4cf09a22bf4112c31d04491b465628b4702811a165d68a8c8ce3344c1aa82ac8c8b137c4bd4603868a138c539842a8bfb2014426418d80e606322f3c97d084d13863b6884089bb001448142b1806a0ac226cc80d101e25e449689fb071912fe28588b887072e84497881112390d2633582d505f50c1e2bb8d64823324ac1a44103889e1482046c56909b6170a025c3410c5210ac407892d10f62c2a01bc92d1abd001600b88db122207ac0758a5311fe012c2b588e7000a00dc1158241048a23ac479808d1a9e23da046c91103d627ac26e84271882160c406897913f500de48880eb16ce0e42002c01711b624440f5804b0ac615a407583d9006e0dc44c28109020a02344dd8a89002a08dc3a980050e96232c3df81030eb204643c9880d140a050a08cc6fd128e25e41cc87190d0609aa081c6fd0d0a1c6446c88170ff62aa4215408d8fca1fb4497894712f21e6c4088399028610ac1838a0505121d8462787dd0e3231cc1a44037802e236c48881eb14a623fc02585610ad6239c1ec88f30ac615a447b840b13d6026401b822b04820e0c475835b09ba22cc2c18a030b5219bc48b8119011a210c426884712f2205c08141198f261e5c4bc8811020721bc49b408d849203ac0f58143011a20344bc8bc109b102360f580eb0286298412482370856315404688d710e631944af80490206361a046c24917822e5426c886a806f005c46d891103d6294c47f804b11ee27ac04c80eb006e210c4268979102e1fbc3b1842b071a29841bb89fb0b1a046201bc911002e236c0f58a5311fe23dc4f5809901d600dc3c987950f2e25e44968811071a10ac37286eb13f61c64526858d061211546cc40379222012c1ec801711b607ac52988ff11ee27ac04c80eb028600dc046838d0dd612cc22a8a4c811b23ac488801711b629842b588e711e623dc4f5809906de07ac3f2892f12f22044215808d0b06163426e8119049a28fa046c1eb125e204421587ed10e61f944bc85630ad21c6c38e86fd061202344c144b38dd60dd41bb8dbb090f1d1c3b38048806f2444025856b11ce005c46d81eb14a623fc4f580990ac615a407584b3006e20344078979125a0e3406c86e506ea22444fd87470e3220c42c686850ef1012e00b88db122203ac0258871101e2efa0a5c377090d012e00b88db122207ac52988ff07b60f6447388f3029608ac12088eb097e210c4268847128e25e440b886f08b616f42c184dd13d623dc0258d8e89bb01e41ad8a3d116636043a844bf849208dc115801711b624440f58a5311fe03ac5c980db0e2e2b8c2908a550e961d1c37186e7121a111422785eb12121d9c418863f1b0212fc47b8985131204042c18d490a7a14dc254848300fe1e8a25fc90911d627ac4d1809906b6245402488bb0d06050c15c879b0f5d052e1ed88e707b2005c46d891101d607ac26e8843109a211c4bc88170fde21bc22d89bb071a12fc47b86e50966052c38c44dd81d607ac38b8ae30a42295454386e3121a113c48487e50fda25e43cd887314c2050c2e185bd020202942c189e5171a245208cc4dd0fe21c6408c8309163113762b486fd189e232c1848791173e1c7226ccdbb149a01242f3876711721bf43d5404b897e012a259c01705060ee41e683d911b623cc47f81eb01d60dbc12089eb013212cc3c9879512f224b449a838d0dd6293422a8891148e16344fd44b398f6242407581eb05062eac0a18101006a0ea45428c3b064a0d04147891716e619bc31784fb088a296c368447789661cda22dc6ff0b0e1c6a1cfc0e1183206521c2c9b919210cb60208c8c85470e7c51b4017802e246a06ec1d101b908ce33e888512f23182076c24b04e20ac200bc017122103763bc875901ba03b20aac15f020233c208bc6270cbe137c4614017802e240a055c17d0aee157a00bc017117a0cb409a80ab07e612bc47340ab879602ac2b588f311ce0fac47f8701022e25e43f884d881570dc41e58487015625c4089823311e502ae1e584af11e6)) (q (ReplayFast.packedGroup 6 0x1ce409785f7075e011408a805b0c6a13dc3c587e700420d3a08ac04511b604bc1d782830bee242423687b50896299c4868d3b08c2045412482371046210c26581951b0d011646d812f0506176c2fb80130e26107c00b85450a82242448687b50896118408a8823108621e423d89ff032a34d42f88045046e361a08ac46100261e4408a421b8be224f4166412f80261c4c20f88db002e23ac09788f703aa0f341ed837b11fd04be46d80130e26107c00b88eb04820a7c30f85db0bee000c48b8251059a1fac3ae893b04862d6c2f88655088a112c484833f0a46004c389841f11b6005c0018917121213dc166892f10221fac3ae87390b5e04bc473833516e904be078821b0ed2281c33b86d3064a04bc216433f80261c4c20f88db002e000c48b84f70e7224342378507092a00d40298057052e0c9419988f3065a23fc6ce83e90e22224c2b98a9f1ab50cb63808278859b1ce450b839111fe035c07888e70406367436f8cd4853f187c2ed85450a82242448684610896141c42a85f1141e1df443c88810b1e1644442882b131e17fc23a89ff04be1a0c6d2420783ce0a5c199833f15f5079e01d832c83ab253c0e0c89f15e904ee2ed8d41146d04be14b81e1008d029e3e088a8809715d425440038026012c05388ff1742294c38083cd07060dcc3f281dd03aa1ff44bc89fd077e2e1438c871b0aaa079c33d80028097004c0e080a7026a1c4c20f871711ce03ac025812f11e60f644be412f8afa0fac1b7812f040e003403d813b06b60d3404b892702ea0692103c17907920c6c16a8927083606941cf81cb00fe333c254413b87d6093403d834905f20c041668673124e0c1c254412f8afa0fac4f5820700f20d6c0d281a902f20f1c07d802d1175012e38b81c1014e03ac2d788eb06820904097842b0096203c26c8657125a24d41c686eb175d04be4758341014e03ac4208a99027604bc47b885b113e2a22097c7170382239c2be83eb014e03ac475889711e618a41a0884115322dcc22281cd18ee095c01a8c7b1212107c09a83b913d6209c03c81a90752225409741c18382029c073801307b60a7c406880f12f224b449a884f071625c449c86e50dd60dd447b89fb0f321c6448a867b1b7609244848753134624342c78bc6853f0f6c4b380a68383029c47583db04821ffa0c5c53f0a75062629f846c81bb165c05540a78026062406e818b01ba062438b85af11fe0f346dc8425151e029c0e040dd8312037438b8713083e23dc46d88e7040615f414f88f30cb32474407892d09e70f641228c90853f0fac14f439d835e2e64372839a86f7107c46d88e7040615f41f5837b053f19641b78233858e23e2117c3790e021fd445f41898312203c49680dd11ee087e07883db1271085e4bc89470d02097427941d192f2251c0da81b313f60e6a0c4c3db084a109c66b81d106620d141ed80f101ba1c5c2d788f706e2304449c8aef0ef21e043f287ed0fd61fbc3c687bb10d2251c4bc884b1276238c6c781890d5e254c38c418992f206241358217043e2dfc37f86ec8433113c32e87bc8313251c33e82330f31037606e8189045e062e406880f0ffa25e4496829f12e223fc38083731526285c38d83bd077e03cc10c818a845f0624117829f879a23fa117c18901ba1c5c2d78425068a0cc40e0c427038223fa0c4c8db031203741178716847f0fac1f488de845f239c101857d07d620cc47983d912fa247406b880f035221ec1178d1d122908be1d78277081235a43d1805501662424156822b166907060f8829f0e020dcc38d8b1517d506260c480dd0e2e16bc47f88eb0e020f345de833506e62034407822f047e1ff44bc892d077e1c6c4b8818b836a2c6a0c4c97b0f8d037606e8189101e24b46da88fe831303740e08425084e074405388ff0e020dcc078838b0fca1fb43fe8979077e1c640c5816b03121aac3588c73089e1e1214fc427084a029c43842478a0e0e72071c29f048d0076071801c85330cdc14c460383da180a507c61d1621252e0098bc48dbb1bd44a5452b8dee14aa0e0c41f0381131626184c50e210e7636e839c940f004c5af49cf8c56273a226c6f91a85091e13b8246803b113400e4a058c3628d213cc01304f112d61d584b4940718846db49f580262a723e7c5450f9d05161d781448eaf0f643ab43e787ce2bca4a5c61d1295261630d8d209147004c4c247518026228a1cfc3e70ea10dde1bb839e8a57187c29549ed8de22b3a4e3c6f91b5926de3778b1e9343004c69b47618dea1d82035c01300d5266e6bc846a932b004c612430787d60c1a1a4c3e906911df637a877c931f1bd454041c1830e0702320c3e70c81262639989a090b7004c42d4981802626da4b5c3191b411f1e06e871711b60e4c47588e70afa0fac41988f307b21f1a419c36f13d60b1c55547c786821094407892d12e220443e38239112e20cc4b5829101e60dd433e8d9e92f718a447540dd87b6236c06e897a914b1b9c28f40dd81e225f447988a501ba2452452c8a5075e09dc1d48d69023636f24bec91d101e24b41ca497b87b623ac1a08425101e24b4078896e92e303841bb838a825704ac04b496f84820e424a9c6e30e9e313a49bc1dd01ce04fa119c71d04661b9437f839b0a4a164a495cba51746260a490c6fd0dfe1a16371868491f306a403d800c9187) (ReplayFast.packedGroup 6 0x24bc40887fd06e623cc488890d03d6305c5d58b930a0e108c051810702161d3c673447991f607ac23c44b38e061c1434244b1848a298a081c569020511ee1b8837311e90fce1f9890c88f3294c47f431185760c4223bc1bd082d113602c8496885b1ccc583441b913a23da1f9c9c711ed00e647b8909122a004c075889d06e21f9454a8947007e00e4002439f8bce29c21c5c5db08990e0e6438b8086ff17cc22a874886f70dcc551434f8006246a19fc72d04750cd6328831d0d3d08b6116825b128102ae2d180aa831f15ac0c7432d94ae30b43be4317924e15ec4a643058f2a2982171c0350f5d0b36624851e84a32f7c2f8411586fe0af44fe40dd834e068c03c89d2804303c4324400587320e6c13382651515000e0108003122e1c4c20f801304a20012010c003122e03740108713083e004c00280eb0b5e1ce427b821b022a213c47387e50fda24bc2be89791096204449084270e3607342c18bb68437090412288eb11e618d43f341af821a1624166412f945e126206ec21b002604bc48480210e26107c26e800301d6245c12887390896037447f870106e62e843f287ed0ffa212c1df852102ca1584388889919a903760098713083e1374001891704a20084484821b08961c7c3ca8c7b0e7204bc06e88e7126e0b8c08088f30cde1c440d7846d0a72171429e40dd8e72367406e8cd484370f2c010801312121c4c20f84dd000603ac10d831711fe1c041b98ba10fca1fb43f5892f0ffa212c49d8811077e0ef419688f307e6239c0ee8167152a108c01f830502310cb647f85af12120b8416083f5030e03ac122844b1b76148437385090be6198c2b8431784360f2c484802107d20fac47988e705c707740758003002609142258c7f07221c7c01c803f0fda1fac3ca88d1109624ec6dd85210966296437186e70a1215bc30e85f30cb626741948be912561c82097c12f0e26156c37d412f80422434484812f11fe0a7e2838845174104be14f890d004224240018507122e36ec39c8251109a1fbc427822b048a23cc1ae866f07d2224c1a4812e859b311c54186db18950a7e475821b921231ec01042078482285a0ddc9770abd06ce00984dc828b2034213411583ba03944d28426819719f431085fe807700c400640218006245c0098713083e236c00b8021122a00ec47586310e7204542a284f701961b3436a8cd506aa15cc0fd89cc822b004c389841f11b6005c001891704a21ce40108915007623ac3188909022a23dc0a2824511e619bc3f38ac309fa13c43468695012e12a44b085730b361c442e983f30a82239c48680f11185051646d80130e26107c00b8003122e008401d88eb022a23dc1288739122a18c416687e5128e25e44c08257036605143708ca10c1e19dc34a80cb0e4225842788583095215cc2e941458366236c0098713083e005c001891704a20b343f28947004200ec475811511ee3544080898104ae24543188145121a328430785370196165c6bd414591b6004c389841f002e000c48b8021007623ac08a88f71212112c12885071186051417141b38026236c389841f002e000c48b8021007623ac08a88f704a20b343f289471302095c48a86310a8211ac309414591b6004c389841f002e000c48b8251059a1fac49d87390be60cb45fd4115922a18c40a287cf04ee06ec4ec80510246046c2358d15001900ee01089150006245c0098713083e236c00b82410e720944166892f102200ec484854509ee18bc06586cd19aa19bc2b988f3139a073461140cb8e721a3434a8961160a1762053c32506661b5c022c66f11e500ee46d80130e26107c00b8003122e090412882cd125e20443f5893b0eba1fb442587e50ffa251c01089150b5e18ac22589f70bea086c32a86e90dce17742ef803b11ee26046a8825d10ee23cc0d788ff077e0ef406581b3040d00ee46d80130e26107c00b8003122e18ac12082510896086c2ef85dd0dce1ba416687eb127617d432a89f7125e20443ae87ed109620ac3f2897904aa1ff439c8021122a0e4c02281150246029c47981af11fe0efc533845f067e1774373844b048218ac2fa80f102d605a428f84b108ee11e401d8bde835f1ce46a683e9112604be4a28710814f112c3158003066623041488035084607340ad80d70a3e15842ec85d309fa160c2cf80970e420c0c34480a704d904562ef85dd0dce1ba422585f50026236c4868a5706ee146413180f10e961d342b084770e82239c418878f1402080c2a78c690ba606ac2d6404591b6245c315824104a2112c10d85df0bba1b9c37482cd0fd624ec2fa892f10221fb442587e504aa004c2a083770a3a1464131890d0e961d3423b874111361e3c500866518d20ccc0d784228043000c48b80130e26107c46d80170bee176c0978739008a23dc128829f022a016c31a84f718121f9c22288f3048a32443f287eb128e24ec6a885f3020219543668317094a1a4422e89610042056a08ac71311b6004c00189170bee176c14f841f002e094439c890908da1ed42258115070a243412288f30cde0cd43f2893901e20cfe44888e6866b251c6a881010a710a7e009841f002e09442a28541121224343da811484a31ce41e683d907b623fc47988e70cde367208ac44b0e720e14461824501e223cc473866f11210116001891700261c4c20f88db002e))))) (q (q (q (ReplayFast.packedGroup 6 0x338448a478b967e24523c2ca2112291db665189148e9b328448a4741992a2452397cbdb12291c7e55a89148e37288c48a47179382245213ac2751229182e305891484e309c448a427b84f62452234c46912291a5634a89148d3b1a7448a46998d322452346c68d122909de13b89148c13182448a46318c622452319c633122918ee2fb863a8c5f18bc48a469f8bee1a7a140c5f70501185e30b89148c23184448a460f8c1e2452309c6131229183630689148d271a4c48a46a38bee1a8a237c5f708dd1a962fb86a48c7317dc31c46378bee18da236c5f708d91bee49189148ddb0f544ac44c7898e140a371c0d103891b6e122820c8d670ec41f284790d630d944da468580b6206430343b987720fdc1db464980aa2b42273c34109cd190602d83b1056d181e2a18acc8bd721d422145e98886179e1b589b48b6f0ec423c459187e22bb22c7c4fb012618d436a8cf30ab5055e24b815709251556380871a819b05a406645538212073c09f420d841a2cd228bc56b0f3913be65e8442867f211c19f44e783ca266226ec5290a4e041c41e44d98c5e1a3436742b380b618cc15944cd802614cc51285a3002d12de0a981470a7107162ae81c4805700ac266845c8967210c4a38d728913004c1b987011171120e11c8337071e267c176447f823a14e223cc443041626d221cc701077e27f40b38169119d0aae1558492885b095c4c0442b849e088c4ed44218cc60bb425b85f481931bc412a89790191106e33f825f0c0d0fce3808718870708e414843758636194a1b1c52f08d50cfe4378974865f26e41c741b38366241218bc343065e260a186c4fb0da90b7616e8228860b0efc0da871a853f0dcc12283d307110a5e18f8439055909e61e2831b05b109461de830d0e3108ee1c7887d0dd2172210dc4a3094e19d2106c87f14ad07ae294852702261dda0eec9790f31062e1378bdc831329ac2fa414f836e216a094c20d0032005a085c241052d03761228d308157109c4a4885a8073000c01c891a814f092465540438ad2158c28b8250807300e41b18039079a23fc02180a711d631ec4848039079a23fc1ec88f301d602ac48880dd122e1cb411d8d810822277c5f0835109f6106a06ec1eb068210ac407892d081a275a055c59d0a7e1cbc504857d0646293a053c0390796029c1ed83d9079a239c47988ff0156010e48681290a0e00e41e688ff07b6239c07583711ae6053c5fe87f30fee07340f584210b0624b449a8829122226ec52680430e5e28242be85d50bd22bdc48b40ab86de02ac085857f0ce601fc38889df0e4e0d6c2778d93125213540c4800d019e03720c4c53708fe14f20a7c10d1145029e01c890901d60f3447f80a7121a295c42189471ae604a2053c03907b6239c1e688ff07b223cc48483cb026a02ac085857f0ce60cfc38889170e5e24442a681eb09be029c094c40d11ed029e313844b01d60dc445180a70202209441d853882170dbc2548641001a09342db40a781d624d443d88b31999013611589ba8097013412680328073000c48d803907e6012c20684dc809700e448685070096245c1f980eb002616bc2068ad111fe02645d08373053e0dec3f287ed125e098c3fe82550f36212c408874f014e22e41df85df0bba154c498810702d22ebc50040a7979212cc3b681dd0286108c1a08048809700e41f989d10096244401c890d0a0e03ac1b9837b1a961584473833f0215012e01c890d07e6012c3498a09081a166447f8cd5053e2624484404b8b5e00e4486850707e603ac23789150bb6012c475824112de1fb4497884b1022103447f827914da12ca025cad109fa03ac20688ff17420a7c3f689091096016431a8db31321010e3998be10e561a5c02589de807300e4075804309b2203c4088813125a24d43cb882912de2cdc42789710dd60dd41248dbb122e2444526838303d617ac2f4876702862834024404381d600e420f859d014e010c575840d122e242447f844b0c4e2e843f687eb109624ec6dd8a59199a142411b82491785010e2ce8013031204a45048ad1082610341d283a7122e245433b869f11fe176c30d865117421f943f588850eba24ec2ff8d1d08be23cc29986b30a7e23ac48482410085029e2ce80eb026a23dc44e89950fca1fb43f58101128e20ac425893b0312062c29e8981122e0ed448482571412182463d844b0c4e23ac52c822b09cd00e618b86a7122215540f5803915a2029c3498863081a335423c8ba1125e20442118325029e1b3c484863118f623aa053c0eb062e1a9c2aa891100722b4404c81eb026a24542ed830508e213ec10d8a7d109e1f943f687eb125e1ff43cd884b127620445d5842302021034192841b0906122423c86550e1a335405383730be6157c22a816500920efc3b68bc88837168c66a8924860b03ac48881350a9a11b448485390896040438f8304807307ac20f813511ee0ed420d83710fca24bc60b8947102200d44c0842304ae0a2419288eb056a18d43188038862f167465281890e66071c64b8697012e04045f0804b160a239c21689090896304a025c927062e012c4a6455b89f62922241c5370a7a156c2a684830dad15be4d980b7056906260c4853c8ab714f4244846c8313062429b45558e5a245a26ec479174224bc40884d9977e2442085cba10fca1fb442580eb0f36) (q (ReplayFast.packedGroup 6 0x149c13782730bfa006437d890d08560ebc2c4873b058e245c4738c3916422424421805b18a6032237dc3af024622540b045fd80320ebc134887102b9149e1d7843b1449047e1d785fd00b6047c21d82ac823f17f44c6842b0d0a1eec2a2805b10320ebc12b82730a4e040408f87dd122e30dc0b8452784de141c21583af0806056448d82c711ce2c8442185270912349a2fec42b075e2b5c21d8055056e1cec31b45918ab2169a25ac3d31a1910ae1d78277197a289444a822b04ee0ebc51c85fd049610ac33b8cbd096a28a448488f3041a197c2c88bd90e7917f613b83af1472100c1d4811b15ae082c0498099045632f437d83f7096a0034007802d005209344458163145e1a8425284a709fe29042e681a10bfa0836484890d11e6239c078820c8bfb241c47e890b123223c44728373195217f44884a2f84ee1e72514ccbd0df6245a4c5c0131236239c48488ff121a1c042c4856b09be262a513c3af144b22541564a23858a07ec04b43f585c20fd2510c4f9012d287e4a085d308ef1cac56889df064611da50dc2c509f2175a506c4f90bb10ce619c83290eb10f9e07a89df081e10440ff83e6941309c448e453b923a14ec12b8101072d27ee2ea85d309ee152a4f5c4a309e217540e585ac93cb36c441b49dd8a8a2bfa287c50f022214a22fdc0a903de16f2013c1a3004e0692054c0a90b79149e4bc82550b121b9c29386e10bf63002054c0a90b71270639e89c0914b1cfc4e0468b925a21ec65642438d161aea077c0ef08aa229412149db951632243bc49d989ee080c2a285d88c0f181c0918129152109fe49a887b17fd049608d80f504fe049404b49d784ae183a4e9c3690b1d273631a836715c1272e04c800493832b5c10884ee93731ff448849af82d205ac49849a788d618324d2c35d149102c618082fb0162270a112c22505f9268e234863c8b9f14fc2e7499f86a21b4a0fec1fd0422025a4cec4f70935266627e8ad68aeb08242ba85d4925318d449445eb87c617ac10889b4931315cc4bec579095125d609183ad041e05844b7c05715ad252627b862f0a7e11a449389490bb2126c56c8024924f1cfc10881fd124d21960eb8982903f207c432496785a619ac17d49618baa0d8c2ec495989e21762495c73d1255254e1088ad6929b13e424a494988d214fc249494589fa272a4a0c5d3017e173a49bc59d17c124ae2bc8710925313dc36b44c18936126426084a8924f025c50e86950da9248e2a2820f0bb124461eb843880d7187c03540058dee00120f5c6f903d504ee37b813a84a31c0412843058e020c1210bc6f3042d06be37c81ae83a31bcc0e846f18de2311a37dc3b10df5106e311841a8963197c25840cb8dde032a316c6350c5909a61d8826891c7150c47147a584161e921f9c6f307e5155637985548d0b0eb434244ef875613ba094c0930251005e39d80168b5f1bbc48d45478b5e151a2a6c5af0a9915262d78548842716bc10945818b5e1602280c5af0a0114162d7850489ff16bc27f45a98b5e16a22d3c5af0b4d16ae2d785aa8baf175c48845d58baa24422e9c5d31221173e2e789108bb317644884211842224420fbc1f7122107ee0fd891083fb07f448845978b2e24422bac575122115ce2b98910841f083c48845418a82244229fc53f122115162a289108b97172c48845cd8b9a244227ec4fd122113e627c891089ef13dc48845c78b8e24422cfc59f122116862d089108b37166c48845998b3224422cec59d122113c627889108af715ec48845798af22442275c4eb12211cce39989108407080c488457d8afa24422e2c5c512211cfe39f89108e731ce448842098412244239ec73d122124863468a28802f1cb439c80168b6f0f9439d83670b6d2476234861291bb09dc51c462d86ce23e20d9c66b0c59005e0d980390026005c00188dc90830f8c42049158a0e269a37dc8950df5243e31a8cec84d3082c13444b58c66016c25a490584ee0eac5598ad691f71324261849c91f30ec455248f5847a2cd2471c46908fd2386318861091bf117c2ff48cf8d1a194a45dc6310e760d9c333868d0d9d10e608a843891671a040edcaa7130105060a1814103b62a2a135c8bf13de09ac0828ba8913b0dcc1ea838891371a9c48786930c62226639586cf1b96072c4ef831515a2105a44bc1c70259224e40c8892912b015456b439587be0e52449c3ad06d7110c1b58ad69123040438b4877808e01c43b8876687870dcc07980f101c22cb458d83c287070cdc1c14875875e09dc15947c98f9221c608f809690d30f541c74863832a21160798bde907309544428be28ccb20e4332406b84c2176c1b8801301d601ac4dd8b5d15d2043408487e50fd6118c442875d104232c414a803d0f0121062f5847903f229fa3d2c36515950b4600582d106de1e9241dc019159626d2189c31304f910e61eb8438906709c430848278b1a2e642de47ff81ca307a2fbca670246150450f444d8c6a13ec226458f8bee163a19ac5f70669136626c8914885710ac48a42b3856624523fac9dd12291f3e51389148f8f346448a40ed81da24523e0c9af12291ef666f89148f7717dc65c462d8c5a24523dacac312291ebe47089148f47345448a44b5896a24523cec9db122914ee29d89148f2f279448a4791956e24523c7ca1b1229185630a89148f1b) (ReplayFast.packedGroup 6 0x176c30d80c9029201d416388e71a3a21fc5904075813201440438903075e049401980750166239c15681e5031505262838445005e17b40ac8879110221f40808255109622bc29485190b621b02064c099010e240c02883af024a07340ff80bd11ce062c156404b91d60ebc064804b02be0034028824d069a0adc51182d70292245a16bc35d121d052609280c9001a093415b887500960ebc028834d0292239c0e680871206000c48d8ad101321ea40c5c2570c36176c29187bb0006246c0c589d0856f2424126805100960ebc1a6814911ce049415b82ad04ae09dc0788760856f012c043890306ba2f5448b82d703f5057e47582b7024a148c1d780871206000c48d8cc304ee012c56882c51212046c1ad80550a8e057c06b83fe856f23ac02580871206000c48d84130292239c56882c5081a23fc09282b704562c840788965088d0ade47580871206000c48d840d15a2012c209814911ce0b141d78055024a23fc2918cc304ee1eec1ad809904ae10540e682b70fba186448b85db0317141c1b98b2101e2210c4238c6b110a22e4437858b0b0a1804381808d0cfe260a025c0c9010e240c001891b024a148c1d7804b0236103456888ff00aa0d6c401815902c2239c06b83d10316151c59081e50ad621343f787ad088e064c1158061056e124456540c9810e240c001891b075e19242d7404b875e0034028824d069a03241e088e7058e01ec27781630096123468340c9801a014404389030006246c1d78ad10f52095c13b8909024a118429187bb075e021c481800312362b44683861900a2062c2a3816102c6040416388390192239a1e0c0871206000c48d8ad1024a093443a83af00a2021c481835b00ee2b2c1e084d703ca26a459045af801609bc2d745fd8b3215cc2ea45f78fea1a4c317840b88d6185a204c45f19022b120c5c18b058a10220c5c18b0813000c568891a831710241d7818b04ee330c3d4418b8a8a24241d78091031604941e0800d0236330c0ac825701ae1d82204c3af0bee046c048818b081209dc6de4409875e17dc08d8091031600341e0c35b07810ffe69d8761045633121e0cd0700ee030c27c83fe8777016c2a2899c8063113401887dc858705ac0b3898282a31ba437083be82530eec37283c0824b0ebc48681290a86049423688dc824b243409485430c421024091853d0b06072c16181250006242448d88e70e4e1ca42d181508587243409183af137a003448681230a7a01440e58583121a04a42a1862108120ebc09189bd0006242448d8ad10e4e1ca42d1880311ce05460a8886d126a297a0a8c56b03ca29c42dd891709ae0d541614129921a299c4868151075e048c4de800d15ca17f455e8a3904ee2a4405f81ff0132035c12b81bd1366073431084090252000c48d88e7081a1c9c394856b11fe102c30c861b0cc1102e2ed8373002611b422f8605111e221c3f787ad126a21ec1c7822b048a08dc12487e10ee6086448b4151921a299c2fe89b3075e243455e8151005a0adc30c800f147209dc0918a9103fe026406b8257037a073431084090252117c23687e10006246c47389170bb6004c206856b0c0a23fc447888706e6088c20545fd921a048c1d7816100b6015451c827304ee17f404b4621921a048c1d78541147209cc13b85f71522025c21885fd839611b458045f780aa0b140b0440b8fde1eb449a887b071e086411b8772825304a4204c087120504a61d78123137a04a4476864f024a2d8c006412987b60ebc091840b0812025c02a840d002604a40ac85f7000623a22fbc3af02462e1a2d7cad11a262c5c0c5800c8a4f11ac38d44ef875e1f22092c3af147209cc092434d869a2cea25ac0511a0910ae6168b2087ff13f431b422386e612d2064c8431641021e27780c90856176c04389090d0a243428383ff058e088c125862d11e6245c68e887908060fdc48d848911fd0ffe27782010856021c4848685121a016c1d783ff13ba2b5c20183a71566246c677891689df032421585db010e2424342890d0456239c1fb88ff0a0e03c422387e509121d521ffc3af07fe00640ac444786e621a2043c0c9045610ac1d7847108da021c09183f707fe22544de88ff003205840ac854101ae00b4163800d11ce100c56b8d170802004c1b983d50ad6246c04c85f70b060e3c380854f0fca1fb43fe897910960efc390852102ce1a0c34384471305021e064822b0856021c080890d0f760bd62308ac51a1e047e2ed861d12ad021e1d783ff003222540b0890d023e0ebc1ff8019112a0564201891b01ae10ac0438a7b122d021e56b836501920ffc00c83af112a056401688a50e7e266456582f50336021a08fc4710a8d032608f890d075e17f440c889502c2047c20c80c902b2035c293826f04ae100c21583f715ae150447f85af1236245c4018a650cfa188447388d111aa15ac49a87db0fc503261d7842b0192206427785fd112a05641b3890f07ee0adc30c80d70796242447f85db08960dcc19782450b1f0fbc479411f903217f41d7889502b2035c29382570856047c21887611211021e04384d113d510c602d854502c1047e21580c9103213bc201811f0df62b5c218858f122d1bee29185fd10320ebc56b80550a8e05822fec3a70a4f032440c84ef0862289a08fc42b0806246c1d78cee81931cc448d873d023e))) (q (q (ReplayFast.packedGroup 6 0xade19e8a0a8567095c1cb4277801e23da139cb93126109be13a88f88317075c0c5425386f21c041df8b7b0aa908d60fe85d30bb2168451042218d4e23bc31a86ce841b1ccc49b41b9990a07aa0d6c885128e247c1338480831704240e8858d0371057e34783c50ca5054639e8710827b25dc29b413986fa12fa092c20f0a8a25d4221840308022b5c0608a1b1a7e1762071c73f1251032631e89a6817b1cd420281fd0ba902c63198a08807712cc6dd401d86f210e2007c8eb001e00ec06480bd024a236c09c8403002e02c4479891b002e0fdc47f82ef11ce0f5456b809913a6007448440b187560fbc33784e508062b5c05880bf01c504e6693840311b603ac09c4125817a032401d800f11b623ac6c2840307ee23fc0928139922e246c38083730026176c30d822311e60fbc4e08a6511b2234446a87ef126a21ec3d887db002a0e340818cc9046e29a4123412587ee23fc1b98ad70756005c55982ef1212176c30e844b11ce03741ea88f3065e13941f7866f045602c208bc5970abd03761e98245065d007607283730bb6091430e838f003a26e43f240c9801e236c0258cbd11d5031e2cd85d4817b003c057c04b11b500ee00788db0076012e01c8902807723ac025803b1211012e13b86330756100456b8ad3156100ee00788eb004600ec47983f7009623fa02fc7ed0fd6212c49d8ccc80970dcc12283d31b0a29dc258403b95ae0d641d58277162e0ea401d8a6f001a1ea412580b7015e08a402582f10e0e3562025c3ef060100ee1fb82770806024c353803b0c661e7433b86a10ca219341ac83ef05fa270403c898a80770d641d582771a4a0ad45378ad700b211ac309402391d609dc00788db122e18c4011835d0072240c1d589051a4a29bc293402391e623ac0078013122e18c413b88db1b0a00e448183ab07ee24141b388ff056a0abc68483d306e60ea401a822b00be100c080838f0132246c3f287ed0e021ff44bc879b077e0ef409e81ad05760b043c088a90d121c62007c8eb001e245c01182770c6202f2011c04b11d6021c481800f122e000c48d81250a460ebc237803b1212016c31a80bd04e6008c0488ad080eb2c8407889c4804718d41aa87dd012e008c4d6403b91d6012c007803b02be049429187bb11e6021c48188ff079e118403a8257131e223441a850d131e223441a888710f6223c3f7861d08c2176c122837301ba34d41c786630cb6031c41b8753057a088203ac8eb075e021c481800312360494291800f122e1eec064403b922e0494291846f0f76021c481800312360ebc03a89090076032656883a900aa0404338822b05e902f604389030006246c1d7895115a101d631a83ba8077095c09285230f7623cc230898f110e223449a887b106a141c36e844b14ae047c3be86630cb61464063801b046a1544498402389f6008a007c8eb010e240c001891b081a012c03a800f0016001c129400f91d6021c481800312362b4402a804b11e623fc1e7807504560cec0928523075e004c32f80bd001a00ec007802d02a2056408080c9022e2774484820d0a0e298c225818710f2220c44082550fb2212c50082e905da14642a882c1097615c208bc2770cbe0dcc00980871206000c48d8ad100aa02641e7833b024a0ebc08b89090c6604e424b840910b2205c3f787d908520e3c17481d901c20aec15e893e822f197c1e7833b0c4e045c45b88ad102e1f6443d842908420ba417681e503b20aec62e4151810e240c001891b15a20f3c19d83af039a0b140a882770ade18cc2148909102620a408b415183fe239c0788222817b23cc04389030006246c56888ff024a02f4064c013079e0cec28380c8817b021c4818003123609bc092852315a21e7433b83af0e4a1a6439480bd0c66184c22f8055056a02cc2b78139137a0404479865f11fe0dcc0098099079e08ac19d818b030e36042ea82b3071e035c0d08165148203cc204854f10b2214440287d910f6054441742b38fca1fac49782551052204435e852d0851062e47f837311e6240c1e7822b11ce2b7c07889dd071e259459040bd91e6240c48489e304560834484862711e6197c481833b058a15f42ea84d71162298a03ac04b11d6021c48180031236049429183af00ea104c0af818b04ee0acc661846b017a00320c5c1250a461eec47980871206057c47f83cf0a0e000c48d8ad1067603220afc0871206000c0a4c40d1235032632f82451a3a220c3ec82ed1102212c43c85db01320dcc11188b901e603c43828b71089e12ec28c40bd8f5e0b7203ac8eb010e240c001891b15a223ac092804b00ea242402888f3075e032413b82ad016602f425184590066035c36d40bd800e024447583af010e240c001891b019209dc2068185024a148c025807508d61ebc25488f300a20ab405e890902920914106857b19c9052602588f311d6021c4f18902819323ac0928523009601d448487bb08c205242a380c900a200241d7812502c60584163810111ce10ac5624149858a23ac02580751212049423085230f76014447983af029205640808ac510a221ec68e414991e6021c48180031236035c206822311fd01d602880871206000c48d81250a460ebc43a846f00ea151456882c5129a00bc0b14075810e240c001891b15a2021c48181250a4621d43dd8051001223cc19d83af0cbe) (ReplayFast.packedGroup 6 0x2bc207dc90301f61ce405c803911b60b144c485d481f71ce405c898908ee175205cc7390d1e1cac333868f0ca6168439c868f0cce0dd43698355062a19fc10680b90bee25ac13d840d05b102e607d85c50e721a3c33383750da6168418a8097017228c41aa8a1d145619fc106846f0c7612543438c6300120b6420683b302c602ba07dc7390d1e199c1ba86d30b420c5404b80b314620d5450e867f145608346b1865302be09e420b83f50016002416b81c50c7606844ec80fa86eb168433384fd06ea025a39fc7d910b11cce337824d05f117960018902899b1b9c2f2851c865f112c1c7832f0fda1b9c4258d288983150c02d86350eda11a426684c08e5f113404b472781e20e52368c4a10fa509d602d88f901da09d4368800c8e4b34d44984289939e2094314844b09be11f4020847511a221b43f982890d0219ec3928781118a232c4c347258026053c1ce8c648513273c41286290896137c23e88ad0fe6311414489808c87190c59642038406239a38fc8b50b711c6e590884312f22862383c0d307911bee1ac858f08850c9e19388e68deb112c02f41418aa6076c0a08c9912bd1b7e0f48c990285143e2b9850e8dbb0dbc47346db983a1d62368c019019d1b0637185d4847307943ab406f866e08e403746b98412239a2a8c8ff048222720edc55103b50d1e45983470d8119ce31a830c89731cfc25c42a18ce60a8432746b78162238c006469f991a31da344c70310cd1a161d68819081117a61918a228bcf17642ea85970a95132e236871e897326d410885e888f3044c1cd44018bce11e209dc70102750ebe32982cf012d0ad630e844b0bb611843428401099612e441189ff075e11d2140c281056900ee283803a80d7090403540318122156c226803119fd0b4e16986528d0f00bc63140df8a16037c28d433f867e2b8a1e2c45507890d365c785f514b217c432e80430bbe0d32074c45501d22962342c5070bb6112c20087f8896b354c39b436186c223ca18dc31b11e50f3e25a88f285c30b841e7421b85c2086a267c4cf11e519fe4cf88f287cf0f9c47945eb8bd623ca33ac9a511e5089611288f28ce7259c47941b3836623ca338c84111e50b4616888f28cdf2f54479466b96de23ca076c0ed11e519a63c888f28cc31ed4479427985c209e2327c7a111e5192642b88f28c4734e44794233846623ca1a4c34911e50dbe1b788f28c4336444794609961e23ca16dc2e105b5181e53f88f2851b0a344794605957223ca1a8c35111e5180651e88f28bc727c447945e18fce23ca2ebc2e1135901e603c88f280ef01dc47942cf859e23ca179c2f311e50b5616a88f285a70b4c47942f785ee23ca2d8c66b11e516be170867480f701ec479435986b223ca040c2e101010216170808486db0b841b642d985c20b6217fc2ff11e50bf617e88f280ff01fc479458b8ce623ca127c2e1049d0bee17d88f286030c0447943ed8cd223ca1f4c3e911e5093612688f28497092c479435d86ba23ca1afc35f11e50c9e1f688f2807b00f45dd431197da0c9c12f83108b0b272c4da457b8a82174a2b8c3230d3d15be441884d01e202b225fcd2319ed02561d8809503f22aba157c56b0b1212fa156c2ad055e016c31b4551861e260217cc2f911e514b637e8bd6819f0584067816287df14ac44787fb15e902360f7808c87830f0423343618ce60fbc39d8361099e0a32294c3370d71149e32f88c68663109419887588a330de445c450f8b2e174a277c4f90a9513a602f8a928997176c26544e5896224f414f44d389ee18bc49344cb94d2100443c40dd86e6037220dc62f0f09100e3a381d886131b0418486b687a3188c33e84df09c6136c2c4858d12b6178409b8c0b08350a1e48484031219084e333864d0c2e268c30741bd8b12141c4ea410d89960a1c30c82610506246c00189030c5218ac48b8909021a23cc2698371037a236c1b0828d0cde139426c86cf0dae360434a84ed09f612a404b855907f6071c3cb83d0837b000c4818361072604d41db84e9051a19bc26c86d7037a360427b80bf042513a6001890306c20fbc22144d38c52245c265891b00061cec481428b89ee248a086c62b121218641308257021a2474486410d8996246c00189030c52245c13086190c56242439d83710516096412b8507021a098c27284e111ce08042c484e910b21fbc14f8a8911fe035c36f84d30e9a12a2274c6f313da143c41e44e58e7613dc1078545124226242ec410d91b63614086896889c30f7c6a544cb84c2186412b86290fea245a25ec10d01d61b42008c2e705d2004425e8876897f240459044bb8bb62da441f448d86e60f546a5428193920a02240c4c911f6182424a44398b42175a18dc66b0ca60c6c16a841688070eb4201896f0c0d10ae2c48b6088530de44fe440b8bc6096c65f440989ca23ca200c6f508c209544428c030ef90ffe1b088f287c70f8c47941ad951e06b440643d191ce23fc48683d500e90f3e55d82d90632183a1e2c5db0896113c12343c1903a15b21ddc283001d0ebe27484e109950ea632d86630f550df61be85c2872f161c626437d8aa217020ecc1d903da1de21adc5630a310d3628c82f58a16142449842f18e821a4c3678a1d1131008e01188f685df0f5c3808cd1022a26ba16ecdc50a010b5e13d872f08150b1e3f7887b1619)) (q (ReplayFast.packedGroup 6 0x12e60d98d6e865b15ac196448186f20e6213cc70304f111e637c847880df0f7c037406b98f601aa23bc6290a4d1186314852888171bbc205443b898612021adc50906b504961d68124852f10ec14b40ab836602aa21cc1b313e9103e0d98cd6881b0da43394361894a0d821fac54514350f9e1b4855a87b706cc64843d98cce233a1e6c0b5098d0dbe54786da869f166448d42ef89ae16ea0d9c1b3046700e446d41b387b6239c1e683d907960bbc048807911fe08cc16a85b10c020bf411583250cde000c48d81b3081a0c1e47b8d7f11d508ce1a783d9079a0f6c47382ef11fe07fc03c83071ba20f641e683db11ce0bbc47f83e703fe0dbc1e5823285df0f3417788fe87732ddc48d43958a4a119a1bac6e70dd20f2c2c783f1048a20b21abc73114ca246a1a5c34b0cca1f7a0c4c9090236112c0c48290865b039c0ef819283f3148c238805b0832264c3208ad303f21d6a18ac3cd183901de048866f00ee09341804305881e246a178c2710c2d0bbe00182dd93be246a16bc4c309fd0b1616a86528587167448d42bd927223da15acb2114be1062038c77100e10a2e16e86cc82af1b143618156835306a4473427b8d2a0c7c30841a187a6068213cc65b0f11096e45f889f0dd9094e2c48c2e846b13ec38542098ffe236a0d0c94f113e22fa09ec96b0ca5046e3158908820f046c06a40fb8aee239a071cbf11261031e09e855e817b0ef41df82c902d61b42013c5970af5006e353801b123602f42b980e3051a03ec46d8245004e23fc1e98bb30fca1fac3fe89791276031c4848c7b023e094c01140c78036246c07d88db017a1ce42b980e3051a009c47f83d317661fb442587e50e0236142a784f7020e134c2ed84890a0e031c486410784aa0dcc00985d90baa14fc2c1890d0a0e2804083874f04c61a2442e4027817a15cc07180fb1b0a0a3412280271376057a013c739017a15cc07183e50e221954013828d048a006c3f287eb04aa24ec0d08a150c3e23ac4e989b483431ce405e857301c60f943888655004e13dc07d88db09a625242ea890d0b06202c0afc3f711ed009e05e857301c603ec6c2828d048a009c48488e708960e54096c05f0fda1fac425893b099a17ca063c5970b9d009e39c80bd0ae6038c1f88209018e03ec14684a30036179c27e80270aba05f40bb817b15ae27ec20e812d076e132c29e40fb817a1ce42b980e3041e0a2c0d0854108d603ec1f88711018e19540a981a30aba15d426b86c90d8a1834486890908c2057a07dc1a10a821ce405e857301c60a2c07d828c818f038c05e85730e721c442218a1d0d96031a0d0c739017a15cc071828d041e0a2c28785d30946176427e855d004e03ee4738085921a03ec484402787e20694013808481f703c445e872681c7006c2f2891a817b006c48d85e50e7202f430c8cd501c60d9c07d86d7121213c4254861d1175038e05e801b0e7223ac30f862b1212134c0718949095215e44f540e38e7208d205ec0bd0342038c47342518cce233c4b5878c841b15042cf8a2c83431ce42be83f11ac5038e39c80bd0cce03c407188ff07ca1c442b081a1048200dc3f9820d112623dc54487ef0ade242457a823589ee18bc490420d87ca03c425c81a105060ee20d0c3e50cce1ce425c87110ac2107c00788eb11ee22ec4c980fb06e2236c484862508961614613852081c702f4333863f0036246c1ea80e311b606841158241048a003c2c783ff11ee0bec5d982b90fca1ff421441a18036246c46d83d506e603c40098739071e0cbc3f287ed0fd624243fe89790f36212c49d855714b2113c3d5830504a21de407d8bb911d503ee1b3892881c702f4078820f0c7e1ce4071828d0b1e0ffc3428561088623dc1d8893906f623ac3f78507048215bc0ea890d0eda2422071c37301e209141c7832f0fca1fb43f58909109624ec27b828b0aae29642b089cd089e115406f851b11d620c43a58bdf0a0e0af43c1890d04b6252205ec73919aa12a42bc892b1a3e0a341e583e511ce23fc1228373017a0a2c48480f1065d02f639c857912560f9447f8373051a091468f88e7079612ac00d891b11b603941c787e50fda1fac3fe884b127602f407482ee817b177432d85ee81730ef466882bb0585006e05c801b0b32335200dc0e30036251405e40e38e1a02e611a801b01c6083c05c87390bfa25f439c801b017a168450e892481c7006c39c80fb046a08340fe8279017a06842d08a1d01c623aa13cc2350e72006c10681fd0bfa02e44be4235928a006a07dc01b128a03ec00d80b90e7208340fe85fd12fa068605e85d90b3a152a07dc4f70e72006c10681fd050603ec0d085c50e220f9403141a1803602e44c480bc81f71ce400d84f7041a03ec0d0420d86ae2c0a0d0c09703fa10e207dc01b0e7202e404989890469006e39c801b034203ec2bc84f112b2083451180ae81f703ec05c84a8841b1a5c18a86d281f7006c39c80fa8343006c39c8cd501f716642b98a1e803703ec2cc8cd5015e03ec2ce87390b8a006c44d82f10c3217dc12b85a10b961a4c33f86d3064a151438883cb048a2424475844b05221a2c3e2401b81f61674486873901f616743dd8545026a160c3538909065a11843be885110aa21ec15a801b023d03ee05c873901f613c427e85cd0e561a5c04b81c30abe12a20afc5db0c3a) (ReplayFast.packedGroup 6 0x157c16c817c8063008c022804d001611a422f801b07ee00be48688ff13da30a414f4023809a002c23480530e7618bc00d82350b8a26d402f400b80a6128c026873b0c5e006c309860d0d2a02dc0058023076209f4004845d02ae08d42e28711012e26d42ac81e680470134317860d0d2a002c00c80b70c26095c39d840108860ffc1b381a0801702dc026862f0c1a1a5430980530e76002c1b38023054a0a744df87dc8047006c026862f00a6128c30680310d8a00942a48613094e011416d870d016e002c14182570d4e125c67f802b005e001c44b853d0aba0f240d3802304b623fa018c04d0c5e184c029860d016e002c34a873b003608d42e287110ab200c44da81bc80171a54251873b0c5e006c13e83b70016002422e812b046a1c4402e85590932152444b879682571b1c36284431b86125a05bc04d0c5e183434a861300a6153c251873b0036224c3e088db02560a3438886550d8a0fdc0128549074e04c429e81cd037e025c05b8205092e039c22288eb11fe0f7c1228a7d16e60a3c3bd413187460daa012c493004a126a095c73b009a18bc306869500a6006c07d870d0ab20fdc11a805f02561e5a018c25315ba024401883b10261094e2518adb0a86225c003812708ba1cba0f3c1c7037b14f402fc90d091a23fa029c04d0c5e1cec0de8053000e017c3e784a909da19b46e382350e2216b434a84c9092e0174449827d0c25017e0de804d0c5e1cec02f860b1b8e12a433383d9046a13644da82e107fd017e026862f0e9a12a439d804d09da18bc33686cd0dae0ffc2d5801b00be1b9412941bd809a1cec317801b037a079c3a684a909da19b42d582350dae0ffc56b82d99afa094e23484e11219089e122807483cf18bc113860b07b2371c25441bd809a18bc306804d0c5e1e8c39d868d095213b433682350b5a1b5c1ff861304ae26d40d0c8eb11fe068447b405f8cee013400d845f08d206f2029c04d0c5e003402f81e70e9a014c25441bd837a2432029c04d09da18bc39d866d0dae0ffc38884d10ac21b342d6823508ae006c127861308be2b5c00982d900a610ec01980d704a6263216cc8eb11b6243461588f683cf18bc39d81e709f613b4254868d0cce0f644da86cf06320b641ff41e78c5e006c39d8921095219b422b85ad0dae1b34189860b11261524249405f809a1cec317801b0eda11a425484ed0cda16ac22b86cd092e16b436b8695006a014c1ff891d04fa003c46d80e70482077c1ef8a7c809b24240f3805f09461cec00d86a711d6008c1b38371098616b42e2850101e229741ba80b5109a163c18087ef0099130e1b883670036112c39d804506ea0fc409683611b0904b602282450caa04b44dd4375848a03c452e83df1389017e48481e70236006c39d805f0b8a172c1208c7b14be112c261837511b5172e39d805f01e217161f880fb0e21017e32a804500be129606b8d85089603c41008ca707e203ec44181a30fde05f451d88fe80bf0114122865500361cec2258c7b00be303446d8a890ad623dc1f8889286c30ec4100844283cf242439d83610cce006c252868d0516186445d88eb18f6112c2d48241139e236c3e2882503ce2954426837590921fbc49d8a890be223dc1ba889283cf112c333868d11761cec07880e107e2224c47b825108be2c4c23a84d70da60c9450e82910356079a2d6c63114950d8648484a90896006c39d866d0b56297c078884d10921fbc49d85ad06c20fa414683ff098a134436b83010c3208ac58445ad80361cec33685ab14be21343f787268b570fc42bf87108b5315842b5849d87e21c42186c62f0619113627b88e082ff0f242ae85d5016a1814399817e876b10441aa8305012e052427d8059081a0f9c2f084f70caa0a0412285db00b213ec47b83b509e61fac49d85f3088a113424e854308dd169603c81a48b47160c0808796838709044f98ca68303129c31181c30301168624c849300b214120e4c539039216622cfc1790c4514d646f85348b3b07fc04b458180f2030a2b8c07f06010fb62b8856e83ef174c4a081f7012d05061f6867e81cb03940a04187830e160207ec18701f9020e0c380828103061c0404181830e06020c1c187030503e60c380f8833f067c47341a5834a239a0d3c1a711cd068e0d188e683ef07dc473457d8afa239a0f9c1f311cd07d60fa88e680f301e4473419d833a239a03dc07b11cd03de07b88e68337066c4734205840a239a0ffc1ff11cd080610088e687d70fac47343f187e2239a07ac0f511cd01fe03f88e680fb01f4473457f8afe239a0bec17d11cd065e0cb88e683330664473417782ee239a0bac17511cd05ce0b988e682f705ec473417982f2239a20ec7130839166638985a88b2f1c4c2d5457b8e261a8a2bcc7130d4915de38986a08aeb1c4c2d6456f8e56246a2adc5a11235155e34c891a8a971a6c48d44118822246a203c40712351016202891a8827104c48d4415882a246a294c5a31235149e2d2891a8a4b1a7448d43fd87fa246a28dc697123513f6347891a89ef1a4c48d44f18e52246a269c7231235133e39a891a86d31cb448d40b987ae02e2123c6e7048d00761eb801c80630da401843d18dde0f4225dc6ef097504ee1bc813a8997129426744c786b220ea150c24b0541130e120856e897b004c25e439d8de60e721c2c1b30709)))) (q (q (q (ReplayFast.packedGroup 6 0x245c04e890c815f0ee42b780af03f605aa04ec6f90676197c01c81b3048a13cc1b887e50fd6251c3eb893b08f20ba417684b112120274034806507320e6c185821d022224fa04ec4f3125e204446d81fd11fe278415d809d03e1078603989030072236c00d891707720eec00981b304a603c447b821f0fca22140f082c30a82017c11f867713121d442ab81010bb6186c29a41e1877200e446d83bb04a623dc10f892f10221f944a380f10366006c48b890d0a0e230c484854500b609b4237827d088a113c22a8499051623fc128826f05520a9c0f0428b80260dc42ed88b9128e268434484810e0a0444132893083c30dc423c83ed0692284c47f834503c22782137c03911b60eec47b8253043e1f944a381b301e22434461890904da11bc02d854504fa1114137427d843e141c3f6884b01e21472137c34f0ab60aac4a684eb012e12a42a5831a84db15141dc863304da15bc057855703f626242e9426d91ee0dc400983b90ab602bc4eb839884a7006c1dc8b510afa1c442d8858b09520d3c2af817d02ee15bc1f68525082d090e27b86310da9083642c82c710a106463ce831f082d05ae0e38430825f13dc330407391d6240c01c807311b502be2a285250aae288c04b8989141901ce1dc8073120602bc00d8203025e0b0c1fa805f0646083404b412f921200843f5893b04821fb442580f10a82112c2f886e70a3e158411f402184820082039c903015e06cc0398545048501ce48180af048200843f6884b01e2006c10187eb0eba24ec4868a570fae06cc01c80730666042c148812f0726245c68e865f16da2d241188ca7061609b422a87bf0ed6011a097c24100421fac3ae833302160a443f6884b01e2295c3eb87e5128e06cc01c891711ee197c1b8847904ba070c5a486470eb101ce48180af048200843f6884b01e2006c10187eb0eba24ec4868a570a0e1d7c3f28255036600e41298909122e0d04085803500e6159c5bf881b02d6176c2378639025d05ae009826f08ca160c62b4073806a245c078824101de086428f844500e611bc31c849880e709bc2ad841301e2025c04c80470ece1dc45bf814900e623fc0b5819084df15bc1fa8525082a025a129c01b122e090401087eb0eba03c43f28947125e20440d98341021600d447b83b304a223fc4d08c67084509461828a2302c2040442d4243921a2424078891481171d9c450804701160294121423f87720b0c02f85e90ba5066611884dc815f0664057408188d202020ccc8eb1206006c11f8199040718a448b4199866608f410182510a8a0ee40fe88ff053e1fac3ae893b10520a4412b89170cbe0662128c2030afa245c0d98333047a197c03187d505da0184128888309622422128c1b3047a1fbc1c88a1701ae23fc1f581a8847f23ac00d8903122e080c11a823e833318a45ad857d0bb2174c26b82c303321aea11fc241142e094411f88fe84a309040d98391142e035c47f83050822025c03c857d035108d64978811081d020e2088305010606a2113c705130507f62be83b9040615142e985d90ab613e41828096811b107c56b8099011a25720f3c64d0f0906f62c5857080b3057410289b4809b15cc1ac83f903fa26d4228817f09f20164026400980120b7c399415781d6055a0ccc6771336185a013c573041e009a0aec17d0b4a26d20abc4b315c504f61ff860905f60c04167819d033201e403d809715ce0032098c57d093904ae4a9866a824308040d48159033e03ec52040c38cd6081456b40bb842230ca05bc36500a5020e03c809680530bf417d80290105024627d86d2810b245c31389088103155c09e8616803309bc00c401d803a114c05c4063925e21f463e405f858615ba029c407080a025a026c2f30185007e00f873b001613dc2038a1d080a025c186875507fa15bc02685590a520a34388846b0caa183430c863100ba24244758d7d048a1294197404d8e76002c27b8407143a101404b80530952006c005873b09ee101c2b785a707fa1d5450e8405012e014c00f830d1176199c6b1825105161b4c0c3852f0a62186405d80bf08860edc0ad80d701ee03d400682d3009a01761e988fe809b24246be8245065d007e39d800b09ee101c50e8405012e1d542b7801b085e10cc00f8631009a169c029830d0952199c12886d30a5e14c405d8161121223ac63d88da80a719b427a86d2809b002c39d84f707e2163c2038a1d080a025c186856f0a52021200fc00b0e7613dc2038a1d0e1e1b3a005c01f009a18bc306800b009a11a400d83e500be0fc200fc023003e1a5402684fb012e13b434684510951007e005870f0046002c1f883e5009a18bc00d873b0dae16b4220801f00a60094031854300bd007e39d804d0c5e002c2c783f1004608d42d686d7088210fc34a809707ca006c029805f003e020460a805d0936150c031405d891e017423f812101fa057200fc45709aa007c24b405388d2017a011c00b0ac20fc42c783e507960134317801b004611a4029854311b623fc0ef80e717660dcc1228a95006e1fb401a879510da212c09f8521020211143cb84970b060bba029cadb15b2061a017cb79092d008e486800b07e2163c1f283cb003623fc1b982268017014c0118045009a002c234845f005e006a029c053012226d2029c01b009a002c23485970062008c02280530e1a) (ReplayFast.packedGroup 6 0x18940a586030e961d1c3ac81d9022602aa053c00d0ac20dc40d980c50c4a180c3a5874706de1d640ec8815015621cc5f7407d8c3606cc0d685db08960ddc1c282490ea61d1c46581d9073d019e5a886dd00ce167c006406780f60934300405196a2019a019c5290f2d0026481823316a2240c02f801100e623fc004802104ae029c4fc8711006618cc48e860f0c26243429284d308be014403c807f012e12a40bb855e80a323fc0d98013044a0c94337842503e620340d482550a1a0142019c6a71212021403e844b0066127c32b8be70246220c28987ef1525029e02f802104ae18fc2ab879d0c2a01f2010c1b3002610e424081ed0fe6251c496880d07b625c4010407d86e206cc3538909010a112c1bb80330ac615a441880a7065e21141c240338366112c1bb837100fa180c04188170fde00841ed40099206004403988ff16a20e4c02f86a70caa162c2d8864913f2153c00485230a0e00cc028813312120214091405186e2141c13181b30026035c07c8a9313420dec10a87e5022215a402841338c66016c2d889f90c9201cc5a881330cde03b4006817b0322068c292859c826707cc0bb81a282470dc413181b30026112c03e83770ad22f7c2f6838510f208dc028c689126100ce07b807b00a209340d48033039a07cc22c84390cde18cc65b40098a9e23fc353805f121a14a42af817b02ee002435b80850245002607b80088247243435b800d1212085422584df00fa15a4274844b01e603843a3881b17be119c5aa400980f601441268733001200cc521831d0c2a1162039cb510dba01cc4fc810780ce03e607b80f5001902d6462881d0ada0c22056c44f04fd01ce2d880728107112c426888306b615b4053832f01e60d3203ec4df089606cc13f8603101e1fcc412886d06de216c23a85b9103a0e52025c07b0019008618a81b3014e0cc2008c8eb0096240c010801100be03c411c401180be240c0108083015e236c0d9824f047a0ccc48b80b501f200444fc871107d623fc10387e50fda1fac497884b0eba1f5c49d881100fa12a42a780ad020e187c39b83110752046e0ec8422820f13dc31784131b960db436740ad847a046c21080ac80fb1c4411e805f095602b409185db0c3e17c4148844504ae3054030807d0336065c17382b90452041c006412389ee18bc6e340ad8236242422580ad06b6218c2f84011836608f4199841309fa194c0a482b911fe10541b98207012e1f943f580991b961ff43ae87d70c320ef408589f70896004207cc1b3002619540a488ff06e6081c6c4816b0fca13dc317878504aa15bc306890d0b06327a05ac1b31afa1eca041c1b3047a18a432f80630f4d0086481805f0026020c01087e50fda24bc442884b1022297c59084e71212236c05782b5016a245c486804502461e3c53385370bb6187c22f85270bfe0d4433b86cf090a19fa05ac1b311ee245c48681d509ee106a041c903010602d45a88241036602bc48b80450e2203ec2bf84a9029213f420988ff0ca60dcc103841505721f941a88141012e1ff436784fb077a1864484844b13ed02d60a488ff046a081a041cb510366020c05788f7122e011438880fb0afe12a40ea84f70ade072c18d40af86d2245a041c341097223da039c5570589019e04181ff05b9017e039806701f2054c219807300ce03e43aa80af02a60fc407383e511fe163c00d89171226060c161805f09ca02d4484853f0ba502be039806701f2244c46d86b302a60fc447f820f0df6021c122801b122e03c422382230fd624ec2588909015e10c44ee855b058604ca0a9c9130176014a07cc07300a602643aa815307ca0fc407c858e83f70f14290415380e6244c1fe80530422019c22180c1016601dc1af80990eaa03e600d88ff07ae23ac48b820308f602e203bc57d03521b040d2406780e610bc0398067122601dc1d888db0756006c1fe843701f21c440c182c300be175432681528307243447b805d138d03e603983fd00ce244c03b83b111b60eac00d89170ac215f447f80e7041a017c05ac9890446155a03bc07300ce0ec446d83ab0036244c2c781fb05860ff42038053080a10dc03b87111282175432a85b10a7e02d4042800901f223fc07388f712121bd437640f98b4a2e5c0d4407780a6101c1fe858f0762236c1d5857d0ae623fc07c81830e1a01dc2be898911ee0a841ea899512fe00320fdc9130762236c1d58053086e07f40fd83b10756236c2b0820d921a055c47b41fd8b06243447b8d7d17f907ee4a084ef0ba9019e039875500cd07de1068a0082a713142d74067876e01cc0a983fd11fe244c21780530132006c475891711ee080c2a8837901e2004c1ea87e50fda1fac05c875103aa251c425893b073207dc2b783f50aae05ac4c4806683ef0b0c1a7890d0c92044c0888711191a1584077415387fa23fc4898053003615f41db891702a613940e2890883e301e42d286e3035102e632f823d00c6013c40087d5077a01bc16080b8838b13e44914153864e1ae448983fd080e014c2028607088601e40d485a501ea054c0e281f683c32434484863d08d611243098111056505ae484811b0896070a061cdc111d5027619388f7075a030a039c1e100e6240c01c88db0036245c1dc8283001e23dc04e854100be08fc4c48d710aad027603989030506003c47b81e10036)) (q (ReplayFast.packedGroup 6 0x1e405581a901ae051c54480330fca1fb43f5890d128e0954425893b0a0e29140818b8f03710146003807f050600e4003809d00a2245c1f7837104822bd415187f30d561742028c0070072011414689f900a613f46e580910c7500ae003817100720c9c02f80710d4e01440158277001e23ac46d8d8506b202ac04d89090a9a00ec486809f0ac215fc5fc84ff006a014c21b8580813f1c443248529018d026e00788db11d618cc04d856f0f0a07f204dc8eb0c66003c6c288db04ee155c4fc87110b16192404d890d0a9212cc4c88387088a01f42d0822b08be182c15884bc813714a40dd80328057001c01c807100a223ac007805f11b6001c01c83591b0a05c447b8d7d013600ac23689090a9a303c48684f10a65026e19380ab07fa15bc0298437013201e40f885610e1a18941808005045600dc3f9402b88e2001c01c832706b202ac6c288db0d4e017c33b8335011608ac17d81bd05f216c4324807900560fb4282852908de1524155408b8c36176c4dd87ed0fd60e1c425893b02062e4c5c780e9140e20c2038c171064e107c48b88eb11de0114055828d13f204f427e8d5c8073027c01c8007003e245c314865f00e20f7c12280630faa2d2404588ff06e602e2045c3fd000d01c60038039003e027c122805f122e197c19b862907fa23fc02e837300e2236c6c2884f00c6070c3f687d5089e11543cd884b00da2e4c5b8407186e604d431483370cbe09141e9829f09ca018c0e187eb115e1f5422784550eba24ec176810b17e2026c038808a813f23ac0038277013e236c01c801f122e197c122805f01d601f43f287eb070e251c49d890d14c62424319842d1239027e003809f07fa23fa04fc09f11d60dcc1ef82450072001c20f805f06ea01d4484890d0832016c3198469095a07e205bc3b111d502be20385910add02ae221820500a5019e2b580e701be09ca01cc00700ce00e403fc8db00d60a4a033c8eb00be001c01c806702e209141dd807f014b242447b84c300fa36142d480fe80cf019c03fc9171a3a220c3f7824500fb09dc6c289ba80cf09dc1b888db02e2091400985db1b0a26ec3f287ed070e251c425890d02062e4c202807f0ade19dc1fe805307320e6c47f809904ce042413c8982807301f401c800700be02944848067014f09142b583750dd6283a033c3f102e2019c48b409f800e014602888ea80fb00e4003805f121223ac13b837106ea014201cc0070072027c03e4091880e014c50e8090814b2a5c149409f87be23ac0ea829280fb00e4003807d0eaa23dc54b88ea80fb001c01c891711d6133c1f88067912623dc1fe805d03a900e601c8917000e021c47b8051048a0f7c68e837111061fbc078838e8073001c02d83b1010e00e2028c17107e202dc1b0403986ce18d400440118ece21840248595014a16ea003c007120500264f48280800f00e446d8009000e004402f828300a209dc1b8837509c2242448684c1122e0cec6214051850609dc078856b048a004c1ee81e51ae20f6c1b88917015e1f943f6892f06ea251c3af88111212063c0c9806900ca014447f89e10902059c0b483291421014631a83b48043257c4ed4009920600e446d80070022017c0048903050609dc27987e5128e216c08089810fd624ec12a8369048a004c01084710c6a0144133826500fa243420c80670a3614dc03fc3690a52149c66a83e7012d01f627987e5128e216c497881106e206cc28384790222098c3a587470672046a033c5db06d215bc2c181cb06aa1b3c32a8cd50bde14a42fc8c571219014631a801309ee13042b7840d121a160c0e5809718ae117c13d4021850609dc484811f0c6213dc3e3856f01f2072c42d898106aa040412b82431ace113428080bf06c601540ad400980220a0c13b8903000e196448b40078022017c48180070012245c0228369025e0a0c13b802107d223fc0d986f703ca15ac10f80f10fca1fb449789470ebe2044240818f032627841338167013e0462010c03911b60a0c13b83710366079448b835d008a1c442b0821f01e2352c3f6890d0ebe212c0c982b514be0184484830100b618d4125824d11f600344d581868013245c1ae8369008a0a0c5a887110afe03ec254800f09fa019c36786d30c6a24cc2804007800e00441418276800f240c02f84af1206002411980110c362d44481805f036606b400389f900fa014447f8021018a099448680ab0202029c03f84a90a5214dc29e854308d9029e0d980a701ae03e4549824b125e0c044088d6c814f06a40d381cd03e60594213866f101a0bf43fe82b90251014636e80f900a101f64fc861b036606b45a886550b1612a405388ff0042099403e8909018a24344c68529158202ae4d080ab01e6038420140c58042099430d81b3035a0dc437b85070246098c2b480c502661d1c34481d90289031628381b312e2038414587e480fb137c03e86791405029e36e8106800f017c30d81b3035a2d4431f85b100ce23fc010825704ca01f4484805b014e1c440a0863f094e03e4003800d018a04cc486898d023a2b940ad84d3037e07fc1d7413386e2141c09182631285001e003807b0352069c0f98184814f017c5a885b100ce23fc010826504ae186c0d981ad0ac2048c48687090266029c0a0c24b0c9d04ce03d824d05fe0c04328866f0a4e15ba091c3710366) (ReplayFast.packedGroup 6 0x2dfc3708b8880af091400380050cfa0a640458276805f0144010c0050c3618a430c8007026a0914238865f1b0a09dc03e88eb035e1f943f687eb125e24344a389790f36212c439893b105211a408184cd0be6111422a80570042017c35e84d70b6a00ba02bc05701021ab438e408197261af42e086810cf607a4432405f8cee10b430a40218b1a0cac19e86af026e008462782bf0c95015e357871c80a3236c00280070006240c028847112f6029c4758337048a004c32f8057121a162402f88f7010225bc04d809d87ee017204dc3ad07ee0fc41008159024204040308a010e7e0bb2040c3ad048a004c06b80f907ee1ef402e810103ed017e28380070b12001419b824506e2098c02f80e101022a645e8874710361d9c232804713da214c05040818a0e001c2c487c30f8a1f2c12a821710f621cc0f580430151017e1b8824515122ba43f287ed0fd6097412a88730eba02840f54057800e000c4818201000a0cdc122801308e2148c2348543050e23dc1b8805f00ba02044da805702c6035c5448ae90fd6095c41486170cee1182040c005000e11a42a18003120611c400982010a460a1c47b805f00ba0dc41f882450102026c2b089f90c7e02740ad8101136a02640558879128e216a055c007000a197c5a785f50dc211142278b41092a04dc26b871f08ed02762a1814d0a71026e2a18469000e068c0ba817d0b3214ca040c469096d017e1b88337048a197c56a81c300c61fac22288af0eba11dc1718a9880a3236c14180070006240c024809b014e18cc03982450026021c100805b04ee24341f8850706e216240408051071e027402e4051800e16241228013000a197c06b80e101e605640808a0110a225b443d805f11a6116c02840a7848a001c002865f130a33e451984e309b621e4195897918a1027e40d88210f561e0437e858d107d026e003800312060a0c02480050c32186c03988db000a186c30c82830026001c0018903010e080402d8277121a0fc41b885890102026a04ec09d02b204040698a01034621442b08c3e813b001c001890301ee1ac42eb409b848a004c32f8955071a017406b81590202034c3838a010346067c15c885904aa158403087d910d616e435a82ea81031624001890304021f9412a89ed1402117c080842b02b219dc41980f880e711a446d8523000e000c481898d03f2016c25640658e02146200ec01d000d017e2b48663015900b610083ad07e21cec1b5400580be001c0018903122e006c00f8005005a23fc1fb809111ed00b630f85db01e20914003844701ba1f943f5844f08aa08b42448bf51276142c0714005922e006c02f80070006240c00f80a7121215ac07883df048a23ac13b8371137601d43f287ed121a251c3af802d11b60cb43128065000900b631a83670e76001c00183b10d66106402d862d03f223fc2eb8257005a055202fc07311ee001c001890307e2017c48b873b003e224c30f88db16e6113c22a83f70bb6001c47f805d14760dcc6c187e50cb608b417a848880ff006c48b407380be0e4c003800312060a0c1228917003e075457a830705ca12d202fc27706e2001c0018903122e23ac1b3800f048a006c39d83f1003e0d842ed88db014a361403e87e50fda1fac4a3884b1276040c5c9805f136a16141f384550259017e3fe894706e20914009800711fe017438089ef077e1b6409c811517ca0dfa029c0790f49012605b88da807301b40818b9313062a2c1428b8e805704fc0828a8b0e961b7c271837d0ad9004613085db06e218a41208a8915d21f943f58885127614ac35585c8800f020401c80070056017c00880070eaa001c024801f01e2014c02f406b87aa09040098981148a043412c81c30bde013c22785dd0179014e2b5824111b6245c47b862906e22a2401b8b730c4a1fb43f587950f8a113c425893b0aa62ee406d8b93171e0c5c34f404980fe001a019c8f700d6236a008c073001e23ac47b856b01e2163c0b888db041a004411b83710ad618940ef83fd00a6228c47f8099020a0f54376874315361fb43b2884b14be0122008c3710ad618940ab81df137600dc3f6879510da212c0a1813f0aa6297c2908103172600d40088101121211143d5863308d200cc31f8497098a12a2039c8eb077623ac13b856b013603c404e824906e20ff447f86ed0fca251c039409d8c360dc42ed89bb0fca1fac4a3893b0be21154039c07311b5026e1ac858f02e2245c46d8045051a083404d80a50a9a11b41158adb060213440c3409b82e20f9c0294081800e00e4015805f0102026c0b8868511ee007c48b86290ad603c41208a890fca1fb43f589470ffa1d7c425893b01de08645c783710ad603c41fe8053130223fc04c825904ba0f543b980bd03a6089a04dc0810122001c0b880390d0a23da048c0f103822a22040c039000e02dc47581710df6082c02940739396014a038c32706b20d82028cbdf0bdd00ae00381710056001c02f805100e2007c6c28917052618a446d824100262a243f287ed0fd60ff44a3879b109624ec47f8a4517ca01b45c9877480e3001c028801f050600e402f809d122e18a403889090c7a137c4e7844b0fe6209423a845f085a184a038c685050601c438689f90102155c057407188e2007c48b862900e623fc04e82010482004c19387110c92101c02986070132))) (q (q (ReplayFast.packedGroup 6 0x20a443784751762261c65d85c30b72119c0d880b48003137c00384710006240c00f8085000a163c225802f11fe0004380890d0a8e1fc402388d7006a31b2017c2010cd226d41fc80f900f2131c16b81a88003001426f800708e2007c042844b002623fc017803508fa208c41287fd12f224d443d8b8b0aaa116c2968b85032a01240008237069901260ca80070e0200141e1810314b20924498402f8402163c01780f902b2048408e804a808f08040b180f9005f09c42f140218bb6112c009861d000e19f426f8a030cae197438084bf07e60994468893510f60e041ad872480130064225861d0bb6001c0018903000a0d6423880b704ee008448b863709be0024078856b14be2fe442480351276258a004c08706b201c4004803500aa11f44da882311fe25e41ab4021800a001c00189030b1e0d64261828d0e7616dc26580710df6082c4e18028803323ac4848005005e001c001890306b2008400980b7026a016c31983cf11f201cc076801904ee095c486800d06e2162402381010226056407a82af1642252c0f188430eee25e462c40478de20e82017c909000e000c4818087000a0d6401080b700b600bc4c682770a0e162438d837109761c0447f8009136a1244029402f800e000c48180b7008e15ac00280f106b20084353871b121a00bc11582ad04ae33dc4438889126a234c5468798805f016c0038003120602dc0238005004219f401780130092195413b858f009e23fc02b809504d20fe404b40578ce20d6431080fd087a033a027c447119a0fca024c5db000e19f467c8a0510f221f44428979115e29e4658839713ce118c26d84e3013d011e4818087000a001c10080711212016c0b18161038e03e412582970dba1072017c005004202dc30c861b11d60d641e782751211008605b891711d6242400783ff0c6a007c02d8008803b18cc48e4005803a2424002802f11ea220c3f7802118f6236c393801d1212001400389b10006240c107873d07e2011c47b83ad07ee110c56b80c1016601da023c01d1212001400389b10afa000c48183f111ea220c3f7873d0d4e0a0c31e8337047a197c54480d7031206a412b83cd12c2184a017c02f000e000c481873d04ee23ac00e8909000a0914258837110f2220c3fe87ef00fa083c35988ff00ba1c041c783bf01ae03c40b283f10afa068a017c01d1212001426f800704ee008422586a7010a000c481865f0102091425883710092236c5ec888110fa0dd410086770d0219ec415884b10e622bc23a847d06b60adc22f8035005e151c2918467118a206c2c6885f0f5500be475816305e203e2010c021003a2424002865f14d2220c3e68337000e176c43c888501961a9c042887d115e19f435d84731181008600280070cbe00744848a6910f2221467b827704ca23ac001890310fa22bc637873d11061fbc4bc87fd0dde176c33e824506e201f435988ff00ba1c041118489077e04e407880f30e4214240da8748803b00bc0108471000e000c48180f1003a23dc693802f01e2001432f823d07be0cdc02b87d505da01a45a48801000e0dcc488401d800a197c11e83df066e015c3ea82ed00d20ba45a4806f100218a456a837115d2013c0e187e50fd6097412c89470eba24ec54c8bf1003a0b2c3e887d30ed21d2c04784a1008e043c0b681cf029e1dfa02bc92f047500f62ed80070cfa0de438086f30ffa22144bc8065077e29e4390850902ce118c40f8592804b077c2b580e70f26210c43581430a42340c28b402184ee00bc002824507be0dc4078838f0fca1fac4a3893b1a3a009401080070006240c39e88eb005e0f7c13b805711b6271c486853f007a23fc1f280bb1369015e00189030e7a083c3598431166223fa010c8eb000a00bc1ef827706e20914078838f0fd624ec68e863300ea24340108072804b23ac002802f07be09dc1b8824501e20e3c3f5893b1a3a18cc3f28947000e000c48186a70092008439e89c7121a14fc234803d11fe0f9404e853b12561c442e38024807b22444f740218042017a017c02f00ae00143148337047a0a0c35380070006240c39e8131043615f41f886b90cbe028405388db1b0a02ac47b83f711fe01741b98a3b00c6120c57487eb0faa01843ae893b05d206a40d2803d04620aec0688185035632ca055c23d06e226ec57487e50fd6251c3ae885b007a2f2c46440a7800a1a9c003800312061cf409281c5124613ac2d7864d136a068412b86170426266a050c0050c520cdc11e80070006240c32f867d16b62a5c43c888310fa23dc44287ef0f9a22bc092840b19ee1aec46d825f09ae036401e8bcb0bb217543a3853f0aea06ac3bc4057800e000c481802f0e7a04c42be83f10d72001435388eb04ee091402b88db00fa1f943f5894712763474319809d1ae6243204ec78503ce247404dc3210aed015e4818993038a0d4c218405181122e22017c47100a200bc02b405f81d6091400380050cbe017c4dd4057800a001c09a82450006240c6c2805701020cdc01c88f701360274427409b848a197c3f687eb10961d7449d882917260e0c118846116fe0c3c6b5403996e61154009837115122ba43f287ed0fd6097412c89470f36212c49d803903ae2d2a040c1351b0a001400382450cbe09dc03e805f8fca1fb43f5894712f21e6c425893b10522e4c2f786df03b6) (ReplayFast.packedGroup 6 0x1fb44a38979042e21cc57a80110b7a0e742fd400986e2189400780010c52004c12080070006006c49a887b006e229c1a68515089e007437f8008803b001c001800f000a2d043d885df17be1d2c2c388070f0e0f842aa816f11ae21cc2fd401b86e2003c0008013000e000c3f9886d11a22bd422d801110be16f40548009073a2d040f740119212236c00780070b061624486841908d214ca007c005001e001c0018903041e007c00883e30e7a15f4098815d0c91004600e8005001e001c0018903003e0fdc47b80f115121fac49d824105060f8c00d873d122e080c3388011171e008401489888043001c00189030e7a006c3f5893b0fca251c002824105060fdc47b83e302a2195432485f50462153c01381e1038a26d200fc005001e001c0018903041e009400280070006240c00f832711fe0074141800f041e006c39e857d026219242d88027121a141c09d80210a8a07142e9855d0b36068c0d2809701f20bdc6694021800e18f4064846b0041007e002800f11fe007400380031206083c2a887e50fd6251c3fe893b003e009601288f6803f0074002837300d6007c03f401d800a003c00380031206083c05b801d11d500360d481a300f605e40be82d10019003e00788db005600140038003120603ac00986b904ee057c141824118f6006c39e813111fe030c10186550c920dcc017838d121a1f943f687eb0a0e0954425893b04c61a245d78b5b033100ae00280070006240c1b8839311b6003c35c832700361cf42be81310c92162c0ae845111fe181c20e87010886024c191831f076e00ac017890d0f3a141c1c5402f8a7e143a015c5030bcd003e0038003120600ac0af88db000a001c00189030056039c007828307260edc39e85ea801f003c13b8005000e000c48188db07c623ac32483590e7a15cc02685eb086e26d41fd890902fe00ec1e381171219003e00d800f000a001c001890311b60f8c47583590e7a05442f583f90ac2262410682d50692194c115829b054e15ec03e891d0fda1fac484808516d500ae47f802b000e1c0446d82410aa20f541b987e50fda1fac3fe884b127600bc00d8203038617bc118844f08aa17741b983d5135e0efa017c005000e000c4818373110a1ff463d83d501ce19542c7801b0e7a0544101856101de2b8c01789170cba195c00387010006240c0028909121a23dc29f812b074a0efc38b840b135d00be00980070ffa251c1ea800504b60334522842904b2190a015c00711b6039c1ea8bb30fca1fb43f589470ffa212c49d801b122e00bc2b08ae304ee096c214830b043a007c015826b04921154166401f8cba195c1b983d5000e1c04002825b08520c2c00f402f8036245c00280070006240c2c783d517661fac49d87e50ffa251c0a882770caa096c21489c700560c2c10e822f04d61ee41248455132e17cc2ee82c8805729a401e40298302336c21a8348804b0eb439e84088043026c309401f843a02f200ec73d0df500660e485328013001400386fd0e022792000c8eb000e000c481800506b2000413b88db0012007c48b80190896189c32280eb06e200742b085630ad2008401288ff005208ac197802f07c219ec01540298b1e06f41a48028805f189c002832f17b20f8432b802b9012232a012c4df0de62e2c1f9855518e616cc01f8143166611f2010c0eb11b223443f7893510f63324666401d800e06bc07584df0c4e112c379800514aa2fe4421884d1092211c01f894712f2062c3db882910de0d1c23a86a9078100664848633000e000c481801f122e000446d827701d60dc40d7890d08d200642b580250c4a007411b802b0206008433d80668057077c42688470ec621bc3ff8143176204142434021800e1bcc4bc856b01d62a3438c401d8ad6077c07580370f2a21b43ff85a30b79006613b800111b6001c0018903035e24340588633000a163c00e88ff00320084126800d02f2167c4da89f9040a1692010cd2d1369007613b800111b6001c0d7890d08d21c043c54019800a0d6401a829b0039002600088db001e09dc0038003000a002448b861b0cfa006422584df0c8a280c32b80eb06e200ac465880900420f8415e83770fde020a015c0070cfa137c50186570cba112c30d85db0de614845fc8843109a00fc44289790316247c1cb89828033001c00489170cfa001400189030002236c13b8359003215ac07381df0c360dc40458625046e00aa00cc0070cfa236c002858f04ee03ac1b8808b0456092411b81bd003200bc47f402b8ad600ac594852117262f0c1e2888f110a1d8c3fd88ab01c900ae30d85db108621344248847110a1d8c414886f123e00aa00cc0070cfa186c2ed86f30e020fcc00c88d111aa15a43d887db048d00d62c781bd005f0d244fc802980b212a200cc0070cfa186c2ed86f30e020fcc46888d5126a1ec43ed81fa8013001400380031206163c00088db001e0d64022828d0e7616a4106800908da15340528adb04560c042688187027a12a2004c0070006240c39d8005051a01142c7835904420f9c33a84ed003227e400486910fd21bea00cc005000e061c01484a7063a15e2004c28d008a163c1ac89f9054204f43488651049a025c17e800d024e05cc0ce80d4800323ac00c844b001211c40038003120602dc13b801f122e021426f80010ad6297c42488470f6e)) (q (ReplayFast.packedGroup 5 0x31ec5b98037089e221c3ca886d041201b428b85650b7a06dc5ac868312b50036007800900161914484800103be039c2b58007067e243409a8241006e221c3ca886d0412145c2de81010b060f443cb400b801e002409a8005000e000c481858f0002002c1208d8507ee23fc1b9838d0fda1fac425893b001a040c5c98917051a00c44fc8b5b0c7e122a006c009001e000400380031206002c09a8d8504820fdc47f8373071a1fb43cd806d00261f944bc8b9b0c522dcc006844f0a2215842b18d4503ea081404b83030d12260a006c00f000218a40058009026a001c0018903002609046c28b73006e113c3ca88d100da0fdc47f837317362e141c687ed0fd6212c49d8b93171e260a005c009026a001400380031206003c000800b122e0a3401980228017003c0008629001223dc00386f3026a09046c2837100722dcc544834308aa1f944a38bce8013001400480f1001e15ac000824111b6001c001890300160fdc34288ff002e1c0422389170fca1fb43f5862904aa2fd4425893b16fe295440d81dd0019002e002800901e2003c2b580010482001c001890311ee0244544800b0fca1fb43f58917042e1d7c4258873127620a431480ef171e086400886ff0e8a1dbc00a808903a607440c64015800e1bfc314800f189e0c5c59781e30d7e1c542df4011801e000400480f111ee2a243f287ed1096001c00189030122002c48b86290ad61fac49d821904822e3c00d89091642243423488db056a21cc10b897900222dfc028800f000e2e0c59781e30f3e16fa008c00f000e153c00c400d8026236c00380031206003c143846513d9002646d80070006240c00780010482002447b83f7005a23fc48b83730c5200342b18569002224b443d8015071a038402140118026003c00388d1170a2e2c56b809912b90036007800111b6001c0018903001223dc01689170c520fdc47f87010026003422584df139e209443688d108fa209c2e18b85008207ba006c00f0002236c00380031206002447b800507ee23fc1b983ad0482163c484800d125a0e3406b896f024201e456b400d91b6001c001890307ee23fc009800f11a22e2c0168917170a21b422d808c8013001c0018903000a004c007800104820dc40048917051a008c4fc85db0c3e098431f82a315ea1fcc3fb887b0eba1f6c5ad85f1052a32c422780a306950026002837111b6001c00189030402003c00082410b1e18a400d80090ac2003447f8973002224b443d8a8901c200540214011800e23440088554801b1b7407c800c8013003c00080090037003c00389cf0512221c4db400986e2003c0008241000e000c00483890fca) (ReplayFast.packedGroup 1 0x12002c073800f03be15ac09a8001000e000c4818005067e003448b828d0046176c377861f0482))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2266235 : (runProg 6 (evenMask 217) (s2266235,get4 s2266235 0) p2266235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h50 h60 h64 h95 h122 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u26 := (R (R (R Z4031 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have good : Claims4 f s2266235 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,(R u1 Z6 1),(R u1 Z6 1)⟩,Z796,(R u95 Z1585 95),Z2616⟩,⟨⟨(R Z294 u69 69),Z3782,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z969 u67 67),Z1847,Z2815⟩,⟨⟨Z493,Z4075,Z493,Z493⟩,Z1128,(R Z2059 u103 103),(R u57 Z3118 57)⟩,⟨(R Z647 u69 69),(R u57 Z1254 57),(R Z2377 u106 106),Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,Z833,Z1620,Z2653⟩,⟨⟨(R u7 Z339 7),Z3820,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1001,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2856 u103 103)⟩,⟨Z526,(R u71 Z1174 71),(R (R (R u42 Z2143 42) u44 44) u58 58),(R Z3237 u31 31)⟩,⟨Z700,(R Z1367 u31 31),Z2418,Z3445⟩⟩,⟨⟨⟨Z160,Z3696,Z160,Z160⟩,(R u50 (R u26 Z879 26) 50),Z1646,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z370 71),Z3854,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1032,(R u101 Z1932 101),(R Z2885 u64 64)⟩,⟨(R (R Z570 u28 28) u44 44),Z1200,Z2256,(R Z3315 u124 124)⟩,⟨(R u71 Z742 71),(R Z1471 u31 31),(R (R Z2460 u44 44) u64 64),Z3506⟩⟩,⟨⟨⟨Z247,Z3752,Z247,Z247⟩,Z926,Z1773,Z2769⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z3964,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,Z1076,Z2029,(R u57 Z2923 57)⟩,⟨Z597,Z1223,Z2329,Z3338⟩,⟨Z772,(R Z1524 u62 62),(R u57 Z2499 57),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3604,(R u65 Z22 65),(R u65 Z22 65)⟩,Z800,(R u95 Z1590 95),Z2626⟩,⟨⟨(R u7 Z304 7),Z3787,(R u7 Z304 7),(R u7 Z304 7)⟩,Z976,Z1852,(R Z2829 u39 39)⟩,⟨⟨Z499,(R (R Z4111 u60 60) u124 124),Z499,Z499⟩,(R u7 Z1139 7),(R u57 (R u42 Z2070 42) 57),(R u126 (R u122 Z3196 122) 126)⟩,⟨Z654,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2388,Z3408⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z859 u89 89) u113 113),(R (R Z1630 u31 31) u64 64),(R u50 Z2660 50)⟩,⟨⟨(R u7 Z343 7),Z3825,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1014,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2862⟩,⟨Z535,Z1184,(R Z2193 u44 44),(R u95 Z3257 95)⟩,⟨Z704,(R (R Z1391 u89 89) u123 123),(R Z2432 u103 103),Z3454⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3712,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u50 (R u26 Z884 26) 50),(R u50 Z1724 50),(R u37 Z2719 37)⟩,⟨⟨(R u1 Z392 1),Z3868,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1046 u5 5),(R u101 Z1936 101),Z2897⟩,⟨Z576,Z1205,(R (R Z2272 u106 106) u124 124),Z3321⟩,⟨(R u71 Z749 71),(R (R Z1498 u89 89) u125 125),Z2465,Z3512⟩⟩,⟨⟨⟨Z264,Z3757,Z264,Z264⟩,(R Z938 u3 3),Z1799,Z2783⟩,⟨⟨(R u42 Z455 42),Z3979,(R u42 Z455 42),(R u42 Z455 42)⟩,Z1098,(R Z2035 u39 39),(R u57 Z2927 57)⟩,⟨Z605,Z1227,(R u42 Z2340 42),Z3353⟩,⟨Z776,(R u126 Z1535 126),(R u50 Z2557 50),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3616,(R u1 Z36 1),(R u1 Z36 1)⟩,Z804,(R u95 Z1595 95),(R Z2643 u113 113)⟩,⟨⟨(R u71 Z320 71),Z3801,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z992 u28 28),Z1861,Z2836⟩,⟨⟨Z509,(R (R Z4150 u60 60) u124 124),Z509,Z509⟩,(R Z1151 u31 31),(R u42 Z2122 42),(R u126 (R Z3208 u125 125) 126)⟩,⟨Z677,(R (R (R u26 Z1314 26) u28 28) u58 58),Z2401,Z3430⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u50 Z868 50),(R u95 Z1634 95),Z2680⟩,⟨⟨(R u71 Z362 71),Z3829,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1019,(R u37 Z1908 37),Z2869⟩,⟨(R Z544 u67 67),Z1191,Z2214,(R u126 Z3294 126)⟩,⟨(R u7 Z714 7),Z1437,Z2437,Z3467⟩⟩,⟨⟨⟨Z181,Z3718,Z181,Z181⟩,(R (R Z914 u90 90) u114 114),(R u42 Z1730 42),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z418 65),Z3882,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1054,(R u101 Z1940 101),Z2908⟩,⟨Z583,Z1212,(R u37 Z2278 37),Z3325⟩,⟨Z761,Z1503,Z2483,Z3521⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3761,(R Z269 u5 5),(R Z269 u5 5)⟩,Z947,Z1818,Z2795⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4013,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,Z1111,Z2051,(R u57 Z3011 57)⟩,⟨(R Z621 u5 5),(R u57 (R u26 Z1239 26) 57),(R Z2353 u62 62),Z3373⟩,⟨Z780,(R u126 Z1542 126),(R (R u50 Z2565 50) u58 58),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z817 1),(R u95 Z1603 95),Z2647⟩,⟨⟨Z334,Z3811,Z334,Z334⟩,Z997,Z1868,Z2843⟩,⟨⟨(R Z519 u3 3),Z4164,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u71 Z1167 71),(R (R (R u42 Z2138 42) u44 44) u58 58),(R (R Z3233 u31 31) u64 64)⟩,⟨Z687,(R (R Z1363 u28 28) u31 31),Z2411,Z3436⟩⟩,⟨⟨⟨Z156,Z3674,Z156,Z156⟩,(R u26 Z875 26),(R u95 Z1639 95),(R (R Z2695 u114 114) u124 124)⟩,⟨⟨(R u71 Z366 71),Z3833,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1023,(R u37 Z1913 37),(R Z2881 u64 64)⟩,⟨Z548,Z1196,(R (R Z2220 u105 105) u123 123),(R u126 Z3304 126)⟩,⟨(R Z728 u31 31),(R (R Z1446 u90 90) u124 124),(R (R Z2456 u44 44) u64 64),Z3500⟩⟩,⟨⟨⟨Z186,Z3724,Z186,Z186⟩,Z919,(R (R (R Z1759 u97 97) u106 106) u114 114),Z2757⟩,⟨⟨(R u26 Z443 26),Z3886,(R u26 Z443 26),(R u26 Z443 26)⟩,(R Z1070 u69 69),Z2022,(R u57 Z2919 57)⟩,⟨Z593,Z1219,(R u101 Z2304 101),Z3332⟩,⟨Z768,(R u26 Z1511 26),Z2487,Z3534⟩⟩,⟨⟨⟨Z287,Z3775,Z287,Z287⟩,Z954,Z1841,Z2807⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4050,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,Z1123,Z2055,(R u57 Z3015 57)⟩,⟨Z631,(R u57 Z1248 57),(R u126 Z2369 126),Z3384⟩,⟨Z790,(R u95 Z1581 95),Z2604,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R u1 Z15 1),(R u1 Z15 1)⟩,Z797,(R u95 Z1586 95),Z2617⟩,⟨⟨(R Z295 u69 69),Z3783,(R Z295 u69 69),(R Z295 u69 69)⟩,Z970,Z1849,Z2817⟩,⟨⟨Z494,(R (R Z4076 u60 60) u124 124),Z494,Z494⟩,Z1129,(R Z2060 u103 103),(R u57 Z3123 57)⟩,⟨(R Z649 u69 69),(R u26 Z1293 26),Z2382,Z3392⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3652,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z840 65),(R (R Z1627 u28 28) u31 31),Z2654⟩,⟨⟨(R u7 Z340 7),Z3822,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1003,(R u101 Z1891 101),(R Z2857 u103 103)⟩,⟨Z529,(R u95 (R u71 Z1175 71) 95),Z2170,Z3245⟩,⟨Z701,(R u95 Z1372 95),Z2420,Z3446⟩⟩,⟨⟨⟨Z161,Z3707,Z161,Z161⟩,(R u50 Z880 50),Z1658,(R u37 Z2710 37)⟩,⟨⟨Z386,Z3855,Z386,Z386⟩,Z1034,(R u101 Z1933 101),Z2886⟩,⟨(R (R Z572 u28 28) u44 44),Z1201,Z2258,Z3317⟩,⟨(R u95 (R u71 Z745 71) 95),(R Z1473 u31 31),(R (R Z2461 u44 44) u64 64),Z3508⟩⟩,⟨⟨⟨Z259,Z3753,Z259,Z259⟩,Z928,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u50 Z2772 50)⟩,⟨⟨Z451,Z3965,Z451,Z451⟩,Z1080,Z2031,(R u57 Z2924 57)⟩,⟨Z598,Z1224,(R u42 Z2330 42),Z3339⟩,⟨Z773,Z1528,(R u57 Z2503 57),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,Z801,(R u95 Z1591 95),Z2639⟩,⟨⟨(R u7 Z305 7),Z3789,(R u7 Z305 7),(R u7 Z305 7)⟩,Z980,Z1854,(R Z2832 u39 39)⟩,⟨⟨Z500,Z4143,Z500,Z500⟩,(R u7 Z1141 7),(R u57 (R u42 Z2074 42) 57),(R u126 (R u122 Z3197 122) 126)⟩,⟨Z656,(R (R (R u26 Z1311 26) u28 28) u58 58),Z2389,Z3424⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,(R u65 Z68 65),(R u65 Z68 65)⟩,Z864,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u50 Z2663 50)⟩,⟨⟨(R u7 Z344 7),Z3826,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1016,Z1905,Z2863⟩,⟨Z538,Z1186,(R Z2194 u44 44),(R (R Z3258 u123 123) u125 125)⟩,⟨Z705,Z1425,(R Z2433 u103 103),Z3456⟩⟩,⟨⟨⟨Z178,Z3713,Z178,Z178⟩,Z891,(R u50 (R u42 Z1726 42) 50),Z2722⟩,⟨⟨(R u1 Z398 1),Z3875,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1049 u5 5),(R u101 Z1937 101),Z2901⟩,⟨Z579,Z1206,(R (R Z2273 u106 106) u124 124),Z3322⟩,⟨(R u95 (R u71 Z751 71) 95),Z1500,Z2466,Z3514⟩⟩,⟨⟨⟨Z265,Z3758,Z265,Z265⟩,(R Z940 u3 3),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u126 Z2788 126)⟩,⟨⟨(R u42 (R u26 Z456 26) 42),(R (R Z3996 u60 60) u124 124),(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,Z1099,Z2048,(R u57 Z2928 57)⟩,⟨Z609,Z1228,(R u42 Z2342 42),Z3357⟩,⟨Z777,(R u126 Z1536 126),(R u50 Z2560 50),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3617,(R u1 Z38 1),(R u1 Z38 1)⟩,Z806,(R u95 Z1597 95),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z321 71),Z3805,(R u71 Z321 71),(R u71 Z321 71)⟩,Z993,Z1865,Z2837⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,(R u71 Z1161 71),(R u42 Z2124 42),Z3211⟩,⟨Z678,Z1341,(R Z2404 u39 39),Z3432⟩⟩,⟨⟨⟨Z87,Z3666,Z87,Z87⟩,(R u26 Z869 26),(R u95 Z1635 95),Z2683⟩,⟨⟨(R u71 Z363 71),Z3830,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1020,(R u37 Z1910 37),Z2875⟩,⟨(R Z545 u67 67),Z1193,(R (R Z2217 u105 105) u123 123),Z3298⟩,⟨(R u7 Z716 7),(R (R Z1442 u90 90) u124 124),Z2439,Z3469⟩⟩,⟨⟨⟨Z182,Z3719,Z182,Z182⟩,(R (R Z915 u90 90) u114 114),(R u50 Z1731 50),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z424 65),Z3883,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1056,(R u101 Z1941 101),Z2909⟩,⟨Z588,Z1213,(R u37 Z2285 37),Z3327⟩,⟨Z762,(R u26 Z1505 26),Z2484,Z3524⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3762,(R Z270 u5 5),(R Z270 u5 5)⟩,Z948,Z1825,(R u126 Z2799 126)⟩,⟨⟨(R u42 (R u26 Z460 26) 42),(R (R Z4014 u60 60) u124 124),(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,Z1112,Z2052,(R u57 Z3012 57)⟩,⟨Z626,(R u57 (R u26 Z1242 26) 57),(R u126 Z2358 126),Z3375⟩,⟨Z785,(R u126 Z1546 126),(R (R u50 Z2566 50) u58 58),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z821 1),(R u95 Z1604 95),(R u50 Z2648 50)⟩,⟨⟨(R u7 Z335 7),Z3813,(R u7 Z335 7),(R u7 Z335 7)⟩,Z998,Z1869,Z2847⟩,⟨⟨Z522,(R (R Z4166 u60 60) u124 124),Z522,Z522⟩,(R u95 (R u71 Z1169 71) 95),(R (R (R u42 Z2140 42) u44 44) u58 58),(R (R Z3234 u31 31) u64 64)⟩,⟨Z695,(R (R Z1364 u28 28) u31 31),Z2412,Z3437⟩⟩,⟨⟨⟨Z157,Z3677,Z157,Z157⟩,Z876,(R u95 Z1641 95),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u71 Z367 71),Z3835,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1025,(R u37 Z1914 37),Z2882⟩,⟨Z551,Z1197,(R Z2221 u123 123),(R u126 Z3305 126)⟩,⟨(R u71 Z736 71),(R Z1468 u31 31),(R Z2457 u44 44),Z3501⟩⟩,⟨⟨⟨Z187,Z3733,Z187,Z187⟩,Z921,(R (R (R Z1762 u97 97) u106 106) u114 114),(R u50 Z2760 50)⟩,⟨⟨(R u42 Z444 42),(R (R Z3957 u60 60) u124 124),(R u42 Z444 42),(R u42 Z444 42)⟩,(R Z1072 u69 69),Z2025,(R u57 Z2920 57)⟩,⟨Z594,Z1220,(R u101 Z2311 101),Z3333⟩,⟨Z769,(R u26 Z1512 26),(R u57 (R u50 Z2490 50) 57),Z3536⟩⟩,⟨⟨⟨Z290,Z3776,Z290,Z290⟩,Z958,(R Z1842 u44 44),Z2808⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4058,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1124,Z2056,(R Z3024 u60 60)⟩,⟨Z632,(R u57 Z1250 57),Z2370,Z3385⟩,⟨Z791,(R u95 Z1582 95),Z2606,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3596,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z798,(R u95 Z1588 95),Z2618⟩,⟨⟨(R Z296 u69 69),Z3784,(R Z296 u69 69),(R Z296 u69 69)⟩,Z973,Z1850,Z2821⟩,⟨⟨Z496,Z4078,Z496,Z496⟩,(R u7 Z1132 7),(R Z2061 u103 103),(R u57 Z3124 57)⟩,⟨(R Z651 u69 69),(R u26 Z1305 26),Z2383,Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3653,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z843 65),(R (R (R Z1628 u28 28) u31 31) u64 64),Z2657⟩,⟨⟨(R u7 Z341 7),Z3823,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1004,(R u101 Z1892 101),(R Z2858 u103 103)⟩,⟨Z531,Z1182,Z2188,(R u95 Z3246 95)⟩,⟨Z702,(R u95 Z1373 95),Z2427,Z3449⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3708,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u50 (R u26 Z882 26) 50),Z1712,(R u37 Z2712 37)⟩,⟨⟨Z387,Z3861,Z387,Z387⟩,Z1038,(R u101 Z1934 101),Z2888⟩,⟨Z574,Z1202,Z2267,Z3318⟩,⟨(R u71 Z746 71),(R u95 Z1475 95),Z2462,Z3509⟩⟩,⟨⟨⟨Z261,Z3754,Z261,Z261⟩,Z932,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2777 u62 62)⟩,⟨⟨(R u26 Z452 26),Z3976,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1091,(R Z2033 u39 39),(R u57 Z2925 57)⟩,⟨Z599,Z1225,Z2333,Z3351⟩,⟨Z774,(R u126 Z1530 126),(R u50 Z2544 50),Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3614,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z802,(R u95 Z1592 95),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z314 7),Z3791,(R u7 Z314 7),(R u7 Z314 7)⟩,Z986,Z1858,Z2833⟩,⟨⟨Z503,(R (R Z4144 u60 60) u124 124),Z503,Z503⟩,(R u7 Z1145 7),(R u57 Z2076 57),(R u126 (R u122 Z3201 122) 126)⟩,⟨Z674,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2392,Z3425⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,Z865,(R (R Z1632 u28 28) u64 64),Z2666⟩,⟨⟨Z360,Z3827,Z360,Z360⟩,Z1017,(R u37 Z1906 37),Z2865⟩,⟨(R Z540 u67 67),Z1187,(R Z2195 u44 44),(R u126 Z3292 126)⟩,⟨(R u7 Z707 7),Z1426,(R Z2434 u103 103),Z3458⟩⟩,⟨⟨⟨Z179,Z3715,Z179,Z179⟩,Z902,(R u50 Z1728 50),(R u101 Z2729 101)⟩,⟨⟨Z410,Z3880,Z410,Z410⟩,Z1051,(R u101 Z1938 101),Z2906⟩,⟨Z580,Z1209,(R (R Z2275 u106 106) u124 124),Z3323⟩,⟨Z758,(R u26 Z1501 26),Z2472,Z3515⟩⟩,⟨⟨⟨Z266,Z3759,Z266,Z266⟩,(R Z943 u3 3),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u126 Z2793 126)⟩,⟨⟨(R u26 Z457 26),Z4001,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1102,Z2049,(R (R u57 Z2929 57) u58 58)⟩,⟨Z612,Z1229,Z2344,Z3359⟩,⟨Z778,Z1540,(R (R u50 Z2562 50) u58 58),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,Z811,(R u95 Z1598 95),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z330 71),Z3808,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z994 u28 28),Z1866,Z2839⟩,⟨⟨(R Z514 u3 3),(R (R Z4159 u60 60) u124 124),(R Z514 u3 3),(R Z514 u3 3)⟩,(R u95 (R u71 Z1163 71) 95),(R u42 Z2126 42),Z3225⟩,⟨Z685,Z1361,(R Z2408 u39 39),Z3433⟩⟩,⟨⟨⟨Z141,Z3668,Z141,Z141⟩,(R u50 Z871 50),(R u95 Z1637 95),Z2692⟩,⟨⟨(R u71 Z364 71),Z3831,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1021,(R u37 Z1911 37),Z2878⟩,⟨Z546,Z1194,(R Z2218 u105 105),Z3299⟩,⟨(R u7 Z720 7),(R (R Z1443 u90 90) u124 124),Z2444,Z3477⟩⟩,⟨⟨⟨Z184,Z3721,Z184,Z184⟩,(R (R Z916 u90 90) u114 114),(R u50 (R u42 Z1732 42) 50),Z2753⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3884,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1058,Z1957,Z2910⟩,⟨Z591,Z1215,(R u37 Z2291 37),Z3328⟩,⟨Z764,(R u26 Z1506 26),Z2485,Z3530⟩⟩,⟨⟨⟨Z284,Z3763,Z284,Z284⟩,Z950,(R Z1839 u44 44),(R Z2802 u114 114)⟩,⟨⟨Z467,Z4034,Z467,Z467⟩,Z1119,Z2053,(R u57 Z3013 57)⟩,⟨Z628,(R u57 (R u26 Z1244 26) 57),Z2359,Z3378⟩,⟨Z787,(R Z1547 u90 90),(R (R u50 Z2567 50) u58 58),Z3575⟩⟩⟩,⟨⟨⟨⟨Z61,Z3645,Z61,Z61⟩,(R u1 Z823 1),(R u95 Z1605 95),(R u50 Z2650 50)⟩,⟨⟨(R u7 Z336 7),Z3816,(R u7 Z336 7),(R u7 Z336 7)⟩,Z999,Z1870,Z2850⟩,⟨Z523,(R u71 Z1171 71),(R (R (R u42 Z2141 42) u44 44) u58 58),(R (R Z3235 u31 31) u64 64)⟩,⟨Z696,(R Z1365 u28 28),Z2414,Z3439⟩⟩,⟨⟨⟨Z158,Z3689,Z158,Z158⟩,(R u50 Z877 50),(R u95 Z1642 95),(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R u71 Z368 71),Z3837,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1028,(R u37 Z1915 37),(R Z2883 u64 64)⟩,⟨(R Z568 u44 44),Z1198,(R (R Z2222 u105 105) u123 123),(R u126 Z3306 126)⟩,⟨(R u95 (R u71 Z739 71) 95),(R Z1469 u31 31),(R (R Z2458 u44 44) u64 64),Z3503⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3735,(R Z188 u67 67),(R Z188 u67 67)⟩,Z922,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u50 Z2765 50)⟩,⟨⟨(R u26 Z446 26),Z3959,(R u26 Z446 26),(R u26 Z446 26)⟩,(R Z1073 u69 69),Z2026,(R u57 Z2921 57)⟩,⟨Z595,Z1221,(R u101 Z2317 101),Z3335⟩,⟨Z770,Z1514,(R u57 (R u50 Z2493 50) 57),Z3545⟩⟩,⟨⟨⟨Z291,Z3778,Z291,Z291⟩,(R Z964 u67 67),(R Z1844 u44 44),Z2811⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4061,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1126,Z2057,(R u57 Z3116 57)⟩,⟨Z635,(R u57 Z1251 57),(R u126 Z2371 126),Z3386⟩,⟨Z794,(R u95 Z1583 95),Z2613,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3601,(R u65 Z21 65),(R u65 Z21 65)⟩,Z799,(R u95 Z1589 95),Z2619⟩,⟨⟨(R Z298 u69 69),Z3786,(R Z298 u69 69),(R Z298 u69 69)⟩,Z974,Z1851,Z2824⟩,⟨⟨Z497,Z4110,Z497,Z497⟩,(R u7 Z1135 7),(R u57 (R u42 Z2067 42) 57),(R u126 (R u122 Z3195 122) 126)⟩,⟨Z652,(R (R u26 Z1309 26) u28 28),Z2385,Z3401⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z849 65),(R (R (R Z1629 u28 28) u31 31) u64 64),(R u50 Z2659 50)⟩,⟨⟨(R u7 Z342 7),Z3824,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1011,(R u101 Z1901 101),Z2859⟩,⟨Z532,Z1183,(R Z2191 u44 44),(R u95 Z3247 95)⟩,⟨Z703,(R u95 Z1384 95),(R Z2430 u103 103),Z3452⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3710,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u50 Z883 50),(R u42 Z1723 42),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z389 1),Z3866,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1041,(R u101 Z1935 101),Z2889⟩,⟨Z575,Z1203,(R (R Z2270 u106 106) u124 124),Z3319⟩,⟨(R u95 (R u71 Z748 71) 95),(R u95 Z1487 95),Z2463,Z3510⟩⟩,⟨⟨⟨Z263,Z3756,Z263,Z263⟩,Z935,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u126 Z2781 126)⟩,⟨⟨(R u42 Z453 42),(R (R Z3977 u60 60) u124 124),(R u42 Z453 42),(R u42 Z453 42)⟩,Z1097,(R Z2034 u39 39),(R u57 Z2926 57)⟩,⟨Z602,Z1226,(R u42 Z2336 42),Z3352⟩,⟨Z775,Z1534,(R u50 Z2551 50),Z3564⟩⟩⟩,⟨⟨⟨⟨Z35,Z3615,Z35,Z35⟩,Z803,(R u95 Z1594 95),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3792,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z989,Z1859,Z2834⟩,⟨⟨Z505,Z4149,Z505,Z505⟩,(R u7 Z1148 7),(R u57 Z2080 57),(R u126 (R u122 Z3202 122) 126)⟩,⟨Z675,(R (R u26 Z1313 26) u58 58),Z2394,Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u26 Z866 26),(R u95 Z1633 95),Z2679⟩,⟨⟨(R u71 Z361 71),Z3828,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1018,(R u37 Z1907 37),Z2866⟩,⟨(R Z541 u67 67),Z1189,Z2201,(R u126 Z3293 126)⟩,⟨(R u7 Z710 7),Z1428,Z2435,Z3463⟩⟩,⟨⟨⟨Z180,Z3716,Z180,Z180⟩,(R (R Z912 u90 90) u114 114),(R u50 (R u42 Z1729 42) 50),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z415 65),Z3881,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1053,(R u101 Z1939 101),Z2907⟩,⟨Z581,Z1210,Z2276,Z3324⟩,⟨Z759,Z1502,Z2482,Z3519⟩⟩,⟨⟨⟨Z267,Z3760,Z267,Z267⟩,Z945,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u126 Z2794 126)⟩,⟨⟨(R u42 Z458 42),Z4002,(R u42 Z458 42),(R u42 Z458 42)⟩,Z1109,Z2050,(R u57 Z3010 57)⟩,⟨Z615,Z1233,(R u42 Z2347 42),Z3372⟩,⟨Z779,(R u126 Z1541 126),(R (R u50 Z2563 50) u58 58),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z814 1),(R u95 Z1600 95),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3810,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z996 u28 28),Z1867,Z2841⟩,⟨⟨(R Z515 u3 3),(R (R Z4162 u60 60) u124 124),(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1165 71),(R u42 Z2135 42),(R Z3232 u64 64)⟩,⟨Z686,(R (R Z1362 u28 28) u31 31),Z2409,Z3434⟩⟩,⟨⟨⟨Z155,Z3670,Z155,Z155⟩,(R u50 (R u26 Z873 26) 50),(R u95 Z1638 95),(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u71 Z365 71),Z3832,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1022,(R u37 Z1912 37),(R Z2880 u64 64)⟩,⟨Z547,Z1195,(R (R Z2219 u105 105) u123 123),Z3300⟩,⟨(R u7 Z723 7),(R (R Z1444 u90 90) u124 124),Z2450,Z3486⟩⟩,⟨⟨⟨Z185,Z3722,Z185,Z185⟩,Z917,Z1751,(R u50 Z2754 50)⟩,⟨⟨Z440,Z3885,Z440,Z440⟩,Z1067,Z2011,Z2911⟩,⟨Z592,Z1217,Z2299,Z3331⟩,⟨Z765,Z1508,Z2486,Z3531⟩⟩,⟨⟨⟨Z285,Z3764,Z285,Z285⟩,Z952,(R Z1840 u44 44),Z2806⟩,⟨⟨Z477,(R (R Z4047 u60 60) u124 124),Z477,Z477⟩,Z1121,Z2054,(R u57 Z3014 57)⟩,⟨Z629,(R u57 (R u26 Z1245 26) 57),(R u126 Z2365 126),Z3382⟩,⟨Z788,(R u95 Z1580 95),Z2594,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z827 1),Z1606,(R u50 Z2651 50)⟩,⟨⟨(R u7 Z337 7),Z3818,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1000,(R u37 Z1885 37),(R Z2855 u103 103)⟩,⟨Z525,(R u95 (R u71 Z1172 71) 95),(R (R u42 Z2142 42) u58 58),(R (R Z3236 u31 31) u64 64)⟩,⟨Z699,(R (R Z1366 u28 28) u31 31),Z2415,Z3443⟩⟩,⟨⟨⟨Z159,Z3694,Z159,Z159⟩,(R u26 Z878 26),Z1643,Z2700⟩,⟨⟨(R u71 Z369 71),Z3841,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1030,Z1931,(R Z2884 u64 64)⟩,⟨(R (R Z569 u28 28) u44 44),Z1199,Z2254,Z3310⟩,⟨(R u71 Z740 71),(R Z1470 u31 31),(R Z2459 u64 64),Z3505⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3746,(R Z189 u67 67),(R Z189 u67 67)⟩,Z924,Z1765,(R u50 Z2766 50)⟩,⟨⟨(R u42 Z447 42),Z3961,(R u42 Z447 42),(R u42 Z447 42)⟩,(R Z1075 u69 69),Z2028,(R u57 Z2922 57)⟩,⟨Z596,Z1222,(R (R Z2325 u105 105) u125 125),Z3337⟩,⟨Z771,(R u26 Z1517 26),(R u57 (R u50 Z2497 50) 57),Z3546⟩⟩,⟨⟨⟨Z293,Z3780,Z293,Z293⟩,(R Z966 u67 67),Z1846,Z2813⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4062 u60 60) u124 124),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,Z1127,(R Z2058 u103 103),(R u57 Z3117 57)⟩,⟨Z644,(R u57 Z1253 57),(R u126 Z2375 126),Z3388⟩,⟨Z795,(R u95 Z1584 95),Z2615,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2266235 ok2266235)
