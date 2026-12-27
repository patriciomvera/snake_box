import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2225677 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123157785346106) (lf 155653) (lf 155653)) (lf 15235113123) (lf 119310502109321) (lf 2007253)) (node (lf 9664831620) (lf 7449485359) (lf 531476438915366982) (lf 17248821441)) (node (lf 47830433718291) (lf 135801968320663) (lf 105785658223678075989245982) (lf 3162463)) (node (lf 3394345040695296950284) (lf 7084410014100092207262) (lf 57731273498697) (lf 100066027552796))) (node (node (node (lf 2483200005) (lf 13423370312) (lf 2483200005) (lf 2483200005)) (lf 92370051022980) (lf 1695823) (lf 16577781943)) (node (lf 2214731789) (lf 35737416622121) (lf 119311441666201) (lf 3326217)) (node (lf 100615985488019) (lf 4501284809600976371738) (lf 53332690051105) (lf 10470088732)) (node (lf 10805829783) (lf 1153027620231053472) (lf 1957999) (lf 102265856147496))) (node (node (node (lf 73735) (lf 116561655005256) (lf 73735) (lf 73735)) (lf 127005875314855) (lf 14027399313) (lf 2007261)) (node (lf 1543675923) (lf 483379) (lf 16846135515) (lf 3244321)) (node (lf 119307817394327) (lf 368669) (lf 7181475939) (lf 1105999)) (node (lf 53328528744465) (lf 46734143692805) (lf 1908945) (lf 548908))) (node (node (node (lf 79791760533807327459983364) (lf 17046683727) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 6789194545579406164104) (lf 46734814781461) (lf 9445881521099197104318)) (node (lf 5704458261) (lf 30239992635415) (lf 123709890977949) (lf 3227973)) (node (lf 120407194837147) (lf 106115691405495) (lf 61029808136231) (lf 100065759117336)) (node (lf 106113677861009) (lf 7896134315035445444742) (lf 2023669) (lf 12214460470)))) (node (node (node (node (lf 1204357) (lf 12885450816) (lf 1204357) (lf 1204357)) (lf 2751766563) (lf 8560262138234951729288) (lf 974935)) (node (lf 9961593105864873607174) (lf 7449600047) (lf 122610110881991) (lf 3195139)) (node (lf 30238650327059) (lf 9076626847213796245654) (lf 140202833862871) (lf 3211631)) (node (lf 990879889489084556) (lf 1581121) (lf 57731273269289) (lf 13087506460))) (node (node (node (lf 9463472261) (lf 14228676692) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 909391) (lf 8523833435)) (node (lf 5435957257) (lf 11215841098488869093392) (lf 123709622395033) (lf 3260687)) (node (lf 6715326495144419672198) (lf 1126004372998078618) (lf 576514084926259232) (lf 1105964)) (node (lf 12819095707) (lf 565315) (lf 13503516619794991923246) (lf 109962437656616))) (node (node (node (lf 1122439) (lf 126457259802696) (lf 1122439) (lf 1122439)) (lf 6715398561535624495238) (lf 5839167571) (lf 69827243663423)) (node (lf 10134659219) (lf 3691405347) (lf 9224371956933029675162) (lf 3244331)) (node (lf 119309428007049) (lf 35738356211743) (lf 106993846205060452603936802) (lf 14362001415)) (node (lf 88521357631641) (lf 97926090784102505085681668) (lf 1153052362061512880) (lf 1695788))) (node (node (node (lf 110511187370117) (lf 14227898452) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123400) (lf 46734747664404) (lf 8658083937)) (node (lf 83418980732527781374738436) (lf 531458844581576726) (lf 15101305045) (lf 3342663)) (node (lf 102815008776339) (lf 106115691372719) (lf 4353927054535982366758) (lf 13087473688)) (node (lf 8264866511433774596240) (lf 44535120453701) (lf 2007219) (lf 123157516910646)))) (node (node (node (node (lf 1335431) (lf 13893107776) (lf 1335431) (lf 1335431)) (lf 24741763391493) (lf 876635) (lf 8523800631)) (node (lf 1302663) (lf 16040468655) (lf 9076770979996205891734) (lf 3260675)) (node (lf 84023517438318590189256710) (lf 106115288719513) (lf 122610245099679) (lf 3342703)) (node (lf 2214846491) (lf 576496490592469024) (lf 7047028777) (lf 116558702215196))) (node (node (node (lf 10000375941) (lf 15033983072) (lf 10000375941) (lf 10000375941)) (lf 30239724199971) (lf 1958095) (lf 13946306040904549089338)) (node (lf 9731940489) (lf 11879702697) (lf 1008925627905540248) (lf 3211543)) (node (lf 1253401) (lf 532539) (lf 123709890961569) (lf 12885426183)) (node (lf 14966841503) (lf 1614019) (lf 140203773452463) (lf 117659019165736))) (node (node (node (lf 1122313) (lf 14362001487) (lf 1122313) (lf 1122313)) (lf 26940786647049) (lf 5839151123) (lf 4722938507100450308158)) (node (lf 1677893651) (lf 12282388643) (lf 51133398294557) (lf 3326257)) (node (lf 7969822186296669536392) (lf 34638576148511) (lf 57181383442468) (lf 819207)) (node (lf 123705863954585) (lf 109964384813188) (lf 974899) (lf 819244))) (node (node (node (lf 110512261177481) (lf 126458199326806) (lf 110512261177481) (lf 110512261177481)) (lf 10994736881380318601250) (lf 8117540287063797563540) (lf 2105599)) (node (lf 86321931657349) (lf 105015777091735) (lf 1008927827197329564) (lf 3260747)) (node (lf 981886983952621714) (lf 140200686117023) (lf 9076870068535266394310) (lf 116558433779736)) (node (lf 6644080675) (lf 44535120437257) (lf 2023603) (lf 105565599039546)))) (node (node (node (node (lf 873787397950718084) (lf 12885721152) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528088969221) (lf 14631420098) (lf 17114783975)) (node (lf 1695919) (lf 12819226791) (lf 119311441764553) (lf 3350935)) (node (lf 118207768879251) (lf 105565532782744) (lf 9371954918371161129118) (lf 3277179)) (node (lf 4228112407) (lf 141300197695665) (lf 128108608430249) (lf 126454307012636))) (node (node (node (lf 13221666949) (lf 15436636262) (lf 13221666949) (lf 13221666949)) (lf 100616656707747) (lf 53331750363153) (lf 17114816731)) (node (lf 11879587985) (lf 11879653521) (lf 6376087579) (lf 3162395)) (node (lf 17593863946248) (lf 483357) (lf 9445746397715736690848) (lf 1597575)) (node (lf 18143888220177) (lf 1613893) (lf 1958097) (lf 139649252048936))) (node (node (node (lf 22541666230281) (lf 819279) (lf 22541666230281) (lf 22541666230281)) (lf 468400752277372936) (lf 14698602707) (lf 4686022498755334094910)) (node (lf 15944596496389) (lf 303125) (lf 12839366271999406604316) (lf 3326271)) (node (lf 10404369013426501156891) (lf 69823216672815) (lf 1892455) (lf 17046757502)) (node (lf 123705863938201) (lf 98530627489893313900199942) (lf 811091) (lf 105565330604086))) (node (node (node (lf 7379454313395251101828) (lf 139653010145376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288703013) (lf 9003002018649834291348) (lf 17249067201)) (node (lf 954846693886673028) (lf 100617327796375) (lf 69825498701911) (lf 3195229)) (node (lf 2214830101) (lf 140200551866543) (lf 9076870068535266164902) (lf 126454038577176)) (node (lf 11208532131) (lf 468418346611163144) (lf 1859795) (lf 12482895930))))) (node (node (node (node (node (lf 286725) (lf 12483067962) (lf 286725) (lf 286725)) (lf 8338730055520019054755) (lf 8560262142083443769540) (lf 2023543)) (node (lf 10470137988) (lf 3154468903) (lf 531476438915366934) (lf 17248821441)) (node (lf 30238650343447) (lf 7010591510958326464662) (lf 123710025195735) (lf 3318163)) (node (lf 720662262378037388) (lf 9371810785588751483038) (lf 57731273498665) (lf 102265050841116))) (node (node (node (lf 4630683653) (lf 1695811) (lf 4630683653) (lf 4630683653)) (lf 11275640994) (lf 663631) (lf 16577650871)) (node (lf 5435957261) (lf 35737416605737) (lf 123709622493385) (lf 3162383)) (node (lf 118208171532435) (lf 105015911211163) (lf 53332689952801) (lf 11274616839)) (node (lf 12819112095) (lf 9445602264933327044768) (lf 69826438324327) (lf 105564391079976))) (node (node (node (lf 188423) (lf 117661166649416) (lf 188423) (lf 188423)) (lf 100617059360931) (lf 15101206673) (lf 140754267570396)) (node (lf 1812127763) (lf 417827) (lf 14832853147) (lf 3211559)) (node (lf 119307280507017) (lf 1423172670513840156) (lf 6778806307) (lf 1695879)) (node (lf 53330676293657) (lf 55530236715013) (lf 1908913) (lf 1597484))) (node (node (node (lf 79791760605864921497911300) (lf 17047347326) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034123428) (lf 51132995510293) (lf 9445881518900173848766)) (node (lf 46731190509573) (lf 34638307581975) (lf 14832853205) (lf 3211591)) (node (lf 102814874558611) (lf 106115691405487) (lf 4353927054535982596166) (lf 102264782405656)) (node (lf 123705863905425) (lf 8486430125394151096454) (lf 2056437) (lf 13893025846)))) (node (node (node (node (lf 1335429) (lf 13087801408) (lf 1335429) (lf 1335429)) (lf 55528088969251) (lf 8560262142083443769480) (lf 974903)) (node (lf 1187975) (lf 11879702699) (lf 9076798002144061571270) (lf 3219847)) (node (lf 47832446984211) (lf 9076653869361651826838) (lf 123710025162911) (lf 3244399)) (node (lf 990878240020267148) (lf 4362592305) (lf 7047258185) (lf 109961632350236))) (node (node (node (lf 10000343173) (lf 14362001475) (lf 10000343173) (lf 10000343173)) (lf 30239321546787) (lf 1712335) (lf 8523833403)) (node (lf 3288604689) (lf 11215908654132681342992) (lf 1008925627905638600) (lf 3293455)) (node (lf 7895918115861830975622) (lf 1126004372998013082) (lf 576514084792041504) (lf 12214255623)) (node (lf 14966579355) (lf 581699) (lf 17114718439) (lf 11274936360))) (node (node (node (lf 1237127) (lf 139651399532616) (lf 1237127) (lf 1237127)) (lf 8486285992611741450374) (lf 6107603027) (lf 69827243532351)) (node (lf 10403111059) (lf 3691405331) (lf 1810525) (lf 3309867)) (node (lf 6789122479188201341064) (lf 69823350956087) (lf 15504007331) (lf 14362402902)) (node (lf 106113677910173) (lf 97926681079912863791333380) (lf 1007735) (lf 14227767340))) (node (node (node (lf 110512261111941) (lf 126458065109076) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034107016) (lf 414377900465750036) (lf 8658083905)) (node (lf 86321931657363) (lf 531454995955236886) (lf 123709890928797) (lf 3162443)) (node (lf 120409073901723) (lf 106115691372703) (lf 131407143526599) (lf 109961363914776)) (node (lf 8265006124671624773776) (lf 40136939708425) (lf 2056439) (lf 12214632502)))) (node (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (lf 55528357437477) (lf 12175328519692063703106) (lf 7986798679)) (node (lf 1433735) (lf 11745452199) (lf 9076798002144061472918) (lf 3285391)) (node (lf 84023517546408279781031942) (lf 101717107875993) (lf 140202699612319) (lf 3252619)) (node (lf 2214846487) (lf 106115691389105) (lf 13282128667113555558440) (lf 117658213859356))) (node (node (node (lf 11074117765) (lf 819267) (lf 11074117765) (lf 11074117765)) (lf 56628540137507) (lf 1712209) (lf 2089211)) (node (lf 10805715085) (lf 12953460911) (lf 1008925627771322520) (lf 3227927)) (node (lf 13745439023113) (lf 4362559533) (lf 9445746397716005191888) (lf 12886007872)) (node (lf 1318945) (lf 1630403) (lf 1144045712428351662) (lf 123156577386536))) (node (node (node (lf 22541666164741) (lf 14362992726) (lf 22541666164741) (lf 22541666164741)) (lf 216195324652584968) (lf 14430150867) (lf 4722938507100450177086)) (node (lf 46730922074131) (lf 12282388627) (lf 53332555767885) (lf 3178813)) (node (lf 7969822190145161576584) (lf 69823216705591) (lf 468429893160960036) (lf 1106020)) (node (lf 123708011454623) (lf 116561454579844) (lf 1007715) (lf 15435874348))) (node (node (node (lf 110512261243017) (lf 139652339056726) (lf 110512261243017) (lf 110512261243017)) (lf 102816082649251) (lf 9003002018649834406036) (lf 17249067233)) (node (lf 117108525703317) (lf 135802505339063) (lf 1826911) (lf 3342667)) (node (lf 1286173) (lf 105015911309487) (lf 9076870068535266394278) (lf 117657945423896)) (node (lf 6644097059) (lf 468418346611163204) (lf 2056419) (lf 12482797626)))) (node (node (node (node (lf 1409359877) (lf 126456722931776) (lf 1409359877) (lf 1409359877)) (lf 3020201989) (lf 5436448837) (lf 17114783959)) (node (lf 927837191354318982) (lf 16040583343) (lf 119311441764505) (lf 3178761)) (node (lf 100615985504407) (lf 1531963) (lf 9371954918370892693662) (lf 10200743943)) (node (lf 6375596055) (lf 869299194036617376) (lf 15638012073) (lf 139648446742556))) (node (node (node (lf 13221798021) (lf 17047249022) (lf 13221798021) (lf 13221798021)) (lf 127004935774371) (lf 12396576851988690042896) (lf 17114816699)) (node (lf 14027071633) (lf 12953460881) (lf 4501428942933745877018) (lf 3244315)) (node (lf 17593863929864) (lf 532525) (lf 9445746396616225063072) (lf 13422362631)) (node (lf 53328528777241) (lf 46734412161093) (lf 1958065) (lf 12214255660))) (node (node (node (lf 40134926016521) (lf 1695844) (lf 40134926016521) (lf 40134926016521)) (lf 468400752277356552) (lf 14430134419) (lf 9445881521099734106334)) (node (lf 1946361877) (lf 3355738132) (lf 12839352759550854397980) (lf 3350935)) (node (lf 10404369013426501148690) (lf 69823216672799) (lf 61029942616103) (lf 85772107743256)) (node (lf 106113677893777) (lf 98531217785703672605851654) (lf 811059) (lf 12214362166))) (node (node (node (lf 24740152582149) (lf 15435874404) (lf 24740152582149) (lf 24740152582149)) (lf 216197523944275980) (lf 1761367) (lf 141304358772929)) (node (lf 954848892909928580) (lf 105015642742935) (lf 53332690001951) (lf 3244381)) (node (lf 6241394717) (lf 140200551866527) (lf 9076870067985174806694) (lf 139648178307096)) (node (lf 11476967587) (lf 468418346611146760) (lf 1859763) (lf 13893058618))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126456320278586) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 7969930299079227113608) (lf 1040503)) (node (lf 253969) (lf 4228243495) (lf 531472590289027094) (lf 3162371)) (node (lf 47830836387863) (lf 9076653869361651925158) (lf 140202833862875) (lf 3195235)) (node (lf 8117288054694580748428) (lf 9371810785588483047582) (lf 7047274569) (lf 105563585773596))) (node (node (node (lf 4630814725) (lf 1597519) (lf 4630814725) (lf 4630814725)) (lf 11074289796) (lf 647239) (lf 2056315)) (node (lf 2214731785) (lf 26941055115281) (lf 123709622493337) (lf 3211535)) (node (lf 118209782145171) (lf 855786745484361882) (lf 576514084926357584) (lf 11275395112)) (node (lf 14966595743) (lf 1153027619828400288) (lf 69826438324271) (lf 11274838056))) (node (node (node (lf 319495) (lf 123158724870216) (lf 319495) (lf 319495)) (lf 127005875298467) (lf 1008921229322158224) (lf 2089087)) (node (lf 3422740499) (lf 417811) (lf 14967070931) (lf 3309863)) (node (lf 119309428007061) (lf 1564735) (lf 7181492323) (lf 14227767303)) (node (lf 53330676293649) (lf 55531042086981) (lf 2105521) (lf 13422362668))) (node (node (node (lf 84122371432581) (lf 117661971955796) (lf 84122371432581) (lf 84122371432581)) (lf 8560081976655523119240) (lf 50583239802948) (lf 9408965512754617893054)) (node (lf 5704491029) (lf 279253416822489110) (lf 121510733455517) (lf 3227975)) (node (lf 120407060603027) (lf 106115691405471) (lf 4353927054535982596134) (lf 105563317338136)) (node (lf 123708011454617) (lf 8486466157489704943750) (lf 2007267) (lf 116560447045686)))) (node (node (node (node (lf 1597573) (lf 109964048269376) (lf 1597573) (lf 1597573)) (lf 6778298403) (lf 8560262142083443753096) (lf 8523800679)) (node (lf 1302673) (lf 11879702695) (lf 8191327264458147414166) (lf 3227907)) (node (lf 47832447049751) (lf 9076653868811560468630) (lf 140202833862815) (lf 3285391)) (node (lf 990879889489035404) (lf 4362592289) (lf 7047258153) (lf 10469629980))) (node (node (node (lf 11074084997) (lf 14362894422) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 1695943) (lf 8255266875)) (node (lf 5436088337) (lf 11215908654132681310224) (lf 1008925627905638552) (lf 3326223)) (node (lf 7896026205551489900678) (lf 1126002723126591642) (lf 123710025179297) (lf 12214919222)) (node (lf 12819095703) (lf 680003) (lf 16040911023) (lf 13892911144))) (node (node (node (lf 1368199) (lf 14227767375) (lf 1368199) (lf 1368199)) (lf 1384489) (lf 5704933395) (lf 69826438225983)) (node (lf 7748434236364146507923) (lf 3959840787) (lf 53332555817045) (lf 3178801)) (node (lf 7969714099905612644488) (lf 69823350956079) (lf 55531981545509) (lf 15033171975)) (node (lf 123705863954589) (lf 117111478853765) (lf 974947) (lf 14362001452))) (node (node (node (lf 92919001391241) (lf 139652204838996) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 50583239688212) (lf 70927023611969)) (node (lf 117108257235091) (lf 531458844581478422) (lf 15101304989) (lf 3195211)) (node (lf 120409073868947) (lf 140200686117047) (lf 135805726941383) (lf 10201194520)) (node (lf 8265006124671624741008) (lf 57729796874311) (lf 2023651) (lf 126456051843126)))) (node (node (node (node (lf 1597587) (lf 117660629778496) (lf 1597587) (lf 1597587)) (lf 2751766533) (lf 1794255) (lf 7986798647)) (node (lf 1433759) (lf 12819226795) (lf 9076798001593970114710) (lf 3293443)) (node (lf 87421443301523) (lf 106115288604825) (lf 140202699579551) (lf 3187075)) (node (lf 4228128799) (lf 106115691389089) (lf 15638257865) (lf 123155772080156))) (node (node (node (lf 13221601413) (lf 1597540) (lf 13221601413) (lf 13221601413)) (lf 56628540203047) (lf 53331750395977) (lf 2056411)) (node (lf 10805715081) (lf 106114751733905) (lf 1794139) (lf 3277079)) (node (lf 17593863946260) (lf 4362559517) (lf 9445746397716005191840) (lf 1597447)) (node (lf 53328528793629) (lf 1728707) (lf 1958121) (lf 11275108392))) (node (node (node (lf 40133852209157) (lf 15033172047) (lf 40133852209157) (lf 40133852209157)) (lf 468400752277372964) (lf 14698586323) (lf 4722938507099913306174)) (node (lf 46731190509587) (lf 12550824099) (lf 53332555767837) (lf 3244349)) (node (lf 7969822190145161560200) (lf 69823216705583) (lf 55531914428452) (lf 15435874311)) (node (lf 88521223381137) (lf 1630279) (lf 1007699) (lf 17046683692))) (node (node (node (lf 6198790635083801870468) (lf 15033204832) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11678343330) (lf 9002984002601856041108) (lf 17249067201)) (node (lf 117108257235077) (lf 101717107859607) (lf 53332690034775) (lf 3178833)) (node (lf 18143888236565) (lf 105015911309471) (lf 8781695141208057757862) (lf 123155503644696)) (node (lf 6644129827) (lf 360328107062231048) (lf 2056403) (lf 13087752250)))) (node (node (node (node (lf 2483101701) (lf 139650862661696) (lf 2483101701) (lf 2483101701)) (lf 6778363941) (lf 6241787981) (lf 17114783927)) (node (lf 1187857) (lf 1450033) (lf 123709622509769) (lf 3211529)) (node (lf 118208171548823) (lf 4228341787) (lf 9371950412022486253726) (lf 10201653272)) (node (lf 6375858207) (lf 1153027620231119024) (lf 7449960547) (lf 11274649640))) (node (node (node (lf 7231862348606289805445) (lf 13422420040) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059377319) (lf 15101206729) (lf 16846119099)) (node (lf 7674638256168252833928) (lf 1466419) (lf 14967087323) (lf 3326235)) (node (lf 101715094462613) (lf 532509) (lf 1859683) (lf 13422878792)) (node (lf 53328528777233) (lf 55530505183301) (lf 17248936145) (lf 12482723884))) (node (node (node (lf 40134926082057) (lf 15435874383) (lf 40134926082057) (lf 40134926082057)) (lf 92919941079177) (lf 1744981) (lf 9445881521099734106302)) (node (lf 46731190542357) (lf 1499191) (lf 123709890978005) (lf 3178821)) (node (lf 87421711769747) (lf 96111964126363120197550110) (lf 57731273252903) (lf 92369177608216)) (node (lf 123705863938193) (lf 98531217821735768159698950) (lf 679987) (lf 13087719478))) (node (node (node (lf 24740957888517) (lf 17046683748) (lf 24740957888517) (lf 24740957888517)) (lf 3288719399) (lf 52232641470535) (lf 2105569)) (node (lf 1237015) (lf 135802505322663) (lf 69825498701855) (lf 3277149)) (node (lf 6241361941) (lf 140200551833775) (lf 1908841) (lf 92369446043676)) (node (lf 11476983971) (lf 128107668906183) (lf 1728691) (lf 116560715481146))))) (node (node (node (node (node (lf 1106053) (lf 139650460008506) (lf 1106053) (lf 1106053)) (lf 24741763391523) (lf 8560226109437932765320) (lf 974951)) (node (lf 385055) (lf 7449468967) (lf 531476438915268630) (lf 3187075)) (node (lf 47832447000599) (lf 9076653869361651925142) (lf 123710025195679) (lf 3228009)) (node (lf 990879889489084564) (lf 9371806279240076607646) (lf 7047274537) (lf 10469531676))) (node (node (node (lf 2508919334607006007301) (lf 14227767363) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 11275640964) (lf 778319) (lf 8523833451)) (node (lf 3288473609) (lf 35737416572945) (lf 119311307448473) (lf 3244303)) (node (lf 118209782210711) (lf 1126004372998078634) (lf 576514084926357536) (lf 360455)) (node (lf 10671579287) (lf 1597507) (lf 69826438291503) (lf 13087604776))) (node (node (node (lf 581639) (lf 13422592072) (lf 581639) (lf 581639)) (lf 127005875364007) (lf 1728595) (lf 69827243663455)) (node (lf 3025491222364862709779) (lf 3959873587) (lf 14967070875) (lf 3326247)) (node (lf 119309428072601) (lf 69823350956091) (lf 6913024035) (lf 14228185172)) (node (lf 87045020344130017658339344) (lf 55531042021381) (lf 1712305) (lf 647212))) (node (node (node (lf 92919001325701) (lf 123159530176596) (lf 92919001325701) (lf 92919001325701)) (lf 8560118005452542083208) (lf 50583239802900) (lf 2105473)) (node (lf 5704425477) (lf 531458844581576742) (lf 14832853149) (lf 3260743)) (node (lf 120409073885339) (lf 140200686117051) (lf 4353900032388126785574) (lf 10201096216)) (node (lf 123708011454609) (lf 1646665) (lf 2007251) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 12885549120) (lf 1204359) (lf 1204359)) (lf 3020234789) (lf 876621) (lf 8523800663)) (node (lf 1433745) (lf 12819243183) (lf 9076798002144061571222) (lf 3252619)) (node (lf 84022336846697872777953286) (lf 106115288719529) (lf 140202699612375) (lf 3309935)) (node (lf 1302559) (lf 4362477601) (lf 57731139051561) (lf 13892812828))) (node (node (node (lf 13221568645) (lf 15033172035) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 1827023) (lf 8255135803)) (node (lf 5436219409) (lf 106114751783081) (lf 977398781112287384) (lf 3178773)) (node (lf 7896026205551422750854) (lf 9224227823600260169882) (lf 123709890961617) (lf 12483354682)) (node (lf 14966579351) (lf 811075) (lf 17114718383) (lf 116559507521576))) (node (node (node (lf 1630343) (lf 14228774996) (lf 1630343) (lf 1630343)) (lf 22542605918217) (lf 6107619411) (lf 4722938507100450308190)) (node (lf 1220629) (lf 12550856883) (lf 53332555816989) (lf 3309873)) (node (lf 7969822190145161576596) (lf 69823350956063) (lf 57181383442500) (lf 15033491552)) (node (lf 106113677910169) (lf 116561655931074) (lf 974931) (lf 15033172012))) (node (node (node (lf 110511187435657) (lf 14362116182) (lf 110511187435657) (lf 110511187435657)) (lf 10994736874783114616866) (lf 9003002018649834406084) (lf 8657838145)) (node (lf 117108525670547) (lf 105015777091751) (lf 14832803997) (lf 3244363)) (node (lf 981871590655615122) (lf 140200686117039) (lf 131407143297191) (lf 13892780056)) (node (lf 2617548835) (lf 44535120453641) (lf 2023635) (lf 139650191573046)))) (node (node (node (node (lf 1597603) (lf 123158187999296) (lf 1597603) (lf 1597603)) (lf 6778331173) (lf 1794243) (lf 7986667575)) (node (lf 1695903) (lf 16040452267) (lf 123709622509781) (lf 3326211)) (node (lf 100615582834835) (lf 101717040758936) (lf 8265145767599913156766) (lf 3219847)) (node (lf 6375612447) (lf 141300197744817) (lf 15638257833) (lf 10469802012))) (node (node (node (lf 11074183301) (lf 15435874371) (lf 11074183301) (lf 11074183301)) (lf 88859811084653856798556166) (lf 53331750395921) (lf 2056379)) (node (lf 14026940553) (lf 12953460905) (lf 6376104027) (lf 3326231)) (node (lf 13745371906056) (lf 483373) (lf 9445746397716005126304) (lf 1105987)) (node (lf 53330676293663) (lf 1859779) (lf 2105583) (lf 126455112319016))) (node (node (node (lf 40134925950981) (lf 15034081376) (lf 40134925950981) (lf 40134925950981)) (lf 468396903785332744) (lf 14295916691) (lf 4722938504900890050622)) (node (lf 5704425491) (lf 12550824083) (lf 53332555702301) (lf 3277119)) (node (lf 10404368998033204142098) (lf 69823216705567) (lf 57181383196708) (lf 15436144742)) (node (lf 106113677893785) (lf 56630687899719) (lf 1007667) (lf 102266795671606))) (node (node (node (lf 7379382255801213173892) (lf 126458870415456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12483674283) (lf 9003002017000365523092) (lf 17249067233)) (node (lf 117108525670533) (lf 105015642841255) (lf 69825498701915) (lf 3342673)) (node (lf 6241361947) (lf 140200551866551) (lf 9076843046387410583718) (lf 10201366552)) (node (lf 3615787041520735256611) (lf 468414498119122952) (lf 2056371) (lf 109963645616186)))) (node (node (node (node (lf 4630585349) (lf 13422362691) (lf 4630585349) (lf 4630585349)) (lf 6778298373) (lf 6241755205) (lf 16577781975)) (node (lf 1140957193) (lf 26941189365801) (lf 123709622509721) (lf 3227913)) (node (lf 118209782161559) (lf 8254873627) (lf 1843297) (lf 10469212167)) (node (lf 10805829787) (lf 1153027620231119008) (lf 7449960491) (lf 100066832859176))) (node (node (node (lf 1105927) (lf 13893173320) (lf 1105927) (lf 1105927)) (lf 127005338443943) (lf 123709085524113) (lf 2105595)) (node (lf 1204243) (lf 450611) (lf 14832853203) (lf 3178785)) (node (lf 119307280507029) (lf 4362444829) (lf 6913040483) (lf 1695751)) (node (lf 53330676293661) (lf 55531042054213) (lf 2105577) (lf 12885426220))) (node (node (node (lf 79790579942186610048679940) (lf 15436734566) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 101716168335497) (lf 51132995625029) (lf 9445881521099733975230)) (node (lf 1677893637) (lf 34638307680279) (lf 15101305051) (lf 3195205)) (node (lf 102815008792731) (lf 96114251527134608856825886) (lf 61029808365639) (lf 10200907800)) (node (lf 123708011454621) (lf 127008023060679) (lf 549504032302579762) (lf 109963377180726))) (node (node (node (lf 86321394720901) (lf 139653412798566) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 47834326425623) (lf 2105537)) (node (lf 30238247673875) (lf 135802505322647) (lf 69825364451415) (lf 3342685)) (node (lf 6241361933) (lf 140200551833759) (lf 7047274597) (lf 10469343260)) (node (lf 12013854883) (lf 128107668906181) (lf 9224480056518695862450) (lf 117660227125306))))))
set_option maxRecDepth 524288 in
private def p2225677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x187c1ef84928daf01440a6435f86be1b5c04446a98e1a1aa2195c5ab12c2271a192c32b0bee0c924c9c605132527e610b87d093ef0afc4bb44c18982130c19449f58c12182c3f349f39002201c27c87fe93bf277c20c43d387620f4a4f8c367074127be2ca85ab0b9127b618a83a493d7112423244618bb211842a9490d860e0c1408d890c93d312fc25e848a90ff181443f49e786d60da404d49e5886210bc3f187ad10be19841a2897693c7087410787b493c3182c3f649dd93ba16442c287b693bf0ec41d9840293bb1ea42c3884891bb0ad446e49db86fa0dfc04d4663823e054a330c6630bd619824ecc431085617224ebc2cf06512756224848493a716ac32d472f8e5e026a4e8c0fd09e6123a4e7c5e10bca08fc2d68572939b0ae4038826892cf17842f28966939717842f285ab0b2a15ca4e4c44f09ea1202342c7150d0a0012370c7130dc11a7e389869e938f18642d58570938b18642a585fe938717d41da85e70c8612fc20c48eb861e23aa4e0c4910926116428c49bf8c0213bc23b847108a612c24dec81d13770cec3ea49b98f360d043ea46f38de6104a4dbc275065d26d615f82ea936713bc23949b189c613224d7c43907f1238e18483070532238a4d6c0db027511e6070813a88e311c42f3847893570efc23449a98baa119a4d3c10301fe227a4d2c21711e926461df899093470b6c2ee84669343041c30b82e8933f06ec29546a58d4a02224cec53f0ac5266e0d581709333090418249978892119a4cac1250611264e30587ee8ddf1bbc20949918a7e153a4c7c5f50bd6263608f8490931708a412a4989838604d24c3c0e5130b13544c049838aa617642344981877e11b24bfc05d027521fe303887e92fb047c189830692f7038423448b58c6620ec43188b48de308e4182469388261a4c378489183a222424bcc11f061125de30a822f05cd25d6021804505d525ce2c1822f04a905be19383250c7a069c0b7496d89c625b2113c2cf06c20ca2111c2230016089a4b8c1e1056a0c541d146d78d521c3436b496f834a1abe05c809a81d3001407486850e2a1aba4b6c45508ed047608e848e92d7140c22c848a92d3141432d4967848215da4b2c0f508e9258e03483cd081125862f9865c920b18cc482495f8a12257633b85ab0c66196a4adc43d0a651e3e3c787890831256615d82b301351bae220809a852302e4148809a8d0f1a1c375841292af047c1ef849092ab14fc2a8495385d20b9c08582350466227a4a8c7170d11253e1f2859907c1253605380a50721252e2ce854e929306ac26385188caf1124241465587ee02a41f945cb8cae172c32a49478ba2175c32949458c220d4c174494382be0dd4194494187be125249fc6ed082524f619d875e9277166440d4939856e0e9249bc7d7066e1eea49ac37906f6026a499c3370f7d24c6339892f8a12186c32f492d868a23da495c0f3125313bc300845308e5249e167815f06ea2402492c3410e5123b61b188ec924713e4329492186761dfa484c329065a068c484491f86ee0c1a48ec23d06e60c0a48dc0f30299246630088ae922f13b40ec8915887a12a429d491386760cc43de49118cea0e7c487c36f06e2026a0fcc26903f209aa486c23d0135242e158826892130a5404d49078c0e18243db83df0f6124162d5865c8dcf1c34373490387be187c2484901860e23fe2f5832891fb1a041d248fb874a068c1ce48f984720b4418448f78c6e0ca247ac2bf05b523ce1b6861d0cb923c600c88ef87620ecc20448ed86ca026a475c23d11bf237c1b488e98be20c2a473c23905a20c0a472c28f11c7068c04d48e18562026a46fc36906052376157809a91b709ac13481f9044923661b3865e91af115423948d587a61022469c44908d1234630d848e919f0f7c2bb48cd89aa11b2465c2b70f7d232625380ed02a1231e2cd8266918b14fc2aa482990520062461c747109e026a460c43d0a7522fe22b80cc8feb1fd43978018917b12a40f2815291771a0429d48b9856e172245bc1ab02dd22d631a841891670d4c32948b18112104c35287170dd922be2778642915b13a423948ab88a612420dfc4d5037e149a454c1a7019604a2453c4f90a4d229611785649137114c24548938b7214da448c1e30135223e15b81cf0745221604480630d461c5434d46ad82be0ca234cc6150aca176c175468f81121a64356468d83a6079c04d468b857201b4134462f910a178432f862f11361f7a317c8850bc2197c423888f0b56212430383450c0221042f3873d107e20841f185af057e18bc4218891092918be15f857f0c0e14fc1a2844905d20b9c2ef810b021a08d4119873d107e20f440f873b0aa2153c10f83c5000a1a24346868b0d1e1a943778089013a026c1bd87f70c5a18bc20948859126187444248a38a7e22861098550913f001404486890e2e1a92449c8930cbd227600288978d1e1a32449c89b110b1f7c15f8643107e208444288930f162104072889705b5226e1b68377101a226619887f6912f1f1410e8846912b116424a489389c61062448c0fd05d1223e32d86191092223c2bf8846911f196c3e286191092211c29f821d0aa1223600284130d1a1c4c377488b88860ae42e448898b2e0904134488783f609d2442c4e708310d2608684fb0692220e24185dd05d1220626784f50a4d) (ReplayFast.packedGroup 6 0x28f2555c6090cad2aa621e8536947f0b0451f4aa7842e0b6a552c35b06b21a92551c20b0aa128ce3b786351465112e2258467151f2a445474aa184aa007412c4a7f94fe0b1c3ed4a9f899a149a54ec043008204e254dc6710cfa21e254cc41d083611b254bc3b5076e17fa54ac423084e14a2549c3cb11a52a46233841f08d12a3e34986fd09b12a3634486c295170eb41d4846895130a7412a44b78cfe19c440e444b889612dc2334a8789f2044a25dc44b099a13dc25d4a85889211344a8c95102252a0e0ca81970ca52a0621484270c9d29fe1d683af0bbd0d5e31584fd06ad29f633f87be94ef1eb453b4a7b8b4215ca4fdc22913f529e61a3865294ef003400b80150e1929d600580f894e7069c0c44a7188961334233435786ae194a537c55104aa14f411485728f8700343e14a39902228e24fcc20f13f129b60218041026d298e531849094d70d341a7869494d310ec34386f494cf1fec5184a658c560d1c49147898fc6005c00680150f11298e09385190915298606e84d508cd297e14c824a94bb18ac4914a5b8772154a4aac58312a9296606b80e71119295e1df855294ab1a5c529c4cd09a61bca528c439086a291a491c60f1245293e34a8a4d8dca0f6a525c58f077e260a518c00d146129260d481b10991291e27b84fd1161291602c81c10275290e09d813500b223ba520c44d01fe031a51bc7c9146d28fe070833713f20b6a51bc00d146d28f600a8714947711342334a39802e005400687468d97022438785a884df1234247804f08b2116c00b83b4800b0014365826e946f005400b8706946b17e42454a33802e005438e4a31802e00543fa47c3802e1f0a3a7c9a10e9e0d14279865e840f08ac1038256866b0cd4199c77f06661e0a19ac335067e1ef24f8c21304b5277e30882e693b321d42c687b2825f069c065812e9363178c2fa8472929f0e9c381889e927f03b408b811502962474036809a91ff178c194483b8c7a132241cc48d091e187c1f1483585ae0b5420b483180de110405e482d82ce18f4113482985860b1444e47dd8c7a05ac11344578c7a1f7419441698be223fa08ac2d708ae04540b480cc904b1df410b879690430afc174480b857e0b9a2bac5750bda15e23eec16d082d1f0e00a87348f4f0ec423b47698cf227c23a7c617144100663a780188e3b1c743b447898e5a1e9a3a3c7330f111cd63a388288e431d2c39a47198eae1c6238bc7210e2d1c563a987148e271d64389470d8e4a1c32383c7290e0d1c1639e87048e8718d44d84739885a253a20cc74308311c0e3a087028db700fc36d43b3809e0eca1d3c737074d0f9621683e487c310b41f043e3885a0f8a1eec42507b90f6e21283da87b310941ec43dd87560f721edc3ab07b50f661d583d888331ce420c4017802e1062006c00d0831005600a8418803320c400c47698ed200623d3c7dd00311e2640580188e6b20b400c47199072006238bc78900311c5641a80188e2720ec00c470d8f4e0062383c7c300311c1641080188e07209400c46db8e6a006220bc41700310ece1d98018874f0e9c00c43b5876a00621d8c3b100310ede1db80188d2f1b6c34b46d98db61b62368c6db0da11b1e36d86c68d7b1b6c35e46b78db61ada350c6db0d4102263818088800b1c0c00246918e1a1a42380c7130e0d1ace38986b28dcb1c4c37245498e2e152237cc717127d1a2638b86888dbf1c5c37c46b98e2e1b7a351c7150d451aae38a86b88d4f1c5438046318e3218c22a4c7050a91022635580888d471a8c04446958d4e0222002c69500091a4634880048d2f1a5c00249538c26254a486c3131219269e4ec89de91df010c4d343498c2e0d22209c4290825235647788d4945f160c451488580822212480c2cf1201223e18a888e939b166c4e64a1d83ca28724d8c4551361258e2538962945b15fc4aa494f8766253a48ec2cf123925161638944821f010c0874237808a08da2a4c3af0a9110ee211843a87970ea41e545a9885216a2280c4270a010f261d483c880c7010403140618082018202fc04100bd0f7602383dc87b7011c1ed43d9808e0f62089c043022504460218110939f165c4e7429188620a424b7c42f12dd25b6300896c80f3012403c4075809201d203bc04900ed111621584448257012c095412f809604ba094c04b025104b6025812c849701341254249809a092228cc42f0a310f3e1d883ce87a30ec41e8451d885e147228bc42f0a2d146e217851a87cb0ecc1f243e187660f822d9c4310b650f8e1d983e2852f0a5c13a4949885e2522454c04b115128ae1b68679074528a629f8564944f20142c287f6944b142429a4a238c3e0f7c2b84a218892041c2414a1f8d6a1aa6354808892a300144a886b0943b1a0c48a46898d12001250dc22f04ad286606788f4942f0efc1f948e58172239250ac5f30ae5284e2ed8550942304941834a0f80e62032506c551112f176c16d46ed82ae001444b86ba8827104c2d486ed0e2e1c22505c623024e0c1a504c5f70cbd281e2fb83048e5f1fec3974a058eba085c3bb49ff81c2268a4f8c9ff13e107fe0ff85fe94070d9c33046d78dae096a500c46108c927fe31d8367056625640af832506520b5413a49fd8a4a0fa424049fb8b4215ea35fc089038e1a8c38a86be8927023c0468386891b12342f7849292c3)) (q (ReplayFast.packedGroup 6 0x24fa576c3ab15d92eb62f28bac950b0eb454249578c46255a520c0d3148105b6007816c915b114c4564b39809a013c2ba446b885a10c42ba43bb88d60eea225c42708952bde2ec8af68083010459c4b678b9e2d9a528c42714a12e863078ba09107185c441489f808a227a583c617160d2d0630a8b408203010c0804b0d8c1e193a49fc313127d253e36d894e948f109c52346138c262c322f6c30f0bd92bb62138aec975b17e45d64bb1861e2eca1e4c3a907911a163388684950b010c5424a638c46298a471cb9511c5255e2508956865718641954457906a115a520c2cb148105b631e816c9323003c5d845818b022642456c60111592e0633c8b80972718745c94b4d8c362d324c6c623131912ee31484ba94cb19b453248e98c4623a25d4c6231751045607681148e73013c39c43e5809e0f921f1c04f07c5221e431800d110d2eee0fe824a967301640298b388a3b12f428e49b381e626ca5dcc10715f52ede2a8821d0fa92ed626e801687870f0c10f8552910f218c00b80150e2513160d884c50a310a561b18887065905b60b682d70026002422b829506592ec60b682d70026002431b8b8308ad2c365868484971f125458e84530965233e1b082cf060917b62cc862104820f7c2f68577056a0abc5d845ed848216642f688ce95db13e427b8aec8bdb17ec2f682410b322e3a5d9cbab1602279a5d8c5fb14150f8602783e09417279c505809a975f0b3c11e837306092eb62378473007203241db4bab873a0e7c1578a089753116c0928494974f10e40e2852a974b10e42944ba388720fea5d0c4f916ea17542404b9f861206b41824b9d836212522d9c5b30b912e6e31d83770cb92e6610e87be972f0b4c0954b95809601341844b93847a0df41824b9184c600b413446f185a21bc25b9c441080d032e0658b72971f2e1c182826900e2279a306c60d069a169c3284b8d8996190a5c5c5a10ae92e2636886f2852b0a5413a4b87809201341344b8586c20e725c1c36304ea0cb25c0c36f16ff16bc32e4b7d8c222a943528b7b89fa194a5bcc431085e196a235c3ad075211aa5bbc07104d52dd6336892292ff070c4bf4b73834e04aa1fec57307fa15ea456c49711592dc628286390cbd2dbe1688245061100ae0a7802b02a52db6005824a805f00bc1e9499585a20eca474c2d313290c0e474830296d70f5c30784f90ac6174c3274b698c0a0d2c32948b98cfe22e258fc453092e2c7a357c19f0d5d15e630f859907be15e25b3c4470baa2aec2644b6581ca265a460c4a311812cf659e82ea96c7085c16280d105b52d8623485d90a9d133e26784f70a4d2b2e2a08aca86170c5415a82af13ce026c08d830a96bf08745164b5d823e188c24d88aa96ab18645aa4b5b899e13dc2924b59842e24162c685508d0b18cc5a48619120a25641b786ea87931a1436e83c896af0d043de4b558b620dbc32e4b538ce218644824b51841a22725a7c2170aad28260ed8a08946318045184a098396026a375c9ef16921baa4f6c1d713d90a461b6861d073e0e745048290969b14245a5c6770cb52d262d586190cb606c432e4b47815202942944b45959a12025a1c16109912d064bb822f0bb6159259fc3d7090d227e116822b113d2cf61278136967706bc0944b3985921a9259bc2c905d52cd620d88b0966703cc2384a09834206945044b319052177a597c02b006e099a596c43511612cae060810e96530f6c4e44b278bf217b44c64b258772153a504ca09060d2c8e1688621048a0c32590c5bf0c852c7e30084e915c92c762468491138217f40d88a0a9627189c5894b1b8892120258cc94705cd2c5e062810e962b114c2374b138c5222c2588c82905b52c3e07e848c961b17642b14b0b89c611ca584c6290c9d25961e68964960f041c4d085dd0905255610b8954960b120c2ea892296070f542434a59899a134c52c4ab38c6a138c3214a318ff628c45594b0183b60ad41d24aff877e155a57ec58f077e225a559cab30c85225e070889694631fec5184afb837604d2571c3d715c528c62718a30907303f4279883895f3054c0a881d501f52bde2e78449089a159c57ac6890dc60f62577c29315dd2bce10f82da95e30b5c0b1832895df07f413a48e185722382574c2bf06960ba244bc217112e2ba2576c3d915d71b943774ae9842e154a573c43d08192b96237810588e600e41e840d980a6036409d4101820a040444f42c985920b2c3444ae38b122b8c2ed897695c71854117856695c3142444d4adf8c1e13e432743bb88da29c41dd88b095ab1a0c56a4add824a116c4814adb8b3a177a56cc08103192b5e06788d295ab10f424e853a95a711342344ad18a822282567c1930336149a166c2cd089a177a140c287050209521a8c2c702060d42566c5d90acd2b2e377854311392b26310854b048a15ca563c3c70432260a562c3530ca12b0e1a983208b4b16943284ac18846109c2924abf875a0ea42324abd92ea1caa551c54315452ae642c88330ea222c251fca3f0f420cdc3ce49418c3e25021a8c35105d128fe51f8ab90ff92aee279865295730cdc3e54ab78b1a21a23e1c84f0f8528fe51f8ab195621d8a55ac643146718d43b7800d14652ac619b875e947f28fc5584ab38c6a28c2558c8030b1a200c0708aaf93f22832556c635147128f642d8017001a) (q (ReplayFast.packedGroup 6 0x21cc43f89930c060f7c50480fd17fa1814304887310fe0f7c4c9860308a6226c53184bd10fa085c300885a97fb21b45fdc0e102692fe6025804f09212fde4ed865f0cba14542d7809a97e72fcc4254291852223ca5fac04b009a0c0a5f9c7b910fa2bf44364bef916a22ba5f6c86709da1e425f5c19902712f2e1148345060522562878894976b083c151825a976316ac2b94bad8c7229da5d5c45514ed2e3e4f189f90f392cee59d848a812f025c5f74b79812e2eaa58fc09717d52c7604b8b8e8bdb025c2f648dd812e2372578c09717691abe04b86ae8617025c1854a0b812e282a51ac09717611bae04b86ea9413025c58e4a03812e2822342c0970d09238604b88e0801b025c0064015812e005249fc097127d09be04b826e802f025c00b49e7812e279a472c09711c9276e04b89da926b025c49a490f812e243a3b4c0970ed1243604b890c91c7025c47149c1812e27024e1c0971385256604b89589123025c448468d812e1a32484c0971211244604b891091db025c476409b812e026a4f8c78509ce28e24f2c77f135b139c51b4171830606342618170932325242474989812e130400a800d08322a5a4bec0e11311218e2cc83df12cd00e6237803908e50e5e04b88dd072e049c181485f86761eea42dc5d108e6033c16d485788b220ea429c87b15fa2122177c3a105de0e92427c0b500e920fe432884315fa21ba411c3d507ed20462ca843d08051076293841d0a511fee27784e30f1d1f8e22d82f08f9303f43d6c2cf06111dbe2a585f907be1264481889b14c6012c25e8bac8e7f0efc4bd463f8772101a235c623059e25f2218c0e508cd10be34b86e8852b0ee42ab417d852a0ca20bcc17d02f2149a014c183005201e2216c4f9037d10ae0dd89ac884303f4243441589f22dd44a385d305b6118c2a943c380c21a7c34a43bd946a15ea178c16315e20bc40664385845e0b9213bc2c71321040623f856681d30f0c07440d98b461be204cc361073d025e13b809710b6026440887c90426216c2df857d085a10c41518a2d10be095445082290a7a15ec30c86210ff5026642d82770b7e15f404b882308421054215842f146e084c1c2809910c6228c42f8595107e2bfc42783bd17da2c7c274878f10a614cc29b84a503661dbc02e89f102720364551829f054a04021dec213107e181457f884f0c42208c39f842d0862215c56888a10aae14f42ec83bd0af608a412a8257053e0a9402e83eb148e1dbc2408b5d10a50e1642d82130afa09343f1838510c61fec3d6846b107e165431f446b90b62bfc235884e8f5b182c109857d085a10bc21888570cd228b442f85951142155c41f853d0bb6174c2ec83bf0af61eb4427822910a60bac22980fd09291fee43187e30c16084c2be863f0b2a187c41f88531142155c2e985d9077e213c23588570cd21eb2235c4e908d51eb627c89230906120417183eb04ad18fe451885e870b2de430c838488d710ac21785330a6e125c25281b310a62f2c3b743858fc6280c4f282c70ff502662178431013109de04b83850cfe216c21584310b920a743e4821317ee216c2c68276870b025c408885b0b1a1f2410982a3145a217c13bc98b08d5080610b825681330db433040978f5a2fcc5fa867f0f92080420a8a3d0ce218fc43186050452025c1208276812f218c40884150132025c3f1838506960b9c15e82c7064e299a5fac7c9085610c45fa8811056e172442d859704ed2fd619d87c893bf0afc1a589de97e71f2420a8bf314792de6319867116f109de5af885e8403105404c8a37147a09dc13a8aef04022fcc3d6821317ea11ac5fb4bf58f5a084c2df8bf517ef28b442f4bf58afa084c31b842d082a10c42bd85950bc220fc2ab83bf109e0d04457878e97e72d7c42f859708d5280e217843114052fc616580ff05d52fbe273801697db1a040ef84ed0a6d2eae58088ed17552fae5cf8baf01352fa60cc813497cf21a4070877685db085c43d42e585da17441724be58c420914591813d06092ade55b87ae97c714241f04be18bb6173417349d193a2194a5efc63712312f3e15f89a09797041c5e54b8380b626ba576c187031602cc040499186a6277a3f7c4e30f11115e070846681a7034c51d42738fc61fbc0ed872d04e623b449b43cf95da158a139c9370fde1cb43f18a0913220c941398789079e115a4c8c1670f111fbe39687e30fde2e0c5e78991030e0aec322867f07421e240b3849293231cb43f189910fdf1fbc3b4893697bb162c5edc3bf16c126465e7867f0f1218d432186010fd61eec10e8b8305760e84067864509260f3c4c880f913da1e7c5e8c58d14192e0e3dd8bd1019e2e0c3eb87eb0582087416d4b838e5a1f8c4768b8297b3059c0c44b838e5a1f8c33f863707422e0c4ac82d50d592f465e7818d17a202025ebc6530512193a5eac1c100b204e25e9c63d02ce0ca25e8c937079f002c5c1403d879e00f25c1c6370cfe1e2427381670c8617a45c18328979f139c3c44bcd90fa0d2c3f54bcb80ba04e25e4c215041222725e3c6190aea15c42f9854b11e62d541244bc589f219a42408b4707b6018435086e897870c441834bc18a12127c29a4bbf928e25da4f8c58f13e12ba63088ae894f708a453d4bbd82ce062a41dc16710752ece18a806d0295112e545844a95ef0eb457b493f801e) (ReplayFast.packedGroup 6 0x28aa286c24106da0c3c4ad8303060a14345cb495b84820db41878a070cbd24be24e85090ce6256a408c63316951ce62d58597102117462bd87390ae5137626e85d0902328545a640cb8196204430389e09023032c43f887900ee18cc303881b066219cc4028377125d032e03b81130c0a04c430189bd0c6619cc065850913a502de19a899480ef044c30180770c0e182c05b88110fda0db418786f117e60a4633a863305212fce00780070e3120463058603022601dc05b881116a60d9c49b4bc7902e2ede19d87ce816f181c03b8633016e2e4640d8a6386761f4a05bc60b016e217c3ec40b794c601dc1bb80b7001e001c008874716e30cc43fa40b780ee044c12081310196180c2cb85ab016d2bf64098af186621ff2531cb5300ed26563f883390f09032e30480cb1029226e3cc83410fa521e6303860910e1216e2fd82410aee2e44215481184820db418783050bee20fa05bcac90ce22fdc32d82b90a1e172405b800d044a09923b7c5970b562ce44fa82410c6619c45a9857516920df41f088e10dd5032e30486070c0627d44388241019517b61bb82cf0619032e31983310ffe0ddc16780cb065115e611e809a8197032c18640778c0a1824439875910fe264c08985790bda0c3c12081310b2e19fc15b8269172201dc05a83a48af318142e7887d0ede21b42bc873f109515e6302887f0226207443c866f0ede21b445a85970c1221cc4c982410c060f7c43185770bf217ec2bc881112820c3427981b1037e14643cd84e70c8515e6302887f0226264c120860910e616dc2bc481181fa25f23b7c605116a181443e860910e621fc4c985cd0c061dbc425858b176d10ae1698994822710ac30287b90226182c3cf836d0c0e2d4c3db45d1892e2bc400680150766226a215c42b02262044305867b0c66298c28485d1125e0db41b8836f0fd61f943968afd0d1a026c3ef843f093a14e2408c42b0c0a21fc43e8609042e1634439885b10da2fcc070898307be12741dc881090b713a43008453092e216a531c67b0c12180c4fa836d16e2214e0068015002e1c82215c8530c66181c2158bc717fa214c3058a6298030054006801700312f1e4298633022610ac4298bc70c1620fc1394bc788ba300a429c42b01c21814600442b90a618cc2154bb58b221634423442b90a6182c3038113085621ac41f87e4975b10645c6c015002e0ec2215c42b10a520fe33c85ab11e510ae3058607022610ac43b891f0fd110ae08986011182182c303883f14c621243cc805d0855298e089867514c616ac5a988f306ce1f5e19c87d694c7247c3c0483f822619d430586090c0e180c41f87ed10e20db432f850f12bb005400b800d0e3120fe089883f13ea247e1b68b52918319d445748538c0a21b445a81130c0a1824439887910fe264c30186010ede212c02e867f085622bc3cd476f8c02114c3b7849907be17fc56e8a6305a2138c01c8712907f19e41ef85ab0b2a2f1a18cc5ab1699044e18c81130c1220fc3d886070f6e16ac5d68b4c907f0c64089883f10a522b6167891e90a7182440a85090c0e206c301895c8ba319cc2e8483f863222b422e86090c0e044c3018673118220fc28486330cb616ac42948c182260c6433988c10632127408985090c0e180c319865b087a16ac29984ed12df0cf43cc48c18ce61824303860313ea21c431985950b562b2432d8505002a003439048ad8632044c33988c10c0e180c31988ad0c12210c2c8805d176a1f32460c6730c0e180c31988c1115b142432d88ad0ba318042e848c18c12181c43289f510e2128c274859516a610f42d588c106fa27bc2998b3912dd22b62d5886a8ba318cc274864286330c6445688130f4603842e88aa7103122b63058607022622b418c8b8d1807181c4358bfd90f603845ff4b8d86620cec089860b06322e340708bff0fa12e363f287fd163b0ddc5a94a5b8c6619c432149bf8b2a271a4bfc57d138d241e00b87048633044c18c87a30c0e182c456c7b70f3e2d4c1bb884586621e8218cc601022618cc18c860710360cf433888af0f310c6618c88ad102e21144ec805d176a1f3a456c1130c1218cc3028603115a205425b85ab0cb6143c51c48ad8c0218cc301866f038619c42d5865b09e62e3429348998fbe0ddc44c43198226180c18c8609120e1ec422984990916143c53b43198c02063c22984990c0e0c6443d82ed10b62ffc27780db0f310c663058113031e126422986010ba2180c1ef8903113603f428788ad14720c6443a821710b613bc3ca892981b60b6a18cc1c3063122b62be858d0fd62d4c2d582fb0ae90c6622986010b9a04d406780db125211d43cb882514b5063e2e6860916b221ba089c131063218143dc8113031e2fcc08986050c1221cc4568897819e30020c7c605031e21b4302860910e6127443f83df10220ee443e858d112d063e302860910e6114c24e860109d221f410b885a8227181430488730c16181c40e89930262180c43c866f03862ff4601884b0966164402e897f0272033c06d80d10f3603f422e89bf07720fec1fb843507aa0f7458e86e30dd213cc36f86b70a4e136c08984b5031e1462601c6050c1221cc24c886d01c2300643e8bff8ba22a9a5fec605103a21e40e1860910e62ff4425805d12fe11e406780db10da24a43cd4bfd8c0a207443c81c30c12)))) (q (q (ReplayFast.packedGroup 6 0x2024398880f14af0c8c40c402980522eda527c21710e9292e293841d099a1be250ac33b0f95280627c8b1a93eb1094527402980520cec3ea833b094e1f2c09882dd0ab20f9c250899093c30eac5d0882a938b010c02389d50e9126fe33784f916ea2e844f585250c4e18a41ed841b15d5264619d866f0f9a1f043e384f908922aac24083db0dc61ba437286b71322264e293841d099a1be43138adf124616741a78b170bbd264622481b7071a2cac5ba8a711522189c37749818f2629943c140298052088a105c4d5130a23ac06a80e3041622723a1c69514d60a841c84245867a1dfa111c33d1241058e3e68a650f7900a64898163067600a2101c7af0936146c53b81670e8500a616786210446212c014811f027e080c255402991ca00a4079865480530b3c01486010f95088e0a281470f96080e277818702ce28da0b1c2451226188422e84ab023e17a418c85e70bc6250c0b1814501d603c44728b950766105c28c849482c717a42f2811f0406179c2f185e9023e18841118b950296180c03280b1030625240b183b30929088e2f385e30bd20bc411187150e0a1c341d386db0e06247e2c68323877e085c48f42238bc617a422e80070c06088c01e424588ba12ac08f8323028a03ac07888e5048a2dc2472c62116dd091631082cf0f5a18dc5ca8245152d0c8e19189128fc718d400643238646051c22e84ab023e0b3c31b87e311ca152c101c22304052396472897f86761c1a48fc55311d6292c2a0854314b123ae1df8a011301239631b82cf11c91f8e16787e291cb001c301807f031a139c00648df836e149a191c45d0956047c01481a9859e244a014c621172a212c18483070296091c1228323070602340d4802886470dd431b809b00ca02c41918a9691330c4c12086210b2e15dc2fd830910ff2e7c50a442d8cda1ec43d7842d0ef9212e0a0830a907f2bbc193465581d603c439a432382c6060a101c24504062c8c19180968c0717344a1809a807b019403f803c8b9b188412383730619025e04b81868633051c185c1d511c5049622d8125019a25245d4407785a6116c0928991019900b6016803b080d00de01b88790c0e182c3f680770ef2047c43f860306160db41888bc317ea17dc18c88eb0cea173218cc607006e182c3f680770ef221e408f830b0c0621fc1b68bc306220b442fb83031702092a185c607006e2e4208ec49f0a1216ac2cb867706321ce444586610bea0a6408e809a82270fdc32a805e806f00dc305860302260c2c4fa45cd92e22ff432f430b8b5619c45c9878884df1d1c00388e4822700dc319883f061600dc30185cd023e09bc1bf811306260904474830905a22264425874691330c4c01b837706fe2dc4425c00714ad1dbe10e87ce822700dc2e681130c0616ac3388b9314ed173608980370c121dbc3d8430b806e18cc03b830b107e1d92185c077061516c6198876284df2d4c01b41138c1617344df8037123e044a0c7c00d002e2d2a089c113031e09bc03b87650942203424d8813172e2062089c18f04de16c4250849b0c16044c3f587e5172e1f7a089c9f9031e09bc2d884a109360cc401b860b16a60ddc44c8afd0226200a36bc2d908cd16c619d80770ebd09be36b884b006e182c30186330ce6063c284865b0b6209bc025811f11222f0426f878884df14244688459001a09ba36bc6d71032085c2c6860b0fb2182440a884b006e27841dc88df10260efc4bf880c91bf18cc2298b5d0c0211d407a80ed076610ac4e246d79326237c425860b0b9a1b5c4dfcb590fd525fe1ef8b27137d1b5e19d87cf067600dc30586d70fa2085c089889916a51b5e337833b023e00dc1ef8961164e25fc27987d1042e2ffc59980cf08c6149c0d9838f0dad2c762878c009327237c305833b0f76212c01b833b13262c7419a499392561f2a46fc609112f0cec3e6487381e20194436c1d50299212e03b860b0ec21d94185c03706622c743b140378c0a264c03b877b0eb21824439811f006e30241888bf3048e237a01bc60500ee1dec30488731326047c3ac860318120c4442587b904820c2c60188e90612279c168806d176600dc389484b8c0a01dc3bd860910e6212c4c9860500ee1dec60483110c1221cc08f875902a621b43dc8c0300da279a436c60500ee1dec4c98c0906221824439811f112e053a425c49b094221b4602884a980f165c33d8c069813181440e86051375301e504842b061130165cb887c98070c4c120830293df11044f7430b84820c2a5fec51501352fde120830b04d12fce0f081cf01352e5e10b8112972718e4287865a971708fc04d4b4d893624aa5a5c0150e392cce2e785cd08d22cbe16c855294af019c4444a2b80da222250ac143111323844444a0b89de2cca503c21d0ebd07ae04781ea93c317342a9495f80de257a4e9c06f0135257e0ea815492b7139c44348e58b2e19ee033831304820c0c184885b165e23940a5402b80ce00ac0a888e5006f00dc130458f939a026a089c5cd0225143611483d51715044e2c78a56819703ac3a340778c06044c03b80cb0c0e182c4e9867b0a1a21e43f6850906da0c3c32f86f10bee2fcc4ad450d8c0604c408980770196274c4af867b0c0614344fa49d38c0a044c0658993061e180c43f8241119e201c03b86830eb20ce451a879a92b72e4c505868d056a) (q (ReplayFast.packedGroup 6 0x6cc4718527013a13542a2c4f90cda1e1c3c686530b960e4420e833b0c4e18a42d38b89055106a61838345094219b4425814b019e03ac07887210e32112438a84670afe105410e8706824b1174255811f0c4600a401e81a9024a033c52382cf0a8a0d1c19e8782948f1174014803d03520c4c09280cf0956047c3118307068a15161f185450cda1834233846909aa0efc3cb460d888e175455d8494824b00a401e81a9024a0b3c19a44178cda194430685a3148d049601e831308ba12ac08f8623061208e4114802907c604940d488e500ce052c0d988e3013a25bc20b8545867a1e2a20bc66d0b0a105c26a85810f2d105e293852b09e613dc27e8435092a111c23283e9077e159c2b485450b4e2ae20d4c45d0956047c1f18313035203ac078841705a20b3c5b844178c462e54183830904720ed420b8b71092a0dd428c41a988ba12ac1f181a8965b201453cc62b14f12c9e08f862306262e5418383091096049411c82990296019c03683b5173a026a0d4c1a9023e188c1898b95060e0c24425812504720a640a5806700da2dc4493809a96230f5c5004a5f859e1eb452f830683fb18dc16781fc94af0c8c3e84987815a1afa415cb4704b51f8e1d583ad105613e4240403d80520b74098803d101e1cc440e87a3102e206c33485870fc61e144c3881509f21ae440984a7101a0f5c5b580c5090e12042d385d508a2248c0cc86a90d6a043a4c3c785102e126c2508813101a261c40c47e3807a205c40e86690f4600a440d85870e62202440781310fc6205427c81c71026129c079860109de20341eb8b6b090e27242408b830b46169c22385d508ee248c1dc8199165a0fca0e3c817103a13e40b986690f46206c16e8aab038e1efc360c817099a134c2c387311012203c107881915a2231437783c708c62c420e3c9970a4e14945678b2b015a1acc36081c68fc7205c3d187311012203c24d84a11026295c406403d976e088c4dd803d0236047c07e87e30f621b6427c8aab04051f8e3f1803d023e2c9a3f1c03d023e03f43f18a15067623a637f87cc807b00f45db47c9867a1e520fec8e90f9100f601e89ba80ff07f43e4403d807a01fc593c2cf164d01fe03f822296df1e641eb878a96b3010c0238486964710941d5844909f22dd42e586270c52169c59182a096970cf43c84b33867a1e4a03fc03d00fe092c3f1c66f12261b5e27780f30c6e1b5c1a287e28daf278444b84f916ea2e842e586270c520a840d986d6854310941c8841d14960a841eb84128daf1b5c0c3407f807a01fc593c33b02c52c8e0db81c5154d2c5e19887fe80ff00f425583e705ba04c403f88e9068a092c58b8a1491d318dc4748328962f271433789e1112e2dd45d084f90892189c31484250b962aac52581b7038a2a9c2d38990954f2c4c3548a910d6a2caa03fc07f04970cec3ce407f8c6e250c01e84ab07ce00a403f8aeb0496274c181834513c219bc44b8aa709f22dd45d0814b0c4e18a421281b314952bae1b9830305260c9a553c0eb14b303c44bf4a4b8722107429482a714d1274e02489d280ff00f40a38145005212ac03f88458c6e1f8e19486d782ce0bc619d8a36844319bc560834f09f2265c5558527165607143598a6a80ff18dc4a1834506e60884178866f06761f343e587d30e0e13e45d084490b0e001c2e58561013601fc418818d053a132c36b82548443111c337833b0f8e1f343e087cb0fa61c9c27c85871556194c2e584810ba6169c2b087d113f210542a983c504ae095456780a7162500f60d4803d0445060e19e877c807b188c01e830900520c1c14c824b1776244c31b88e9065900f60d48147028a088419e877d1496126c11084a1067a1df40a2802907c604940a3870d108a1f8c31189430f920dcc0c1803c8443088c1108147028a292e04b891283fb0c340fe8326812f025c474c167002d0886110822291cb0cf438b4221828a00a4250814709360884489487f929214641d3c4e7030d08861f1812513ba188c31b89430f920dcc110803d074e1c0c36d87350e0a0c8c38a403d800e00f404d4221830608823e4c30d064e0a4c12541838066060c0b3800c8dff13e455546d98f6229943d046b989aa2d92137c81509f2090431085d10baa18ac24187c90fe100a636c8817103a19a4014831304de205435c87f10c56174235cc6b9005109be18982410c42047c47488e504dd174627c82410c42248c32783450b420c142fd85d08db300a448986b98626090431082cf0f5a2e5443f40c5837a2e92014c029018a0c663c283410f7d03160148817103a19a43d18731101e15640b980c51026126c2538815101a13e42c886d90a4e1074294843906321fc43158adf17ae10441ab868e88231bfc38884db082216a218cc621059e1ae40a083188db3205c40e881509f205cc398880f026206cc35c87f10c562f5c36c83570d7d1b66055805b04b6085c40c46b981e60d762778187059b059c51c40c58052205c40e86690f462024407855905ba04c406286b907ce128440a84f914022aac1ed86e30dd2292c35b86d90c4e2b7c4918bd70b3a06641ae82cd021d1ae60148a590f45064e406859114ad031640b881d0ab20b740988a5907ce128440a84f90892280455583db03261b8c37486b90d6e2cac0878a9111a600040628aa70795296640b880d0b22) (ReplayFast.packedGroup 6 0xd5c3be87b1128613e45008aab07ae03f43d4815115d6274a1abc2cf05f20b741aac131027e225a17cc623023e05440a780b511c50496092813d8f46255440c4125827a04940b1c02906762bf405b892b02c504f6092813d0f5e0be40798182868f18dc30085fe85f304f40c18125027a1ebc014828e85e702bc294428f8c0213bc5d5847284d3088c0fec0f3142904f61118125027907ae16786371286188c03c89c103fa013c0f5413d80522854167866d12561b5a092c125027a1e8c06787bf041e1b044d1413d9226092c111813105ba04fc092813d019e00a444b86230cda2a2c2ac81fd068a0dd41b9833b1382013c04d809d0e4e071c32984f3082e123c2238a90838f175c5c782da824b04940e380fd023e1bfc40a41c7824a071c110c9330fe1071e0928559026208840e387850d722054311863700fd071e13481c7102909a631181fc844319a4014834505e608843c280e509aa1ae42338815088e175455d848e84431ccc2ac802903d601e44068b11102901fe167807e83d70dd41b9809b13a621b209fc66d1402109427c8aab16b211ec3f1844916460d3c1a682210716134c26681eb168e2a9c09f88b083d71334269858707ae109427c825b04b2085c10a85610c9e189c52986ef0d6e1b845958a9283530a3c294414389ee2a7a0a0c5fd08562632092cb8f067628b43e84079823e188c1f1898d138212342fe8095011a0724262814d061a2db403c4029805226f2087c59b11c207e2065c59b019500b608d807306262384134826b05f60be401684411219032e4708268807b068c0f5838280532f1c01e83130052043c39980cb09e613e440a8623023e126c25088f910260f8c24a8ba90bfa111c1da81a90281032e08780291036032c07e811f102a049440984a7167e2032092caab1029032e08786690052206c01e8313024a1e1406588150286204c253880d0b0a0f5c197c4810baa17643298bcb0acd050e35c88148197126c0658812824b043c39986690052206c01e83130286204c24d84a7024a205440687f10b0a0f5c52e8345060608a45a24143821e19a401e831308ba032c40a84ab00e60bfc1a288e7060608f439980670e8e03ac0a142ff80e61ccc1898a5d0fe224742cd8067124e238446d40cb8cd200a440d8731101e00f41898623094223e440680cb068a11ac5fa8303060e1fc411e82d30c560d5c1aa87470c9e168c033878509aa039406283ba80cf019c0788143907e052c0e4809a819700a425083e30c4600f4329860d0c561fc406581418f0a135421840cb8626188c1678b95123a11ac1ba809b11f220fc0d480ca824b0c4c079883f123a04941ba809a827f168c56f4125859e0c4c41f83030af20c1c0af85eb15de0cba087c1250cda00f41898029021e03f4025811f022e046c09f814102860bfc253886509f2120c53285d50ffa194c16783450b362384135826903f20c0439a890d006620c217fc4ab068e0bfc26784f91665133e599848707ef0cf45b74347899e19b459683f70ca60d1c3fb8b3f0ffd0fde2ea862b09061ffa17fc4ef0c0218dc45781870b8a16fc0b3800d11b5043e092803d021e1284253886514ca1ff45a58313123a249c461883f0caa08e44e6410f824a043c17f84f907ee2cca17fc10f09e600a41f18125007a0bfc2558115099f0cc44f942ff8626188c24d849511f217f432a8b26821f0494336803d0052043c4358b2d12de045618980f3107e231a087c2ff044502fe33687e3049a0b74098800f017e24fc08a81b301362a5404e8529083a15141a7834d099e2d643478a6b0dee1acc21d810f167d133e20e8a950e921e4c589868f099e193c2d186f28a8b0cf42a2879287ef126c5a542ff80520f8c092866d007a0c4c17f84ab0c0203cc277883f118e0fdc16988bf02ba15e41a286530c561fdc3d387fe87ef0c4c079883f0cda0fdc0a581c9066215e43fb87ff068a1e9e1eb8ba087ef0c4c028804900ce1e9c47388f9068a17bc32984770c560ee43fb87ff144e0f5c1fb47a7876a1e9a463c601123a18dc4578927013617142df8b86907f01b40ea814a85ff0c4c311849b11f2195459382cf14f21ff20d4c0f1164d04960d480fd024a128417f86ff16650bfe01e81250352012c08b811b094203f40a082fd05fe17ac2f8883f09f2212c58b483f8cda2aac41f884b8652059c42947218dfe21c217ec72109f22c5c27c8313175e0bf404d47218cda0c4c390809b15562ebc41fca790ffd1c8655582fd80e6166c470883103f209ac0198720835306a4111428f815e0e420d4c1a9007a0a3c1a2834705fa163e19d87bc85fb0c4c17e8302851f244c01e8313024a01cc147814b01e203ac06781a90942247449382fd109613e42c7872085fb17ac2f882fd107d212e336884a8b1f00442c7484b928e0b6c10288c6851f06a401e812500e60c4c0ea81c90af20bf417b859b051d0bde48e809b037f003c003801112fd06a609284a10cda00f401481a9059e0bdc59984f9037e260217bc2cf05a20b4c01e807306260bdc0a580f116e10bde01e8073062607540e485790b360bda2bccbf50af20c0a17bc2cf05ee0a3e1c1828f04d106a625083e500e619b4189824d172a0c1c1848239053206a4599896f09f2212c0a580cf037e26041ba809b11a60ee42cd8b72909719b4183834509f2))) (q (ReplayFast.packedGroup 6 0x18843368313022a13e42e88a650baa120c07e8c0311f20c243d6802b05a61fd208ac2410c420c4c58b82cf163e2e7c51540b784821884189811f180d00b601686010bc217a40328313049a00a405b8383022a08840398416822b047c0b1830907aa08a41fb40b7805a18042f085e900ca00a4034811509f20f9430085e10626299405b807303f203f408d8aab0ffa2ebc05f88c283f317842f4830b02a502de53281f909f218042f185e90cda0c4c05b886b165a212439083bf01fa250c56b8332816f178418985e9172a18042f1857f016e07f407e83d7060e1fdc1ba83730136019c199806d01d62be20fcc4f90bc20c4c2f48b950c02178c43483311006195c5d780fd128623e4033833301d61c5208ac86f10ca0c4c5ca811505f2210a034c31300d203ac1aa418d822e046c065c0730b3623844b181f8805b088c01685ef005226cc12182f707160cbc03280730bd617c4189818d1286012c18080ca8717188c03282f700e60f94014838b0772166c20442f78c46019418985eb00520bdc435887110920cc41df8721100a234c07e8927019e0cce1dd804902a10bde03283130cda15fc19984f9016e29940fe80fd07ae1fdc17b818c8667188c421886505f30efc1c54243805a090c01485ef1366188c4378a65100613e40328073031a03f45558868848700a401685ef136600b443d862300ca090c17b8b1714ca1ff458887f685ef01b402486230bd617c41898943013624741b980fd109613e405b42438c4621bc27c8a65016e03f4401818d80ca0c4c014815303aa17ac2f8894305ed02de555848707ae2102016c02900ca093418980b700e6090c17c8417068e00b205fc59b031900b61f2896f00e60c4c1268b3309f20cf419982cf175e105405f811b0b36238401681f983f223c220bcb3309f225bc19e879106662aac16780fd082b054c4718307036602741a2854485f301941898243023e00a405b807302a600f411482f902c60f541fbc96f06af14fc2bf8566807b1eb401e83028487019405b807306260d1c014833506aa090c07984ef141611cc4d883cd0bfa115417ec017152d090e1f2831300e60cd408a84f914ca090c3fe8aab01fa23e40a880f10fe9090e1898073059e2ebc31b89430136257c078859b11a904561898073066a219458b82cf175e18dc4a1809b03aa0bf40a940b780ca0c4c01483e302c604545998357016d0456032831305f200a41f18163068e090c07984ef022a111c23941158052282c1dc8065071613e42418a6501fa04542c7438b90e21f3410e88c4848719b4189838b162e13e45328b2d0fee289c121438b86260b3c5d786371286026c03681d5066a05540a980cf01e203f454b86f1068a0e2c27c8b048717210c43888650f9a16141df821d13050be617c8383867a1e5a1abc313059e13e426780fd060e0d141fb8ba084432ccc19e822085f30194189834700520be4039833506aa0cc440182cf175e18dc4a1809b12be0754079815310d20bf607e82fc86ab0c4c08f806902c623e407883b2868f012c026809101262fd43d68382866b045c0758150865f29942c742f98cda0194189802907c6058c437887b108e13e4134c58504870f5c0fe42218f222dbc50041fd88420cba0e3c447090102c60588080831b11042054163823e2822032c065178d01be2718a3880cb0194037831900520506079860109de11cc03cc455147101be032881300de088203bcb4704b101be03283190c6e0b3c03286690e6601e440d802900ee205427c8aab01fa180c439806f019e03ac3a38be5068a071c491406f83aa2aac07e814d00de02c4406818d09960a3a03bc6370f461cc4404880f02c6064a032c24b00ca090c03b806500f2285444b87e3138a033c098814103d70cec3e841419402109422484670cda085c2c68323158e10545e2838b04b501de03280790052188c08f807701e603d407688ab08a605041d980b7068e152c4b740779226285403280cf00f200a45318269151619b40e3833b15021f1439381ea80cb01dc01481fd00ee01943d886d90c6e0b3c27c87a50f5601e43db866d00520b7409887af085a2804224865701fa250c2e682f90f520f6c4e986e30dd2053435b81b313250be627c87230f4a1eac336828f09a613343da83bf0b16234c06b80e715962cba147c44913fa27aa032c07706621e840148065030501de489833d00ed09a61ef898f02c501de490807700f219b4167847b0dae0b740988a1506762804212847b0fc613e45ac899103d7164452b407780ee24820b1c11f059e255c4b08949012f131419440778052225c032c2cf0c6e250c311811f00ee07ac4e085cd009e026c0ea814d00ca025c1d9407980f21ecc2c387cf114621d209ec41d110222c2092c2a5105501a6311811f14120be40a8806907c501e609e812500f211740b14125824a01e4121c45d04d104960148079024a07f61478182824b0494167802905f201e433686d7044501e6489807904860cf40fe8790848700a42ac812504860b741aa824a84870b3c311811f14122e5452f87ad060e0f8c009800b04860dd404d89d315f101e6092835715fa156401482dd02620cd403c86d9027e2c5a03cc623023e01e450482f902a201a6034842a86af0cf450a8029024a0d5a1ddc2cf02a2053c57580b501350d5e16782f90c6e) (q (ReplayFast.packedGroup 6 0x3f424683d50acd030646a803b081102de10c824280c30964550806080d30f7c4b080fd01d1019601e834b0cd200a403280690f4a1ebc3d884f9022a09bc5b486270c52202c14785cb050e0632034c065007a00a4334813100d20d2c4f0886509f20d245d08923016e038a034c03d0cd20194014813100d22ed406c834b008a27dc4058301045a21bc27c8349065e05d2034c34b005204c41f38309018201a4438418d89a6104a032c24b007a11ec1a58669005a04c4034806514c6187c1ef80e901fa258448184f30bf2251c2e589fb05cd03a630f82e505d208a42eb89470ca213cc2d083bc812f258448189490bfa025a032ca1500ca00f206cc34b008a207c41e88471016085c4d2822101ae039c153838f113e13f407440658696019201ec02910bd00b601e80d90059060e2718c00827f0a1c13440d9807a0c6401480d90936129c01e8669067a04fa0bac4f906962da42ea86270c52278424082a10b9504fe3c0877d0f0e1e4c3c5834b09f22b8c1a48ba11246038e4a385cb0c4e18a40e482e681b3036440b803d0f91036601e813f0f4619a401488130f0a13543ec87311012203c071835b06b2060c40684a1102a13e422489eb1402149c2928467083606f40ba8b13154a27d425d80d90c9d060e01487d901c60d641ad866910261e143988809101e16440c681bd030506362c888130f0a13543988809101e14ac21c818282bf03944d1815f08cd060e34a820b1031057e2268bc881c719a401488130f0a13543ec8809101e0354250881509f211244f58527128e119c01181bd036a0a0206ac6690052204c3c284d50fb22024406859101aa038c2918819077e23ac23283fb0bba093c17340e38ca62efc4a385cb0a4a189c31482e7086a063206ac813101a038c26a8809101e149c29584fd087220641df898508ca03540af40e381c60f04466415f8bba227c173413f807a04fc0c140e9869619b45b486270c52292a022c043008a0b9201ecbc7005200f40af87a3094e203424d88150fb203cc09886690b2213e43988809101e11740b98819134a03a41a9835b06b21fc41ae81b30a5210743df843914722b4425a88b081d313e444189231016042c2e9822b01d107261168269038a0a820afc03d01e6126c22e84ef05ee1b6410181c902be061a17bc029007a126c25380f305ee225c27c866906762e3c3e88b69176a174c2a842ff806a0f4217bc7df0b221fac3dd878904260a5614a896c807b00f45e342c98b162bfa01ec03d0327092c3d1403d827e00f401487d906b20d6c33488130e62203c0b9813103260f9c250881509f22aac17181d5103211242c68217134a08040738463118a2f120eac527130e149209fc03d00520d2c3f287e10fb61cac1a6834f0cd204c40ea83e709421f9c27c8449027e0b220eac34b0fca1f843ed872b0fbe164417f403d8cd200a401e87d9102627dc0c983e70942205450083db0dca1c2c17b41939012203c3988193102500f6014803d0ab207541f384a106461f94413884d10ca13e45b486270c52202c1a48a4b045a0cbe0e2826886471284184430b885e0f6a184c3e70ab209bc44b41d583aa2852180c217077e2694475855301ae039c26984cd0ba60ebc5408aca83ab00a442f806586762e3c0ea403d805204c401e83e70942019406080b710d5030605b826e80cb0194438403d805204c4255847b06022774060803d10d5030601e8755106e2174424832310f500065d38acf0d4a1a5406086b300020442180c72b0fb61f843f287df13ba0bfe19187ea85f30f142ab42f382ce0e9a055c0ab05e50bde27c8923128e172c31382e7045a16a2165c7bf077e084c56888eb0aa6134c26685d317c2063432842c98cae28041ed89f50dc61ba40e286b713250a0617382e90216227a137c47b0cda27845008923084a0f6c3138629137e1b8c26986f884d32da44a385cb0c4e2af421486ca84870f1c2a942218b1a0e4412a825b036e071411686950d3e018400d8ac681832afc34482c9089a0ba4060846683ab19b45da87d10e4e1f1c3e087c503f207540fec5530ba62da20fcc7d1077e1f120eac4fd09ee0efc336855311d6174c2a084d30a42194437c839105020a9c352418d845a104a0b1c5df0c92159208ac66d09f21e7c3d7834b16d2175c1738a01019715842e540b78cda13e45ac89231742251c2ea897709062c8c3f240658262019425087e70f6201a62c3834b007901963ef87a90696277401ec66d045e25dc1c28b4117c2159c1658947008610a42d383ab09fa044435886b505921aa41538aa0805300a44de402d8f2a0cf440b402980522f1a015c8c901ea0eca014c065062600a401587330cd200b405b826e805b19a43998065062600a440d802d07ca205427c8269101a00f43c280690bc217bc35c881312ca063403987330626054c464874711ce068c0654069862619a427c8269101a1ccc35c8813031a01cc18988f902a2232407a8746807b0c4c33484f904d2203401e85e10bde26cc409806901fa195a034c3130cd213e4134880d00e6054c0ea81c90af20d1417f403d80e600f407e8aab0906204c2238601136500f6189833511f205440788746805b206c18980290c46058c03483e30626188c08f802900e6054c01e822902c60f541ab8818805700a4032802d062618841a380b70482) (ReplayFast.packedGroup 6 0x1f1c02d413d875a0ea4413897b0ecd035620f855680b70004034833b0f961f043e884d3099a016a04bc33b000200b2034c0430e8a25f438d405b8b1a085c50685570aa2008c5658b6301ae1dc2016c66d0ebe1f2c4ff8215041225f422b81a9150900a602d889e800326f45e3802d000201a4014806900f228e2043cb99103101e63008455161501a60798318805301e40348001094e00b4406866900521f6440a84f90c021cc4404880f010e06cc293841d0a52132c21c8477077203541ad8359012e1a3c589871115be16a440c81058b16252a06ac4f91016208449185cb021a0a1c5894087805a00a40348815010e000204bc58507ae121c24082e31599021e3ec808706a61fc41ae8318810f19a427c87311012203c405882114ba248c2e5810d0fe217543138629050e0d74240878507ae031409e81fd02f6149203cc001005a01e2034c02d0002126c4958318807b041458a402d80d200f40008029067a0cec3bf892b005901a6000803d093600a4016c33b0f9a13e4336834b057e25d44f089df049e080c1a48ba10b960714016400180020882016c561027d000633480d503020afc3988809101e0004098806906b60d6401684f908921ae432b8a010216075426984cd0f7e2064147821d159623d42ef84630c4e23142a986ef0b162932016c0d5030200043df834100d219a415f87311012203c016824d02622064147821d11ea021c06b824a810f087440a835906b60afc398880f03aa13cc326864b012e021c175880d01fa051a04bc15f102a0afc3988809051e0874043880d036e1a5c34486e90d860f6404b8236836f08cc0f9881b0bbe187c1ef84470915051e246896107aa206c04bc57f1339021e2c588ea80d319a43988809101e00b412681311016208404384f90d722804491810d0b96090c03485610c4e0a1c406857d03aa294c40c86c715fe07bc11b40878f7e2054334882101fa202c15f87311012203c0988147101a206410e828f11ea035c19b80870fe208cc31b8097103505d61c881750a5503a61a584f901d22c620d4c4fd11bd05d613e81748213021c0888231143d03560c0834b0cd200a44ef80d513c20cec3e680e98696093c02284f9040609bc1a48a010b9607141eb813e815f07141c880af0a55035623d818115d203f4334834b049e277c02282bf000200b41268131036e0f9c19d87d10f820cc43de8637012e1f4c2bf853f04660a3c04380d7089a042454880d50bbe071407481a8851f039c57941b78cd20d2c12789df15d20cec3e881f90f821f142c582690592087c0db426f869613e41378a010b96251c2b082e684d3035c56940878d2e1a4434486b50222021c0428acf16fa189c529424f8852109c2e541b7869601141278087010a13f40db8acf16d20e4431382a90da2294a127c1110d621ad435986890dce08c411983dd0d2a25344d740018002088650a88128003060415f8669005a04c4000833b101e202439882210956205427c86b91402195c086810b1032087416d80e704860d640ea824b89a613342318acb0aa9090e27c880b0b9601a42b0893a80d313e440585cb00d2158440d4221894220340a3c8190197087416440018cd2060401681310f7e1f0439387c70696277c11480cb0942051c3e282210bca17843e881f90b160b24102820d043e00043e9859704ce15dc0288822800311ec57480fd13be0d2c15f85590a7e08d41f180010c1a11a42ef80d70c4e2952110c7c50cd21efc1a589df019608a419e877f06621ef431b87d10b0228dc3e9845909ce20ec32184890b2e16dc2ba40cb89561f341f384f91402032c13741478f7e0cf43bf83310f7a05140a382f3146d060601487bb00520cec3ec402d805a2f1a0a0c9d11041019641c8652805b00b40c08318805b0604032802d0281080e27c834b0cda2da42eb85d50c4e18a417383490902172c29482870ac207f62d484130e2210dc34741b589c629da0c0c24b067609140168065030200f4336833b14160ee43e887cd171e163427c81fc83030cf4032802d125624820afc0d71475035615f85df13be08d458940b78c86139c3e140699016280428685ca80cb00b4014866900ca203c40487310fb21e8c40980b700d20d4c1ad835901aa13dc06c415b845e161c2b4869907aa2c3a06cc4d501ca057c23386bb0d2a11340de815b0a56028c0c040d580521f64034835906b6204c26a86690e6220244078527037a057c34a4069902605cc33480290fb21cc4404880f036a13cc27c881501b2206c03480d481b308bc2c3838517c203620dac4d50ca6251c29385250baa189c31482e7037a06d4232822d166902de3348065102600a43d187d90e622024407802d026202dc1ad83591032163410181d509ee192c1054219845e28a2105c2bf042e269406b80e708c211942ef83c51595080e2c687311012203c26984cd01c50726166832881c7085c4d280d701ce118c5658552816f19a440980290fb2202409888190b1a02dc27984f9102a038c40d8069039102de2c6866910261cc4404880f0ca6251c2e9862705ce0ba405b822d0456080c085810d0d2e294c0ea42038cd2204c329862b0fe2251c17480fd177e206c312858d1012205404b81c9859620320c6c22f04ed05d6057811581121b3c15440e98c4e191c1e740e38a7e160c117838501b3))))) (q (q (q (ReplayFast.packedGroup 6 0x22d433e8642846308c42bcc7fb0c8501961a980648acf18ac562444b8b562e6a135c205043a232c13541218b1204821c2c6490bbd0a2649a844b0cbe06ac1944041845e0e1410c82eb05120102016c02d1039151622085c88a4713e424345138c7225a2286c505102113fe2c6855689bb138c0c744d98c322ec2269c49716291216224830b09fe1bbc44686e502160f6c242430b88922aac240810b0615133e2418481021a011a07bc64f0b9609fc58940ef81ee03bc3a3432f8f9613bc0b981c30c0a1f1c3e083310f7a18dc51b84b508aa059c41d84f30a4e107426d86fd0d26189c19786530f760d144eb44cd877e162c4c180d701ce0f0447544c58b2e271a25dc8190f7e084c3d144ab8e3215fc38a4489897a11da23cc6390991066e0cd82c2885b078c5f9800085ef085c12d4195832a2faa09ec4970a12114c468861b17f204f426e842d125e14cc0d083e308862e2c17b4473848207142fd857688db13945de446385a62842216c49714490e362f78476827b125c5704115827a04544dd427d843e2d42125c513168504564898223022a0b3c1bb8844822b088c08a81c30495045608a866f0497118c2f3824b176d045623185e70496217c08a833b0fa21e7407089a4822b10b4070824d153a0e341c881350276040c4a6833b022a09f4154424b84960bc2231ca5b09ce0bc21e0c4d3099a118c1e0424b8a0a092a13cc2790aa1062e27084188167062c0598186889b1164287848e8897026c49a8b7e886f141420c443583460e02218c071080d0e361c6813d13750e5e32f893116390e361c680e108620d1419e833b026a041c42f8913059e0e5a218c89706760d1409e88b50c3619c432f850f146d10864988420885f143c043442d90aa070c54a406989a601a2210c61b0ce22c7432f4415884e105220bc19517d110562128b1b10a10ef647083bc87ef182458d43dd898e22da1e7c63b0c7a221a1e0c34d0aa50ef603880bc827b0cf4489866b0c0a06a4070833b14da04c422e813d01c218dc28f86050cfa1f443bf87c709da05740c085e9146e2f4c0b38345096a04c422e813d01c2194c5b3897b08ae2a4422583c709b2150459886fa87771f441d7c58d155d0ea60f58a14871f137c4d341eb83d624f41c7833d075a0cec1d443ad877e0eae2c582c905b22d821d4c7c507321dfa1d3c00f000e1c721ccc67d122d0e5e51b8bd30efd0e3e3028645071200040d4877087170b9c1748235046623ba1c1c1830c85034627c8b06807300e45d6846e818703440618134836f18440db402d806e00b2032c62b00ca2512014c05700510dce3f9862b14fd0bf600682fc841700dc105415b8c2a056a1aac62106a90d1e3108346866b0b3c19a42198c2a0862165c6330595050601b81408503185c140435d808a254a0fec42903f90d5e2e7860c86ab0c3c5fb434f8c022b921a6c3af1595047630d811c868f001c33d4335972a2c7a199c399072d0cbe3358b68816f2f7c05b4067800e019a10cc58304310c8e3078a0086130b3c57543018be2216a17bc61b0e710b9601b89b4819b0b4c0664047808e27d205fc071017d0b363008bee8597180446042c583c22eca161c03710410aa601b880a830713a40c142a78c3a17b2150c61d1159060631386290baa0602137c62312f1092e270883a848700540068906846318d43c7415d89da0422017c403005e102a090c05d04b10336090815d019908262cd88e116ee026a101c3c508c907ce2c0886e83ab0eac1d78562839318fc2a741c58c4226620dbc27714f619420d4c645071211740164181951e26a20bacaef0659057e2c687d0828f190c31b87bc81d318d451b408789ce215a016c02d010e03a41a2802d1026000440b876501c227fc26a878505b60af416087f10c6e0722074c02d010e03a209fc46d0a5604ec0548a9907e210ec03186a10ded03a6016881300021d940748816821318dc32140e981c21cc4404866913fe0b6c47a85d70bba0b0c1628947124625ec27e852108f204d400f895081c72d1c09c405180a2099205bc637016d02be2738bd8812f1dfc10e8796810b059c51e4069878a11b202cc6890d3a018a016c02d176d014e3b78874805b00b419d8001027a01a402987cb067619ac042834b13be2ba41278059038611e40708391129a23d413e801d03de23ba042c4cd09a60cec02d87d10cd6070c54a80e112fa11e4042828f05b60834057834f150a25ec04b854d168e192c2ef40af8cd6038416d820d051e070c54a897d08f2253404b85d516f62a1204bc73f12f6018c2a6869d0bbe189c37c40858bba0b0c162873f12f60f1c344869d0d62018c0428a87168d016e19d805980021d7a029c02d06760004335813d00d206a402982dd0696277c57480af00b6070c3b8815f01d2016202dc1a9158205d202cc2bf15821ddc147810880a70cec3e5866b03520cec000875f0fa2070c23c897d13fe115c00e820d150900b6000866b027a016c01680590696277c127822b045a0cec3e5813d00d2134c26680530b1a038a029c77717ce070c23c805314850166034866b0ec21f943f081c308f2038402c80530fd6085c09f82da805b19ac0d48ac1067601a4016834b13be02bc1168695027a1d7c3e580d3179227fa016c33b0059016e16e805b012d04fe414874314d613f44a3405b8676) (ReplayFast.packedGroup 6 0x3c00c8091009e012c3ac84050e96123422b85190bc212f4290407983d2004407d83a7000e003c00c8091009e012c03c874b091a13cc29381b303761c5c22b861b10fd115e0278011000e012c00788ab09221cd422384568c070b2c38b455b81be2bca202c1ed0c162f3c08382bf05d60a1439b803f09f2148c1ad88a70a4a120c0e085d5089e2b7c2b081fd008e0fa4082875280f3022c0498091080a230c03c8418880b004407d83a703d203844cb41e98022001c007801901f60e9c0f6860b03d21d2c2ad8405019e132c20c88d701c21cd22adc4050126024404580e10c02230a0f4c04f009607a42f085e7092107a62658011000e003c2908735022a1ccc0f48bf90bd60a9a290c04f0096123427981ed0126024404588ab162a187c30d83b903021d644a485010e5e14844a386530b960b9c2e9855b0b7f153c3a945218bd617c40498011068a26da202c1ed0c160044003800f020e065c09b8135014a148424188830bba1144175828511ea00740f7894e83d30244027804b0bde17d44e086750c8505362c6875281f70044003800f0092012c2df8405029a054c07d80f1062a07a2078c1ed002203c43a944058022003c00385bf0e6a00640278049009606cc30185270a5613cc219848d0e9627ac1dc84050e7a0efc3a946038022003c00385bf0e6a006426a871703ae07a22dfc011000e003c2df85f98b661c5a2dfc0490022001c025800f01e605340eb897f0e8d16ce1a0870683db07b40088007001e099a1c8c4e708310a9e33f864284f308743a94267866e1c1a0f6c72d01260244045872f0b66099c025804d054e00440078007059e0c341b0874701260244045804f0bf20e9c08a88c31156114c24b849503da146404080af11c9099e025804d0022003c00382cf061a0d843a388e50116024c0488011001e001c167804b009a0c341b087470bf20e9c08a88c317be16dc15387590e9619ac1a2826700322dd40e185bf0e521d4c2e983911672298c2bf827884cf022c04980910022003c00382cf0096013418683610e8e17e41d3811504ce230a2fcc04b009a0a9c3ac8011001e001c167830d06c21d1c3028049000217e4252833d0e2e076448d45b38e5a024404580930e5e16cc1b082ec8bf30044003800f03d61cd20aec68102b917b63418aa88b671cb42f585e10122022c049872f059e0bb433f864309821062176c011000e003c0f4c1bf0e8d06060f488770302298c40d86810bda1edc2fc85b30c0221ac1768a1d109117e60f4887709da226a176c2ed059221ea2f6c18114c6206c18a81e910ee07943ab83a5073e23741b28602856b0c542e2839f056a23b204cc31101310f7631d865d0cbe17b414b8327064a0b5c1ee45ed80260b541ee83288a1b137c282850d0b5e16e4448853687e30adc1d0418183020fc44354363912619820c0c779022a206c070836310f61f4c10e88f50fda0c3c5e887b682ef117c2ef8627030222340bb8a4086c71de41f8886b01c20d8c3db887b05da2f421f8c60103d221dc274867d0b650d8e5c88363100a07a443b83f103be192a1f8c3f112710d8e1f8864d10d617b43bc811506c6206a2f6c779022a18fa1f8c1e90bd90d8e0f488770eae0adc2fc83a507e21a343cc83630c71198e1b082cf064d191e0b38aec834f061c1cd81a711b9182613e86d48bc7128433145b38bc6190a2d2c67511e507a6531881b0cfe07a4301441b8836076c50188ed0c11106e1cf85b3074907a6531881b0eae07a42d286470cda23b420d466d8576076c1d283a10caf0d8418b464794c6206c2d281e90f6e21ec3ab81d70c8e0c443f689a5019e0bcc4ae46478b8a0e7c2d9c2bb11d916963cc85b30b4a298c40d875712b20d94159887b03d21edc1cf86af17e606843bc890101b626943f645b38f3221ec0f487b7042e298c40d87570b4a2e142e287ed0ef20afc49445a590f607a43db82170b661de42d2860110d613544ff45b390f607a43db821714c6206c18887ed11ea0394326886a8b4b07a4531881b026218dc321895d0986089c18b42898c7617a42f0828883d3226c3ab8a631036191c15b85a5100a195c4248b7903d20e843b485b311d9195e301875714c6206c323887b0b160adc32a87790c9a21ac0708bda8cab0c542e2464d97be18dc30087990c860d042ebc4e3146d07a6531881b062a147c1ca864d03d2180c323841b8bae17a420d81088c9b1d5c531881b1406226a325c3390f31191e531863f8cfe206a2d9c441011e166c2d9463986722012301c8050b4b0cdc3e94149880e052420145018c5622ca0f4c08f012a07a220dc4e712b9065e0818135082e065c44143f183be23f21e5c4d50c16037409d8135119a29c44d485270c060fc40548103003e106c1e586dd0d4e1a8c343850106b21692306c61b0cb91826159839c8c0713544cf45fd874a0e7c1b588dc8bf30e741cf82b30d1917b634088768bc718d44ae41eb822a07aa2ebcbd312b9174621c852484cf180433e80b682a301cc2cc8266805701cc24d83130c46047c5ae88f9005605422e7c03708b2122c4b5850f00011736263899a806b00d41e940f181d603c406789a50e190c0601b82c10c56177a0e2c5970602071208cc45b023212422e2c3a5073a078447645a7879a2e322c7c419002e003400a83b1076a11ba2c1c60109d2)) (q (ReplayFast.packedGroup 6 0x1960008064898b00042e242fd80020bf21dec0010779043e000810e84130004104435580020d52148c001052112c60008bf2863b000418e411d80020472176c00105d90cce00083328957000446e449180021aba130c00104c112260008a0284670004119447d80022382239c00110690ec600083b0876f00041db4457800223c21dac0010769112e00089e6886f00044ed4431800224d220cc001121d105e0008958880b000434643ff800224221fec00112210f9600088ec8137000404d43e3851a09221efc60109d2134a139c7d904e61e021e8c4fd1506149a1d6c4990915036e06d8afa874f166c22084308733022c03180a9007d0e4659d8490830316bc1b78660803b00740c0438d889606021c0c4c5030105460a88180838b07140c0436389b206021afc473030106de0db818086ab22640c0407f8ab201fa1a3c55910f10cae4f78180863b22240c0411d823a060217cc34703010bb61aa8180850b218c0c0427992820602133cb55030109863758180848f288c0c042418656060211fcb53030108ee5a4818084671a140c0420b95ba06020f6cac9030107a653781808383273c0c041bf92ce06020cbc9c7030106564e581808317240c0c04171848e06020aec23f030105362b78180827308ec0c0412587be060207dc5ad030103c62b58180818f152c0c040a984820602049c6190301024630f81808117165c0c040798b320602031c6210301013e2ca8180809b15ec0c0404b8aea0602024c573030100fe2bb8180803f15c40c040198b560602008c56d0301003e2ac83e4800f15641f14001800e003c0088001124a1c5a000c0010022001c007801f003219a4389803f03021ca45af87528083038410e88f4807f013c02686190b5615ec2f2839114b5007e0c5801f007e000433381ed05ba024c0488011000e003c0208747070219ac389843706c501060008667003e1ca401f808b0022001c007841901021d4c31a81891232173439a85ed043a0b2439e401f8e5200fc00f80010cce0044003800f17be1cd407c8753043a0b241cc873c807f000433380930122022c0088007001e07640ef83a70e8e045433582cd1185007e03180910116001c007808102e1007630c85ab0a2500060df8011000e003c2fc8733003a000404980910116007c461860102b9007e000818b007e11740078007003e03e439981df122a1cf41d68752807f1ccc3408000803f000439981df0116001c2768ad8803b0044003800f04ce1fd2000c011001e001c2d982ed000e003c008871700021cd400e807900321cdc3a0803f003e1d2c250873d00820c54392891f0ea5010600e81ed03ae0134024804b0296033c47a8205008203c400e401f83da1ca400f80cf04f223d200fc72903da0004003800f00221c5c00e81d707121cd4098801900921cdc3a0803f0096052c18a8725029a0cdc10788f501ce035c3a98ad105f20f0400f8aab0a4e049408686bf113e0a7c12a401f83da1cdc3a0803f09f213d434986310415000600081ed0c1601e400e849b0e960044003800f003217e40f680930122022c07981d705961d6400f872f00c70bcc20c4001803a07b430580010022003c00387470c02296c0088007001e13bc472401f89f2140200ec011074e01e4003800f003a1cd425981ed01c223d408a87330022001c0078707040a083c00f401d803a1d2c03c849903da001c39484190ea60f4410e8a1912d9016602e8a1a80830adc130401f8e4a0134024859b056e099200ec1ed0c1600441d38079000e003c00c847b020e12c425680fb0e2600740678bb9026a1c5c0e182cb0e6500760088007001e07b43058019074e01e423d84b101f61c4c2568107003a016409c401d802207b41d38bcf0022001c007801903da182c1d3810700f211ec25884ad003e120c27980c701f61c4c1a2801d0eae18642d58664803b0044003800f003207b430583a7020e01e423d84b1095a007c24184fb09e6031c07d87130e6e1d040318753008214fc00e89b50e4a14fc1a283e70e820a1444281c1015214ac265859b164a013c0248407032a17841c641958cbe16f433240638ab20044003800f0955007e0f6860b0022001c007801900f2031c07d871307ce041c23d84470bba11444d082eb068a007c27984fb08fa018c0e08139015214ac0ca81810956132c2ec84470c26168433285e108ee0ee42df4195832e01e2031c28503da1cdc3a0803f0d461a6c0ca81350272006c44f8062832b0044003800f0e2601660e181bb0c061cca00fc1ed0c1617744d0810705d60a1422885d9088e0044003800f003201e406380fb0e260f9c23d848703d21574117823301c601644a7801d026e00840118194803b007400f81958aa61d4a02cc737007e105c0ca801b00b1038e0e080e283d30d1403c8757032f16ac30c8091009a199459c83fd0a2e0ffc2f2848881f70f9c0f6810709f20344291848306b20d6c2ee85d505d62b7c2b085a10eae011c59c8bd50b321c92063c1ed020e01342f985eb0c4a18cc3ac8adf09f2148c2d0848307fa17740c0856105d501e603c80cf03d207b4305801101f60e9c003800f00321d0401f80f9057e23d4202864508ae1d2c0838197179e0bac09b8135050a07bc052801d03860d7c4a7831d08a2031a22bc61b08ad10160f481ed0c16004407d83a7000e) (q (ReplayFast.packedGroup 6 0xfde213842507e60fdc42844ed958227fc197876d09d70f7c0f28442838f00742658ac10846071a1e5c1bb07950c2e30b830a871718541c544cf8c2e133a266c0ed099913a6076891e80b3162402c436986220da2270c60f0a450ef604683bc8233128408c44df8c22159a26cc6110a0100061878000830319e40c0442d811e10b2259c18317d900b633f802c895b147c25944a98a3e12b2252c51f09e1111628f84448947147c28c449f8a3e145a24ec51f0a35014e29c8052892f14dc02944758a6a014a223c53300a5110e29d805283c7078c02941e783ce014a0e6c1cd00a507460e8805283a7074c029443f8a06014a21ec4e100a5108e26f8052882b14c402941e583ca014a202c52d00a50ffe24b805287f3127c02943f3893a014a1efc4a900a50efe2978052871f110c029437b887e014a197c43d00a50cae285805285fb141c02942ed8a0a014a15ac50900a50a9e275805283b3076402941dd83ba014a142c4ed00a5093e2528052848319f4029423f8ce6014a0efc1df00a508ee34080528353128c029401d81da20f4037801d101e013c11d401d8352014c333866b10c200740e3423b80de03b441e81a900a6199c1058037047603ec20281c709be2b5420a423b887a172420b81d3038e137c28385ec841703b441e806f109a18041058667035200e602984e9094600e4321420b909a082c407860106621fe401680b70f1a082c19e880e805b19c433e802c8417180401b81ed054e138c0e341ed884e10a431286330c9e21820e3c017002a003438141a98cde203c334823310c103be0e3880f035203b441e80ef038e01bc01681ed047e19c4195843083db08fc1bd847c838f0adc077805301da20f4037823301ea21820e1c67f036f0adc26c41a986621fe208ec377047d03be03780ed107a109c2128037023a06a4407866b01de2a043f086250baa18ac03184810ff221441678125093a0a14105896b05f906a608e80ed107a109c01b81a90eda070c3f081b7093a128c4288a211099070e076883d00de07120dbc68100de03b441e8079036e10f415b838f117506de0ef878d06821f1a0d4c68100de03b441e807900e60c540f282ed0fc222f415a80fd128a1fe201cc5f50c6a00e209ec091024a00fa08ec0ed107a160c42688610ce601bc0498079023a203c08a876d095201cc57384fb001a0f4a08ec0ed107a2184037823281db03b402981c70f560f9c037808b0352218400c86771116070c20c880f023a0f840cb804b0be6057411d809a823b19dc08e813d036e1db20e1c677003209045f18660835300dc0768053084e109421188590b160fe41f983b9077e21341ff83df0eda21443e38481090e08742ee813305b503b60e387ab0a3e03b4322802d056e03d6334824f152a19fc1a281b3074103b6076858b10b103b607683b9084a108c1f940ed90c2070c54a84270846149403781c70f56022c43081ed109a0f9c212803702f61e34165880f03521db4076885107c212040cb84470bca03d20e1c06f0cde203c11f8367038507b6212842310b2162c50b41c7884a108c2c8832f0eda0fcc0e3884d077e21620e3c037077207b40e3805283db00dc1ff886100de109c21280ed10a21204223860101ea19bc407823f05960d9c0f6878c81eb109c2118525152a132c0bd847701e61e32076c4530936180458a847509c603b407a80170e050ffe2138425084600dc0e380530cd22a042928a950baa05ec240878d169a21420e3c601084e109425283df09d221440e3846e865f164402e83f883db0ce43fc41c38ff20cdc3e3406f80de14fc42c41b7822a2132037c8590afe00dc03741a9838619bc54a40ef8cd60d2c127406f884a10a42b1405b86a606da016c05b005a01bc077805b005a1efc19b83410fe21e1451c896d0352191a077c05b005a206430080cf065e190c3df821d068228b459085b711ea1e143ec81ed01dd0cbe556805b844626ec19d80530cde016c08a832e80b700dc02d40b381660ffc0c3451380c6233a130cb810476105c130450d95de198a176c07305d90716054830f056e273422581c487470c540eb83a289fb024c00c865c86d30da4236c1cf082d0466092811885ff006432d42c18932062a029c053176e300440b84e30c6a180415342af861e18dc5c28361044e0e7c1578490807318040c18038837304ec09b81b911dd0af613b8945046e03fc546402b8056001c5ae41a988da0f3417f4053978e219c28980e100a61ecc0d487e9134a21d20d4c0530a261ecc43380e1149e14343ca82db057a0b044008c0106c22f4a029c51310ce06a415b80530fd213f41878795170a0ce440041ad825206860d681a10741152e1f2832880a7038402988f485170a2c248451383521dd4289854b0f650da6290839d06d212c22a5c2b713da14343ca452186220e7c1d282bb0895144e12689d910ea219c527874d105e215455185570aa228346008023078a150406b84b5111914361a087ce835306a433f88168353219c01b81a91535054618980a902a1019e033811b0135098e131815d013502e61cf828d034202e404d43c3845e0afc01b82eb13ee06644b9820104fe029c1e14001800217f227ec00114690ad600082b489f7000428641a78002069a20dc00108350a26000828889b3000432a442d800210b2269c0010b4d) (ReplayFast.packedGroup 6 0x28404480ad0b16015c23f85df0a9207d413d87d080af01ec5a38b1b13920fd420f8056815b01ec2c983db163612044e480570bb2107c2aa40898e22141438586e503fa10e4594407b8a76149a011c0030c1613e43348b5901be0d641ad834b0046149c29280ad00c21462011c00306960d6c1ac80270c1613e45ac807d0c9206d42ce85df0892167c051857d0b4201dc0fb840f05d6042c23d87e3004609ec0bf84110a0a01ec34b407d8156140436682ac8047008c2c587d080c305e447a40238fa215541e4802311e9009e06f80a300060d641ad834b09f219a43058b59004e1644030850b0a02022402384cf0dbe1bd4387807c80c3009c3058669000613e40558b4701c62b7c2ea848305c60182071c0270cd213e45a380ab0c16000c051857d0b4201dc030c06104a501de11482e31606012a030c20f02bd00a620e852509ae1462013c02709f2182c3348b5908f61f8c06f80a300060d640148077168e0b8c1158aab0906121c2ea845115be0184371870907b616a406285d11746103c20880250d2d018610a868880af149429481bd09b500a627c81b516b211ec3f1835906b60d2c28585010d9a015c03084830902042c17180291542096434483ef03e2149429485df0a32135c28d406189f611445e4405786b60d6428086cd0d36142c1a584f9008e133c270845105c60184014c251055608441038688804f182c27c80030cd206d45ac80df01460d641ad834b0052142c28080890dbe1bd4387802705d6095c12a810b00ae011c267807d963627242ea8adf0b52103c071843b02c5015e27c8b5901121c3c23d87e300ae1a2403e84810baa176456f81f70b3e16a203ec4f916b211ec3f1847f07de1494294851916b6135c28d850915b603da013c00306b20d6c27c860b0cd22d6401480890e1e11ec3f180df01460b8c5558483090e1754228844f15be011c2d4840f004d00a627c8669015620aa013c00306b20d6c1a584f90cd200a412d80ab0a16140428b86df0d9a0aac071807d02f2009c1f481638a4a05ec29440e38a32136c29340df80060d6c27c866908f6182c08387e3036a120c07182eb08a2058c06f851682c713e4083860b090e0f5400181b505d608a405186690906175456f85a100960d641ad8b5901c6022436285d9046e07bc2be855101161ed2051c00309f219a430580a3020e06d4241848705d617542b08ade8147000c27c86690c16028c117858702c604040dac5dd05be120a080c10105d5058e27c85d9036a1202080c10102c5028e051844900060d4c1a584f90cd2182c555832305be0b8c0da81630afe1ae406888190f6a0c660e18776836b174c2af8ade81a31e843b187f10f060adc33f89ec8147000c1a9834b068a028c3d087630fe20adc33f83a316ae1e0a051c0a30f5e1e8c300867f036a0422051c0a30c021dc40e18812814701140e187710cfe017e26e8108808b00b44098bdf0631000e33480d109f211ec30580450fc6220c49185cb128e043408585d50c52189c2d082e7090208a414383d50ac2012c0fe857d0a4a028c2808089099e146c34d86c5083e0fec014805f000608da051c4f90cd2182c4918629008a11ec3f185cb0c4e220c086894705ce0a1c2ea84810ac207f429282290b420f54025857d0a722d1c1fd841f0825028605080a30a5114ee05685248a7313e433489230b961754313848107b61b9438585a880ef13e43348077015719a427c80aa83cf0c3c15b81e704760e720f3c23b03cd144e18780a90a25037e10a80df11e902be01680ae85470a8c109898a81670cbc0ec83df088502be05987b9015e221a059c7d501660cdc40340b392b621f408485e90b1a221c05980cf155d02be4ad853917be26ec0848167103a17a447b81c3083602cc1ca83ad015d14e640383370fa914de0e0809a8973070424441178bc6047c21688e281d7057448540cd822e03ac41f80cd01350e0e300838282af114c1a740058c560b1c002889d15861aec25c833902ad14d62c283d70ac507760ee809a8a670f9419345318b721982297c09d0715079e22581e700010a7e0e981e701350176197840a80b308bc02e80590242081c108829f054a13b2296c1df074110f60ef843d092d0e5e30d839684cb01c413240b38c7a059c059452388461f0a278c32f05ff08ec0f381d309e106e604982fe8177024422980ba803b00740dc43c3803a0f0a1e5c01d079505de00e8176890b007424240f7803a03da290c01d14d10f0600e83c08a3f0074446438b803a0e2a014c01d0051146e00e8b12869b00741a64281803a0a0228cc01d0d7d036600e80d88a2f007444f450b803a2a92284c01d0df1141e00e86f28a0b00743474503803a1aa2044c01d0111140600e86a289f7007434a44ed803a23ba1aec01d06b910a600e8884884f038416d43f785e228e21b4c3690a410eb601880f902da00521bdc75f022a1efa105c2b7073907b61bd81e700a500f6229803c838f0e3c20c40bb824a0eb2037c4750176111a00ec06f003903b62bf8a3c803b0074076883c803b0074407833b0f8d03d622e81ea81df0ad432d401d8cfe03bc3d5820b003a00dc2138429046621840e387c7041e13b41fb84d501ea1e3420b81ed0b960cdc32183450ff217a435643f7809e0cbc1fb8447088606940f384f18136105c212c0fb0b91)))) (q (q (ReplayFast.packedGroup 6 0x3cc09b814f02aa00c409784ef01e6036c23881850f8a0f340584137894e1f1427780da826700c43dd89ed0fa2045e4d2879c820b00c44d287ba80cb075c01887bb062a01cc0a984a10f9a000c3ea867516020ff201ec601007a00b40a3403d8c02036c3af87d107ce0ce43bf80650cce0b3401887bb058e0d4c33489a10f9a0ffc01e406581b61d7c01887bb0c160ce43bf82c70c02162c1f387c10e4e0cc43df82cb0faa0d4c13b894509be13644d082870f9a114c03283ff000a033c099847707720fec0828a50800b09dc143894501fe0b1c2ad860b06a2269447a81ef000a168c15e40db81b61f341f380310f7618040b187d50006093c08b40db87ce036a07bc1e1057602f206dc49b02ad008630d80f68037006c01082568143182c2c388a4806306d4050803106221d7c070830f07761e7206ac035081902b611d839f03a60e72018c031015a02841b087bd0896076c19c877e815b0284018836b015a19fc05040ad882e0e92018c1b508ba0284018814301aa17ac05640d5814206d40de877f015a178431186430f9a1ae411d40ad81420a443ea82d3036a118c18283070f9a03f405680b8806307442fb85eb060a0c1c577813703a217dc2f5830501420c1c06d839b036a11740a182290062057c3ce4031873603540d384ab01f200c4539415f853a057c0b7c24d02f5036e0da80a101fa06cc06d8293026e075c5fd875e826f1dfc0b7813681b712c4244829f0ebe036c3bf40b981720e720e8c0a1037a1dfc0e8839d073e07a409b41d383a6105a0f4c2270516198a0e8c1b50efe028411d86b90f9a188c19c87bd0a1a233a0dec1bd0f7a02844168a36837b028414887d5063606d422e81bd0ebe03840e8830301fa04d40d98a3f07360e7c0f3833311d10746050802d073a0e7c1468488837b02840eb802d073d06d63e581a98c0200b4074817f8bae190a0bdcb8f04a905e633c8181053e125a050c7bf06621ef40bc817b0f7e0cc43de845d067a0ea43bf87d5059e02820bdc7bf06621ef408a8178816f00b405b40a1814228da0bcc7cb0c020cf401680b70efd058e2eb8a5a829713cc27c8183035209041978446810b01e404241438296279203dc4f70c52050c5eb807b07a214620a5c17302720ce43de82cf06c213042524139884628da09bc3390f7900f6153803c822f28dc085c4e308aa0d3a080c183069d03de1ff88aa81c70bf424b405d8b36017206fc23f0c8503361768423092d01b61b18019009e0f84026405d80e60f7c02e403b874e00ec104402b81be0334311811f01aa0c4c01b80e30fe20b3c23582a1175e1eb41ba8345103a02a404d802b00da10b440981170296054c003880d019e0fe4334835713562062071c0cd01aa24ca066c913067a188c189811f0f5a02a4015846b06ea2ebc04d806d054200dc216814b019a1e4407a879a819b0c4c311811f11f2033452c40df81aa225c40a40678626019a066c2d3062609bc22d823d0199035633f8368818b19a452e40ad8dfe08ea055c4bd093d029625a851e8147078c0e8809a81430ddc5e940898cb6197c21b8431053610d2042c0c7027204f203ec601075101de24b8475065e12ba030c1a9065e110a022c00300521d6c08389450f062ba4161878506b60d640228791047618dc25986010c85015e11d83f0808b0afc083860b089225ec07089d511ea04dc09a8025167a0fac0528428805300a43be8131004e0e240e180d1066e1dfa014c0770052117402281310006015c03083a90f09018601682c3021a093415f878703ca1e5c412877f051e0cdc1408783013a0f9403083a080ef01141268003068a0d2c1a987850f06079411d83a1171e015c030c29d02121e5c2f085bb0b86163410c81e880af000c211878e8053000c0148790808b0afc30580450b0e08bc4bb81010a7e1e5a022c24d057e1c7c3c380030c161e5c412858d00521e44224828f008a018402b80d5040501861158543070a0b9a02bc60b05921212022c62715b500a63cb89a5019e009c12781830c0208ec4d88642804f088c3c2402382d60c92001c0a300060d4c1a5834509f219a406f8027008a008c3d187a1171e23d403080cf0efa075c1798a76804719a427c800306960d4c051802306b200a43f8860b16b200b440c8b9911ea01843c28bdf1026039c06b83c100ad00a633484f900060d141a583530146037c0138045062a070c014405780f6112423289fd099d011e0c38031031101163b287630eba19fc15b83a10366011c293806109961d6c25c81088047009c06f80a300060d4c1a583450afa008c10280450f421d8c3f883150cfe0adc447897104c5011600180df004e0d2c011860b09f211ec3f1857d0146015c5c7804500ee20642c58a0f04d501de001834b0046037c013805703862e3a022c60b16b20c5440c858b043e0834185804480af1d943ae8047940e0c62014c7a10fe219fc1054023804e037c051800306b20d6c1a9834b068a13e4334847b0c161f8c5ac802315be174c2ea86290c4e120401480ab014201ec02b83db0dc6142420f84d70aaa011a02bc0a1018a162c023c0d10fa209ec1368325010a1e5a014c0470a360fb401440238c1613e400181b50afa009c051835906b60d2c2d0864900ee0bac01184f916b211ec3f1866900fa16a438587090e221b9438086df0a0a) (q (ReplayFast.packedGroup 6 0x1a612080050eee28cc10e83830ee201a419782c90ed501a60028777043a28b412081631466190c1c187710bd205a43bd81430eca00143bb821d031e01a404582b703ce070417f83a1092e06c416484c701360e1c3b5817d02ea0992034c24102c628cc1c1877102d21dec0a18765000a1ddc10e818f05921dac02782ff092e0bf41a08337082e1d6c3b180690cae0e920b4c63304821ddc002818f05da2d7c0dc41638846063a0acc15302b1057e10e800482b318741c68763003218cc2d283310ec9055e11f82b5037101f6027824680bf16c403e83a9005a017a0aac33b0009050e51981430751054e5af800481470cbc051402386ca008a0a7c0930cf209820a3c32f09d504fe00b800d002a0eca09cc0c7076d04ce3b9811510c9045e142878e82270cbc11f84468147028c02941058c220d6c2858517166d03a63ec88150006207206dc3370009034e19c8b56819319fc15740b78c660e5a058c4f71611016e0e681dc80af015c002802d17be246431a833714cd015e409800510d20874516800500b61f9402b882d0f85016e00282dd0cfe21a410e833711ea1ff4067841b016e016c098831703821f0c24482f280b7033c3b881d705e61f0a02bc3370ff900c631b8802803b18ac02d4005800a1f1400e805700621f2a034c23b0a59015e02b80050f8a00f43e840578ebe001400e80db0f7e02c43e587c50fa207e41d5403d81c22f72018c4ef007900760d487cb0efe039400287c517ba1f42002c0050f9a00c43dd801d0f9601a400180c9000a1f3401887bb00d2000c06d87bf047600743e5832f00ae13ac3af405780621eec15f80db0f7e2f3c0838427028e0d1402b8b8e8193132c1428b650efd01a651b806901b61efc3ea842305da0cbc0bc406981b61efc3ea8675003a1f2c45a80050f9a00c43dd82bf00d217842f387d10d721dfc3a7875f019228dc1258233082e28b416c813281931904034c0db0f7e1f5433a801d116a190c4d68068818713d4185406981b61efc3bf84a50672130c25e87bd06ce05a432f401d800a1f3406d87bf00621eec300801d00061f5433a863302fd00763008138800b007424c87cb09421d7c1f9847b01b61efc01887bb0f821c9c002877f06721ef402887d50c3619d41b383dc80a306ec26a80e1057e19a41e589a50ab604fa002c0db0f7e19fc0b9801d09321f2c250875f07e6036c01887bb0f821c9c3e8805100d2044c3ea80050f7a021c51b406981c200c43dd82bf01b61efc30587c10e4e109c10f820d00d229c406180d3135209f436a834306a21bb400287d50c3622d4064400586a60012064c2bf0cbe0d1420c82a905d20c8404e828309d9030e01887bb0c160afc213820d043e038406d87bf0f821c9c2658b610a9a117c2ef86250c86178403286270c5a1f5446c87bc80cb147c2838a410d7a0c7c061819102b101463e88173135a036c01887bb0f821c9c51b86350a1e131c32187d50bd200141a2835306521ef200ec0e903521f2c0a980650efe03243af87d1022e14fc2bf80310f76182c2a882050a9e0f1c1e281050f3a037406d87bf0f821c9c15f820d003a2984233814f09a205dc3ea401d80621eec06e83e701b61f043938af7045208d4465801d0b36014208bc1050f3a054c0d480650efe032406d87bf00620244092807906721ef431b89c303160e44454800905ae152c03888d4820b06a43e580650efe03243af87d101ba0412064c7d100ca1dfc0d487cb01b61efc01887bb067203943de81c3022d01960a980db0f7e00c43dd80e9146e139c32185e900ca0d140ab8bd30ebe1ef40eb835307421f542dd860c80cb019407e815480cb28dc0a980db0f7e139c0d487d101d2190c2f080c90ebe02cc22c80310f760afc032818b12ee1e72064c45902e61f2c06d87bf00621eec3e0872702620384082879d056e0324226848f0faa001421f40c981b61efc01888a9035a00240648aec82af00c43dd815301b61efc3e881a90f9603844d2879d068a055c14281df08ea0e8419584aa82af06a43e580e100621eec15f80db0fa205cc3e0872702ae1f541a9835b06861b5436986ab05b629c40ac8a4104f9055e1a280310f76054c06d87bf0fa206a43e580e1134a1e74074860b0c36044c32f860d0a2a168425583a10366122409a826705c628a2002c0e1057e182c33482e90ab60b6c0348a7101fe083413e851f0daa189c1a18653000a19420aac03105861eea0a9c0db14f9044e06d81130f7d053e1f982b5072e07b420c414781b61efc0d981df026a03743bf4139847600e209bc4c70356127a089c57f0465037e33f818309e2018206dc38902720dec08a845d01b61ef431b80310f761f0439387d107521f5433882bf026e1f140fc858b067a0a3c134877f01be13a4266879d041a1a2434e811307aa153c2c0853d070104de09c845d022a0ea43ea867107120dec06d87bd0c6e04dc01887bb057e04e43e8828f067a1dfc22e811507521f5433880db0f7a18dc3e08a3709ce10bc0b386430f9a17a41448349125a0cb404e835d15de065209cc7cb005a036c3de8bdf048904de09c8a5b026e078c144414384820e0a09bc13714b5037e06f81d9026f178451b82ed019a04be2dc865a81bf0a1406f40db8636244a058c0b1062a1e7409b80f309de11c41dc87d113f213fa058cb4d03ae) (ReplayFast.packedGroup 6 0xb2401440ad843a029e5098089884e00a2037c065001e09040bc81c70a6101b63198a3d0b1615fc0a7824280cb00142118341022d01563d181150f5d003e0078005043a0154516800f801e18cc1208a3d05da108c23a806f0111015600286330482024c0dc815705da28e451e8017001a00541db83b3032e01b41c0857d00a9003e00782ed07ed01561518a76801f18cc120800f077e02b4097400f8c66015421082410cbe19840078065019a0bc2032c63300aa090432f85e1082a296a007c5af0b4217bc31982410372003c1a380a71032205424b853f0afe28e42da8479033e14d404d880d016a072202ac633048202cc04780d1014e125c0d981e300b601541c1881280ab009c0b48633048206e440c857f0a7e181c404809d068a117406e899506ee028c09a813b020e019440a85a107e6159440682e100aa0e2a068c0b3011e090400282f1019a016c19f8026816718cc120843101660e0c57e40b38c6609040dc80b3022a01a41ef862f01a2108c2c08a3c81a30904059811500d2125c0ec8222816718cc12080a7092e02260568088814f108c51c4065848218cc03280a71086034405940a788ba0cbc120863300ca029c0688179022620541ef813281a30bb4120863300ca214a059c2410c6601940f981b8814f108c429407b81f617c42fd815d0116012201cc2410c0200e2033c341015e11740f58731005a087401b8131014e19a4065880d00ce176c2ec80b30f46163414782db01ae0f0403d846501830f141a640b38a7e013c2e9853d015e011440a80e909f2018c05480490b422c32033c0af08ba07ac01680a70196203410e80b30f46019c16e80e9145a01162508091024a01142e7800c81670874482406788ba07ac3ec80270f4600842cd831300e611ec059800f00c602a4075831d0d16019c2158b9e816701cc189859b08ba04c4059857f06aa03040a840b38892009c22e81eb06021bfc068855301fa18dc1dc8309124e050a053c02708ba07ac14280b301962032029c4430a3a014a04fc0f3004d00a619d8028812f1284022c091008900a61a08057004f009c33f80290f22180411840858b36151203cc4530581011603c8073010a046422b402981aa04840148781008a1e14289877d0cfe0da43ad80e1075e1e5a022c12100521e0406a80f5023a1e6a014c0d508ba1e5c07f879b03d6011409080970b1a182c18d87870e3e0afc4d2828f042e038406b802906b20d6c05382e5020a08ac44e86c90daa0d0c56882a504e20bdc04f827a814f085c17181110402095435a80a70a0500a615482c3045608b444e86910daa1c2c35a834302222b4401485a90cb2174c45040ff808a1e4c06a80970f2e163409086370f0e1c7c33884fd02ae0d142188367013a1e1433782bf134a0a3c10b82a90586035c1e08acf0a2d011606a8797012e048431b8787008a1e6c33884fd03720d1421884f3013a2aac08682bf051e0a02061c0c30a3d025e0aa877d02421e140e1877d0f0a048404b82bf06361e1c38f875b01c20b6c33f82b707421e5c0d9821d026a0d0c07f8608812f0afc090834507ca0b0c07e8159012e0b6a0acc0cf01c20b143ad40d581aa009a0a1c3a7013503563cb867f0242050c0db80c90eb603540af842682871e5c4128a2c8243036c3c141038bd223fa077c443092e10fc25740af815e26e206cc007038103561c482bf04e502de05b84c505760f9205bc39f08da1312058c0d5017902ae08382e4807702341d3803b07a5028e3ec87e5022a1d82050c3d5024a0c8c40a40658c3603ba028c637064d010e1a2852f07c900ae0018050804b03842ea862708d22a440128064805306740cd40218fb200ac3d1401b8086008415f80290cce255400d866b137625dc1a280b680372064014801b0086079433382bf00420fe4117860b05d625dc07e83450742105c159832b0146001c24640298036010c01083f90c160864050815b0ba613cc15a864f10f90086021801b045e182c06c8103005227dc1a280ab0482161c12680b1101a07940104103845e277a014c0ab0052086440c40298086006c12081470996060c142802916ca148a06cc0d912aa21f206cc0ab000a010c00d822f0b0e182c0588a2f108e28f41ef842305da044a058c3d70ad102ae4aa886e80870864021805982aa2062021c0430432161c5a083450c1608bc2b483d50d3203f400d8675045e161c02c80ab07420a740b740ab8c6612c40e78181170202ac056c5e114b5016630d88951479010e10c858716820d1405085d3045e1a640cc80430c16075400d824d05ba21f45e68669000602c40c6864f06b2206443784f302b6126c43480d90f2e075c0168021971e2a241d0401b8286006c11785870c160b745a08699043215a407e810707aa21bc02c8115179a008443440598286006c11785870d322d0416f824d05ba0c5c056401b845e161c3058bf116821a640ea80a10ad2010c08381030a8e048413f801b00b20f6200dc6e30dd21a24282801b14890166117869900b20012090c12115422bd2056c97704320d140568818828708643bb405f80be1d92073c0e7158d02960a1877702b228143ae858d0ee21c6c3b385570aa22a8c557818f078e0f142a080d70149050e26e860102861d9433f8ab482b3050c3b280c91561050e02f877b0ce21ddc02f81590ef5))) (q (ReplayFast.packedGroup 6 0x12e15b89e9094206b4004812307a6050a01fc0470c6a000433f804f0096190c261803f0bf6031c07d8275065a034c0194075873a0e84258831680df17942f0803e808f005c00a804680cf00dc3348650808f0034000867f009e0ed409c83b307621c54023809100fa04f407d806704920e9c15b8097013606b424a81b1034a0e82033c67f06d20e640c78a770b1a01ba023c0390002013c003867f10a6000c3c48369073212a42018409088201d201cc001000e19fc3008027008e1fec00b806710a6000c3f7806300720ce4518406780f2037405d4047804e001c3348601009e190c26985f30bea17ac312846f027e007c24c85a110a6052c03340278c022aca000c005000211740144001820200040598005005218d433f83410066190c06585e90f6a0adc0e08107008e038c0b6854b065a03ac13a8a75004d02ce0008101176a093400289e3016a033c19b80b310d2200c5f380e501c603a40198026816b001431a824d13c623d419b8a0d06821fac401802581c6089a000c847020a00043d48bb5155d000633f8101108e21040828025056e022c0038001073a068c08584d5016a023c14d8445117102d61c484b101361dac05a826b13fd042e31a867f006603ac29b8642804b0c3c3ef815f11e900064208669103e1cec25a800107420e943ef8345062a000c3b584ad108600ac22c809102820aa447a81ef0049041642081050201041e18a80e90749041606780e501c200cc3b5800501d20cdc01380e30fed040612187c3147a001c00b8015001a1b6c0af84cc81ff013c2a240fd95de09d40fd826481f3180408440138026235a07ac08301a1036609b80d881e70cdc3f840dd835e0372077c0e3004d01a639887d9057e0a3c0344027830e009a076c1cb004d03ae0ed802681d3075c01340e382ce009a06fc645070d037632284a281b7191424e40af8cb602ba06cc65f015d034632e80ae819b0de405740ad86e202ba055c36f015d029e1be80ae81470dfc05740938a1e02ba043c367015d02161b680ae80330064057408386ee02ba040c671015d01de04980ae80db18740574069842e0f0a033c6050c9d0196031835e80bb0ae4042405b81b6200a02bc5b90b6a052202ac2b3073a014e07d8299009500e631b82cf06c22624084403389ce009a009c4e5004d001e00380a2801f03444344007801e00cc034805d0482108c00380cd000a0e240ef805700720cbc24b82fd098e105c009818703120e841d6849303ce011c10e80530b1a284c2134053866e1e82023c337100500e6120805d084618d400386430bce17840ef80390066033400780ef071e171c00983a1098e059c0b08165089601dc1c38129062e036424a403380ba18d41208423000e00141c481e5028e00cc1fc83e1014605cc02b864306d209cc01c85e50bc20c540a28187098e058421e84170b8216e41d0801f068a011c4fb87b4808f28bc2c087a88073001c02e842304820e9420b85c701c500ce120805d0846001c0f28005088611d41c784c701ba004e0c480470101001e02e863504820e0c003805d001e02bc0328013102601b4003800f015e017400987d91026019403480410009004e1d481eb15e204c43f2834b067a2f3c0138133087e021a003c155000a001c0668813001e02bc120805d0846019401c805500ce01a4257832f015a15f4055857f0b1a1e8c054805305fa131c202809b077a099401982250106004c07c8aec80a7003c057824100ba108c06680651026019c0348007015a015401c84af065e02ac03b805b01b900e6120805d0c6a0e0c0028039001e02bc120805d0846029c197844700a603761a0802680a7017417e800f015e09040328039000e0154053832f00a6016c05680ab8afa15fc21240a780ca00f4420858b015900f603281eb007900e602e8069001e02ac0028039014e02ba055c0af021602aa003c05d087e1164311800700d2047c1fc848e800f0174211843f0c6a1164264800f015e028c0b3800707fe0fcc0328afd122600f601e880c800f0174211843f0c6a1164311824108ea111c245805b065e001c07d81710c86170406ac5e50091028e01380618682001202ac005001e02bc120805d0846033403280610262015431a86430b76171c2e185e50bc203bc221849707e60bf4051847d03d6034655b80ac819b090402e86350705018602a824100ba108c03480cd08aa093c0308100819b01a400780af015701941d4881300db019c0024055801e02bc120805d0c6a0e0c002806500aa01b403440558482017421186350c86179c2f085e5001e02bc1c180650b8616ec00280ab087e132424882b1051a015451780488157019419d80a382622054056857f0b1a01243d18229015202ac05140a780ca01b61d480671025017602e83f680cb20640f5886880bb28f402e80650b1a29da02ec06501da0174032857d01be029c51e405d80ca01b451e87c3002e003400a8139076600142c58705073201743c4804100d1029e2c5824280cb001451e806500d201b403787890113087415f808880df003400b801507660edc51e8005073229dc10980a680db054c51e406580ca1f0c00b800d002a0ec41d98a3d000a08741648a2d04860cbc02783df080501960c1824f0c02163a007c241001e0014032806f05da28f4036821d015a01a40a382430167) (q (ReplayFast.packedGroup 6 0xa41d780e707ee035c4508b4f096a0302001c95500110006003800f000600340088001001a05543d1805f0fb200b404589f1066e1fc407c8109044206fc050803c80230034000800d0012022402f4003800e003c0068001001a05543d1808b00061f6401080a900c60c4c23d868b066a1fc400883e100ca0d1406240118626018c045815100e60074112831d02360be2001c731001208740068003102a011440684cd00510036002800f00160032007cb5f001100360028341000e004c0aa8005001a002445a8081001e0044110400f8102087439888b5099a203400b87d9145a006400a805d001e006a00bc0410ec9004e0aa80170c02001404f8009043a28e44b68013101a162c14a4017844200240028155001a005c003401d84720b445cf810e802f020410e8731116a13344068b5f00ee006400a805d015e06c404d80cd01e5004e04f84a70026134a006c19300120034002802901c20eba00ac077002900360aa800700121efc25d80290eca22d419b87f1002e01b404182cf0652003403f84b7023e0362006c4b70032003200bc58d01ce1cc426687d900d2269406b8461078211941e2858d15a22034404873111422a8c29e80c3102a005c03e401b8146026a006c3cf0019002602c867f0012008c00d801d0eee007c00388330ea200ac00e8777057e20cc07088f5000a0cdc10d8803147a002c01980e30086040c084401f803e0d043e840238fd6032402d401f800a0cdc4018a3d0066042404380e30205007600e80088037006c43440098fa200a44f18341066e200c0188009084e0afc3f58025147900263e8833710060d043bb80e901321fac00480cf147a00cc077401d836e016a00dc0271479005e2d0801b0031005600c80d0802318042bc400f80da029c068400d80da03d2005c67f0002006403b88b501a202b420b80ab013603fc0428087068a02bc00584bd0126190c1f085e5009a08a41548936801719fc000801900ee22d406880ab010a003409f8015002e04e400f804d01160922004c9e311e9000600080070cfe011c31a8009024a003c00580110bc2190c01a80328023002c00780010012049402386350cfe013c0038389006a00cc13986430bca19a4001801d0ffd002e0058001001204940238635007219fc0278007002200bc15b8315095200ec2fd85e900f611cc16a864300d6008c01b84c301360c942208395016100ee15b86350cfe013c01d84c302d6190c0e0809b088201c407e80b1072a014201dc2b70a960cb404780fc802318d433f85f10bc2004432184c30982152c1c980fe805f001402386350cfe00bc2f48643068200ca01bcaef052e0122011c09504ea008a017c0470c6a00bc046816b0a9500be00480470c6a000433f8417005e053457780ff0a6500be00380010012049406d8417001e001402386350cfe013c01783e501fe03c401b84bf0c8217fa01bc6350c86179c264834101c500be31a867f098201d432180fb01a9003e002800b0002002409283d5008e18d401c867f000e018c1b4830f014a003c33187dd02da2bbc09582cf06c20c32007c00f06460cdc3ff400b801619042f385e10bd217940008009024a011c027867f005e01245778037074a0e7407f81a30532112c1f280de806f18d4003867f0576105c2998a4901720e7c183803501d900be002867f01f616ec1d2839d0346026c1a080ea8017011c33f86350c8601840194009808e18d401c80010cfe013c00380090bc2024403186430066002c02a8037005e12a405b8034806f11042e388fb0135002e023867f0c6a00242f08643098600cc03180910be200e4000804f000e002c254802f0882152c01a400b808e19fc31a80090bc2190c0198063012217c40008007006a13041f28393001603fa01ac03500061f5a01ac3390ffd002e18a80470cfe18d400485e10c86130c0198063012217c40008039009e001c2d080fb0b72015c03a802f080200d41a280f70a96019c31587fd0d721ffa004c0390002013c01d85e500de007c07d803f001200dc18a824900160f4c02b40378002013c01d85e5003e03ec00484b10cfe16ec1d24009807e0004027803b0bca007c07d806f007219fc02582b70012097c12e88fb0411002601c80070002013c33f80470076179400f85b9005e12a40378aef0bce00fc02582b7006e03ec2d085e90c6a12d41f3840707a600d400481ad092a13cc2638511065a026c04e80bd036619a41b9864f0a5210743138520809703ec33f804f04920c5c00583d30b7616e41d2884f080d00fe000804f0076179400f80fb00de179c02386350cfe00e4003836915de16ec2dc8663005e12a401f82ef092a069404d80d301d500fe17d82f5017100ee023863500720004027867f0c86132c01984bf097a00fc01d804b00a601e413c812705f60bd420b839c80f3001c33f8369014a06ec32184cb0952025a029c0010cfe013c003824907c6014c07d83a10b9206cc03c404b818e07fa01dc03f008e19fc31a8643097a12fc01c8001009e001c0e2815d00961254059809b007602fc18a84a881670adc33f863515de190c01984cb000e008c05981a3074a0c5412f84a9081619a4219852b03762ac2059c2b70cfe190c2658007111e0e8425481b3012f00bc03cc4330cd214aa025c2b7009601e40d0809a80f3023401d83150259) (ReplayFast.packedGroup 0 0x283410002001c001800a800f00242c681550e62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2225677 : (runProg 6 (evenMask 217) (s2225677,get4 s2225677 0) p2225677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h60 h118 h120 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2225677 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4058,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z856 65),Z1859,(R u126 (R u121 Z2978 121) 126)⟩,⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R u7 Z1139 7),(R (R Z2191 u44 44) u171 171),(R u126 Z3306 126)⟩,⟨Z497,Z1387,Z2408,Z3750⟩,⟨(R Z674 u142 142),Z1600,Z2650,Z3963⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4080,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z911 u86 86) u90 90),Z1958,(R u121 Z3040 121)⟩,⟨(R u7 Z336 7),Z1187,Z2258,Z3359⟩,⟨Z531,(R Z1473 u157 157),Z2439,Z3898⟩,⟨(R u71 Z736 71),(R Z1656 u94 94),Z2806,Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4105,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z952,(R u120 Z2056 120),(R u126 (R u118 Z3201 118) 126)⟩,⟨(R u1 Z389 1),(R u57 (R u26 Z1242 26) 57),(R u101 Z2310 101),Z3471⟩,⟨Z579,(R u30 (R u26 Z1517 26) 30),(R u57 Z2493 57),Z3919⟩,⟨Z776,Z1727,(R u120 (R u118 Z2897 118) 120),(R Z4003 u86 86)⟩⟩,⟨⟨⟨Z163,Z4130,Z163,Z163⟩,Z1017,Z2126,Z3261⟩,⟨(R u26 Z456 26),Z1355,Z2359,Z3635⟩,⟨Z629,Z1580,Z2613,Z3943⟩,⟨Z801,Z1813,(R u121 Z2930 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4065,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z866 26),Z1868,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u7 Z1149 7),Z2201,Z3319⟩,⟨Z505,Z1391,Z2414,Z3820⟩,⟨(R Z702 u94 94),Z1606,Z2657,Z3967⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4086,(R u65 Z62 65),(R u65 Z62 65)⟩,Z917,(R u37 (R u7 Z1974 7) 37),(R u57 Z3117 57)⟩,⟨(R u7 Z341 7),(R Z1205 u56 56),Z2267,Z3386⟩,⟨Z540,(R Z1496 u94 94),(R (R Z2460 u44 44) u176 176),(R Z3902 u86 86)⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),(R Z2829 u56 56),Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4109,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z964,(R u57 Z2067 57),Z3226⟩,⟨(R u65 Z415 65),(R u57 Z1250 57),Z2325,Z3521⟩,⟨Z592,Z1559,Z2511,Z3923⟩,⟨Z785,Z1734,(R u120 Z2910 120),(R Z4007 u86 86)⟩⟩,⟨⟨⟨Z182,(R Z4134 u114 114),Z182,Z182⟩,Z1021,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u60 Z3270 60)⟩,⟨Z462,(R (R Z1364 u28 28) u155 155),(R u126 Z2367 126),Z3651⟩,⟨Z637,Z1584,(R Z2619 u179 179),Z3947⟩,⟨Z806,Z1819,(R u121 Z2934 121),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4069,(R u65 Z26 65),(R u65 Z26 65)⟩,Z876,(R u37 Z1885 37),(R u57 Z3012 57)⟩,⟨(R u71 Z327 71),(R u71 Z1165 71),Z2220,Z3323⟩,⟨Z515,Z1426,Z2421,Z3825⟩,⟨(R u7 Z707 7),(R (R Z1631 u28 28) u160 160),(R u60 Z2667 60),Z3971⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4090,(R u65 Z66 65),(R u65 Z66 65)⟩,Z928,(R u101 (R u71 Z2000 71) 101),(R Z3129 u62 62)⟩,⟨(R u71 Z361 71),(R u120 Z1215 120),(R Z2274 u124 124),Z3424⟩,⟨Z546,(R u30 (R u26 Z1501 26) 30),Z2474,Z3909⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1692 65) 101),Z2850,Z3991⟩⟩,⟨⟨⟨Z141,Z4116,Z141,Z141⟩,Z982,(R u57 Z2080 57),(R Z3233 u191 191)⟩,⟨(R u26 Z443 26),(R u121 Z1276 121),Z2336,Z3551⟩,⟨Z596,Z1565,(R (R (R Z2563 u54 54) u58 58) u178 178),(R Z3927 u114 114)⟩,⟨Z791,(R (R Z1761 u102 102) u114 114),(R u57 Z2922 57),(R (R Z4011 u86 86) u114 114)⟩⟩,⟨⟨⟨Z186,Z4142,Z186,Z186⟩,(R Z1049 u5 5),Z2165,(R u126 (R u120 Z3292 120) 126)⟩,⟨Z477,Z1373,(R Z2377 u102 102),Z3666⟩,⟨(R Z651 u69 69),Z1589,Z2641,Z3951⟩,⟨(R u1 Z821 1),Z1831,(R u121 Z2938 121),Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4073 u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z880,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R u121 Z3036 121)⟩,⟨(R u71 Z332 71),(R u71 Z1172 71),Z2251,Z3328⟩,⟨Z523,(R (R Z1446 u90 90) u124 124),Z2432,Z3870⟩,⟨(R u7 Z722 7),Z1650,Z2683,Z3975⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4094,(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,Z2029,(R u121 Z3143 121)⟩,⟨(R u71 Z368 71),(R u120 Z1227 120),(R u37 Z2291 37),Z3441⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u30 (R u26 Z1506 26) 30),Z2486,Z3914⟩,⟨Z769,Z1712,(R u120 (R u118 Z2888 118) 120),Z3998⟩⟩,⟨⟨⟨Z158,(R Z4120 u114 114),Z158,Z158⟩,(R (R Z995 u28 28) u148 148),(R u121 Z2102 121),(R Z3237 u191 191)⟩,⟨Z451,(R u30 (R u26 Z1305 26) 30),(R Z2353 u62 62),Z3612⟩,⟨(R Z623 u5 5),Z1571,Z2594,Z3938⟩,⟨Z797,Z1787,(R u57 Z2926 57),Z4035⟩⟩,⟨⟨⟨Z190,Z4152,Z190,Z190⟩,(R u30 Z1087 30),Z2169,(R u120 Z3299 120)⟩,⟨(R Z490 u90 90),Z1381,Z2388,Z3743⟩,⟨(R u30 Z664 30),Z1594,Z2645,Z3955⟩,⟨(R u65 Z840 65),(R (R Z1843 u44 44) u164 164),(R u121 Z2942 121),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4059 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,Z859,Z1865,Z2999⟩,⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R u7 Z1141 7),(R (R Z2193 u44 44) u171 171),(R u120 Z3310 120)⟩,⟨Z499,Z1388,Z2409,Z3756⟩,⟨(R Z699 u94 94),Z1603,Z2651,Z3964⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4082,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z912 u86 86) u90 90) u114 114),(R u37 (R u7 Z1962 7) 37),(R u121 Z3041 121)⟩,⟨(R u7 Z338 7),Z1193,Z2260,Z3382⟩,⟨Z532,Z1487,Z2444,Z3899⟩,⟨(R u71 Z739 71),Z1657,Z2817,Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4106,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z954,(R u120 Z2057 120),(R u126 (R Z3207 u94 94) 126)⟩,⟨(R u1 Z398 1),(R u57 (R u26 Z1244 26) 57),(R u101 Z2311 101),Z3500⟩,⟨Z581,(R (R u30 Z1524 30) u62 62),(R u57 Z2497 57),Z3920⟩,⟨Z777,Z1728,(R u120 (R u118 Z2898 118) 120),(R Z4004 u86 86)⟩⟩,⟨⟨⟨Z164,Z4131,Z164,Z164⟩,Z1018,Z2135,Z3262⟩,⟨Z458,Z1358,(R u126 Z2361 126),Z3644⟩,⟨Z631,Z1581,(R Z2615 u179 179),Z3944⟩,⟨Z802,Z1814,(R u121 Z2931 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4066,(R u65 Z22 65),(R u65 Z22 65)⟩,Z868,Z1869,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z319 71),(R u71 Z1158 71),Z2217,Z3320⟩,⟨Z509,Z1392,Z2415,Z3821⟩,⟨(R Z703 u94 94),(R u30 Z1608 30),(R u60 Z2661 60),Z3968⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4087,(R u65 Z63 65),(R u65 Z63 65)⟩,Z919,(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57)⟩,⟨(R u7 Z342 7),(R Z1206 u56 56),(R Z2270 u124 124),Z3388⟩,⟨Z541,(R Z1497 u94 94),(R (R Z2461 u44 44) u176 176),Z3905⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1672 1) 37),(R u120 Z2837 120),Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4113,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z966,(R u57 Z2070 57),Z3227⟩,⟨(R u65 Z424 65),(R u57 Z1251 57),Z2329,Z3524⟩,⟨Z593,Z1560,(R u121 Z2529 121),Z3924⟩,⟨Z787,Z1735,(R u57 Z2919 57),(R Z4008 u86 86)⟩⟩,⟨⟨⟨Z183,Z4135,Z183,Z183⟩,Z1022,(R (R Z2142 u58 58) u170 170),(R u60 Z3271 60)⟩,⟨Z467,(R (R Z1365 u28 28) u155 155),Z2368,Z3661⟩,⟨Z641,Z1585,Z2632,Z3948⟩,⟨Z808,Z1822,(R u121 Z2935 121),(R Z4044 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4070,(R u65 Z31 65),(R u65 Z31 65)⟩,Z877,(R u37 (R Z1888 u5 5) 37),(R u57 Z3013 57)⟩,⟨(R u71 Z328 71),(R u71 Z1167 71),Z2221,Z3324⟩,⟨Z519,Z1428,Z2424,Z3854⟩,⟨(R u7 Z710 7),Z1637,(R Z2670 u56 56),Z3972⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4091 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,Z932,Z2011,(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u71 Z362 71),(R u120 Z1217 120),(R Z2275 u124 124),Z3425⟩,⟨Z548,(R u30 Z1502 30),Z2482,Z3910⟩,⟨Z758,(R u101 (R u65 Z1698 65) 101),(R Z2858 u117 117),Z3992⟩⟩,⟨⟨⟨Z155,Z4117,Z155,Z155⟩,(R (R Z991 u28 28) u148 148),(R u121 Z2093 121),(R Z3234 u191 191)⟩,⟨Z444,(R u121 Z1277 121),Z2340,Z3598⟩,⟨Z597,Z1566,(R (R Z2565 u58 58) u178 178),(R Z3928 u114 114)⟩,⟨Z794,(R (R Z1763 u102 102) u114 114),(R u57 Z2923 57),(R Z4012 u86 86)⟩⟩,⟨⟨⟨Z187,Z4146,Z187,Z187⟩,Z1060,Z2166,(R u126 Z3293 126)⟩,⟨Z479,Z1374,Z2382,Z3670⟩,⟨Z652,Z1590,Z2642,Z3952⟩,⟨(R u1 Z827 1),(R (R Z1839 u44 44) u164 164),(R u121 Z2939 121),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4074,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 Z881 26),(R u37 Z1906 37),(R u121 Z3037 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1175 71),Z2253,Z3351⟩,⟨Z525,Z1447,Z2433,Z3895⟩,⟨(R u7 Z723 7),(R Z1653 u94 94),(R u120 Z2692 120),Z3979⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4102,(R u65 Z71 65),(R u65 Z71 65)⟩,Z947,(R Z2034 u56 56),(R u121 Z3144 121)⟩,⟨(R u71 Z369 71),(R u120 Z1228 120),(R Z2299 u173 173),Z3445⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u30 (R u26 Z1511 26) 30),Z2487,Z3915⟩,⟨Z771,Z1723,(R u120 (R u118 Z2889 118) 120),(R Z4000 u86 86)⟩⟩,⟨⟨⟨Z160,(R Z4121 u114 114),Z160,Z160⟩,(R (R Z996 u28 28) u148 148),(R u121 Z2106 121),Z3258⟩,⟨(R u26 Z452 26),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2354 u62 62),Z3613⟩,⟨(R Z625 u5 5),Z1572,Z2601,Z3939⟩,⟨Z798,Z1788,(R u57 Z2927 57),Z4036⟩⟩,⟨⟨⟨Z259,(R Z4153 u114 114),Z259,Z259⟩,(R (R Z1099 u54 54) u150 150),Z2170,Z3300⟩,⟨(R Z491 u90 90),Z1384,Z2389,Z3745⟩,⟨(R u30 Z668 30),Z1595,Z2646,Z3959⟩,⟨(R u65 Z843 65),(R (R Z1844 u44 44) u164 164),(R u121 Z2943 121),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4060,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z864,Z1866,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z304 7),(R u7 Z1146 7),(R (R Z2194 u44 44) u171 171),Z3317⟩,⟨Z500,Z1389,Z2411,Z3767⟩,⟨Z700,Z1604,(R u60 Z2655 60),Z3965⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4083,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z915 u86 86) u90 90) u114 114),(R u37 (R u7 Z1971 7) 37),Z3105⟩,⟨(R u7 Z339 7),Z1194,Z2262,Z3384⟩,⟨Z535,(R Z1494 u94 94),(R (R Z2456 u44 44) u176 176),Z3900⟩,⟨(R u71 Z740 71),(R Z1658 u94 94),Z2821,Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4107,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z958,(R Z2059 u102 102),Z3211⟩,⟨(R u1 Z401 1),(R u57 (R u26 Z1245 26) 57),(R u101 Z2313 101),Z3505⟩,⟨Z588,Z1553,(R u57 Z2499 57),Z3921⟩,⟨Z778,Z1729,(R u120 (R u118 Z2900 118) 120),(R Z4005 u86 86)⟩⟩,⟨⟨⟨Z178,Z4132,Z178,Z178⟩,Z1019,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3263⟩,⟨(R u26 Z459 26),(R (R Z1362 u28 28) u155 155),Z2362,Z3645⟩,⟨Z632,Z1582,(R Z2616 u179 179),Z3945⟩,⟨Z803,Z1817,(R u121 Z2932 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4067,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z873 26),Z1870,(R u57 Z3010 57)⟩,⟨(R u71 Z320 71),(R u71 Z1161 71),Z2218,Z3321⟩,⟨Z512,Z1393,Z2418,Z3823⟩,⟨(R Z704 u94 94),(R u30 Z1609 30),(R u60 Z2662 60),Z3969⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4088,(R u65 Z64 65),(R u65 Z64 65)⟩,Z922,(R u101 (R u71 Z1997 71) 101),(R u57 Z3123 57)⟩,⟨(R u7 Z343 7),(R Z1207 u56 56),(R Z2272 u124 124),Z3390⟩,⟨Z544,(R Z1498 u94 94),Z2468,Z3906⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1677 1) 37),(R u120 Z2839 120),Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z970,(R u57 Z2074 57),Z3231⟩,⟨Z436,(R u57 Z1254 57),Z2330,Z3545⟩,⟨Z594,Z1562,Z2551,Z3925⟩,⟨Z788,Z1753,(R u57 Z2920 57),(R Z4009 u86 86)⟩⟩,⟨⟨⟨Z184,Z4139,Z184,Z184⟩,Z1023,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3274⟩,⟨Z470,(R (R Z1366 u28 28) u155 155),(R u126 Z2371 126),Z3663⟩,⟨Z644,Z1586,Z2637,Z3949⟩,⟨Z809,Z1824,(R u121 Z2936 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4071,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z878 26),(R u101 Z1895 101),(R u57 Z3014 57)⟩,⟨(R u71 Z330 71),(R u71 Z1169 71),Z2222,Z3325⟩,⟨Z520,Z1437,Z2427,Z3866⟩,⟨(R u7 Z713 7),Z1638,(R u120 Z2679 120),Z3973⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4092 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,Z935,Z2022,(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u71 Z365 71),Z1225,Z2276,Z3427⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u30 Z1503 30),Z2484,Z3912⟩,⟨Z762,(R u101 (R u65 Z1703 65) 101),(R u120 (R u118 Z2886 118) 120),(R Z3993 u114 114)⟩⟩,⟨⟨⟨Z156,Z4118,Z156,Z156⟩,(R (R Z992 u28 28) u148 148),(R u121 Z2096 121),(R Z3235 u191 191)⟩,⟨Z447,(R u121 Z1279 121),Z2342,Z3601⟩,⟨Z598,Z1568,(R (R (R Z2566 u54 54) u58 58) u178 178),Z3929⟩,⟨Z795,Z1765,(R u57 Z2924 57),(R Z4016 u86 86)⟩⟩,⟨⟨⟨Z188,(R Z4147 u114 114),Z188,Z188⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),Z2167,(R u126 Z3294 126)⟩,⟨Z481,Z1375,Z2383,Z3689⟩,⟨Z653,Z1591,Z2643,Z3953⟩,⟨(R u1 Z830 1),(R (R Z1840 u44 44) u164 164),(R u121 Z2940 121),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4078,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z882 26),(R u37 Z1907 37),(R u121 Z3038 121)⟩,⟨Z334,Z1182,Z2254,Z3352⟩,⟨Z526,(R u30 Z1450 30),Z2434,Z3896⟩,⟨(R u7 Z725 7),(R Z1654 u94 94),(R u37 Z2712 37),(R Z3980 u86 86)⟩⟩,⟨⟨⟨Z87,Z4103,Z87,Z87⟩,Z948,(R u120 Z2054 120),(R u121 Z3150 121)⟩,⟨Z386,Z1235,(R u101 Z2304 101),Z3449⟩,⟨Z575,(R u30 (R u26 Z1512 26) 30),Z2488,Z3916⟩,⟨Z773,Z1724,(R u120 Z2893 120),(R Z4001 u86 86)⟩⟩,⟨⟨⟨Z161,Z4122,Z161,Z161⟩,Z999,Z2117,Z3259⟩,⟨Z453,Z1341,Z2356,Z3632⟩,⟨Z626,Z1574,Z2604,Z3940⟩,⟨Z799,Z1791,(R u57 Z2928 57),Z4037⟩⟩,⟨⟨⟨Z264,(R Z4157 u114 114),Z264,Z264⟩,(R u7 Z1135 7),Z2181,(R u126 (R u120 Z3304 120) 126)⟩,⟨Z493,Z1385,Z2392,Z3746⟩,⟨(R u30 Z671 30),Z1597,Z2647,Z3960⟩,⟨(R u65 Z849 65),Z1852,(R u121 Z2944 121),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4064,(R u65 Z19 65),(R u65 Z19 65)⟩,Z865,Z1867,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z314 7),(R u7 Z1148 7),(R (R Z2195 u44 44) u171 171),Z3318⟩,⟨Z503,Z1390,Z2412,Z3795⟩,⟨(R Z701 u94 94),Z1605,(R u60 Z2656 60),Z3966⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4085,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R (R Z916 u86 86) u90 90) u114 114),(R u37 (R u7 Z1973 7) 37),(R u57 Z3116 57)⟩,⟨(R u7 Z340 7),Z1199,Z2264,Z3385⟩,⟨Z538,(R Z1495 u94 94),(R (R Z2458 u44 44) u176 176),(R Z3901 u86 86)⟩,⟨(R u71 Z742 71),Z1659,Z2824,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4108 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z961,Z2064,Z3225⟩,⟨(R Z410 u137 137),(R u57 Z1248 57),(R u101 Z2317 101),Z3506⟩,⟨Z591,Z1557,(R u57 Z2503 57),Z3922⟩,⟨Z779,Z1732,(R u120 (R u118 Z2901 118) 120),(R Z4006 u86 86)⟩⟩,⟨⟨⟨Z181,Z4133,Z181,Z181⟩,Z1020,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3264⟩,⟨(R u26 Z460 26),(R (R Z1363 u28 28) u155 155),(R u126 Z2365 126),Z3647⟩,⟨Z635,Z1583,(R Z2618 u179 179),Z3946⟩,⟨Z804,Z1818,(R u121 Z2933 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z875 26),(R u37 Z1876 37),(R u57 Z3011 57)⟩,⟨(R u71 Z321 71),(R u71 Z1163 71),Z2219,Z3322⟩,⟨Z514,Z1425,Z2420,Z3824⟩,⟨Z705,(R u30 Z1620 30),Z2663,Z3970⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4089,(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,(R u101 (R u71 Z1999 71) 101),(R u57 Z3124 57)⟩,⟨(R u7 Z344 7),Z1213,(R Z2273 u124 124),Z3412⟩,⟨Z545,Z1499,Z2472,Z3908⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1678 1) 37),(R u120 Z2841 120),Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4115,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z973,(R u57 Z2076 57),(R Z3232 u191 191)⟩,⟨Z440,(R u121 Z1274 121),Z2333,Z3550⟩,⟨Z595,Z1563,(R (R (R Z2562 u54 54) u58 58) u178 178),Z3926⟩,⟨Z790,(R (R Z1759 u102 102) u114 114),(R u57 Z2921 57),(R Z4010 u86 86)⟩⟩,⟨⟨⟨Z185,(R Z4141 u114 114),Z185,Z185⟩,(R Z1046 u5 5),Z2164,(R u60 Z3283 60)⟩,⟨Z473,Z1372,(R u126 Z2374 126),Z3665⟩,⟨(R Z647 u69 69),Z1588,Z2639,Z3950⟩,⟨(R u1 Z814 1),Z1825,(R u121 Z2937 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4072,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u26 Z879 26),(R u101 Z1898 101),(R u57 Z3015 57)⟩,⟨(R u71 Z331 71),(R u71 Z1171 71),Z2250,Z3327⟩,⟨Z522,(R (R Z1444 u90 90) u124 124),Z2430,Z3868⟩,⟨(R u7 Z714 7),Z1641,(R u120 Z2680 120),(R Z3974 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4093,(R u65 Z69 65),(R u65 Z69 65)⟩,Z940,Z2026,(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u71 Z367 71),(R u120 Z1226 120),(R u37 Z2278 37),Z3430⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u30 (R u26 Z1505 26) 30),Z2485,Z3913⟩,⟨Z768,(R u101 (R u65 Z1704 65) 101),(R u120 (R u118 Z2887 118) 120),Z3994⟩⟩,⟨⟨⟨Z157,Z4119,Z157,Z157⟩,(R (R Z994 u28 28) u148 148),(R u121 Z2100 121),(R Z3236 u191 191)⟩,⟨(R u26 Z450 26),(R u121 Z1280 121),Z2344,Z3610⟩,⟨(R Z621 u5 5),Z1569,(R (R (R Z2567 u54 54) u58 58) u178 178),Z3930⟩,⟨Z796,Z1773,(R u57 Z2925 57),Z4034⟩⟩,⟨⟨⟨Z189,Z4148,Z189,Z189⟩,(R (R (R Z1073 u69 69) u86 86) u117 117),Z2168,(R u120 Z3298 120)⟩,⟨Z484,Z1378,Z2385,Z3696⟩,⟨(R u30 Z662 30),Z1592,Z2644,(R Z3954 u114 114)⟩,⟨(R Z833 u145 145),(R (R Z1842 u44 44) u164 164),(R u121 Z2941 121),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4079,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z884 26),(R u37 Z1910 37),(R u121 Z3039 121)⟩,⟨(R u7 Z335 7),Z1183,Z2256,Z3353⟩,⟨Z529,(R u30 Z1457 30),Z2435,Z3897⟩,⟨(R u71 Z733 71),(R Z1655 u94 94),(R u37 Z2716 37),Z3982⟩⟩,⟨⟨⟨Z88,Z4104,Z88,Z88⟩,Z950,Z2055,(R u126 (R u118 Z3186 118) 126)⟩,⟨Z387,(R u57 (R u26 Z1239 26) 57),(R u101 Z2307 101),Z3469⟩,⟨Z576,(R u30 Z1514 30),(R u57 Z2490 57),Z3918⟩,⟨Z774,Z1726,(R u120 (R u118 Z2896 118) 120),(R Z4002 u86 86)⟩⟩,⟨⟨⟨Z162,Z4123,Z162,Z162⟩,Z1004,Z2122,Z3260⟩,⟨(R u26 Z454 26),Z1353,(R u126 Z2358 126),Z3633⟩,⟨Z628,Z1577,Z2606,(R Z3941 u86 86)⟩,⟨Z800,Z1799,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4038⟩⟩,⟨⟨⟨Z284,Z4161,Z284,Z284⟩,(R u7 Z1137 7),Z2185,(R u126 (R u120 Z3305 120) 126)⟩,⟨Z496,Z1386,Z2394,Z3749⟩,⟨(R u30 Z672 30),Z1598,(R u60 Z2649 60),(R Z3961 u86 86)⟩,⟨(R u65 Z851 65),Z1858,(R u121 Z2945 121),Z4057⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2225677 ok2225677)
