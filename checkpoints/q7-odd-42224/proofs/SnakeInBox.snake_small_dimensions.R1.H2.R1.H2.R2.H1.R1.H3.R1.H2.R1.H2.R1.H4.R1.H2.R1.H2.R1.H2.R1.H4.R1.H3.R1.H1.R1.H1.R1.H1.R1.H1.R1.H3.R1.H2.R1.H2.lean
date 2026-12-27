import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2434072 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 3309935) (lf 141841429446662) (lf 141841429446662)) (lf 11879702701) (lf 8255168603) (lf 141303419363505)) (node (node (lf 14026940553) (lf 16912449543) (lf 14026940553) (lf 14026940553)) (lf 69823216672799) (lf 12986944728738600517664) (lf 8523833451)) (node (node (lf 15100813471) (lf 139650460008506) (lf 15100813471) (lf 15100813471)) (lf 8486466157489704943750) (lf 66527500754985) (lf 141304224686305)) (node (node (lf 32438747504683) (lf 131955757547606) (lf 32438747504683) (lf 32438747504683)) (lf 62127843418185) (lf 110016382146554406048989228) (lf 3277119))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (lf 12550856883) (lf 68725987057741) (lf 974931)) (node (node (lf 14429708439) (lf 126455112319016) (lf 14429708439) (lf 14429708439)) (lf 140200551833759) (lf 7181475939) (lf 1711436586065690716)) (node (node (lf 125905424130211) (lf 16107044931) (lf 125905424130211) (lf 125905424130211)) (lf 128107132035269) (lf 136905372803303) (lf 3416479)) (node (node (lf 1053937981860438178) (lf 136354877866086) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 132505178546321) (lf 139104127393965) (lf 3195211))) (node (node (node (lf 13490004101) (lf 3383707) (lf 13490004101) (lf 13490004101)) (lf 104465887019174) (lf 1826911) (lf 16980582645)) (node (node (lf 102265185853586) (lf 131952938975276) (lf 102265185853586) (lf 102265185853586)) (lf 565315) (lf 1603340847951945796) (lf 9335178535360133824700)) (node (node (lf 100616656707747) (lf 136352864600136) (lf 100616656707747) (lf 100616656707747)) (lf 1925327) (lf 9150666052579048063176) (lf 3359011)) (node (lf 8707709976289488437388) (lf 1098999269653364932) (lf 110621361578709332567638062) (lf 3490135))) (node (node (node (lf 1302673) (lf 647175) (lf 1302673) (lf 1302673)) (lf 9224227824150620029082) (lf 140202699612375) (lf 2039929)) (node (node (lf 6375858207) (lf 136351656640566) (lf 6375858207) (lf 6375858207)) (lf 117111478853765) (lf 131407277777063) (lf 1153061709118554302)) (node (node (lf 10920940892388331929608) (lf 16644694136) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 14832738501) (lf 62129722712165) (lf 3211569)) (node (lf 16040452267) (lf 122609976533143) (lf 1974385) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (lf 16174686383) (lf 16846135515) (lf 141303419347153)) (node (node (lf 7674638256168252833928) (lf 94569274638376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819325103) (lf 123710025212113) (lf 8255135803)) (node (node (lf 1335331) (lf 1597519) (lf 1335331) (lf 1335331)) (lf 48933703852101) (lf 62129454227497) (lf 17249018081)) (node (node (lf 10994736874783114616866) (lf 125359358771296) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 53331750363153) (lf 139104127639781) (lf 3178821))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (lf 12550824083) (lf 123709890978005) (lf 1666398940256026706)) (node (node (lf 118209782210711) (lf 139649252048936) (lf 118209782210711) (lf 118209782210711)) (lf 17248542909) (lf 106993846205060452603936802) (lf 208915598770268)) (node (node (lf 125905424130181) (lf 16912449603) (lf 125905424130181) (lf 125905424130181)) (lf 936859236700815496) (lf 136904835915945) (lf 3227913)) (node (node (lf 1417261) (lf 138554572243056) (lf 1417261) (lf 1417261)) (lf 8855378520966094717072) (lf 9298240007368015970476) (lf 3342667))) (node (node (node (lf 110512261177481) (lf 3506559) (lf 110512261177481) (lf 110512261177481)) (lf 855784546461073558) (lf 53332690001951) (lf 16980549845)) (node (node (lf 270363) (lf 102266795671606) (lf 270363) (lf 270363)) (lf 1614019) (lf 9003074085041039229092) (lf 14093884496544902529118)) (node (node (lf 127005875314855) (lf 1736911) (lf 127005875314855) (lf 127005875314855)) (lf 1053962173398220994) (lf 1925227) (lf 3162407)) (node (lf 7449485359) (lf 1098999269653364932) (lf 132507192090799) (lf 3490139))) (node (node (node (lf 1695919) (lf 1736839) (lf 1695919) (lf 1695919)) (lf 12685107373) (lf 8265145767599913156766) (lf 1693419988264484952)) (node (node (lf 14966595743) (lf 13087752250) (lf 14966595743) (lf 14966595743)) (lf 125908377182341) (lf 1044962122311188646) (lf 141304359002361)) (node (node (lf 128104984289447) (lf 17047347326) (lf 128104984289447) (lf 128104984289447)) (lf 14832738445) (lf 59930565189677) (lf 3473719)) (node (lf 8781505959783715651750) (lf 122060220711062) (lf 62129856716849) (lf 3359079)))) (node (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (lf 11879686289) (lf 14967070875) (lf 9445818464107210014928)) (node (node (lf 945853788618670227) (lf 13087604776) (lf 945853788618670227) (lf 945853788618670227)) (lf 12819292319) (lf 1153045214564942032) (lf 16980598971)) (node (node (lf 11476967587) (lf 14362001475) (lf 11476967587) (lf 11476967587)) (lf 99135754527527676485877828) (lf 66528037642313) (lf 3195139)) (node (node (lf 129204361732267) (lf 138553498501216) (lf 129204361732267) (lf 129204361732267)) (lf 101553901283135817486237712) (lf 132507057823949) (lf 3227975))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (lf 4228309015) (lf 139103322218709) (lf 2007219)) (node (node (lf 1310870) (lf 109962706092076) (lf 1310870) (lf 1310870)) (lf 17248526513) (lf 15772475619) (lf 141304224653501)) (node (node (lf 1368103) (lf 13422420040) (lf 1368103) (lf 1368103)) (lf 1044949476249731208) (lf 132506789388457) (lf 3260687)) (node (node (lf 103915460059301) (lf 139654889193596) (lf 103915460059301) (lf 103915460059301)) (lf 1522266157846519874) (lf 62129856929895) (lf 3342673))) (node (node (node (lf 3020038157) (lf 11543830572) (lf 3020038157) (lf 3020038157)) (lf 171531867439144) (lf 105784551419033653416149022) (lf 8121147479)) (node (node (lf 270349) (lf 12214460470) (lf 270349) (lf 270349)) (lf 1613893) (lf 9003074085041038983332) (lf 14093884494345342271550)) (node (node (lf 127005875364007) (lf 15034081376) (lf 127005875364007) (lf 127005875364007)) (lf 7315529805) (lf 109412288176133265261609002) (lf 3408169)) (node (lf 7449600047) (lf 48934106587207) (lf 140203773485287) (lf 3408225))) (node (node (node (lf 2214731785) (lf 15033491552) (lf 2214731785) (lf 2214731785)) (lf 138551150198956) (lf 1843297) (lf 17181909236)) (node (node (lf 12819095703) (lf 14228602938) (lf 12819095703) (lf 12819095703)) (lf 1630279) (lf 62129454243941) (lf 141304358969569)) (node (node (lf 128104447385737) (lf 15436775526) (lf 128104447385737) (lf 128104447385737)) (lf 778319) (lf 62129722662957) (lf 3277113)) (node (lf 26941055115281) (lf 66526426882121) (lf 111225344864161882050265136) (lf 3506535)))) (node (node (node (node (lf 11074084997) (lf 3473779) (lf 11074084997) (lf 11074084997)) (lf 16174686377) (lf 1810525) (lf 9445818464106941382832)) (node (node (lf 10671546515) (lf 14228455464) (lf 10671546515) (lf 10671546515)) (lf 105015911309487) (lf 1153045214564843680) (lf 16846250171)) (node (node (lf 15235080355) (lf 15301640259) (lf 15235080355) (lf 15235080355)) (lf 99135754527527676485861384) (lf 132506789404901) (lf 3285391)) (node (node (lf 129204361715875) (lf 136354743648356) (lf 129204361715875) (lf 129204361715875)) (lf 123709085556881) (lf 132507057627309) (lf 3408201))) (node (node (node (lf 1188989886728839174) (lf 3473789) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 105015642841255) (lf 1135030266232520916) (lf 1859795)) (node (node (lf 3959676955) (lf 117659287601196) (lf 3959676955) (lf 3959676955)) (lf 140750240579744) (lf 13134568226422340206660) (lf 9445872513900345131228)) (node (node (lf 56628540137507) (lf 123158724870216) (lf 56628540137507) (lf 56628540137507)) (lf 1679555) (lf 136905372803273) (lf 3227927)) (node (lf 6936768500368374268044) (lf 14698602707) (lf 69826572574767) (lf 3359063))) (node (node (node (lf 647185) (lf 12483354682) (lf 647185) (lf 647185)) (lf 1414197357163397146) (lf 123710025195679) (lf 8523800631)) (node (node (lf 6375612447) (lf 123157516910646) (lf 6375612447) (lf 6375612447)) (lf 117111747322053) (lf 108203214755541699262988326) (lf 141304358887615)) (node (node (lf 1384489) (lf 15436734566) (lf 1384489) (lf 1384489)) (lf 100344827939109294114897932) (lf 16846282987) (lf 3457325)) (node (lf 12819243183) (lf 103367511432038939215151126) (lf 9372026984762366017742) (lf 3514795))) (node (node (node (lf 82209907429036952849055752) (lf 16107044871) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 69823216705591) (lf 53332689952801) (lf 8523849851)) (node (node (lf 1318945) (lf 126456320278586) (lf 1318945) (lf 1318945)) (lf 98531217821735768159698950) (lf 66528037642343) (lf 17249067233)) (node (node (lf 1044928033423917192) (lf 17047388286) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1827023) (lf 68726792429645) (lf 3473723)) (node (lf 11215841098488869093392) (lf 6376104027) (lf 141303419363565) (lf 3309933))))) (node (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (lf 132503030849709) (lf 104576584825608357357961242) (lf 141303419347177)) (node (node (lf 11879587985) (lf 16912539772) (lf 11879587985) (lf 11879587985)) (lf 11732412989545260630046) (lf 12986944728738600452128) (lf 8523833435)) (node (node (lf 1319057) (lf 13422362691) (lf 1319057) (lf 1319057)) (lf 1646665) (lf 57731273269289) (lf 17249050865)) (node (node (lf 32438613270563) (lf 136353804124246) (lf 32438613270563) (lf 32438613270563)) (lf 62128917192781) (lf 132507057873125) (lf 3309887))) (node (node (node (lf 73735) (lf 3424633) (lf 73735) (lf 73735)) (lf 12282388643) (lf 6510321741) (lf 1007715)) (node (node (lf 14429905047) (lf 131952670539816) (lf 14429905047) (lf 14429905047)) (lf 9371806279240076607646) (lf 6778806307) (lf 208915598884972)) (node (node (lf 125905692565667) (lf 16107724912) (lf 125905692565667) (lf 125905692565667)) (lf 114912455598217) (lf 132506789404873) (lf 3547567)) (node (node (lf 1053944579064430763) (lf 138553901154406) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 132506252353681) (lf 9298240007368016167116) (lf 3244363))) (node (node (node (lf 110512261111941) (lf 3408255) (lf 110512261111941) (lf 110512261111941)) (lf 104465887019158) (lf 53332690034775) (lf 16712114405)) (node (node (lf 119857371898002) (lf 136350985551916) (lf 119857371898002) (lf 119857371898002)) (lf 581699) (lf 130307766132933) (lf 9445872510601273245884)) (node (node (lf 127004935774371) (lf 138551887888456) (lf 127004935774371) (lf 127004935774371)) (lf 1794243) (lf 8855486620552901755048) (lf 3391779)) (node (lf 1433647) (lf 120960574963908) (lf 110621361574202983892762670) (lf 3539287))) (node (node (node (lf 1433745) (lf 1105999) (lf 1433745) (lf 1433745)) (lf 9224227824150619963546) (lf 122610245099679) (lf 8121147497)) (node (node (lf 86441664369572614550798358) (lf 138550679928886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 125907571875973) (lf 128108608413863) (lf 1153061709118423230)) (node (node (lf 92919941079177) (lf 16912449615) (lf 92919941079177) (lf 92919941079177)) (lf 15906480325) (lf 68727060930667) (lf 3260721)) (node (lf 12819226791) (lf 122060220809414) (lf 62129856946257) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 11879686313) (lf 14832853147) (lf 141303419347121)) (node (node (lf 10403111059) (lf 100066832859176) (lf 10403111059) (lf 10403111059)) (lf 12819325087) (lf 141302345474257) (lf 17114833147)) (node (node (lf 2886000675) (lf 1695939) (lf 2886000675) (lf 2886000675)) (lf 57729796874309) (lf 66527500738633) (lf 17248952545)) (node (node (lf 10994736881380318601250) (lf 126458870415456) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 62127843385361) (lf 130307900350637) (lf 3227973))) (node (node (node (lf 1122439) (lf 3539321) (lf 1122439) (lf 1122439)) (lf 837769598262853778) (lf 139103322218715) (lf 2056437)) (node (node (lf 7896026205551422750854) (lf 100067101294636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 17248542897) (lf 15504023779) (lf 139105067180221)) (node (node (lf 125905692565637) (lf 16913031292) (lf 125905692565637) (lf 125905692565637)) (lf 8560226109437932765320) (lf 128108608430249) (lf 3162383)) (node (node (lf 1351139265060642858) (lf 139654083887216) (lf 1351139265060642858) (lf 1351139265060642858)) (lf 8855446076609906966672) (lf 9298226494919463764140) (lf 3440973))) (node (node (node (lf 13490266249) (lf 3539327) (lf 13490266249) (lf 13490266249)) (lf 450601) (lf 69825498701855) (lf 16443547861)) (node (node (lf 6241394715) (lf 12214362166) (lf 6241394715) (lf 6241394715)) (lf 1630403) (lf 8707908163813707907236) (lf 14093884496544902529086)) (node (node (lf 100617059360931) (lf 14362001487) (lf 100617059360931) (lf 100617059360931)) (lf 1679437) (lf 7449976939) (lf 3211559)) (node (lf 7449468971) (lf 134155184283844) (lf 140203907735783) (lf 3211615))) (node (node (node (lf 927837191354318982) (lf 14362001415) (lf 927837191354318982) (lf 927837191354318982)) (lf 16980091067) (lf 9371954918371161129118) (lf 141303956283625)) (node (node (lf 10671579287) (lf 109963645616186) (lf 10671579287) (lf 10671579287)) (lf 7822338331541218279556) (lf 1071984270166769830) (lf 141304359002353)) (node (node (lf 128104447402121) (lf 14363033686) (lf 128104447402121) (lf 128104447402121)) (lf 15906480269) (lf 68726792478765) (lf 3522871)) (node (lf 1450033) (lf 999917328870719638) (lf 62129722499121) (lf 3408231)))) (node (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (lf 16174686381) (lf 14698569883) (lf 9445818464107210014896)) (node (node (lf 1237015) (lf 109962437656616) (lf 1237015) (lf 1237015)) (lf 17114325175) (lf 1013431976714698912) (lf 17114816747)) (node (node (lf 12013838499) (lf 14362894422) (lf 12013838499) (lf 12013838499)) (lf 99135754491495030974873608) (lf 66528037642281) (lf 3219847)) (node (node (lf 102815948431523) (lf 139653010145376) (lf 102815948431523) (lf 102815948431523)) (lf 123709085556937) (lf 132507057823917) (lf 3293511))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (lf 3691307031) (lf 139103322218701) (lf 2056419)) (node (node (lf 1228936) (lf 11543371820) (lf 1228936) (lf 1228936)) (lf 17248526497) (lf 15504007331) (lf 141304224522429)) (node (node (lf 56627600613411) (lf 13893173320) (lf 56627600613411) (lf 56627600613411)) (lf 647245) (lf 136904835899593) (lf 3293455)) (node (lf 103915460010125) (lf 14430150867) (lf 69826572574827) (lf 3195219))) (node (node (node (lf 5167751181) (lf 12214255623) (lf 5167751181) (lf 5167751181)) (lf 1531963) (lf 105785658223678075989245982) (lf 8121147447)) (node (node (lf 761889) (lf 13893025846) (lf 761889) (lf 761889)) (lf 55530505183301) (lf 1892455) (lf 115457101795695841518534718)) (node (node (lf 6715398561535624495238) (lf 15301640271) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7315497029) (lf 16040960235) (lf 3522857)) (node (lf 91277957943850287122169894) (lf 52232775721031) (lf 131407411994799) (lf 3440993))) (node (node (node (lf 5435957257) (lf 15301927012) (lf 5435957257) (lf 5435957257)) (lf 1564735) (lf 53332690051161) (lf 16712106216)) (node (node (lf 14966579351) (lf 117660227125306) (lf 14966579351) (lf 14966579351)) (lf 56630687899719) (lf 66527500755045) (lf 17249067257)) (node (node (lf 128104984289417) (lf 16107864176) (lf 128104984289417) (lf 128104984289417)) (lf 909391) (lf 68727060930637) (lf 3359035)) (node (lf 62125695672361) (lf 66526963769417) (lf 13577312605488242360368) (lf 3539303)))) (node (node (node (node (lf 13221568645) (lf 3506547) (lf 13221568645) (lf 13221568645)) (lf 132503030800529) (lf 68725987057755) (lf 9445818463007429755056)) (node (node (lf 12282159251) (lf 117659019165736) (lf 12282159251) (lf 12282159251)) (lf 140200551866551) (lf 1153045214430625952) (lf 16846119099)) (node (node (lf 12013887651) (lf 15302418532) (lf 12013887651) (lf 12013887651)) (lf 114912455614661) (lf 136904835916005) (lf 3293443)) (node (node (lf 129205167055019) (lf 138553766936676) (lf 129205167055019) (lf 129205167055019)) (lf 132505178579089) (lf 139104127590605) (lf 3424585))) (node (node (node (lf 9731907717) (lf 3506557) (lf 9731907717) (lf 9731907717)) (lf 100617327796375) (lf 1135030266232520908) (lf 1859763)) (node (node (lf 6107389979) (lf 123156845821996) (lf 6107389979) (lf 6107389979)) (lf 1153025970829394080) (lf 1603340847951945826) (lf 9445872513900345131196)) (node (node (lf 56628540203047) (lf 125357748158536) (lf 56628540203047) (lf 56628540203047)) (lf 1794253) (lf 136905372803241) (lf 3326231)) (node (lf 8707709976289488486564) (lf 14430134419) (lf 69826438324327) (lf 3408215))) (node (node (node (lf 647199) (lf 1597575) (lf 647199) (lf 647199)) (lf 105016045559979) (lf 140202833862871) (lf 7986798679)) (node (node (lf 4228112411) (lf 125356540198966) (lf 4228112411) (lf 4228112411)) (lf 125907840344261) (lf 108203214782563847118569510) (lf 141304358756543)) (node (node (lf 3288670247) (lf 16107044943) (lf 3288670247) (lf 3288670247)) (lf 14027432133) (lf 16040943787) (lf 3522861)) (node (lf 16040468655) (lf 103367511405016791359471638) (lf 8855513644349823500462) (lf 3228003))) (node (node (node (lf 9731940489) (lf 16107233392) (lf 9731940489) (lf 9731940489)) (lf 69823216705583) (lf 53332555800657) (lf 8389615723)) (node (node (lf 6509830175) (lf 131953878499386) (lf 6509830175) (lf 6509830175)) (lf 127008023060679) (lf 62129454243913) (lf 141304224751857)) (node (node (lf 1044931881915957384) (lf 123159664394326) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1958095) (lf 68726792429613) (lf 3506491)) (node (lf 11216124826914795126824) (lf 6241869907) (lf 132507192107217) (lf 3211631))))) (node (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (lf 11879702697) (lf 14967087323) (lf 132507057856721)) (node (node (lf 14027071633) (lf 17046683655) (lf 14027071633) (lf 14027071633)) (lf 11732696719070564040734) (lf 12986944728738332016672) (lf 8523833403)) (node (node (lf 1843361) (lf 13423370312) (lf 1843361) (lf 1843361)) (lf 44535120453701) (lf 66528037642341) (lf 17249050849)) (node (node (lf 58827831877675) (lf 138552827412566) (lf 58827831877675) (lf 58827831877675)) (lf 53331750395921) (lf 139104396091627) (lf 3350935))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (lf 12282388627) (lf 8389402717) (lf 1007699)) (node (node (lf 100615985488019) (lf 136350717116456) (lf 100615985488019) (lf 100615985488019)) (lf 12819341489) (lf 7181492323) (lf 208915598884956)) (node (node (lf 95119098552453) (lf 16643981379) (lf 95119098552453) (lf 95119098552453)) (lf 128106595131529) (lf 132506789404841) (lf 3178761)) (node (node (lf 1053944578930204834) (lf 139653412798566) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8855446076609906966728) (lf 9298240007368016167084) (lf 3260747))) (node (node (node (lf 11342585993) (lf 3441023) (lf 11342585993) (lf 11342585993)) (lf 100617260679318) (lf 69825498701915) (lf 16712114389)) (node (node (lf 119859250970779) (lf 138550008840236) (lf 119859250970779) (lf 119859250970779)) (lf 680003) (lf 130307497435301) (lf 2089087)) (node (node (lf 100617059377319) (lf 139651399532616) (lf 100617059377319) (lf 100617059377319)) (lf 1925315) (lf 9150666052579047833768) (lf 3457315)) (node (lf 3288719399) (lf 134155184283858) (lf 132507192090855) (lf 3227993))) (node (node (node (lf 1433759) (lf 1695879) (lf 1433759) (lf 1433759)) (lf 9224218816401005428890) (lf 140202699612319) (lf 8121147481)) (node (node (lf 10805829783) (lf 139650191573046) (lf 10805829783) (lf 10805829783)) (lf 125908377247941) (lf 1071984270166999238) (lf 1153061708313116862)) (node (node (lf 128104447402149) (lf 16913129596) (lf 128104447402149) (lf 128104447402149)) (lf 13758931085) (lf 62129722712109) (lf 3309873)) (node (lf 16040452263) (lf 122060220809366) (lf 62129856946225) (lf 3506533)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (lf 97318390276241) (lf 14967070931) (lf 132507057660081)) (node (node (lf 12013723795) (lf 102265856147496) (lf 12013723795) (lf 12013723795)) (lf 17114325179) (lf 123709890896033) (lf 16980599019)) (node (node (lf 1306097770826088483) (lf 1736771) (lf 1306097770826088483) (lf 1306097770826088483)) (lf 44535120437257) (lf 66527500738601) (lf 9482770506747171700960)) (node (node (lf 96218878664867) (lf 131956428636256) (lf 96218878664867) (lf 96218878664867)) (lf 62128917192721) (lf 139104127639725) (lf 3342661))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (lf 1499191) (lf 139103053766869) (lf 2007267)) (node (node (lf 10805764233) (lf 102266124582956) (lf 10805764233) (lf 10805764233)) (lf 17248542881) (lf 15772459235) (lf 139105067049149)) (node (node (lf 774711505958748292) (lf 17046683715) (lf 774711505958748292) (lf 774711505958748292)) (lf 1044945627757707400) (lf 136905372803301) (lf 3211535)) (node (node (lf 1351139264859291660) (lf 138555109113976) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 1728595) (lf 9298240007367613317292) (lf 3457357))) (node (node (node (lf 7379454313395251101828) (lf 11274616839) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 991287) (lf 69825364451415) (lf 8523817079)) (node (node (lf 221197) (lf 13087719478) (lf 221197) (lf 221197)) (lf 1728707) (lf 9003056068993060733092) (lf 14093884496544902398014)) (node (node (lf 127005338427555) (lf 14362992726) (lf 127005338427555) (lf 127005338427555)) (lf 5436448837) (lf 7449960547) (lf 3227943)) (node (lf 4228243495) (lf 1761367) (lf 132507192058031) (lf 3318163))) (node (node (node (lf 1187857) (lf 14362402902) (lf 1187857) (lf 1187857)) (lf 139100906021037) (lf 9371954918370892693662) (lf 140754200461544)) (node (node (lf 12819095707) (lf 12482895930) (lf 12819095707) (lf 12819095707)) (lf 8412634141899923931268) (lf 1071983720075411622) (lf 17249067261)) (node (node (lf 97318121808009) (lf 15034122336) (lf 97318121808009) (lf 97318121808009)) (lf 663631) (lf 68727060930661) (lf 3211577)) (node (lf 62125695688749) (lf 53332287348809) (lf 13577312605488510992464) (lf 3424615)))) (node (node (node (node (lf 873787397950718084) (lf 3391859) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030833297) (lf 16846119067) (lf 8892402629997261095088)) (node (node (lf 47832447049751) (lf 11274936360) (lf 47832447049751) (lf 47832447049751)) (lf 17114325167) (lf 1153045214564941984) (lf 17114816731)) (node (node (lf 11476983971) (lf 15033172035) (lf 11476983971) (lf 11476983971)) (lf 99135754527523827993837576) (lf 62129453998121) (lf 3227907)) (node (node (lf 129204227498147) (lf 126459138850916) (lf 129204227498147) (lf 129204227498147)) (lf 132505178579145) (lf 139104396091597) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (lf 34638307581975) (lf 139103053717709) (lf 2056403)) (node (node (lf 10738647176) (lf 13892943916) (lf 10738647176) (lf 10738647176)) (lf 104466222547104) (lf 15772442787) (lf 139104664527037)) (node (node (lf 56628003282983) (lf 14228717640) (lf 56628003282983) (lf 56628003282983)) (lf 12175328519692063703106) (lf 136904835899561) (lf 3326223)) (node (lf 130304812884133) (lf 14698586323) (lf 69826572574823) (lf 3227987))) (node (node (node (lf 112159850864772) (lf 12214919222) (lf 112159850864772) (lf 112159850864772)) (lf 1414197357364863018) (lf 123710025195735) (lf 8523800679)) (node (node (lf 1279072873855795212) (lf 14228570166) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 1459208065542299714) (lf 108203214782563847118798918) (lf 141304358985967)) (node (node (lf 8486285992611741450374) (lf 15302516836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5167947789) (lf 16846266603) (lf 3309867)) (node (lf 11879702699) (lf 65427317907527) (lf 140203773485231) (lf 3473761))) (node (node (node (lf 5436088337) (lf 15435874311) (lf 5436088337) (lf 5436088337)) (lf 34638576148527) (lf 53332690051153) (lf 17181909224)) (node (node (lf 14966841503) (lf 123157785346106) (lf 14966841503) (lf 14966841503)) (lf 98530627489893313900199942) (lf 57731273498697) (lf 141304358904033)) (node (node (lf 792726454291169416) (lf 16644735096) (lf 792726454291169416) (lf 792726454291169416)) (lf 1712335) (lf 68727060930605) (lf 3391803)) (node (lf 62125695672337) (lf 1549304248956297302) (lf 13577312604388730732592) (lf 3441003)))) (node (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 16174686353) (lf 6510321755) (lf 1007735)) (node (node (lf 14429642899) (lf 123156577386536) (lf 14429642899) (lf 14429642899)) (lf 140200551866543) (lf 1859683) (lf 9372081034554964132026)) (node (node (lf 8338730055520019054755) (lf 15435874371) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 128107132035271) (lf 128108608659657) (lf 3326211)) (node (node (lf 129205167022243) (lf 139653278580836) (lf 129205167022243) (lf 129205167022243)) (lf 132506252353737) (lf 139104127590573) (lf 3457353))) (node (node (node (lf 92918464454789) (lf 3539325) (lf 92918464454789) (lf 92918464454789)) (lf 105015642742935) (lf 1135028616763703500) (lf 1728691)) (node (node (lf 102815008776339) (lf 125355869110316) (lf 102815008776339) (lf 102815008776339)) (lf 140750240481440) (lf 1603338648727339076) (lf 9445872513900345000124)) (node (node (lf 88858040197222780681601030) (lf 126457259802696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1925325) (lf 132506789159081) (lf 3522845)) (node (lf 8707655931444491223180) (lf 14698569875) (lf 69826438291503) (lf 3424599))) (node (node (node (lf 647215) (lf 13422362631) (lf 647215) (lf 647215)) (lf 7010609527555859234970) (lf 123710025162911) (lf 7986798647)) (node (node (lf 6375596059) (lf 126456051843126) (lf 6375596059) (lf 6375596059)) (lf 112713432342661) (lf 108203214782563297027211302) (lf 140203773386943)) (node (node (lf 3288670217) (lf 16107823216) (lf 3288670217) (lf 3288670217)) (lf 14832771277) (lf 9224444023324234498218) (lf 3522863)) (node (lf 11745452199) (lf 103367511432038939215052822) (lf 9372026984762365821102) (lf 3375461))) (node (node (node (lf 10805715081) (lf 16643981319) (lf 10805715081) (lf 10805715081)) (lf 69823216705567) (lf 12986944728738600517712) (lf 8389615707)) (node (node (lf 6509830161) (lf 136351925076026) (lf 6509830161) (lf 6509830161)) (lf 7896134315035445444742) (lf 62129454243881) (lf 141304224751841)) (node (node (lf 1044931881915941000) (lf 125358687682646) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1712209) (lf 59930162339885) (lf 3522875)) (node (lf 11216124826914795094032) (lf 6241869851) (lf 132507192107185) (lf 3244399))))) (node (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (lf 132503030849705) (lf 14832853203) (lf 132507057856689)) (node (node (lf 14027202705) (lf 17046757502) (lf 14027202705) (lf 14027202705)) (lf 12819325111) (lf 12986944727638820388896) (lf 8255266875)) (node (node (lf 15100813457) (lf 647235) (lf 15100813457) (lf 15100813457)) (lf 48933166964805) (lf 62129454227529) (lf 17249018097)) (node (node (lf 58827831861283) (lf 139652339056726) (lf 58827831861283) (lf 58827831861283)) (lf 62128917192777) (lf 132507057873069) (lf 3547567))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (lf 12550824099) (lf 8389369933) (lf 811091)) (node (node (lf 118209782145171) (lf 138549740404776) (lf 118209782145171) (lf 118209782145171)) (lf 12819341473) (lf 6913024035) (lf 1711436586065690716)) (node (node (lf 125905692598437) (lf 16644595832) (lf 125905692598437) (lf 125905692598437)) (lf 1044949476249747652) (lf 136904835915977) (lf 3211529)) (node (node (lf 1053944579064422562) (lf 136355548954736) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8265082710607389065360) (lf 8855504637150434525356) (lf 3293515))) (node (node (node (lf 13490069641) (lf 3473791) (lf 13490069641) (lf 13490069641)) (lf 104465886920854) (lf 69825498701911) (lf 16980549861)) (node (node (lf 119859250946194) (lf 139649520484396) (lf 119859250946194) (lf 119859250946194)) (lf 811075) (lf 9003074085041039229124) (lf 69826438225983)) (node (node (lf 127005338443943) (lf 1736783) (lf 127005338443943) (lf 127005338443943)) (lf 1925339) (lf 9150666052578913616040) (lf 3522851)) (node (lf 4228259887) (lf 134154714497220) (lf 140203907735787) (lf 3359067))) (node (node (node (lf 1695903) (lf 1736711) (lf 1695903) (lf 1695903)) (lf 9224227823600260169882) (lf 140202699579551) (lf 8121032793)) (node (node (lf 12819112095) (lf 12482797626) (lf 12819112095) (lf 12819112095)) (lf 117111747289221) (lf 1071984270166999206) (lf 1148555359906676926)) (node (node (lf 97318121824393) (lf 17046683727) (lf 97318121824393) (lf 97318121824393)) (lf 15906611405) (lf 68726792478821) (lf 3359031)) (node (lf 16040583343) (lf 118211594469526) (lf 62129856913489) (lf 3539301)))) (node (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (lf 132503030833321) (lf 16846151899) (lf 141303419314353)) (node (node (lf 12013756563) (lf 11274838056) (lf 12013756563) (lf 12013756563)) (lf 12819292335) (lf 141302345474209) (lf 16980599003)) (node (node (lf 11208532131) (lf 1736899) (lf 11208532131) (lf 11208532131)) (lf 57730333745221) (lf 57731139051561) (lf 3162371)) (node (node (lf 102816082665643) (lf 136354475212896) (lf 102816082665643) (lf 102816082665643)) (lf 101553310987325458780586000) (lf 139104396091621) (lf 3211591))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (lf 4228309031) (lf 123709890928845) (lf 2007251)) (node (node (lf 10738647176) (lf 13087637548) (lf 10738647176) (lf 10738647176)) (lf 12685025441) (lf 15369789603) (lf 141304224653533)) (node (node (lf 1026915284114751620) (lf 17047249022) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1044949476249747592) (lf 132506789388489) (lf 3244303)) (node (node (lf 1351139265060642828) (lf 139654620758136) (lf 1351139265060642828) (lf 1351139265060642828)) (lf 6107619411) (lf 1957999) (lf 3244369))) (node (node (node (lf 1155085) (lf 11275395112) (lf 1155085) (lf 1155085)) (lf 991273) (lf 69825364418591) (lf 8121147495)) (node (node (lf 761883) (lf 109963377180726) (lf 761883) (lf 761883)) (lf 1859779) (lf 9003074083391570215076) (lf 14093884496544365527102)) (node (node (lf 127005875298467) (lf 15033172047) (lf 127005875298467) (lf 127005875298467)) (lf 6241787981) (lf 7449960491) (lf 3309863)) (node (lf 7449468967) (lf 52232775721043) (lf 140203907735727) (lf 3375457))) (node (node (node (lf 5435957261) (lf 15033171975) (lf 5435957261) (lf 5435957261)) (lf 16980091053) (lf 9371950412022486253726) (lf 140754200461544)) (node (node (lf 14966579355) (lf 13893058618) (lf 14966579355) (lf 14966579355)) (lf 8412670172895966150788) (lf 1908841) (lf 141304358969585)) (node (node (lf 128104984289445) (lf 15302557796) (lf 128104984289445) (lf 128104984289445)) (lf 647239) (lf 62129722662989) (lf 3227961)) (node (lf 62125695688745) (lf 66526963769431) (lf 13577312605488510992432) (lf 3457383)))) (node (node (node (node (lf 9463472261) (lf 3424627) (lf 9463472261) (lf 9463472261)) (lf 11879653521) (lf 9224371956933029675162) (lf 9445818464107209818288)) (node (node (lf 1252030385236402182) (lf 13892911144) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 17114325151) (lf 9445746397716005126304) (lf 17114816699)) (node (node (lf 12013854883) (lf 15033983072) (lf 12013854883) (lf 12013854883)) (lf 99135754527527676485877768) (lf 66527500509225) (lf 3252619)) (node (node (lf 129205167038635) (lf 131956697071716) (lf 129205167038635) (lf 129205167038635)) (lf 132506252353741) (lf 139104396091565) (lf 3375433))) (node (node (node (lf 1188972292932182022) (lf 3441021) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 11437512784544503480342) (lf 1008927827197329612) (lf 2056371)) (node (node (lf 1310856) (lf 14228488236) (lf 1310856) (lf 1310856)) (lf 140750240579760) (lf 1876069) (lf 139104127525053)) (node (node (lf 56628540153895) (lf 117661166649416) (lf 56628540153895) (lf 56628540153895)) (lf 1695949) (lf 128108474212521) (lf 3490065)) (node (lf 130304812884109) (lf 14295916691) (lf 62129856897071) (lf 3277139))) (node (node (node (lf 112161729912964) (lf 12482723847) (lf 112161729912964) (lf 112161729912964)) (lf 1414197357364863002) (lf 140202833862875) (lf 8523800663)) (node (node (lf 4228128799) (lf 117659958689846) (lf 4228128799) (lf 4228128799)) (lf 1459221259950268482) (lf 108203214782563847118798886) (lf 141304358985951)) (node (node (lf 8486322024707295297670) (lf 15435874383) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7315628109) (lf 15906726059) (lf 3326251)) (node (lf 11879702695) (lf 103367511432038939215151174) (lf 140203773452463) (lf 3490145))) (node (node (node (lf 5436219409) (lf 15436144742) (lf 5436219409) (lf 5436219409)) (lf 34638576148511) (lf 53332690018385) (lf 2056315)) (node (node (lf 8191210140627843104918) (lf 125356808634426) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 98531217785703672605851654) (lf 57731273498665) (lf 17249067249)) (node (node (lf 1044931881915957412) (lf 16913170556) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1695943) (lf 62129722466349) (lf 3440955)) (node (lf 62125695639569) (lf 1794139) (lf 132507192107241) (lf 3539307)))) (node (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (lf 8855234388183685070992) (lf 8389369947) (lf 974947)) (node (node (lf 12282224791) (lf 125355600674856) (lf 12282224791) (lf 12282224791)) (lf 140200551833775) (lf 6913040483) (lf 2072701)) (node (node (lf 95119098552483) (lf 15436636262) (lf 95119098552483) (lf 95119098552483)) (lf 128106595147913) (lf 128108608659625) (lf 3350935)) (node (node (lf 837765199746654370) (lf 131956831289446) (lf 837765199746654370) (lf 837765199746654370)) (lf 123709085524113) (lf 130307497500845) (lf 3490121))) (node (node (node (lf 11342520453) (lf 3359103) (lf 11342520453) (lf 11342520453)) (lf 855784546461073558) (lf 1135030266232471756) (lf 1126034062429536434)) (node (node (lf 120409073868947) (lf 126455380754476) (lf 120409073868947) (lf 120409073868947)) (lf 140750106263712) (lf 1603340847750594628) (lf 9445872513899808129212)) (node (node (lf 96218610196643) (lf 131954818023496) (lf 96218610196643) (lf 96218610196643)) (lf 1794255) (lf 136904835670185) (lf 3440927)) (node (lf 8707709976289488486540) (lf 121510330785989) (lf 110620845065368920025317422) (lf 3473751))) (node (node (node (lf 9961593105864873607174) (lf 13422878792) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 9224227824150620029098) (lf 140202833862815) (lf 7986667575)) (node (node (lf 4228112407) (lf 131953610063926) (lf 4228112407) (lf 4228112407)) (lf 125908377215173) (lf 128108608643271) (lf 1153061709118554334)) (node (node (lf 7046832169) (lf 16643981391) (lf 7046832169) (lf 7046832169)) (lf 15906513101) (lf 1941613) (lf 3178801)) (node (lf 12819226795) (lf 103367511432038389123694614) (lf 9372022478413690945710) (lf 3391845))) (node (node (node (lf 11879456905) (lf 16644104312) (lf 11879456905) (lf 11879456905)) (lf 69823216672815) (lf 106389051217826615441096736) (lf 8389615675)) (node (node (lf 1319071) (lf 138550948364346) (lf 1319071) (lf 1319071)) (lf 8486430125394151096454) (lf 66527500755017) (lf 17249050873)) (node (node (lf 1400875) (lf 126458199326806) (lf 1400875) (lf 1400875)) (lf 53331750395977) (lf 68726792233005) (lf 3244351)) (node (lf 97318524526761) (lf 6376087635) (lf 132507192074417) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p2434072 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x276c4184b2b86d20152594c67f164f109435247a98f520cd2592c3b3078d105e216841696470e2418b4a41848a090c0f18a40964318e427643cb8c7a0f1a1e1c3c30c5e0f2a58fc7e309752c7629f8b1580960cb2589c7090ce11c5e3838716955b14ec29a8aad13552c463518af9940a17d2556c56d13392a2617984d894ab0844100806a938307e44e0805e94671a843f1ca550fc527562b686a28e5b1cb402f47df843226fa0eac68b12d21a34497897913aa2a2431a862b162a1a2c315892f12d22a244bc8a33118e2ab44a289e1135e1a344ea81d513260fcc589824f15f222a44c3865116220b441b1835b0fbd2c6e1798b19893e1352519c5a11465075608281d4962b2b444ce4aad8d162ab44bc47df962a1c843ef4b1784e60af258ac4c1149e15c44d289ab0a4a2bd2589c68b12f224bc4b48a890a162c4c172899c96271a2c4978969151218cc31584ef0a22142c4d5899d0b2a131a588c6350c560f220eac6350c56126c1ad83c0834707540d14b0f82920902586c669138a2a92585c365099d2c2628c84c8960f029c1224b058ca623923d1c7a306692c0e05183e6960314fc3394aff8c9e269257ec0a304852bee28f84c895f31a2c4b488870c6e093c12688a911ca028c5238243052227440354af784e607ac15a4af58432186a579c0ad02e92ab6345892f12d22a2434686350c562ab2578c14104811e9617284ce8e330cd438c87a495df077408a81a695db0b8c2664aeb8d4e188c25d4abb8956147c55d4ae9959a04a40bc84c9099a0d8c00d82ea95cf14541c3831695cb028c1224a878cfe09e432c8a870d452b8e27784c095c3147c0bb4adf8976188c3514add84be097434d80eb01852b6e321852d15b31c1c3374abd885a2af23dcc8410f712b5e110828704c11e06081821705791cc639887ff0f012b56282856d0cd2271c3514ad3825205e2568c2e507812b3e25582df0a3a1332566c64b02520ba42664acb81420f92564c6470d1612ac2e8858909ce1b842ae84c90286051c1468127033d2b1e2c28610958b171425884e495870ee41f14ac1813e01aa55fc70b020a126a4f9c9f30ee52af61da83c0957704842644ab9840e01aa55bc583156b12b42634ab3829213a2558c04105c20cb2557c5cb0292139a556c9d505b20f02555c21d041201aa554c08303b601aa553c0a314b52a9624f84ba95470e342fa4aa1860214ac17e4a9f8cf21a8a2a6c54b0a9a12e2368c0ef082211aa039c31500e60c42367c6d10c3a1b3a529c68504a91b0e0828a528d7f1afc31586c28533063c14c4a9d83c605ea54dc2df098d2a662da85ec952f18cc3604a0f8dda283a54ac7a106690a6614c825e9527116c371428b85120a2a548c4470d992a3e14d8242847f051414c823e951b14fc33a4a8b8c720f12544c68d0d1e0d22543c6cd150b20fc4184a83852a0a5c0354a1982f6043c0be47e994321fa2540c287048529fe0a2806a94fb083c093817c94f704840bc4a3384de28ca53cc4ab098d29de2ce84c894eb163c2644a738abe106435c4a718c6a1b02537c2a1048529b61b183610d7129ae0a4817894d3173c0354a678d161ae2532c6450ce5298e321867294c3190433947218e42297e410866894bb1a5c1334a5b85f60f9a52cc6790af61a8a52bc67f0d491d660d787590d452956406883894a71c1415f4a518282088c1224a4f893e13cc25e4a4d85261b82525c01514930b24165832c85170a2c0354a47828a2916147824694870504111823e83b30764520c0e700d528fe102814502f51cf61ba8377065d1c8e391873c8eb320e44068758938b27143ef4a3d840a01aa51dc807147320d43ef4a3782fa05ec087812e946b0cbc196835b05dd28ce35d86c30d1a2752518c639078d28be324868b13a528b6323859d0d75243e4878014945721a44a4806a94530edc04847e1904a1f82474c8e910b20052513c1050169289645187071149288e10c86129443041444e4a1f8432186250ec6c9143720fc3e74a199082201250bc2790d9928562db85b11427017c19a872d105e1e82508c2d1078d19b6296866c941f1a2c35d4a0d8a3619ba3ebc7d90fad282e2408a09906620d43e84a0787660f9a502c9e3100d280e41f88048fdb20943f64a018136090a3b5c7230ed520fe420883e93ff1fb4412884493fb209441149fb8956147c27349f988821b224fbc8450f7b20943de49f587660f8a409c6290d4a204c4f9c841106127c61db83c4939f0a4c4e749ef902618a23cac21901fe0af239ac7950e3f017c38f873493db03fc081806a93d7109424049e9822a055a4e7c297043201ac02289ce93cf164c26449e5838206fc08881a693c720d441949e18c8a19c24efc3a3092d0ef61de863e93bb1f744edc8410fd11d9e420876693b314c410d817d0102186a38bc53b0cdd1c5600087170e29275e40687e293ab10b421a834893a710c435c49d18206011405749cf82f605f40878156939b0e8c10d861893970cd43d4871d80021c7c38e49c98cfe1a8a4e3c833138b20d441049c3849a233a4e0c72b105a1d7a389c05f0e5a1c463898711000126fe292814902f50d161a28014937b04ec2db84d693770e0c2118486937310742218480936f26dc1f783f3126d26de4bd83f1127126d616f83c0936726cc4ca84f9132d26ce28284f3133d) (q (ReplayFast.packedGroup 6 0x15b4451485b84520edc04c80bd0121214635486a3083e109c33d87a2908318ac31a83c6906b18c431e83c8905f02fc1a1482d8022205a412c2c90791207600f805490370a544e748198a3e2b2200ac87b00292036438880c9017220c40547f790fe1fda3fac8550fe9205e434890e8fdf21b43f747db90ee1f6a3ecc8730fb11f3644387cc8f93213c3e447c790a21f1a3e2c85f0f89105e34784168b870ddc2e1434990ca0d223c2c8630f090b2e01882ca902b00bc4f4430186ee0c0217ec37705f90bfe1bb82fe8f8321943e042f986de0be217bc36f05ed0bd61b782f485f30b0c17c42f785860bda17ac2c305e90d2642d83488027004c1a4400980120d22008c011069100564918014901b245c00a480b925600523fbc92700291fd646680148fdf244c00a47db923e00523ecc91b00291f3649780148f93224400a47c7915e00523e2c90500291f0648580148f0b242400a434386860052165c2cb00290b36166801486730ce400a42c985920052167c2cf00291d5e3c287568e771e1439d43358f9a0cd202fc7cd00bd00063e680008f271f343c944a9903a12a21d8c81d07611ede40e87c48edf20743b7474d903a1d3239cc81d0e711e4640e87908e8320bc3a04787905e2a52395c82d0e551d26416874883a71e1c0e9410d8f0e04323a9c7870ea51d6e3c3875a8f4f20943d3479b904a1e6a3aec8350eb91cbe41a872e8eeb20d43ba47458fb21d1203cc7d900f11ed63ec87c08f3f1f643cf473f901a1cfa399c80d0e651ece406880a8f5b20343f7479d901a1e72201c84108051cde42087368c53206431447ab903618a23d3c8170c511d7640a86288aa31fd42a847478fee1542254c7db0951100e3e384028e8b1f2420143b18f6a0ec23a1c7b707611d063d983b086b31eac1ac473f8f5a0d6219ac7a70669074e3ae81d2821b1d1c08647378e820432399c74502191cbe3a1810c81c71cfc07140798e6e01e202fc73300bd1cae395805e8e371cbc02f40018e3600023ffc3ed0ffd29260048ae88f430dcc3d04a35949228d23c4c3ef0f1126f632e89bc809314f40244417876a105a53ec4f31549170e1658aa08533088414c423f844208fa09ec53114f9025e013813c804b009404b43b1858a0ec2254c2c7095117061b985c087230db41c845bf86e616fa229c3730b8511461b8845285af0dc422842d585820b5a01cc2c105a9008e0118038806f008c01b42f980520be217bc02905ed0bd601482f4871f0db41c74b438a4a2d0a131c37504c52ed614d8bb495530dec5544acf8c962b3a55ec64915790bae16482ea809b00ac02643a986ea0ea21d3c375074d0eae1ba83aa874b0dd41d240ab805a02aa4f4c1dd13d1055601781548bb70dec2ed4153805e054a0abc02f02ad11ae1bc846a85db0b2417645d986f617622eec37b0bb911be1bc846e88d30de4234446d86f211b2180c2cb06010bf616582fc8bbf0dec2ef42ff85960bfa506c64314192d1e0f08b468da30de43684baf86f20dd45d74bc185261bdc15e4bbf8b6a127c26b4bbd85261be415e4bbb808a2d825dcc6f908b612525dbc2fb09c92c5617d8b14976b1a5c37347318d9617bc0f786c90bde03840fb82838e620a0a5d9c14703d12ec601e8174975f124c4a84bad8a1a144c4cb477d8bda17d42d981f714251dce3c3877c83b321043b940838106076208ec4af02392eae31984e69753029c12149ef89fe19a210ac84113dd080e10a820300d52e9e0c9825e974b065408e47a1866a16fc3d0882f0ff52e8e41f881e9743011405b4b9f88820f8a5cec0a904852e6e31b86e29733102420286e2972f0d9c1b481be96b32d6437181450c6e09025cac63704852e4e016802b015d2e4605183e8969323bc5a44b8f809602da5c6c699032e097a5c5c9c70d412e261498246970f0d741b38616970b193c27c86688997164c265411982322e0e08b863e9703113c2268a1296ff1bdc2e586128fff11f418283d68ec71ffc3b14b7d8b26049c2654b7b8ba21b825bcc37906ea12625bbc6790d491cc6398805e84c70d741d5425d84c618dc12e4b058c9a2c125bac2f106552dce328865311ad2dc647a8901088e23ca177c2c905dd2dbe04e83e490670dec1bb84ea8e431c844194a7f8486090404f8a7e96db026c0574b6b820a10e25b4c4f90a2224f25b3c2730b5e1b2a203c407080a0f8a57fc64d15fd2d9602580b496c70d841ae832693f316bc4fc4b6185220a3c0354b5f849a093c4454b5d8c6a1b7a280c5010a2e13fc45045019126140449e4b5b9506117c3724a3d842e28f25acc6e50dc60dec31b8559048205242ed429f853e0a840354b57814602d25aac7b9103d2d4e022808896a30dec1ba86188cc7187c33184ba89a3141425d861f0cd1132e268862d09952d3e1c385f4969b051c2eb84e6887f12ac2724439887e0cec21c4ad380862b4a59bc4ab166d2d2e10c82bc969321640354b478ab606825a2c19302392d0e31681470b9a139a024c21b009205ea5a0c23d02f52ace3168ab2967f0ebc22183d6967b19e436647898ca219a2387c2d50f1220b438780008f1720743c54b3b8ca2141433446d98292139c36c82409673012c0bd4823904620944044729903a1ca259bc5cb09c92cd62ca86b896670f9c1f483b908d52cc64d2865d11c92cbe10582b6965b) (ReplayFast.packedGroup 6 0x19ca0b5c52711f205ac3988cb4998311044fa4cbf88321a9264fc8ef10b2028c1218b330c6219cc64f88f905fe14e40b588fa997b187c3118b8b971619a24fbc4710de605ac48086550b6a024c05188f316e20bcc1f68c4d13ee0f72645c5b518a92f1632288f08e6308b464288ff0cb614cc47b856d093e14fc44684ef10ae23b425d87dd0fc220fc404873112021bcc64447318b6a19e4398416b990a23fc26984ef0bc223bc42c8c5911e605ac32d8bc50a6623dc338849f0ada1c24379890116e216d433c86c91916210a5e2c4d318b223cc32d8c8511fe13bc477885911d60bcc5e280f901fe041408188f500d60fb41c38a45084a04c424387cf0fa2276c4f184d90c461a925e2c4d318b223cc475885911de17840b584ef17892e6e5cd8242978b0bcc64288ff0ce202d438486f3006623d448083ed070e16d433c8317178a31320b5c6310c86090c1228b61020602d40b580470a853166477885918b218c4317824307ce2d8417f8cbb863e040c05a4c59990a23fc47788590ce22c4c37988f51666240417f842518b10926111814f049132e61c38484973b2f2431184d496670fa41f38b330c7a03d45ce4c999932131a65bc3b3078932be3408cae996b028c4794cb387660f02658c5b517921b3c3408b8c995f1a0c5094cad87ae32ae31384d4995312c431f4ca7878e329600d80b2994710b41e24ca18d061b2264fc8f10146318c2718246993b0b841e34aa1871a2a8264dc5390ce9326601082ea992f0bcc26a4c958a5219ba649c7e90be532462b885ee991f1a3c21686bc991b111c23e4c8b947212ea644c9e111e11fa63f484d4990f13543f887ed0f6a21141eb8625189932163208c838dfe19c2640c24b111931fe10b82be98fb190433849b591de10b44da4c7b8dd21b825f5cbeb189931e6091812b068931de25584e8936b10d44da4a758a6229d263ac0c304cd31ce3d3883698e3078c0f286e098df1bc422d86710c5e0f8a55cc1dd15712e9e1138ba6957304540d0421b84362ae2540c221150131b617a87910f451cd626b84d5026a1cd417a47698f5a1da2635c63d0c620f12634c08d0155319e420836112352b065b08241048605445604bf38ad22fca632c3af1395318e0518a0698c3088c11282c898bf192c16f84cd146318b45184c5d8d92280c2f64c5b8baa1b8262cc67909de14cc29388f711f215b424f8c57963e1a8262aca9f18a728142f74c51989215ec627c9d710721a8a626c657088e1b22625c6a3140a17b25f2c6570f7220fc1eb8be50d9131262bd84ba988f13a42728c4583ca054a50ec57503e62c4250aca1d08f909de2fa85ef071a0e0c50a427584ee09d438d4c35929e30d2621c62709b131062e386930dbd30fe0988240987b1e8c251871498071e1c13f8c03142530ee2918c398966053c27347f984f21b2a2c0c581066a1fe261bc8791242284a61ac86f122a284a619c293048530c62b986a0985f0db41b8847c985b0db41b985ec9857128c25d4c29877218fa4efc27316c21b3422089de984f12bc2674c258ff6114a611c96500260024008880a98431104366482d929220b260ec6470b1e1ae2574cc1d15d1307e2cb85a1183530762c7859b18372574009800900220052574c99712aa1654009800915d109fe140827f0e59306607e8486982f1bb43828992982b0db41b985f298270b34167863e98230db41b88484981f1c14381898c981b1bb438189aa9817167432386c081b3035c06c86cc98130dcc1b886c8980f0b14163821497e31a142258bf0980b1a1413d8c038b721b2a54bca97099d2ff644b8bfc9803211c3d684d497ff1e9c4224bfd8012004c00887c897cf09bc5f34bfb8a4e19ca5fcc53314c52fde2208bf58b6a195436445618ac22fce25084ba97e309f43664bef92c21afc35e85850b2a1a3c49742db85b614742634bed8cae260a5f5ca030bdd2fa634685890d8120b6004882c97cf0afc15c829114a92f6e5ed83e697cb0bc42d784e497c7127c27b84ba97c328e43cc4bdf91a6004c00480110fe92f7651d85ee97b702a423583e297b31a145484bd78956146c2644bd58d0a2f225e9c4e509d207942ee4bd18d922f3e4fb83d6979b076c2ed4bcb87120dfc5c64a918cae2a425e4c6550b6a1b2a17bc71b0f220bda5e3c49f09b12f163cd8844936b00244da4bc38a4e139a4f4c26f0b2e1afa497c009125d273e4b089e9139d2e36222844b14252c8659083ea8e6f060c253873683e307c402881ae95d300443ec4ac98a9e017c40085be95430e0c5094a9587d20f9401883b90776004c1664a8b8a9e29760008755031127a635e86bf0d1a1a3c2d08008939f1af435f868d0d1e168449749b580260044474482d802620b2497c01300221fda389c1810e2524ae0f985f4924f018410f49238ba2139248fc0eb011602aa48dc62b0c6a0f1248bc5d109621572489c62d151508fe04d885b015e08fc022806a921f0a1c13482b514aa027c484490b84160ad2484c221048524161148b8d002122be4578950919b24cc1f98950915f0fbc4a648918c9612b431f488384420a6c52e48738452089c1a14089808e0e8404448718c9626d2436c86d172e06fc1b283c890db0d9c1b183c890d31a6c4178260807b00f40444865888a111c3d487190e861c74251821490c7192c267485f913e))) (q (q (ReplayFast.packedGroup 6 0x29c631a83c8915b19240b588fd10ae239c47685050cd2208451c85610f461c5425184bb097a157c2b882d1115a0f241378a70969316d426b4a69842e08145b0806b1487027c12348eb813602ca027cd2902d623f412688c913da013c3efc50b09e6141447588f911f6012c3ef49ed82d623f432786510c9a23e4479890110b305240518b88809f34a44ef88f502d623f412688c9103623bc42c8669103e1ee441f8a69009e028c5238a4304860894474803f13da2d5a027c16b11fa34a44ef88f5049a232440d8669103e1ee441f88290fae29a433188ff009e03e4240844116e21bb434586e2809f05ac47e8d2913be23d412688c9103619a440f87b9107e29a441387b311de21640278b4903d60864105820511f622b403585710bea0e1c04f8b6511d52d26479816b11fa34a44ef88f5049a232440d866910521f5c4108a39103e1ee433188ff056a0af413786ed0e0622b45b888fb08fa15c41c384bb14fa13041be88eb0c4e23e4168804b07ae14ac5ba404f91e605ac47e8d2913be23d412688c9103619a440f87b9107e20ac41088290fae29a451c875b0cc623fc10b8781056a1bb4381826f12022dc447d88ad08fa15c41be84bb16a6188c0278c4d0bd206ba534cd2913be23d40b588fd049a232440d88ef10b209cc5b08293020601144808b5711e62dc4548862507b2024c057481b82d623f41f983ef11d6347c479466393be23d4694816b11fa10945bf881b0432198a40dc16b11fa277c47a8b7f084a34a440d866391f615b435488370fc227f412688c90cc62eea40dcd2902d623f44ef88f516fe10945a488f90c9e206c29e88eb07e619a4410882913c61f5c35286770cf2240437b824d11922f0414980f90dc611044f5481b82d623f45a488f90c9e109440d883713fa2eec67f481b91de216435486a50abe19e448086f71036184c3c0879514d12eee0b588fd0f1219a447983f31a3e23aa5a4c42502d623f447788590a4a2d2441b89fd0f12093447988c9014605244df8bbb048d2dfe0b588fd1a52142c279850511d623e447d821902d623f402589bf19fd2d2635486a50abe19e45bf890093bf34a40b588fd049a23240828d2f11fe34b44ef850b09e6141447588f911f6012c4df49df820a2e3c4ef4b1f963e29624efc1051a5a277c0b588fd11d623c41f888f301460ecc1f28a47016a11740228b4893bf2ef4480867902d623f432688ef10b22b5433488fb103e2084385883f13c60af465f89de9a5f05ac47e824d119234a4382810511de216469682bd17422d82696c8ef10b2085c102806b1a57027c0584d29911a05ac12788fc9a4f1074222847c9a4b0b441e14d23938e2a7a4e2c9c5097534862eb82950dc1347e02580a30165347604f80b49a3702dc07280b29a33020c05b4d17838e121c240807701c21c6a4e9c64913a507160e481c509ad3456122863d07c9344e28c8d118956343e32384c69a1b17142588bb69a17171425884e69737191c35e4aa985260ae415b8b9b15512cde28c8b369a130bec6314d0788b61bd436f4a9b8c962a6a682c5cb0dbe03d43704d03849e2232680cc4307ad33fe12688c896b7087455585ff16b533f6107861299e7191465b467b8cf615ac3514cdd81f20af2644c7e3153d320666e86a48ed31da426c4a0583c6054a398c40508d505ae0b588c919022814475853f0e612816679888d140a23d43848c88940b281447c85290e61281667d88f7140a1cc2661ca851679281629d8cc311f60e1c64288ff09ea23c42128a0519da24025f0c4b917c20c42674c67d167e33a43524cc3990a23fc29d8535198623ea67dc53514c52c9e33c8b2699f3106c33e86a499ef10842b986a899eb1a94351835708361e8a679c16b04962322678c27301f20ad2502c6790d42281454c4cef8a36298a596c5b5165933b637989e099d700cc05b4ce993c61eea673c4490886284a672c293149a13841204ce3884a2be2670c1f315f1337e2d78c4c82d705ac6444cdd88320f12552c56d1549336e1498aab0bfe2934372863701e629ba66cc6e50d2a11a25cdc0e501d22e6a5e2c6430a6a19ba57ccaf90d5119b6321866c82d72f140b54cd785be0f0a66ac3af089a195c2da82f317a1334e27e85b70be533462b1867b0d45333e2dc85b31425282e50586a4941328243524ccd870e13ec54c4ccb8262136a664c56d0a0e2c4264fca85153d05ae384816a965b2f244ff84da963715b458d8b2d153d316627d82f30b6e324a3bec4fb05e60c5a0b5c6730efa05aa4fbc0a316060fa431e86db04851df605188ef10b21bcc3838b3311f631642718245048e089411182ad16c223a401d80b482d719cc2778c9f190a23fc0b588f90a42149c28d852911f623ac47b888d0ada27dc3be4cc7884a33163508a0908f91df647a838711e6321447f885711ce23b43518c4b162220c441c883b039220fc3d987d70de624045b88a91197211f406b842108361df24fbcc8513ee23fa0b5c707190a23fc0b589f78cf21bcc480416b91f619cc47a816b13ee23aa39cc73900492c6627886550b6a2c625dfc4f1177d2c6e32b85b5163532d636d83e4993f32d464f4cc38ada23da64fc70911ea1c1c47d86f311d60fb447888f30c8a0ecc0518c9f0ce60f9462c8ca7052211ac28d833b080a0bb41e04cb58e0e23ec0b58731978a) (ReplayFast.packedGroup 6 0xdcc6674aa186da2a82655c37119cd316632d8c5897030dc45c04b8d86e22e32636c65b195531961b88c6c952f191c54b40a580160292552c4fd15491c3e160870e96b7183c5ad4c378d063352162c2c518c92b4e4ad8c36948335545204a4995a629225bfc51f16fd334e0f78cd290331bb440c40bf8d3602fa55ac64b1569010e29b80429a9314dc6a4485f8cb2217a699c6f71a652c262558b0894eb191c53a42db89560b6a65ac709196934362918d0c9a27163c6894be98c8e2fa25ebc64317ad307e2c68c1e922f1a4c48b49e98e0627a2491c4b1124524be4b0892e990f00bc64349df8d32277a40ec3651039170e01885c2860300c418042ff80620bfa47ec16b11f9369608a81549b47063c12f4da18932367e202846e9b3b26ac68c8d9b8a7619d26cccd1b0155365e03e804c9b2b163435d4d93870e13ec1884d91849622a26c7c2df078d36361ad83a89b1725d41d989829b13127c27a84ba9b0f099c0758c7490d30f8419441a187da260c6318974817f02fc114800f000a0d1c43481a104c9361627d82f319571ee44ed8cab07b5360e11287f69b03052463b4d7f8b3a07025d8c217176135f61438d7b84420902636c447088a31b2569c53715a52ad616f853715692a5e17484cf152e12b42168435001131de28f8c769af309cc5ec4a998c7a08ec1f54a3b8ae235dc51d8a9885fb00c417e4d778ae217aa597c26f165d35d644f824b11b535ce27d85b516e12a165428bd49ae312cc0a184e6921324244214bc789ea2f1a300c14909d618040bb4d6f8776029c1f54d6d87121212544c4f5093e2a226b5c2d3139535a612280f10481359e33c86c89acb184c30c835f010a0e9a397c72f0fd5358e1ed87ab8f6a1eaa2a8c5b1030a15426b0c01b02e91da632e8769046d1fa63f485ec9abf11042414d5d8cfe354a6adc3c7078a0b4420c84b91ab31f8c3544d57878e0f141b082ec9aab00b401782449aa715b46278d309aa305dc00c817a9a9f04940be4af184462bc2621cc4307b5010e02182e3065535362ba8a9e93f30bec5db89f907c52fae27885b517d5352e36384829a93010c6a3c12902f9351613c8bd89a8715b462a4d418ada32246984d3f8e0e1bfc4d44d3d8e0e267a69dc707130134e637f89769a6f1bfc4c841a183be068269ac287056d34ce14a85cf0dc134c62b685ea9a53196413f872d08961b322f5c49f09e212ea2f4c41901f212022f2c679088e17ac62685e90bca33122f5c8431092278c3eb86a10bd611f2553c56d0cf22a9a5dfc655177d34663798707135532d6383898c98531c1c4b940a5844a0292553c6a1109f19544274a278c8a2c02052cb61014a01aa512c37b06f21b7a484c9e314b1213e2da883113b6213a42fc279046d213e24f84f109ad029605282428ccb14fc26fc04b02f911ee25885c509d911ce427889709be11cc4528b5f014611ec5138041008e2d841238243022e08943e4447b88e622945af80a30cca199c26f889d11320ecc6318aa707ca0bc44508441121222a423d88a30e06229c33c84250d4a20c441f86cd04e6217c12349098766028c1498c2910bf090c08b8631044a329c3e4447b888222a42da847b108e1eb458c84db113e04c44388247080a0a44235447b8d921b3c342827312122232239c4df0cc21bfc38486f30e0e2fe451288a7113a22a444f885f0cf22264322867317f613bc45086550b6a30f4350847308f6317261ec8390f6620c441f84f10b6a2a6423b86c889bf137c65a8c3d114932d64498b5f07e6028c51080b08cd7088c0a7824489bf213c65a8b5f114a289438486f30cd622641d98d191a52281c65383e505fe137c31f840f08d6018407f8d2d809a02d2694cd190766222c37988a90cb21bfc45386790cd61c1c3848d2d078a0f1c20c82d105d2227c42f8d289a5b027405083b31152229c42787c91a5a2a7c42f8cef095e0bfc31f89f5081e11aa696c09d0f9202841d988a9114e19e44278831106e20fc3f08d2d07c60bfc677889f10be0f1c1688ae29a5b22a4220846b0d92103c2da863f0966228268cc3b311161bcc45486ff114e1c2433587071a32028469689f51a5f11ac2028cf29a5b1bcc45486ff114e19e43358707109e0bfc677889f10be0f141e3841905a234a635088370fc22b8a68cc3b3109e281c65383e505fe1104677885f150e05ac11482270f9132d668c863119693466051884f048a321c65fcc63113132d6051863d0446089458182cb194e2262643c4e305fd30f6532889898530914123863d19690c7e18f80b297a3088c1654ab38a5205244198bbb0c5a18c455984e7048a090401881e701e201ac0228d1902f52eee29486729713089404d8244941719e42128a0a960f08945834b7f895604a409082cb09d12dc6179865707da111c64386230c4e2f4250fc703143d2d764b085890b3624ba585c9610b2a161449749ed8a560bec27549df8d221a6c61148ff8d2a30a2456c37706f20dec5ae83ea90af0dac585481b8026004400483490456304a3efc38708f9198e32483c4809f34a40b588fd009e194c4f688c8809f34a44ef88f5009e05ac47e824d1192206c3ef89df11ea23c4211841d0832198c47f816b11fa215c47388ed115a23ec3818b7116eb128461e47df82d61f7c47e4b718c9219a44108a39097612f42af82d10d72)) (q (ReplayFast.packedGroup 6 0x278c36189510dde25a439e896106f20dec59488ef176a378a457c8af060e1cf44b08b850cd225642828de112a91b0e37786c312d122be37789690e7a258445786c38df21b0a512c337115a193c328865312b22534469883381462892377c949060e178439e86c50d3e1bbc3868105106611c44b0864d15d22ebc49984190a222ddc41b89fd0cd20fc46ef4ae9866e0ddc1ba85371bdd20ce4a483070e7a25844aa864d0cf20cdc1268ad519e2234c4ac8ae9106614ac4a683f112651bbe4a486ef1bbf2ba44a646ef8e7a25843268679060e1bbc6ef89591bc22b544aa4de1866e147c41988d30e7a37826efc6ef060e1cf44b08ddf17091bbe1e6873d0dde25826efc3070b6a19e41ba8379103e208441f89e3189a2544248841916ed33c66a083068e7b1cf444bc96919da252239ec89712b21cf44a887090d851cf61bb83791bce0cdc1838d73126614fc39e4897866e0ddc1bd852909ca18b43394337866e225a419c337112e05244194c2385e60f5a60fc337112e05242948832978f0a4c3734b918ae6109c3544b218aea1a8a512c37706f20dec59043eb86ee0de41f54337866e28925bcc38d01fa12125a8c965087f1c14361433f86f20dec34586e6866f2d44183833f066e2de44b287090de6254421d8969084a19e45bb8831106e20fc3f0824b11a62e444a68c4d0b6a256421f89550a12372c692894897230ddc1bc8b9096f31bfc5a8495d822a054a21fc51b087d0c1e183895d0e0e2d464f08948919b024c1ee48af86ee0de4457430792ba2334183837506f62d4430a48af9bca22ba5a8c21916a22582574c37706f227d2466c961060e25741ba837b144a225c292853d0432256430b864f0dee1c2c381896912a223344b2882115b3278c59343eb81460faa512c24f12c1287e1bb837b0c6613b24f7c447152233c424046fb88620dd41bc84908657278c21286a0860f0cac4b0824f060d1bbe45786c3820a2de2195c95d06562b6c4aa460b8c862b62195c95d06820cdc25b832b0b561bec63e432b860e05642af895d06ee0cfc1bd8c1f1846182c362832b12b21484272849d1bbd0cae2af832b0c170de41bd89690dde1b94125829311a50cae33c8c4f17c50c1e4ae8897060e258429d8a6512910c1e4ae832b067e307c6118897060e164c4aa855f0d8637ac4ac8a7d0fc220dc30546c39bd6256436186a30c0320dc3f08a7c860f2574195859312aa0cfc60f8c23112e083c2af837506f604c445686010c3213bc292853d12b224cc36186a3093e20c441b89db0fc227f45e384b9060e19a2361c6770cf228944b4460192ba180c44b88ad0d861c2c30048ad8c9e194c45646c39042278c4ae832b067e307c611855f0c171bdc54f89688657225c4ae8ae9143e258419586c28c031cf44f7432b86820cdc38185ab0dee25a4326870312ca1c2c301860b0abe0ddc1ba8a9f106e27f44f7804b0656131430049ef919a0934456c9590292234a300c6f712d21c2c326837702fa012c466824d12b2180446946c3943e258457481310abe25741bb834106ea0de419b837b043227bc30c89550b5613bc292853d12b224cc24f86c30c9e23bc53e87dd13ae276c26c82f3049a253446980a3115a0fac4b483ad0d0a18a250fc95d06ea0dec29d8df1143e259221fc37706f610fa6f8c341066e1a7c67d85aa95d325741a0833715d225942d585311bd625642af821913de1c1c37b870b12c225a454f883713fa193c1bb837502ee2334262804b065537be16f832695d3257419f834115d237ac4ac849f0abe0ddc1ba837b143e13bc29e853b1266258432784bb1472208412688d31292318c4a68ded87e219a26f5c52510651b0e2af8deb0c0e14f429d89610c9e29f451c8821119a09ac3614deb86ea0dec50f4b51849e225a4f7c53104322d42466c933119a27ba6f4c2f31bcf25346f2c9f51291378e12688d29bc309344b04ddf92d219e41bb8375112e1a8c41b87e1097612fc28782d1064e24ca39ec04b0e792f762b88d7709e22f725d6c8a3175a269a6e1cdc30bd537561778dd49bbb2d7c12588e09bb714246e18be2973f276c41f8b1917ea0bc45cf4b4582862d126ecc1bf0abe12ea6ebc999134e15b44d64dd586620ca429383008f4b048c2cf87a49ba719e45484dd18b16167c0094dcf9b9e37444ca84fd132d374627b8509133d373e44f88a309e222826e6cdcd0a12145449d4dcd932e143c49f4dcb8ada1302591c6bb06ce1af201ac03516453726216843517bd371e0fb81ef171937163488be90d82166c5ef4dc38b6a2f726e0c6371a6536fe17488349b7b18641af86129b77271c52c4db98af61d626dbc5850d7d36d64fe866883a31b340e886c89b670a240cd825e9b63160c2644daf831e06e26d6c58517bd36ae2c286ba9b5300ac22d849901022a0a5b7c3bb16dd1a76609834506861a72589c6451625369e27584e50c6612cc5268d2102a5319e2cf84ce968b089c259811f1689277e63389de9ad719144bb4c238b32161c6114d17832e161c2e2855c99cf192c51884c698cb0b7c51841d583aa30f6324842d0d712196603886498071964601423f8caa30f2005c00b047d16b61618c64817f002c05f45a58b4a0cf42d6486586e22192601cc09180509de60a827699b7304468b460f8c1e336a66ac2c11ad52f2e1b88bca999f) (ReplayFast.packedGroup 6 0x19644d5431f8ce2190418f89e112f219d427786591912236a18fc9b10cb2238a018c7090de620cc54a8b310146256401882ff06ee18c418f437784860ddc477804701690c7e38486f30146256418f867290671c1c6fb88331a32196446f8df5185120ce6fb86f3106618c43228e0701460ddc05848339bee33bc37986ff0e1219cc5fd84ef0a5237ec643883311b219644c94833906619646c84c878de61c240518959190e091c716c2ad016138ae1e3801b1aad20ce30e88db084a15b451988329c4f028c5404dfb936219644718df512ed37de6fb8d190cae34ea6fbc6f30dfe389c6778dfb0c8a37da714c047016d37ee30e867309de38a432b8dfb133938a64c3897d191320cc2b68c889c4f26c432b898499fb149467e4599918616642c3892e9c4b1644711c583125d388634a84610dbd1bee1d986fa9c3f04a409087f694ef191c0938a769c3b167c2c5892e900302c405b80a1008a01aa3ecc0090022004c3ec445388a60006000880098f71a2c63d49bf843626fa70dc149053e01ac31d8e198bae170a70bc63d1939385604386129bbf0f344ba8d8b078e25d46c582e91bbd245e5ae8917125d384e0a784e8853f355414f88b494f7050453d4e1188b61bc405186710c5e0f92448c89119c9383e4b583ed1269383601d80b69c17355414f82410486054404f806a9c13011c0354c5398a61a8a703c9790cb22352598cb310caa196446e4083807e052412382451aa2020c0574a498a3e2922702c03f0165380e294853f05fd3806346868f19c937fe4f18b769bfb19241e344e395ca138c5814dfb8ada313e62788329beb028c3228df514c937e64f08df792f2195c4b54df58766318c65384e317a22b9254aca950caa195c4bf4bab8b9614945d545c389da170c2734d078a4a172c2754bab9756341a6f9c5d1096213b26f8c58d125d37be376868b155137666ec864f0ca225fa6ecc9830cb626826a8c63b029213a46a88bd090330ecc28f84ab0c962b346f788e310aa1bb4345881914ce18fc5ef8461082e21cc6ec4def82920a4c6f28240941f1a2c32486ed076620642558a67141e18fc497826b08c2105c6ecc6e301da37626f5c693112137a621a8da89bcf379c4cb850b127d379e2888505127537960a48bd118ed378e0a2806a9bc333942664ddf96c218fa5e8c22517a12f9e3498be69bb3023c0604dd18012004400987ee9b53004400480131019360e28e887105f62d8c21d45178a2e143449d4d17801204b21c8c39108f934363288b73183e2602678c01100261f6a672c2e905ca0d24640c01100260b2260fc6f70b96293260cc011002600243ed4a678c9610d42cd8a6697cf174452648338c3e20ca5edc4af0c7d283e324868b0dda1af4507842d16b92f5632486bd164610b44974bc78b96341a547c221151d2ed617083c2975f004c3e24b618446360a5adc5170a2624fa5a8c595072a1842599c23b09d12ba6315863119c92aa65548a4c805f00b40178246952b2a544d24ac18e121bcc4c94aab81262a660988a9784e6091a54ac65b130d2a0e087815294ff172c2734a5591aa19744b84a3d947a2952534c61d13c6320251ec65d1479295646e865f12fd290646f865f130128f632d88d6944b08a440649e7824e12ac4f34043808636a250fc043147925a60218dd092cb010c54b4961808629a240dc0431035029602180a492b3010c599460f8086183a4aac04316b525460218ac08437010c10d494d80862f9a004c043001100460218010920b010c482400b8086002a4a4c04314a924ce0218a948027010c009490f8086243a477c04316c1020e0218082853f010c14f48d380862a0a45ac04314fd080e0218202915f010c52048ad80862aaa145c043051501ae021806a912f12ac2c98a9a906715b425d47c19afa23f239ec01b05d91bee1e286ef885a10d449746c38102021c0bd443f914233ec4ca440f9a1a148c17d89f516c6101449743eb881e18fa1bdc4b10d32345a1bcc52714c90dde156824286eb187c2b8834f8a1212ea1a0cbdb080a0f1219fc97f19e625c219bc481069e1212183c9a10a76267a021c043060e258444b86550cb2256460f88d2860f2894021c9490d8625940218705066d010e39e896106ee010c4a68c631bc5010e39e8961060e254402183ef1676255457489330a2219a219bc6c30df625920d3ca391aed010e0218961112e1b0c4b28641103e276c19b830706ee0de437f8c9512b22f1433789550a7e2c646f4893280cf0bcc6c940438086019c4b482931bc501a61c68c1880cf010c139881f107e0cdc183806900ce1b1419f894d034e23bc1518bd512b2052441941a7834e010a19fc33f0d862d4219fc04304e6207c41f895117b223bc0d3c2871bc5010e6f183070d86259419f896906f625642da84f9103e20fc4ed80430262135c3118bf50d86259419f8969034e2534223843f12a1069e1bb837901462a641214043860e1b0c4b2833f12d20cdc1bd89590b6a13e457888211472207c1bb806906820dd46be82470482069c049863d044a1f043778955008624cc1f5894d07e23612377c6c312ca0cdc183849f1aee22d4105812504de376400b817486f70cdc1bb837b0292090431d84ec8d871bbc36188ae8ddf1bbc4b4873d12c20cdc1bc837b115a193c329895911a6287c5e346c39042)))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc2e582190a4a359415e8295100101fe018865304920b745b98313111621fc46785c311b623641f9807f11c618742b686a3106e1f844fe84d08b8700c4329824905ba2dcc189888b10aa147c2558b4d063a2002124c5c305ba216412448198146091a124c5c306260b74051829304860924318863d044a21a444c46eb862a01cc01b45c380fe0c4c16e80310ca218744c2889b02920a4c0218af1005e090404d809f1c3620cc31d86370f1e1fbc0818bb11aa2170c686897d003a13bc2d7856d16a60df4625407f8062194c03f82dd16e60c4c445887f119e236437588df070e14441f988550d161a7c30f861d0dda348418e888704e60a5c1468a1f11920afc13788ab1032236c2b884bb0fba1f940ec87d704ae033c0648486903300c4329831311160b745b9881911a9221e3c08aa90dc51bae42a868b0b9614943758d05043636f47108dad0c2521fe17d804b0a562c54491832f06b62f7c2308ac280ff0b743458313006219443768293183e1974690802f04de0c7415e8833043e01fc5ab889a90d3028c6318ca705951e3e318863b029229246f246fb84de28b232ec293005e37ba1eac64b14a90b7601886510c9a2c14443898701460b7418fc31d02a22912189c24f0061068e0a48083034631da16ec0310c9a19444c38b05048b028c05841a397a20912021c149048d00c6018887f07aa010c6ec89a10caa19744d788e10526028c12182470c6e088c3718c7102aa119c3c0806a80870f54018887f034626b464389af0086040c08280ff063a234c4c785d71a420c7c37286330c6e18d434b8695125e11a44a888fd05ba269c4568dbd0a4a299a16ec441084a03e4594883b0fae120c1be838712820bec52d84ed013a02b40a6886905ba1fda17cc9ed0579010e0188c87135e010c3c78c6f12e9010e3c78031190e26bc1ea8313052e0be402189a685f321fc45686fa808700c44ba80b7006221fc64389af0626234c3c781a3135a0f540218045131e0be445249ed915a119c372431387aa00c464389af0f1e0af443f83130162028450f8a668f1f00c464389af034626b41ea887f0c3a260c32f88e105260af441988a513da269c3c78dd71332142462749ed983e22b431b809f14dd1e3e255878e906705244b0478f8062321c4d789830cbe2384149887f1066026c36c89ed016d1bee2e585191c42184c6de8e22863f1a4c5bd41a387aa00c464481a311c2197c4c1868b10fe25d46c586490df6174425886e10dbe18fc146831f013a0f8411581171be50c7e3458d21063d068e018887f19120f543458d21063a068c60f83130f1d068e0d18a0e9553119c0354a0f8062238432f8983191225d45078a679bba229248bc57700a606ba0d1c03119121a2c1ea8d2110fe0a4c5f38c1f1552253415e826b034632ec04d86d912ea299c1748abd122d32ee1238149043e01fc0574c89806226bc643c0310cb2238432b8983014602c443f810311de20ca598c21d0c350f56018861d07aa268432a89af0dee1bb44d389ad1662354c4cc4b3180620f544d08655135e19744708dd90526028c12186370c6218ec6ef4a3d829225840bd49ed813e010401d82fd1c1601ac11d85d709d90f560188a3d0dda26b437b89a70df2263c43f861f0c3a25d41ea89991bae2cc418988e118de040c07f806b084a175c35088370fc2092c452814713da250428384ba98df00c41898c6f114a0ecc43f80b70162200401f804b013a175c14a81470fee355c259862b09da0f843734c6f80622cce0ac8ddc966300c44cc8975134e21fc30f89830cbe2384598810301fe382c70d86310c7a22942848d5a966300c44c1865f11c21e3e4ba82931066026c36c80b7007e010400d803b05fa151c5188b331c150f560188975147a1bb44d686f7134e1be44c7887f0c3a192c1ea83b3084a1e3c07c810301fe0ab403585d70d4a20ec3eb8a691b0625041c3848308821b9c3498ce5078d29a634a84610dcd1e3e0188a3d0dda26b437c898f09561bdc4d3887f05f2229428f8b4d10010c4e14980a310650be601883b3079a192c269887f10fa249405b80b1078e00cc04e82d105be0ba4164894102120e1c28a8a690f320c4c17c87110f1d0f56018897507aa260a36ccb610fee053c12043d5947a00c432f88e1052612ac37689ad0dee269c37c898f10fe20cc04f8b3107aa229428f86d9143e3542598c64b0206382c31e8b6114ab0ba41e343d58062197c470887f18de2cc44a0838707da2954461890f11fa1094594883710761e6c3eb847d07aa2b9e6758ae69663192c5984c6f8c9600c428a894116630b7c05b83c7008e18f47054a9585d204ac4314a558c3a287251ec031135e196447086571306028c716883390fe091c0a8831f81620c7608180ff00d500c6018831f1066295433a810512aa28f422d8c6f09320c7417f49558ce2190c3158631020a19d467682931c222ef46aa8243149a09040b4895503b6027c2a185db02aa01ac1cf833d000e011c6ea4a5580620c7c4198ced0ce219d4318862b14aa0a4c6aa8243149a090437180a3013e0794234806b068e040c2ed860f057920ce54a8b31014619c433a86310c5e35541218b0311de32ec17f431f8cea14a418f883319da2ba646a895984962262419c67115d219d218fcdf9141a19c433a86310c5e1484271831f11be) (ReplayFast.packedGroup 6 0xd1c2d541c78d921b3c0e38cae9cff10945544e7d828200325cbc531172d2abe2928aae9cf71bfc4614e798af62b7a6cccd99016538660a38e189cef043c0898240995b194417984ff09b11fce2c8861a8f871f0c3f98cac9bf3162c6fc4ba9844a2ea273ac56d12dd37c62d08df097ab19246ca8bd49cb3339472c4d078292341a6d5c12102ed364e3248dab17a9240e1b385a885870b0c16089031b262472739c57b1b1139c63508623069d39be6d48585131939b614d824094db29b42cd8d109cd7156c0f085da9cd30d240088c128e6f04cc39b4883910603bc20884689c3b38744614e678aa6156c0de4ab98ab62ae2732cc090cf2258a731c18314a50bae1b282ea993332642644e079c0e1b226f6c50b1bd9103e20789a09cc319e44ea4d838d0a02e412b4b059b062c1272fccef05fd39763468d14960b2c1472dc229059515ae2bf856b0f5139662c884c69caf1a6c31f4e558d363392729c54b1ca3129426a42d785ae1d043e54e4f876e355a1a0c64507660d044fa43f987f20ebc1eb4b1f8af62c7a6d8c4ad1b61393629b8c5e9c97192c72389f10fed392629e821b1431391e17483c296832d0405a4e458b6a13ec26a4e438956146458484c70626390601082c89c7f16d433c89db0fda201442285ef0be62fd42b1857307162e026fdc83f03a136b62ca8dac9b8b00fc05b4c878096321a6e1c4f7093e12f43f186a4805300a401384d89a03028c4c2491985820b1c48c85050979304e0048013182529de28f8a768e9f1d3c17a4c2f83e634022a8c5650aa121fe091887e8f4b192c3d24391985e0e42674c41b19d12c6e27d8b1a965b19545964d0189ee370a17cc6f705f12e7632a8b9c96eb196c6804869858e2dd2041c3b310d1000e00180828347147c0d149558e1225526c2c65b1b0928ee3238dc48aa31a1c2a8420d89e228ea006c00d041909b61368dfa85ef00a417b4a898cb62a224f3c51913cd225e28c889683430fcc0d047a5895e1e92675c15919d534562188d149c7b19145dd4d0586ca34124aec1dd12b929de2558a769c7701140ba40a9805a02a40354baf802200245d74e3985820b1c25c4a039812280c60a4e37818a024271ac019016d38ce1be83289c632f245d18b849c5f13fc28188a49c5b0b0c16384d49c4716d42788d429c372964709c57b0fc63622708c1dd15b938262ba8c8a9b8715c46e1460194b215ec30042eb803e0baa5cbc5930c352e1e1dd80a707c927965cb8369170e07844f247b1858e0b0425f891887231c7c5c687b10721381e2d786149bff14a433a47a1983a1e846894dfb8b1a065c0dd4df9895a13226fbc5a10d811a0e34184450d992ab65568a649a1b18d434d86991a192e762da89db107e2e72651c649076a328a6f9cdff108537be46e88df11ae35cc467485f8126217a6f4c37306e21b3a6f2c5b517b9378e0948de29b5f049408f87f483ff07fc6d74de382421fd26efc56d0a12377635087e30981340642488470f6a1eb46804dd58c8a33cc1e382df05fe27d41f380f30e6134061f6850305e634026dac44707da1f7a6d2c2d10abe13026c8c44116dd03b612f80ed04c9363e1b185a69b0712cc1138b04979712045e584869adb10b46724d5b87e6224a6aac7ad09b5348636786cd0d06333a076c0ed01850ef611483bc946b28d4010832c9a2b10b46f44d0d99ca0f22682c01f05d933ae28089a10a062502622c4e909ca043c6224cbb9aae00841e3487f8c8e21fa3cec79d104d32a61f7897494f714ec53d4c8990622c9a5bfc66917462fd2399c4ff05e61cca524ca490cd129ae0a4851f16fe29aa466c04b0a7a086c55888cc990f00fc6ab4c7180960b7c29b832c94f7086c0bd48cd9432292a399c7330cd10216025853714f60cbc19682e31496318404d80b5010a22ba399c8cd103d18a6399862898df19144b64a45895a1572466c7b9119a2912627c0d31971307e25e8bed875a28425f3c3a1065d2f1e6b9896a977322e44588d7311812ec604d8a289757037c1ec4b7b8c6201f25b9c49f09ee31225a6c2df0a5e0c9a03ec0a3016602c403e88ae962b2b644214b058d22192431f4aff8c96363a565c7a70eed2b0e31e8bd116052aa639086a4841b047c0ba81ff041a01aa54ccb8117e929be6b9897294ab1c443a58096948b20fc5224a498fae20a2522c7b913b60f5c31286270d9a2a6426c4a2d84e6090a18ac2f30629209616688248b8708942e14a0f805e378c12349ed9b6a21124e6c37f08f9248e110825f0482234e0ee8da4910f00ac704487f8b3a309a42cc0c904ad215640f86688f2703f46b6474f8f261d3a17bc36f05ed1e861b08d130b1e0bac0108b088da31a4435d465383a21e8436445c38776029c04886d11add13463468ca8862712cc709407f97da26ba018c0310cc201fc6ec864f0ca623740518aff0526090c318863d044a088c434897085bb028c63182ff0493012c059407f8062194c16e831300fe09245b9888b10aa116c43f84d10df204145dc849906ba0ea4031880089a3116c2e585250dea2f1c5d589cd0dca18d40f18acb00d5092603f82dd04920524268845b01463452268c24900fe0b7414986f900861e04017809f1c35092603f831305ba00c4328889b0146116c1f283b3113101fe18982dd0062194c1248b731116215443f807f11be)) (q (ReplayFast.packedGroup 6 0x23720c9c00b133e00c44b883371346064c47c867f19ae36720c9c337134625c43258b93078a192c31c863d076a0edc1d985c3117e09a40768193032e1f6c60c8ce50256319a2e1c97f06021094005899f1ca6093c41b88a113fa31c45b487888a9b15d42fa85ed03da19f46688a9f0d5210843c38c24866f093c45089710016267c0188877049a237416e830112fe0fbc638893d16d20e1c33488290f3e0cdc0198045063223bc168883511690cde16e830118e224f443b83c31c8e02dc1728c6119e2040c15388b4860f09bc605430590ee028c4e88a51148e0c7405280af007e1f6a0d9cccf038e17ba06fc2bf0572084414540898aea3382005c00b11420224383824f1341022600588a112e2093c4f089a0801702242f0800b13420c1c33a400b8016093446e408980162374383824d1341002e43b800b11de0a3c18e804501be24f4044804881bf002c14989a5050e23e4342887711de01b413985e10062255c43a80df09de0c1c1f98669103e076441f82551d06037456486ca81bf002c43b88ef008a0a3c18e82191681022611e80ae8017178443b81fd134a002c06f89a1060e2daa005c8770432002c25b804b0a7a05f450c8a3f063a0ad40d98089060906ce0d9801d025d0c1643b831d1a3a01aa0fec2190dee2f043c0831d1b820a7a06fc00b127a142c33082ff034208b410c85e10062255c48e88750cd2207c4158821105207643dc883f0eb628e44f187d712e20b744bf84470f2607f447c80df0cf2268c381826b1a69037e2238793152231340e8828301f6037c24289b9066e160432983050a9907f60ac85e10062255c43a8b290d0a2fc474189a3189a1c7c02f8703165e200c3b288bf0b7e07f42a581850355002e4ca860b114214c433688dd043236ac43b85c311f20a1c507817d147e04a418e87db001625c2507c03f008a1f6c04d8a0f10b625c2305c24f1bf5170e4ca85310cda237410c8dab10ee170c01f80450fb623bc1128a008b872654298866d11ba182c4d08def134608645948b6d127a0fcc17f887708e2094c4ec86f7134a20ec3eb8831107e36ac33f8425027a05f4138812913de1f6c2e1897e96db36ac43b804b1a9228fc3ed831d16d92766298821913b2012c09e8a3f04e20c7415f49d98a6208646b282710b262df45cb812706b627641d3466d8bc209344d08d3d0cd937be6f78dfb95b626826f7c877049a093c46e88a1043214c46ea8dab0fb6351e01f8d469b5705046d54dd58e06086404d8a47063a0af44e888ee9b4f14bc54d467d8cfa106c3504da18aea24aa50bc685142d2a4e14686970df22a4a6cec93d16d20fcc73f443d880a10f26c9c2bf05720a4450f4d8384fa360a4f9c25713e61a8a686c69b0d323062678cd0d17d2328c6784d0d8606336617683c2997b29944b84c4987da0e2423e4c278cf22ddc6fd8830980325a46134bef93c628e473c4bcf863a02ba575ca3913c62baa4e3c9c70d512e4e3258d0c96eb32f425d4179809614ac0bc4afb89562bea00fc01f06ca0bba5b9c0310d0a0852589c5251aa22c3a1ddc3bb013a0f9a574c4251ca528ae1498a0090f721ec5b949558c922fbc6c9868d0ddd23ee15f82b702060a2a389cc010da6189c5e743778d0a095c52980b90e2500be6ce837711f600bc56d896e805f1c1c64d8a2b12f22ba41498e8d005e0bf4589895516d6183c5e080ff063a34cc2e78cd896d71c1c33a4b138e0e14842e58da6945722643838c9b14562afe12588d494571c1c44c893518fa28aa519c103057d28ae2878977145628cc45b49099212374a519c7070cea14844b8849f163d28ae4bb86c5042628ac3838e8d12d63a844b68105157e0af45c983a311dd28ae10987071d1a2dac15e828f052210e451583a31b4123ee38389e090f715ec51943799aae0f1c0028e8a86ef25cc5ba837916ea191443d88fb13c20ecc64e8def01462b0c1bb48fb930233b44d588a316ea2c4c223899f0caa191443d824b11be19c45328d3f09de14cc59e89971086127c51c89e318923a6c46082d110820f0c20c8a5711f6243c14382b312452c4e589898c96eb3a744f089a916ea37546fa8def91be092c4514dd5935232d467689ab1d4234ea5baccb50e1224fc67689ab1146267c6ea8d3b088e374c5ba8843026204dc4f18def1afa2ca447d4dd594ca0ecc6ea85429b3b3a7c67689e11a7e1c2465a8d9d1a7629941d98e03140e0f8c0508d2e9b3b33b46ce8ea1962a374a74fcc291b3625ca4eeca8913ba3622600cc010da5359615b82bf063a079c6b24e9d8dfe278274dcdcb097a127c4cf4c8185c20b646404e998d26316a74bc8370fc217aa74ace4d0a6e31c4566812105953a4e47187578496229a0c5c03903161d5c3c64e9199460d261a480130012004441243558afa06bc1aa84c0826b16dc09a84da8ff31a143fc4e8f83be1572071c44901720f743de80e29d1b19c433a862f0a4214e417f8b029cab1a6472a4e8b80363662729c5750d511ebe3c587ae9ca30e8430c4581888e0f721abc6a30d4a0d5c72985809b4718ac31882891b45037613e825701ba1b32411c8230cd11b4613586d08b6316c47284e89806219a2743c5051b95096e12d81df033d3a1651c88210fba20fc4ed8b1917ea0f4c3344e8384f609540e586ca9d030cec1a385a6995f1a4435e46cf8676) (ReplayFast.packedGroup 6 0x22b2145c02b051501ae015806a976709344d34b9983ae054a5c9c24d11bd27de4fb867096eb050c27546eb85e61baa5b6ce7512e52a5e22580d90901170e0f985ee805b0bcc27f85b51b0a024c54b8b9c805700ac01680b289a7134c2e14b6989a62f325a2c4d31cd5002e70c800a95f72bec005417982f2002a589cb1300152abe557800a94ff29fc00542c389a60b0a5a1cd07001529b6536800a960b2c140054ac5958a002a5a0ce4300152cde6b8800a961f2c3c0054b219776002a584cd81001529de53b800a8f431e840054ae189a633aa491c4d3124529ae535800a95af31140054acf9a12002a335c66b00151346268800a906720cc0054ac99c16002a55dc4d31bb127ee4fd800a8f1f1e3c0054ab39aa2002a550ccfd0015279e4f3800a937f26fc00540438086002a18fc31f001529e653c800a8db31b6400544e389c6002a189c3130015000e001800a947b28f400541a38346002a531cdf50015296e71e800a91a7134c4694a2d9786002a507cdff0015225e44b800a941b134c6e7437b86f6002a4fccb45001526e64fc800a936731dc005447b88f6002a4d2cab30015268e5db800a93432f4c005499f9a22002a4cacbfb0015262e685800a92ff2c2400549719a26002a4abcc9500152546677800a927b2cdc005491d97ca002a48dcc47001523e64a8800a85b70b6c00548dd97ae002a45fcc3b0015228661c800a90ef2d0c00548759766002a280c4d30a01205655d800a8fb72b3c005479995c2002a3b7ca5b001505360a6800a82a305440054147828e002a0a1c1430015053e0a7800a85f70bec00545cd8b9a002a270c4e10015175e2eb800a8ba3174400545c58b8a002a2e9c5d3001512ce259800a82930524005454389a6150a28dc51b00151496292800a8a3f147c00545298a52002a295c52b0015149e293800a8a3b147400545238a46002a3b2c4d31029055626981548bb7134c2ed415789a6055a276c4ed001513ae275800a89cf139c00544e989d2002a272c4e50015176626985d88b97172c00544b18962002a255c4ab00150c0626983008bbf134c2ef454189a6150217fc4d305fd146628c800a8a431484005454589a61512398ca0d001519f62c186108a9b0864298861a88731c1435f419389de0b4417684b90a56127c005c971001626840c989e08017002c4c58105049a237412788a110ee02c405b809b008a00fc3ed88ef15e10c1613588fb0572085c14542dd8cfe2c820c9c00b0e12262a005c2dd11ba093412589a11142002c5138970801725c449e82ff05ba237412689a10326002c64289a283270b7446e824d134233b40c9847112fe27d450380a10e61002e16e88dd049a268467689a50cf21a7c005899f070e092c4508193083200c41f684471b6a33143e7855f0ada15d441f8995117e285c093867d11f10b760c984190016267c0188957123a21dc21c89a1049e228418289a312e20b74180897f07de1d94638893d16d20e1c33488211052209c4f187d70f66295c243854d11f203e448788be8ecb0fbc005899f032610644ca89b30ada2cec4108a3916e90c1643b84391342093c4508305127a1dbc025819308e21e644d282930dda1d945cc8469106b03fc68e47998872268443b824f11420c1449e876f12fe0fbc180800b133e064c20c8031123a21d42238799012625c421a842d18e230644ca85491676207c41487b9107e1f5c1ec847d090218941d780fb03a22a823ccc8770872268412788a10096291c5e7476f8096028c5ab8a4706390c1621c89a1049e2284005899f03261064018838707e6144433488290fae11f42208765134a111c182897e8ecb1a2c14986ed0dc510fe04d8d8688731984116800b133e255c48e8c85134610e4450843f0ada32f429f89710eca09443e8876f13c6214221cc00b02b210e42778a631b9d10e62388c8503261e6432284388f3311c464289a30f320c0c0c984190016267c43a86710ce61bcc29989a5132a19e46ef856d0d420b4441b87e1185610e41e3870f076a0d2c21d47998016267c49e838702b2064c20c8089117e170c47c8a5710761f5c4b88765927a0bfc0c984190016267c6768c630eca269214cc26f0d22243c14c831c8ecb36d44bf467d841609a40c9847110ee07040dd83690876063c686840b063a2b5c48588151c760a2a038c071090d19b609584ce89530a1c110825e867f0e340fb85f4866f20ec3f28e70863309bc6ca4193832626844b88645078a0eb431e833f066e00c44f08ced0dfe26944d1831919120c9622387b9107e0f646e9809314590c660c989a1006225c432283c513c21bfc4d18ced134a19e453284ef075a0f0c16889f119e60cdc005899f12ae24746cc8033064a006c49e87db070e042418c87970f3208544f18cd11cc212a467a45c39afa2a04143822104d2234c04d8adc866f25c419b893d0326268443b83c3176a191467983c513e218f416686710ce60c9405b8d99063a0ab40a58240866f064c4d083ed067d064e4b8800b032626cc4ca83371346192465b85c312fd071e1c38d271b6a111c21184850f2603ec66781c70be5182e06984848b8700c4005899f032626cc1f78669104228e44ca8337134619241e1891b05a213042af85710d8209bc45f43378016267c2b684250d5220dc4fe824f0f122284126897f060a))) (q (q (ReplayFast.packedGroup 6 0x1a8c4e4862311ea31146564c9598c625b260bc24f03fa227252fca5f196a2c4a52fc8bb14be262460b8643018a15d43398cfb12a213bc44e8c8b83e6322a4fbc6431cbe27da622c131044239b252fcc171176311c46c8c451272141c06285750cf2350454f8837107225b43f087b314ca296c5318ae3113a0bf46d0830d14bd31166228993158219c454686750c5622742938a4d03e62f762d78bdc988b03146a0852718892c4e4f0896c8093052410c804911de2c4a638c2df0c9631c4592830098b7051c69a4c4798b634dc62385e1196a366a62dcd3718b6311a63bc4af059d316e62d8c6199f6262262dc0c5131a2d4c6a08c179326303e676896c96a7296c4b64b2b8cf21b2a55ac4ab0c7d297e0f9856d17de314c62887510b5e127463b8160944b32544c8c0ff11591ace17d83ba8d63172c36f40c5932225b465180c48953149465e8b128323192468a83c4818b03144c8896d18c2263c0c883cf849e22721b2c2df12e10b9e31e8223044a0f5440642af8136030a0ccc68d096217142ae4191931e00c468481911b5233945e982e706ca0d6c4c48b2b1272142c1688bbb0332293c1e98a39136e297a0ccc83311f2040c5a941919a1219244c7868d033212c412688d910660524157819109a208945dd8bcf1ac10abe31e8cf3174223e20cccd091176263c0cc8d3711b1066634682d10c9200c41e9897b079e0efc3588d2f03321acc60b8c0f10aa2ad44c482af1aee3a14254868511e921564bd8939136e00b2157c3bf006226246438d771d0a02dc342831d033623d20ccc3bf0d6234bc34686490da21aec47a8855190e289405b80b3063a0abc04d814503322f3c0ba4855877e12b41ea8bbb0c7d00b60168854944b0efc1e9897b05a200c44c48c87016e293c18e82a7055e051462d81e9132617243428e8513191ac632485890aa6155c35786b7190e00ac68d831d143e0a3c0a281e8879f0f4c4bd868d067a19240188cef079e157c2c485530aae262424f8d770fba28e441086b10d7a2934135899311ea1a1451246b189f200c460b86b10cd212a467888f4879f13e44bd868d0c9200c436086b904d6305c47a8685079e19a440f8821005a28e449c8d771a2534de126898e9a6b0c744004d099a12263a697c4ff09e624e4689cab5131134460818ba09a1334245954d0d8a4a1c0c10c85850b8a184a685ce6306ed34266fe8d078c7a33cc05b8cfd808a33d647788b499e718f418e8103051e22d2677cc0f1cde1ae2605c14115e2258414788ef14320c7403d808116a52cd618e80b482f31c0c59a40c5932225b43248c6104de33ac44e80c51a2a05e431a868f1b5216841e4820b06ca070408f89f1179d05e6675889d018a345413786490d7a1b0460b85a11b5205e4092811f13e220320bcc98f19d6227401881791657093446c41798c9209bc36085a10abe302c1058cef131a263c14c88f50d0a2af44c482d1144a05240bc8175007e0bb2512c50507a6127c4bd8e85097109b62598191844618fa062cceb113a082c137833d0d1a1634062819704da06fc092811f144a203402a826501162742062c58d0d1a192413786c1068e33ac44e820b131e093446c8191121623bc1488045018a39f45958175047a02ca595c125101a08945d8419184160c740818191037606fc0928b2a87a7347c17f8c62879f25ec4db8ab51312127c1e78bf51086211c3ae87ad07a22c621e7c49f079e0f4c3ae87eb163133c6342883f16e60f3c5fa4cef84de1924381859713d2397435d4ceb849e263a670c28b04c132f610c88ef008a05ec11e89d0992b31e415b828f0639322613588fa990323bc15e41fd852607f263cc2b9057e08744774c77826213b2155c2ab1486287a016c9db0b6a13e41798ccb005928961138a2498df05240bc4c67813e01aa630c96d1a6e2782623c24b1139069e0d387ea988b31bc3394b67829e22845b3824095a720fc5cf8527137218b44ca46e994ca27844f58e0313ea028437487091a5d1ba63228a651c0633ec4fa89e107661bc4374846119e60f1c6ab82e708751c4e342827b0b7a1c4a4e6c973012627ac3228b21130219c469f8d19139a32d24f5ca651c06281a4e6ca27088e195433c8093127e0bcc1f689eb107e074436485bb139927ae3e789eb01f202c24e6c42507da111c5058ea1164e33a406b80fd10762b4c3eb89cc98871ee44ed8c429877110422389f5130130e61598e110639309606f88fb01fe252260dc21716a516960d485a498330ecc31f4c13805e269a5fdc31d16a60a2c4854be5886a10b460d402b8056364a182c02b06090a66015829881bf00ac06f41fd805607f24ecc02b13b12f5e0158dd497a700ac6404bcf8056390247dc02b11f52f360158c12978700ac7244b4180562d02042c02b010929ee0158a7a904b00ac41248cd80562332419c02b10650c76015831c900300ac40049bf805626fa18fc02b063d0be601582f8947b00ac51e41a38056068a50fc02b143d1a76015869c92c300ac4b0460f8056183a5ddc02b18c12ede0158c7891f300ac47c421b8056086a4a6c02b129920be015882e90e700ac439494980562522164c02b05910b3e01582ce868700ac1a14a4b8056292a1a2c02b06890b3601582cc867300ac19c490f8056243a477c02b11dd22d601588b4840700ac10148ad8056) (ReplayFast.packedGroup 6 0x1fa4126856d11a2258c14c826f11da19744b3868517e9016e02d8169849e225202dc3f512b600c427c82e713b6207c3f6884506e2016c29b893107fa0094082816912ce39945fa8705060a178e34288ec87fb0fcc5c24169866604145de816912c1016e01883f512b6016c199c24d11a1016e27c82e70fda21141b9836f06da016c0f58c9280b7241c199805b00b221841b88dab1a8e1e1404d8225148e30cc18e89671cca2fd4690868504e623b413582b487eb0dcc1b78031049e2254298824d11a208640fe8dab12ce351c3c28bd71cca211c3d682e709ba13fc0988b3912610d0610c8b3885cf0dbc1b984d4827b13944d0855314f103161348c24804b0d040128707162500961a0813d113a092c46c8025131a0b9c081831d11de25b44f08ac1018a23d46be84d302a10b9e4c683f5068204f444e824b11b2009448788f50996264c1fe896d018b03141a0867f027a227412588d9006224544378a6509de178c4c48bf90a3624e417f85b518c625ec17982e7048204c459684db04f61fac3f68e3f13c621140fb8cd117222a62173c13d113a092c17388d88bc713bc062867f006200940d4894f122a21bc2b68e611a8220c441b852703b220fc3f089391d06372c2b08c2b14ba335405d825887fb03141a0813d113a092c46c83f50996264c012890f11ea19fc4c68031122a21bc13988ef00da25b453284ef07fa26247308d41106220dc531852703b220fc3f0897b12723a0c59e8dcb0ac20b4c5c043fd827a22741a0824b11b2299427788ef00da09cc062867f00622fe428d893905fe19ec5e48c630ae6158c4258843108e25ec3b989e30f5a0bcc12b8b77026a0ff405c8c3489971bcc14982bc87eb04f444e824b11b200944a480ff1a550d0609e8ceb113904f61fa8025027a047c092880d04c7026c52389d1014904f6012820b027a263c3328263131a0c5629d8b6a84c70fd409e898f134a0bfc4b689e119da0d0440e897a827b0fd401280c50d3e198410586a51312049c39d8263027a05d40bb80450a6223bc38682bc827b098c4c983f5004a082c3528989024e1cec4878031029225b472683d3127213fc42a898d0b2604f2131c3f5004a082c3528989024e00c40628263129e24540fe898d099623d433f896d1c9a192c49c85110cd22aa440f88211052109c20f89db13c61e7c3518cd10abe1e8c57d878b07a60b544bd831505e600cc18881750bc6332a39dc31d028a2bcc52344cb8526082c26546a5806203141fa8263004a082c39d86a5131a19a441089e30f6e264c14989d50cfe23d4265c26904422a3c48788fb09961eba3dbc98d1cc20312352c3f50e7600941058031018a098c0fe89930cf219a441089e312da1a9420c84a91a4a00c41fa873b04c619a44108a39149d1ebe61c8e6c87eb236469b8b5318c2303c4c98b13018a350465a426392da0fd44c7824d11b21ebc1e989b70602012c41a804b11d6009473e88cd101a0b845da8d1104c60ca23d7c7af182e26da3d7c14901462c1c5288e0510190fd64b689e1196a1ebc4b6864516421984062894f122a20744bd83f5076633ec3db898910a220c45608679173d20763228b21144e24e40628cfb13122c6c56047af818a15b4630473b89de13cc2858b4312710c5649c84ff12f626dc18a44cb81362a3a1c7c53d09bd04f6107864b027a14c46d88045099605dc40e8aef03790d361a680390f5e0e3a30ec61d0c462714334467b818a09cc1498287132623d45428a9e8aff14dc576456b810202da0ebc1d71505113e29589b8879f040c47c408597de2082012c8bb018a311c46c8a5f131e02144c98a2b004a26241e78601008627444774025988e236404288bb14be263c4c98a2b004a01ce07f80b0804b22ec52f898f188e021401288d9188a22ec6238a5f131e021401288d9132628ac0398249113901ce00780051176297c4c78c47010a00946568159025a317c4b64025896e23644c98a2b149a23644c982ff192a24e446c80c50062253c48a886f12f626dc399844d006213fc334882113c619ec54f857f0f461e2c2b5873b10521e7c227881f004a0bcc63685bd00e62e02515c0c50062253c48a886f0126026c04f80a312f628ac3008989188a24e44db84ff05e61ccc334844d103e20844148c6d13c61e7c2dd85bd153e15fc3d18b810f1601ce16a8072988b3114656c537079d31161e78a1f1b5635244064a2b814628ac1e78c178a562d0e0258a3c945725ec062803112720bf4441898916120f3a441cdbb1bd9021652f898f188e236404288830136027c1e78a2b168626245848c1714d52d0e0628a2b168626340a48031052620cc6be8b0f11ea2acc33f852b136e2b525a1cb43137e305e02582fc9107021462388d914be220c4c74a4d83460f3a515c0a31107093c44e82930085021652f8c4711b23114042898f1a3e0f3a042cc4711b20c046228a5f131e031445d8a2b010a20dc4418575182d220e62388d90526031435189c90cee23d452686e3044239b455c8882810b021460bcc17131902163f0824f1aee021444e4a2b818a1bdc4c68575049e227451588370fc235dc042c085131128ae1498af1018a272447a8221151e39b414f8a2b187238344064c4594be263c62388d9018a22ec018893905fe13fc60b898d0aea32544bd89b70cd2207c41089db13c6)) (q (ReplayFast.packedGroup 6 0x16402f472b80b21caa3d1c0590f451c6e02c871a8f5f1ebc4ba824f104521861cb848c90471ebc4118898801f0014007812c904721843d789750f5e2034411812902420ce431b8a01112b3444477486f829227ea430c7af0d1e1a3441648578a22224a411c8230ff12156121809b0db1208e41187af12ea214637f8bc490471ebc347868d105a1ebc31986470b36215c267835b049e203444c8665103b18dc67a481980ca249a406c24d11a91fe63d7879d0c8e320a3f4c40d0f8709346e447b78026345a3d7c68d0d1e3394420479d92ea1e161278898882b111c5fa440d944a31e21f5c40d07d5104e20984150c7d1dc62db81ed0be51d8e30c816709d51d7e08280b08e93101420683c08e6714742558a9a8e270bec1f1443388663102386c3710d791c2e03588ad0b9a1862384c105091906ce61681b28e0b195439940e381f6038a380c65b0e250ab61568c38866f15b419b46fd8cfe27ca37cc6851d05037634280dc8deb0cec72c46f18cb61f0a352c65b184504d627e81348b03195c2c0467b8caa39121a0c53d068119960818c1a8bc719643fc457f8cb2285a24dc70719351266031831c892f14c45be447188e21c3221dc471087510de2388436874f11c41d343ab88e20eaa1d2c471074911ae238846a88d311c4234446d88e211b2012c4990049124e2498024892b125c0124491892a0092247c4910049123624d8024820f041c01241018202009222ac455004910ae21580248917123c012442988520092082c10500491226245802488bf12340124399873200921d1c3a300490e7e1cf8024873b0e74012445d8912009222dc45d0049116622f802488af1164012443988ae0092219c45b00490e5e1cb8024885f10bc0124431886600921c9c39300490ff637a802486e71c2c0124371886200921b7c70100490db6384802486671be401242e78dfa009216dc6f1004905a6382802480b71714563405980b6257c02c816883f3162454d41918c8e166c16d405980b6257c02c833280bb09ac381821911f5016602c805d182e24c20adc6350d1a0642069c2fb09d101764a3805d0abe016c4af815b0a22034c0128031185a20244fe8669049a0fc4468894b020a091202ec05b12be056c28880d3004a017444a805900620b9c1b6896303f230b44b388071012278c4fe89c90cd223b41f88a9312950db61b8837306da1c1451789d312ce19dc62e42e786de254c28f864b05ce29e4459857512c61c1470089d286df15c42b688b312c609bc218843885cf192c0938afa82b7017444a895b00b6257c02c82e681a7017444a805b12be016401880d302b6256c173c219049a12a4468415b87e60dc41b6851105ce19a42af881f105220fc3eb8e65181211f433b8685083223b413586650d81034e02d895f07e60dbc1b6803101a60b440ad895b0a2215fc334415b92ce016c4af805d112a01640ad850b07fa254a0adc0d305a2016c4af83f306de0db40ad857f8f3a0c421fec4ab155e0cca069c96700ba2254181805b12be0164018894701a6254c28f84ab0c962b342668a790242157c3c282e712b624f42e58ab70b220bf400886f71c410b9e1f98511104630b2069c05b12be142c0ad88290fae016c4af83f301a5056e02d895f07e63a2202ec05b049e257a02dc05d00b2016c4ad852114ca251a02dc05b112a0164018895112a615b4284815b03f30dc41b9836d0cf2317202dc05914b6251a02cc05b12be01640adc3fd12cd01660ad895300b6257c1b7803100b223441258895062a256c58c87eb0fda28e44228d7711660dc41b98d6712c637a437f8273165d01660ad8953093e016c4af837106e600c402c889509ee0b9c3f688451ace01762bf896280b3016c4af822d02b6254c02e805906de056418a825112b61dc42788b190ec61fac4ed8a39100a35dc0fc8c1482b7016c4af837306de00c433d889515b6256c27e86a512c60ff44b386790bc6280c423815b1aa91a9602d895f0aff1bfc2bf467b80b633ec4af45e38d3e39922bfc9e1128d0ff6676894687eb1bcc33a40d386e20db423e80d31821016e1fa896700b6127c4a98627093a00c4127824d112a23440fe829312b62bc42f18b590f020a7c31882250f0a04a42bf893107fa0094082845f143e2ef21fec4f906e20dcc1b783fd07e6207c3dc89db1846136c4a581311031178e127889507ea259c12688d103fa256c27c805b0c4e00c437c80250bc6252c1e989468bc70dc41b783ef0f122d541eb43f580b6129c311803107ea302442388450f5a27f4127824d112a234433d895b0bc62e144b18705004a0ff41f789311a3e252a33dc70b004a1c0c4b18b1518110fd602d849f12a6129c3118031049e093444a88d107ea258c7328843108e278c3d685e312b614c410c8d471b561e1404d86a3148e157c18e861b057a0a1c47783a313b1178e02e805906e20dcc1b7836d09f2317450184db0aea025c0fc87490ebd0fd612688d1049e225402d849f12a6129c311849d120e0174430837306de00c41fa895b09f2302442387ad14aa136a1faca750a622f5c2c78121179e343a02dc37106e600c402d895309e60b9c3f6884507ea256c127824d112a234410c81fd12ce399436487031912178a332c649128d0fd6018805b12a613cc17387eb147235dc45987ed108a0dc41b9836f06da) (ReplayFast.packedGroup 6 0x15a443287150f261c6a3bcc7790f1d1e66082802b02de0514330800b024215044c78ba111dd1de60a28377001500f626582a50f1e0514330800b05fe0684049802b025215040fe85e1024a318c0b28799130e26744638779081a00f467982a7197618c412047798c9e30346f689b1104228e4739403d801607f40158129133a127c1798125118e24b42f08145003a05bc277864f02b20af413988ef050e01b401e890106fa1ebc41987fb0d0e06142b482551b12275c3bc47fb85e61e8c3c387290ff600dc18b8797188631b40e785c090670b4c2be8be08f5f1a241d78d628f33002c0a2802b0252049417f8c6306ee25f445c86011a0219246838cba8f1f041405b44cb805624d439d878f0f8a04a4265478f80560484265473b81360a92265c02b02ca2e2426587c5112a2bc2265c02b02ca002c0a286610a8207f44a2893b024a22c430089430c921c0c20684cb048223bc1538e0c899700ac31e8cba828b002c0a2878f099624d467689e119f6251437f87071276250c6a0893e899700ac005804b1a3e14fc5138bf9060228d2152ca47166905160a280a309950516265809f060600ac005873b016e04146798103063a23bc0a2878f19f629ec45a86310ce232ec37982a512d51e3e39d80b7020623bc2658cf3013600ac45a8af10c622f3c1e389748e7700ac00c804502e223bc39d8b6111691cee339863111691c5e6b98d411309132e523831d015e0da60158163008a23bc12342a594de25e2015c4cb054a00ac057414980ae0da44ec402b8056132c0a4804502ce320218fc66917462f62152c02b028a052438b402b8292132c015831f143e0a945214717813e08f43c0806a8997270439d44a989520af20a4c149028a0aaa254cd1d143d0aae18e8d1118ce02c20a4c149055633f40ba423b86e6269a0d1c40508d105260a481a302ea1cec11d80ae8347052441a8a1e829305240b3896082930894111803f008a23bc02587c5001618c439d81490e2e2f044c78b61129e0ddc0d14149808a23bc39d82bd044a088c01f8031044223a402587c500160bfc00a84fb02921f3419986ed099606844058b6107a719fc73f4149844a012c111803f0f8a002c0a481a38fde0f4c40b41498b6a13ec0188b7105e60db45b083f10cd2252c40f400b829220cc00581750f3200fc02288f90c6218f41128223190e205a005c833001601140b88ab311f1002e0058043820602da005c8f911de18ec318863d044a088c0218bcf013e028c035800b016e028c51e852909de1ebc41984a9182e04141e381a31c1e00c44ba8669103e20844148827107e28e43eb87b3123225e47078867126a071c4b5431f82ea1cec0228c808347068c68888f88347068c17e8b0910660524318863d044a088c00a803f02ea32ec4b941a381460c7c12240a996121ebc43781a30f1e2c3c17e804503ce02a2501c3c30ad636321a9c649196d0d461a9835106210b361db82cc8e1b192438649f39b4a1ae2069c4b30286034a4eec3a30515276619d8397092a03d423749d38e1612524e5c37113e127161048525028e05da4e0c205063926e6255851f159a2dd41a1407580ea12024dbc4ab0991269641387b310521f5c41f81c693431fe460e499387de14445248db480eb01d423e498f86e6041415e498d87e619a21fac52707e926260bd895f828e257a4bdcac10ce925b61b98a2292cf041c080806b0b9a051c4fd48dd841614d409381bb02ee1d9446e496386da037a05ec22919c202f4035495f863a02da4adc3f30a162aa224ccb5701461264457494f929e33d24a9c64906e21ae24a7c223044a1f321a6c7b313ae13041a685f4929716d44ed8c6d173a2aac26d47af8346026c53546c7898e0d6c30846b188721ac2307c10108b6009220fc4310d710dde1f884470e090dd641f81d90cf215c40f98509143a31446dc837517e630ac1aa8c550c4e01bc06e8ccf06ee168c20f86c7080517fe50f82bc8b4702ec46841df85fa1392073c0e703bd14e619d83470b45080e10186168a5b0404083806a8a432e8c364449b8f5e307221bc6511bd90c5621b8db6826f018c1d3402f8e0e00bc2908674805f0c5444c8abf062a17840178273026e22b410482f9813e090c123822302a904de3838e8d12d6126c2f0802f04e604dc4bc82bd01f204147078447141631f44bb413796d614b44b7853b1132252c45b8539126a148438385e1129e0c740178273057a17fc30782f918f623544b58977026e15ec4ee494f8e0e253a4a5c53b11321c1c109894b129f34cc315867092970c742658abe83bf077c03549478436186206fc26901be0adc083828a8d331ff42df437b895617146d88ab70b061a642ae837b001e04445e74939820a0912385c373020e040438549318c9636c46f04927876a10a4438467d8b8a19f203dc07b02e91c4e1d98712922b1e2c3d1490796be012c46c48f5832a16340dd48ed885e10a45ef48d9996e27c46cc48518e2a1c6a3fcc7af10a21fe202cc0591a15071e02c81c686af01641ab437780b20dda468c059139521a602c88688507016414148cd80b2270245dc05919a922ce02c8d28913b016465842c580b20b1239ac0590e6909d602c827484ff016413f482380b2284a19ac05906691c6602c87188f0f01643c347a980b21ea238fc0590e3d1cb602c872c80bf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0e1d386c300c602040abca1902ad27067018a648aa312942a849618a222632224c4491755126605186310486126402388ee929f1084618494d84f2294a4a5c4a702662d223d0c7f90f4119b6336832492032534192413d895604f246ec55f0aea237419248f78126213a479ca0908f90bbe177846891d315b45a748c784260c920bcc43502f12316134832488db230423688c388d6101465b48c181fe03cc05848bd84d2368a45bc8b7063a0a5410282b683bb2d1c0cf81dd09cd22e61378324916f0ae415f8297143d22d6160891505a910063dc83af042a100435248b1997e226a455c00b18c6226a1fdc3ff07f611f244ac445194107360e6809691131a1412b8e630b4521be70a83a6909f02c46cb80b2906b233c0058892903b07d4551480b8a0a13023fec6490c6a1a343478bd307911fee0a381748fdf33fc47e47cd82de2382182c9c106091f1e0458adc8f8b051c59c447588ea17b23d7c3b7076602aa3ccc2df0a3a29e23bfc0fd01f62332219c3fd0865089e25782270c7d1de625584cd099e14642d4470d940612322e0c6490e1a1afc31a868d1b1e0f02192c5c111560934192473b8bde1cec2f647598c3a2b523a7c7f9173514ee3fc853a8e8f0c744438b5681cb039403544cb8766132a0efc54703bd1cee03b88cc8cbb088c5ed45e582d21c32247c441088e0dc41b7839d091d034e29580d28b830c94127800b111114ee3238ab489970bec3b784cb13e9135e3228994899703cc23543938cf217945f54325916e0c944f088c2864b230c1928ced118d0c9626b88c10a76230c1c98324895319e44ea88390f6620c441f89db0ada16d432a849f1c4633346268bf103ee1cd2192c36d0cf21b14444832509521f7455288bd14ca0db4322853305fe132c4fa8a07196e03cc203846a89531b14322883f09521702192c88912a2299445e85270ada22c41c383250b83092c455432594ca149c4588951117a00c433c864514c622e422383ed198a10641e283c30c7a0eb416883250fba2b8a29dce7b1189135e38388c28953231c2da8489189a22e21c9c8c309520e4c46344a98952230c26b8535117a14fc29d8e0309de170445b85d986da27822e0c8c10b6a1954458838717723214462856d0cf222dc6608c5c87271bcc1c944d79186299445b44cb8e0e1bcc5dc88c68953230c52d88b68913028c63183b305fe329c1f28bd115fa2b9424c81e301ea221a1c9c9e1116d0dd67308831107a20dc3ad87e106e90e3e2dd81850e8e1dcc529436986e614b415e43618e062552190c84f1cc10bbe1a385da80f7049c03d82db84de35fa155c4f5163d0a9654282dc853f09c415b42639cce1772086c1830219073e37e80cd0eb106c608380b682e3083c1c7416f828a22920b6c1071741059605d80b9104500ae022802a825f03e465c411f835204ba088cae91309036e16d86708057041c057401f807e353a005c01f0056002c0b88c0a801700ac00f816d06d202b402288ef056a028c04d809302c6008403580190096002c0a2864f0fde0d143e284ff05e60fc4334881f18da16bc0f481b11afa069201ec3a30919007e00f8a3f055500861488a42803f002c0a2802b02ca00f468f853d0a6e0c04010801f11d6036c19481111a2223bc1d58af1067104460058d1f06020ca44758105073e0e4c47784a909122bc41208345068618c41a440db91d614dc29e802b02ca05bc27782d1179e2eec08481110f1e036c1498af081b705144758d1f0606002c327822d02b22e3c081831d103a23bc0e18a4703d216bc2ec83471b0e036c4ce897d11ee1a141f789ed1899036e327849f149e1f7451c89db1042135426b8669012e0fbc3a7401f801600ac0a2803d1a3e14f429b802102ca25ac4b9896f023e04145b280db013e2eec190801f05de199419d8361053e11bc249411f828a00ac00581cf103e208441f8a3914fa34c42b88977116e0a6408f826f11e2205c32e809b12f235e412340db801600ac0a2803d1a3e14f429b8021060213bc0828b6501360ca440b839f0226047c14f80db12f100861808021024a05244b5897312de22dc6bb8a391042073c0fec105171d073e3308ca9167505265da878f1a220ca41ae83aa81b70c044b9896f116e16d42b88d770fc2202471985ec807b00ac0a286610016132c01e826301b604a42a082a503fa028c4bc896b06ee1e3a06dc02b028a05940b786610016205c089811f02422b942a0896b03fa25e41bb8105131e0dcc47783a30292199201ec4cb00160bfc015816502de05143308c630e7600f43bc879907e2036c1a187cd03fa0a4c2a08015048e35f4093809f11d21f1c0e786ed170a202c41089e305b9073e14981fd16b20af4234810481b7051400582ff18c61cec3cc84ef0cc200ac084811f024215042f081fd110a24b4463899d039e036c48041cf805605946be40db8016127c0a283f105e6193c116815901b61f745278a7d05a615a415288d101261eba06dc49f05e607644ed8a8909aa073c04b874d0efe1ff42e08687030a095412c80db05091e660a286610056002c3f78987024207f42a04779807a1cec00582ff18c6132c27781450c9e1984015877910d624443f78109023e048445c854112fa18044c2805d11e61a143cc81a10cd2207c410882903b220fc51c87d70df2360c5278a7d05a6) (ReplayFast.packedGroup 6 0xc741478201056d0ee61f383e90772230423544218416258a0e0c3d5193a0f1c65d8d050381106e01784b7093e06cc4b5897916da111c5438a6b11a906ce25b8dcd1c1e0b1c30f867f12e6219c49a896b12f22db47308387088e20c441c8b11198a076441f87b303ee108420d80dd03650f3e2b689d50fc60d3a128c507112505162b68251106e1f840a2434b8b4208841e742518ce20db433089c911fa088447c810315d216820a2c67309de15b425d84a3096e1ec41168661028a0d2c42687110eda09421a5c67309de15b425d84a30c3e12746e582d1096e1ec42b086710de60db434f8adf106220e441d8425107e1ecc3eb834b070e23a416985ed039207dc2d7885d10ce25e438a88bb1b8e1c6c34180d709052176338836d14c60f0c1e382fd0c7a0ed41db84ed11f210ec0a781031c1a0ce21a5c2d110ba24d4387864506960f1c1e183b5087529ae4ca863111f21fce0818e28826f04dc30a47ab82461eaa1cbc3970fe5297e1b9842908aa32dc248852d13ea0bfc43b470789be339a017c707005d29764f089788a97002c46b45038a06325a0bdc49f09ee00a41798a8909aa04cc2a582c482af055c0bd402f93c200ba52ac85300162132451c1b9114529462988db0949b31342f188d694832b4c4b54a2b8dfe250a192c05503790c663468318834f069c192492b92560c92093c1270649084e109832483bb28ac192401f803e0c920d4c1a903b917060d485c080f701ec1924a3783523a0214fc1a9053d1de60d4877884c7098c192417182e20c9216dc2db064927964f283248407080c19249f99bee0c924b1c9630649037e06f832493d32a54192481983522062062c0c50649279e5fd83248f6f06a43db400f8352003a4e7c9f906490c6618c832485330a641924897912e0c92269c4d3064927365508324920706a448148bd917a0c9212dc1a904b51b3e0d486ce85b30b641924969972e0c924a4cbd5064907fe0ff8324921f37c4192490b9bf20c9224bc4970649241e0d48ab8920b29dc19248f59b5e0c9243fc87f064922de4f3832490db25a419247eb974e0c923d2c7a5064902fe0d480be8df72cbc19246e9976e0c92359c90506491a0648583248ccf252419245ab93d20c922d4c9cf0649169e43683248b43243c192459f835228da0c6c18d06490806100832480af06a402b4197832e0c920cac195064916760d485a8836f06dc192458d8b1a0c922c5c58b0649165e0d485aa8b0f06a42d3420b84160c92096c1a90259087e0d4821e833f06a40cf41bd837a0c920dfc1bf064914de2cf8324896b168419241a5835206920ddc1bb064907060e0832484e306a413844778b0e0c921eec59706490dae2ce8324836b06d41924125824a0c92095c12b0649083e1078324842308441924321850e248a0dcc32103722eca182c1e70bb50b6625a8ba483730dac68c8a2f060a26041b68447001629044e68a5b060206e416c8831127e1ee417983ed07b90dae4f08a2e8643002c46f40e384ea038c38d43058c8a2c04374426f804a12441ae83a88493027405841b99a7e2c9c68c41a78ff21bea0c9c1a7177d063e03280ff100105260c78324827f0c1464440d382ea05dc0258540812f1acc17d804b0a56034c04b400d87de0fcc126824f0e9a235c46a88cf16be012c00682fb0a56034c35980979562292a006c3f307de093c126874d16be233c02588d511ae0ecc0068c9d176a0b841ea862b0c92106405b80b31a36236c471831d143e025c192812502ea05c409881e503c6237c0a4832107c21b9c47240978af6356453e400d87e60fbc127824d0e9a235c46a88cf16be012c33382490142027450f87f51786286446f853711b6025c472800d1aee1f8441b8ae911c6192437688b7120e372405b831d054e3a62006c74d119e012c192800d027e0c745c74097919e287c3fa8a190a6e236c5e188df0212232c46b8097064a36bc00681310eca0c845df88e30fd6192413788f5147206e40dd8dc906d6157c0c98cb2812f16d40188d77041a37943ee838308ee07b44ed883f0d92025c44a86810f451d3600588991136224c56784990911025e3c8874d05ea025c26d4a498c9a16d427c8310948f247c055806119c1290e652884e947f0e74297861a9257013400d8a31152920ce16683c68f57300419247a186fe20ca39ac7ab07ad1b1e0f98c908b5b0b34112863e8b2715c44954307860e0c922c8c4f9088e1a145bf455b9a4e208a016c511006200b21ccc39909190216042898c8a4314642c886c689bf164c19241c98bea07242f644a58742011c19843118a4219a2093c537024e137a09ac4fd0b6a0e1c1c68383088e112c39a84a5171a16b409a42bb85aa0c42134c68d0aa6156c35d863104bd084e10982690575126e4b886470f42126a51ecbe700d51e866b687a0946b087430a4a2f805e25ca515c27304f20adc13488fc944f09e44844a25873a1c22489c6790af61a9a207c40f12251c2e1b9870b0c36125422b88ac9317192c7128a7913163392091c1230649288e57f8cd70c7a0edc1da83671799285e009800900220b2a509c97514130ed457f453f89660b3a1d5c3cd06021c1c1b686f31a7e26c46b9897712860b6629f8b1d00960b641978d110755280e24f8bff17e927b60f98e0893b3049c19243938ada0e4a4ebc6191b7a)) (q (ReplayFast.packedGroup 6 0x6cc03e88d4809b13bc017897310ce12a44b780278c8619c200ccbc71269005e33a84ef005e25cc0628575153e20dc3f080171132322c0134017805e25cc5e285291aee25ba00ac14b002a005c67d8c29001623540ac803110ce00bc33c896f16da2c9c41888371072276c41f87e10f660064590862d009a14a449a83870a0e17b42d7807189ca139c62d82fc809b2c84317862d0096113c4b58c4d0b5e257c51640198b6a13c424f8bf51aee26f4225873a802f052c00a86611852005c47e8899004e006459388370fc22a945fc896e804f2264018890d10ce00bc33c895112de2db42848b27106220dc01387b9107e1f8449a84bb0a4e265424e86270c6218bc569896b088e374c62682730b5e139417883df0126090c55f4027870e14240188831106e20e441d883f0fc21ecc3eb856109820acc47482d3118a07ac6e38b3d04e60ad407c84250905005e00a8c29002e009c6ae8cfb12dd009e0a580151852009c49a8387005e005c00588d50cf214a44a88b2112de2db4316850719922a1c62581eb0882111c2d7896b09ca2cdc4c48b6f007e0b2a013c015005e005c00588d50062052c6148679004e2544590896f16da18bc7308a871062111c52040278296002c46a82791aba0a94093896e802f005444c801712de25445fc8019802a22640a58c29126a0bfc6b9896b0772028c55f40178296005461488670cf2142412584a9079e235420d8a6b16f6051200ac02f029619e43308645084a005400b88a31826006426b849f004e23f45bb883116e62fb46e1402789ae127c01788a309ee08fc0a58b1f004e134c46f4019805e006446f8027805e092c4514019805e12dc49f8879124208fc212814b14ca150c53182fd0062260461d801915b21f4200cc3ed045a19e4624848101ae2ddc613883105061c7c38d81d9107e200c62680c90b7e1c540c38258802f0054322814b004e135c0a2823f0296009c53284ef0ada19e421286a1106e1f8471c883b0fae20e43d984d7002e03e40268db5070e23a46258483090e112c222813508e6226a00bc23f0296009c53284ef0cf210942b686a110761f5c41c87b3106e1f843cd864508da20c400b80310ada38e441f84d70cf201346da838711d2312c0e481eb056a09cc59e8683089604d4426889b003227d423988cd05e201c418b4135849613040fb885305a6333a026c8930496233a00bc02f047e052c0138a6509de19e4212856d0d4220e43d988370fc220c441f84d70c8a0ac40268017016101362b68a11098100662b68679070e312c2d98db51136213471c84c103ea11cc1698b8d0fbd005e0a580270cf218e41d987af05fa019403080b7009a001c00c801702a613b42d78263189a1b1c44d4015847e191409a8a65002a0bd42938bf9091235d217ac02f14ca08fc17a854314c635d217ac14b0cf2254417f89f508820bd200ac3b30c8a00bc330814b1826265c4a88bf907aa122417f88df13ea0eec13c88c1002a23f4235869b044d04d6017823f029604d4195899712a212e417482df127e0fb4179839311ee160225cc951005e12e45fc893e8973111c32283ed07261a9423ac3ad078d10561bf882287272b643dd432b82961094593814b106220ec41f87d7082a36d44a884d7127504d633c8d3b113625f44a8813505eb2c545fa413592a213f42da865510d6244433c82f5084a1a84418883913b61ecc09a85ec85eb21ac48885730ac6371c59384fd0b6a1954418883913b61ecc09a85f2847f00bc0a58679001606e452d86550b6a009c212823f0aea2c9c418883f082a1b242208277149a25f43f788c511b909de4e089f4847f19e43508a5b005e06e432288390f66333467d8b011275009e2da86550cf215b424f84f1004e12e43ee87e1107e20dc40486c908ea1a82013c32b09e2127c2b685b50caa19e416084250d422a9c4188839107608fc01389db107e1ecc3eb8393152e13543648bc9112a17b413b82f508f21e4466d432b8ada19e4666832b100d052e0a58885135e00bc4d5824b115225e453289e111ca296c29a8ac1136226745568425125b3a5c35448e5910a3a744d74885849a052a3e3c64b05be3a541db83c6864b024c05842e78eca0c920aec64105ce19c20a5c15d1152002c472411d8296063408e42b383e615d453a415d849e26bc0ae8a7b13610576472824f135e1f1c4ce864302ba1094560867082bb221412789af005e26ac2ba88e502ba23140b582b314ad221635482b3906e1e6c12789af11ca05743e3899d0c8625e44f08bf912a22514244898705e600bc4d58ac105660fb457347c7805e1f1c4d5415d935e00bc4d58a85136205744ce87c78ada25e432289e11582109435488370fc22a9426b814482bb26bc52e89af150a05744bc406787da019a0aec643136200bc4d58159006224b44428ac1084a25443e384fd02d6295c33f8831106e20e441d89db0f361ecc3eb8bf9091225144c3838707da0bcc3be847d19a601a42d8815d195615cc5884a85935e29ee74e897894ef0e042f9491783e6245a53ac515169d29be0f281748f8f08841438d7d1502234c3e3825c84b7046c12d4a2582d2254a20ac6790829258e285898c90bb1934602476f87661dba093c20b024d1f8e10882b48d97193433c85af0b9a1b2c13983688edb14fc272461f86e628921f4c8b91202) (ReplayFast.packedGroup 6 0x260c1da85e102b20cb419782df0742266423184e509d618b4319863b09660b3c47c89f111c225740a982610816078c513826711f9118e33c840f8b5e2c5462642fb85f61c4c20789a308c617344438a3c827b052c14f824f0122269c28489990c9613bc16f813d05f6260c22387990abe1f6c1fb89ad0cf205645098e1d084a003c54f8831107620fc3eb8c4d049616bc2f388e11142120c3fb80f91c690fde14f8091049e19241fb89a70a12266416f84b90f310fde14f824f012219241fb824b0c7a238464e8b6087ef1924127829f09de024438189551172143c0bc826b049623841fb84b1194624ba1fbc64907ee18fa287c9550d5a1ff21fbc3b5161639a42e28199114206a2130c9990cf2111c470892507ee09842b38579162a194a130c679084a1a84418883f1a8a374c47e8273118a1fac1308c9d105d138e34f8367087512e655e8b5c853f13bc53240918122093c00a80a7928214544d34091849e135c32584ef02b200bc57084ab053e26dc53c82e90122171467284e31776104c053812317620b22053c159001e04b45a0810f15ca0bf2048c4b90c9629e417282e9136e12ac27284e705fa043c09b83b3059204b45dd80a7118e306430a8e55074e018471b80a70766024225cc64b14f20ba44db84ab06e6075c30988c7025a043c27341d786e6192c53c85cd0b8a14b467284290e160e8c0358457092102462098090826f075c09b8a82862725742ae429f849e135c0178ae10956192c2778e25053e17e425c84cd06260ed4255864b09ca18fc29382fc8973192c26283ea853f093c26b802f1c4a0ed457084ab0972192c277829f05fa143c31f85278812192c65b450f849e135c325831307d70ed41e34313849e135c1748bbb16650a7e0178e25076a137c255869f0c96056427284e90bfa0c4c2628ad7090a0fac11c829e87d70ed431f840907910c4e25584e50bf616bc0178e25076a157c0a586790d3e192c26682e909c62eec24283130c7e0fac47e869d081235bc4c189d3189a210c4f189c889c700bc59944d79b9a00bc4a0850f133112e625c864b049e13bc26b8515128228ac33744d7934e34fc33744b9849e13bc0178ae1135a1c0c1b789710b1e126c17285c510de19f2254c24d11c512261d08a34890b088472b432b92a6166c2c4832a8797002c00d831d0206054447c863b0c7a13b427483d50bae173400a85468037383405b88f9003618c41e54481849a093c41a42e38c9610bc568418985c619b2076c25504ae062405d80ec88e710a44ba445588aa1242236c5cd0c2506960d281e886df00bc1b7897506de113e126844b849e111644c800b11a90dbe651836e8863060c0c288d081cb0904121815101c9106e0c181330c51056e0ad8952875714b4400436f86de0eac218800b049e106a218c5850d1a289440644218b0a06644ae847a883716143468a2511310f7e2e48e8e8773041415f43ab86de16143468a25005e25d20b2c25504ae06040b2439383d633721bcc6310c6e1ae21b7c37906de10c4082886086f30cac41643358b2a09341278dad00162ff2195c3710c920d2218fc24d1b5907fe4068974824b04940ff431793c6275445142f5914a0b2e01788a285670bcc62142b185ba144439042ab8b5e1392152c09b109d09de1d98afe84cb0b7c49387aa84c722b44c7423f87de0c7a0d9c6b10295064e0e88698830f229c00588e281db0cd43aa404d928635cc4c24015802a32140a58193030e013433085d9047e009c23680ed11fa098c1e683b307ca34040d942638d0a00bc4d483871252220428784b7060600c44c282fd0e2e111c1f6824b11c6098c05880b7012638ac1d683d90f7e1ee43de87b30f9e21140e34263888e03e418e8103090a054447c87cf0c7620fc66f84ec81db064c1818187009a052c00a8c850bb200bc4d4823f004e09944c28d7304c603b41a588e281db231425b822d06f2277c31e83b5076e03b45238149063a02c2131c3870a1e098c2c94265802a32140268e270365098e1f68447070e203c3eb860b1b6908fe64281930606061c02680150bb200bc0a589a9133625446b982ff130a0ecc58181b38496238a0c9c187002a064c74e894317f2266a0c9c187002a009c0c981b283ef247c132825d01e231a20d9c67109ae28aa0c9c187002a052c0d985b5032506ce69f89e083270054013804d0496064c25b802f009a05645068031030e0054013866102963a7449488e30ce212241b68985185e111c26988fd0d0a31345018843108e0ebc51c87ad17c615844a5856f11a1064e6418880830f00540a2c0270289013600a8027009a051669c8670826b082c45c82be824f35dc0c9820d0fba04ec117838d070620fc44e404d990a005445389e114b60054013836d075626144f582770142230a013c6411ad5005e070873a802b00541b689e1004e00541b686750296005c3308899151a2f14294893512de357424f88fd05561082013c01506da19d408280170bb2013401386710c6218bc12588d509c634ac47c80b70102035e2468d9f0049009e0ac8675005e009c2a1404d8296149c2998d4112dd005e0178973196a278200ac01513c20054017814b0cc225cc33a801711fa013444c8bc50a5235744b7404d802a052c00b866111fa19d401789730cf20134398852712de19c431883cf0496))) (q (q (ReplayFast.packedGroup 6 0x229429282191a1a1bbc1c4847f996e260a1c4c2790d0a00bc43e892506de178422383ed09361f3c3ee83890eea210c36985af0c261aac382840e871309e4342825700b20324067838908fd126e13c868503b220fc4a68e630da606140c08000866b09e40ec883f0df2253473185e3030a000218cc703089e192419a85ab11720c643f44335849e113c24d83350901126e38181e30d5a227a0f1c36f0ff2126c2c7851909ae17140f146ad8e06343424d800b049a236a19ac36f07e600c4381850b12c6093440f88211052076441f8a390fae2fcc19a826b009e1a1437c8c070e0e343435681790e0a002c5ef46ad9a1a192438186350d1e1ab435583c900161bb41ad8bde8e0f2954381888b0e0e18dc47c806d043a040c58b80588e0f1a14324836f0e0605e43828bfd0b0a066435c817f083209640648bca8e0b192421689f315790cd63818335081a222a19acd0d0c921c0c0058dc90d7e1af434783348def002c46d46f591321bce005880c8ddb149457a444f805e113c4ba46e780161e12372c11b033d1b8e2918e508dc31c0c4d046df8a32369c0f146dd8abe15d44ec84c88db710941c380888daf0a6c34b40178b6a20c441c89db107e1ecc4de8bf5002e2f2236ac6290536052a367cca308d51b1e2d784410d390f9e1f386c581e611aa182c69d060a1a62150c62b05421a62358c5cf0d2d1a8e2e386168d43173c03544718d8a11c2151c6c5054511ae362846a8bbf1b142ef45dd8d8a1772237c6c508dd052e373814a8d3b1b7c0a546998dc6052a34bc6e102951a56372814a88b311640a543338666052a2e8c5d102951196232814a8bab17540a5429d853a052a14bc29702950a5614a814a85430a840a5446188c2052a233c4670295175e2eb814a851b0a340a542938526052a349c6db0295173e2e7814a8b8f171c0a545cb8b96052a345c6dd02950a6e14d814a8d0f1bdc0a5467d8dae052a336c6d50295197e376814a8cb71bcc0a546518d2a052a317c693029518a634b814a8c431a2c0a540e38cbe038a30ac22316cd05ee310817a8c171954501438f8d0e0e3a2e4c3f10e090c4632683108b87192c51145918caa16422e0c74f0b81100632d8400867b0cf44f245bf8416279a152c00505490ace32d82b28b3313f44f6423f8ca208fa269c00b09a5144e28985c280f7082c03d45938ca2264a1bdc51906f514d629287628a4f1944441432b8ff20caa281c65b0a05148628388e88a2f1424363451589561482287c6551295126e017849a89c715c440544d78c8e29b21dec69b07790996325826482f319240bc411d824604721b0c02f06c107e625681f8802b27dc00a44cb841e25a225cc02f12a90fde34683f6891300bc2cc4463805e3892183c7f9060d036e06d801487eb0fd400a44398c92272a0ccc585033110ce0dc8bac881f00bc585440b8a2e135a1fecced00290fde2c48a4487d731943e341cb83962a2a1dcc941005e24fa11cc87d005e21e209bc4390295045e492802f1241029e324843513f101fe3258117014e0b7c1f58117014e192c4d384fd0f3238745ae807f09de12ac3ed8137021e139c2e8890319ad04de08b80a70c96269c27e87991c3a1f6c03f8159025a2bfc31e8b331592040c70641178c9613bc08b82df156e0ee41e28a09125d045e325807f09de056457084ab14fe172c49e83c505fa0ecc08b892f1c4a24c455b8deb086604dc1748bd0822f23fc5348117047228121e2c64b067a1bd21dcc4ab18ca2b8200ec1bb003a01521d0c76503790e561078525003d0cb607980b485f70ff40a542cf8c96249c16f839d0a5e2d3455b8a170dea18e417142ad806219fc603429f98e61a8a130c21906e60ee20f1c86f0c2106c61da8429078904f63fb80411b31035e02381b080ff01fc127801512e902f66d980bc81230e84598407f849e13bc048829f00fe13dc27e8999134e0b7c38380d71c4a31946d340d7876a192c0ac8c6518be3274130887080ff0a7c599807f049e0a7c082809109de2b3c00d8b6111f201841cf804701ae0cc41b982df134e14244cc407f849e0a7c048814b09de0fdc4d68679027a078c265898305f60b3c318864b13322964484883104e620fc626824b0b5e238447c807f04e20e8410e82ad0c310b3e14f824f07ee26b417d814b0122078c2658983027a19e4277832313320b3c52c8831107e313412585af11c201fc1388221065a122447c432f96c223e2196ca8109c6026c5da8824864738943cc407f85f6093c0a58091053e0fdc4d681e30996260c223807f027a178433c887d124a15ec52c8909106220f4139883f0eb60744626824b11c2103415688fd02be06ac0c28183000300042df42ad84422a046be809b055a006c36c42fb853e093c1fb89ad027a02440f18599118e052c26589830cf213bc5938831107e313412585af11c2122430a88f9072a18c431e843b0789078e14f824f09de024409e82fb07ee052c03f81e3065a1fcc1918b32865b0ed464e82e10c62129447c8b3286472f4447c42cf8af619e43518831107e313412585af117e2382130c12d0812044c31f41e382b22ac40f1899909561f6c44b84e9021e04b20f1c9ad05f6260c33c84b7081e26b40f1804705f6260c1da85e102b21394275862d0c6618ec25988f9173209841e386cf064618520f1cab105f6) (ReplayFast.packedGroup 6 0x1b8c6de842085df0a4c32d802f07ea19c4318862b0932090c120845b01d6027c0f282ee8b0b34ac14382628b070db4546456b9b8a33622abc29b1af5122e206826304e2027c54042b384420a6c2458241012604c415945558666278229fc28d0d2d14d62f8852d8b5e116a286c4690d3110ae215810508a9134629e8c9d0096167a25cc96f09720ff44cc44b9849e093437b889e89671a3c61e44b1826e03aa24ac8ad1465086e10d848c891f1a2c24a4107820e31fa245c29b04850bee4838240837f18a414e82fa803b00740df447992da157c54f4025820a0dcc01244738666041402281b3057a086450f820508b21a542ed862f0d310e4603a839088db0df423c8e0688bf0fbc646445b85261a5a1dfc3bf05d22eec448444f895a048c4f485ad0dd110862e581b307c302ac1a2431986fe0c621cdc8d10b461a2412b43799bce10cc4cc850712810c4e2e8862f062613b21b4c21d0d0e0af21b3c3fd12ed0d9600588a712ee0ff412789ac843f0d1434b82bd0bae087a1a2c5cb0d0e1a5a19dc2bd0c6e039608180e4863f002c0db431b85260ccc15e42fb8292097a15fc7c506390aae022828a800b0014727429586de00bc4d6828f801612a210dc009004a185c202846f0d15081e4d681b7849e229a0cfc02104c504a64c7827102da0a2a077c27100ae0a2c1d18664801300242fd85fd0aa617dc077836706de09844c7819f0cca01140db817d0b2e04a402b419f83ce04142fd85f900d603d40124115806212a46f98b2a82030404497407383ce177c0ab80450365002608a800900e60c544064101849a2f7a039c02f06ce0024239892e8013160c077807308ee002408086030c0e181408a80ef08320dbc017819f131d06ce14b829500d5067e1398105004a05b422080f500d60a5432a80f1033e12a2080c0ef08ee0dbc1b9821904c20a3c4c740f1935a25044cc8e13122501ce29e8b8f0202122c22f8946801303bc292800900e6122c5c78ba101e101ce00480ef0a4a01cc22f83a3073a03c659b80df1b8a0d1206fc0b10132027403582fd028e13aa039c5250c32081c10d852d004a03cc22d8b65016a0bf429a400981de14941b380df05f602ac0d980730012004429f40df81de0aac1b783670b2e083c2928115057e05dc0a3837301be14b41b482a301e202c218ac24d11d90afe07781b504c10aae077852506de137c1b9821912ce0afc15e828f8c320e8c145827080e70bec05581b300e508f633c8b8a834b271c334419f99862dda08ac00b01df0d9c1b7811506e604140cf8b5f081a22642148bfd02a6155423b8557131e098c138860d0442099c0778024833f093c08a415386e604140a941998c9a19e45544115805e2294125810506e600bc470811502a723bc1d18025022a0a4c1488105080a09142374115820a34ac13140eb85261a62055c6330ca218bc039ca1709c9016e02d87030092172c3108697052e22b414a806b01561b8c149828d0d3a00bc04880eb080a118435e82fd0c5a1394292807281d71c0c02485cb0c421a5c14b88ad052a01ac055829301d6002450b8011002614fc27284ed0a4a054a075c36f00921c0c31085cb0d2e0a5c1468293115a0a5403580ab00b60c54048c64907121aec2c2881a80b71c0c02485cb0c421a5c14b88ad052a01ac0558293051a1a741b788b9054e016c292809108d203ac32483b31036066437284d081d702ac41685850842185c1f08081016902ae2ca839b0c2d024602d852500921c0c31085cb0d2e0a9c14b88ad052a01ac37181e30d3a0a4c017833b08c2024400282ed157a01ca048c33b005e02ac0398abd0e7a02ba039cb5f12e9016e02487030c42172c34b82a7052e22b414a806b0ad61862024c703047a148c227826b1172016c0248b5100e6024429188bf01d6002450b80110ed903ae25881a903310246017809101d61a3435c864903fd03ae08a882c81230c7c20740738092113c45c826b047a148c381802f068e01cc45686e30c3201ac07586c5012213ac0a384b881d7054445f828f034901ce017807301e603ac20b809f03fd024618d8abc80930124048844f0d6a16542e2805b1d21024602d823d0a461c0c017809106f2045447c81fe822b19243fe86b880b7113c135823d0a460dbc381802f0d6e01241b28435085a1aac0cf811500b6184437687d9136a1bbc6e885af17fa1a1424783ef0a1a0c420cfc20908d904561be836f047a012421686ab086a148c2278419117209ac0178115033e06644da86ef1ba2002450b80110d0a193424783ef0a7e0aac50a4115847a012421684350a4612cc00985c5033204542734049805e25d4362823d00921e12227c703081a113c362c02f03fd1ab61f7896a8c6b12cc5c144b996be299a227c23d0e06192425c844f0c6a1aec2c287e88d571dbc36287128c6b1c0c11e844f09721a343e187030819113e1c486491b6e1af45e98a708713192464743198afa108c02982d30e7d08f638181e3089e00bc18c823d081622940178d0d0dde1c0c3248ca3081e24bc37686b906b629c211ec319005e113c38181e3133225041c488e10f9a056411e447b82a2067a11ec02f0c92126c1e682fd0e06078c65183cb054a355c42786d90c6a08f40bc847b125d126e4c18d8b0146290c1e3438986c209ac47e88b9005e00c432487030496)) (q (ReplayFast.packedGroup 6 0x138c25d881d09461c440c280fb01a21cb40f681ae830b12d4270405180a2061410f802f02b2021404383fd07ea28bc12889770db624d210fc1850c82196c338418580a206144d68b33010e109425c857b10fa021410f89a703e614245748975106220f441b868901122b3c3ad87e10706260c25d8869035e110c3118627019a100a10fc6870b9602442cb8270830b021402d86210cbe01440ac808716660a4c07586070aaa0c7410f806112ea192437786b9146e161c1b18cb308d105ce31b865115fa11a2079c469120e1b52028c16701e60214028865b141d014625c8085010e249443e89ad0f9a15ec02888fd0c520a341a288a315d220dc41c87e10f6605b44a083790d120e1c2b084bb03da17b406ac4a308a50146212857b10fa249433f86a7106220f441c81d90e461d6c0d68183030a1c540b6894106320e6c2d1827501fa014406a416d809614ac5c78d1b143e0afa079c0f302cf22941fe889881e702140b689750466188432f82a71a220bf40d985550c0e1a6418e806b0dde0af40798663016a18e40b3817309d10a9e4ba865f079a362c33186ef0c0e103c0d942338c42197c0258d110366155434c831d065a01aa0abc5510fda16c2048c2ef056e264415c408582ae021c25c82330122093c32784f3054e224c04288a6854f002c32784f3054e0fcc12681a511c50a9e1268610812308cc25c80870d1e08cc12782331146188432f824d01220d9c44540918016228c119824d11aa18840bc805d0016197c048835903660a9c5d043598c42197c3ca87810d421a5a119c157010e12e4119815909ee0d6428685e10ae235dc0f985430fc220242c6865b07fa19bc3158935070e14842f8852d1d2514360ac8495134e0dfc599449587fa28ba233c20905790d6625c823309ee05640ab80870cbe18841ac8467128215c46bb81f304960e1c3f088e1101214d2233c6210cbe05644d3824b11c20d9e1b4845a86b300bc2334233810e12e41ac8d770fc220dc574823306ce26b2119c3590bc2055c24a865f06b212e46bb87dd0062002c09f804f07b6321425c84f1093e276c0148157010e24944a0850d042e260c1f682328a1b25d42f081570a821924310865f010e328c68881b3057a03fc2ca83b30a1918966c58595990e32ec0be43db87b61f322c6c9410a4226b224ac8a508cf150c53043598972055c04383b905ea0b2c451868706b226b42bd8e73084a1f8441b86a70cfe23f414687950f021654035440f80c6100669a898286b325d40ab86490d0e08640438d111946103c32242ef852e12540d9415782ae021c25c82ef0d1e12e4043815706b2093c177437f8d0e0be41bf840c86d3173c17c43598972021c0ab82ef11461a1c1b48b5e85df10046bb87e1106e2ba421881f304960d6417789ad0cbe18845ee845a86b30d647494431914a3214453440185ea092c15082ef134e1a1c1b4c40d05f2173c2ca845b0c4209c217cc293063a0da417c806a87b70ff446a4359990a238212ac0930b19055e25c808702b2055c451868f04a9085e310865f042e287c0d9846684ab12e40ac81571146021c0058255009635dc3f0883715d226b44ba865f0c422e3c3248d1111b20c740d986ef0baa1a5a0abc4b90096002c24f82190d0e14f41a0862f02ae04c42e786130abe0d64279864f14fa1f744ed84d905e2012c2cf8ab110190d6612a86870b9e086429e8613056e012c2cf835906ff165413843598d6e2ed44ba42558cb62a32119c9db15121ee40ec849f05e61e842008233045e0f6c312843104a90966029837f06b106b60d680cd04b11a3e2b8868d801a1a2a0d2c57b084a0692345c4f30c9e2c32344c5e106f225044d6838719c5119e23386988c8b188435c84350dde0e9c351462f953a055a0a0c141044635a45e146118016233a2ffc0310a0a15c400687588b1b04c411b44e193761c3a25ac38719721b1c2f6435f896a1632150c8e1005e237a0b6c52914c1021e043816d06de18841998105054228941b8848d06be2e3c5d083a8854305b404386f3066604140ae897506e2124422c85ff03b72e840d94087866605b431084e101d6116422d81050636076c03580870c221e140b684e106661884075845908b6041418d81db00d6021c150861186e212322aac5d70d2d13865af8a67190a05b2219c6610972141421942a1990a25d20b6c16d054213841998105057a082c0828333057209c4314869889c31164150833309c205b6150816d0365138608285fe8543155427082a10536222a2aac4e105420ccc4458293020a1552150c24f0541181e31785d10d2d13861168b5f05410e7e2178860855f0e7c38442a189c20a8421f88e105370ccc0828293057a0ae42458271103218a41108a81053612c415746058366087a2fec429125d17e622c80f689c30a84199810509c2238414985558636199c22c809f172a03aa270c2a1087f092c45242a18aaa25d41508959005e0ccc46a810501b625ec14986310c560ae41208697048612c413884e1168a10fa150c9590666235408280db06360a8433345f78c5e24ba2efc5af0295176e282856d03490a8622c82a0853b18a414e814b03b629ba2c6c58d17f916b629184e685f7192432289ac853718a42cb829b05f6099a2cbc6290dad094625c840b04a2228a2cac629053a1ac2210c6870a46) (ReplayFast.packedGroup 6 0x17720a5cd31097105060f285dc82530fd4020814a823f109c1698ddc81e309e44a680f10bc501f643b82a28007196411c8117066a23f2000c4b90006000401c811f0d3e180452c824f1062228c41f824d06e601f444582610432149413886cb131e277430c411f8006000412788a306de0bba078c54f1111000e00080390c9a12e400186790c021094127895b049a003452a80f1090205b43a6888a81e319e4593883b0fae1094418883f152e1ee42238c2700ea012617b871b0e721602001c001049e228c126824f0072000c0248186800700e432684b9001a000c33488211472207c126824f093e293c16880f10016229c381840d04d6013c5b983ad1bfa1112078c4b90072193400680030cd2208451c8a4f05820b44345857d093e2fcc41487d7103e0764127824d14aa12a45af870300ba0864027868516e60eb4222888910ca192413983c90bd20af2001c24d049e00e425c84f30a16012424088e30006229a067c6150f91000e2928c6f0096050408f89bf013e000a000c495134e033c07880010d3e2ccc03ec373081a122c1438270800300e409484b9164e20f412582a112ea20dc3f0875b106210940ac86790af600c411c81170002260c567805380fa18c424d4001907e00e425c8447189a0744029815f18562fcc0004053907e06ac0d7854f00a6033432983af080504a64d380390cf212e42bd8239022e21ec0b3842511fa092c15081050b0903c607880cf134e0bd410c869f025200e425c86790af600c411c8117164e10944188837107220ec41f87e10fae05b41dc831902e22c7c14f84bf06160c3c6628a9707f6121c22380f901fa260c1d8871b038620020b8c83f007212e425084a310d2219438a8193112903c606787cd05ea269c10c869f01e204a6094826081e312e424f803912ea08642bd869f00622c9c2128b1f106220dc41d80f109de1d9c4ed87e10fae012c1a084bf0b3e04c41688ab1016e02cc19882f101f2024c1be84dd1a9608da067c49501a212e40188239022e00e44d3897501860dbc02d82fb04d6127c47e8685019e13dc12582a102e20ee417f8c630342260c22382f30f421cd41d781670ad223440c181330e5e05ea0b8c4b909ee00e4342849f12ea00c40b3857d0ad205c425e87dd0e6e2dcc1d682c5193a260c5b0807c82e30c0c168870f078e0eb420d416780721a1425c8be30fba1f9c0ec87370eb606b438a81f10302016413e871a819f0344061826b11fa25d417d80390f9a09e44d382f504321a1425c805b093e0dbc0188239022e059c1dc84f5019e15f42b488890eee1f8460f87a6819f00e434284b9093e0e3c6c487dd0fc2076412b8889019e0b4c12c41678a7a134402583b30b3e0c04558414b808e0cba06ac36d0ce9030e4d3836112e902e65178974812319442fb40878ca2118434c405185720ad432d820b114900e6048824f012212e40d28087084a0144284856d0d522bac41b88070fc238e455284bb0c4600e41fe83f510ce24d41c380c2807312e428481a50ada021c21286a9106e1f8425d86231856372c5528e3915d6201c43e871d0f1a02e418180390706030e62581c901a902e643e84b90a1206942b68087084a1aa441b87e10976188c5528e390d3e2504344838703de03546254051892a01444d38687118e02e42e58b3305260cec22d40b9934e1a1c0ac808716660a4c032c2f906d2019422d81730d29024604881a500a2021c25c8425018602e445140c3806200342ed40b98062109434380c5009e19fc4ad80b909e6003455440b9830a1202048c1a500a2021c25c809102ce17840d2869f00a2082c05c88fd051a231406286810cb6040c18e80ff12ea06fc0a488bd0c7a08a412e85a7018614e400e40b980a2021c0d28425097215b4354883b0fae20e43d9883103b21a7c33f81db0cb621f44ba8171036a25042c68387039217b405c85af056e1dfc241848708820fb40a58d8b130618ac04240d58ada158406a84ba856f069425c856d125906d610584250ada1aa441b87e10369076e0d2867f00a2082c0438425097215b4354883b0fae20e43d9883103b2076c1fe8a8d10ce24d42838387056e33220edc1a50cfe01441058087084a12e42b686a910761f5c41c87b3106e1f8441881d90d3e21f40b881db128216341c382b7839217b42d780b9057a1a5407c8d5e817309cc0d9825700da02e446641db841606d65c78d310a560afa0b8c5e1097213c40b6837881230b2c45182f512ea1a1c4638091018a23f40ed8103063a173c0b884ef0a4a14f40da855f0c2e0e9c1ae835b078506d624f867f084a315a0b8c6130c3236f40da8171074d076e34388c703b60af205ac2bd04e606cc022817504aa02d2128c1b30571069615b824f056e09440d282ef851e229a15bc251034a0ff44d641a580a2197c45c862107fa0fa40d28b5f129109461288976854f1014182425184a2014432f83e9034a2d7a128c65f00a20fa455f80510862069632f81350df6040c0d941858b96231c21040d1935a00bc4d440859976321c0c780b7143e1fec18e405181a200c40288085010e12e40068233086606940c242338d0e172c10f82710121087e314853e830b0c7c25440d180a2021402d86210cbe093c21984b90062021c4518571001a09343348a551056208441488270eb628e43eb87b31232)))) (q (q (q (ReplayFast.packedGroup 6 0x13c0fe807d041e041415e8273007200c41cf8679093e13d417f80f513060bcc0a288310ad6106435385670af204e41928768827304ec09c80ed058a2b2a0a2c2f3097213d424f8039000207644ed8a531512135409c81ca81eb07f41b98105073e000410782bd018a002c52f8489125e05144fa8001007203d422e82a303ce080a0a2c145007101f61b98001018a04141cf820f057a002c0ad839505da093400080f100720e7c47681010922115c03e874882b7093425c84f3093e0dcc00080c5001600e41078105057a09cc02780310cf2233c0ad854b07e210dc554881f083220fc610849082b700e41398373073e19e400083cd14be049c5ef883108ee056a078c47701e1056e5bb8419028b124465b80f50c5a18ac1ef82a2824f076441f821501ba095c36680bb05ad03c62e289cc81cf228c1b78295114d036637a801680df101c02ec3e707c500a646388b907ba00a200bc8990072017433c80010972082c0058975059615b400b83f50a520f6c00f8867126a141c1c3806f139e205c59384251896332441d85b90efe1f5c24384831b22383a037c52911fa2a1c223896b0cf223f45438c4b088216bc5b78b37102d005e02e84b912ea0b2c2b68039000219e424f84f110ce111400b8b2680bb05144ba40298b561c0c02e833d0df604d408180e70039001651589408003001412780d9007201bc33c8001000a193425c802916be149c56a889b07e624e2014c03900de19e400080050c9a12e456a80d9000a0fcc082800b07e2049c00085e100de1a7c2d280390cf210cc25c89d5106e1f84078815b0b5e00a446b8b1f09c612741688309199207ac1d583c310820ad474788ec81e3002c07884b9007201bc33c8001000a275441b87e101b2049c1f983f10d3e09c401488d709c60b4468883ab07860a2c0c9831482b712e401c806f0cf2000400289d5106220fc2f084330c9a350c57b8b2a81b300e403786790002001432684b90902049c06c860116be2b540068a2101af1d7c06b801b013623e411187c881b303640fe41278dea0012078c12700dd03660378001000a17fc25c406f80de0014127802901b200e4222810501e2002c4538d2b02d20dc43248ca3092232dc23740f181b200a40008445020a0c0c2f0888b11c605a41b8848d1a2236341e140d98972000401c80050c9a1784219857107e6258c1c3861d103e20844148827107e28e43eb87b31c72138c2b0881d03920b4c014838714aa2e3465c80d90ab501be002824f00de00a441a80f10002178401c84450016041449c88a702d20dc40ad82af092228dc477846f02bb206415e40f183fa222a037c06f049e0012037c029106a00a40008005097215c4078874d00dd03c625c8005000215c401c868d0bc210cc326844707de2cec30e881f1042209c18887b9107e28e43d985b9152212ec40e862707ae112417b406f8d1a05b44454029849a001601c800500520db407880010972057433c850903e615c458f824b058e2a7c6dc8a1d17de278441b883900de1d443f084c1069a0c3443388d502c20dd409887c08053000401c815d0cf212e40788509000a00a450e838707fa24d20aec00507fa051400240f1800a00e425c800101e219e40ae836d13c2354c44c852901a9057600283fd01e2111425c80010ae200e454f88370fc21ec40ae850710ce061a0aec029126903c600283fd01e225dc00280290072000425c86ff0c8224d41c3820d12ae2262078c97702ba001643e892502ce000401c84b9000a0dd447e81f3185e056401485e106f22c7c6a18b33093a16bc71381de800b062c0b388a50f9a05bc0008039097225d401489410bc20de443e89250ae2386c0828a9f106220dc0ec883f0fc21e3c3af8d11098200fc16882d3078621040788429085e23f4080828b000a18c40c9880100d6247c42d8267033a1fda0c9c205028e066c2e981e8800b3444145803f000a321c3fb863d033a361a0c5c1670f9a000401489410bc20de443e8925030f00041c380390cf212e42b88b1f153e3324251883103da07d441f87111165059e01c8975135a062c1b88169030e21f449284b9000215c42f08105087217042488ca304d623f40b3824b11c234ac00d846f16c21fdc0a78ae4831712e40008571005225041c385e106f2061c0f980390bea201c51c880502b2151c4ba82fb1bb60d3c125849d0c46189c470849b088e0fb448e418792ea26b40148001030e0dc40b485e1020a1c320c3c029128200041c380390f9a22944ba82fb0bc20de443e84b90ae208340c384c109760b4c3118627030a062c20e886883170fb401c84470cb200040b98db50f9e1ee411883d8830f1f3401c8659114a25042f0837910fa24943ee87e50fc220fc3eb8809030a0fb40e341859306362c04241739522286c6da402982e60ff40144127807219e40008d53097100a60b980290072000425c8c2f07e900a60b980290b062262014c17307ea111401c865509720004278849f0b6a35dc3ee89db005238b40934173860612e400085710072249443e81850cf2275441e883710721d6c3f087b302e607cc28483751856145c0d58bf309820d542dc818a830b05cc4ba82fb000207cc25c80391bca092c4708183825202dc08188f91c2e0cba0b9c8a503fa2294492887d0f9a05b4093c0390002049c25c415f83c2) (ReplayFast.packedGroup 6 0x56401889a700922504205811f02e212ec5b9856710ca194c1d780531305012625c8029000200e41a5804f004e2c9c418883f0d0a00c4094852311d602dc30a87f7063a0b8451880f4804701bc65b401d80520ff40b74005800a235401480270496005a002c02900da0ff41258005005200e40138001114a082c01186491172030c1b0801d128215046b98624803b00a401c80050002008c45c80c30b6a1924452820b0972127c0188049009e1a142f1884b10861dcc51c875d129a0eb40bf85eb1a22169c2af801c809300a400088b90d22029c0248d1105161fac09e8ca30d650126000802911721a44053813f04160d4c37786af032e344400e40238052229443e84b9000a127c01c8031004e26b433c8425164e204c418883b075a20fc3eb8023128213d4024804f0bc615fc2dd811f10c901260148941004e26b421280390cf2000410588c511f611c403a8001009222f469a40498002231410588fb0002082c2ca8d570c060702011c029135a12e40138039164e20c441f81d9107610940188679000a127c40988a510fa00041818049009e09e437c8bd90bc62f2412b86830b761d043a187270ec222cc38c80c9019a008c0fd838500f101260258039005200041058027118a23ec238853d0682007c3178a190eca1fdc12e808b01650016014806d04960ff401c80290972031402782790d0a00c402482fb004e000445289ad1172030c04b8983088e351442588490ee61f5c12b816d000a05cc1f680cb197103161fe802900022314018804905f6009c45289ad0416016c34880a702da06141d283cd018a2af4487892f032e07dc4e8801c818b00044628d0505da04942df4049897200e4014802700021a7c33c8425164e20c441d876703b220fc3eb824b01ce0ff44528049009e09e44a68d450bc615fc6c5898308820f9404981cb021608da024c039005200041058027118a03144e7847102da2504024807593060fb44f7404980020e54166816d026a34d2014c0290092002c127888e809300a412688ca805300a4013824f01b100a60148027007212e4000800b009201d409c829907d2093c027870311361a1445183ef088e292209cc075060212e4279800b004e00e432680d307de19a441089e3164e06da069c24f115501d61e68c6305fe093c181874c809300a4005822d004e00e432684b900020d2c127804f14aa0124453864900b6021421988a311360fbc223823f167609ec13e881f1052209c3dc883f0fae1ecc0e380d2809312e4000834b009e00e43428027049e002c116864d084a2c9c4ad88311076224c0ec87b9107e1f5c09c86f917e21d341f780750091052e1f78590828b00e425c83b30146318c1f282f108822c644ff8bf481a72de4024c0390092009a042c00b159e028c152866b010500a612780270072193425c8661000200345af824d0416052c4718649005210cc4518669103e20844ed8a39010a2efc09880d311ea05145274085807219340138001005210cc33488270f6620a43eb881f107e02120a5cb5f004e003401c864d097219e42128e7f12b613cc0b68480828b0edc508408590a619240b688cf038e235c1d98084812f0ecc04b8084800b00144498957128104e601380390882111c389889a826b21dc04240e790fa0ff4433407d92ea0fd449a406d91aa0ff4470403d849a2952017c4d30695009e00080e7007a25d4018803906da28bc01788670972035406284ef11e2036c0138b6d1cc220c441c81d913b620fc3d980dd00da2264222807d0a5101b601e80e712ea28bc01c80db004e0004018836d018a23c425c8e611062076441f80dd0df220dc3f0802f16da18c406a84ef121a219c125814b1856235447c806d10a103d60a885cd0b5903c65af80f10951039e127803d0de9033e082800b114e05a4480407d800200e425c849f0b6a26f439d403d87fa041403e800101ce033c07a80d7134e231c01e807d00020ff407380cf020a03d412582a0823f15e408f41178516084a07ac0390cf2000401883fd10fa249425c8d411cc20f3c41884a31666076441f85a1003623f41978715180a0374036871a81cf093c03e40d786da08ea067c2fb135a22e40b480e680fb01f425c80f507fa229428280390c9a04140008117114e15b442680cf16be168444689c9106220e40ec883f0f66037442e873b0b6a035a093c09b0ebd033e03e84b901ea0ff445280390c9a04140008117114e19e42f088930a8e0c5c410884316be0a9421b88ab05fe006c0674117917205a41b8838906be1afa07ac1fd00fa17842ec8379000200e425c810501e203d46eb887d0f9a25044d686791cc220dc3f0811711fa09e437e80bb023e21a425d41178002041446286811a220a2a07ac07d097217842ec837901ea15b401c8679001600c4000820b049a12044ea8ad510a620c441c83f103b220fc3d9854b022e013c06e86f90e7616bc2da85b3024e09cc3c7875f075600fc04e8875031a1fd2093c4b9007219e44ea8831106e1f8456a83f10ada1bf409380bb094622ec7434117820a0004462868105120eaa07ac001020a0a3c078c1690269039e1b885a880fb01f417a88a300022884463837316be00f64c788ef02a600f203ec0011146039c1658373020a0e7c0fe807d022e08e43e683b901ea03c42fe856a81eb12e41b98001018a)) (q (ReplayFast.packedGroup 6 0x260c65b818f16de1014235414d85da25041028075134e08541888471041a054c09281ad0b3a2a7c1a3883b0fae05320d6c215041607740bb8ea1028e10020a6c425087636d423f409d800600c4102807516662d7c12688a3042a0bb418888cf0a2205340828a9f106e27f433483f111ae027412481ac813b0ecc171810500ea083404e859d0aa6083c0a38800829b1444018800d084a08f2089cb5b062a228a058c20500ea08540d88016813b081403a8215002e10a465b401780ea054c0e3819a8007081403a85e103d20c1c04e88e1002e02c459988a5056e0abc0908b271062000c0da83bd0875043e3b58254802f07a41028105059e0dcc0a680170556043c17e8ad6821f05340f4820500ea0ecc0ce812d0226043c60c82b9081211520a6c2cf03d2081403a81df04ae00240da848d092211541d185fb08ae0bf4035814d09d502c612580b11149027603a8b3316be093452a82b705562d7c12680b1035a08140f4816d02420b3417688cf00ea0adc10c83070cf200c40068b27084a20c441d883f0fae2a5c18c843b068e101404e88d71d42111c4f78793184e0a0e138825384a60a0a04ec09d12650c66212800d0cf200c403a8cb70792235c08f844708be11b450540b1843201d410281e902da054c0bb817d138a050c022831d059201ac04c80b08557041410c8261131e02dc1558270862f1a6c113431596b6215a000c3bf00010c4636e800083c7078c000430f98ee0002186c6e100010c2e227800086131b7c0004307878a0002171c2e300010c161958000859f0b3c00041898312000217dc32300010bde1fb800085eb36fc000407f80fe0002054c0a900010bc62a6800085df294400042ed87d60002174c397000109de13b800084cb0994000411d823a0002172c92b000104ae095800085c3276400042df98ca000216dc46300010b5e1b5800085ab241400041a7834e000215dce1d0001001600282ba85a728fc00042d193d20002165c51500010b1e43680008247048c00042c58b860002160c30700010afe57f80008573262c00042b7916e000203dc07b00010abe70f8000854b19740004227844e0002151c77900010a8616d8000853f14ec00042998e66000214ac00511690a263fc800084cf249c00042599372000212bc9310001090e1bd800083f307e4000423f9a8e000211dcc710001005600a80008473369c00041918322000210ac51f0001083e4fd8000841b2bec000420589560002101c99f000107f640a800083f7135c00041f7936600020f8c51d000107be3ed800083d3146400041e78a3600020f0cd0f0001077e4bf800083b72d0400041d799f600020e8c00506ad072e2658000838f242c00041c3892e00020e0cc99000106d67258000835f391c00041ad9bc600020d5cb4d0001069643f8000833b0f54000419b99ca00020cbca3b0001064e3d28000831b2594000418b96ba00020c3c9710001061654d800083072fe4000417b97d200020b8c863000105b6566800082cf162c000415b8b1200020a9c4cd0001054626180008243048400041458a5e000209ec00505a904e629b8000826b166c000412585ca000208fc4c50001042e174800081eb131c00040e78992000206cc4cf000103362578000819712b400040c989be0002062c531000102e62c78000812f191c000408b85be000203ec533000101e6321800080eb192c00040538002146432582df0e662adc2e1404f9a56199a025c2d90093177427640398cfe0fbc73f4011800212ac3258519078a225c26f84c705fa27a45a08bbb158a026c5148413002100a619986510961009e20c8a56803b000432583b50909005e00083730a32137c46381d70c25001625b80018002243401483fd124900060148001000a00744ba8027002e12e4014801d0072350405c4017800a00a400e89750002005c013c9771a720fa200bc0010052007401884b9004e005c05c85090072219c0028679084a2c9c19b83cf1062189c25084a3069601f4027811f10d221942d18744803b0ff402480050052012c4d68039000200a445c80c30b6a009c43e84b9003a13dc14c804f0d0a05144c18447189a182c421884714721eb45f185610a1e15bc162404b809212e40148039000a007401880270cf210945938dc3106220dc41d87b913b61f843eb8be30af2012c4a082ff18c6260c223817b0ffd012e01c8029000a000400e84b90092009c59388370fc22f8c2bc856710761f5c418883f13b6109433c8dc305a2127c1e7887d09ee00c418180530c6212644c18301088e3a846138273009609042d08131009e13645f88b7307a20e42029c029000200e400e8027164e20ec3eb84b9084a19e46e182d11062127c59289830602111c750827300961684027847516e5012e014802701f2120c1be8329008202b45b0824280930ff425c8029000200e4002801d02b2009c1a5804f00920bec4d680851172030c02d8983088e012c4a083ed00a621243eb8c4f1b69014e17e85470052260c01c8685004e00046268bd90b5e09cc0ef84eb0c76054447c831d0fc5012e0148182809300a40008039000a12e41a5804f0d0a21f400e8031004e2c9c418883903b220fc3d986f917e2012428483cf0ada128c19f8850809300a40008039000a12e400e834b009e009c59388370fc220c441f868510fa) (ReplayFast.packedGroup 6 0x10d473440638022000c04581f103de06440fc8abd0f6d016e32f828900ea09ac146821f04d20e2403140578006197c02d8011051201d410282ed042a05b409f82fd03f613a402b84e5074a079433285d1036601ac40d84650d310176001800f0cbe0a2403a820518320174046813502b6206c2168461010e27c420b8297018102360088003051201d410286b903aa1aec21a881b0ba2181c12d855c80bb003c02e8003040a01d4144865f04d60a34096821f04d2018e591824f17f901761d9819d0006197c02d8011051201d41768215027e07ec1d280570cca06cc04386071035003e0018075001e013e0b481b10609003e5af800f0006013c09a815b051201d4651881a809f016c0dc821505da193403a8205041a07f40f08bcf0092093442988cb11ae0034467851112c2269440f404996de063c367400f96be000c144826b0bca003c02d8011040a0bb410a816d027e0bf400d813502b61abc1d280570cca0a2c024824d032d0126102821502da00440018289017e21cc12c815f04bd006e102821502da09ac144807503fa1b040f0842d0592066c68882290179003e10283b3025a0674007401180060b5c14c8011002e0a2403a8205018a02141608a25083210b421a800101b20c2c3778be51ba2164c5d740178e06078a008c00305aa299c16a8b5e801f0814582805c8007005c01c80030526003c1998105057a0a6c027400f802e00e41038003002e00440248293011a003c0b789a711fa014c03f867f021628741be838700c62502007c03100ea021401c8093049e223444d83ef056212040f7800f1cee1f2415f801b0c7a0392049c24f1145023610285cb03d20c1c1f04049852601d404282050442007431485571502026c04f80f31b0d004600b8039040e005c0018293002206b41a58075010a0814024816f134e23f44c1894100fe0fb41c38425165220e441d87b30fae11f4220805305a2157c15d85ed0ca2177a029cb6110a9012600881ad0072044c1a58031049e00341e9888c802f000c0298049002e02345338b5f011b04141998271020e0942024c053002e000c02480a9040a04b431480750666041414686070d3215540cd845902a601ac217839880a7005c001812b135a238407a88fd00a6269c16e88310ece081412588a5042a05b41768031000601d403881250bae0484157831d1a6a0b3417e81f70262058c0578093011a026411b863f00d609cc336878080e30854176820500e1014e10281e9060e02ac048805281eb005c09588e100060124054843e815701d410285cb03d20c1c27284e701560bf41d98c190c6a06a41158b6f078e118412b881b023e1572054c62900ea081410a816d015204942e88121059a18fc439822903360ce42ce80f4809318a410285cb03d202a4096804881530814272807505da05b459b80a905f904ae2548017000608cc5af803105da06e4574883713fa258424040178256000c00b8a668257000c095412d80ea0ed41de8317033a0d0a095c01716bd047615688e681ef04dc21484908153396c60c408f840a246a00bc075040a08540b682e10416005c0be8177076a19440228147028618fc0d9806b063a0d0c047808d08ca03da024c075040a07a4183811c80730bb4054401183de048c09582cd057d000e0018075010a00e44d6816f0cf200440248127020a006c19786d904e60a1c47e8129134e15d40f981ce82530184096404982de01fc33c8049134e28741be83871282022c031c1f102520cc2024c67900ea02144c1800b040a07a402482fd09ca012c2d7855f193e3132024c1e900ea022c17d84a5076a32741974011807201d40018085040a00440a68127020a006c5b0832f0fee018c132814f02460b6417e8048829b00e44d6800300ea021400889a71306195c33c8b27106220ec41f87d7084a36d44a081f103de04a430a812b11d6292a01cc00300720d92096c3730746087410d40398006193403a8085001619e401c824f113605342af8a9f106220dc41f89fd025a049c082801b0f92185427781f10cd2076e1f88480825b20fc03a80850016093c44d8679040a003462684470f1216bc27788a109ca247417e83ad03de0674096414d80ea0214005824f1136193414c82fd0902012c1f88113114619a42ba8d228097077c00781da807319e4001864d00ea02140058205002200e42af813902ce093c0a6889b17fa20c441b83b5107e27f40258127085206743e483c102a21852025c24f114619e40068789189a111c2f38cc68073000c03a808500220d2c326800b040a0a6416882fd0226093c44d888d0072049c3e482230246012a0e3c13502b639a20d6c075040a1a1c2e580c905960c220a9c7b7054505362af813902ce27245fe801d1119047612187b704ad012e10280d9059204740a7804a8203081410a816d00ea0ed4166818b03f9037e0458299157a062a062c65f034d02c60ad8348813b03140dc4003800612a44d64003840a01d4001809d11c2269c0a681051666229410a816d06222a7c418883f0162037c2d785e311fa049409082af059a216c0d88d1105c601ac2e98100824b08541028075041a054c2a981250b39037e1768205042a05b459b87f71a22037a058c2e101610536001809d134e238410280751666229410a82ed062225040a682af153e20ec3eb84251b6a))) (q (q (ReplayFast.packedGroup 6 0x20a4413883f0fae1ecc44a8048809f000414482d71172029c10582e1054206340dd80550eca01ea020c001051200740dc809d0e0602e40204049999a17cc3b885770aca07d45c6882301f632e2020c21902f21b0c178403383fe00cc470801d128226b40208001164e20c43dc83ed05e63a8411885808083260c6c58001003a0bfc037806a806712a40008655003a2c9c41b848113fa13fc4c640258aea312a00ec183003a00cc4ba801d00661b9c027401d803a0a2402d806100160094020865f018a0a4c075806300ae25d2020c05b12ea000402d8025134e16d4030816f09fa249443e801d04ee01244c188fd088e1a14626884b1092211c3b9875b0f6601040f989170bde17cc2b2838d02ca09f413d8823083a02ec1d787448083022c55e818b05be025c020402580b600944ba406180e2016e000801d0512025c027800b00b61784030865f018a0a4c22d80eb0b5e018c02b807d0d5a068c5c286b9104e157c3d98513113101f6051874703ca091a02bc01d012e022c3a4805708d1018e07f815c80af0a2404b83b300ae0a94041406180b6013c00e83030092093c000800b0e9a052c44640498002002c144804880b7013c3738025012501261358320808f00041a382a6808306940234033803a05a400d8289012e099c1b880b114490096045801d028a0a2404b8703017205e40f084b30095007600e802500fa0352012c02512ee00040128032807304140058293053600a418d85a10402084433380a500710096012804112ea00040128041003a08ec13388a500922cca020c01d020a0104000801d0476099c0278049820a0a4c093829b063616840244025803a00944ba800100ea022c11d8267059e0b7c45289a70b32099415d8047831220ca012c01d020a0094020c6e7171e2d7a012c01d0f1e0004027822d0476009427c85b50cf200740828041008e23bc02d85750b32353462a884d106207ac0fa81ed107e0ad45fa8bc904e20384129405b8002013c093823b04ca02a2012c001003a018402d830112e6007430f839d028a2d8c21e802480b700744b9861f073a0dcc02d4061859e024a02dc60f001222b4169401d830600744bb8001003a00ce4d6823b036d0076000805b060200744c1897500c2109404582df00fe01c4042829300c6269c0468ae903e6022441e837d0ea60ca4019804102c22d8461f408d811a04e40b380910589023616f808b00ea05c40c4812316c228043fb408780020a4c31488c51245021600084250cf22ddc2238ea1106220ec139883f0fae2fd44d3823903560df4304860d19ba120a038cb3300c1018e16f808b00ea051434382390356129416d85fb03661d2434a4061914a0bb44ba401d849e013c00588990002013c005805b11360fbc1808abb01160b7c030829300c639fc33b867f111a08845408d7d003a026c04f88d318e9018e00082df001613bc27c818511460dfc064406187de10945938199107613bc3eb832706fa117a02dc05b04ee25d202dc05b16be09140518103115e2b0c02080b280b7002c027405780ea2ea45c3829105261d24235405380020a4c00582f90d0e119a027cb5f05da2032025c6330c76032c73440018002079c03c86728007154c0e040018002000c4ba40498cce00e6063809f0bf1000e001800b00021e1200dc289012e04d420f401782d2069a008c37304320ba4130898f047e03ba007c373022e04a41094003800225d4406800187fa000c144800f002e02840c58a25002e01840078003002e037c4a0807500720044144809905fa02840c5804b134e0e1c4c183ed00620814223804911fa1a1400d841900021bbc50a817301b216bc1398e770155006e00780030512005c04c80df00ea0bf4050818b0d721b04154801a8093003c001801701be0a2404c82fd050e006e1e58052802f000c00b8075009d005e00780170036299c0078003031600441448075040a0854080820d04060a7c157819b04521744046855c8037005c0318003051201d410283b500b60bf400d80870092197c0ea4049811e000a00dc0170006081402d8056802f003c4708071087e000c007818b00c6005c4d38941124a21f40088075042a083410182af033601242a489830036111c1f688fd0d0a09e46a281731096212421187730fae1e4c0b24071801e2384042843f00c60bf41a38003002e07dc0a08070810b000c216806a801f000c00780a1010a05a418240ab8aba11ec276409980ea081463183b3183206745e84085801e0264030c003014200e4008828900ea021432f80eb08d203a403086048153093c3e4409980c601d400780850072000c14480a1013200040c384190126093c2408593113502660078075013218f4111822505ea0b241e440998006003c050807500c60a2405482fd053e026405586b9055209040a783cb059902ae14481c6815301d41028c6b183102861448075076a10b4136829f044a0bd41a1409985121b040bd81351cd1023e0a88abc810f0814043406385da018a046c205042a07f40d4405b876601d42168461025a27c402d841680d701d465b405b87ca0284060400f8006003c32f805b020a017607b830480b7000c007805d00ae016c32f828900ea081403182fd00d604d40ad881b076a10b41e48151010f13a431a808e80d7000c1448075040a1ae40ea808d0626) (ReplayFast.packedGroup 6 0x11344ed89e30f3e38b46688b910f461e2c394813d049a1bac467400f802e228c00f88a700020074451801f11260bcc1f8888f0a0204141e6864f0cf219a4007881f104222343dc89db13c6295c1fc81d0803f000446380c906e602740e5800b05c2007c17483a305ce05da006c005001a008444d824d0a95008601086f5000200dc00e82ff18c612a40b4842b060900de000810509f216d4327869f0cf215d40128d4d18a601dc41881eb03da093441f8a5516562fd413980e105060ad2010c105004200d606780f08043000400e82ff00421bcc000800b0cf2005c0828075049a00d41398681118a232401b8bf51086278c0138cb6806f000400e82ff198100d600080750b6a045420c8cb6804700042da86790aea009454f837d1062124c41f8bf6801b0014451800d0046004444d40238002228c00e82ff0022008644c8c6316bd00461b7809d00210036000800511460dcc06488c7020a008444d809d05c2002c4b58613001a0af2010c001020a228c1b9801d05fe00844588b5e8043000446380c9003a0bfc04e81c305c2002c309823f0776008415e817700e60b2403a83b30ab20462009c5af08f10036039807505dd0016000801d001a008c2f08005128213ec1c380130512197c062803502b207cc01f898307da25d412588e1052603ac22d8063088211a42d784b30086157c01b403f800200d4002801d05fe25d46318b32806f20142f84035800a004c00680230062010400085e1006a23f4062801d128213ec179815707da1f344528387124a21f401b87cf0fa61f543dc879b0f662cfc3be80670ee20a542bb881d009d00de00080c509f60bcc1f6865f006e203c01f803d008d00fe1448097007d011e00084fb070e203c3b88157008e16bc34a844108fa32e420e842301f6208a023c001101e1dec3f8815709aa136c2f68623045e15dc0b24041800a004c00689750002229432f8289012e007417f89831b16085c50389f5033a0eec23082af0fee0c3c0c581190c7e1ae40ba811b0dde02b417b85d5100100fe40e8a7300d100de00084fb05e6055c1c3879f0f6a1df40338b3f052a108c4dd806901f600dc39287290e5609d40f681810b6e1dc409d81d31021004e0008023003a00144a0838709f600c400682ff135a10940098ae90aea02244188837107220ec57c88a50f9a1d9c4ed879b0f661f5c0f5804107da25d46c5898300ea06741dd89f5055e1fdc220848301f202d4349867d056a089c1384013800226b4212801d12820e1c43e82ff00260564599824b0342021c47e8b290cfe20c441c883b03b21ecc3eb8cd3090e01a407d805f0f060a1442c4013800226b400e894105fe229401f82e1041623f45948831106e20e441d89db0f361ecc3eb804107da25d46c58983033a0eec4fa87f708c2064c1638013032a06f4207805480830004212838709f600c443e848708fa01a407d804105e61df403384430b620a5401b85730e4a072439540418882260c4fa8974807f229410582e1051a18a446280510fd60c740df8149045206ec12e87f7057600fc208829c806b197c144809704d61b446578047031500160008023001a193c27c8005052600d4144865f0d32116c22085af00820fcc1c389611052209c3eb87b319720e4c2f940358002001401184f90c9e003401a804107e6258440f882113c60124713808705660442024c0010c9e258441089e3036e2ca46814035801600165af8001001a00d4062865f0046193c09f804112c227f412688c90aa2001401ecd110365001600083f3003a193c4b088290f3e0b0c3eb881f0f72197c01e88d705e600140248b3f1229001600088290fae1e7c1c383f30cbe13e401e88d705e60124002404f806e1c94394872b012a038a024c001104e1ecc41487d70f3e0e1c1f984f906a226ec1c985f4807b197c14482170d320af4220812e806b008c0068b5f003a0564020803d00020fcc327896110521e7c16187d71042278c40f89db070e13e4147842519ee334467c8e7f00d2121c23e87870c4603ec3e5882308a2071462c4023801a00d44d380490046299a01ac00d006a024c024c0010526002c3438064806b2e4c0068b5f00470004343801d013a086401189d70b9e0c72011c0010d0e007404e8219057a275c2e380728043000400e81b9013a086417081c3019205dc17583a0801b00341168021089625d2010c00100460034116801d05fe002c631804910fa24944a087cd130606847178d7305e6111c4d380c3061a09ac45c86ef11fa1c0401085af0de21dcc0218797006a013c02c871104fa1cb2027c0010266129c086404380021ee44ed86a50c4e140a010c001051205e405c87030016007417b88d3004222b430b83a70102010a024c001003a0bfc020837701a5010600e84808047008c3ce8023001a000400e82ff18c61954020887d124a26b44a089830cf238bc0d082f3088e2dc42de85bb084a282c4798ce901fa03ec20a40418002007417f8c630082250c1bb89848083000428084250332093c6ad4033819a048c073402380160036019800d14ce00cc5af800d80020074020800d128225d46b989831b16000404b801d05fe008a006c00d10190106000801d0372027438180b9061a086430d835d0d8500360008655003a01042da84f9009e0934467800d1196214c4c68387103e)) (q (ReplayFast.packedGroup 5 0xc03c83fd092a00246418006801300340eb8898800f238c0eb8756800b0004001807901b60ff40188661003a001c0048015005e383c0b5868500162c9c24a8425106220e441d85b503b220fc08e87b30fae037444a8c4d0df201a449b886b0e3e001466685630f51002e000804d01a10026001866107fa075c44c824b00d9001e37f81a6800b000433c894f0ae620e43d98ccc8007000400e8005000e041400180070012001400088e1020a092c4528473016d001e0048005001e05bc003800b002225d40b48289012e0dc418281b5076a0a92008c00d1359002e000801d001617842a28975024e01d400e81b10f1e0aec172803b00661fda003c001001e002c00281050012007406b89a706de10340088271050e263c0cf8263041208740aa809f000e34b2008c939020a231c4c7812911dd003e00488e104960014004801d12820414470800f0022004c4d685e1114a25d40b4801b020a00741b88d1107521232009c00109f616d433c802507160e044ba800110fa19e46a68831107e2f2413f8281006216d43648837124a008c2178429125e152460183ff0f4e129c388401191c22ccc018897500022294170820b002e26b433c85b5124a004447e82790bc6212c421876b0ee6278c4a68cd1153e009c5c8817f0abe06bc0da81bd0212064c07680550276217c015401180020b841058105118a1a04139828b17920114015884b021e05d2007c0050012269c007801114cd003e4d3801f14cd00362cc800080130004002801d001a041400480038016014c2a280390002041418d805300520ccc00e80970512006c02e845b0096000c5b44009800a00340048b5f007a17840828333003a1e0415e8a1f08b209ba004cb5f020a0ccc04e81b91696086419981b307460bc430c8009091d003612780010c9e001400e800d002616d427c800f0042224c1f882f3170a207c4ed8d85005a2e72010c013003a002c01083f113850086000800b09f216d4082864f003a2e1440f882713b61ecc716802102d2270c1798c371b0a19ec5ce85b109b6129c1398235039a0af43a581eb14ee1e1a010c00113b616d44a188e305e636145ce823509b5003e002800d002600dc0074013801e228c1b780130022229a009c00111460dcc082801d0026140444983f103321064126888b0b9211042484013803a027400981db0002193c00e866909fe1202009c0010432263c139864f103e208441f89e300262caa007c105001e00d400084f90b6a193c00e86790042224c1f882f3170a38c440f89db1b0a00b626d8235005a222a010c01d03b60004005867909f216d4327801d170a292440f88211052) (ReplayFast.packedGroup 1 0x30002196c03c8670800300040018079003a0ff406d8005002a006424a4005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434072 : (runProg 6 (evenMask 217) (s2434072,get4 s2434072 0) p2434072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  intro h10 h14 h26 h28 h58 h64 h76 h96 h108 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u25 := (R u28 (R u26 (R u10 Z1291 10) 26) 28)
  have u30 := (R u28 (R u26 (R u10 Z1300 10) 26) 28)
  have u18 := (R u28 (R u26 (R u10 Z1302 10) 26) 28)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2434072 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z3824,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,(R u96 Z1210 96),(R u37 Z2290 37),Z2894⟩,⟨⟨(R u71 Z367 71),Z3935,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1572,(R Z2458 u64 64),(R u57 Z3116 57)⟩,⟨⟨(R u96 Z794 96),Z4064,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1817,Z2656,Z3304⟩,⟨⟨Z1025,Z4143,Z1025,Z1025⟩,Z2023,Z2776,Z3610⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1274 121),Z2343,(R u57 Z2921 57)⟩,⟨⟨(R u76 Z526 76),Z3994,(R u76 Z526 76),(R u76 Z526 76)⟩,Z1598,(R u57 Z2493 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z894,Z4095,Z894,Z894⟩,Z1856,Z2678,Z3331⟩,⟨⟨(R Z1072 u69 69),Z4159,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2056,Z2799,Z3663⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3881,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R Z1389 u92 92) u123 123),Z2382,(R u121 Z2973 121)⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4013,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u18 18) u58 58),Z3209⟩,⟨⟨Z945,Z4111,Z945,Z945⟩,(R u101 Z1896 101),Z2694,Z3477⟩,⟨Z1128,(R Z2164 u108 108),Z2830,Z3722⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3917,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1496,Z2420,Z3052⟩,⟨⟨(R u7 Z725 7),Z4047,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1753,Z2627,(R Z3259 u123 123)⟩,⟨⟨(R Z993 u18 18),Z4127,(R Z993 u18 18),(R Z993 u18 18)⟩,(R u101 Z1936 101),Z2754,Z3546⟩,⟨(R u71 Z1171 71),Z2214,Z2859,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1217 96),(R u101 Z2310 101),Z2899⟩,⟨⟨Z386,Z3980,Z386,Z386⟩,(R u96 Z1581 96),Z2463,(R u57 Z3124 57)⟩,⟨⟨Z811,Z4083,Z811,Z811⟩,Z1829,Z2660,(R u96 Z3309 96)⟩,⟨⟨(R Z1046 u5 5),Z4147,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2029,Z2784,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 Z1280 121),Z2356,(R (R u57 (R Z2929 u25 25) 57) u58 58)⟩,⟨⟨Z538,Z3998,Z538,Z538⟩,(R u96 Z1636 96),Z2511,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z906,Z4099,Z906,Z906⟩,(R Z1866 u108 108),Z2682,Z3353⟩,⟨⟨Z1076,Z4163,Z1076,Z1076⟩,Z2060,Z2803,Z3670⟩⟩,⟨⟨⟨Z186,Z3885,Z186,Z186⟩,(R Z1393 u123 123),Z2389,(R u121 Z2978 121)⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z4034,(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,(R u101 (R u65 Z1692 65) 101),Z2589,(R Z3232 u64 64)⟩,⟨⟨Z952,(R Z4115 u42 42),Z952,Z952⟩,(R u101 (R Z1904 u69 69) 101),Z2700,Z3498⟩,⟨(R u7 Z1139 7),(R Z2168 u74 74),Z2836,Z3739⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z3922 u42 42),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u96 Z1528 96),Z2430,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u71 Z740 71),Z4052,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1758,(R Z2644 u123 123),Z3291⟩,⟨⟨Z1003,Z4131,Z1003,Z1003⟩,(R u101 Z1940 101),Z2760,Z3577⟩,⟨Z1177,(R (R Z2221 u108 108) u123 123),Z2869,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1222 96),(R u101 Z2317 101),Z2906⟩,⟨⟨(R Z436 u74 74),Z3986,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u96 Z1585 96),(R Z2482 u108 108),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z843 65),Z4087,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1839,Z2664,Z3319⟩,⟨⟨Z1053,Z4151,Z1053,Z1053⟩,Z2034,Z2791,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u28 Z1347 28),Z2367,(R u121 Z2934 121)⟩,⟨⟨(R (R (R u76 (R Z595 u74 74) 76) u92 92) u108 108),Z4005,(R (R (R u76 (R Z595 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z595 u74 74) 76) u92 92) u108 108)⟩,(R u96 Z1647 96),(R u121 Z2525 121),Z3199⟩,⟨⟨Z917,Z4103,Z917,Z917⟩,(R Z1870 u108 108),Z2686,Z3386⟩,⟨⟨Z1107,Z4167,Z1107,Z1107⟩,(R (R Z2086 u9 9) u42 42),Z2807,Z3696⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3902,(R u14 Z261 14),(R u14 Z261 14)⟩,(R (R u28 (R Z1419 u12 12) 28) u32 32),Z2404,(R u57 Z3002 57)⟩,⟨⟨(R u14 (R u10 Z663 10) 14),Z4039,(R u14 (R u10 Z663 10) 14),(R u14 (R u10 Z663 10) 14)⟩,Z1712,Z2593,(R Z3236 u64 64)⟩,⟨⟨Z961,Z4119,Z961,Z961⟩,(R u37 Z1908 37),Z2722,Z3509⟩,⟨(R u7 Z1149 7),Z2172,Z2843,Z3759⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3926,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1551 u78 78) u90 90),Z2435,(R (R (R Z3101 u92 92) u108 108) u123 123)⟩,⟨⟨(R u71 Z748 71),(R Z4056 u42 42),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1765,Z2648,Z3296⟩,⟨⟨Z1012,(R Z4135 u42 42),Z1012,Z1012⟩,(R u37 (R u7 Z1973 7) 37),Z2766,Z3585⟩,⟨Z1194,Z2231,Z2882,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3839,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1226 96),Z2329,Z2910⟩,⟨⟨(R u76 Z520 76),(R Z3990 u42 42),(R u76 Z520 76),(R u76 Z520 76)⟩,Z1590,(R Z2486 u108 108),(R u121 Z3149 121)⟩,⟨⟨(R u65 Z853 65),Z4091,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1844,Z2674,Z3324⟩,⟨⟨Z1062,Z4155,Z1062,Z1062⟩,Z2052,Z2795,Z3653⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z3877,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,Z1378,(R Z2378 u78 78),(R u121 Z2942 121)⟩,⟨⟨(R u14 Z602 14),Z4009,(R u14 Z602 14),(R u14 Z602 14)⟩,(R u96 (R Z1655 u92 92) 96),(R Z2562 u58 58),Z3205⟩,⟨⟨Z932,Z4107,Z932,Z932⟩,(R u101 Z1890 101),Z2690,Z3425⟩,⟨Z1123,(R u121 Z2102 121),Z2815,Z3716⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3908,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1472 u25 25) u30 30),Z2412,(R u57 Z3012 57)⟩,⟨⟨(R u7 Z714 7),Z4043,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1749,Z2618,Z3246⟩,⟨⟨Z970,Z4123,Z970,Z970⟩,Z1931,(R u101 Z2740 101),Z3531⟩,⟨(R u71 Z1163 71),Z2193,Z2853,Z3763⟩⟩,⟨⟨⟨Z360,Z3931,Z360,Z360⟩,Z1566,Z2444,(R u57 Z3106 57)⟩,⟨⟨Z758,Z4060,Z758,Z758⟩,Z1791,Z2652,(R u96 Z3300 96)⟩,⟨⟨(R Z1020 u92 92),(R Z4139 u42 42),(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u101 (R u71 Z1999 71) 101),Z2770,Z3594⟩,⟨(R Z1203 u32 32),(R u37 Z2278 37),Z2887,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1212,Z2299,Z2896⟩,⟨⟨(R u71 Z368 71),Z3936,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1574 u32 32),(R Z2459 u64 64),(R u57 Z3117 57)⟩,⟨⟨(R u96 (R u76 Z801 76) 96),Z4079,(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,Z1818,Z2657,(R u96 Z3305 96)⟩,⟨⟨Z1028,Z4144,Z1028,Z1028⟩,Z2025,Z2780,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z1276 121),(R u14 Z2344 14),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z529 76),Z3995,(R u76 Z529 76),(R u76 Z529 76)⟩,Z1605,(R u57 Z2497 57),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z897,Z4096,Z897,Z897⟩,Z1857,Z2679,Z3339⟩,⟨⟨(R Z1073 u69 69),Z4160,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2057,Z2800,Z3665⟩⟩,⟨⟨⟨Z183,Z3882,Z183,Z183⟩,(R (R Z1390 u92 92) u123 123),Z2383,(R u121 Z2974 121)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4014,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R u37 (R u1 Z1672 1) 37),Z2579,Z3210⟩,⟨⟨Z947,Z4112,Z947,Z947⟩,(R u101 Z1898 101),Z2696,Z3479⟩,⟨Z1129,(R (R Z2165 u74 74) u108 108),Z2832,Z3724⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3919,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1497,Z2421,(R u28 Z3061 28)⟩,⟨⟨Z728,Z4048,Z728,Z728⟩,Z1754,Z2630,(R Z3260 u123 123)⟩,⟨⟨Z999,Z4128,Z999,Z999⟩,(R u101 Z1937 101),Z2755,Z3548⟩,⟨(R u71 Z1172 71),(R (R Z2217 u108 108) u123 123),Z2862,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1219 96),(R u101 Z2311 101),Z2900⟩,⟨⟨(R u65 Z424 65),Z3982,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u96 Z1582 96),Z2475,(R u121 Z3132 121)⟩,⟨⟨(R u1 Z823 1),Z4084,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1830,Z2661,(R u96 Z3310 96)⟩,⟨⟨(R Z1049 u5 5),Z4148,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2030,Z2786,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1282 u90 90),Z2358,(R u121 Z2931 121)⟩,⟨⟨Z545,Z4000,Z545,Z545⟩,(R u96 Z1641 96),(R u121 Z2516 121),Z3193⟩,⟨⟨Z909,Z4100,Z909,Z909⟩,Z1867,Z2683,Z3382⟩,⟨⟨(R (R Z1098 u18 18) u30 30),Z4164,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,Z2061,Z2804,Z3674⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3886,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u28 (R u26 Z1396 26) 28),Z2392,(R u121 Z2980 121)⟩,⟨⟨(R u14 Z656 14),Z4036,(R u14 Z656 14),(R u14 Z656 14)⟩,(R u101 (R u65 Z1698 65) 101),Z2590,(R Z3233 u64 64)⟩,⟨⟨Z954,Z4116,Z954,Z954⟩,Z1905,(R u37 Z2703 37),Z3500⟩,⟨(R u7 Z1145 7),(R (R Z2169 u74 74) u108 108),Z2837,Z3752⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3923,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u96 Z1530 96),Z2432,Z3089⟩,⟨⟨(R u71 Z742 71),Z4053,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1760,(R Z2645 u123 123),Z3292⟩,⟨⟨Z1006,(R Z4132 u42 42),Z1006,Z1006⟩,(R u101 Z1941 101),Z2762,Z3579⟩,⟨Z1182,(R Z2222 u123 123),Z2875,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u96 Z1223 96),(R u101 Z2320 101),Z2907⟩,⟨⟨Z493,Z3987,Z493,Z493⟩,(R u96 Z1586 96),(R Z2483 u108 108),(R u121 Z3142 121)⟩,⟨⟨(R u65 Z845 65),Z4088,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1841,Z2665,Z3320⟩,⟨⟨Z1054,Z4152,Z1054,Z1054⟩,Z2048,Z2792,Z3649⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,(R u28 Z1349 28),Z2369,(R u121 Z2939 121)⟩,⟨⟨(R (R (R u76 (R Z596 u74 74) 76) u92 92) u108 108),Z4006,(R (R (R u76 (R Z596 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z596 u74 74) 76) u92 92) u108 108)⟩,(R u96 Z1648 96),(R u121 Z2529 121),Z3200⟩,⟨⟨Z921,Z4104,Z921,Z921⟩,(R u37 Z1873 37),Z2687,Z3388⟩,⟨Z1119,(R u121 Z2093 121),Z2808,Z3699⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3905,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1447,Z2408,(R u57 Z3003 57)⟩,⟨⟨(R u14 (R u10 Z665 10) 14),Z4040,(R u14 (R u10 Z665 10) 14),(R u14 (R u10 Z665 10) 14)⟩,Z1724,Z2594,Z3237⟩,⟨⟨Z964,Z4120,Z964,Z964⟩,(R u37 Z1911 37),(R u101 Z2729 101),Z3515⟩,⟨Z1151,Z2175,Z2845,Z3760⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3928,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1553,Z2436,(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨⟨(R u71 Z749 71),Z4057,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1773,Z2649,(R u96 Z3297 96)⟩,⟨⟨Z1015,(R Z4136 u42 42),Z1015,Z1015⟩,(R u37 (R u7 Z1974 7) 37),Z2767,Z3589⟩,⟨Z1195,Z2240,(R Z2884 u64 64),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3840,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1227,Z2332,Z2911⟩,⟨⟨(R u76 Z522 76),Z3991,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1592,(R Z2487 u108 108),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z854 65),Z4092,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1845,Z2675,Z3325⟩,⟨⟨Z1064,Z4156,Z1064,Z1064⟩,Z2053,Z2796,Z3654⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3878,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1381,(R Z2379 u78 78),(R u121 Z2943 121)⟩,⟨⟨(R u14 Z609 14),Z4010,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u96 Z1656 96),(R (R Z2563 u18 18) u58 58),Z3206⟩,⟨⟨Z935,Z4108,Z935,Z935⟩,(R u101 Z1891 101),Z2691,Z3430⟩,⟨Z1124,(R u121 Z2106 121),Z2817,Z3718⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3914,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1475,Z2414,(R u57 Z3013 57)⟩,⟨⟨(R u7 Z719 7),Z4044,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1750,Z2619,Z3247⟩,⟨⟨(R u28 Z975 28),Z4124,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u101 Z1932 101),(R u101 Z2742 101),Z3534⟩,⟨(R u71 Z1165 71),Z2194,Z2855,Z3769⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3932,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1568,Z2446,(R u57 Z3110 57)⟩,⟨⟨(R u14 Z762 14),Z4061,(R u14 Z762 14),(R u14 Z762 14)⟩,Z1799,Z2653,Z3301⟩,⟨⟨(R Z1021 u92 92),Z4140,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u101 (R u71 Z2000 71) 101),Z2771,Z3595⟩,⟨(R Z1204 u32 32),(R u37 Z2281 37),Z2888,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z1213 96),(R u101 Z2304 101),Z2897⟩,⟨⟨(R u71 Z369 71),Z3937,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1578 u32 32),(R Z2460 u64 64),(R u57 Z3118 57)⟩,⟨⟨(R u96 (R u76 Z803 76) 96),Z4080,(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,Z1819,Z2658,(R u96 Z3306 96)⟩,⟨⟨Z1032,Z4145,Z1032,Z1032⟩,Z2026,Z2781,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1277 121),(R u14 Z2345 14),(R u57 Z2924 57)⟩,⟨⟨Z531,Z3996,Z531,Z531⟩,(R u96 Z1634 96),(R u57 Z2499 57),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z902,Z4097,Z902,Z902⟩,Z1860,Z2680,Z3351⟩,⟨⟨(R Z1074 u69 69),Z4161,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2058,Z2801,Z3666⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3883,(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R Z1391 u92 92) u123 123),Z2385,(R u121 Z2975 121)⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4015,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,(R u37 (R u1 Z1677 1) 37),Z2586,Z3211⟩,⟨⟨Z948,Z4113,Z948,Z948⟩,(R u101 Z1899 101),Z2698,Z3483⟩,⟨(R u7 Z1135 7),(R (R Z2166 u74 74) u108 108),Z2833,Z3727⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3920,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1498,Z2424,(R u28 Z3062 28)⟩,⟨⟨(R u71 Z736 71),Z4049,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1755,(R Z2641 u123 123),(R Z3262 u123 123)⟩,⟨⟨Z1000,Z4129,Z1000,Z1000⟩,(R u101 Z1938 101),Z2757,Z3550⟩,⟨(R u71 Z1174 71),(R (R Z2219 u108 108) u123 123),Z2863,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1220,(R u101 Z2313 101),Z2901⟩,⟨⟨(R u65 Z427 65),Z3983,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u96 Z1583 96),Z2476,(R u121 Z3136 121)⟩,⟨⟨(R (R Z833 u18 18) u25 25),(R Z4085 u42 42),(R (R Z833 u18 18) u25 25),(R (R Z833 u18 18) u25 25)⟩,Z1831,Z2662,Z3311⟩,⟨⟨Z1050,Z4149,Z1050,Z1050⟩,Z2031,Z2788,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1341,Z2361,(R u121 Z2932 121)⟩,⟨⟨(R u76 Z577 76),Z4001,(R u76 Z577 76),(R u76 Z577 76)⟩,(R u96 Z1642 96),(R u121 Z2519 121),Z3194⟩,⟨⟨(R Z911 u90 90),Z4101,(R Z911 u90 90),(R Z911 u90 90)⟩,(R Z1868 u108 108),Z2684,Z3384⟩,⟨⟨(R (R Z1101 u18 18) u30 30),Z4165,(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,Z2064,Z2805,Z3675⟩⟩,⟨⟨⟨Z190,Z3899,Z190,Z190⟩,(R u28 (R u26 Z1398 26) 28),Z2394,(R u57 Z3000 57)⟩,⟨⟨(R u14 (R u10 Z657 10) 14),Z4037,(R u14 (R u10 Z657 10) 14),(R u14 (R u10 Z657 10) 14)⟩,(R u101 (R u65 Z1703 65) 101),Z2591,(R Z3234 u64 64)⟩,⟨⟨Z956,Z4117,Z956,Z956⟩,(R u37 Z1906 37),(R u37 Z2712 37),Z3501⟩,⟨(R u7 Z1146 7),Z2170,Z2839,Z3756⟩⟩,⟨⟨⟨Z334,Z3924,Z334,Z334⟩,Z1535,Z2433,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u71 Z745 71),Z4054,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1761,(R Z2646 u123 123),(R u96 Z3294 96)⟩,⟨⟨Z1008,(R Z4133 u42 42),Z1008,Z1008⟩,(R u37 (R u7 Z1962 7) 37),Z2764,Z3582⟩,⟨Z1186,Z2228,(R Z2880 u64 64),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3835,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1224,(R u101 Z2322 101),Z2908⟩,⟨⟨Z512,Z3988,Z512,Z512⟩,(R u96 Z1588 96),(R Z2484 u108 108),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z849 65),Z4089,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1842,Z2666,Z3321⟩,⟨⟨Z1056,Z4153,Z1056,Z1056⟩,Z2049,Z2793,Z3651⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,Z1358,Z2372,(R u121 Z2940 121)⟩,⟨⟨(R (R (R u76 Z597 76) u92 92) u108 108),Z4007,(R (R (R u76 Z597 76) u92 92) u108 108),(R (R (R u76 Z597 76) u92 92) u108 108)⟩,(R u96 (R Z1653 u92 92) 96),(R u121 Z2532 121),Z3202⟩,⟨⟨Z924,(R Z4105 u42 42),Z924,Z924⟩,(R u37 (R Z1888 u5 5) 37),Z2688,Z3390⟩,⟨Z1120,(R u121 Z2096 121),Z2811,Z3701⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z3906,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R (R Z1469 u25 25) u30 30),Z2409,(R u57 Z3010 57)⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4041 u42 42),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,(R (R Z1734 u2 2) u42 42),Z2615,Z3239⟩,⟨⟨Z966,Z4121,Z966,Z966⟩,(R u37 Z1912 37),(R u101 Z2734 101),Z3524⟩,⟨(R u71 Z1158 71),Z2187,Z2847,Z3761⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3929,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1564,Z2437,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨(R u71 Z751 71),Z4058,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1787,Z2650,Z3298⟩,⟨⟨(R Z1017 u92 92),(R Z4137 u42 42),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u101 (R u71 Z1988 71) 101),Z2768,Z3591⟩,⟨Z1198,(R (R Z2246 u12 12) u42 42),(R Z2885 u64 64),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1228 96),(R u14 Z2333 14),(R u57 Z2919 57)⟩,⟨⟨(R u76 Z523 76),Z3992,(R u76 Z523 76),(R u76 Z523 76)⟩,Z1594,Z2488,Z3155⟩,⟨⟨Z859,Z4093,Z859,Z859⟩,Z1850,Z2676,Z3327⟩,⟨⟨Z1067,Z4157,Z1067,Z1067⟩,Z2054,Z2797,Z3656⟩⟩,⟨⟨⟨Z179,Z3879,Z179,Z179⟩,Z1384,(R Z2380 u78 78),(R u121 Z2944 121)⟩,⟨⟨Z637,Z4011,Z637,Z637⟩,(R u96 (R Z1657 u92 92) 96),(R (R Z2565 u18 18) u58 58),Z3207⟩,⟨⟨Z938,Z4109,Z938,Z938⟩,(R u101 Z1892 101),Z2692,Z3458⟩,⟨Z1125,(R u121 Z2109 121),Z2824,Z3719⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3915,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1494,Z2415,(R u57 Z3014 57)⟩,⟨⟨(R u7 Z720 7),Z4045,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1751,Z2620,Z3257⟩,⟨⟨(R u28 Z987 28),Z4125,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u101 Z1933 101),Z2748,Z3543⟩,⟨(R u71 Z1167 71),Z2195,Z2856,Z3775⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3933,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1569,(R Z2456 u64 64),(R u57 Z3111 57)⟩,⟨⟨(R u14 Z773 14),Z4062,(R u14 Z773 14),(R u14 Z773 14)⟩,Z1813,Z2654,Z3302⟩,⟨⟨(R Z1022 u92 92),Z4141,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2011,Z2772,Z3596⟩,⟨(R Z1207 u32 32),(R u37 Z2285 37),Z2889,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1215,(R u101 Z2307 101),Z2898⟩,⟨⟨(R u71 Z370 71),Z3938,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u96 Z1580 96),(R Z2461 u64 64),(R u57 Z3123 57)⟩,⟨⟨(R u96 Z804 96),Z4081,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1820,Z2659,(R u96 Z3308 96)⟩,⟨⟨Z1041,Z4146,Z1041,Z1041⟩,Z2028,Z2783,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1279 121),(R u14 Z2349 14),(R u57 Z2926 57)⟩,⟨⟨Z535,Z3997,Z535,Z535⟩,(R u96 Z1635 96),(R u57 Z2503 57),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z903,Z4098,Z903,Z903⟩,(R Z1865 u108 108),Z2681,Z3352⟩,⟨⟨(R Z1075 u69 69),Z4162,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2059,Z2802,Z3668⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3884,(R u76 Z185 76),(R u76 Z185 76)⟩,(R (R Z1392 u92 92) u123 123),Z2388,(R u121 Z2977 121)⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4016,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,(R u37 (R u1 Z1678 1) 37),Z2588,Z3231⟩,⟨⟨Z950,(R Z4114 u42 42),Z950,Z950⟩,(R u101 Z1901 101),Z2699,Z3486⟩,⟨(R u7 Z1137 7),(R (R Z2167 u74 74) u108 108),Z2834,Z3733⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3921 u42 42),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1499,Z2427,(R u28 Z3072 28)⟩,⟨⟨(R u71 Z739 71),Z4051,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1756,(R Z2642 u123 123),(R Z3263 u123 123)⟩,⟨⟨Z1002,Z4130,Z1002,Z1002⟩,(R u101 Z1939 101),Z2758,Z3572⟩,⟨(R u71 Z1175 71),(R (R Z2220 u108 108) u123 123),Z2865,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1221,(R u101 Z2316 101),Z2903⟩,⟨⟨(R u65 Z430 65),Z3985,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u96 Z1584 96),Z2477,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z840 65),(R Z4086 u42 42),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1832,Z2663,Z3317⟩,⟨⟨Z1051,Z4150,Z1051,Z1051⟩,Z2033,Z2790,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u28 Z1346 28),Z2366,(R u121 Z2933 121)⟩,⟨⟨(R (R u76 (R Z593 u74 74) 76) u92 92),Z4004,(R (R u76 (R Z593 u74 74) 76) u92 92),(R (R u76 (R Z593 u74 74) 76) u92 92)⟩,(R u96 Z1646 96),(R u121 Z2523 121),Z3198⟩,⟨⟨(R Z915 u90 90),Z4102,(R Z915 u90 90),(R Z915 u90 90)⟩,(R Z1869 u108 108),Z2685,Z3385⟩,⟨⟨(R (R Z1102 u18 18) u30 30),Z4166,(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,(R u57 Z2076 57),Z2806,Z3691⟩⟩,⟨⟨⟨Z247,Z3900,Z247,Z247⟩,(R u28 (R u26 Z1409 26) 28),Z2401,(R u57 Z3001 57)⟩,⟨⟨(R u14 (R u10 Z659 10) 14),Z4038,(R u14 (R u10 Z659 10) 14),(R u14 (R u10 Z659 10) 14)⟩,(R u101 (R u65 Z1704 65) 101),Z2592,(R Z3235 u64 64)⟩,⟨⟨Z958,Z4118,Z958,Z958⟩,(R u37 Z1907 37),(R u37 Z2716 37),Z3505⟩,⟨(R u7 Z1148 7),Z2171,Z2841,Z3758⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3925,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u96 Z1541 96),Z2434,(R (R Z3100 u92 92) u123 123)⟩,⟨⟨(R u71 Z746 71),Z4055,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1763,Z2647,Z3295⟩,⟨⟨Z1009,(R Z4134 u42 42),Z1009,Z1009⟩,(R u37 (R u7 Z1971 7) 37),Z2765,Z3583⟩,⟨Z1189,Z2229,(R Z2881 u64 64),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3837,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z1225 96),Z2325,Z2909⟩,⟨⟨(R (R Z514 u9 9) u12 12),Z3989,(R (R Z514 u9 9) u12 12),(R (R Z514 u9 9) u12 12)⟩,(R u96 Z1589 96),Z2485,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z851 65),Z4090,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1843,Z2667,Z3322⟩,⟨⟨Z1058,Z4154,Z1058,Z1058⟩,Z2051,Z2794,Z3652⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),Z3876,(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,(R Z1367 u25 25),(R Z2377 u78 78),(R u121 Z2941 121)⟩,⟨⟨(R (R (R u76 (R Z598 u74 74) 76) u92 92) u108 108),(R Z4008 u42 42),(R (R (R u76 (R Z598 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z598 u74 74) 76) u92 92) u108 108)⟩,(R u96 (R Z1654 u92 92) 96),Z2541,Z3204⟩,⟨⟨Z926,Z4106,Z926,Z926⟩,(R u101 Z1889 101),Z2689,Z3397⟩,⟨Z1122,(R u121 Z2100 121),Z2813,Z3703⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z3907,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R Z1470 u25 25) u30 30),Z2411,(R u57 Z3011 57)⟩,⟨⟨(R u7 Z713 7),Z4042,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1737 u2 2) u42 42),Z2616,Z3240⟩,⟨⟨Z969,Z4122,Z969,Z969⟩,(R u37 Z1913 37),(R u101 Z2736 101),Z3525⟩,⟨(R u71 Z1161 71),Z2191,Z2850,Z3762⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3930,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1565,Z2440,Z3105⟩,⟨⟨Z754,Z4059,Z754,Z754⟩,Z1788,Z2651,(R u96 Z3299 96)⟩,⟨⟨(R Z1018 u92 92),(R Z4138 u42 42),(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u101 (R u71 Z1997 71) 101),Z2769,Z3593⟩,⟨Z1201,Z2276,Z2886,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1231,(R u14 Z2339 14),(R u57 Z2920 57)⟩,⟨⟨(R u76 Z525 76),Z3993,(R u76 Z525 76),(R u76 Z525 76)⟩,Z1597,(R u57 Z2490 57),Z3158⟩,⟨⟨Z891,Z4094,Z891,Z891⟩,Z1854,Z2677,Z3328⟩,⟨⟨(R Z1070 u69 69),Z4158,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2055,Z2798,Z3658⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3880,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1388 u92 92),(R Z2381 u78 78),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z644,Z4012,Z644,Z644⟩,(R u96 (R Z1658 u92 92) 96),(R (R Z2566 u18 18) u58 58),Z3208⟩,⟨⟨Z944,Z4110,Z944,Z944⟩,(R u101 Z1895 101),Z2693,Z3463⟩,⟨Z1126,Z2148,Z2829,Z3721⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3916,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1495,Z2418,(R u57 Z3015 57)⟩,⟨⟨(R u7 Z722 7),Z4046,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1752,Z2623,(R Z3258 u123 123)⟩,⟨⟨(R u28 Z988 28),Z4126,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u101 Z1934 101),Z2753,Z3545⟩,⟨(R u71 Z1169 71),Z2196,Z2858,Z3776⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3934,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1571,Z2457,(R u57 Z3112 57)⟩,⟨⟨(R u96 (R u76 Z790 76) 96),Z4063,(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,Z1814,Z2655,(R u96 Z3303 96)⟩,⟨⟨Z1023,Z4142,Z1023,Z1023⟩,Z2022,Z2773,Z3609⟩,⟨Z1209,(R u37 Z2287 37),Z2892,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434072 ok2434072)
