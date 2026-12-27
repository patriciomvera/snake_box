import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2249378 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 8560262138234951729288) (lf 16779231458) (lf 12885549120)) (node (lf 32437673631771) (lf 1108007568621101206) (lf 141304224751841) (lf 139654083887216)) (node (lf 1450151) (lf 69825498701855) (lf 3342667) (lf 1450151)) (node (lf 138551351525532) (lf 15638257865) (lf 10201096216) (lf 138551351525532))) (node (node (lf 24740957888517) (lf 100344827939109294114897932) (lf 141303956299993) (lf 13422420040)) (node (lf 990879889489084556) (lf 16711885015) (lf 3482023) (lf 990879889489084556)) (node (lf 3154468903) (lf 12986944728738332016672) (lf 3424615) (lf 3154468903)) (node (lf 140200686117047) (lf 59930565189677) (lf 109961632350236) (lf 140200686117047))) (node (node (lf 11879456905) (lf 1712209) (lf 9372081034554964132026) (lf 16107044943)) (node (lf 35736342749209) (lf 136903761928345) (lf 3359011) (lf 35736342749209)) (node (lf 12953460881) (lf 1603340847951945796) (lf 3375481) (lf 12953460881)) (node (lf 1441187618644951072) (lf 69826572574827) (lf 15033172012) (lf 1441187618644951072))) (node (node (lf 100615985504407) (lf 8855446076609906966672) (lf 141304358887615) (lf 126458870415456)) (node (lf 123708011454617) (lf 139103322218715) (lf 3408193) (lf 123708011454617)) (node (lf 35737953558553) (lf 1908841) (lf 3473791) (lf 35737953558553)) (node (lf 127008023060679) (lf 62129722695761) (lf 136351656640566) (lf 127008023060679)))) (node (node (node (lf 319495) (lf 876623) (lf 17114800375) (lf 12885721152)) (node (lf 14698143899) (lf 53332287348809) (lf 141303956250849) (lf 14698143899)) (node (lf 1450121) (lf 140202833862871) (lf 3424599) (lf 1450121)) (node (lf 69823350956091) (lf 16712016073) (lf 117657945423896) (lf 69823350956091))) (node (node (lf 647199) (lf 14832738501) (lf 140754200477928) (lf 13422592072)) (node (lf 86441664369572614550798358) (lf 123709622509721) (lf 3162383) (lf 86441664369572614550798358)) (node (lf 16040468655) (lf 123710025179297) (lf 3178857) (lf 16040468655)) (node (lf 140200551833775) (lf 68727060930605) (lf 10469802012) (lf 140200551833775))) (node (node (lf 14027202705) (lf 62128917192777) (lf 16980599021) (lf 16912449615)) (node (lf 53330676293661) (lf 6376087579) (lf 3326247) (lf 53330676293661)) (node (lf 34638441930791) (lf 61029808136231) (lf 3539321) (lf 34638441930791)) (node (lf 565315) (lf 69826438324327) (lf 16643981356) (lf 565315))) (node (node (lf 118209782210711) (lf 1769668) (lf 9445881521099197104318) (lf 139653010145376)) (node (lf 8265006124671624773776) (lf 16980386013) (lf 3522881) (lf 8265006124671624773776)) (node (lf 172627486793770) (lf 66528037642343) (lf 12885426183) (lf 172627486793770)) (node (lf 1646665) (lf 13577312604388730732592) (lf 109963645616186) (lf 1646665)))) (node (node (node (lf 40133852274697) (lf 1925325) (lf 17114783975) (lf 138551351017536)) (node (lf 15944730714125) (lf 48934106505241) (lf 9482761497348356702400) (lf 15944730714125)) (node (lf 1400875) (lf 140202699579551) (lf 3375457) (lf 1400875)) (node (lf 69823350956079) (lf 16040960235) (lf 131951596797976) (lf 69823350956079))) (node (node (lf 1433745) (lf 663631) (lf 17114833147) (lf 138551887888456)) (node (lf 14966595743) (lf 15101272265) (lf 3424537) (lf 14966595743)) (node (lf 1450033) (lf 123709622460577) (lf 3285391) (lf 1450033)) (node (lf 1581121) (lf 139104396091627) (lf 138548935098396) (lf 1581121))) (node (node (lf 15944596496389) (lf 101553901283135817486237712) (lf 16980484317) (lf 123159664394326)) (node (lf 106113677910173) (lf 14967070875) (lf 3473719) (lf 106113677910173)) (node (lf 11437260579666835849238) (lf 128108608643271) (lf 3391869) (lf 11437260579666835849238)) (node (lf 55530236715013) (lf 140203907735787) (lf 105565330604086) (lf 55530236715013))) (node (node (lf 31338296188937) (lf 1540282755513507910) (lf 141304359002353) (lf 16912449636)) (node (lf 159432004911139) (lf 14832738461) (lf 3211591) (lf 159432004911139)) (node (lf 1126004372998013082) (lf 62129454227529) (lf 16643981319) (lf 1126004372998013082)) (node (lf 99135754527527676485877768) (lf 9445818464107210014896) (lf 12483067962) (lf 99135754527527676485877768)))) (node (node (node (lf 13490135177) (lf 128657491869900) (lf 16577781943) (lf 819267)) (node (lf 10537361549) (lf 66526963769369) (lf 3326211) (lf 10537361549)) (node (lf 1351139265060642858) (lf 1843297) (lf 3514795) (lf 1351139265060642858)) (node (lf 69823216705583) (lf 15772442795) (lf 10469343260) (lf 69823216705583))) (node (node (lf 3288473609) (lf 1712335) (lf 17114816747) (lf 15034081376)) (node (lf 14966579351) (lf 14564270233) (lf 3277083) (lf 14966579351)) (node (lf 62126769446957) (lf 9445746397716005126304) (lf 3482023) (lf 62126769446957)) (node (lf 1441187619047669808) (lf 138554371817676) (lf 12885426220) (lf 1441187619047669808))) (node (node (lf 47832447049751) (lf 132506252353681) (lf 210015244632126) (lf 136353804124246)) (node (lf 106113677893777) (lf 53332555816989) (lf 3440955) (lf 106113677893777)) (node (lf 135252682399910) (lf 8781695141208057757862) (lf 3506557) (lf 135252682399910)) (node (lf 1630279) (lf 8855513644349823500462) (lf 123157516910646) (lf 1630279))) (node (node (lf 118757994471574) (lf 122610110881991) (lf 141304358969537) (lf 138553901154406)) (node (lf 10847144907794593103878) (lf 53332690034775) (lf 3457353) (lf 10847144907794593103878)) (node (lf 1581213) (lf 136905372803303) (lf 10200907800) (lf 1581213)) (node (lf 128107668906181) (lf 9445818463007429755056) (lf 138550948364346) (lf 128107668906181))))) (node (node (node (node (lf 1409359877) (lf 8560262142083443769480) (lf 1024121) (lf 13893107776)) (node (lf 50031738724379) (lf 1108004270018969750) (lf 141304224751809) (lf 138555109113976)) (node (lf 1368201) (lf 69825364451415) (lf 3457357) (lf 1368201)) (node (lf 1564735) (lf 136905372803273) (lf 109961363914776) (lf 1564735))) (node (node (lf 42334217805837) (lf 14027432133) (lf 136905775456473) (lf 13893173320)) (node (lf 1302559) (lf 14564384921) (lf 3547567) (lf 1302559)) (node (lf 7449468971) (lf 12986944727638820388896) (lf 3457383) (lf 7449468971)) (node (lf 140200686117023) (lf 68726792478765) (lf 13892812828) (lf 140200686117023))) (node (node (lf 14026940553) (lf 53331750395977) (lf 2072701) (lf 16107823216)) (node (lf 35736342732825) (lf 9150593986187843141784) (lf 3391779) (lf 35736342732825)) (node (lf 16174817457) (lf 1892455) (lf 3424633) (lf 16174817457)) (node (lf 17248559295) (lf 69826572574823) (lf 819244) (lf 17248559295))) (node (node (lf 118209782161559) (lf 14832836805) (lf 9445881521099734106334) (lf 131956428636256)) (node (lf 7084274890716363292816) (lf 16980353243) (lf 3440961) (lf 7084274890716363292816)) (node (lf 66524816023607) (lf 62129454243941) (lf 3506559) (lf 66524816023607)) (node (lf 117661570236615) (lf 13577312605488510992464) (lf 138550679928886) (lf 117661570236615)))) (node (node (node (lf 581639) (lf 12175328519692063703106) (lf 16712130791) (lf 126456722931776)) (node (lf 981886983952629915) (lf 66526963769431) (lf 141303956250817) (lf 981886983952629915)) (node (lf 1908913) (lf 140202833862815) (lf 3473751) (lf 1908913)) (node (lf 35738356211759) (lf 1925227) (lf 123155503644696) (lf 35738356211759))) (node (node (lf 647215) (lf 15906480325) (lf 140754200477912) (lf 126457259802696)) (node (lf 10805829787) (lf 136903762043081) (lf 3211535) (lf 10805829787)) (node (lf 12819226791) (lf 123709890961617) (lf 3457387) (lf 12819226791)) (node (lf 140200551833759) (lf 68726792429613) (lf 126454307012636) (lf 140200551833759))) (node (node (lf 7674638256168252833928) (lf 53331750363153) (lf 16980599005) (lf 16913129596)) (node (lf 53328528744465) (lf 14967087323) (lf 3391789) (lf 53328528744465)) (node (lf 1396149973103861798) (lf 1612349146718330950) (lf 3187075) (lf 1396149973103861798)) (node (lf 581699) (lf 69826438291503) (lf 16912449580) (lf 581699))) (node (node (lf 963870386419859607) (lf 1802436) (lf 9445881518900173848766) (lf 15435874404)) (node (lf 8265006124671624741008) (lf 15101304989) (lf 3547567) (lf 8265006124671624741008)) (node (lf 172627486793754) (lf 62129454243913) (lf 13422362631) (lf 172627486793754)) (node (lf 57729796874311) (lf 132507192107217) (lf 13893058618) (lf 57729796874311)))) (node (node (node (lf 9740205138888510980100) (lf 1794255) (lf 17114783959) (lf 139650862661696)) (node (lf 10478164982626875818004) (lf 66526426882073) (lf 3195139) (lf 10478164982626875818004)) (node (lf 32438747504683) (lf 8265145767599913156766) (lf 3408225) (lf 32438747504683)) (node (lf 34638576148527) (lf 15906726115) (lf 136349643374616) (lf 34638576148527))) (node (node (lf 1433759) (lf 647239) (lf 16980599019) (lf 139651399532616)) (node (lf 12819095707) (lf 16711950553) (lf 3473689) (lf 12819095707)) (node (lf 35737416622125) (lf 141302345375905) (lf 3342703) (lf 35737416622125)) (node (lf 35738356228145) (lf 139104396091597) (lf 139648446742556) (lf 35738356228145))) (node (node (lf 1237015) (lf 132506252353741) (lf 1153060609606910172) (lf 14362116182)) (node (lf 123705863954589) (lf 1126021967399051418) (lf 3506487) (lf 123705863954589)) (node (lf 1396149973036613654) (lf 131407277777063) (lf 3416479) (lf 1396149973036613654)) (node (lf 11953940561512599404548) (lf 140203907735783) (lf 109963377180726) (lf 11953940561512599404548))) (node (node (lf 84628054252200188107210772) (lf 1540282755513507862) (lf 141304359002337) (lf 17046683748)) (node (lf 1368103) (lf 16980353181) (lf 3227975) (lf 1368103)) (node (lf 1581243) (lf 66527500738633) (lf 16912449543) (lf 1581243)) (node (lf 119310502125765) (lf 8892402629997261095088) (lf 126456320278586) (lf 119310502125765)))) (node (node (node (lf 109961364504713) (lf 1679437) (lf 16577650871) (lf 16643981379)) (node (lf 14832345243) (lf 66526426767385) (lf 3350935) (lf 14832345243)) (node (lf 1351139265060642828) (lf 12986944728738600517712) (lf 3391845) (lf 1351139265060642828)) (node (lf 140200686117051) (lf 9224444023324234498218) (lf 100066027552796) (lf 140200686117051))) (node (node (lf 3288604689) (lf 1695943) (lf 17114816731) (lf 819279)) (node (lf 14966841503) (lf 16711884953) (lf 3391773) (lf 14966841503)) (node (lf 62125695672337) (lf 9445746396616225063072) (lf 3506545) (lf 62125695672337)) (node (lf 1441187619047669792) (lf 138554573168844) (lf 13422362668) (lf 1441187619047669792))) (node (node (lf 10671562903) (lf 8855446076609906966728) (lf 210015244501054) (lf 138552827412566)) (node (lf 123705863938193) (lf 68725987057741) (lf 3522875) (lf 123705863938193)) (node (lf 135252682399894) (lf 9076843046387410583718) (lf 3359103) (lf 135252682399894)) (node (lf 56630687899719) (lf 9372026984762365821102) (lf 12214632502) (lf 56630687899719))) (node (node (lf 118757524684936) (lf 122610110881943) (lf 141304358904033) (lf 139653412798566)) (node (lf 12282355879) (lf 69825498701915) (lf 3490121) (lf 12282355879)) (node (lf 2072769) (lf 16175145191) (lf 100065759117336) (lf 2072769)) (node (lf 119310502109321) (lf 2056439) (lf 139650460008506) (lf 119310502109321))))) (node (node (node (node (lf 73735) (lf 647245) (lf 991333) (lf 117660629778496)) (node (lf 1270064574955225115) (lf 1108007568553853078) (lf 141304224686305) (lf 139654620758136)) (node (lf 1908903) (lf 69825364418591) (lf 3211601) (lf 1908903)) (node (lf 35738356244535) (lf 16712081641) (lf 10201194520) (lf 35738356244535))) (node (node (lf 13691486349) (lf 14832771277) (lf 141303956185305) (lf 117661166649416)) (node (lf 2214846491) (lf 123709622509769) (lf 3383707) (lf 2214846491)) (node (lf 7449468967) (lf 123710025212121) (lf 3506535) (lf 7449468967)) (node (lf 105015911309487) (lf 68727060930661) (lf 117658213859356) (lf 105015911309487))) (node (node (lf 11879587985) (lf 62127843418185) (lf 208915598770268) (lf 16643981391)) (node (lf 53328528777241) (lf 6376104027) (lf 3227943) (lf 53328528777241)) (node (lf 16174686353) (lf 61029942616103) (lf 3449251) (lf 16174686353)) (node (lf 17248559265) (lf 62129856897071) (lf 15435874348) (lf 17248559265))) (node (node (lf 12282224791) (lf 14765719748) (lf 9445881521099734106302) (lf 136354475212896)) (node (lf 8264866511433774596240) (lf 14832853149) (lf 3473729) (lf 8264866511433774596240)) (node (lf 66524279136281) (lf 66527500755045) (lf 3539327) (lf 66524279136281)) (node (lf 126457663258823) (lf 13577312605488510992432) (lf 139650191573046) (lf 126457663258823)))) (node (node (node (lf 1122313) (lf 1695949) (lf 16712130775) (lf 131954281152576)) (node (lf 1286173) (lf 53332287348761) (lf 141303956119745) (lf 1286173)) (node (lf 1908873) (lf 140202699612375) (lf 3490135) (lf 1908873)) (node (lf 35738356211743) (lf 7449960491) (lf 10201366552) (lf 35738356211743))) (node (node (lf 9961593105864873607174) (lf 13758931085) (lf 136905708339416) (lf 131954818023496)) (node (lf 10805829783) (lf 119311441666201) (lf 3244303) (lf 10805829783)) (node (lf 16040452263) (lf 123709890961569) (lf 3539307) (lf 16040452263)) (node (lf 7084410014100092207262) (lf 59930162339885) (lf 131951865233436) (lf 7084410014100092207262))) (node (node (lf 1269911) (lf 62127843385361) (lf 17249050861) (lf 17046683727)) (node (lf 53330676293657) (lf 16846135515) (lf 3359031) (lf 53330676293657)) (node (lf 1396149973103861782) (lf 1612349146718330918) (lf 3219847) (lf 1396149973103861782)) (node (lf 1613893) (lf 110620845065368920025317422) (lf 17046683692) (lf 1613893))) (node (node (lf 1253401) (lf 14765719748) (lf 9408965512754617893054) (lf 16107044964)) (node (lf 8265006124671490523280) (lf 139103322218701) (lf 3227973) (lf 8265006124671490523280)) (node (lf 12819325083) (lf 66527500755017) (lf 14362001415) (lf 12819325083)) (node (lf 99135754527527676485877828) (lf 132507192074417) (lf 117660227125306) (lf 99135754527527676485877828)))) (node (node (node (lf 10268844169) (lf 1925327) (lf 17114783927) (lf 13422362691)) (node (lf 10478164982626875768844) (lf 66526963769417) (lf 3227907) (lf 10478164982626875768844)) (node (lf 32438613270563) (lf 9371954918371161129118) (lf 3440993) (lf 32438613270563)) (node (lf 34638576148511) (lf 16040943843) (lf 138548666662936) (lf 34638576148511))) (node (node (lf 113261375897744) (lf 778319) (lf 16980599003) (lf 14362001487)) (node (lf 14966579355) (lf 15101272217) (lf 3490073) (lf 14966579355)) (node (lf 62125695688749) (lf 9445746397716005191888) (lf 3375473) (lf 62125695688749)) (node (lf 35737953509409) (lf 138554573168874) (lf 12214255660) (lf 35737953509409))) (node (node (lf 30238650343447) (lf 132506252353737) (lf 2089087) (lf 126458199326806)) (node (lf 106113677910169) (lf 1810525) (lf 3522871) (lf 106113677910169)) (node (lf 105015642742935) (lf 9076870068535266394310) (lf 3441021) (lf 105015642742935)) (node (lf 13758963909) (lf 140203907735727) (lf 13893025846) (lf 13758963909))) (node (node (lf 84628054252200188107210760) (lf 1540279456911376406) (lf 141304358969585) (lf 131956831289446)) (node (lf 56628540137507) (lf 9298167940976811278492) (lf 3375433) (lf 56628540137507)) (node (lf 1532061) (lf 66528037642313) (lf 17046683655) (lf 1532061)) (node (lf 119310502125705) (lf 9445818464107209818288) (lf 131953878499386) (lf 119310502125705)))) (node (node (node (lf 24740152582149) (lf 6241787981) (lf 2039929) (lf 16912449603)) (node (lf 14832378013) (lf 15101272279) (lf 3416479) (lf 14832378013)) (node (lf 3288719399) (lf 106389051217826615441096736) (lf 3359079) (lf 3288719399)) (node (lf 106115691372719) (lf 1941613) (lf 102265050841116) (lf 106115691372719))) (node (node (lf 11879456909) (lf 1827023) (lf 17114816699) (lf 1695844)) (node (lf 1318945) (lf 136904298930377) (lf 3440927) (lf 1318945)) (node (lf 12953460911) (lf 15772475619) (lf 3539313) (lf 12953460911)) (node (lf 1441187619047604256) (lf 1957999) (lf 647212) (lf 1441187619047604256))) (node (node (lf 12282175639) (lf 8265082710607389065360) (lf 1720444884026638398) (lf 139652339056726)) (node (lf 106113677861009) (lf 53332555702301) (lf 3350935) (lf 106113677861009)) (node (lf 135252212498582) (lf 9076870068535266164902) (lf 3383707) (lf 135252212498582)) (node (lf 98531217785703672605851654) (lf 9372022478413690945710) (lf 126456051843126) (lf 98531217785703672605851654))) (node (node (lf 118757994471560) (lf 1108007568621101254) (lf 141304358772929) (lf 136355548954736)) (node (lf 15503646887) (lf 69825498701911) (lf 3195211) (lf 15503646887)) (node (lf 16980123805) (lf 136904835915977) (lf 102264782405656) (lf 16980123805)) (node (lf 128106595131529) (lf 2023651) (lf 12885450816) (lf 128106595131529))))) (node (node (node (node (lf 188423) (lf 745551) (lf 1024101) (lf 123158187999296)) (node (lf 10671595675) (lf 1777753) (lf 141304224686273) (lf 139654889193596)) (node (lf 15637815463) (lf 140202833862875) (lf 3359063) (lf 15637815463)) (node (lf 35738356244511) (lf 16175145161) (lf 13892780056) (lf 35738356244511))) (node (node (lf 647185) (lf 15906513101) (lf 1153058410315186392) (lf 123158724870216)) (node (lf 6375596059) (lf 136904298930391) (lf 3178761) (lf 6375596059)) (node (lf 12819243183) (lf 123710025179345) (lf 3539303) (lf 12819243183)) (node (lf 140200551866551) (lf 62129722662957) (lf 123155772080156) (lf 140200551866551))) (node (node (lf 14027071633) (lf 62128917192781) (lf 17249050875) (lf 16644694136)) (node (lf 53328528777233) (lf 6241869851) (lf 3260711) (lf 53328528777233)) (node (lf 1499191) (lf 57731273252903) (lf 3506553) (lf 1499191)) (node (lf 1153027620231053472) (lf 69826572574767) (lf 16107044908) (lf 1153027620231053472))) (node (node (lf 14429905047) (lf 1802456) (lf 9445881521099733975230) (lf 138553498501216)) (node (lf 8265006124671624773784) (lf 15101305037) (lf 3506497) (lf 8265006124671624773784)) (node (lf 66524816023577) (lf 57731273498697) (lf 10200743943) (lf 66524816023577)) (node (lf 126458200178887) (lf 13577312605488242360368) (lf 105565599039546) (lf 126458200178887)))) (node (node (node (lf 40133852209157) (lf 1794253) (lf 16712130743) (lf 136352327729216)) (node (lf 51129505521691) (lf 66526426882121) (lf 9482770506746634698944) (lf 51129505521691)) (node (lf 127555161342088) (lf 140202699612319) (lf 3539287) (lf 127555161342088)) (node (lf 69823350956087) (lf 1630363545496281130) (lf 126454038577176) (lf 69823350956087))) (node (node (lf 1302673) (lf 15906611405) (lf 140754200363224) (lf 136352864600136)) (node (lf 12819112095) (lf 136903762043033) (lf 3326223) (lf 12819112095)) (node (lf 16040583343) (lf 141302345474209) (lf 3211631) (lf 16040583343)) (node (lf 9371810785588751483038) (lf 68726792233005) (lf 136349911810076) (lf 9371810785588751483038))) (node (node (lf 1261718) (lf 62128917192721) (lf 17249050845) (lf 17047347326)) (node (lf 88521357631641) (lf 16846151899) (lf 3424567) (lf 88521357631641)) (node (lf 1396146674501730326) (lf 1612345848116068390) (lf 3375485) (lf 1396146674501730326)) (node (lf 55530505183301) (lf 132507192090855) (lf 102266795671606) (lf 55530505183301))) (node (node (lf 31337759301641) (lf 1761367) (lf 141304359002361) (lf 16643981412)) (node (lf 2886000675) (lf 16980353229) (lf 3162439) (lf 2886000675)) (node (lf 16845889723) (lf 66528037642341) (lf 819207) (lf 16845889723)) (node (lf 99135754527523827993837576) (lf 9445818464107210014928) (lf 123157785346106) (lf 99135754527523827993837576)))) (node (node (node (lf 13490069641) (lf 1925339) (lf 16577781975) (lf 14362001475)) (node (lf 10805813403) (lf 53332287234073) (lf 3252619) (lf 10805813403)) (node (lf 58827831877675) (lf 9371950412022486253726) (lf 3490145) (lf 58827831877675)) (node (lf 69823216705591) (lf 16846282987) (lf 139648178307096) (lf 69823216705591))) (node (node (lf 1187857) (lf 909391) (lf 16980598971) (lf 14362992726)) (node (lf 12819095703) (lf 16711885001) (lf 3522841) (lf 12819095703)) (node (lf 35737416605713) (lf 9445746397716005191840) (lf 3457393) (lf 35737416605713)) (node (lf 11806208975238511067168) (lf 131957302051020) (lf 12482723884) (lf 11806208975238511067168))) (node (node (lf 47832447000599) (lf 132505178546321) (lf 210015244632158) (lf 131955757547606)) (node (lf 88521223381137) (lf 68725987057755) (lf 3359035) (lf 88521223381137)) (node (lf 104465886920854) (lf 9076870068535266394278) (lf 3473789) (lf 104465886920854)) (node (lf 13691846853) (lf 140203773485287) (lf 117659958689846) (lf 13691846853))) (node (node (lf 87971199107208) (lf 12617996333166656798742) (lf 141304358969569) (lf 136354877866086)) (node (lf 56628540203047) (lf 1826911) (lf 3424585) (lf 56628540203047)) (node (lf 2072763) (lf 13282160193960349040712) (lf 85772107743256) (lf 2072763)) (node (lf 119311039013061) (lf 9445818464106941382832) (lf 136351925076026) (lf 119311039013061)))) (node (node (node (lf 24740957921293) (lf 5167947789) (lf 1693419987324829752) (lf 17046683715)) (node (lf 14832345229) (lf 14564384969) (lf 3449251) (lf 14832345229)) (node (lf 7449485359) (lf 12986944728738600517664) (lf 3408231) (lf 7449485359)) (node (lf 106115691372703) (lf 62129722712109) (lf 105563585773596) (lf 106115691372703))) (node (node (lf 10805715081) (lf 1958095) (lf 16846119099) (lf 15436734566)) (node (lf 53328528793629) (lf 136904298930329) (lf 3490079) (lf 53328528793629)) (node (lf 16174686383) (lf 15705358563) (lf 3252619) (lf 16174686383)) (node (lf 11806208975238511067168) (lf 62129856929895) (lf 14362001452) (lf 11806208975238511067168))) (node (node (lf 14429659287) (lf 8855378520966094717072) (lf 1720444884026638398) (lf 15033204832)) (node (lf 123705863905425) (lf 68725987057693) (lf 3375425) (lf 123705863905425)) (node (lf 1107989974220062870) (lf 9076870067985174806694) (lf 3441023) (lf 1107989974220062870)) (node (lf 98531217821735768159698950) (lf 1974385) (lf 131953610063926) (lf 98531217821735768159698950))) (node (node (lf 1269787) (lf 999917878962077846) (lf 141304224751857) (lf 138554572243056)) (node (lf 126456052433063) (lf 53332690001951) (lf 3244363) (lf 126456052433063)) (node (lf 2072733) (lf 16712016103) (lf 105563317338136) (lf 2072733)) (node (lf 8560226109437932765320) (lf 2056419) (lf 109964048269376) (lf 8560226109437932765320))))))
set_option maxRecDepth 524288 in
private def p2249378 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbdc13e4305883601a40ad42cd859a0b2c2334303860a0c0c24e477781e6043a3bac5ef0bf60bf42f64773847e08ec1ae470582b605640308704833b067c0ce80348dd705043754397882a11a4233823f072e056407e83d888d706a40d5803488d311ac1fd84688ee308fc11c83f68edf050401a476d87560ea4336476b84920fa23b4c1450ecf005c08744ed8a7e13b23b2c36b03b607b4138850709e91d8e1fd87618766114a371c3850dc51406280820a8d5b1d2c35681ba8ebf0a7c133475d85c60b4a3adc24b03e11bc60ae815b02561bc23acc10302ad08061608389003208020dbc161030a06dc356874a8eaf0e0c15e842e8eab0a9c215475387f61d3e24584968e97015c0a6474783b60d3a28ec3fb0566123421544b18a8a12c2250c4310ce610c425086690a3a12de20286848947128c25b46a78272059c249451d87f61296159842a89431a9c21884370bf61d3c34287530e8e0e241bf83850c6619cc33d86810492148432e817b03b6184c2e683a702720fa429a8537094a128428e84e5069e06f4079874a8ea70d843a3c4310e9e1d1c342474f88621c223a6c1db06951c2620286728d4f10c432784330d4e1c2405e874f0b2e1d34334817f0b6603243a8c17b0c251d3e218817b0c26030c0bf85b28e9b0ad419d822304c91d2e1fd8183030a05642f2474981fa05623a3c3fb08511d1623f84968e871204334474184920c8a39fc06702b913fe27f820a8e7b030c0dd473b87120b042164739855e10aa39bc2bf085512d628c84b4812b025425847358d5a06e2399c2e304d51cc61e182fd07ce09c429a85078aba141a397c4050b511cb61e883b107dd1cae1cb8400827f04fc01a472983421192393c38707f11c961d887238766086222ec3c305fa1172390c24f07d103b60f3838103c5039e073802f01d902d605a82d106291c7e0968129021d0cce05683328e3b065c0a6471b87860f8a38cc41b02b51c5e27e820a8e2b11cc184841308cd1c4e0cb86128e2310dc21e86868e1f0bf422d470d881e056a385c1a702b5156e252855b08b51c0e1c487028dbf1b7c3034709886610d410c470787d20d3c255c4ab0a391c1607d80348e070b04217439d873a0b542294701882a06ac0ad46ff845608a422946fd8862114a37dc6f7085905c621e81708df3078420b82828def102c20681e686670ccc07446f5880a163236fc6df0c211bbe07d86ee8de7049c378c0af00691bbe0ce81568ddb08e411d82028dd704f401a451b8aa6146a374c30908260a02373c4e10997154c26546e5856e0e24371c47f085d1b8615e86df890210ba36ec483085d1b6e0bd86308db30ae403d453182860fda263c531098d18ae31581b88dab103c21546d3894e06f22b5c49f0a21148620684bb854210aa255c55d0a691276016820b0956153427e444789d207021a8c1bb0d5a0532049c2eb04cd024615986d6803f16ec00f85ff02f61b5200fc6d30c62111c17482ef0c4e007c20486330a42160c15d81d704d1007e3698631088e112c31186a705aa05fc2d086d902ee17a41a886210c2a15ac2008629072a125c3168139074e007c0c1818908ca18ca00fc1bd09be1384252849d09ae12ec265816b02d2046c08a81130122007c04944478da618c40bb85e906a209ac133828705660aec15086270b0618940eb822b08a60fec2188429092e18cc1b0862d03120bf422346d9818603242c1862705761b5e174826686a30d4436ac6310da7101c31446d1863e1b3e27385178a32145a2a8c2bb0859144e2a885530a251b3624f85348d970f0c0de862b894e1162290c40d081e18942e982fd0d89129e253855a8a13151429044d58946135224fc55d0ab5111e36285d308b6157c24f850904e6014c365815c86a318a4202862f090617fc240862708de18cc23f862d088e160c1a8840b081a103c31586250ba60f0c14682fd00ae063c35fc6bf08b1111e15d826704d20bbc0eb43518c52101431784830bfe120431380cd08de18cc23f862d088e16ec09c81bd09be12942ad845908b60f0c17e862b0c4a0a841a846cb81e603f431583c3069a11642a1c5210a8a157a223c18902ee17a21ccc399067d0d46202862f085a1204313846f0c660bdc17e862504fa0d44223840089270704249841e899b15142a143458376137c27184a5093e13342ad8543029611641a2841e8d93129428382728d8f0bf418f46c582c2063c02b845b029a1b0e2af84cf8a8a133a360c0fd02b20d6c1ae833d025e0f6a35fc273095f157c254c5450a11129e2ae84de802700b400984a90a96129a24dc02d093612ba35ec2df063d1aee20484288d73051400a810e8d6f138435ac5530aa11ace15d842a8d630cfc20046af8aba1472356c4df0d57157426646a980ba057224bc3850851124e2a180958a8a138a049c095012600840408001800200b4249854d095512560008497092913a625184e88d4f0b8c17782188d4b014c0a646a3805e00c40d646a183ae099234fc2e908a51a7607f810e8d3709640a283f68933082c28080010936126234cc4050c51036e201863081a7036c06980348d2f0dec07e810e8d2b015c14682748d2703dc1e2834c8d23091c16e83228d1f0b6417c831e8d1b1a3414582950c491a36328828f0c4d1a2e345866b06d219b2345c36f06ca19d2344c1390371) (q (ReplayFast.packedGroup 6 0x14c2392c6470e491ff621d841308011fee16c82fb063d131603e80ad00f50366262802c81a3036406880348ff30a8421647778542099a0a7c777029d1fde06681c08f670dfc3d947f5881a10a23f9c3630fcd1fc625387548fdf123421747ed839a099229fc0570522076c29f47eb819a1c3c03a84a3894615923f4c45b0ad60c7a3c0c78108b11f9e37d83c30f011f9620682aa8fc7127c37d42758a0e09d23f0c40908ea125a39bc40908ee1cda3efc40908f21aca17cc2ff05f212723d3c0cd0f4d1f76207849686a7103c21c843b02b20c4c2348353070a0f623edc0ad02b51f6613d815a8faf103c3d4471783b61c5a3eac50704e11f4e1c487d1856e10b21e3c3c7078212723e7c24906d61c6a3e6c0c50d790d761bf835c8f97118409781ae850b019c14242ab85561ea23e4c36b03b607c23e3c36307860d2a3a6c3c30e990fee1fd82768f8b092419047c38d9e0c8235fc15902ba060c02986be8f8303f40ae47bf87861e523dec56b06411eee0ed84ae8f730dfc21647b7867a10023dac2e304cd1ece1c481e48f5b1e2c1a6412987f20fbc09483dc8d930a343aa86c909bd1dd61c484288d9b1b3422e473188160dfc21443e789560f9a362c46308ca0bdc0c183210d9e06fa2fac2f708c517ce1d383e4895712ac1a545ef869617b6292850304e1154e20685528b6f02c418b459d818a01ca223c49f0e1d0fee281852481cf17c420385f901ce096e0bd85e681cf039c2e787ad0bee0fec13482bb0afa05842f886c5080e17e42f5873304d60bbc10c8433012217bc179859d018a0a842f682b70bd2100419e844f0be616dc24b81db0bea1a5409c84470a1d039e2f887ad0bee1b1420385f90bd60fec399826b05de08642198269054217b415b85e905e60aec14380910bde05ec20085e701ce0cf422780250b6e17cc214849706ce076c082810d021617d412d81590096092409c846b0e6217ea362c7ad0bee0fec13482a10bda0aec2be85f1080e17e40488409081e05ec2fd87750b9e1b142f343fb8f5a17dc2f884070bf20fec15b82670dff0e24227842e884b11bc21543fb8f621eb42fb83fb0be2101c2fc80910542078c37f87ad0bee0a842f682bb0afa17c420385f90bd6120c237842508fe179c2fd87750d8a14ac2e746ff87f6075c3d685f7054217b415d857d0be2101c2fc80910dfe10c4250817b0eea179c36285cf0ecb0dfc3be43fb8bd21eb42fb85f1080e17e404885ef0be61ecc2f6828903b61d941fd84310bf61dd438b83c30e8a17d23d9c2a10f63099c11481d68ecb17a42f881cd0bde101c2fc87ad0bee09bc14487650bea11fc3cbc6ff03ad1d962f681db0bde09241b5876503da0bdc3ba84f5081211bc357879708c51ebe02982f704fd1eb620285f08f570ae413447a9871210b23d3c13907521e960de87a387d21e8627c84e48f3f1034150827c827f051409f4001801e00023cec057052605443cdc4d30f33140c139445788ae1b341f14797877a0d2a3cac2fd08ad14fe29f814e8f27103c216479180ce1be23c7c1970d771c3c0cac6c30e95064e23c86ba830f06540c9802c814b061c0dd80a502d51e361e8843908c51e2e0798158854b0c24152447b8cda197c23d86728f130f0422c43378c7618642b7849c854b0a9419b478781861a9a060c0c103751e1632582188eab03340dd47238cda18f439144c7819206ea002c007000a01d225cc17b02fe167a164c17f0b3108c6118823506410216206875480ab06140dd84df0d56135c24f871d029605a40b5878508b6116402a812501de0b2404280f9098e12e23c2c1890df501be037827486fb0af41be41c3838605621bec37d08591e0e1e184568f031b341f2477f877a11923bec40f08511dee204840f0bc901a603482828ed3045c24e475d83121c3a3abc39107b11cb606680c30b4d01a6034831504f91c5e22b84af895e09c2180c24b04860c0237dc3c308b11bde01684f303b90c0617d8301093903c608a80f08d83120c23786128abb180c10c45538556109a259c4c10965153623f83790851152e0c182f708cd151624184810c0d14fe269850304e914e609c83e88a6f102c206865486ab10441eb835484ff09fc140841703c905c60d38170845f08bc296c22b04d50d661ac83fd06b914ae20c86c08a4708ec37d4519886a1d72076c23b01d9137611d86f683cf08ec0f341e38476078a0f2c23b03c9077e11981de83bb08cc0ee41df8396077a0eec1cb03b9132626e84c8898b14fc26244f38a7e13ca286c54d0e2d13be2a584ee89ef151427b44bd8aa612f2256c5190959140e28c850c89f7146427d44bf8a7212fa110c539044113e629c8536898714e429144c18a7213e2078c55d01e10e3e296838e897f14ac1c742218a060882078c4c101e112f626180f0815312f405444ad897e02a2016c4ad0059082e11b820a8027001400946f3870e1da2199c4710e59011e023833281f3002407c4251846209421e6c2370799074e0e481d283bf002c0ef41dd80160772275c4890ead097e11c825e84bb08e412e42618472098212dc23904b50f6611f83d8862b08f418a43db847e0f6a18bc23d062d0c4e11e831287bb08fc1ee40b5847a02d223ec1a108fa071a26dc4eb09b5135e2ae84d68a5f011437944fd80ce056a105c20b079a13f42a6852e8ef3) (ReplayFast.packedGroup 6 0x1c635f873107be034403881a3033605e4290806b0812013c045821708761ac209ec1db0a061a52051c34b04ee0ef42fa40718d7e0f7c06887b1032601c435f8409085605e4159813c80e310241ef873108560a1c214836108aa05042508711087210ec2b986490c3a18c433c85e301ce0f643c2846904360bdc13d865b03b6015c0838277077e0f14287850b0a0e136c26084c30a220d3c0a4851d0cce0c4c12480a303e20044038849d063a0b1c0b5427b881212ea0a0c4090e6210ac143842906c2119c23282f7077a05ec31886790bc6041c150865a820f076c02b83fb069503460d0840903520e5c11e842904f605040688107038d09ee204842b035206841cb823d06520c2c3b7847c8283068409e8397047a050209ec031006604f43ff414183421024214839704f6041e0a08107006a02e40ab427b83420e5c204842b0852071c3ed827b0fb20d4a13dc4090342071c3ed83970e6210ac39483d9042e0c4c13d870c8a27092428947b18d7e1cc42c78409092e064c40b85950b1a16443d887f3074e15e23f9c5830b22162c1248431081210a41b085210b12076c3f9881b877a119423180bb0626202e107821705c60edc22947f389560f8a3d8c40909491afe23786bf10311e563d882688d7f1afc0c987f30f2a1b7a402c249052e144a3cac37f08ee11e4237840908aa04140ac81830f291fce23c846f0fdd1afe23c846f03261b7c35f87ef8fde1e8a289c0c505be0c8c28984448fdf20240b085aa8f47178c0b086108e0f17fc0b085d28d7f1024216847708f211bc22a870702ba05640c1806703c61afc3cac795003e101c304865f0b8619ac124836b0f4d1e5641586110c62199c33c8671105203340de824906d60e9c3d1470788de11e423b80fd01e611541508795105618c433386790ce220a432d824903b60dac1d387068f2b03f4079847708f2007c203865f0ca6170c335881504920ea40ed836b0e0d06a607d81a902b11b7e23a866d08aa20b235fc475081203f440543cb872a10020dac15902ba02dc3e5419183220f2c22c41b380ca1c020c9c7e5032616240d983891062165c0da85950dc2162c29bc17b0afe05fc36980c90aed06d60c988310b2e06d40d983890a6e162c15e87ef0f261ea42bf857b0816063c2c7858d074a1fca29bc1931062165c22187e5036a0f7c0d9838906320adc3e9842f0f26102c247857b0b1e06c42c683c306c61afc1d281490f01064e417883b071214dc36f879503261e660bd86868f2b184c308872b8812206a36fc5370fa61b3620488268a6f1b3429b85ab880e176a29bc6cd107606d440487d30fca0e240bc817301ce065c15b840b0fde208c36f87950a6e16ac402870e8dbf101c37d86530b520a3440246cd8fa606d441d883d0366207c0bd881f07121f94395840b0c0a182c2dc8057056e0f0c36f860906c61e641d381490d9a0f9240fc40b0fca0e2432d86110cf2015c15b83c3085e1fbc40f8671051a0d8c3cc814908ba158427c83e5074e172a41ec3890ba2178c15b86dc907705843e9840f056e099c2ed86ff080e178a369c17701ce1d740c486d2904305fc2cd41b58712204441083db080e06d241cc4070cd920c620487d2904320c4410859108fe1652410c8310712058415b87931042177a41bc189106b05d407348338cce11fc3314831880e16340b0882f0bb506ce0d9882f881e1f4a416c407105a11fc3f08686905b19fc2378680905720a409c86c10c2120a62e5846f0b99205630481390b85202e0d2835887b70f6c24584830cfd0f6e306847f0c2106d6304848b0cd906ce40a880b036206cc0da81610bee13ac3f082b70fa6176440e83db104b099c14682fd05aa1fa2405c8130712205441282b7071210b4206840904ce0b5437f865b0bc61844343848d02f205cc40f85b101ce0a3417e880a904b20942468808904b0adc2168409081610344118825080e194a412c825104f101c3394825851a101c2ed866b0c12122c0bc81730cda16a40738805032e1bea411c4070cbd208623f85e2903f151433345f782c217da40ec61302c2179240dc46f0851205640988151033165440bc4070b192056241847f0afe164409c857890270e24408c2b7085d203e23c848b0d011b0e02b819702a61b0c387480d847e08f4231480b818a065c3f4412d87f20fdc096839107b9202620386088fff03940e3479985fa0f0c1a687990a491e562058537051a19820a9c19702a51dce20386108e570a1c21786dd0a8a0a3430246bf885e15fc2cb85890b1e16343f7848b0b1616441e187950a860d361b1834c8bef16d409c85de87b7103c20685d702c216220fac17702f617dc0c4860e83870a7436b41a582b204bc23081a50e560f6a0d2c33d02b211841ed412781fa05640ae80b706fe10b4398877300ce070c3ff8127021e07d41ae81a50f9507d60fa81e2834b0dfc07e815d0ee61cc402e8067038605643ff8127021e02dc2168287034a05dc01a801703c60d7429583bd0912200c35f8673100f101c34346bf82b2060c40386670cb60bf435f480788b220162b18517080e163432f8653018a0bf435e48038b52200620385b08fff11bc0d38180824f03f40ac815d016e04fc09380670e620dfc29581af03c605dc1be848e8b47168c10c47b988161ee22f7c1db05120bf42f74531890e))) (q (q (ReplayFast.packedGroup 6 0x192a31ec1db04e10eee07e837f077508362d18643070a168c321823f047208341f7847f0d36192a2d1c647080a18f2298c05d00f511f60c284c6889b09ac13381f903ad112617483348773122c3be4215868603fa109c0190dd9083610a820d0772190c10982150e4605dc2f585310c06113422486bf041a084c10a817f0b4617dc1c287dd092e1dc42ea840d026218dc364858708fa18e406486d28d93030c0db4531847208fc29883850d7f1014323469d881a1ce234dc4070c7908ae335822b0cbd17de00d823f047a193c23784628beb08943e881e28b3b0af415381e28ab71abc24f87c70f0607643bc4545866219e229bc6070c1a17fc30983310c15147e30984770c0d14760cb814a8a270fdc11383f08a1304bc1fa44bd8ce6063c2ed44bb8eaa156c26f44b383060614233843d01cd11f615f82748883006c213443f8942108e17184528843005403b405582c2015204ac01101290fce0b2879c824f106409343bb847608fc1ac43b5876a08441dd43d985fa1b2204ac297012907460e481d0820f0a440834301846a0c020d2c41903490f1e11b83c685f308d417c4303846a0c0a034c41b00d10f161b1874c835310540d4406f80da01ba1aec40b06b90df6205837c86ab106c39f428588360a12185c33d06a9092e3238218836b03cc0da40cb870a10ba04ac24b019607c42598074803702540ba84090bf6102404a830b03d20d4c2cb8795056619a40bc85cd0c26033400d435385761e52185c4090ce6025431982b704ce0bcc4034047803201f4101804700f50b1e02b828d0b390966124836b03d9025620485b304b219a4366868702f605dc2e686130bf6032404a801b8812103432e877b0816103c2118421056e0aec2cb81b7026204e400d8680812b099c37f879480e702540394275870a12242174259881219cc159826705d2201a115c6290662194a09ec1db04e904ae1d48670810b1abc3d6406f80e200940c98707103a04ac1158731027a04b403782c706621484185406f86d60214185874d0a4a13ec281825905661fb4037425985d20962037c1db05220dac037433186d60f0c2f7422b8fde064c01280710456064c3838071025615141248297004a20742e8844f02ee12e407380c5032e1ddc18582fd0f7a1c3a115c70702c204ac09685f70b6a0dc41d3822b058e120412c422b8256207418c80d1091e05be0c4814982ee039a095c5df02c21832038c071025611fc0a4816f0fdd089620687f8836b0d9c1a7416f866205240958071004a064c20781e3070a1e4c143848908fe0f7c11286871066196c318861105fa05bc0ba8837036a1c3c3dd8678844b103c0f183850f26122423f816f02ea06d4112820f05ca0d4a112c0e7050e103c11282d51046202406688270312101c3f482fd0ca508961158225088210021a9c1d704d508ae19f822584d608440eb41b581fa06d41ac416f881e0e14093818106a6089413581d7042208ac111816e844b089417a4353842e10fc3584225842208bc112816f867e10040b7815901f604041ee83f28663103c1c287f88653019c0ae815b009e03ec05981ae84f7092c19041ef86ce1d1a0a4c12b08fe2062095c071070a00940c9842f025604c43ee8429081a0ca40a485970b1a0acc2c4858b0a6e101c2ca4149870a10a42068731085e1c1c185881d027a05242e882b304f501be03781ee84f709ec163414983b60a1c02b814905660b1c17e82770952157c22d41d1839e074424c4329870a01c43ee8429081a1cc4217802503260ca42c685830b2e16242c7857f0af60d9c0ed818f069e14242af870f0566162a194c2870e0e0c2c40e813d03b604b41b3834f0a4a0acc28182c7064f0bf4138427b82c203342ed86d304b3101c3d140b782ba02dc0ac412b82560506205849682570e1421782b3025504b630481610bb504ae1c2802503261df400d4071870a00940c9848b028610bc39887dd00e2006e00d83f107ee089c12e80310259006e09583f900360f74108825d025b010c34e412b87220f7400dc03100361c7a038c14300e2043c00d80310d3609641ee839107f101c60a1812d0662071c09580fe804b1f840a080710cfe05ec35f8071028219fc204842b0f6218340b080250bbd050603880bb880e1f8433640718f62102435f8193085210ac03880bb028218240b085db056618a41b084090cbe092408281590b86060c3d34141880e01c209ec60b02c2177205dc0710d7e1ec40c984090856101c05d410d81ea04541a784bd0a3d02ee31485c307520a1c0bc85a90a260acc32f407180e219c40bd84090d7e01c4338842b0f6218240b080250bb501c620486bf085610a41b087310f62064c0388141021a1c1c13d830b064e174405d82b30c0d02ee30581db08620a1c1ef8319101602ec23183bd0696149409e860a81770bdc189810701761dfa193c73104f60c2c218840908520d8421583df02c217740ed82b3058e092440d83df0bee0f9a185c60502c2175a163c5d902c2181a086c6bf081210ac012c2a1081210c44068731085610a40bf8105021604340ac81ab08d6100419f8211042e0e54012846306260ca4193804a828301c435f8409085210ac3d881930c6218443d18141034704140ac4141830605020cdc3a701a105061b085cb02720e9c06882b30ccd034606682490f49) (ReplayFast.packedGroup 6 0x1674224437989120de43be470583061c12383c1770b951c1602e870c8d9b1cb40dd456b8ad61f12346c18f0bc51576033828089fb106c27e45378e9a0fd2039c073037d148e0c480e685eb03f41aa4229878213fa02fc2fb08b5011e023805f04521a1400d82f484db131409f4229808e017c201868680bf01e402385e50c2619a4221805f00360aec2a881770d6605fc1b085fb08fe16cc0c286810ce6032422785cd105609b41d3821d837a07340a9c4e10a360d0202fc6ff008f011c0a9866700be100c366866482a7011c03c81530d1a19920a9c0470abd023e0298350808f054c047861100be087413384030c1e08ec0f380470f29087615d84030c1d023e0a980790ba212e40bb85e70b72065c04787690f6a099c30282d505de15741c5821d04761b8c29180470a6d087617e85690bfa1804307870f051615942b187e909b6145c05e80bf018e05ac0b4831b00fa020c0898019093a090c2ff408f8ad217f4300828705460ae430285ff05fa1c3c2b2856309b6145c0b5816904f602040418113022e087424e808f0e0d054e0a9805f04521b3615d823b03ce0dce3ca804704cd0bd635986cd0aa1011e38180190712011c04e807c845308a420182cb880e19ba114c7110d05017e151826904ce0dcc114809d05ea0b2c02f415380f2054c346c2bb04761b8c291877b0f290c9e26386f109be19543f1865682a701e41938783031e1da40bb868d02c6191430d857102fe19642d780e705fa03243ae85c90aca158c27484d509b6145c0de816902d604c409b81390266045c040867d043a0a2431780190db20e1c029810f01e6054a346c32700f21e0c0c7868d00321b6403e8053017a0d42346c177064e1da403c8783031e05fc3c2868d0cb21bc4073468d831e03240dd84e3099a137c24f86ab03c61a3420f870506c2189422c814b06da0ef407983590ca91e1639785ae8ed3099c171837300be02c418a4373816a01f2193c079050e0a8c15c8783031e0c9c17e837301921c140b186450c3615c431781770b92039c3ae87e90aca158c16e82d909d2136c28b81bd02d605a413d813301021da2382c18f0de205221b9c17f0e5e1c12193c287064e18940b1817f0b4a03240dd84e3099a107c1b986528f0717843bfc4050bb51dee15d80ff80320e24100820303aa03fa3bbc523081a1f943cf828301720c54350c20f05c61a82367c40d0f511b361c2848e8a471ecc29140ff84c200c407f80428c470e9c3f3453986e20e9c124853884ff16843f285a480f704e43a086cf0379017e02f807b003209fa2a6c7af08b5054636683f080130b8c3114007800e00240a8440b881615322e7c18f0312173a3b8c531016b00643ca40798ee2005405a805d009e01e4055809701d11dc605a85308b8b0e1c3b843fb8ede17120f7c40f0e1a056402980f303de0a240ed83fa8ee3095c101476f8b7e16ec19885c6843b0874347849c88bb106c031807b00f200fc22e474d84820c8a05ac2bb01691ca63a28686816b02d437fc7090d0902d615d80b48d7b08ac33640b5816a19942afc4050cbd02d605a860f080a182205ac6ff0e520ae433b828703ca18bc3a385af019202d432c82fd03b609c428384a90a22157c35e870f0e9307d434147478cde05fc3a1c4070d051ca615c82a30dfe1ce439482fd0e7f10143294739880a19aa394c2a3050e101438886290ca605dc3dd875d01cd1c7e07981ee8e23100c202867081af005432540cf819e035a383c24306351c1615d85ae864f0aec32c41cb83960c9c30b47018eba17c213dc0c704f51bde11986f68bf3196c3ae85f88dff03f420c86a88de3131c253c4a70eb902d6033804f016a0a12376c4330f6d0186030870081ab037406a8034807b00f405046eb88760c3423146cd8092097234dc1830375035e06b80348c97035c03b4643827e1a5a31fc04907e10c1601a846b0609128e23584a28c731b3c0e0435f862611b21abc43108e6118a076c35f01da0d5a31bc37b07a60d620f9c26703e609aa311c2ef04310dd61b7866d06e618b21b7c37506de18a2185c43907a211b2125c27d06160c3412582668c0710f420045f788d6119c232831107aa00d22eac3890c65147e2ea851e8bd719cc23b865e8bab123423c86688b47168c3a186868b4711bc23b86668b0f04e43fb452f819a1f0c0dd420d841a1baa09fc20d027d08661068218833b08340ce452b841a14ba235c20d08d5128e106870488bb08343784449841a14aa01ac20d0069034e10680d287770b8c125c2ef04950e0e3cb82648087010c024810e85830e0c21740698cee19642f080690c5d08fe1678400847b1ddc329421d863e087419042398eee196a034c1e1053e09f403482cb04cd084e33b83850ce908362d1869b0c9608e411e820d0c7212041598448841b083431f82130476161a109c20d0c7e0eec2ea8637051a015c109423b86fe102c2a842138bee083431f83bb0baa08ec11f835d01e618dc10986cd02a617aa109c2fd0f35083631b86430c0617dc106823b04720cc431183890426161c0c980cd051a0adc1018793001a175402b818f00ea128c22e421387120b0410946d38fc614d231bc23b047a1e7c31b464f890210aa2fbc69b0c96193c21885f68d9b1a6c0bb864a8d7f10643a4464782c606140dc425983b60962321c69b02f6)) (q (ReplayFast.packedGroup 6 0x12fa034c0550cca19f422a81910f5e01e40618147000207a40bb81df01ce1964365841b00d1077e0c8805503ea05dc0de84a701cd074615882668387000415886d70323015416541198fee1b9c08c418984ca04960ea821880ab00043f2800100f201b40c9812503d205dc0bf80e700aa062413f82b70dc61ee4193405580f20154092817f0e5a05dc0738191000201b40c986510bb2170415b81b70dc604e41d74191905e0002092c055000201e403683890326049433382b70f26178c26e86cf0cb5049600082b70d9e00041c482b70f2601e403681930322101c092419180aa208a092c455097a0dcc329405581220152049c4070cd5015602a8001057a06c4049818080ab05d44018079018601543838085880e170a02ac00109d61e7403c800100aa04e40e084df093e1e943f2837d010a0f1c2f1879b0cb5021622a8407097a1bec3354055800201e4036819280030154042817f0b5e17240bb80e703ea01e431781c30cca0a5c06680010c8a15c430d8455036219bc0ef84c709be138c27284e709ee13e428b87fb0a7209d42f0849f08b2116c3558297024a14741b3819106920f2407a81d083bf02140bb800100aa01e422a81b102c209d42f041c3810a070c000418983120e8a000c0550c5e01e432c8291010a110c03680010cca0b0c06682fd0e921fa40d7c2d504cd000604280550c5e01e432c82910c8a15c430d84550362077c073818903de05fc2e485af018606bc2f0816100ae06dc3a58133026e133c26984d9096a05a40b58075022a020400041af890a0ba413581d707661d8c12986f702b202dc09f8509035d07be0ef80e700aa19f402a81890c5e19bc1b880850ae2186c03c817f0b9216bc09c83a7018609340de41df82ee0212077c2490a5d01560428455012217dc03c8085012207bc1bc806d03620154038847f0fba102c0bb80e703be1894077862683bf077c114878f0de22082114c6350c2e15b432985d70caa16fc1b3875509be138c35584d7093e13dc28e81690322116c22c80f5022e0bec1a481d1860207440f641df8ca217643cd84df02fe1b3202ac079010a02440f780550c5a195c33182fd02ee039c1d7875d032a158c281817f024e18f433a4055810a02441bc807902ee039c02a86250c4e1d74066856509d216ec09c81bc81df01bc3c785d280ab02440f781b1065e01bc11583430592015437880ef0ca501560668055104103be12480cd0de21cf431a86170ada175c29784df09ce03bc17d849f0a2e077c22c869109e608a2164c1b100de19442ec879b09be1cf4164432f83c61154115837f089108ae115832f06e20e9c09c862301a21982077c37104920a5c39e84df09c614bc35584d7093e13dc17d851d02d211640f680ef078207421d7c6570cc61bc40bf85ac87471fc43ae437982de0212197c3fb0b810ca61d783a30a01021604282cb85961a0a13ac41b065107be1978627065e0a343124195836201ba042c3cd010904b624f86ab0a9a1c72042c0850c6219c403c81b10cb604b42f187a3078e015c0ca83d90ccd065615982750f7219fc2a18678825b021432d86310ce201e403681b10992199c0968071032a16c40ba80e70bf206243f8419580f201b40d8812d00e20bf4148808d024e19e40ed81ef0faa060c26f84c6825b115433f83790a89021620383cd0ca601e4042865f05fa11540d88195097a04b425d41958ca601e4042865f05fa18a40368455036206542d4817501ce062425d807106f21af20cac2fd052202343e681270a2219ac283863c810b194c22a81b1056609d43dc866d0cd602142ed84bd025a0652042c2b30f7219ac31482750cda0dac20781b10b86205404244dd831e015c1ec44c985661e521e6c2a10f290dce17e84ba865f0a5c148865080f311540d88079065e011c15a83730dae1a0a1b9c2cb065f01e422a81b1008e0aec1b98267016a1acc197807c86e70aec26e8372878f1eb4346407980f211542c9857b031e0f1c3dc858f102e1654371817f02ee16442bb857d079a162c2fb83270b12064c26443cd89021b84290858d0b06150c2c443c7850e0acc15082b70b1616242c182fd102e16540bf8577019205dc2be86f10eba15ac1e3407988aa06c41e68771056a01e21e6c4550b26103c3e98583102e16543a2817f079a1644093858b0bee163c198858889930cc42c143cd8566193a042c3c307520f943c08535030602121b6c36d06ca18a2092c6ab09ae127c28e816908b204941c68797079a1324299415f883203f40af42c98d120b223d8c4190f811ebe09c85c88f5b05dc2e7437986f2123c39847978f2e147237bc1050ded1e0e14787ba894710542514777851a1faa37bc0fd0f050c9e0c483268bef0a843bb459d882a17da1bcc3790b391bc60c486f08017002c37b45c5802e1712301c4150c05108606e84208abb106c2ae46eb88261baa212c40908491c2e20a870a8beb13742fa422d845a075a0cac1950df51e9e1c9833e8dc30e2437047a5857a1f5a3cec8390cfd150e37d85430789193e207864e8f371aac3a5479782d203e607780f88f0703ec080877b87ee0fe41d883dc8d970624365408780ca021c027476985da114a1e3c0710b2109363c084df09ca135c24f84f902d6116c1f48083014e093412283c68e9b005403e45f3827217ca2cec37f0f72) (ReplayFast.packedGroup 6 0x139427c80370ce20e9c1d040898176169a03dc521003900de16f80ee803b004c00285c90b5e030c00e8659006e01ec23984710cca19f4146858709ce145c34786910b0e138426581390c3619142b8817701ce19bc1d381190236045408b80a280f716bc2e484310cb2030c30d86450ae201b40bb80e70cde022433e8139074e01ec3328587051a046427084e7022a045c265851702361a3c34880a38042126203dc2e90d3e099c135822f00f502262188415080202240a882c303360b8c051419b8dfa07cc02887a682a310c420a808904ce1ed4051c3bb054a09fc3c6408985d20a0436b826b00f70ac40eb405181fa18da00ec0050b92004c00e805108e611c4332867d0b0e139427c84710cfa11cc33285c9089e028c13340518b920014009801d00a219f403d86650b0e139427c808901470a7c31785390cdd02260d48305005e05dc3da808b00ce013a03dc1a908621054184869f05ea1d5c1ab4051886216740a282f5035a0eec22883d107e204141aa401d83620bec0c04013806e004c028807b018602242378455003610c43988429012205dc21287d306c20a1c00e85b50ba6175c2ee85d90272076c124827507cd00760738185003a1ab42df401d81ce061409c80a30c4a00740cd865280f7014401b8013000a16642cd807b0272033404481ed0b49028e0db80e6811311bc2904051806e004c2378455003610c410d87e10e6210a4212821306c20e2414382a10c5a195c1b9805703b61d2c26884d30986140c0514013806e00142e485af002604e406185e103ea1784028866502a2161c27284f909c2146c33783a70a7218bc14f82270cee0d8c0444227853e104c0f0824a82a304e4061815103eb19640f6c1b7029105461b0858709ca13e4270851b0cde0e9c29c862f053e022613481cd0681014609c817705d211cc2f084310362039c11386c90cb1004e33e85af03ea0c642f08645036201b40f681770112039c32c815103d20a3402b80c30d920614099814d09a612d4163807500a2004c118c2ff010212b20a8c47108620e8c17782e307761c9419983d102a1022623884310826022417183bb0e4a0f443c683f1062204fa0f6c31908e216bc06185e10c3615c421881b100da0d841bd83870cde19dc31782970462196402b853f03b603dc04a83a305aa0b8c1dd872507160f440bb80e70d920614098879b07ea13d42888241063a07b40e782f8846311c4218841301120bbc17183bb0e4a0f443c68465062205dc351813f04bd07d62f0866506920524061818506a100de00284550596006c01b837d017607d42e5858709ca13e43e9824c83eb0b7c07787d30b7620141d285c281df0ea41808586817716642c384e509f21f4c2d085390b5101ee1bc85a6806f0b2c01b87e10cfd00de05d82ca803b0a84328400582fe08e43a380050fc21db433f83a70ce100163a3807b082a1f4c3f08037087a039c1be80cd0f2a0a1c3ce81390b0e046427084e309ca139c08b81150226132c35a84b109f2145c08d8005049a08c411e8407088a007c30c82db05ae1f1424c801d05f1029e2c387a10a7100de3a3807b0fc20ebc0668379082a1f4c22a81750f2a039c14382a103ea060c23581bb006e137c27084e509ae1ad427c879d0272093408c8445022e044c203801f02d60b6c16b8337014e03ba1d7c37d0e8d0e8631883a10cf10e8e1618382874309241b583e880f705fc03d85ab0bc501ee1d183a100f608e604285ca80f70ebc22a801b019a0f040ba87e101ce1f4c33f863102720a5c03d81b705aa08e21e0c3af019a06ec26f84e10d561ad43a5823d0fc21db211ec44505aa101c11e43af830a20d21d1c3a10bc205d40738185019a06ec26f86ab09ae05ac03f86a5009d0e86165837d86f2208c333437988aa006c23b84a486e7060c259846506bf0bdc1de8106825704e42f9812b07c90d2602980570cb20a74374432f880a19b2193c13300250c0635b844485f7069c27e42cd8da206ea164c2570e4d0a9620a82cd02b6119c05c84fd062506b637e83b10e4a0cfc3fe408988261bf439286eb061a0f54169846702da02240d64227844e1bf2140c3b30ed109fe0d58312844f104c38a8309044e02bc1ab812f0359089e209871506120a94351835706720fac1134275877a1b1212fc25d07e9089e113825e84a31c8c1d8866c849b18c429c86708073069c0ac40138072004a115c473062508a61c4855284371f842ef41f58e1a006c35f806508020cfc10b839506bd064609f819083bf086c10c419582ce05840ca85e083a304540b441c3886610d410c4191802e012a0a3c405000101a6388800080ab015403485e1031e01e40b086ba8003015403485e1031e01e40b08191000205dc073814707760ba422584510cca13743aa865909be0a7c35584d7093e1c740b4845908b6014c08883bd05ee070c1cd414780aa01a42f0807902c200040a3866509ba1d7c32c41c387fa0a020a3c1d1000101a602a819100d205fc2d7406980aa19bc0e180550b9201a402a866500f2030c0a381de83df0a3436341df8322015403c8455036207d40bb8275104a19620a3c05500020a7c32c82fd050e0f7c03c80c30322191430d81e903ea05dc0ef80e7026204dc3ae87e90ac6158416a82dd05b2145c190826b04a207ec28286970a1a19dc1d081170792)))) (q (q (q (ReplayFast.packedGroup 6 0xb3c1d8845280ab0bb405f402b853a099a014c40d054e10aa013c33b064a009c32280010c9a11bc012869d0b09009e196833f004e18ec11b86af0a6a00ac0148641054a19141c486210b7a14e419d402b8c6a0cfc15286450e56193402a833a80530a943228385054a191423f8029050e10ba014c635065a009c11b85250a0608d41198270804f0cb41048207040a00ac0148027068219041b1833686830a94322832d0c760d9c3728620854b18d419f828b065a08d411982a5065a08241038205005600a40138365066d0cfe19d83250c8a000419ec01b05ca0cd212ac2e9063a09541c1433b82f6180219cc01b066b0acc2154333850e0caa196c32d0c9a0ccc1928644866711bc116432d8666101419643338412081c102802b0052009c19b432d8c8a000411684830c010cae1748266864b101431d40bf85c20862040c0bf01010026158800880230a5c00840c182c20302012c06d00490b3e15882ce86330c6424740e586320392074c31901d10b0e18c82c284bb0c6412e42618632098218ac31906290c4e18c831285470ce4151431d866a0a8a188c33b0545037e06f82a285c30b84151430b865a0a8a070c0e105450a7614e82a285530aa4151430986560a8a12ac25505450c1e18382a284a7094c15142e785ce0a8a176c2ed05450bae17582a2860b0c94151430189120a8a15ac2b505450ba617482a2857f0afc15142fb890a0a8a17ac47305450bc624682a2854f0a9c15142b385660a8a172c48105450b6e23b82a285630ac415142d787620b4e1d98218859f10cc21a8008857b0af415142a58bda08de11982370695069614887c8833b069411e40dd81ba1d3206ac05d0dde108406a819d0eb201da151c65f080e157c33282a30c0e00042d1801b0cd21acc012858a854705ec33342838356118a10fc1f703c9062614f821e801300240c4421388660664109839a8503121c3b0427f80ae1c72008c0110eb5089620682a1044a1ecc141427d853e09f213cc1f703ce03f40dd412f868604ba0a0c3430731024e0a08092819f033c049405180a2024a13ac3430ef5057e0af809284c70d0c3d3425f8f62024a12bc7b901250936376809284971afc04942418c86024a076c0ed012508ee11d8092834b06940494127824e024a094c343025108f61ae8092845b1cc404942278eca024a111c7910125087e37c809283c30784049421b87ae024a109c3cf012503f607e809283fb104404941f9882e024a0fbc37b012507d61bf809283db0e0404941e78832024a0f2c359012506ee1ad8092835b0d0c34541ab87a6024a0cdc343067d066619e809283230d0c0f3418d86860f720c5c34303c9054634b8092825f04bc1ee41338c721d02096c2a304cd03fe15d842e8127024c30587390cee04cc000867b025a1cdc2a886b308ea1ecc15d80fe825b024c3058739000219ec0968676823b11c437e40f983fa1e52049c17b012619e203dc07b0449036602e870a814b0bdc0c182cc807706140b184e909aa136c32381bb029605a4052811d0076036407c41338cee000400d412d883a163c012c0250009048e038860e81a70b7c06940ff8f2a08ec15d87d701fd046621c83cb08c904561d6811b043e0d02054c0050cba148434240a1878612ac1f24091832e04b2038c0910c1a0e143fa8605015217fc3068385085e0a1c02384970efa1cc42bf807100361744305805703b60acc30382fd0142143c28384d50a221c742f3817502ee167c3e68610815318341c2881081030bfc0408277095202a2081c27903c503ae023806f0afd024640483da803b103400e40478c121dcc04d8091008d034e1d48444819f105c20040a185fa09da01cc4150071027e0a3858c813b10540ac86f308d5026e15d8424813306640b4812308b1012e02d8076801709cc1388059001500fe00085c9090616e2009c2bb002500f604d826b0136027401e84150fa500f60bf8415013605e404f81d5035200fc0438267089a00d414f81fb056207dc01e80fd020204540258099009e04cc0aa82190616046201ec15d021e013401e409f8136027611681d7044600fc050409b81360bc417282eb082a021c10c804f087202740338401022a0e54236809f04c6075c3eb809b05e20b9417582f3082a05e43ca80870432013c0d4843900ce00d420081e7022a1714248839508c5027e0d5846b04d609a404f80cf00ce026c02740cf85d60bcc0bc809b009e017408182c2813f09ac17882e50432105421c8401072a0bac179826902f200fc14f82b70626118c2488257013e064204ec4390f6d00fe0bc8415035205fc04b809d019e034c133826b009e021c081806701d60b0c022803f03f20754087815501fa045408c813306160862099c43b05a504662488396822b0c4c16782170d61040e20e802501de001440c40ef90121842050c415014201340ad815d08d60404081804a818306340604089831604cc0dc407b8f661e7a01bc01b003b0a84009c7a90f29001600e8013082a001403d87d3024e11dc23786df011203bc2378455006e028e2d184070bd501ee03d801d00260014051812708621054214837908aa041420080b70f4e0cfc21f83950626118a051c005003a004c1bc84150fa61f74093879d0112028c077c5cb0b8617042dd80bb874a2012051c4150fa60df401bc1390b0e) (ReplayFast.packedGroup 6 0x1de422b403f8b9208e439585cd007e03fa024c23b0b9100f620486b28073172400080250b9900d61e48117071e136c0b4402183b60f0c257845e802f0fdc1fc8391025d00560108035002e183c0008685002a00e401e841500a206041aa879508620b0c020c40105ea098c0ab40358c1e000434281b30c1e0004342803d00a200d40c0870b0c0601340a08170806b00f420a843102ee10040cd8217072a022c027815500ce0464115846c802f183c0008685035200f420a804100a200e405b8035002e043c0c08355086210040cd8211042e0e5422682e9089e0c4c231404180a200542c9813100c218bc032860f00021a1420a8101007a02740d480b702b216bc33e80350306030c2e48041009219bc1d3836302160d540c8821d03fd01860308065841a040403240618c1e00043428415020202dc030813f0cf90186098860f00021a1400a8593007200f40c084310b9210540ac818300a20dac33783a701a20bd41748157045e0222028c0150b2603f40f3805107be008430780010d0a00f412580b70072060c05e81310b920604218866f074e0364317837101a20bd41748157018e018206cc60f000207b412683bb03e609ac0f281d5024a1f2c1db843e817b183c0008685049611ac07e80bd0c5e07b43b340bd8c1e000434280fd007200f40c085930c1e092c0c180010d0a0f7c3d784310b9219bc1d3837101a20bd417481570056079c07e80bd07220e4c07640bd876a0eec030c52d076d014633e80fd06aa008430780010d0a014404e81e2804319bc0bd8742802b005433e806101fa07dc010406181f6035430780010d0a018420a803d030201740278431011601de20082170335008606a860f00021a1435c84a2802b035430780010d0a036406a860f01ce0004342841500c6128c00a805d0d52056c07e81830cde017432585af00021a1420a86a901e6172409c85710c360e9c1b1853100ee0a1c05e80df037a137c27084e70d5e03c4265851b0a2e0d3408d81150d1e0efc010827c81f70354307800101b21a12043c4050b85018e089841b00c6097c0ae871901f61174156818b08ba0aa40318087009e0a1405982d105fe1c2c04541138242044c20a81050d51048608984150e7e154432c411381aa181432e873f0001038607082b500f9033e241842a818f06641c880cf01d9030618b82a2812b0ad419540078e22001c0c7819700b305dc12d402780320ae403e4007800e058c20184050ce2002e0bd8608800f0bf414584470a221504201841f080a1c3c2b2856309aa140c0a58271068e19c40038027018e09ec19081dd049e13bc04a400788061014338800700160b64013c17f0e5d002e22385410516100c202870f0aca13540a5841f05fa158c2818271068e19c426d8511063607ac005812102d20522003c28b088e1504387856509aa052c079841f06c20bf42b1850304e20d1c0ec81e5077a09bc0e58561080a1444003831b03d6002c0ee812109e213bc294837707c2091c25f8234800f111c2a0828b08061014387856509aa052c20f82fd0ac6140c13883470ce2053402c826f0396030426a800709b605ec0bb80e7004e05a42dc8117022608da060c40508060b74397817f0ce1025629483768127122c0494005800a19ca044c26704d60ac40eb4005896e067c2cb8089000a025441386870b9a006c3a287d30d0218cc3ca837102720e9c15082b30ed6034432e85350306076c35781b502b1025600288270d0e05fc09384b68113184c0bc87510d0e16cc309808908061a1428f83368113025404485cc812b00143408283101e1f72044c19f0b2e0ea44028633050600de00d87d2800b067c2cb80950676001430981790b661734141801b0a3e203c3e983a9100a18ca002c33b000a10741414005833e165c0ca82eb067602542f2861f0aea1a1400d87d3006e18cc32e829100ae0cfc2fd81750b6617341a08089018207040988005026e1a04119838506020b7c0a785550a2a111434782a4829f12c42678075001a053a1a0c01b0fa60cec27086b50f2a0acc16f86730756111219fc1850d590bae19d819f0b2e0cfc2d981790c26033417584030d0a0acc133433f867602540cf85970186031430982f105050cee343819f0b2e05ec40e86130bca05dc0bf85fb0b66061439e84df0d561d2c32e8673006e12da141c4030d09025637f85e5033e165c30f857500361484116842b0506125c214865d050e0acc339868106c2076c02b83370c26207429f809501ea03dc13b853b0a72173219bc79902f216cc00d84970d0219cc21582b30506067c05d85968507006c141432d81fa02dc120419f8e121a1406bc01b0025021e02e80d7010e00d20abc2e908a501960cf806502ad0ca6369871a857b0e2415e842e864f06c404680c9030206f43e284a10a950c9629c87a10379020e041827c85ff0b4418a42838c660adc2ea842683f307f414140bf83f202fa111c4ed044500160008139000a173213bc1db049213ec28187c904ee003c17f849500590b9e15f842a807700c40c683f4804f009c01d42a7804e0c9a152c027065109f60138498830f009c0c34237804e127211ac0270a1908ce013849a8447009c27f402d804e00b2104c2530621081e1508256840b0a7c11141e184a60b9c18e40278c76009c2038648817f078413e40098012)) (q (ReplayFast.packedGroup 6 0x5540c980590ba104be0ac85ff025e0adc36a80eb0ba203b403582bd00b31e3c02c41598c1203b4035807103d208b41e6860506620f1415981770a4e1b542f384d50ba203ac13f415785ee0012035c6c1003610a40ac82b30d821484057801b03ea01ac20082630336041421f8395016e037e189800480d707d40ac83610566024c2bf86c10a42181400d87750bfe0a4405780710bfa15a42e8806b02ae037c0c184d30e950566360801b0855055e08e835f0231055603887d70bfe0cc4302807b044a02e43508120829f07bc00d414b81ea02c408e41458086005c39d8703024e006a07dc60501f60aaa0a1c71f02b1050608083f4811b02340c040e9811a03a2045c08d011500961798024826f05fc012412982f20092093c4550631048622a8314800b118c002411d88ce001208cc4650009045e23480048227086c002410b861e0012083c30d0009040e0d0800482030f4400240f98356001207bc461000903d60d3800481e311c400240e588de0012071c479000903860fe800481b710e400240d588260012060c415000902c621e8004815f10c400240ad82720352055c113001102a60b0833e813b058c23e409b800202a203ec1450591010e021807c812f0ec41094093813601f2044c0170e4901ae0ca806a803f0a6c00f4079883a01e2037c7df00f901ae2e8806f02ca183a033c593002e164202ac2890e81011617a8004808306140a5403382ea0092018c06707dd007e06d82990665002600482e1041e0222004c17b05d2007c0188009012a00cc0bf804501c600ee055804e8013007c01880090a5604fc056815e8063007c020800502f60b5c17d8157086e0ffc174809d0ec6094c018800906220a8c15a829d05ee040c08b8279007607dc1f7403b8262001400b80dd077a0fb40dd80f30076173c0b3862a8077179c30285d102320fca00fc2fb05ae02741298009003d00ce056802b00d5007e0fb83f880130bec00f82e9001100c61678156803f05ec020809304320ecc17d8253025201540bf810b07ea06340188033003e04b414e803a803f05ec02082fb003e0ad407180c08077094c1d9804100aa0bec104831d016204fc01d80e281270bec10883b1013901060bd809300820bb408e40938766010602080e108620bec10c830704a901060708041060e0b4c020830502390106020825306120222020c2fb01c2024c218804105f6119c18587630111024e02a82a28083038417d8101012610c417d81f901c20ecc10c804102da1462020c43100821a8a049c0e108620bec1748093056a0a8c1d980af01c6025c28c821881c310c41d8809281bb000430740d5800a14f429d84e90a2e0c9a065c2f10579021631883310cb501f606580050576005c040841d000201b401c80ed02e603740bd80e7010a03542f18671016a065c1d3836300fa0ca40e282490e0618c2065c2bb000a1074000804701960376178842f01c203e413440d9802e0202065c005083a00044048017000a020420381af01960ea401c40cb888a08ec00b80810a9e155c24f84f90f7e1f3c06580cf8fca18a2065c23b002e064406e8624818f0a2412c402985e200a2012c0250f09024e17a81568087102416d82e6804b031c2cf841d000216cc01280d70aed007e0678264802f0f7c0938071002e048402180f70195005e00b840707be049c0388093003e0f7c093807109161f7200fc04301b2007c14b81e907be049c038848b070a03940a180f10ca60ef417e871681cb0e141ef812700e2122c3fa40d987be049c03880cb89160acc06540cf83ae083c12981e10b6e0c42021c3df024e01c400d874e803f0f7c0938071003e0adc067401787be049c038848b01960acc02180170ce1010e07a801787be049c0388093091604843f083850196050c3a987dd056e05f406c8043002e039413a40f587be049c0388093091614840a081370cb60e140a187dd10260bf42f1863106ce03d4083414187be049c038812102f6165209bc7e100361ca2093c7e1024d0486090848b0576032a090c41d0fc20f7c09080708203115421f81010431005e00b81c6825f08a43024127883a04860008004823f1e3c07340ff832a174c19f862481030204197867c8103047c306841d01fe00942c88409002500b624a8187010200b208fc83902f619fa08cc1850e250396018803301c9045608c81148237027c2bf411982f615fc04f833c822f027c0bd857e822b1bd42c941138a92151c2748517038204c416a844f0a6d043e1f4811f07c50406177811c81ff1a04000807081f71074206801b0002181206ec2b70712080400c81d50406037413040f789160e140a180930772032c29082b70b12160c2c683670bde03d61de80f187ee144c021c25d008600c410a40ed808e15fa06fc1db09f6004429f805701ea03dc13b40d985de0a02067c48b0581031e2d48801036212e205ec1c90446074a04ec1c302ad021e19182c50641021612b8682810705ac0e8808280cf18fc12e406582761c82030c0150bc10146202860e8093060c3a54041882a010201fc2e90562099a01cc087007100f615c8770807302142e5817b007a00e42dc403d8af217242e1803f0b9a00f42038828807f01242e4803f0b860e241c287b306c200042dc8051057e1e52028c5c7078616ec124876f081a0abc06785cb074a) (ReplayFast.packedGroup 6 0x163400385db0d92039c058819502ee030c00b866d0272070427284f909c21ad426f86ab003619c406982b308820d8409583bd00920462012c039000a19bc00080130086009432980930192005c33681b10ce20b7c06985590a2e01540a28628804b010c00b866d0272006c157869d085a03941b086710eda034c2ab84f90ed6033a003c005002600e4003865300c619bc00b866d0002163429080e5014619c43b68805019d001e002866f0072005c33681390002006c0098025000e163406181c109c2139435a84f90056028c19a402b8026030c01c80050cde005c336813900020a340698671015e039436a877d056e0d84314876b073a04ca003c0050cde005c33680130072010c00384e10d6a00c2012c0050cde005c33680130072009427084e70d6a145c01580430063034c04986708057001433780170cda000400d80130072163406181930c521e5415980d300aa19c416a80af01ca114c200826304590096002866f0072005c33681390026001c2c680c3037a060c0c9824b0e1a18a41b5879500a60a440ed82b3027a092427a85110a6a0fa404381f1018e1a441cf800f0179001e002866f0072005c33681390026010c06487050379001601c8013004a001c018858d018600ac0028653007e01043c3836f06d20384388804f0be202a42ed825f049a01341358519024901060028653002600c42c680c30082176c05485f1009f05dc38840418cda00fc0028031000e009420e801303620304133826b009e100c161867103f602bc02080770659013e060866d08f600240a5808c807f0bdc01f804f0e2100fe01580310b1a004c01c803f0f0d013e0028653002600c42c680c3000e009420e866d0082002410b810b02ee04fc2f880a90bb6030411f8267033609ac16181fb02a100fe00286530056004c018858d018600fc01c813906d2070426f850704e6014c02b8070800b00ac018858d000e00940098039000a041c20186710ebe01041b78786808302bc336825101e2114a002c00701aa00ac00980310b1a030c01f802500721d7c2018671015e001420f86a70a9219b427480f101d90016057836d000a0dd2015c0310b1a009414982990056194a018c025025a00fc003801304d6099c14382b9056a078c01885db080619c40bb85f1013a137c27186ab099a010420f80f306da01ac1ba4031818200c201fc007004a004c0d8816301d6176c01e80c104d600c60eb820f00ba013c034805902b5009601282e90e21009600981b1019200c42c680eb08060a64338800705c60bbc10c80250bb6004c20180070ce202bc14c80c905aa00e422781770be200fc05481850ca60b3406a8156804b02bc16a80c108020e5422780248063100c0184069818203d40ad4031802619c400381770be201a42ed8163030a027401884df050e0a5435580b50c52053402986d880d30b8c177821902ee02bc0608401089e0e5402e804f02320166059808a806319c417182ef0432001c0578013019200e4018866d0272124c1b480e103321002018c2ef01e20ec408080ab083e0d8401883f100320ae4136400581e20012009c1b10026163401c806900da04dc03980010cde030400b80d90fa61db409c86290f2a0acc150865303c601641b581db0ed6034429a81830d5e1e2c1a74073880601b2034c0130b1a06542ed803900da00cc2f88185080619bc00e80d90ca604e439a874a802701a4036801300bd01b609b867080d304dc33880690036017a034c1b1026e01b403c871101b9017e201866e800b03e400240238486008a01fc101022606b43c38080804b04640528004803f020404d81390d91003600b868305860022003c001036201a4003816302ce046c006803d0efd00363ca8001026e05dc00f82e901920b540d8816702360a1c006806305fa0c7c288849f080a1c0200fc0010362059c08d8267056a003403182fd00ba097c34c84050f061c02006c00102c61dfa003c069026e00340038069007e00040d88039004a138c266805f00120ba41ba841f028e007c314811b051e04b4329405f8072009427184cd09be127c26b80010362017c143801f052a0a2c08d85e90c4a1dc404885d280bf000402f841f080a039c1b7836d06ea116422d816b0c3205a404c82f700fe04441c6820b0a32025c0ef403f82ee01a2012c4c70372002409c8080801b05bc034400780d200fc00381770a46000401e809f0eaa137c202849f0e1e116c32982f7053e1572003c06900021014006803f0002176c0c780070ca6009403980c90032023c36c40738bb6000404f8299019a01ca012c0250ebd01ce0c783450001003601f8001001a051c2ed80070172194a006c001080a092c0c1825f00a600f404f80fd03ce02dc01f80730cda0904102800d0eee194a039c6190ade03340008299007204e40df807309be138c27384d7093e12c428b81770f1201d409b85f100061a4404140ed8d360472075c58d02ce182205cc29f0171008e1d682dd0046073c110407184be176a028c04700a101ae07c821e80b3005c11380fd0496049c07b823c808f03bc0358071025e0b9402381e900b20cc41e6860480b3011c0f4812f05ca03b403582070c0a078c05f85d101d6016205fc01701fa0672023c5ff056e011c12b40b9831202fc05c87b50241011e15b812f05ca03b4023806b01f6))) (q (q (ReplayFast.packedGroup 5 0x162200ac007002e0b2a005c02b000a000c003800a801b038c3a1400b880e01bc341400782f6000e0028051005600cc01c8009000a000c003803505960d4c2038139074e03242ca8631052e0dc429c824901a214d429e853b030613a428b87f70642065417b824b00f60234005865a800f000c00280370e85000e01980390012032400280af0032000c003800d003603941168521085210ac0bb828701ce00542c180ff080204140cd80b7042e0e5406f4015815a14e2006c0610b2618bc0b080a6800f00e400480330032000c00381490b2601840b0813907be032400f81b70cb2113c3af4007803603943ba40038886032404080d90042019c030801502c2026c0bb826f051a015c07381b7030a04c43a584d3096a01d4163800304620a9c0f4800d000e1ed40444019806600e400480c9000a00bc09c8019012605dc030862f01ce06141924019807200bc09c8009000a0e9c01980c900320ae40498027007a099c262817700c21eac22783bb01d2039c0e686a3030a00940de836302a500be0408031005e04fc084804b00b600ea018c021010200cc00480190572009c3da84c5011201f4074402f8012020401080d9002a05dc00383b30112075c3994007815e114c003803f077600bc3518101006100fe057845305de0eec12e8140806704dc0028405000a00cc01ac0d90e8500ce0098039001200141d381390066018400d80350fa6101c2ca85e30c620dc429c879501a214d415081830d5e196c0a1824a8067004c0028009006a1d0c00e803301ce101c2ca865b019a02a201ac00501ae1d0a018c119022e0354189402b880a0012010c0e501e219f2004c00902f600140048029080a00843414029880e0012012c0e101b6044c08c4009800a10140148025005600e400480450062045409b8161003e0522018c095005500a60148060805700143a1802981460ce2012c0510009004e023860e801701a4029813c800f10d42114005800a1824003817b0ce1001e02f80070ce200143048039002604a4037800b0b19004e00980170072001c338876d0cda0014304802905e20af4329822d0c520dac0ed80a1000a1824010c2f10671004e00b8039000e19c43b6866d000a182430c856f026a04ec0b981290be201bc2c6800b00520bc415e83350566194c11686d50c52006c1b585db0522065c1948021048a00d4181400b802e1db433680d305be031440285590c52145c3f287d3029e194a003c00b000b00e4002866f002e19b409c80010026001c012858d018606540e084e10d6a00c4015809a8063005c33680e50146034c338402b800a000400980390cde005c3368139004a) (ReplayFast.packedGroup 3 0xadc037838903261f9436e87d702e6196c2ca811f0bc500260148683000600040bd8012800f00ac0048029000d0026001800102f6048a001c0030071001e34180170cfd000e0028405000a000c003800d000a001c004822d0e85002601580070016000c0048005002a02040068129003205cc0738743003610a42158775050e004400784070036178c08181a28023187405d8614801f006c3ba8521080e0d8c2b986310cb6092402b81db021a1a5428584c1098606940088693001e00b200cc363074e164c2c085670b2a006c21580d305be1dd414385570ab2160c27c85170492008c03283e3021e0c6c1df82f90a42)) (q (ReplayFast.packedGroup 2 0x1400383a70db60dc4007800d045a07d424185f5017e178a006c0030002004c00580090db6001c00283a70f9e003429a82a1081a156a007c00100261b6c124806f003a078c006822d090605cc2ca865b01ce0bf4361845701e60ef411e400d82f60212005c0290012000c00080130196000c00080130012) (ReplayFast.packedGroup 0 0x1c802b000a101c004800b00020acc3ca40018012000c00080130016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2249378 : (runProg 6 (evenMask 217) (s2249378,get4 s2249378 0) p2249378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h58 h64 h73 h84 h90 h92 h106 h122
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u74 := (R u106 (R u90 (R u73 Z476 73) 90) 106)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have u94 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u92 92) u122 122)
  have u82 := (R (R (R u90 (R (R Z1338 u74 74) u89 89) 90) u92 92) u122 122)
  have u30 := (R u94 Z1500 94)
  have u105 := (R u121 (R u106 (R u73 Z2100 73) 106) 121)
  have u18 := (R u82 Z864 82)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have good : Claims4 f s2249378 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z1868,(R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122),Z4068⟩,⟨Z602,(R Z2219 u105 105),Z3302,Z4164⟩,⟨(R u84 (R u82 Z997 82) 84),Z2392,Z3670,(R u84 (R u82 Z997 82) 84)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R u84 Z2683 84),Z3946,(R u94 (R Z1550 u86 86) 94)⟩⟩,⟨⟨Z264,Z1931,Z3084,Z4103⟩,⟨(R Z700 u74 74),(R u106 Z2252 106),Z3335,(R Z700 u74 74)⟩,⟨(R u7 Z1141 7),(R Z2460 u64 64),Z3787,(R u7 Z1141 7)⟩,⟨Z1586,Z2760,Z3968,Z1586⟩⟩,⟨⟨(R u71 Z366 71),Z2011,Z3155,Z4124⟩,⟨Z764,Z2269,Z3477,Z764⟩,⟨(R u84 Z1225 84),(R (R Z2564 u18 18) u49 49),Z3858,(R u84 Z1225 84)⟩,⟨(R (R Z1632 u30 30) u64 64),Z2808,(R Z4010 u86 86),(R (R Z1632 u30 30) u64 64)⟩⟩,⟨⟨Z525,Z2061,Z3246,Z4148⟩,⟨Z803,Z2358,Z3615,Z803⟩,⟨Z1400,Z2647,Z3884,Z1400⟩,⟨Z1799,Z2871,Z4047,Z1799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 Z1880 37),(R u121 Z3026 121),(R Z4073 u114 114)⟩,⟨(R u73 Z638 73),Z2228,Z3307,(R u73 Z638 73)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2414,Z3719,(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1557,(R u84 Z2693 84),Z3952,Z1557⟩⟩,⟨⟨(R u7 Z315 7),(R u101 Z1936 101),(R (R Z3100 u92 92) u122 122),(R Z4108 u114 114)⟩,⟨Z728,Z2256,Z3382,Z728⟩,⟨(R u71 Z1165 71),Z2468,Z3793,(R u71 Z1165 71)⟩,⟨Z1597,Z2768,(R Z3974 u114 114),Z1597⟩⟩,⟨⟨(R u71 Z370 71),Z2028,(R u94 Z3193 94),Z4128⟩,⟨Z774,(R u37 Z2291 37),Z3506,Z774⟩,⟨Z1346,Z2613,Z3864,Z1346⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2817,(R Z4014 u86 86),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z538,(R (R u106 (R (R Z2167 u74 74) u105 105) 106) u122 122),Z3261,Z4152⟩,⟨Z808,(R u106 Z2367 106),Z3619,Z808⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z2652,Z3909,(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z1818,(R Z2885 u64 64),Z4053,Z1818⟩⟩⟩,⟨⟨⟨Z159,(R u101 Z1892 101),(R u121 Z3036 121),Z4077⟩,⟨Z657,Z2232,Z3316,Z657⟩,⟨Z1023,Z2427,Z3758,Z1023⟩,⟨Z1562,(R u101 Z2729 101),Z3956,Z1562⟩⟩,⟨⟨(R u71 Z321 71),(R u37 (R u7 Z1962 7) 37),(R u121 Z3132 121),Z4112⟩,⟨(R u71 Z740 71),(R u106 Z2260 106),Z3434,(R u71 Z740 71)⟩,⟨Z1182,Z2479,Z3823,Z1182⟩,⟨Z1606,Z2781,Z3978,Z1606⟩⟩,⟨⟨Z451,Z2034,(R u94 Z3204 94),Z4140⟩,⟨Z787,(R u101 Z2317 101),Z3577,Z787⟩,⟨(R Z1366 u59 59),Z2623,Z3874,(R Z1366 u59 59)⟩,⟨Z1728,Z2834,Z4035,Z1728⟩⟩,⟨⟨Z563,(R (R Z2191 u41 41) u59 59),Z3292,(R Z4156 u114 114)⟩,⟨(R (R (R Z833 u18 18) u25 25) u49 49),(R u106 Z2373 106),Z3644,(R (R (R Z833 u18 18) u25 25) u49 49)⟩,⟨(R Z1499 u89 89),Z2659,Z3933,(R Z1499 u89 89)⟩,⟨Z1843,Z2907,(R Z4059 u114 114),Z1843⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u121 Z3040 121),(R Z4091 u114 114)⟩,⟨(R u94 Z686 94),Z2242,Z3327,(R u94 Z686 94)⟩,⟨(R (R Z1098 u18 18) u30 30),Z2435,Z3763,(R (R Z1098 u18 18) u30 30)⟩,⟨Z1568,(R u101 Z2745 101),(R Z3961 u86 86),Z1568⟩⟩,⟨⟨(R u7 Z340 7),(R u101 (R u71 Z1988 71) 101),(R u121 Z3142 121),Z4119⟩,⟨(R u71 Z749 71),(R u106 Z2264 106),Z3446,(R u71 Z749 71)⟩,⟨Z1197,Z2485,Z3830,Z1197⟩,⟨(R (R Z1628 u30 30) u64 64),(R (R Z2804 u86 86) u114 114),(R Z4002 u86 86),(R (R Z1628 u30 30) u64 64)⟩⟩,⟨⟨Z512,Z2057,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4144⟩,⟨Z798,Z2333,Z3593,Z798⟩,⟨(R (R Z1389 u89 89) u92 92),Z2643,Z3878,(R (R Z1389 u89 89) u92 92)⟩,⟨Z1765,Z2855,Z4043,Z1765⟩⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z2201,Z3297,Z4160⟩,⟨(R Z940 u20 20),Z2383,Z3656,(R Z940 u20 20)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z2678,(R Z3941 u86 86),(R u94 (R u90 Z1538 90) 94)⟩,⟨Z1858,Z2911,Z4063,Z1858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1869,(R u58 (R u57 Z2947 57) 58),Z4069⟩,⟨Z609,(R Z2220 u105 105),Z3303,Z4165⟩,⟨(R u84 (R u82 Z999 82) 84),Z2394,Z3675,(R u84 (R u82 Z999 82) 84)⟩,⟨Z1553,Z2690,Z3948,Z1553⟩⟩,⟨⟨Z267,(R u101 Z1932 101),Z3086,Z4104⟩,⟨Z705,(R u106 Z2253 106),Z3339,Z705⟩,⟨(R u7 Z1145 7),(R Z2461 u64 64),Z3789,(R u7 Z1145 7)⟩,⟨Z1589,Z2762,Z3970,Z1589⟩⟩,⟨⟨(R u71 Z367 71),Z2022,Z3158,Z4125⟩,⟨Z770,Z2274,Z3479,Z770⟩,⟨(R u84 Z1226 84),Z2594,Z3860,(R u84 Z1226 84)⟩,⟨(R u94 Z1636 94),Z2811,(R (R Z4011 u86 86) u114 114),(R u94 Z1636 94)⟩⟩,⟨⟨Z529,(R u106 Z2154 106),Z3258,Z4149⟩,⟨Z805,(R u106 Z2361 106),Z3616,Z805⟩,⟨Z1401,Z2648,Z3885,Z1401⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z2880 u64 64),Z4048,(R (R Z1813 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R Z1888 u5 5) 37),(R u121 Z3027 121),Z4074⟩,⟨(R Z649 u69 69),Z2229,Z3308,(R Z649 u69 69)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2418,Z3721,(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1558,Z2700,Z3953,Z1558⟩⟩,⟨⟨(R u7 Z316 7),(R u101 Z1937 101),(R (R Z3101 u92 92) u122 122),Z4109⟩,⟨(R u71 Z733 71),Z2257,Z3384,(R u71 Z733 71)⟩,⟨(R u71 Z1172 71),Z2472,Z3806,(R u71 Z1172 71)⟩,⟨Z1598,Z2771,Z3975,Z1598⟩⟩,⟨⟨Z386,Z2029,(R u94 Z3194 94),Z4129⟩,⟨Z776,(R u101 Z2304 101),Z3528,Z776⟩,⟨(R (R Z1363 u25 25) u59 59),(R (R Z2615 u49 49) u59 59),Z3866,(R (R Z1363 u25 25) u59 59)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2824,(R Z4015 u86 86),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R Z544 u67 67),(R (R u106 (R (R Z2168 u74 74) u105 105) 106) u122 122),Z3262,(R Z4153 u114 114)⟩,⟨Z809,(R u106 Z2368 106),Z3620,Z809⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z2653,Z3915,(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z1824,Z2888,Z4055,Z1824⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u101 Z1895 101),(R u121 Z3037 121),Z4078⟩,⟨(R Z675 u30 30),Z2233,Z3319,(R Z675 u30 30)⟩,⟨Z1025,Z2430,Z3759,Z1025⟩,⟨Z1564,(R u101 Z2732 101),Z3957,Z1564⟩⟩,⟨⟨(R u71 Z330 71),(R u37 (R u7 Z1971 7) 37),(R u121 Z3136 121),Z4113⟩,⟨(R u71 Z745 71),(R u106 Z2261 106),Z3436,(R u71 Z745 71)⟩,⟨Z1184,Z2481,Z3825,Z1184⟩,⟨Z1611,Z2793,Z3979,Z1611⟩⟩,⟨⟨Z493,Z2051,(R Z3205 u122 122),(R Z4141 u114 114)⟩,⟨Z788,(R Z2325 u105 105),Z3578,Z788⟩,⟨(R (R Z1367 u25 25) u59 59),Z2627,Z3875,(R (R Z1367 u25 25) u59 59)⟩,⟨(R Z1737 u42 42),Z2837,Z4038,(R Z1737 u42 42)⟩⟩,⟨⟨Z569,(R (R Z2193 u41 41) u59 59),Z3293,(R Z4157 u114 114)⟩,⟨Z917,(R u106 Z2374 106),Z3645,Z917⟩,⟨(R u94 (R u90 Z1527 90) 94),Z2661,Z3935,(R u94 (R u90 Z1527 90) 94)⟩,⟨Z1846,Z2908,Z4060,Z1846⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1905,(R u121 Z3041 121),Z4097⟩,⟨(R u94 Z688 94),Z2243,Z3328,(R u94 Z688 94)⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z2456 u64 64),Z3776,(R (R Z1102 u18 18) u30 30)⟩,⟨Z1583,Z2748,Z3963,Z1583⟩⟩,⟨⟨(R u7 Z342 7),(R u101 (R u71 Z1997 71) 101),(R u121 Z3143 121),(R Z4120 u114 114)⟩,⟨(R u71 Z751 71),(R u106 Z2265 106),Z3452,(R u71 Z751 71)⟩,⟨Z1198,Z2487,Z3831,Z1198⟩,⟨(R (R Z1629 u30 30) u64 64),(R (R Z2805 u86 86) u114 114),(R Z4005 u86 86),(R (R Z1629 u30 30) u64 64)⟩⟩,⟨⟨(R u73 Z520 73),Z2058,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4145⟩,⟨Z799,Z2343,Z3596,Z799⟩,⟨(R (R Z1390 u89 89) u92 92),Z2644,Z3880,(R (R Z1390 u89 89) u92 92)⟩,⟨Z1773,Z2856,(R Z4044 u114 114),Z1773⟩⟩,⟨⟨(R (R Z596 u74 74) u92 92),Z2203,Z3298,Z4161⟩,⟨(R u84 Z948 84),Z2385,Z3658,(R u84 Z948 84)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R u84 Z2680 84),Z3943,(R u94 (R u90 Z1539 90) 94)⟩,⟨Z1859,(R u121 Z2935 121),Z4064,Z1859⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 Z1873 37),(R u58 (R u57 Z2948 57) 58),Z4071⟩,⟨(R (R Z621 u5 5) u9 9),(R Z2222 u105 105),Z3304,Z4166⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2401,Z3690,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1554,(R u84 Z2691 84),Z3949,Z1554⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R u101 Z1933 101),Z3095,Z4106⟩,⟨(R u7 Z707 7),Z2254,Z3341,(R u7 Z707 7)⟩,⟨(R u7 Z1148 7),Z2462,Z3791,(R u7 Z1148 7)⟩,⟨Z1590,Z2764,Z3972,Z1590⟩⟩,⟨⟨(R u71 Z368 71),Z2023,(R (R (R Z3182 u30 30) u61 61) u64 64),Z4126⟩,⟨Z771,(R u37 Z2278 37),Z3501,Z771⟩,⟨(R u84 Z1227 84),Z2601,Z3861,(R u84 Z1227 84)⟩,⟨(R u94 Z1648 94),Z2813,(R Z4012 u86 86),(R u94 Z1648 94)⟩⟩,⟨⟨(R u73 Z531 73),(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3259,Z4150⟩,⟨Z806,(R u106 Z2362 106),Z3617,Z806⟩,⟨Z1404,Z2649,Z3886,Z1404⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z2881 u64 64),Z4049,(R (R Z1814 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨Z141,(R u101 Z1889 101),(R u121 Z3028 121),Z4075⟩,⟨Z652,Z2230,Z3309,Z652⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2420,Z3722,(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1559,(R u37 Z2716 37),(R Z3954 u114 114),Z1559⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1938 101),(R (R Z3102 u92 92) u122 122),Z4110⟩,⟨(R u71 Z736 71),Z2258,Z3385,(R u71 Z736 71)⟩,⟨(R u71 Z1174 71),Z2474,Z3809,(R u71 Z1174 71)⟩,⟨Z1600,Z2772,Z3976,Z1600⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z2030,(R u94 Z3199 94),Z4130⟩,⟨Z777,(R u101 Z2310 101),Z3572,Z777⟩,⟨(R (R Z1364 u25 25) u59 59),(R (R Z2616 u49 49) u59 59),Z3868,(R (R Z1364 u25 25) u59 59)⟩,⟨Z1712,Z2829,(R Z4016 u86 86),Z1712⟩⟩,⟨⟨Z546,(R (R u106 (R Z2169 u74 74) 106) u122 122),Z3263,(R Z4154 u114 114)⟩,⟨Z810,Z2369,Z3635,Z810⟩,⟨(R u94 Z1476 94),Z2655,Z3923,(R u94 Z1476 94)⟩,⟨Z1839,Z2892,Z4057,Z1839⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R u101 Z1896 101),(R u121 Z3038 121),Z4079⟩,⟨(R Z678 u30 30),Z2240,Z3321,(R Z678 u30 30)⟩,⟨Z1028,Z2432,Z3760,Z1028⟩,⟨Z1565,(R u101 Z2738 101),Z3958,Z1565⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u37 (R u7 Z1973 7) 37),(R u121 Z3137 121),Z4116⟩,⟨(R u71 Z746 71),(R u106 Z2262 106),Z3437,(R u71 Z746 71)⟩,⟨Z1186,Z2482,Z3826,Z1186⟩,⟨Z1623,(R (R Z2801 u86 86) u114 114),(R Z4000 u86 86),Z1623⟩⟩,⟨⟨Z499,Z2054,Z3211,Z4142⟩,⟨Z790,Z2329,Z3579,Z790⟩,⟨Z1384,Z2641,Z3876,Z1384⟩,⟨(R u106 Z1749 106),Z2841,Z4040,(R u106 Z1749 106)⟩⟩,⟨⟨Z571,(R (R Z2194 u41 41) u59 59),Z3295,Z4158⟩,⟨Z932,Z2379,Z3652,Z932⟩,⟨(R u94 (R u90 Z1532 90) 94),Z2664,Z3937,(R u94 (R u90 Z1532 90) 94)⟩,⟨Z1853,Z2909,Z4061,Z1853⟩⟩⟩,⟨⟨⟨Z259,(R u37 Z1907 37),Z3052,Z4099⟩,⟨(R u94 Z694 94),(R u106 Z2250 106),Z3331,(R u94 Z694 94)⟩,⟨(R u7 Z1135 7),Z2457,Z3784,(R u7 Z1135 7)⟩,⟨Z1584,Z2753,Z3964,Z1584⟩⟩,⟨⟨(R u71 Z363 71),(R u101 (R u71 Z1999 71) 101),(R u121 Z3144 121),(R Z4121 u114 114)⟩,⟨Z758,Z2266,Z3463,Z758⟩,⟨(R u84 Z1213 84),(R u121 Z2525 121),Z3832,(R u84 Z1213 84)⟩,⟨(R (R Z1630 u30 30) u64 64),Z2806,(R Z4006 u86 86),(R (R Z1630 u30 30) u64 64)⟩⟩,⟨⟨(R u73 Z522 73),Z2059,(R (R Z3236 u59 59) u64 64),Z4146⟩,⟨Z801,Z2344,Z3613,Z801⟩,⟨(R (R Z1391 u89 89) u92 92),Z2645,Z3881,(R (R Z1391 u89 89) u92 92)⟩,⟨Z1788,Z2858,Z4045,Z1788⟩⟩,⟨⟨(R (R Z598 u74 74) u92 92),(R Z2217 u105 105),Z3300,Z4162⟩,⟨(R u84 Z952 84),Z2388,Z3663,(R u84 Z952 84)⟩,⟨(R u94 Z1542 94),Z2681,Z3944,(R u94 Z1542 94)⟩,⟨Z1860,(R u121 Z2936 121),Z4065,Z1860⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 Z1879 37),(R u58 (R u57 Z2951 57) 58),Z4072⟩,⟨(R u73 Z626 73),Z2223,Z3305,Z4167⟩,⟨(R u84 Z1003 84),Z2411,Z3716,(R u84 Z1003 84)⟩,⟨Z1556,(R u84 Z2692 84),Z3950,Z1556⟩⟩,⟨⟨(R u7 Z306 7),(R u101 Z1934 101),(R Z3099 u122 122),Z4107⟩,⟨(R u7 Z720 7),Z2255,Z3351,(R u7 Z720 7)⟩,⟨(R u71 Z1163 71),Z2466,Z3792,(R u71 Z1163 71)⟩,⟨Z1592,Z2766,Z3973,Z1592⟩⟩,⟨⟨(R u71 Z369 71),Z2025,(R u94 Z3188 94),Z4127⟩,⟨Z773,(R u37 Z2285 37),Z3503,Z773⟩,⟨Z1341,Z2604,Z3863,Z1341⟩,⟨(R Z1657 u92 92),Z2815,(R Z4013 u86 86),(R Z1657 u92 92)⟩⟩,⟨⟨(R u73 Z535 73),(R (R u106 (R (R Z2166 u74 74) u105 105) 106) u122 122),Z3260,Z4151⟩,⟨Z807,(R u106 Z2366 106),Z3618,Z807⟩,⟨Z1413,Z2650,Z3895,Z1413⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z2884 u64 64),Z4050,(R (R Z1817 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨Z156,(R u101 Z1891 101),(R u121 Z3029 121),Z4076⟩,⟨Z656,Z2231,Z3314,Z656⟩,⟨(R (R u84 Z1021 84) u92 92),Z2424,Z3724,(R (R u84 Z1021 84) u92 92)⟩,⟨Z1560,(R (R Z2722 u49 49) u61 61),Z3955,Z1560⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1939 101),(R (R Z3104 u92 92) u122 122),Z4111⟩,⟨(R u71 Z739 71),Z2259,Z3390,(R u71 Z739 71)⟩,⟨(R u71 Z1175 71),Z2477,Z3820,(R u71 Z1175 71)⟩,⟨Z1603,Z2773,Z3977,Z1603⟩⟩,⟨⟨(R (R (R (R u73 Z436 73) u74 74) u89 89) u105 105),Z2031,(R u94 Z3200 94),Z4131⟩,⟨Z785,(R u101 Z2316 101),Z3575,Z785⟩,⟨(R (R Z1365 u25 25) u59 59),(R (R Z2618 u49 49) u59 59),Z3873,(R (R Z1365 u25 25) u59 59)⟩,⟨Z1724,Z2833,Z4034,Z1724⟩⟩,⟨⟨Z554,Z2170,Z3291,(R Z4155 u114 114)⟩,⟨(R u1 Z823 1),(R u106 Z2372 106),Z3642,(R u1 Z823 1)⟩,⟨(R u94 Z1477 94),Z2658,(R Z3927 u114 114),(R u94 Z1477 94)⟩,⟨Z1842,Z2906,Z4058,Z1842⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R u101 Z1901 101),(R u121 Z3039 121),Z4087⟩,⟨(R u94 Z681 94),Z2241,Z3322,(R u94 Z681 94)⟩,⟨Z1032,Z2434,Z3762,Z1032⟩,⟨Z1566,(R u101 Z2740 101),Z3959,Z1566⟩⟩,⟨⟨Z334,(R u37 (R u7 Z1974 7) 37),(R u121 Z3138 121),Z4117⟩,⟨(R u71 Z748 71),(R u106 Z2263 106),Z3439,(R u71 Z748 71)⟩,⟨Z1196,Z2484,Z3829,Z1196⟩,⟨(R Z1627 u30 30),(R (R Z2802 u86 86) u114 114),(R Z4001 u86 86),(R Z1627 u30 30)⟩⟩,⟨⟨Z503,Z2056,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4143⟩,⟨Z795,Z2332,Z3589,Z795⟩,⟨(R (R Z1388 u89 89) u92 92),Z2642,Z3877,(R (R Z1388 u89 89) u92 92)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z2843,Z4042,(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R Z2195 u59 59),Z3296,Z4159⟩,⟨Z935,Z2382,Z3654,Z935⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z2670 u20 20),Z3939,(R u94 (R u90 Z1533 90) 94)⟩,⟨Z1855,Z2910,Z4062,Z1855⟩⟩⟩,⟨⟨⟨Z261,(R u37 Z1912 37),(R (R Z3077 u59 59) u64 64),Z4101⟩,⟨(R u94 Z698 94),(R u106 Z2251 106),Z3333,(R u94 Z698 94)⟩,⟨(R u7 Z1139 7),(R Z2458 u64 64),Z3786,(R u7 Z1139 7)⟩,⟨Z1585,Z2757,Z3965,Z1585⟩⟩,⟨⟨(R u71 Z365 71),(R u101 (R u71 Z2000 71) 101),(R u121 Z3150 121),Z4123⟩,⟨Z762,Z2268,Z3465,Z762⟩,⟨(R u84 Z1215 84),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3854,(R u84 Z1215 84)⟩,⟨(R Z1631 u64 64),Z2807,(R Z4009 u86 86),(R Z1631 u64 64)⟩⟩,⟨⟨(R u73 Z523 73),Z2060,(R (R Z3237 u59 59) u61 61),(R Z4147 u114 114)⟩,⟨Z802,Z2345,Z3614,Z802⟩,⟨(R Z1393 u89 89),Z2646,Z3883,(R Z1393 u89 89)⟩,⟨Z1791,Z2859,Z4046,Z1791⟩⟩,⟨⟨Z599,(R Z2218 u105 105),Z3301,Z4163⟩,⟨(R (R Z969 u67 67) u81 81),Z2389,Z3665,(R (R Z969 u67 67) u81 81)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R u84 Z2682 84),Z3945,(R u94 (R u90 Z1545 90) 94)⟩,⟨Z1867,(R u121 Z2939 121),Z4067,Z1867⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2249378 ok2249378)
