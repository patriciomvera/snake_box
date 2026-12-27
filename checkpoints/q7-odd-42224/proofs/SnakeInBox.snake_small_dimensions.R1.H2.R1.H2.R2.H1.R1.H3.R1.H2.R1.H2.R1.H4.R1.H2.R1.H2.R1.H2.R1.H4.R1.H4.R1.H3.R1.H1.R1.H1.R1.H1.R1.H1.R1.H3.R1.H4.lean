import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3342663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8265006124671490523280) (lf 16644882534) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105015911309487) (lf 130307766132933)) (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (lf 57727649128457) (lf 8560226109437932765320) (lf 68726792429613)) (node (node (lf 117108525703317) (lf 109961632350236) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 46734814781461) (lf 16577781943)) (node (node (lf 2214830107) (lf 138550679928886) (lf 2214830107) (lf 2214830107)) (lf 1107989974220161174) (lf 68725987057741) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3424597) (lf 10000343173) (lf 10000343173)) (lf 29139809902597) (lf 581699) (lf 9076870068535266394310)) (node (node (lf 5435957257) (lf 10470088732) (lf 5435957257) (lf 5435957257)) (lf 1044931881915957384) (lf 5436448837) (lf 130307497500845)) (node (node (lf 3691192343) (lf 123156577386536) (lf 3691192343) (lf 3691192343)) (lf 132503030833297) (lf 990909030104334484) (lf 2072701)) (node (node (lf 990879889489084564) (lf 126456722931776) (lf 990879889489084564) (lf 990879889489084564)) (lf 105015911211163) (lf 139103053652125) (lf 3457315))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (lf 125906229469349) (lf 117111478853765) (lf 136905372803303)) (node (node (lf 10134659219) (lf 15033171975) (lf 10134659219) (lf 10134659219)) (lf 97318390292645) (lf 663631) (lf 1076488969238724782)) (node (node (lf 31337759301641) (lf 125355869110316) (lf 31337759301641) (lf 31337759301641)) (lf 12148170915) (lf 48933972287513) (lf 16980517057)) (node (node (lf 12819095703) (lf 16913031292) (lf 12819095703) (lf 12819095703)) (lf 3959857181) (lf 53332690051105) (lf 3309873))) (node (node (node (lf 110512261111941) (lf 3359083) (lf 110512261111941) (lf 110512261111941)) (lf 96218610196643) (lf 1035941177349128326) (lf 8855486620552901755048)) (node (node (lf 29138736029701) (lf 105563317338136) (lf 29138736029701) (lf 29138736029701)) (lf 7449485359) (lf 123709085524113) (lf 811059)) (node (node (lf 972865490711134356) (lf 126455917625396) (lf 972865490711134356) (lf 972865490711134356)) (lf 99517749035156) (lf 1794139) (lf 3326211)) (node (node (lf 106113677910173) (lf 123159530176596) (lf 106113677910173) (lf 106113677910173)) (lf 1564735) (lf 15369789603) (lf 3277117)))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 16913465468) (lf 11208532131) (lf 11208532131)) (lf 1581121) (lf 1062977070778040484)) (node (node (lf 9961593105864873607174) (lf 3441021) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 89464347826474012186542088) (lf 12175328519692063703106) (lf 132507057873069)) (node (node (lf 99516339626117) (lf 125354795368476) (lf 99516339626117) (lf 99516339626117)) (lf 35737416572945) (lf 12544182333624451366932) (lf 136905708339416)) (node (node (lf 85837127537679366701088780) (lf 125356808634426) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35737953558581) (lf 123709890977949) (lf 3211543))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (lf 55528894275589) (lf 1728707) (lf 9076870068535266164902)) (node (node (lf 82209907429036952849055752) (lf 12080701492) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 102816082665643) (lf 6241755205) (lf 9298240007368015970476)) (node (node (lf 87421443301523) (lf 16644374568) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497320592) (lf 1540282755513466902) (lf 16980484317)) (node (node (lf 1302559) (lf 13423370312) (lf 1302559) (lf 1302559)) (lf 138001260044443) (lf 9298167940976811278492) (lf 3309863))) (node (node (node (lf 40133852209157) (lf 3391845) (lf 40133852209157) (lf 40133852209157)) (lf 125905692565637) (lf 125907840311429) (lf 128108608430249)) (node (node (lf 10403111059) (lf 1966087) (lf 10403111059) (lf 10403111059)) (lf 130303739125901) (lf 1712335) (lf 16175194289)) (node (node (lf 84628054252196339615170568) (lf 138550008840236) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12282388627) (lf 123709622493337) (lf 16711950529)) (node (node (lf 53330676293663) (lf 125357748158536) (lf 53330676293663) (lf 53330676293663)) (lf 8389091357) (lf 12986944728738332016672) (lf 3424565))) (node (node (node (lf 110512261243017) (lf 3309935) (lf 110512261243017) (lf 110512261243017)) (lf 127005875314855) (lf 57729796874311) (lf 7315742819)) (node (node (lf 46732801187861) (lf 123155503644696) (lf 46732801187861) (lf 46732801187861)) (lf 7449468967) (lf 8855446076609906966672) (lf 2023651)) (node (node (lf 1269787) (lf 102266795671606) (lf 1269787) (lf 1269787)) (lf 31339772698647) (lf 16846135515) (lf 3514795)) (node (node (lf 88521223381137) (lf 16644735060) (lf 88521223381137) (lf 88521223381137)) (lf 4362592311) (lf 8634112179769926238370) (lf 3375425)))) (node (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (lf 11476983971) (lf 4362543137) (lf 1892455)) (node (node (lf 1433735) (lf 3359103) (lf 1433735) (lf 1433735)) (lf 92919941079177) (lf 1925325) (lf 139104396091621)) (node (node (lf 7822122132367603810436) (lf 138548935098396) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030849709) (lf 121510330785989) (lf 1007707)) (node (node (lf 86322065875085) (lf 12885450816) (lf 86322065875085) (lf 86322065875085)) (lf 35737953558553) (lf 123709890928845) (lf 3473689))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (lf 125905424130211) (lf 55531042054213) (lf 57731273498665)) (node (node (lf 11879456905) (lf 12885426183) (lf 11879456905) (lf 11879456905)) (lf 102816082649251) (lf 15906513101) (lf 7449960495)) (node (node (lf 711652314142883974) (lf 102266124582956) (lf 711652314142883974) (lf 711652314142883974)) (lf 3959857203) (lf 6510288981) (lf 210014909087806)) (node (node (lf 4228112407) (lf 15033983072) (lf 4228112407) (lf 4228112407)) (lf 1126004372998013082) (lf 6510338139) (lf 3457321))) (node (node (node (lf 40134926016521) (lf 3539301) (lf 40134926016521) (lf 40134926016521)) (lf 8412526040113556504708) (lf 8412634141899923931268) (lf 136904835899593)) (node (node (lf 7748434236364146507923) (lf 16912449543) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130303739076749) (lf 1712209) (lf 16175145169)) (node (node (lf 84122774184073) (lf 12080144436) (lf 84122774184073) (lf 84122774184073)) (lf 31339638579237) (lf 136904298930377) (lf 138554573062336)) (node (node (lf 35736342732817) (lf 138551887888456) (lf 35736342732817) (lf 35736342732817)) (lf 4362444829) (lf 8302034753247350751392) (lf 3359031))) (node (node (node (lf 7379454317793297612932) (lf 3391859) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 6715398561535624495238) (lf 99135754527523827993837576) (lf 16846266603)) (node (node (lf 86321931657363) (lf 92369446043676) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 5704933395) (lf 2056403)) (node (node (lf 102814874558611) (lf 109963377180726) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579666835849238) (lf 9224371956933029675162) (lf 3211529)) (node (node (lf 123705863938193) (lf 16107962464) (lf 123705863938193) (lf 123705863938193)) (lf 4228309039) (lf 59930430971941) (lf 3522881)))) (node (node (node (node (lf 2483101701) (lf 3244369) (lf 2483101701) (lf 2483101701)) (lf 55528088969251) (lf 12953575585) (lf 13208364209916567371814)) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (lf 792726454291169416) (lf 1925315) (lf 139104396091565)) (node (node (lf 30238247673875) (lf 105564391079976) (lf 30238247673875) (lf 30238247673875)) (lf 97318390276241) (lf 119311307415701) (lf 16980598971)) (node (node (lf 121506840682637) (lf 13893107776) (lf 121506840682637) (lf 121506840682637)) (lf 31339638497305) (lf 139103322218653) (lf 3391773))) (node (node (node (lf 319495) (lf 3375457) (lf 319495) (lf 319495)) (lf 99517413531813) (lf 117111747322053) (lf 132506789404901)) (node (node (lf 14027202705) (lf 13422362631) (lf 14027202705) (lf 14027202705)) (lf 1053944579064422562) (lf 15906611405) (lf 132507192058031)) (node (node (lf 18143619768341) (lf 109962706092076) (lf 18143619768341) (lf 18143619768341)) (lf 3691405347) (lf 6510288921) (lf 16980582641)) (node (node (lf 12819112095) (lf 1966275) (lf 12819112095) (lf 12819112095)) (lf 4362559533) (lf 1008928926708908190) (lf 3440941))) (node (node (node (lf 84122371432581) (lf 3457383) (lf 84122371432581) (lf 84122371432581)) (lf 30239724216359) (lf 6912811079) (lf 136905372803241)) (node (node (lf 46730922074131) (lf 94568200896536) (lf 46730922074131) (lf 46730922074131)) (lf 1062944631225090188) (lf 12396576851988690042896) (lf 1007715)) (node (node (lf 119307280507017) (lf 13893009460) (lf 119307280507017) (lf 119307280507017)) (lf 11363446580124630417428) (lf 1117015867454554312) (lf 3195139)) (node (node (lf 53330676293657) (lf 2031695) (lf 53330676293657) (lf 53330676293657)) (lf 8389042221) (lf 6778806307) (lf 3506487))) (node (node (node (lf 95118293082253) (lf 3539315) (lf 95118293082253) (lf 95118293082253)) (lf 1384489) (lf 128106595147913) (lf 9224444023324234498218)) (node (node (lf 117108525670547) (lf 102265050841116) (lf 117108525670547) (lf 117108525670547)) (lf 16040452267) (lf 14698569875) (lf 1728691)) (node (node (lf 120409073868947) (lf 125356540198966) (lf 120409073868947) (lf 120409073868947)) (lf 135802505322663) (lf 53332555816989) (lf 3211535)) (node (node (lf 123708011454617) (lf 16107995236) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405487) (lf 13134550210374361710628) (lf 3211591))))) (node (node (node (node (node (lf 1106053) (lf 3375433) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 138553901154406) (lf 2617548835) (lf 2617548835)) (lf 105015911309471) (lf 130307766132901)) (node (node (lf 918828892453707908) (lf 3375485) (lf 918828892453707908) (lf 918828892453707908)) (lf 89462576903014139050622984) (lf 8560262138234951729288) (lf 59930162339885)) (node (node (lf 99516071190661) (lf 13892812828) (lf 99516071190661) (lf 99516071190661)) (lf 1450033) (lf 51132995510293) (lf 136356019617974)) (node (node (lf 2214830101) (lf 105565599039546) (lf 2214830101) (lf 2214830101)) (lf 1107986125593821334) (lf 68725987057693) (lf 3375377))) (node (node (node (lf 11074084997) (lf 3473749) (lf 11074084997) (lf 11074084997)) (lf 55528894308389) (lf 680003) (lf 9076870068535266394278)) (node (node (lf 3288604689) (lf 11275395112) (lf 3288604689) (lf 3288604689)) (lf 1044931881915941000) (lf 6241787981) (lf 139104127393965)) (node (node (lf 3691175955) (lf 125355600674856) (lf 3691175955) (lf 3691175955)) (lf 106114751733905) (lf 990910679573102740) (lf 8389501021)) (node (node (lf 990879889489084556) (lf 16107700288) (lf 990879889489084556) (lf 990879889489084556)) (lf 138001528610987) (lf 9298167940976811344076) (lf 3178789))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (lf 125905424130181) (lf 125907571875973) (lf 132506789404841)) (node (node (lf 10403094675) (lf 15033491552) (lf 10403094675) (lf 10403094675)) (lf 97318390292621) (lf 647239) (lf 16175194349)) (node (node (lf 31338296188949) (lf 126455380754476) (lf 31338296188949) (lf 31338296188949)) (lf 12148170899) (lf 53332287234073) (lf 16980385985)) (node (node (lf 14966579351) (lf 13422420040) (lf 14966579351) (lf 14966579351)) (lf 8389091381) (lf 12986944728738600517712) (lf 3326257))) (node (node (node (lf 92919001391241) (lf 3211631) (lf 92919001391241) (lf 92919001391241)) (lf 100616656707747) (lf 1646665) (lf 9150634525732254580904)) (node (node (lf 46730922074117) (lf 13087473688) (lf 46730922074117) (lf 46730922074117)) (lf 4228243499) (lf 132505178546321) (lf 679987)) (node (node (lf 972861642219094152) (lf 16107601972) (lf 972861642219094152) (lf 972861642219094152)) (lf 12148048020) (lf 6376087635) (lf 3350935)) (node (node (lf 123705863954589) (lf 125358553464916) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244535) (lf 15772475619) (lf 3326269)))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (lf 11476967587) (lf 4362592313) (lf 1044961022799544484)) (node (node (lf 1302673) (lf 3473789) (lf 1302673) (lf 1302673)) (lf 89464347826477860678582280) (lf 1695949) (lf 139104127639781)) (node (node (lf 117108525670533) (lf 126454307012636) (lf 117108525670533) (lf 117108525670533)) (lf 11215841098488869093392) (lf 12544200349672429617172) (lf 2056315)) (node (node (lf 88521223397525) (lf 16107651130) (lf 88521223397525) (lf 88521223397525)) (lf 31339772813353) (lf 139103053766869) (lf 3375385))) (node (node (node (lf 13221601413) (lf 3408215) (lf 13221601413) (lf 13221601413)) (lf 88255274378863047984037892) (lf 1859779) (lf 9076870067985174806694)) (node (node (lf 9731940489) (lf 12214255623) (lf 9731940489) (lf 9731940489)) (lf 102815948431523) (lf 7315497029) (lf 9298240007367613317292)) (node (node (lf 100615582834835) (lf 138549740404776) (lf 100615582834835) (lf 100615582834835)) (lf 8855301943827497287824) (lf 1540279456575832086) (lf 139105000063196)) (node (node (lf 2214846487) (lf 1695939) (lf 2214846487) (lf 2214846487)) (lf 855786745484361882) (lf 9298167940976408625308) (lf 3375401))) (node (node (node (lf 40134925950981) (lf 3424613) (lf 40134925950981) (lf 40134925950981)) (lf 125906229436549) (lf 125908377182341) (lf 136905372803301)) (node (node (lf 14161207443) (lf 1966215) (lf 14161207443) (lf 14161207443)) (lf 97318390243469) (lf 1695943) (lf 16175177961)) (node (node (lf 84628054252200188107210760) (lf 100067638165556) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12550824099) (lf 136903762026697) (lf 16175079617)) (node (node (lf 18143888220177) (lf 126457259802696) (lf 18143888220177) (lf 18143888220177)) (lf 4362510381) (lf 12986944727638820388896) (lf 3473717))) (node (node (node (lf 6198790635083801870468) (lf 3342703) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005338427555) (lf 44535120453641) (lf 7449960491)) (node (node (lf 46732801122309) (lf 16107372568) (lf 46732801122309) (lf 46732801122309)) (lf 7449600047) (lf 1728595) (lf 2023635)) (node (node (lf 10404368998033204142098) (lf 105565330604086) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835947558) (lf 14832853147) (lf 3547567)) (node (node (lf 106113677893785) (lf 138552693194836) (lf 106113677893785) (lf 106113677893785)) (lf 4362592303) (lf 1876069) (lf 3408193)))) (node (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (lf 8338730055520019054755) (lf 4362477601) (lf 61029808365639)) (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (lf 128104447402149) (lf 1794255) (lf 132507057823949)) (node (node (lf 7822230218758660702340) (lf 94569274638376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751783081) (lf 117112149942421) (lf 1007675)) (node (node (lf 121506572230805) (lf 13087801408) (lf 121506572230805) (lf 121506572230805)) (lf 31339772715033) (lf 139103322218709) (lf 3490073))) (node (node (node (lf 7231862348606289805445) (lf 3539287) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413499043) (lf 55531042086981) (lf 57731273269289)) (node (node (lf 14026940553) (lf 12886007872) (lf 14026940553) (lf 14026940553)) (lf 129205167055019) (lf 14832738501) (lf 7449927727)) (node (node (lf 819742003801809030) (lf 105564659515436) (lf 819742003801809030) (lf 819742003801809030)) (lf 3557187619) (lf 5973385289) (lf 210014908956734)) (node (node (lf 6375596055) (lf 15302418532) (lf 6375596055) (lf 6375596055)) (lf 1126002723126591642) (lf 794719) (lf 3506473))) (node (node (node (lf 40134926082057) (lf 3359079) (lf 40134926082057) (lf 40134926082057)) (lf 1368103) (lf 8412670170696942895236) (lf 136904835899561)) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (lf 792728653582860428) (lf 53331750395977) (lf 16175145137)) (node (node (lf 119307280507029) (lf 13087703092) (lf 119307280507029) (lf 119307280507029)) (lf 3557187621) (lf 123709622395033) (lf 136355549806784)) (node (node (lf 53328528777233) (lf 15033172047) (lf 53328528777233) (lf 53328528777233)) (lf 8389140525) (lf 1859683) (lf 3408183))) (node (node (node (lf 9887797121270329483268) (lf 3424627) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8486285992611741450374) (lf 99135754527527676485877768) (lf 15906726059)) (node (node (lf 99516071190675) (lf 94568469331996) (lf 99516071190675) (lf 99516071190675)) (lf 16040468655) (lf 745555) (lf 2056371)) (node (node (lf 120409073885339) (lf 13893025846) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579116744491030) (lf 1810525) (lf 3326217)) (node (node (lf 123708011454621) (lf 16644833376) (lf 123708011454621) (lf 123708011454621)) (lf 4228309023) (lf 59930162274341) (lf 3547567)))) (node (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (lf 55528894275619) (lf 106115624206496) (lf 13208337187768711561254)) (node (node (lf 5435957261) (lf 3506559) (lf 5435957261) (lf 5435957261)) (lf 1044931881915957412) (lf 1925339) (lf 132507057627309)) (node (node (lf 1677910035) (lf 13087604776) (lf 1677910035) (lf 1677910035)) (lf 132503030833321) (lf 990910679573217476) (lf 16846250171)) (node (node (lf 121506572181645) (lf 116561118134336) (lf 121506572181645) (lf 121506572181645)) (lf 35737953443865) (lf 139103053717709) (lf 3522845))) (node (node (node (lf 581639) (lf 3408225) (lf 581639) (lf 581639)) (lf 95119098552453) (lf 125907840344261) (lf 136904835916005)) (node (node (lf 7674638256168252833928) (lf 13422878792) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417261) (lf 14832738445) (lf 1080995317913796814)) (node (node (lf 13745439023113) (lf 13892943916) (lf 13745439023113) (lf 13745439023113)) (lf 3691405331) (lf 5973286937) (lf 16980582625)) (node (node (lf 10671579287) (lf 2031683) (lf 10671579287) (lf 10671579287)) (lf 4362559517) (lf 123160269275294) (lf 3178801))) (node (node (node (lf 92918464454789) (lf 3506535) (lf 92918464454789) (lf 92918464454789)) (lf 56628003282983) (lf 98531217785703672605851654) (lf 132506789159081)) (node (node (lf 46732801122323) (lf 98966247473176) (lf 46732801122323) (lf 46732801122323)) (lf 1062946280693858444) (lf 132505178579145) (lf 1007699)) (node (node (lf 119307817394313) (lf 116560312827956) (lf 119307817394313) (lf 119307817394313)) (lf 12148162724) (lf 1008925627771322520) (lf 3227907)) (node (node (lf 53330676293649) (lf 2031823) (lf 53330676293649) (lf 53330676293649)) (lf 8389042205) (lf 6913024035) (lf 3522871))) (node (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (lf 22542605918217) (lf 128106595131529) (lf 1941613)) (node (node (lf 117110136283283) (lf 105563585773596) (lf 117110136283283) (lf 117110136283283)) (lf 12819226791) (lf 981901281160872082) (lf 1126035161941164210)) (node (node (lf 981871590655615122) (lf 126456051843126) (lf 981871590655615122) (lf 981871590655615122)) (lf 135801968320663) (lf 53332555767885) (lf 3244303)) (node (node (lf 8265006124671624773784) (lf 16644866148) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115691405471) (lf 13134568224772871192612) (lf 3227975))))) (node (node (node (node (node (lf 1204357) (lf 3408201) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 2031856) (lf 6644097059) (lf 6644097059)) (lf 864796144299262110) (lf 130307497435301)) (node (node (lf 385041) (lf 3391869) (lf 385041) (lf 385041)) (lf 89464347826477860678582308) (lf 8560262142083443769480) (lf 132507057873125)) (node (node (lf 117108257235077) (lf 116558702215196) (lf 117108257235077) (lf 117108257235077)) (lf 35737416622121) (lf 12544200349672429731908) (lf 16712130777)) (node (node (lf 6241394717) (lf 13087752250) (lf 6241394717) (lf 6241394717)) (lf 1107989974220062870) (lf 68725718556701) (lf 3227925))) (node (node (node (lf 13221568645) (lf 3490133) (lf 13221568645) (lf 13221568645)) (lf 55528088969221) (lf 1614019) (lf 8781695141208057757862)) (node (node (lf 5436088337) (lf 11543830572) (lf 5436088337) (lf 5436088337)) (lf 1400875) (lf 7315529805) (lf 9298240007368016167116)) (node (node (lf 3691241495) (lf 126455112319016) (lf 3691241495) (lf 3691241495)) (lf 132504104607913) (lf 5570617367) (lf 1711436586065690716)) (node (node (lf 990878240020267148) (lf 16644571200) (lf 990878240020267148) (lf 990878240020267148)) (lf 138001528610971) (lf 8265136760400524181660) (lf 3162407))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (lf 99517413499013) (lf 125908377247941) (lf 136904835915977)) (node (node (lf 12013707411) (lf 15301927012) (lf 12013707411) (lf 12013707411)) (lf 95119232770189) (lf 778319) (lf 16175194345)) (node (node (lf 31338296188937) (lf 16107536428) (lf 31338296188937) (lf 31338296188937)) (lf 12550856883) (lf 123709622493385) (lf 16712081633)) (node (node (lf 14966841503) (lf 116561655005256) (lf 14966841503) (lf 14966841503)) (lf 3959791645) (lf 12986944728738600517664) (lf 3375413))) (node (node (node (lf 110511187435657) (lf 3244399) (lf 110511187435657) (lf 110511187435657)) (lf 127004935774371) (lf 44535120453701) (lf 9150666052578913616040)) (node (node (lf 46732801155093) (lf 13892780056) (lf 46732801155093) (lf 46732801155093)) (lf 7449468971) (lf 8855446076609906966728) (lf 1666398938913718322)) (node (node (lf 972865490711134344) (lf 16644472884) (lf 972865490711134344) (lf 972865490711134344)) (lf 1499191) (lf 104576584825608357357961242) (lf 3449251)) (node (node (lf 106113677910169) (lf 126458065109076) (lf 106113677910169) (lf 106113677910169)) (lf 4362592315) (lf 15504007331) (lf 3277119)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (lf 12013838499) (lf 4362592305) (lf 1062975421309026468)) (node (node (lf 1433745) (lf 3506557) (lf 1433745) (lf 1433745)) (lf 89464347826477860678565896) (lf 1679555) (lf 130307900350637)) (node (node (lf 117110136348821) (lf 16107405340) (lf 117110136348821) (lf 117110136348821)) (lf 97318524526761) (lf 121510599237843) (lf 1024123)) (node (node (lf 88521223397517) (lf 16644522042) (lf 88521223397517) (lf 88521223397517)) (lf 31339772813337) (lf 121510733455517) (lf 3408153))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (lf 95119098552483) (lf 1613893) (lf 1908841)) (node (node (lf 10805715085) (lf 12214919222) (lf 10805715085) (lf 10805715085)) (lf 129204227498147) (lf 14027432133) (lf 1957999)) (node (node (lf 100615985504407) (lf 98967589650476) (lf 100615985504407) (lf 100615985504407)) (lf 1466419) (lf 1540282755513368598) (lf 8255299647)) (node (node (lf 4228128799) (lf 14228676692) (lf 4228128799) (lf 4228128799)) (lf 1126004372998078634) (lf 1826911) (lf 3408169))) (node (node (node (lf 22541666230281) (lf 3457381) (lf 22541666230281) (lf 22541666230281)) (lf 8412490009117514285188) (lf 8412670172896167502018) (lf 132506789388489)) (node (node (lf 12013756563) (lf 2031623) (lf 12013756563) (lf 12013756563)) (lf 130304007577765) (lf 1827023) (lf 16175177937)) (node (node (lf 84628054252200188107194376) (lf 102266661453876) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12550824083) (lf 119311307448473) (lf 138555110064352)) (node (node (lf 35736342732825) (lf 16107765832) (lf 35736342732825) (lf 35736342732825)) (lf 4362510365) (lf 15101304993) (lf 3506485))) (node (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875298467) (lf 44535120437257) (lf 109412288176133265261609002)) (node (node (lf 83417800140907063963435012) (lf 16644243480) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702699) (lf 696403) (lf 2023603)) (node (node (lf 87421711769747) (lf 12214362166) (lf 87421711769747) (lf 87421711769747)) (lf 11437260579666835947542) (lf 14967070875) (lf 3383707)) (node (node (lf 123705863938201) (lf 125359358771296) (lf 123705863938201) (lf 123705863938201)) (lf 4362592287) (lf 55531981545509) (lf 3440961)))) (node (node (node (node (lf 873787397950718084) (lf 3178833) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 11806208975238511067168) (lf 61029808136231)) (node (node (lf 1695903) (lf 3408255) (lf 1695903) (lf 1695903)) (lf 128104447402121) (lf 1925327) (lf 132507057823917)) (node (node (lf 7822230220957683957892) (lf 98967321215016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030849705) (lf 121510599237829) (lf 16980599019)) (node (node (lf 121506572230797) (lf 109964048269376) (lf 121506572230797) (lf 121506572230797)) (lf 35737953542185) (lf 123709890928797) (lf 3522841))) (node (node (node (lf 73735) (lf 3391835) (lf 73735) (lf 73735)) (lf 125905692565667) (lf 55531042021381) (lf 57731139051561)) (node (node (lf 11879587985) (lf 1105987) (lf 11879587985) (lf 11879587985)) (lf 129205167022243) (lf 15906480325) (lf 13503516619794991923246)) (node (node (lf 819742003734659206) (lf 11543273516) (lf 819742003734659206) (lf 819742003734659206)) (lf 3557187603) (lf 5973385241) (lf 210014103650366)) (node (node (lf 10805829787) (lf 15436636262) (lf 10805829787) (lf 10805829787)) (lf 9224227823600260169882) (lf 6510338079) (lf 3522857))) (node (node (node (lf 79791760533807327459983364) (lf 3408231) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 30239321546787) (lf 8412670172895966150788) (lf 128108474212521)) (node (node (lf 15944596496403) (lf 85772107743256) (lf 15944596496403) (lf 15944596496403)) (lf 1062946280693907620) (lf 53331750395921) (lf 16174948529)) (node (node (lf 88520954929289) (lf 109963242962996) (lf 88520954929289) (lf 88520954929289)) (lf 31339638464533) (lf 136904298930329) (lf 3162371)) (node (node (lf 53330676293661) (lf 1966159) (lf 53330676293661) (lf 53330676293661)) (lf 8389140509) (lf 6913040483) (lf 3424567))) (node (node (node (lf 86321394720901) (lf 3473779) (lf 86321394720901) (lf 86321394720901)) (lf 8486322024707362447494) (lf 128107132035271) (lf 16846282987)) (node (node (lf 117108257235091) (lf 98966515908636) (lf 117108257235091) (lf 117108257235091)) (lf 11745452199) (lf 14698586323) (lf 1859795)) (node (node (lf 102815008776339) (lf 116560447045686) (lf 102815008776339) (lf 102815008776339)) (lf 105015642841255) (lf 53332555817045) (lf 3178765)) (node (node (lf 106113677861009) (lf 138553498501216) (lf 106113677861009) (lf 106113677861009)) (lf 96111964126363120197550110) (lf 13134568226422340206660) (lf 3178821)))) (node (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (lf 29140078370853) (lf 1597507) (lf 13208364209916567142438)) (node (node (lf 2214731785) (lf 3539327) (lf 2214731785) (lf 2214731785)) (lf 8560081976655523119240) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 30238650343447) (lf 109962437656616) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766673) (lf 990910679573217428) (lf 16846119099)) (node (node (lf 720662262378037388) (lf 123158187999296) (lf 720662262378037388) (lf 720662262378037388)) (lf 1531963) (lf 121510330736797) (lf 3178785))) (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (lf 125905692598437) (lf 112713432342661) (lf 128108608659657)) (node (node (lf 1204243) (lf 1695879) (lf 1204243) (lf 1204243)) (lf 3288703013) (lf 15906480269) (lf 1080995317913600174)) (node (node (lf 31337759301653) (lf 116559775957036) (lf 31337759301653) (lf 31337759301653)) (lf 12282405043) (lf 53332287332425) (lf 16980582593)) (node (node (lf 12819095707) (lf 2031811) (lf 12819095707) (lf 12819095707)) (lf 8389140539) (lf 122610177917086) (lf 3211569))) (node (node (node (lf 92919001325701) (lf 3539303) (lf 92919001325701) (lf 92919001325701)) (lf 56628540153895) (lf 927851487757353094) (lf 136904835670185)) (node (node (lf 15944596496389) (lf 100065759117336) (lf 15944596496389) (lf 15944596496389)) (lf 1433647) (lf 132505178579089) (lf 1007667)) (node (node (lf 720660063086346376) (lf 123157382692916) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148162708) (lf 1117015867454554264) (lf 3252619)) (node (node (lf 87045020344130017658339344) (lf 16912449615) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 8388976669) (lf 15504023779) (lf 3359035))) (node (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663433) (lf 8560262142083443769540) (lf 68726792478821)) (node (node (lf 86321931657349) (lf 10469531676) (lf 86321931657349) (lf 86321931657349)) (lf 16040452263) (lf 1744981) (lf 16712130791)) (node (node (lf 981886983952621714) (lf 16107618358) (lf 981886983952621714) (lf 981886983952621714)) (lf 855784546461073558) (lf 68725987057749) (lf 3260687)) (node (node (lf 8265006124671624773776) (lf 138553766936676) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691372719) (lf 13134568226422339960868) (lf 3260743))))) (node (node (node (node (node (lf 1335429) (lf 3424585) (lf 1335429) (lf 1335429)) (node (lf 87650737709102135901454371) (lf 16913399932) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 864796144030826654) (lf 1062977070778040516)) (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (lf 89464347790445215167578120) (lf 8560262142083443753096) (lf 139104396091627)) (node (node (lf 117110136316053) (lf 123155772080156) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605737) (lf 12544200349672429731860) (lf 16712016089)) (node (node (lf 6241361941) (lf 123157785346106) (lf 6241361941) (lf 6241361941)) (lf 9076653868811560468630) (lf 123709890978005) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3539285) (lf 10000375941) (lf 10000375941)) (lf 55528894341157) (lf 1630403) (lf 9076843046387410583718)) (node (node (lf 5436219409) (lf 12080021511) (lf 5436219409) (lf 5436219409)) (lf 10994736881380318609451) (lf 5436448781) (lf 9298240007368016167084)) (node (node (lf 84022336846697872777953286) (lf 16107503656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030800529) (lf 1540282755513466950) (lf 16980599021)) (node (node (lf 990879889489035404) (lf 138551351017536) (lf 990879889489035404) (lf 990879889489035404)) (lf 102816351084699) (lf 9298167940976811344028) (lf 3211559))) (node (node (node (lf 22541666164741) (lf 3375461) (lf 22541666164741) (lf 22541666164741)) (lf 125906229502117) (lf 117111747289221) (lf 136904835915945)) (node (node (lf 14161191059) (lf 15436144742) (lf 14161191059) (lf 14161191059)) (lf 130303739125925) (lf 909391) (lf 16175194321)) (node (node (lf 84628054252200188107210772) (lf 16644407340) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12282388643) (lf 136904298930389) (lf 16712081601)) (node (node (lf 1318945) (lf 123158724870216) (lf 1318945) (lf 1318945)) (lf 8389091373) (lf 12986944728738600452128) (lf 3391797))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (lf 100617059377319) (lf 40136939708425) (lf 1925227)) (node (node (lf 46731190509573) (lf 116558433779736) (lf 46731190509573) (lf 46731190509573)) (lf 4228243495) (lf 8265082710607389065360) (lf 2056439)) (node (node (lf 972865490711117960) (lf 138550545711156) (lf 972865490711117960) (lf 972865490711117960)) (lf 34638441930775) (lf 14832853203) (lf 3482023)) (node (node (lf 123705863954585) (lf 16107864148) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211743) (lf 15772442787) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (lf 15235063971) (lf 4362592289) (lf 1062977070777794724)) (node (node (lf 1302663) (lf 3539325) (lf 1302663) (lf 1302663)) (lf 97318121824421) (lf 1794253) (lf 139104127639725)) (node (node (lf 117110136283269) (lf 16644276252) (lf 117110136283269) (lf 117110136283269)) (lf 106114751783085) (lf 119311307530437) (lf 1007723)) (node (node (lf 121506840682651) (lf 138550948364346) (lf 121506840682651) (lf 121506840682651)) (lf 35737953558569) (lf 139103053766813) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3473751) (lf 13221666949) (lf 13221666949)) (lf 99517145063587) (lf 46734412161093) (lf 57731273498697)) (node (node (lf 10805715081) (lf 12483354682) (lf 10805715081) (lf 10805715081)) (lf 129205167038635) (lf 14832771277) (lf 7449960551)) (node (node (lf 100615985488019) (lf 100067101294636) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 1777753) (lf 210014909087838)) (node (node (lf 6375612447) (lf 15033172035) (lf 6375612447) (lf 6375612447)) (lf 1126004372998078618) (lf 6510338139) (lf 3424553))) (node (node (node (lf 40133852274697) (lf 3506533) (lf 40133852274697) (lf 40133852274697)) (lf 8412526037914533249156) (lf 7822338331541218279556) (lf 132506789388457)) (node (node (lf 14161240211) (lf 2031751) (lf 14161240211) (lf 14161240211)) (lf 130304007577741) (lf 1958095) (lf 16175177905)) (node (node (lf 88520954929301) (lf 105565196386356) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 136903762026649) (lf 138555109933248)) (node (node (lf 53328528777241) (lf 16644636744) (lf 53328528777241) (lf 53328528777241)) (lf 8389140533) (lf 15101206689) (lf 3522869))) (node (node (node (lf 7379454313395251101828) (lf 3359091) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 127005875364007) (lf 99135164195684672269221896) (lf 16040960235)) (node (node (lf 83418980840616371454885892) (lf 138548666662936) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702695) (lf 6107603027) (lf 2056419)) (node (node (lf 102815008792731) (lf 13087719478) (lf 102815008792731) (lf 102815008792731)) (lf 11437233557518980268054) (lf 14698569883) (lf 3178761)) (node (node (lf 106113677893777) (lf 126458870415456) (lf 106113677893777) (lf 106113677893777)) (lf 4228341815) (lf 59930430971973) (lf 3506497)))) (node (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (lf 29139809902627) (lf 12953575601) (lf 13208364209916567371846)) (node (node (lf 927837191354318982) (lf 3441023) (lf 927837191354318982) (lf 927837191354318982)) (lf 128104447385737) (lf 1794243) (lf 139104396091597)) (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 121510599237781) (lf 16980599003)) (node (node (lf 88521223348365) (lf 12885549120) (lf 88521223348365) (lf 88521223348365)) (lf 35737953542169) (lf 123709890863261) (lf 3277083))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (lf 125906229436579) (lf 97926681079912863791333380) (lf 1621353597059760200)) (node (node (lf 14027071633) (lf 1597575) (lf 14027071633) (lf 14027071633)) (lf 1053937981860438178) (lf 13758931085) (lf 132507192090855)) (node (node (lf 1253401) (lf 13087637548) (lf 1253401) (lf 1253401)) (lf 3959873587) (lf 6510288969) (lf 1720442135247568958)) (node (node (lf 10805829783) (lf 1966147) (lf 10805829783) (lf 10805829783)) (lf 4362559541) (lf 6510338079) (lf 3195179))) (node (node (node (lf 79791760605864921497911300) (lf 3424615) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56627600613411) (lf 1630279) (lf 136905372803273)) (node (node (lf 29138736029715) (lf 92369177608216) (lf 29138736029715) (lf 29138736029715)) (lf 1062946280693907596) (lf 53331750363153) (lf 8892402629997261095088)) (node (node (lf 119307817394327) (lf 12080242740) (lf 119307817394327) (lf 119307817394327)) (lf 3557072917) (lf 136903761928345) (lf 3187075)) (node (node (lf 53328528744465) (lf 1966287) (lf 53328528744465) (lf 53328528744465)) (lf 3557138461) (lf 7181475939) (lf 3473719))) (node (node (node (lf 95117487743109) (lf 3506547) (lf 95117487743109) (lf 95117487743109)) (lf 8486322024707295297670) (lf 119310502125705) (lf 16040943787)) (node (node (lf 99516339626131) (lf 100066027552796) (lf 99516339626131) (lf 99516339626131)) (lf 12819226795) (lf 14295916691) (lf 1859763)) (node (node (lf 120407194820755) (lf 123157516910646) (lf 120407194820755) (lf 120407194820755)) (lf 105015642742935) (lf 68725987057755) (lf 3162383)) (node (node (lf 123705863905425) (lf 126459138850916) (lf 123705863905425) (lf 123705863905425)) (lf 106115691405495) (lf 13134568226422340206628) (lf 3195205)))) (node (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (lf 55528357437477) (lf 565315) (lf 131407143526599)) (node (node (lf 3288473609) (lf 10201653272) (lf 3288473609) (lf 3288473609)) (lf 1044928033423917192) (lf 1679437) (lf 139104127590573)) (node (node (lf 2080579607) (lf 116559507521576) (lf 2080579607) (lf 2080579607)) (lf 132504104607917) (lf 972894631594852500) (lf 1135045110511911098)) (node (node (lf 8117288054694580748428) (lf 125357211287616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 94905178124557991190806554) (lf 139103053717661) (lf 3359011))) (node (node (node (lf 1237127) (lf 3473761) (lf 1237127) (lf 1237127)) (lf 99517145063557) (lf 125908377215173) (lf 128108608659625)) (node (node (lf 1543675923) (lf 14228185172) (lf 1543675923) (lf 1543675923)) (lf 90673421184014633310388236) (lf 8707854109071898083468) (lf 1080995317645164718)) (node (node (lf 31338296188951) (lf 123156845821996) (lf 31338296188951) (lf 31338296188951)) (lf 12550840499) (lf 53332287332377) (lf 16980517089)) (node (node (lf 14966579355) (lf 16912449603) (lf 14966579355) (lf 14966579355)) (lf 3959857197) (lf 1843297) (lf 3244337))) (node (node (node (lf 110511187370117) (lf 3228009) (lf 110511187370117) (lf 110511187370117)) (lf 88859811084653856798556166) (lf 8486430125394151096454) (lf 9150666052579048063176)) (node (node (lf 46731190542357) (lf 102264782405656) (lf 46731190542357) (lf 46731190542357)) (lf 3288719399) (lf 132506252353737) (lf 811091)) (node (node (lf 7969714099905612644488) (lf 125356405981236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 99517749035156) (lf 1117015867454455960) (lf 3260675)) (node (node (lf 88521357631641) (lf 16913129596) (lf 88521357631641) (lf 88521357631641)) (lf 11658900732827557789724) (lf 15772459235) (lf 3195197))) (node (node (node (lf 918820095555379332) (lf 3187075) (lf 918820095555379332) (lf 918820095555379332)) (lf 26940786647049) (lf 7969930299079227113608) (lf 68726792429645)) (node (node (lf 99516339658901) (lf 13087506460) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 51132995624981) (lf 16712130743)) (node (node (lf 1286173) (lf 16644489270) (lf 1286173) (lf 1286173)) (lf 1107989974220161190) (lf 53332555767837) (lf 3293455)) (node (node (lf 8265006124671624741008) (lf 16108011622) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691372703) (lf 130307497681093) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d962e287651059159e0d0819d0ace12ec2d14ba5897601fa409c81309112e8e19f836097431c245cfc6570ea1290629f80e50afa05343e3ca410f8d2a262ea8631167a2a242fb4b9d865e0dba5cdc6eb0a352e662cf851c972f135c2394aad87060e0417d8aac8cef19dc36b4b9586fa0a441af4b938e362ce25c8c6f906c12e3e1af86f90a3d2e362ab865d00d2120a5c5c57d0a0d2e2636d8506970f047408c875c970b088c40fc32f06b117d621885f48f8f1f1c40f8b8386b22a9e37185068f632a9c3d84b8184c629ba5bfc12106d92df6329860a96f7116430d488b8836213618e830f012d1e56445884c8f1f21f43c7476b8ed61e523bcc77901112de6083835c96ef04341ae4b758a4210b42384b7380fa0b623b3c7670f612dc63518b4e96df09a41bf4b6d81820d723d7c87d0f5d2dae120835a96d3091c1b04b678c7218225abc0df16ad1e4e08b83e107011da6129879305161da43d94a21851a105451087ae902320442444b659482207a544c8490f5917d62ea85f490df1754276850915122074449886e96c7155c38445c18b82051a5b0c53f03b2051a5a6c0c916992d7e2fc86df0a112d6e29e8b5a96bb10c454b4b5b8862142a5abc1cf16ad2d66216850a96af014c0a64b558c7e18225a9c0e50a1105560aa829896a3098c1bf4b4f80fa0b6a5a6c1bb02f92d2e42187929693110c3054b4794421e3a5a2c2af05b107de598824303ed2d0e19e838283ef0a7c304860b096a009422741e783ce07da5a0c25d06d52cfe01b803906dd2cf6318825d05092cee12e8633051120a6449882896730d141fb83ae8fcb1df443387e4966f090c14f4b35888a146a599c5dd087e18f43054b318486112c3054b2f8d6e178c3104b2d825a025a595c6750df52ca618a8096964f1a142ef8606964b041428f4b2380be1104241480d8872146a3abc757101a1222590c5b30e692c7e440875885f31184324845c840319bc35e82ff05f20eb20fdc1fb0116080204fc09f013a105258ec4ed0a512c6e2ea861896331b743994b1792ca088c4fd4b158dce1c22589c2fd05e60a82410c87d104107f60db81fc96230fbc1b64b0f8f72025c581c16f08060eba3dcc2a916050afe3dc82be961b10fc3034b0b8dde1caa584c17113092c1e2f08608960b203c2444b0388020eb2580c54b0e112bfe1dc898e95fb27d41e9893e95f70cf41ae4af985560eca57bc34502de100c5604ab587f22ad257ac5b30e6506d60da8ad5875e0ecc0dc8ad491230c3404b476d8b661db4448873295e7099c200837c95e3196c5024aef8dea1472576c3cb076e24c2575c5b30e4a1ccc52c888295d30a8410482a295cf0fdc1c04ae58cba2b72571c267012d2b8651f850895bf0f3c4774add8dfe1c2256dc3cb079e252256cc31b047a0a8a56bc34d0696005256ac2f7012d2b4e118829e958b010c5624ad18bba181a567c23306c12b36119835a8f33221c3cc4acb8d221822564c31b05452b1e134829e8ffb219c3fe4a27944e17e2562c70915871bf423045cf8dd218220fec5cf03f92b061c08abf8dce0eba445c86d11152af621f860a84c308b4186826105392aee131834707052ae600a8ab7884a109c2414ab587f6025a555c26715560ff4559c6ed07092ac6131834706f92abe1788aad8372025a555c3fd06f92aa6189826705412a9e3b387ca8f371dac3cd4aa58626025a424c88710912a8e15182a104120942550c22f06b52a7e1928a04953b0d041ad4a9b89ea147254cc485090612b422a47658eca20f2540c6f50bc22a0428f4a9789da142254ac52f0e112986530881e95270d0c548c0f306b92a3e54783170636268a547c933064a25123dbc8810f6d2a3619f835a9517196c32e8a04935b26b400a4a8989da1b92543c4df09092a162ab855313e52a0e2ab854d13d12a0607a8014930b13dc068484b90fa212a457c985115e005253fc9670e7a259253eca59107129ee1a1835c94f328943d54a77820e1bb41ae4a75828e1f463e888930f1529ce04484890ef222044074a71893616a2537c37f070607040984a6d8dda0d7a535c42d0a3d29a637a850f0c15299e2ca851c94cb1fbc420c8431081298e2a78708910b2214530c8871075297e1a180fb06b9215e43e885694bb112c29047db8ed61f6a52dc57f03aa171252cc8931121295e1cd841494ab043c1b14a53867a0e02528c4f70df5293e2d985c4949b225c3eac87d0fa9292e2948a49912e291e43e882c948b13d437d47cf8ed61f3a521c7c71483221c3c64a3f904a1f320fbc1f7012d28f643786e48edf022402b877710fe1dba51dc10d06c11e0603c82da8ec702243b18780947301e404b4a378b06171251ac21104ed28c63258a3094671a54123860894631a543044a2f8f922222412c769104928b6276850685730b6c16b820b057128ae4438884945313e437d4a27908e214e4498852944b224c3e84a2381820e0a510c87d0fd91d7600080890eb222043bc475b80021d743ad4a1f90da21323f8c76b0fe12876443881e9437034c1b04a19800212243ad887b10211f263b287c8942f05cc1d94a15910e1f1a0f8c3a105ad078e0f881e3012d284e32182690541126624c80148b6b1b841b543e7824a16d41f38a118a521b8c1b645798af216bc2e24a0f887e146a506c38912c9282e1c4839111b5) (q (ReplayFast.packedGroup 6 0x1ce44754c0d981a263c607c739131530361dd8c0b9222302639c890c980f004c0088866980b0dac5ffc25917fd300e009801110ed300639e873b13392ff65fc8bfd134d2ffe12a8ab697fb1d1c5034bfb8fb220c42954bf98e7a2fde39c89a297eb14c44744bf38cf617da5f8c38f0722235a5d8cbb111e60ee447c4be38c7617745ebc60b0c1212d42274bb187760f444984b878376032409a4b5780f20b4a587c6f10a392c164d789d311821d72562c345055608b413182130dd20e0c1bf812d0802025c0318319053127061fb8abf08360c3c426812d13812afe18b841a93830d141be83810dce1c041d682ab04e526f61558beb002526e61a68be3002126d61a685690b3a05c4008871b075d26ce27080ba93631c742b849ad8742105c16b49ab8bbe1bea4d4c34d0696125a4c9c06509c602ea4b7c1730e3a2ce24a9c333066a1d6a49bc91b17ce0b5c25b8520923712e425a852091ff1c7445183ae91c705bc20183aa91970c3c18e88c4918f1bb455f4129869a13dc094817501a1231655a809702de0eaa452c56b0e3a229445fc34b076522f6378851e91771be429048b7865e0db245ac32f06d5229638e849711460d341d946258c4a1ba431448a382f2125a450c3e1112716cc5d647a3884a1482115c7550eb61e8c408867f0455221e16b82d30d121a540098009049d22064cc82af0012266415582af002221ca04ac08f0129132e2658ac4802b232c00a487d918621f243dc8d310f521e644f887890ef233c43b4875915a21d2439c8b310e521c6454887090ff22fc4d6486d918e21b2433c8a110cd2186462886090bf228c42f4859914a216241bc8bb106d0be626582f8893b22f424e44278086109a20ec8b508391f9e17f8b0e89cf132c27345b9808216e2230c4cb08c11176265845c88bf132c22f445b917a1f9a210c4c30842116a24ec8b70939004e009849c8013002424e40118022127200ac9b9002921f64d8801490f7270400a487991c6005243bc9bd002921d64b7801490e7264c00a487192a60052436c9b50029219e47f801490c326cc00a485f9236005242cc937002920de4d480148fcf26ac00a4497892e0052213c4270029107620e8014885310a400a448d891a0052212c425002910ae21580148ec31f9c3b047e38fce1f8a3e1c7e70f851dce3f38772811320dc04447ff906e1ffa000c8670001210e43d885e8f0b21ec3c247fb90f61fea3fbc88116091d6644087588fe722043fb47df91021f7a3bbc87f0eed1e9643f87a48f6b1fcc3da478390fa1e0a403c87d100d1dfe443877e8acb221c2b24831908620c2405c84310151dee436877a906b21b442c480990da2022336c8930cd9081e44982068dcb21d437247a190ee1b923cfc8790dc91e0e43986e48eff21c4372466d90c219b22b2c8350ac9081e3cf82068ef71e8410340a98f0602a2044c77f01111dde3bb80888ebf1dec04440018ebe00023b0c76100012c3e33786c30d79119629b846495af125c56b4ab7806e2e1a0fbc00903ed133e1a28b0e8913131c24442018a7a2d5a0dac4cf0401025604a81b4950310ac5404a99956e2a623b7c0350edd1e2629a8788958b109c5624ac1868a2b025a2c1df17ad2c8e32d8bb0963f15345914b118d1e2d1217cc42705f11ee61a287b895e70d1457941fd816e07f2567c341159d2b6619b8b109587193c56c4127806e049a12fc03904bd136626084d8886f107c21b46b5898e1ad202bc03500ad015601a805488b700ec22d4a538dfe294a51ac3411599139e2138ac2889f1094227406f807a01ba035c03d00d501b601e806c8993132427344e9899213a2272c4c909c904c601f8130826b00fc09a4133807e04ca2dcc2f5146909d6020827484e701041394271808209c213bc04104ed133626685b889f710a427d444d884a1132228c42508a1114e21284528d77133c35d46bd899e1af235fc4cf0d7d17a621585e88b7b13342de45bb899a16ea230c42708c11176213845c8d83133c360445f884e117a038c03d00e11e2627681210a510ec61d880888efb000458f878887eb1df41fa47598eb20002557c05b05310ab615682d48fbb224c3ee40b5816a2aba5f7c319012d28f64498a3c86230c84188809697db0aac1d64beb8e360eb2407c42d0a09122624486b5101e22044314be987420b4a5f3c4b909760b5a5f2c34517c71c6c15783ac97c3088c4fc4bdf885a1e7634a860e8a03140428244658b86119429341dd811207743bb887f0f391f9611e860e8efb1f9404443b190ce1df21d5c3b10de60eaa5eec67b0e492f6e1978b4095af15ac2b4819d00f62b5a2b4c5690ad60eba5ecc5b3130d2f0603c819c88ab2f0422a848697af03c409481608f632cf43d883588a031b7c28085f897ab133c265862895c70e041bf812d15c52f4e22b8bc497a3159c0684bcf805a04525e6c6ad0e612f2e25984af08f92f2607e8166978f0ffc1fe8096978b10b423e4bc38082010c3144bc1884a109c23e4aa586462a925dfc06301752ef6276852a97771a044fc45ab8c9a181a2d3c5ab091e169a59bc061166d2ee61218608976f08b415582d2976b0aac1094bb382e206825d8c32700ce0a825d7c377054116be27985af0a4d2eb63868732975701e40f481a68eab21fc3aa800097530b7c1b54ba780d20a82416c8291005) (ReplayFast.packedGroup 6 0x347611c8c3e9a370cf41bf4ae7868a2b9a631c3990446318c37086df15c32b841ac4c638446318a68cc57f1a2f073c29f8a4f0afe037c41d8d15943a33aa689c8350fad344645e84b3161d343e02380dd02992cb65e3837f070209bc5964d0d868e0d24212411b823e046c3ae4d0b86720cec3ac485d8c66217437086df168233ec293485d84ba0e3c30d885d10b61f6c4188b410dc6149a684c1071745341e21f860b0dea147a659c53f0eca1e22658c78f107929ee1e783d307aa253449888f91962091411988af196629ea682c33d06ba30fc1198cde98b720a452c852718b61cba681c3931851340619e814b029a045c069838319e2094c10a828298a71a046294139911a21044448821110620a429f813899ff1bf4313862119fb0bf41384cfb90621f6267cc5350afa1c944418889111a20a44108841027133de4798c1b10b13396485810919c933d647b810910e92a5e29a8a9699e703dc1b04ce78a7e15f4673872499e30cf41af4cef87260e6c4b54ced86860d0443b4ceb8a6a28b209cc57d09da16cc5c5852902721712614c3ef1851311619e8c3f06ba00b41198c4499370cf461f835d048a08cc64d4ce98a7e2e2a673c8891042142a672c90b01ee21b2671c5dd1465338618e8780835706ac0d985c499bf042407b887e99bb0ba4170828499b70b842444cd98dbe186a66bc8110bb21d6a66ac7010bca09b43114cb186b60d8c1a183411961334e123835a99a30ef41e1894e999f1ac43984ccd920e03dc084887c8983130426285c299970d0c43a4cb58bb232d25acc67b0e462d643064c5f98be108c5394bff86d62ffc1b64c6198c2052a664c5e10855331e2f0860c998b19342274cc380f600ca630cc61051533064ef80130012004443d41cb809a072c0a64cbf8d321a8c65ec9d700260024008801499471a646514cbb928a1a444a04cb98d461a3c6174cb787e60fc43bc4cb5843217da659c0f7196304244574caf84662d3c0094cad81ee042443c4cab85c21cc2654c5750b89329e01b80350295329625184a10a15328e34f89f89943136442085c8993f10a421586fa993b130426285c88953141c25485088e871d0c3a089f0993703dc00a4185830a141a211c423083e142264cc69f0e55325e3bb87790fea1d6427885070a1212a421b41af835a06bc3994c95898e13143974b0b961618321f1c3e31256324e4948c918e72249a647cad90fa22d82646c783112d322e0848c89848a0d8a625c1210b66312a643c5bf0ab530363898a3c87c70f8c6068981131e28245038c8712ce1d1c64089a6990f281c3a38c85876e269a641c5511801320619e83b9077630fc1ae8949122231fe122823318f531f61ae8209005a31ee07b887a98f30f845294c77842a30fa63ac5b30e5d305e0038112981b305c4c68c0d12ca28143a083b7134931ce27785750a0d16ae21d85aa981b3034638c9a518df1d045024c6d887618f43034c0d931a303461145ad8b5a1cca635cbcd0c450cae049808b065531a6022814c98cf1c54345872a98cb204c08f876298bb1ce44f34c1798ba305a631c5f910a2213c3e7882506b21b8c5a94c6184a6045c1c34c2d933230b2603c009180d317e01b80350291317639e873913160edc4d14c5b88ae1ab43104c5987d60fb43af4c578baa18c42fb475789b21d5c40a420181be15fc100878d143a2d6a62ac71307ca2bd2617c959185d314e10f85f698a30dfc1c181c1189f0304098497392e6004c004801110e9305e1f1873d0e72262c4be8c1713453076122835a982f258c19e8c3f06ba00b41dd8c17183a2432626c8410b89312e276853f16c214a4624c8290f15311e1048272988b03dc4394c4385f609ca620c5dd0c76182261fc33d06b52866310862705fa1af206dc0db01d6286261ec72f1492149a61dc4310bf130e63b08c378aea15ec4094c27842a0d6a600c6450e110f8e1f18c0111de309c4c747fb8ebe1fec21045c1824213b429f87c50f9a20a45a588250b8130d612e8c338baa186a2e0c7890b82141a5afc63508622d7a613cc27141130ae01481a6984f269c19b839307de1c4c3a48c2713e930061f18c0113061cf44c64c0187c630041f78c2a980700246014c2b91da26943a18c2b13e530c62d885b714e5307e02681d7029930061f18c1f07de3002617c013002200244384c29866e30a2616c013002200244394c0187260cdc6148c0098570cdc1c98c298e26309e5bf8c258faa225c57a4c1f8e7a23821f1c3e3131a0edc1f1898d183e308e1dc8946984300a443b4c1f87c628244b28c0d931a304c51a886906ba0d8c0d386f305a21caa434c10901ee21da1f1c3e310d2237e1db898e90d30edc60743e387c6263c4b388df073f0ee44a442e58e261cc41cf82e50cd6022443486b491bf237c1dd891091bf308446f80f7146a21ea46fc1a106ba03341a0887a87c7237c6068c0f07c6236c60f8c2180f604240d34c1f946a306c43c43e397e20f8a60ec963146a005460dc34301ee0d721f1c7390e760f8c19b8b7f0faa225c1f187130e6616cc4f84bd98776243246fcbf1183624c446f83e9060e1cec4c381d917b1306e39c8c1698331c4c57a4bd9882a1fa45128a5916fe2f6458c4c178772251250dc2151435305652c8730980b0fbc19b8393180a2b62606cc0d131a304e1dd890e9823))) (q (q (ReplayFast.packedGroup 6 0x374271ec70d15d538ee3a28749134538e652f8e3790e61d1c00a4e358a3a146c07d84249c671ce44c04e3185ee0ada717c873126638b61a183dd06ba03dc47d4e2b92ba0e344bb4e29807a01041504e27907220a458e4e25872e266a711ccb70ef238862db87329c3f30444774d4b9a96171270ecae904ed386e2b981c70b8938662d9882914b22c741b38af49417282c46e4e1793460e5c4b14e15933a1d1c4f84d158e1a16cc2be8af514fa22540a18d149c27266c708c74713cd383e4f089eb120a16cc2c18a7c9c1b15fc53e4c25872e269a1b9c12107de30941b94e0b92b20e5c4cc4e019c1638044b54e0b872e37fa704c871072e21ca703c97d071a258a702c6ed06b5380e70189a30a721d144ce4e038e921d1c29c89f086e70cdc1f7837297eb2fd429a853913c12fd65fa88e69c03253c1c688e09bff282c4a54dfd8cba01a41514dfb80ce0a8a6fcc1d907363782098c1bb026137de080854d0a4501260708049029937d613683829be701bc0b24def82c200840b24deb9bd624641cb88d69bd70e541cc88e09b3f320c48c8389122d320e1ca838b12d52fbe48f8531124116162c28cea97ab0d1c2134bc38a8218d46cf4b6d800a003c1274477853602c414f432984d2191c384852f16da2f545e18bef06fe0df437b8347068a00fc3138427181e115c22e84770aae3664641829f05422c4c098823b0d92022c194873d1b222354483890511ea24442d980e50afa35126c8c3c112c52fbe3238709178609a417f861f0c4e010c22e84770aae0a7c1508a6f0d9237aa30fc2690c8e187c6c88de70d920a825e1c2690c8e18a43118bc308ba1bdc2ab8a6e97ab2db4323870904d22f54002800b001e0d241c1837f038237bc314862308ee177414f82a104a20bc45f74def84d22db459587470e7237bc6f8894f07aa259a6f8c3db079a269a6f7c8f51bdb23ec1e7891096570d241bf82ff0706032c6c88b2b0d7937ae1a38345082e109c6c3823b01160ca26f4c5dd048608c421386269bcf00f4134864717aa18a431386ef0dee17941c1837f193e070417f805b012d2db65b68269067a0e0c01f86470e1229bc5b1815908ba2b1c313823f045e1bbc64f447788ee11725b6c33d04d22db41c14c07867e0eba481c903180d37966b185c2987b1bf4559c6470e110df6559837c8c2f116429b85b30c2e1b6436f8c3c9bc7276c345869d18051a5e4ed86970d0e300a6f0c0530a8605322d6c4eb0db616b42b84ddf8e321c746604ddd85ee0bec1094ddb846e2a72156c6890559370e6e1836e99af2e2439240d784460cd406b8358870b175c66b431386460c4c5e38097025a0e12596c701165937660b381b702c5338e31c8ce29baf168434b872a9ba307bc6e84dd5864a0a6a4c6cc0f1319374e18d8b4e9ba3078404b4dcf8342067425d80809b9b028404e85c899b3336429346199682097437086189b971b745bf4aa7944a2874553836c9b930d7c010806c9b8f0c0c1504dc58d5e29ca3aec25904aa1d726e1c27b029137063198d13824214ec22c8dc10a561b8c36f836f1a26186a6e0c833105e1f6c41a836f0dc2186a6dfc341068622ba6dec7f1106536ee0ec8db98a7e15f42e24db79a161de26dac6fd190536ce0ec8af502961dac44e4a7d8e6629f42e24db181b2038c3ac4daf9a160dba6d6c1010a4536ae32987089b5307ac08081609b4f1bac28f4da5943a14126d1c6fd0c761c22411c8351045368636c87249b3f10c46314d9d81a6059a6cdc3eb07da29ca6ccc65d1601365e0ec8a4e905b20b42384d9589da03945c54d938e1a33e26c8c5e30d7936360028d8d1b1e22ec5374d8f804200b414f4d8d804a00c414f4d8b8dee0dfa6c4c1cf146d18a632386289b0f0bfc2024d4b9a9620ea093c0bf024d119642084650a09221639288850b85303e4c58c0f131e1d1c53d89829b0b19043844d8387060bec2024d81820e091c5c74d7f8b7e1d426bec10d0a3935ee5d68a490a5935e62a887089aef0d1c380826d070d35d618d829a9ae71b2c3954d719a7214b26b7c44f0d3a12cc6b6c72b0dde182253aca75116d2f3652c8bcc9a9f1f643ea8831112e353a6b5c23906b535a653085c49acf0dfc1c183e1022e292c39a4d65988235366a686069ac729842824d5f8e1e357a6b0c4ed0a4d357e3888a729abb03fc1ae4d5b8bc61bea6acc1050a3e00940b14d578b1614726aac4411649354e090853916fe1b8c2944d518dbe17ea62bc22318ad353e29486db15e9036e2ba857b01b53536018844e90af18bc2ea885694cb299420a4d4b943a141a52bc1d914ad215e415882f1092202441a85f908e209ec30d46178c2e216c42b8831112e149c36d8c749a930dbc3e881489a8f15fc6a2c4ed0a0e149c6a1ca1d1055350641887cc98c703946314d3f86822e0269ec1cf028d217622c885c9a7712cc3074d399062216a41fc809107d34d611a824909312e3e1af8b8f06860d0469a4d378bba189a565c64f159534d622584249a670f3c1de894c94f70ef453d4d318cba1c22697c1c702cd320664083b712cd34b64c183c919a20f1c47d8c45126534ae26d84be96530bd45944d2984520d62570c01900362b82693cd2510f62fb61a58bec9a4b0d340b883ae9a472dfc67d87889653084415b4327864e2ca2690c32f07d20db268fc2391519) (ReplayFast.packedGroup 6 0x15c20a2c4590a86050c5c9870d0b6620ac4178829148e28ac40488351072225c63a86ad0d72398c0a285210ae6170c2688bdd0dad05162a1842d0c0a1b5c26885c9028a11ba35cc62f186505062ff825302621d1c73f855b1cd6227c22e8739184a1d14712854302862e4c37f8177065238ac22c85b30cb2090c73181410c5e17542b9861b027e35c22ffc1310e8e39fc2ad8e6b113e117439c8c250e8a38942a186ff02ee0ca471584590e1a17fc1a28d8c8bff16cc1c1837f022e0f842968a4915e90ca637f8659065209a431286270d921ae437b8a130c3e35e4011806d015602bc1dac171033905de37f87470ab6227c2f4813108ba39fc32c83b502ee38aa2f4c00f17010ed613486250d920a6a0bbc55b1cfe1d1c5ba8e090e7230940988e6b0e8a38942a18143172616cc44f88e50dfe196430881771cc618bc30b86ad14a213dc1a4852108a212d4256848f0dae17a4193812f02ea26120bbce7f0ab61d1c39c8c25026239ac3a28e250a86050c5c98b751c1213dc44f88e50dfe19641da8521088a05dc2ff86088ae323ec1cb88f482ef13dc1a486ef0bbe00442b88985070205dc4518d828ae3032409785bb0ae117fe0a18b93088a13dc1a486ff0d0a17fc00886fb0e3a36321dac3490cb21bfc39c8c250e8a38940a18b930e1215cc28a860b0c1e1e7437785df0cf61b3c3498e3d053600441f08b290ad60ed46c64b759cfe156c3a38739184a04c473587451c4a150c0a18b9311ca19645ba8e411cf136366688c0e96eb1d1c73f855b0cb204c444f845d0e72309473587451c4a150c0a18b93000a216c71585b30dfe398c0a08a518ae604fc205485b8dfe09a46f3829e88171c342d984590c5e1754296882b105e291c5158835112e1c9430d8af508161a041298d75126504fe38686ff022e04fc53e83e108160e041a28d2c8283227c6c6825304d238ac22c862f0baa186c42d880b1062149c29684eb02822dd22adc7450cb204c456e8dc90ab63a2c39c8a5114be21ea528c33d1d220d722f4c5e91d261c7c5288c9e9d27124424c845109ee14822f4c6f50bd2148424884509af309a46bc86249d2303ec0868e3707aa219a6e4c33d045e098c23b8dc8987718bc2ea8c3a9cff1ce44778e7f11b61d1c1e788e09d1f135c2e44e8d82e206925bdc62f0baa2dea73fc73911de1d1c73f88e09d1708fc0878cf086d30da430d4e73909217e2705c5b315ea1b6c2934dc99b920a7a700c38303820dfa44fce73113d239670588e49417380450588e09d0f3a1c4774e898e1a1cba743c38d13013a1648481091c091e8629588310f413a0e27d86fa9d0320c44274e7f94f60f4c68f88d8972313dc5c88e7d845e08fc2144e419662112c72085df1cf716742c680089cf339e44a783d511e939e61cb8e7787b623ea73ac51f0a3a12cc2284c25984a259a739c00b000600347044e71807e01041c14cf3868633ca737c9810722269a736c62f0baa10c4410884b16b6286e50d85f89cd726541cb89549a731b6436d861b1a7214aa734c29b00460a825c0c3471701016e18c805b1cbf08ec1514b51868e2d42720cb3102161bd42904e2592ba0e5c4ce4481885a04f650e8b528263397c09e81311c82380215bc06108861202098c13d1cbe0adc09886ff1b3238945c94e6784d20e0a712ca951c4a39964b38e498e72258a712c39717f92a5629f81428263197437f8a95056e1bfc3a38d991cbe391c0a189e6819303240984b939c4a256a15bcb930dfe0ada715c961072e26826bcc37f070607046c34b939cbe04f471587491c010ade72f813d1af239944ae41bb868a0fdc1c0837f04ce098c72483170646025c46281bb17260ada732c3971c2935e632e8d789cc7257c1cb899e9cbf23ac72f8e618e7223ba72fce5f0e8e238272fc13d079e236a72ec3eb0d661cc272dc0611cb3090c1514e57896213a2728c4ed1a9707542bf8d4a9c9f2a3453d4e0f920a27840e78e0e9c87306c68a887d15430d045504d1582123452719c3ef1831381643080f71211380e1f08a7c980f1c646034c7b91ee306c63d834110ea33d468ac23f06c531ee47b8c1b06b60d741178cf488231c4c62a83371919050e2d98142827b04f45fe8e3b1c2a16cc208874711c2380c0a18e131b323814117823f1c71050e2768e4f028604fc7218b8a882304f471d8e1517fa23ac7018411151a303c72b89e71a2a30fc1f7897c882338ec5fe8e150e1a08bc11f8241047200544fc89450d0233e452f8e12827b104470f84110cba0e4409e8add1c6625f209ec4110cba0e447288e5303b216cc297854b1c9631ec39c897d067a30fc1ae822f047e005407b890d0afe04f263dc39113020cf40ec85b3027a15fc4888c3f06ba08bc11f8c7a9ca727d4473c73913e1104632e87210822239c1c88e5112ee30fc11c8afc9ca31d142a88add12f9239e475874511d110462d988e71ca639442084e5383b2393a473c8e70722394c61f89751caf38146cc4e538472394c72ac3d31279394e11c865d0a962b741e9892e91cf239c6cc86ed06b6394611c83d311b110462d9870d0afa14c461f88dd07d2104453e4e4f8a7215f409ec5c5107220ec4148a1d163a04f46754e4d8d5a1892725cc5d13d539266e8841a9c8f1d1c39e8a069c8b27fc3a389a09c87350c58e4e418e8e381a71fc41b0602)) (q (ReplayFast.packedGroup 6 0x3b1c3a88419156a01e405d82d709621392763c2ab001a001c57c8747124a01f400985e7117e1c6c34481bd0cf20bfc2034d7b8dd61c140a2492585ae1a6c44348d7924224744958917124a235c2d98459024235ea5b9c233147523163508012828b0aac006800715f20d2c51c88c5002626f42f388bf0e360f840de86fb0dfe2dcc75f8ec71d820b5c10a82330d1e1a245db8ec705ae19ec688842d0dfa1bfc762814514ce034c3a48ec9122a2464765c3cf12553b267618ec90bfa21443e78963079e2e144b541459d8a0b5c33d81450ae6147406989271d861c344fc85fd108e214452c87cf1d962e1457a895c9d972bd44bb4ec992be0f3c4cf4ec7832a064428e4ebf85e23afa0a2c2d7110e19ec0a28ec5924e27e431889fe828b249c761870d0e4a220c4448a25109617f40a2895f12f22f6c4fb4ec392ce27f44c08a03071617f470cc32f1c322d02760c2ab069600346ee82d31d7f232c2034d118a36064c28f4b73887e3afa51cc2ab001a001c57c834b1a222dcc11a85e11bba3afc22280130d1a22fc16c81bd14713afe2f082350a3618342ce868d00252dce68882ab001a001c57c8e7516e6146c2ce81931d7b22fc0094b7385560d2c006800708a212d425984b716e60b5c10780b505e2232c0d183a5037a1bec37f84069a230aac006800715f22fb44de83ab0e3234442ce807d02de043428d84b505ae0c444268ebb93463ae675a8a069d6f27e431a89cc9d6b0f3c4b148c58872167428d426b841208441358b5711893ace220810b0a3d3ac62ab845c972f01445cb4eaf87de0daa756c33f06b929c62488a709d571c5c3954af982e61c744d48af89d5303942834e919d2225f2753c3f907553a961b1835b068233d2751c5b314f93a8622588ba9d3f08dc1b04e9d80f60b6a665c34119953a6e39982eb0e5d3a660eb804d02953a5e37b867899af28745158cd69d2b28745c14cc58c1a18242598cc4917f1c6c45f4e938b3a16344b94e918e8e25fa745c2a905a539fe38e8e7b82e60eba5f5c67317d539e60f78075034d39ae2c181d50b6614dc53e4e639c020dfc10982f708091c7e64f8499092e1c7a72dc6571601085e11082170eb538f63498685198138c6104887a9c5b306c5508d1510f538ae58c8b40976b0d2c2f2822d1769389628e8e7b1ce91f460a587d106e138663ed88509437209c4288a1b0a11385634d8689198138260b981a49bd30abc34486b70cf126c60b989b09a7f1bd43034c9780c605722adc6fd0ab521761c7885c958b003469f46ab801a2b120bcc00b02f11a9e35384910d55108e2118c969a031bfc6804dc38726370a5ffc39317fd35be2988e1896571c0459544539ade114a53ac38d14e91d7601c875c823700dc08d4ae181d62b82647c391191d30c62628c30856f090c15b43738e260dca6f3c3d31c5934fe0078d3e989709e41f14aad8722312a4dec34b1379216e7388aac83ef216c0fb40d78732035a6efc63f1bd117a600685e89ba71a6c6e94d958a7e36525c2c38b17092e061c98b8082f31c740bc48e5863223922fac62f0be9372632a8e5a828304dc0a04b678bba2d9a314c6fd0c5134b653d8d2c98db177463645ab8d2616aa640c3bd19010256045809499bf38ec70a45ff8bfe24a265fc10d19bd32b607f8cac99771a3c65f4ca3994632ea601c9db180504a607a81289b7f1c6c6ef42f9867e36fa021c04305f1139e02184e688c3010c230445f8086117a4d9c0791365370610882728f3f1f6c3cf48238baa13b422c85330862186c41185089b1b045c0e381609b0714cc22c84ed0baa18bc21885f9108e213c414880b104a14ac2388509022e011406981629af31ba45eb4d65953234f6081823f06bd34de42385f89a47153c00286ff0dd6041402e8d591bb204d2619c0af00dd29ae0698a6a984b0abc1d941fd80d2059c24281fd02c52f7609085391a792e4e5a38146970309746e04b758116018c09a8164966f1fb420a4aaf8baa18bc2fb4a6f80ee0014018802305820b1c1d780bb097e063c0bd48ff8b66348a0bcc179069a003c002849b11fe38c41d942b78caa110c15b8e570c1d29461a488768c0b09a4380860486470c8c6fd4a0b821621da4c2c0e508621422491c3f7068a0dfa472c23b155d227e734829b045a21da42dc655166d181631f8d368bff0e644b245719ce229ba2adc5dd0c422864248866f1ac91176021845c88ef11dc036829e88df0d14133840106fd102e2f2842a865303241c0428f92ca0e344bf417782ee252c1c9891482ef0e341cc8916828b248c4af838b12f1050609f81408287001c0108d8f005e0a8c30582ef0bba09da0a0c97d0722268a09fc7470e7239fc09f8a0b1cde2a840a281410686306c1ad814304720f541ee8932828b08fc68a814307920d6c19f8c0e828723dc1c888fa828321d41c88e36827f39fc3a287390e8e196409886ff0ab6227c7128c251cd611742a181430b662e4c38485e9028214640a28e09005a042c01082a30d9e183c73185710b0604fc42d840b1c5505160a18b930e1a16cc1a480f901820e041f08af5113621046c4857082831bfc3a3855b113e17a473f8739184a04c473587451c4a150c0a18b930b66117432c8177065238ac22c85ff04a6099c14781411c120d2427b81450a5a045c09f89850702160c0de840502e2) (ReplayFast.packedGroup 6 0xe9404b81a503d2044a23ac2ab001a001c57c8be7031e3af20dac2ab05a20b5c380826d0bca144c3908145001a001c57c81b517ce290c009871b0cde133c66a862b08ea11e44d94475890e00340038af905560b4477182d7036a2f9c009866f19aa0d2c2f2826d042608cc49286650e0224da0dac00d000e2be4155834b0bca09b41098233090e0b4449282d70e02238c0a2800f0346069c089874908020e9404b81b519aa18ac1c1815108ba11d405d47498e0209b41bf426b84d600340038af90556232c24382d105a608cc4928749140909ae289870d04d600340a28007001e0aac16888cb05a608cc57c85130e42290c0d381131382034c24389251dc60b5c33d897d13f2279c4b1892713e215f45c28a2f0e490a1e17482e1050d290e5f385a284d700340038af90556232c24382d105a608cc4928ee3028a0b5c33d826b0696144c0e381f303d637441fc8bed07561b9c38580c9070e290a447c0e50afa14fc392888f11121f3c4108b829487258c52188eb19f2279a521cbf513da24844f0897711d203941c58121170a290c0a34a798466377249bc93719a9222e15582d105ae003446585990466377428946c985560b4416b800d000e2be475f89bc8b7b320c4a7838f1295166610786410d92188a289c2d1055600340038af90b3216f428982d905ae0854104820f046608b418188cb06223b6c0b788e30dce1c2c38c83ab130228244b3892b134e0f8405a888b033a280c0698641170a188c5e687c48b3300340038af90b323b34503452b88ae14d42954a398dfe248a49bc62b0c8a1172448c4b9034514ae27681210a5516662cc8a0691170e541f485d08efb142451f8b8485e70bcc35e45998e321cac155800d05a20b5c465871905b20d2c1d682f1076606f41078145000e2be40078599080e1d4c37f8e828d57039447645d1967a29e45ed45bd9d9a3852289c00d000e2be415582d11dc627f44fc871919763b6c11982d8824f1df40934511879e25aa168c00d000e2be403e82d11379121e1328bb488ff0c4449341ed801a2edc18c8890828b0aac0f683ab02de2fb4006800715f226f4378814508fe24dc1888a0488ff0514006834b16e63b3c50482ab075605bc0c58965079e222c4d24261924e2f844b141ed86962dcc16881ed1dae0e9476d8145140907b6006800715f20aac168814506962dcc05a8261124a28120a2cd7b00da00341a58b731d9e0aac2a581450de20eb476d86f505a236642898209076606f424382d70a2211fc20c818f0316148c216800715f23b8c762867b042a0f843a881ed1c763b244938eb51d85144632287e70c4511fe036854b001a001c57c834b16e63b3c0a286f105560eb476d83b3037a0b44771848705ae11fc28885bd0ba20f842758ebb07ee281c38689f112c627e44ff897d1db217541978c8c8ba316542e84511816628e223fc06d0a9605141a582ab0de20eb41688511001a0ecc0de848705ae19ec28982091af61bd46cc800715f23b8c5b98edb1d9e11fc25880130cde1aac3158a3913663b7c62b4ddd9d6a268a62bc3e1124e281c4f8870d15ea227444a87cf109228ac3928573034e034c6ee896318ae27e26eec9f712c22e144bd4a399cae3ae471d46ab88ea188c23044878a9602d41788097016202e4288847f890e11fc32284608a2735ec036854b028a1bd41a582ab0de20eb416883b3037a00341698ddd016a025c05880b916021914230847f0a23144c28881a680db0aac1a5800d00da151c51c86f50de20eb41d982d1037a1aac1168bb70632377404b46ab801a001c57c82ab069601b42a38a390de20eb41688ee316e63b6c37a85951af63b843554ee3846a231416c4ee186960aac1d683b3037a00342de8ee1016a0bc42e880b9012d3b86155834b05ae0b4c1048ec68d57151c770406d9af60d2c5b982ab001a001c57c806d0202153c51c86f50de20eb41d982d1037a3b6c3558edd05ae0b4c46282090a9e3b1c770c6610e113b7e1fb87509dbb06f405a82f1012e02c40b346ab85a20aac0068bb70d563afa76dc34b05560eb41d981bd05a200340038af906220984492406d86962dcc155800d000e2be403689bd075601f40b78edb06222edc4924edb86962dcc767806d17da0aac1d586f1001a001c57c89bd02de3aec42689370316106a76cc893140d01b6036800d05a202d476b81bd06220aac4658ecf0ea101c603884149daf0aac006800715f2068c45f859d0025231634688c49dab27d4769c95d1da30f3c4ce4603865e2dfa038c1d915be236a036c2d11af60d2c5b982ab001a001c57c806d04c201c416b82d3124a180c104820f0cc23b44009859d096a3b4c258808d011602ec6e88ec71af60d2c3788521080e313c1c14ed3956a3b1c1d281a3037207fa763c1b51d8d3b463378ec788ba18aa168c2ab001a001c57c834b00fa01e40098ab50bce22fc38d81bd099e101c6ee82ff05a219e2130c2ab001a001c57c834b045a2edc5ab807d0026179c45f8ddd1da101b6155800d000e2be4763822d176e2d5c03e806d0026098445f8ed1837a025a763cecf06962dcc155800d000e2be476388e307ee100404b8079124a1d42763cec71d9f00340038af90e32167c3958ecd8d461a3c0094ec985560d2c006800f11c615c4200820916ae025a763c00700e20d2c5b982ab001a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c001886c9e17002c001800d11a60f3c4394f0993363c1e1e789ea915f0edc45749738b1e16844b94f0593060f0447d4f038b1e168460141bb837601044914f018d1618325eac6f704d2189c7348bd4920713f44818c469dff099c04b4efd8b1a004277dc1a1034a06dc05681fe97ab0d245ea4ef9842a0a2277bc4d90b85111622584451deb1274008801308493bce2d58c029d8b16747624ef184da15c2777c11702953bb6085852094a30d1c5284eeb8e420f346a78ddc9dd32744773c9fd178627aa772c03f00820df20d8c1b102953b8e2ee823d0c153b8608b8edf84a60f841be4edd841209c22a0c541130911fe2b9852288b7116c23f447588b611d20dac45b036907b622d81ec859b116c1664e2588b63892552c45b1549231622d88c4924b116c4924edb88b63b7276bc45b1db501b622d806c8a27116c289414588b60512189c45b062506ee22d81ba9c83116c7204dd188b63742596c45b16590c9e22d8326995f116c657400988b60022008c45b002126d622d89b49373116c4dc484d88b62132465c45b1195221e22d88868027116c00949c188b627025e3c45b178d02d622d80b495c7116c571431188b60c4242dc45b10b5079e22d81e695ab116c56a44cf88b6133a55ac45b1569025e22d809683c7116c0f14ed394060f3c4d04ec18d423b02288c51113013b3e03e82d317ce00b40d34ecd95b6269c1ec8932990b26346968c849d931a847614ec58216111c2914ec384923b06224860e9bdb37c46f64ebf8782263275ec45b17ca26e40048c9e9d7703941cb8b609d5f146c017851c9d3b162c2cd8c029d0702cc05c82a09caf178c38d8de89c9f19145804e3f8e2a1c5c6014a3f947e0d6270cc443084937761db83cb131a251c6eac7191931371e39c8645139936f624d858b188d1e5e65189490d2a281a0b5c79702d535ee38d8a031292281c2f18de89a9f27a4487859f1411320e13e814a8947171425185c898af1c643954c4793d624442ce858d1981240e2cf858b0b36240a5f0ca09128e281438c86990e552f363b587f107060dfc08b83e1029610540228dc697070d141c14af9940219644ff4acd867a2daa544c6470dfa298a53cc5b31a9d28be0f58abe93bf08fc2e849db88b2149a0c3c07b0349060e0c381830b89275e064837c937b07ac20d49b38b662c720c2c1830309266607f8afa92b313dc214493b89da16cc6a54937867e2dda2e8c10306c512563228c468927295c3f48a251052354a22dc9db13ae17444ed89d708b61ce44ef448b886213b42d9845910ae149a22dc3cf12b20f4c49d8493092a122c1ea8e4f1206306c22d48e3822e14b245fc33f1ab922461238ba29117076c3b147b1858a0eca3b6c25d06e11d2611d8e9c804f08ec01382da8d930cdc75746bf821a2bea22dc233048a116a35dcdbd0a4d19963c688490be9179e38c83ac8ba31d1c4cc459987162f6a258c389065e0fa41b544878c9e09046ea447f8b42163c00944799602117223ace0108de025a168c55108b906d616881ed059a06d423a869b12c60cae1a58acc85a30d2c56681ed059a2592109c1b1028d07b600682ab05a206d40f688e304260c4434d82d6842707b40da84910a261aec1098ddd046630fa135c1c70829084e1fb821283db06d42488145001a001c57c82ab05a23b8c00781ed11962edc16b82d317ce19ec34d84b1042a08cc35d821307c22ad40f780bb034e034c089806512fa249c76289f912c60e2c5c287c50f96289450f8bdb0bfa279421889ca84270aac168800d11960b4c1048e3e83db06d400682ab05a2084c195826b016a11e411681ed05b205bc448447985a20aac28981b504262464493869b05b208cc1e7891484d70aac5db826a8657084c0da800d05560b441d5816f03da11fc135c2d70d36249a109c51305560d2c006827908f209ac1958bed07561bbc0b78213062229e223cc1b50a260aac16882d705a61a6c53c432b84f206d4006800715f20aac1688ee3060602d4195848705b219ec25c869b034e27e44d189ff12fa03fc23c82611511121e00680b506060f840da8513000e2be415582d11dc6085411985bd090e3b6c38583a5034606742cb80d31da616644a7899f134225ac19787b08b330f3c4b0894b12be2cf43b687aa8657003405a830307c206d40a2800715f20aac1688ee3001e0cac16c8215046616f40898487033a05bc188432b84f21a6c1958ebe84eb2e044e6426b85de09d20dac00d000e2be415582d1002626f42f388bf0e3605bc13582d70cf20c4417881b50d7d121e4ff897d13f217444b141b584d60aac006800715f2004c45f816f036a1b22135c487001a001c57c80130d1219ec16882ab117e05bc0f689bd07c23b8c4fc89a3124e232c13583f705a63b144ff897d042a08cc2ea89630bee0e2c70c4487801a001c57c80130d12144c75a82d1055600340038af9002622fc0b789bd0bce08cc64d8ec088f30e541c78963193625f2166c513079e0b3223ac6fd05a20aac16c820911150b36166826b13450b361358487069e144c16882ab001a001c57c8edb124a1b9c38d80130d360b641048599079e26920dac2ab11c600340da8311069617941368213059a1c044458a04836b06d423a834b05561794136821304661c04471814505a200340038af9001e13ec37d87490802) (ReplayFast.packedGroup 6 0x155c26389c30c66185a4fbc4fd068a1c64581852f1402250c37f855703da1ee42d984ed1ce2272c13980970706045c0958153163a327c5d5882b0ae6163c2d08a1d09f6002428286fb0862177c4fb4fb7874a0edc4c683cb19a2155c7db8fb98e7226da7dbc4fd0e32156437f8f691f6b13b42d983451ce214bc0f687b9099e09cc04c837f0706359c1f0811702a61acc58e8bab105620a45238573143a20e444b85c30b8a141457a84a10392357a7d9ce9b0b8a170c0d78fb1814a07727d7cbad1f5b103c2e24fab8e561a443a9421184223e827d4c90b08b224027d3c037007614b27d2c6e71f253e8e200837d05ea0eb23abc4150946172418487569e1f00f47874bc1801605c45e0809684230e1c10883ac91f30eec47c894c9f430e1c1d682f504e52ed619e8e710e322bec0798103193d28b62bf80e9145923961348701079a0f2c47c88f3068a2e0c5da8e7108ea04ac47288669d1f16cc134870115ea1cbc1f086ad06fe1bdc02141d383a63a3a3ffc7ff0f513e7e2e284a31f3b15d43fb405580aa0a0a7cdc7fb1f3316cc6b047fb89861fea7cbc6a318ad356e01b803b177914362c5859b0a1a356c37d849d0012004c008842a9f2b31544c74f938e563e4634c875281b710c44248a1d0446036a7c7cadb12ce0f4c4964ecb9d962452576caed129a0ee449648af915e21c206dc5f90a022d7c2eb85d901b514062188849143a14045ad4f8b839217127c2cd3311be259a30fc4030e32025c02c80ab076a327a1d2c3a5067a1c04297861f13e626947c2890f03aa3e2c54185b30afe171441c8829163a045c5a1826d1f1b3e1c1ae4f8b874a187c7c4c33d1ef62de44f44f8781e6040c43b4f8593320e927bdc4fd0ab1187e29785570a9e26647bd87390c3e26744cd899511f6269c2d9857f0e1a119439983e115f6054c529461f8e72187c4838f8387aa27d230fc6410e023ac478c87390a9e187c4828f8187aa27aa30fc33d06ba155c07981030c3e20da7bfc9eb1cd71c347354f7b933227c42ab89cd0a9e279c19e861f06b937d62d98c1914922c7230fc701067a39c429780f30206054c5a18a5304da0f8464f88670e1615fc2d9846515e90e961d2861f119e26946fa854d1eab117450282690e02190c31386f7070638040ac8f1e9beb187c4f9852f1bea243c2d98f609beb187c467855900d23d5478f812d03be37d40ae4f558c3e2812179c6270c4a178c179461f84d21c0475886470c3d0e96380852f1eaa153c1d28f7b12ba253c4ad88f50b6607542bf85c5107220a452c8b1d18aa045c4a6834507020f844498e649ef70e947bd89a30e7237b27bdcf7b1efb0f344834f7b879e14bc2a78f771ef31ce47ba4f7793d63d7c4884f75879a24327b9c91f11e23d7e2d98f5e874b0e944ae899d1ee3239c7b7c3cf13e9389e1e7895c874b153c2ab87010a5e0e944a7895512b616cc732857d1a6611941a2889307c2103c1c085c5022e389a1d2c54f1d62155c380852f074a266c4ca85b309da2fdc4d3857d11be0d144d1864108ca224c74483e10d5a0e0431081170bba2c744cf882b08623692232c4ed112a226c50e883108c9156e31d855a874b0e947b5c3b7181d0e961e583cf0e020d14738854f1ed61c041a28f6d1ce2153c4a481b51ece159c43d807b034e06740b781730b4612bc1d2805901760c4450343a582de1c041a28e71099e025c1d2826f06fd3db60ab8f4a9ed73c6c7b4c73912893c6e38c83450e0206d42678f6901e23c6a7b4c07903d206d438c8bab033a163c2d0817109f6327c6ad80089ecf03c407e887a9ecb03c407e887e8acf0d14095817101a23d2c2b34f63879a243a7b0c96513d23d7e2768f3e9ebb167c7adc3450e321d4c581872b0b761a5c7acc4f513613d567aa89649eaf0edc4c64f55934a0f3c5048cd199a228127a9c8cf036a133c43b81e900f20ed27a8c34502562c226fac70101e203f45288df49e9f069c01985a108993d36380826f08020e1a6facdf510ed3d2e0f4885a859b0f341db82cd121d3d26117823f10ed3d1e1af823f1ce93d1656e86410ea13d0e2c6859d185d3cee550835d1e760d6a6adc7151ab53c662f28f1889b7136c3668eab9d56300a778c00f1de13d0607d810f193d3cfe0748d4a9e7b00bc305480f8ae6203a75ec49d1d792c962258b24862709a41894f3b805a21da79cc26906260a8279bc3db121d3cd625985a2859b0b344c64f3388963cc6124860c9e5f07d40f280969e5b059c28f80251ce93cae4a3869b0d12300a342c6930d0a300a21ec43d1805330e07e8cc29e53090c11888769e4f1a843468c029e4b07a404b4f2382ba3c8607e80f110ed3c7e1938a129c9b233c1c1837d1c9a29426d6c59f1b593c762c88c029e3703f464f462b919e0f2c1db89470c56263278cc26d0c4d2b4e1318ad29e2f090c03a80329e2b26ac2224f138a6214dc4e24f1181fa01640b34f0580ca3c12787c065012d3c160f481669c9b01746f78163016a00b414c445f8c8e197422f461f8c4e189437b838306fe04ac17f861e9bbb094c22b8e4c99a31c84467834f079a0f2c1db890f128e263428986990e32133c19080790f020b5c1578f031bba2eac07e824e8c572eac26740438c56010c3114a0b81f2282a46fc34f11be33441e7898291bf237c4d348f99e0a0f341db88f89e1b)) (q (ReplayFast.packedGroup 6 0x26844ca899b0b661ae422c8bab11f522be2a7852f115e25844f284ed0b663cfc48580fd01e221b2457c54f0aae14bc69c86b98b66034c7b280fd01e220dc22c80151a8a1ce42be8f668c370ac42a7855700760e9429788af022e00fc095812d02b2186c4d089951346266c2d984590cb20c9c58e8ae905420a8c417887304a6090c41a86b9133d186e158854f074a14bc30d8f7b1e453c5e32c89e71dff16cc4f1c4ed1e7e243230dc2b1074a186c4b08ed3101f1ce44ff461b915e0564096812b007e045c158854f0aae00ec29785b30c36271422c89e70a5a1964193882f15d20a84151883510fe094c1218b7b13c5186e2d9815902ae04b4095803f022e155c37f852f163a20ac4178829148e287441a8839112e31544c6834508de025c77f8b5106fe094c30d88571e2e13b45bd8f4b101e005242bc5b310ad3c5e4e6873913a1203e4fc80751e2e203c0d34f4b864e0a8c39c887b048627f230dc62d0ca619644fc85d50c3611644e64eff825a00fc37f852f022e16cc58e8a47112e31544c6846f012e05641bb870705420c9c18c8d4792c630861e58944915f0ac42a785570dfe00ec1d2852f157622bc4a789a1132a268c4cd85b308b219647cc8a47112e2eac47d81df00ba21cc1a4838107c22eb45fe4bab81d2351a0efc15d06f23d2c0ef8fbf1dfd22be158854f0dfe00ec1d2852f115e0d241c083e118423e244b089e51756242a7c4cc211ef7153c2ab852f1a7334e47afc95512b623d42d98fcc9a7334e46f64c218dfe0d241c0838304ce002c1bc80970806303c7c28af3876e3922457c03b05621bfc55d854f0a5e22bc610805d15e53c8e4b089e51ebe242a610c87110fe3d7c4334af3915e0ac45798c0f07760edc47a4af38076057445782b10dfe2aec1a28e710702216c05a80ad15e52eae2d98fb495e72bcc43883cd10cd2bce2a7855715e600cc1518653089a12cc25a82db18ae3e3a579c23b1f1e1ce469c8962915f00ec15886ff15762bcc4574aed98aa116444d88311f3122be4578aed000601745d5830d0476099c14c4af386f20d145798c21080639c404b42b1856227ca76fc32705453726079810310f90ade2218f17056e0c9c6e44e5181fa3942367c3790d9d30ae52c8c2a9ca303c443e42b185622692705c22f047e21fa158c2b1007614bc7c4854d0b6626647054e2987aa2822705cafb1542034c079810310ce394443f4ab194b220a45d68ab113a10ac615889a4985720a442985270db61b7c3998edf0c352eae02e80fd06f20574367c1df012d0ac61d2852f056225945008a83139e11642d986cf022e14b4523889718aa26341e6890f17561d3a367c74f13d23edc01d86cf1ead30861bc8af71dfd1b3e08083790d9d2ac622c8e0a8f4710a43d146cf8b3e2bcc38c8af70e561d4c04b86cf0d9638a21bcc06303d20572158c2b105db324c4b242b189fa00ec2978f7b00d20de408b803f025604b40a981570b663d8458e890f148e225c62a898d068a1c64558809704ce10041d682b105da0acc43b82991e0630aa558ca05132701a432d832713262ba461082a286f300ec7bd806909fa0e942978f2312ca28042d984ed1ec2243c1bc815d01e203f443b8f571562098c4678af30806025c7e3cb2314090de6467806903d2077c77f809706f202d457982a1131a1954389833118aa27ec7e2c8950baa1dfa791c03b1ef601a427e852f12ca16cc7b0890f1e460d147ab4f2387063db41318f229dff3b9477f837c9f7f0d141ba840505e20a8272ec7311cba1abc6184fb58afe075453e86db1e7d00ee1d2852f026e00ec4cb88b1133a26844d285570a9e26544cd85b3030b13b422c8527105620a45238a1d1072225c5fe870d0afa17140c28fb2807700ec7da8fbf0dfe30fc57d80f30206054c7e2887c9f7f27cc7dac03b074a3efc37f8fc71f6a3f2a7e6c45903aa15fc3b28f989f971bfc19e8c8106ba0d6c4c681531f8a310a7dac5570dfe14bc4cc8fb5131a1c4c1f285b318aa226c4188f991f5238360ea8e0c9f7f00ec7df89e91f93041c57d4fc7867a0d741ad80f30206041c0a9887f1f8b08245a14fc386ba03cc081810710fe241451a83d112793f0650483d51332243a7dfc03b067a14bc4cc890f1f7b16cc276835d1f77034c6a54fb5867a0d741ad8153168608245da403b874a14bc09b803b129e26944cb88b1133a26842ab854f132a266c2d984ed134611642938829148e20e444b873917fa1c342be8df11f6500ee01d895d1ede3ebe47389f280770e94297803b12ca25842ab854f12aa256c2d984ed08b2258c2938829148e20e444b873912ce215e2be8fae8acf10c442b403b874a00ec2b34ec98d2a0c4416d4c43868a2e0c62183808acf159c649854f1e11159e7658c930aae3b4c6428567079e27422b3c6330c2e131c29784591f3220ac37f83451ce213f41e78ded1f1e26fc4688a0703da3ed406d8f671b7e27f42b3848d0c963b22649c3cf141100ee01d8395192500ee649803b1a713ede1e68d5b921e153c4824d39879a30244874bab9eba15624fbc6dd15e9270e1a283ad06fe0bd617a8dc091731d642db877880770e9429783b7079626346688bab0aae270c4fb8037007600d401c8d5b117220cc52386330f6a225c69c828b081a2bd25d5c54f18b9270e1db898d07960e944fb8cd11f6e) (ReplayFast.packedGroup 6 0xada047c03f0082023c0488ee517061012245c12b01e2058a158c9fb007601642458a0505621b2c080859f1c8214745878aef0df213dc5658e710462327a365ca011e2613ee4e789e915da2632245c0590c9e2812158c64f068a11bc38c8e711606025c193806303d22ba41518165048604ac64f405980b2267415889f509160f544cc89068917016476a82b180b2239c1584059856200ec02c833d15ba122c7a287510c96195c5bc84fa8acf045c1298b4289f713ec4cd89a1133e265461f82151b0513ee789833d133216cc27d83d513d6280c4fe89d10afe1804736883c89f723c4482890b121224047d4856709f5122e15880590e423f245fe82b100b21ce44cc87210916303c38983e50b662bd444d8841121a392c300c53114b513ee4828fa91f31122e19e86ff176a1c640078c3f041e13ea02cc2b10076122c4a786010d961d44766805919091b4e41488e3185501664a788b31bda1bfc72d8a630c9604047a88a610dfe133c76b81e900b2059a365c48b0c02253c48c82b10dfe00ec4cd86cb1b46267c3698c0113291b4e11189a70afa1c344588997026e18d429e85011be220ec44a85b31f651b2e2458601134e266c2be870d129e22c44cb82b10dfe04dc2d985311a5a37b47668df103da310c08b8b1d1052291c41c88971f6518062458bf90561122e15886ff0076122c53186010ea2192c72d86d30da21b2c513896707a624b41ea88f51f0a22a437f81011ea201b45308871099e016403d8856944f3e145138dec96872dec29b84591ae12986378871b1c4901661a284cf00b2327a513c1011ea21bfc1a28e711f1e0f3c036887b1d8a01ec6df82db099e008c42bc1e901751806158873912c60ac47b582b1091600ec30087391eea1bfc1a28e710e32298c3228da30e7204042cf8dad160614745778c57168613d425a8ec708a20ddc5f580088c031ce44b18f6b0dfe180439c8f75068a39c438c810116063c144e18401012d180639c87210dfe298c33085eb0c02303c1dc83bb0f2e243430fc101144d180638c83cd121a167c6d686010e55122e30f8ecb00760ac424586ff10ae36144f3485780760ac4245861f0dfe30046d18f131e36257c4aa8967086215f42d984ed08ca141453088569e373c4c6d189e3079e234c4ee89bf11a20edc4e88f77181e16cc276863501b60d1441583cb0a52252408b85131e9a2bdc7b3809703d20582654cd850ea1122e30f8ecb00760ac437f848b0e112e7e271848489170ac430f8b9f0915278e1e789fc891700ec158861f0ea23c4c32589e312c2256c4af848b12a9278e3258f091da60f3c4fe89d10446360a30fc03b0562187c39c8ca90e72258c37f87090c8a1ce43908f1b1c9616cc78989e29e371bfc1a28e710e723c6c6104d47872a258a30fc7391952187c4b187390e42392c2988efe9953303c609c3b712c5187e39c89630dfe1ce430f80fd01e20f2c60989448c3f1bfc39c861f1a8d304e1a28719036a39c464f461f868a1c640da8b030f7239c44e1809703d2187c0b342b1856227ca2b7c23310f90ac615889a4859b04047c88a2685630ac450082cd067a2de42d9833d0e0227a44cc890f03aa15fc29884ed0b8a20e44148a590a52315408b898d070215bc1f08893141115be19e8701176a1c641ad800f0bca13ee10586fb07660e962b784fa859b0b341d28f228c570f344b243a592ca3d5c7ae874e859b25946498965056228041d2890f0c5603f4078887707960b344a3462b92ca3d5c4b2803b0e3218ac7a982108c571c641a288cf0c560f2c781894717ca0abc347807b07663b6c0f842b193e60ac44d24579894615e453942b1856232a44c68f3f0202304a79fcafb1b922632654c2b11952041c0808f239ec62592654c345195228241ae8cd09ca317543188c529c1b10fc326847c99a30f3c4b24ca9868a0d74668896485630ac465489e9131a16cc2988c551136210452d890f01fe37261db8964856332a4069861113d216cc29884ed056226646a5890e856327a429885b312ca3d84158890e995332a46498fc112c934e61ea890e9953334457d8964874b27a42d983a496870d140b181611f4602bc04b4a278b3e2c3c39548af87a21cac7c8892c8dcb029c2e443a58a623d82158c0fd01e221dc0f682118796251a0efc345042106162d88ca882db1a6416d4153845a0a641868319012d00ee01d83a505621bfc2ab854f02a627bc4e389e1030a2aec0b68b4304a6077c6e48cf083bf085412089ed0baa18bc2188a2716f505b601d82b10dfe054c1d289ef133a061455d895d02da39447be416d8562054c01d83a513de26740c2816d1ef906162ab89c708b2153c4f088c30a5e045c095812d02b22ef441788350c36061419389f0830b2ba415082a310fa094c1218b7b13d905b6158854f02a627842768557138e230c1d289ef0dfe00ec1bc81df000a0d247b68383070205741298267052a0a4404b840302da261c068871306621bd45eb89ed0baa06145bd41df80760ac437f8abb02a621f402e81df0c3719644f84185906a1b920a9c2b10a9e155c01d83a50a5e04dc30d85b302a6265c45889a1132a06144cd41538b660cf41ae86ff067a39c42a7852f01e603fc081815314a62aec1f0887f193e219c3858e0c8c370ac42a785570dfe00ec1d2852f0c36054c55d88af129e))) (q (q (ReplayFast.packedGroup 6 0x16cc2be84651125214631a80db0fa6225445a88510e691b962ee8cff0c4e001c1048be28147028c37248e3931a0cdc47148e5836a21dc3d8836091c713b42d98c550822227444a889b0bae28744188f9908421f6c47187f90af63e723d8c17101a2067437887b08ffb09141b045e592fe23344dd8611069e251c1b087fd049a179410582ff08b70ee44c642ff928e0f4c504871907660eb40b9816f080e023417f88e508b619e434b8a0491cb069c39584bd0101238e27688b9086a14123fec4ed0b6605fc00b8029034e15cc3fe88b906720cec58c8001112a1e1c50e80ed0a0d22e61b5836d04aa048c3ac80010ff21e1c21080ed1a891ff627687d30fb229e450e88310246141c7cc80ed08421ff43c3485b86d60db4091875c90a31ab4129862485bb01ec7a7427185ba09c2402c4350bf11ca603d81a7033a00cc2b58f348d7305c4692861b8de20342284c7e909f7289452c8e2a891721dc4a383d3077228244c681710e3206740d083af076612ec17b80810116101a23ac3e907ca25a2028c63313b226ec46689e913f625fc21885d50bf2211c4288a2510a629643da8b410c322cec19c833b16321acc0258051117111061f4897e8817092c11b887683670c0c183894716d21a5412382db00f633b2093ce750062147a048c2a91b8101662218249198500ee01d80590122049c0d986ff1a6236ac61e8add0cb2268c3a889f90e4226647298659121a2be472585b3067a15fc300883d1cda2732093c33d007a049c01f41b3934a024419e80590076102c0d9803d80d2017401e810706be08bc12089591ce906ce02c8091067a2a440d989f28817024419e80590076049c205803f820e058c1af8d3d007e08bc73e84250a3d102e01d8059012227cc09381b382a616cc19e8f4913d22664487835f09da3eea0a9c53113d1049e079812b02c5024602c803b06ca024437f8dab187a054c4d089911162253c4cf840b133606cc0228069024e2652205c6ff14c619644d141b38dfe34c461e899b0dfe36ac4cf89a1134626546c18215044e0a54499412788b218bc09b84ed0a6610c46c18471043608a44018805105228745de85270a1206cc05f812682a700ec02c8091187a054c37f861b0e110a5632c8ac882a7024402c815312c2102c4ad829500ba018c03489550a7a122c7af440b8dfe298c32c8962852b054c02c80910dfe023c01d8d3112b614c437f8dab12be25844aa89631ebe360c32c8441042a04b476f415380b2024437f808f007636ac23a805d00c601a40a98a630cb20a5414b840b025604b40a880971cea11bc37a86f91cc610a2205cabb07060d2400a41538076024402c847500d2054c37f8f13081511d60a9805901221bfc01d847509f6298c6cc86590a6e273227dc6ff1b56118427d8f1288eb054c02c80910dfe11d453186591ee9041607a8105002913ee32e8b8d03fa00bc54c447580b2024437f803b02a6102e78b870882a7024402c803b02a60174031806908163c4c245440b80d2018c02e86ff011e36ac5318101081639d414a829702561bd437c842908ea398a245c03b00b2024437f808f0916045c09684fb012d122e37f8abb0916058442d834915ba196400a448b81e21ae443641538076016404886ff011e36ac0a9848b14c6366408086591bb2059c4fc875103d2215c04b84eb08de303c29b8713066231547e289ca89171bfc6988f1282a700ec02c80910dfe023c0a98a630202102c32c8dd902ce045c3a881e910ae025c275846f181e16cc5258c5482a700ec02c80910dfe34c401d805901221bfc0478441025a045c2458729012e07a40b380fd02a621b413186cb13fd054e35c826302a61b2c61047298dfe13ee2378c0f07ca16cc62a8df51136279441884fa8d9719644c944fb963a1b2a220c48b08c21bfc0b18abb01fa21b42128b8d0d7102464f989a501220bb2205c10102c605841bc805d10b61be4686851e812326942058059012223944b2440b807601640488701011e09a4390817f1c9a045c095812d081627a46a7810110ae3d7457786f90086361c1bf440b8b6609a438084ed0a6214a4523889718aa26341a284751ace018c0f486ad02ce010c07e840a81230244791437b887e1954241409181221bac02c803b10ae1ca44718965140227a42ea84ed09f6233c03486e70dda2c0c220837b0ea6196c4c9c3270541238e01d89651e2628044e789e90b6618bc22c84311b0613b43698227103a251c28285731f491ca6230805900761ca4034848b119e27ec32a848315a63862394c03b01221bac42b86e70dd201644fd8a051f561ca43278dd71772113c303485782022e62365c52d08b22712220c6e70dda2c0c0b28fa31e4902464b280911ec5101632d8b9e856f041443b409180b20adc03480910bd6023c01d84050202167c6d682cd1e0a059c28e84410df22b8c05a8af1154510164b28069091628044f485d509da101427dc98d0e260cc46468c54880b0d1423787191606281404b81e913250ade4b28f6300b2024401d8965011e0adc01d8dad085a0b3450089cf128e175429b862f08b216cc11386d31a6d0ade4b28f131402273c4f484fb1b060d142378719140a08541138b03064e251c04b86990f0102460488f22856302dc42d409180b2023c01d82b113f601a4245865515a62ae407e84611bb2) (ReplayFast.packedGroup 6 0x63c45cc72b09171a5c3a940818b6626ec4ec8a4b07d2020444e889b0fe21f6c418884107ce2844091848b06c20cb43798ced06d63eac00b85730eba076c2e24787913a1f6c5a0853108ca22e2245ca4b0f0e08dc123824b128e0c1c20a81c7091502062d98c5515ea1cd44c6870b0d5a0cfc4488fab06c2168478182370496177c345867910ee0acc0b88d25080e03b404580810339289e567824510ed201654c803109051b1621886350a7a28041f488cd13b21ccc58c87350db21b6c389870f06d6263412c833f0a02286c4a387f1060e105435a888b10d511ae1128804850f102c1b042119252279401d896504220edc1e7898d141214041434469865e0fa46908117024a058442d81c706121052143c9e90a6216cc50683e9140221745134211842225920e9c3e917b61f4c3ec8a250faa287442087e9112e07462d980e6830f03f40c3405980be01620d5c0a10b95039e39987350db61c3c38886b30eae0724362405181ce153c4f980e70a9e2694073854f125200ec02880e709fa15342a78d5b12fe0fa40d589cf1cd628220d5c03b01ce153c2a6805109fa356c4bf89cf0a5e18ac1f485b310ba2804502872107760f444c689470e322f8419f850d1d3a1ba46f440e780a2039c4ce89070356239c7c141ab81ce27ca074c30903a21052073c0510a5e00ec073896b1232266c47d89a50aae3ac44ca85b301d2253c5c285b30afe22c44c8899708ca2de460c8af50e6a20744138821130620a43da883d067e3e6458e85c303a60d6c0d584d308d211ac10a82871abd2e161f083ef13062dee19f8b7b134e0f741ad835d12660914079823310e52dee19f871906ba0d6c1d680f30206082c43940e9932a266c48c896b145a03a45d5882708b21f3c4d08b850dca267a5bcc4ed0b6615fc2328c19130628b4283842f129d039e028852f0076039c48b891f11e20fa42bf81d512523dcc48a85b3167f13b453e87131a96303c217c0d31d59039e028852f0076039c2ab8b3f16862bbc1f4838f085d2bbe1ea8980885f2bbc2178f7f138910be0ea857f07aa26fc4e885b309da180442e8a7d1072211441d870f0e2229643f88a1d0e6a10542178504968714bc47b8d5b122224041f48958967f14bc6048c5d15e30eec60783cd1c920cfc7de4aef83aa25b44ba89710afe16cc27685c514fa20e4422883b0e1e1c444148a590fe228747cc8735082a141422c842f885e336a445c1c91115039e01d8a4b00a214bc4f283e913b226ec4f4890f0afe07542d984ed0c0229f441c88450dba289441487f11a960f9c20a80e70612216a4f2c03b12fd0146028854f13ca269255cc607095a13224f2c0510a9e27943a74937926e26324f2c0510202153c4f2859f16ee0d8c4b486f3068222ec0188f9304992796028854f0b3e25944f28aa387963e4c4a349699f56319c3788717088a148248ec7191f251876015845080a301444ce891d1ee218744ae491d80a227ca30ec0ff06c6306c1ae833f0682261c43e83b9048a24fa028c17f0a5e00ec09b80510aae187448e8997116225ac4cd89950b662fe44d3870d0afa35bc23288391f65247601d861d00a2155c297891d0b7a0e3c07f835d15460d8a30ec0510aae14bc01d861d1232247648b891f07d224744ac8c91125518760288eb10aae05fc297803b026e25a44cb8991116225ac4cd899509da16cc55c89a70e1a15f44ac84651f66187441d89a1143a1b942828431133d2ae6028803b17f225a675885570a5e2bbc55c896901fe2bc44f583d3127a306c1ae83630682091443f4af195e2274457ccead14f52bc61f485b312b2217450186e513fa0fa44ac89dd11a226fc27685b318360d7419f8341181e3e5443d8df50822119400b81230bb2278e2eb8c3892d32144784895a90a30fa4428895512b2259a428c5b307d20cbc1e78b17137e27744e8896914061b944f188510c82281a372c6fd0c761b9255ccaef07d23ac42ab8ab901fe306c1ae83630dee0cb4376833f0682303c62a889d0fb60ee45a08af10e72091400a4af192861c1c4e54ab998ba1c84732852f15722be429783e9065e2c5c39c89d5136e2bc258bc03714f22cfa578c3e90b6614bc42e873913fe27e4383885095732ae45788af98e722732578c3e90b6621744074aef95222bb64c083cf15a7252c564c8bf14f52ae639c855a95470cfc6658c0f048a0ee44974a918e7225f2028c03b00a229864948a4b934a0e3c4bf4051925201444d244418b8a3ec42e140518076110402880ff06c60d743c3c33f19da26341228c2280a326940288965079e0edc1e58a09131a251c280c7191f263c0c2f18de90ea506e6387848881db06e42034001886228742808b5b0a0a086411284f100021e1c07640518a5e00ec0288463144f27a42d9897f09da27644dd88cd12ca28045ed84fb0faa29e43f4881d1072225c0928af50e6a1c3c38886b30eae1b160ed87631abe30dc2e184a10a090bb65008633139d014601d80510d8a0bb2028cb17140201444e746c58bd625941e5894713ca328c7d58a050b423c0c36285df0c12181c124844e93cb1c647ab46c58d223eac3628f030bbe19e41578f569397189c310820919f9264e125887c8c3b0fc41f985b304ba11643198f99105e20a4404883510722e5c30e81dd196e1abc7cf496988b22f6c67d8f9892b3)) (q (ReplayFast.packedGroup 6 0x3924284c1071d59115e025800100a200ec7b584571ef105ee1d6817b0765115e39c8c2106db36b438c859f0e5612d442b84f506da1a3c24e436d90ae187c0a280ed09ea10a4351868f001107563288b0c8097012c0ea8a0912ca2b2469c41d5925227941f4804b0002014401d8a4b12ca16cc35d890f03aa0eec4c684570a121aec48781d5020e16cc46689bb13b200ec52583e90e32115c3f487ef144a21043348a590ae63a7457a87351632171c333871106da0dac092825909a919a6334851c89ab1ad4244886b09aa1d8a22bc719121e292c1e88415128e0c0c7c984570d8b1a6450246bb90ae167c378866989ea22e230cc59f12d117f64a483bd1261115e74e8715020e342419f82af144e09141d682d702522e94166c08d080d012e649805100020f341e5890f059a251a000c04b007625ac22b83ef13060f8430c804b1346266c2fe89a70afa1c3401d896b08ae0fc41f988b1132e000409b832f07b616cc29884ed088220e44148a59147a3e6474485d30c26268437e864118b518664a788bf16f623ea22bc04b1336000402885fd134e15f44d185b30a6213b44498959112a226c4ca8a1d1062210432b84568bfb0004390804b17f906f653c88b68097000401d804b122e06f41e689150b66247c1f48bef0bdf15fc0ea8b3e837b012c47881bd09f724ac1e78ac9122906f60258c910001015653e85c50db6358a025c00100a201540de85ef1f020f5420985b307d20e3c27d804a8bdf31742988af0809720e402541bd80aa17bc000417b837a05ea2f7c03b15222bba12ac20b10e9074e0818c8880ab015400081d311ea302448883d311e629ec19f835d06b603cc081823310cd074e1e78c0a80ab074c02a89eb079e2b244ad40558b6601520e4c5eb0bba1e5c3048607049208d4212405583a607241f4800100a200ec02a8255082615f45d68895113628744188841077a303c45f896112c6190429884ed0cd2115e2e185051f3213445e9441394061bf42f74255871e0fa4308825d09f61184091881d1072303c45f896712c615f429884ed0cd2170c282865709a22f12091c7130d922934399405580020e3c1f4803b026e0d3c1e583cf137e23444ee8949140e0edc607853109da17f45018d7b0c3219044fe82230cd2118c36281230fae1f6451287d50ece20c442087e9112e3e64399873508ae108438787110d5a20043ab86250ee6076c209825300a9048e197838f07d2348445a8123024a095435d46c581d610d43be46bb871e216c3ac830903b61fe420a84210d7519a6298838f08ba214230cc6fd036a1a5423485dd00b231b443d8dbf198218061a68a288bfb14c41c783e910ba2f6c27d87d50fd2207441c889701cd17be6548a0281b714f406d41d383a6317400041d38b66074a2f2c73913f1130e39c8945036a09ac00a41d3800207241c783e900a2074c60783370e261ccc44e87db15b22d0408b83b71c9203fc261836318360d740b181e90682008c03786ed10da14063228b62898703fc0b041d3839200040e988bf1c9111a622e86e485ff1a1c61741d38002014401d85010a620cbc1c783e9082206d439c8b17098603b44db8015002e03f4234846305fe074c41c89ff144a20a452c8dc7116a3e646ee873488d327e44db83e909860e3c1978b171d6e273406d87eb0fa611a2076c71901e20d340b88d2507660abc15480ed033a068403e858f0021130e26184c71f32292439a45018a0200022dac58f08d5140639c8719082206d464c826b0b42163c00a846b869a05c4612801088231ce461042ff8e320bfc2b9872b030e1a8c34783e782e6002217fc05f01fa34bc2e2426b8e3232642c785a100f6092458880088393000401d88f700760722108c719055e0b1c4b9872a83932a444c08511077a252c45f8c0e800300044d2409b8b96026c0c440a984ba2c6a000c00112510206053801d81121f0418540018002075401d8a4b13ca0fa44dd89e9003a27ec2d9853100962994182857f07d2075452d8a7d107220ec36d870f0e22296427d8a1d0e6a14142198488803b000431583d5003a2822025c5b30c0100761dd83d1131a251c38c8891048e1a7c5028fab02063e1c2f08cc48003243c494821101fe279401d8a4b000227a41f4801d13b226ec50489fb0b6614c4276870d0afa224c53e889d112a226c0e481db08261f6c3da8a1d145620c45c585050e4a284405f801f0be617bc3ae8284803b28241de83d3131a22444a3400193d200ec525821101fe0d3c4f283e9026e27644dd88cd0b6614c4276808113f60bfc44e889b0fb620c4508812300020cb419f8ced06d6263400b82550822278c3c3400187d200ec52585310b660bfc44e87db113620c4508812307ce226441a889510921ed43f88a5901fe02044fd88cd137627641a7813706c208542358a010002007428088e2803b14c452589470bca0c1c13540019092287431a843100022d7c2fc85fd0af615d433485b50fee204c1c282590ef2222c025801d0612135c054446b87d218c42ea8b410c321acc59e846b061236da17fc03b01fe14c404083e900a2315457a898d0e160cfc1b08b790d8a29e408b815f00462394126820f04160bfa362cc55131a0fa457a870b067e2de42d98b19007603fc298808113f6292c09b8b4114021b1428085e496f3233c0f48ad502e6) (ReplayFast.packedGroup 6 0x1c344588997026e14bc2ab8eb1132a16cc276895908ca3a2474d8df107e61ab42208187907220a451e8f990ba6184c4d086470dfa18820adc53100660004209818707aa000401980ed0826061c2be870d0076056c0f483e9089a16cc2768959112629f453d843d112a071c68f8a1d12aa2e2c0348d9c889b23d455089df1526219a21eca7b117e3e3a209c3cd079e00cc076803b0002056c0f48389069e0fa448883b7181e06f408b8f8f06f3234c2898f6702c6058402e86cf10f60aa41a681710c360eca0f4c001007626040f482dd879e252a0f4caa113be2a4c43a41db909620846a8850482b7056c1e683d5030d056e2ab852f16862bb41f4815b03b60f3c4ac8a7b1a3e25520edc3e90aae14bc4ac83d31271056e1f4852f030e0e241db81bd1d9a303c08b85131ece0de40ed815b052a281a0adcf6702b6017443d834d02e22f420edc51311a608ec43d834d02e21ec406886f115a9061e4b38aa113be2a4c43d40ed806600044d281db1412061c1e780ec83b70f34396418794120f4c4a340ed92ca08e41b180ff121d00ce0768c5d0065048e22f84ca817313a404680b91c3a3a0a076c0ed17ee00ca076c5310a4a0fa4019800101da2a8454989df024615bc433412395262a8468a8739002903b601980ed079a3922076c525000200cc01d81870e72258c01987391dfe3dac00080330e7230f42308525007603b4034865d171a121425681e909d103b61e5812307121ce41f4872103b61f4c50e81bd1ed2045c28980ed05ba104a0edc12308ba0e241f487211a4212c408b82531ed2144c07681db0827104c41b41db8e72076c40e82dd85ba034c07e8b5d10c10b760b1826b80ba00520edc5b3105229647cc873508b21ab4314841310d9048e0918410830f39247b583cb18120fa41c481bd022e155c3908f690a2603b439c81db030e00520edc6530d3e08f413584530c1d061e07e82dc806727a401989a482bf080c12f4033800219a40198964824b021c2db81da8067149450683e9087a000401d862b121e16cc29884ed037a049408b83cb128e17bc4fd8187103a20e40af857300663d5a0afc5070a0a17140698431038e273c034815e830f00042f789fb09da14c42d988cd1376276429283e9007628944148a5909623e64399873518321854387871105d2263426a81870066273c2b984311bc900ce2f78721030e144c076887700ba08ec07e807b00663e5c2264787923a26323bec5b71f15020620a85cb05c202020edc4c5186e1f0c445841501460c2a053c1db082a029c2e540eb81d634a22e8caa1152621fc70585d08eaf2a8454989df10e510f621e80010e5b19a44b247158e263a8a334caa11f0e0d8c1ae83431e91173e1e8890e85bb08ec02e807b0066000c38a82dc887b26942e7834f000200ec2ac862b121e3d5c0c3c0690e42144c0768877047601ec5888f03030e05cc07e843d006517be11e869f0bde3c0c2ef86688e2b1b3c226830d16e119a65658752898b131c26287348bdf35b432787528b9f251c1e589a48adf16cc2f741e983d23c140788b748a4b00ec54889e48827017407e8dd9026a058a091cdab0ca61a7c11e85ce81530c347454051961e3e4a000c001133a0144054895d13ea2bf41de8987067e0d741ad80f3020615ba054ced113e9014600088e7000227ca025c19d034201f416288a50b4500060288123082611fc0258413134e00040918919007625ac02889a104ba02a44a781070a4a147428f84b3085a19a44cf86310baa16cc38a8893112a171c42489950bf22e8410a8a6c8e2b0f841f78983117e0cfc2b485a88cd3041c4d3852511662c946c08b8f046e38ba2e3c89b113220c441a84568a4b041c27dc6f906b902a60258919007625ac4d0825d0826269c000812300a2367c197852509f60f841f789830b7a147c21680a9133e2c944cf851d0a3e10fc036cecd1bda01b44da88728b7b04046f64525934e00ec4b589a109f60fbc4c183e1134e22cc766861f1ced13ee4498a4d17b502a611186310baa17e44238a2510a602a41b785251869115e29b863308b23362209c04b0e422ff409140a98c6217544298a3d0e5a02a2091c9a50097012c22b892b02460f5447841238096115c27d404b88ae00ec025838f0b7a2604209803b15922602025c457009600042e381230cd20f5447a86e5820e2be2334c96712220eec0838ead181d104e1ea88f68247014402584570b8e00ec000866907d2048c1e984130d770ef4607447f8dfa32a2209c70d117e24b44498895145605160a288a90202104c28e851f0ae616742c68f430e4a1c6c157867b08d6109403d803105b1104e0a281010df21bc427a84f70c3e10a4762807b00120abc1d98edb03e20b4c33d803108fe1c92091c967082616cc45f825d0246303a334cad31301171e22b8ded08ae00ec2e383e90a21187e0a286f90de213d427b8429075a3b1415780088b8f000422b8051007614441e788df15b605141e5810102fe0d3c27e88d30b66171c28e851f0b3a16346238dbf08d6109475989d10a6e21746bd45c791a6051408086f90de213d427b84291d8a01ec00482af075a0ecc76d8887140d115e025800100a2115c2e38c0f0c3e19a41dd88f5020e2b3c1b18a5f048a219a334c3bb077223ca30fcc0f10ae1be427a8d5d077224b465c861e8b8f))))) (q (q (q (ReplayFast.packedGroup 6 0xd145f283af02e63af2040c367079a30241e58367099607641db8c0f0a7e03941cb84110e7226dc4ea84c30bca020444e889511361fc43e7876b0fb6210420a8b61029a027c042897d065e0dac075881e810b212426185e50e7226dc464834f010a08542588260810b212450e853f01ca11441ac85730dc207f462b828117e502060ec853f01ca0e5c04080850fd61e342264085810202140ec83b7181e0f2c20884c30bca1ce44ea89b7119214fc0728397069e287442485d318e608541a982610446086c11484b112fa29d408c875b0ec21d643d380a70fd211042da40a7810a076429f809f029a1e2c3c78441107a30dc053408183b2104439c89d511920f2c29f80e5072e10f43f587d30f1a10545b0814d010225f4197811d06d60b7c1bc408183b214fc1cb80e50f1a05340228b61022e1fac20a830310760edc60787190986179439c89d511920d3c37f83450102085413082230962213c047838105462094267865d06d22d5c3c089cd0ae60e8465d85ad0a8102060ec853f10760e5c072878d029a1fac20a83b7181e130c2f2873913aa26dc464836d0bae209c3e783590dba2c6439885b705fe02022ebc1d9076e303c38c8739124e0d1429f839701ca1e340a6883b0fd6130c2f289d5136e23241b481fd0ae60d6462b87cb1976287c0b984b1058e0eca1b6c1d9072e10541828281033215cc2bd8c570cf60db43e58a1f0bee1b642eb8c310e650db6072839706da0d6221ec1d9076e303c1e584110986179439c89d5136e232429f80e5072e0d3c50e88490ba631cc10a835304c2086c11484b112fa29d408c8ab70eb61d8421e85b5902230dc219850a89631c6426185e50e721bfc04784cf00f20c6416d85bd0cf632ec407858f02e617d40d189cd015e12c2261c71908ce130c2da8c988ba728544fb83588ba320a47cc45bd8c8e09a414d45b9866a05322d8cdeb0b4304fc47545258bbe1822265c36700663042258c65d0545119e2d0845f8d461caa229c8450b95114650a8e9486cf0d9c649436983b20e5c754877d0db60da2226c09f029911063878a2514b20dac39886af04bd10f638783e90d621cc444e87f10fb62ea420a440587d21f143e687c9144a2d2c3f6836b029a105416f809f06f309f400e4367876e263438c83670ae62a8a1b6cb190b6e0bfa092c1d90f921fb420a87cd10821f1452c85750af614fc39987350e1e0b840928c5e86cf00cc47689f313d214fc0ec8367104220f4527436981021cc21b3c0e519d50cd60fe801a81d703ac10182df156d0cce04a81fe85ff2bd417cc57b1abe0b84590401b8dc60ccc19a8b5300361d543fa843708ce3e620fec6e306660cd44c28b53086a1d643b880570b6637320f4c7f3086d066629f8d9680db1c442d88fad0e6500ee328860f0c12110c66440338066000401d806c830f1bdc1af403b806626747b7803311ce00ea036c06d12b9056e22c862f0baa1dfc3d0885506d1048e1a180f306bd01b655089df152621f201fc5df1e0100ee4f98033800200fc3ab803b007e00cc00089a50a9e2a24230806d00d219746cc8187171a2c542428b1f0dd21bac21c86c70daa1b3457482a11c6e16e407a86790a3a3bf40fe406d80da00fc0008033129e048c01d896b134a16cc54489a10a9e269c4ca89a30a6e116432c8a63162a1bb4375819911260f841f78367130614b441488390b7a056c5c383ae833316cc44d8831108214b408b85bd02b7147470d816080db0004019803f129e048c01d89a5151211842a788b30b7a01b4034865d1b32061c0fe81671bb2121437586cb064e1b3428e8ecd0b72066416b406d806600fc4a7803b12d6048c2de8001134a153c4d3870d132a268c29b865914c61bac691851d0ae6056c1f083ef00da260a0adc5b314fa36340de4123807e2fdc091414589ea355a091c9a5007f00cc000803f0246041c094caf906c6297c550823f10f5048e01f8033000200ec091812912ce252c38683e91126225451589670a9e0f546998f8f028a1132094c0330246000401f803b02520e241f48a8908c2153c1e78ded1d9a237c1bc88d30202045c5c381bd0a6e2744034865d1b32061c2028167162a1bb456a4129807e00ec28841238e9e00fe01980010076056c094854f15121ce4091818712c6041c01e86ed0df236ac0938362807b041c01e803f09ee0b32094c15b0066000401d81e902510b361af82411e8d04a6094810706c60d7411c86f9067e215c5d8412991520be447a88f907a21c6449688af0b16166c617868f055e1d4c18d82d705aa08b411d849900fe04a416689b885f3215c2cf86f109ea1d4c3958dd705fd07a60f4817f000200cc27e815b077625940838fc306c608fc17c41e9806613f46ad8001006615341b6859f020218641b1835d03d21d4a1b6c15b12c907a611f86f31176375c228415b806600ec0ad87390a9e0f341e583b7128a303c1b6890c830f153c05cc0690cba2e3424284390171056e019872109fa0f341e583b71a9e03b63c38946806703b400080330ba2256a019c0ed133600cc78340ed8002056c0768757129d03b62988001006603b40ad803b12d607a419789a70afa1c3409b8df11d9a061c034865d0ea22b0c14a880509ce2e820c3c4ed0b6622c44cb899508ba119463a8fb30d5a061a209c1db111107a619789a70afa) (q (ReplayFast.packedGroup 6 0x1a545b3879d0c12268421686ef0a16011c40e8511144a2f6a073c033133a0204470853f134e15f46f688df1d9a0f0c38680e5116226444cb888f08a2269433d883b112a039c48c89a311260f8409e8125133e19f433f8207025e0742103c0e50a7e15f4228883b03ae06ac52041d194e60fd41408c72824b196411e86091ba61bbc37b85df1cf630b2073c03311c203944ce853f0102269c2be845110761c341e180e7027a04920dcc7631862206c77b412591c2039429f808108a222540978124827b16dc0d68db8825f0bac63a412591c2039429f84510f1a307c458899707ea170440f40e781ca14fc2be8451112a224a063c72100362ff406340a18a7e142c2e5814d0142329423684d900ae1dcc40d40c780362692040c8e1069e37ac70b813f1349006e0408f090102006c7b740a78c961a5430480878dde011a038c3d5120d011e26783210f01006e1b3808106f20edc60783cf140e3c2c1a783cb1bda3b3400d83e107d210344c086ff068a2f940238ecb0cb20c6c097846f00b60dfc69382691b7e1b0434d84dd0dad011e1f083b7181e0f3c1f4898117ca0d145038047042a088c4fe87970c9618243778d27075e3b041f34047872e0f3c1f48981076e303c503853f01ca011c04c8c1f009a133c3c687910dde36fc50a8a1d08a21d9c34d807d06b215cc14686e30c5a2d4c21686071a563ba2023c397079e0fa44c086ff07d60fb41f081d9076e303c0da89dd11a214fc62c884300e2281c46889bf01ca1b8c1d1895313fa1e5c00b80470c96349c0a686ef0f1a1204303407184f20d140ec83b70a7e03941cb83590f8a1f343e58829169620943b38ebb1bf2053408b8047070e094c14280710c623e6a038c345022e0e1c1298a590ef21edc21186370bb618441038fa10b660a9c335870b0e5d006e0408ded06ce0de40ec83b7181e3b341e58397079e281c785853f069e00cc00d8ecb00e208541a980870a220e5c47f40879bda3b346e98dbf063603941a2812f0b7a2c0c14a80790f023b4c02280671d9219ec0a689d10cca27f2038c397079e281c0ec83b7181e277446889bf0a7e03940dc8981025e026405380710fd21fac3f687ef1052285450e84510f1e21041ac857b0b7101c60438397079e26fc46889dd0a7e03941a7807105c2031c1ac87c50f9a296441288410e620be41b440c783b214fc07283970dba1b8c398889d112a226c3b58a1d106221040a684a90669029e1cb83cf137e23444ee853f01ca0d3c06385b701ce01c418587bf014e0d643e68b4b104a2104092877c814f14fc3718b19014e254c44a8435027906e6072839706da207a097c1b50dfe133c2378dbf012e374c57b823b025e21ea063c397079e277446880e5069e1ddc3dd830b00e216cc073401b87960e5c1e78a0713ba23444df81d90a7e03941a7801b060a01c43f487eb0fda296450e878f1bf205344e880470cae031c10a822309da27f45ef8b52818f28746398a1508a20d642bd86dd12a61cc404ac6b11021006e1a7839701ca14fc06381d9076e303c1e78a07003606a42db83110372260404a8215044627f43cb864b0f02182437784ce812b03941cb80e7012906e608e8a7481cf1fa43f58a59142a2c641ac4095872e0f3c4ee88d1137e076429f80e5012a17ac05383590f8a1f3452c8b4b104a210439987351bf2039a053c1d90a7e03941cb86dd163229f444e8895113615ec3b58a1d1062029a04ac397079e277446889bf03b214fc07289fd1dce02541ac87c50f9a296441288410e661cd4073cc7301ce128c0dc40958a7e1b741d18b1914fa206444d857b1941006e1a7839701ca14fc06383b7181e06d41e78a0713ba23444df875f00360854111821713fa1e5c05e864b0f3a182443d802f004a00ac37786f70e520254764401b869e0e5c072853f018e0f3c4ee89bf03b2006c197881f0f8a1f345128b4b17fe0726023814c818f0c2460f8b4700e1006e1cb83cf13ba23444df81d90a7e03943af80c70fd21fac3f68829142a2874228878f06b215ec0a683a30035031e1cb83cf11a227743af8981137e076429f80e5069e01c418180c7039227f41d183590f8a1f3452c884105fe06620e4c3b7181e0f3c50380e50c961a540e88a03039217745688d250e1636fc2d584ad13a21b5c6fc86ad182a1e2a0e8c397079e23444ee875f137e14fc072840506b21f143e68a59169620944208df903a1101646889bf03b20e5c36e8953002e011c693814d1b7e1e2c24f8a591cba2c62063c397079e23444ee875f03b20edc6078a07137e14fc07284030802025c2028a031af6031c4fe8ee70ff60e8c1ac85d10f890e8e07286e312a6011c21a814d16ca2d4a063ca070c821004201809700f20d1437f86950392177456881f105ae0e8c37d84f9018e330425981a4880b0e5c1e788d113ba1d7c1db8c0f137e14fc0728611080a27f43188c63086610d46af895306b21f1452c8e5d0e65101603c853f072e0f3c072864b0d2a07c416b82af0d821b5c27180b713a2068c6fc85730f8d0de60198ade86db03940ec853f14ea04741978397080902061b387210102392a1b5c1210379020604088e706cd0a0641387cf103d07f634782af05a903ae2bf8c08814f006c0a6408181020fa41f08367076e303c1e683cb1812027e5488f69010b1c6423381b50dfe) (ReplayFast.packedGroup 6 0x1cac0758945030a06d41b08cf3025f042400a40ed81da2a8468f812f06b503b64788913036a03dc084885e81b302840638055016e034c0768afb09fe036407185750af615cc0ec853f03122a4464880350356064c39c89d483571bcc1ae4193866e1c4c3958fb9194630141c2879e831315cc6078719067e1ce43958361030b1c640758945058e285c65d41698fda1fbc3c788410356053205bc0b7181e076429f8714827703b45508c3f1a3a04be0168cf6824b03dc48640ed95420d8c1ae823f04720d0c42c40e78b6e1df453e883b143a2e2205bc42f0a7e066441c883b14b2287401ccb8915e900de29f85cb030a1fa43f587ed14b228743c780b6806b00dc01a80390fa102de29f8ca7098a05342858ca5083e02da04dc259050604ec1b84099925e084447b40739a162ffa02ac0c7014201541f083e907ca01cc1cd897f131a24a40738c0680e701541f283e1018e01cc2b9857f131a243c38c8c070e5605cc245407380e60284466805507d60fb41f283e907c2031c4bf898d067a301c0738929060e026c04c85cf0e320eb44678b0302e61d4c04b8dd70566300a073c33d1d5a030c79d409b8e320eb41528c0702d226ec4ec81d90a7e0f444878d2502e61d4c6eb869718061cac33382b50326026c43b8361049627ec07384330d06172c0ed883c81cf071425384a5057d026e6188a731abe17142778565107501ce02a83e500e615cc076407381420764466805507d60fb41f283e907c214fc06389d912fe26344a38be50e32301c7c981690ad63c0c2d2890f093e037c3a98d1d1252039c03981cb0f1a1e3c3cc883d013501ce3b1877710361dd426c807308a5039e20680e680e71dac3cd8d0f00e60622073c46301be014c6fc82010f2227ec3b38ce305da0a3202ac0a10a7e0154092890e816f11b40d94055940a031c0508055016e0e4460d897f067a3cea05bc0550142076429f80c7016e15cc0738947025e22743f8876b082a0ee4181898d0e320cfc3958d730d0e1a5c0bc81731e920ecc1b08b2901a631a414e412f818e015405b857301ce2bd438587130e56263434b833f02f23cea073c2391f26374c71f40b78142076429f80b701ce226a05bc0a103b2015406380b70332211441d87f1143a105418189cf025e251c1dc898d15ea14fc36d842f0a0d04be32d82390d3204bc67982db00f633b443b8361055a066c26d412f84720c6c34c8dd305aa04bc7818eaa816f02840ec80550a7e031c0e8883b143a02dc4a383b9131a0cfc75186db0a0e1414069843106c209044fd40b78bde08e418d869913f60b6c5ad807b01a633b41b0405580aa24a2056c0b71956007202ac17f01420764390801b073602b441c884514b21fc42628415060e26ec02a857b016e2bd202ac9470d3202840ec853f0036085c2d9849f119e1ccc385871300aa1cac4c6842d08663c0c2c7846b13f634d401f4217937613140bf87211d4602de389870f0e220f7c3f18812815b02840ec839b119a14fc0638c9d030a02b43f487eb0fda1fc45128a5910921e3c3d789bb016e273c0e885730af6085c4fd821b0612307c02680e301b2140c1468283070a18b431882530bf6280433d872b0dde1b9c3858c6a843726ec2d98c9d0b921ccc26c870f1f3e205a10bcfab18ce1bbc38b8ef283a3066405041c5894212940ed41b389b2205c40a87f70eee1c3c66740b79376076429f8c9d1bf2038c2d985c50b922c64399857309fe140c26b8bff0e161b644bf8fab067a27ec31a8a1a815b02840ec853f073623340bf80c7003600cc20a8303060e0c1418481990ae615ec05b80ad1376251c61886991f26199c3798717195e21a41ae40ad993a1c842e484d9102e20543ef877707be06a41ce8c4b03fe023405689bb128e3e7c34c8667057102de00d80a1018e06642bd857303b20e6c20a8309060a0c1c29f8c9d119a05fc05b81c50b661c840d987330e260f7a0e2c57b03b214fc0c28c9d113a22543b588491bf2038c06c8503137627ec1c286350bf106ce02981d90736233429f87e10fc60ec40d98733113a1dac08f814a836715cc385870f1f2624d461b40b78066118c02981d90736105439086911f5606cc377870b0e321ccc0e28c4b0da202dc55c41c583b20e6c20a830906061a440e281b38736076429f889d0ed6053406981b2838b233439886ad0dae18e44dd8e5d140104f6329869f0fc904be3438676824b037c49d40c7818e006c72440e79082293a063c01b12c9028601988eb0e72011a040c3bb11a9011e01988ec803700cc00d88e1132e2644458899d1166266c0728081018e269c6f68ecd11be0f64073821506a6011c1f089a3134a04944cf8223043608a448c8a8f1ba6028433d82d505b6220403d871d02e626a41d740a18afa1c3429f8ce70e4a335c2f68433110622243c6883b147a2084050813d09de13c40eb87590ec21de440982eb05c619b2092c1b50c961a5430486ef0dee177c1d78d2502e621cc7618c2c808f14fc4d3857d042a37b446f8ecd036a0f6407288b11322265c4d189a5008e24645478dd3024a267c10d82291b2619ec33e82d505b6220403d856110e602f411541259ba619640da88b30d2a1e7430482d505b61e0409286f50dee0aa4440807b012e07040e283a1136210940cd80d0808f085446f8ecd1bda22cc111899f0c96))) (q (q (ReplayFast.packedGroup 6 0xf944c3833f07d225dc1f089f3187e1bfc5298afb06fe00b4060820910f9009e20484fd0036009c4b28027081213f400d804d1cc900d60c48964804f00e410a8363004e020401a8929121e2a84434402781a6011c0ec80810072066401b853f0afe009c18181250829009e204803300720134040803507760f440bf84fd141208544c68929128e1c647c986c51a3a009c16d82d5022212ec03f82a90186022c2038c06806f08541c88c3f12fd00d62048039009a06640408047006602dc50481d90a7e08541b180d3006a00dc2b9857b00da312c0fd8197012a085452b8303057a251c0b68a0480db00e40cc8081008e102401980b7042a0d8c06980370af614fc01a81d900da02563f487ed0fde29643c788411bc2086a036c0d3006e15fc52b82bd02d500de29f803503b2233408c80e7006e053452b878b0f1a1e3c15e8a59143a20f4262806d1712142c2e585c5083e32940d98947140a39742188a0119c627ea023c0470103025404081cb181e0eec01c821506b60d8c1a180d3155a3a92040c095181e00e410a840900660d6c1b18341195a02020e5cc770071025604a80388333066401c41c5908232720ccc3e5012a263205bc39b11d9025619f8c26809b102427e801b012a259404a840909fa006c2be870d0066236c0ec853f009a3a8a043c02b089d013620484fd003602541f2894d07d2252c1a283e10dfe00e401988db0312013448a8381022e1c8410a808712be02dc06f8eb511ea3e3c1a28be51ba639fc617408791521c8420487511f1e0f5434a8a31010e23d2026c3e5129a0fa44a5834507c21bfc1c0811706fe094c1f683eb12ae2544453870d0e4208547c7840d009a06644af404d8a7e15f410c80b71b621de474c804d0f1a1e4451587670e4a17c414540b78a7e15f405b419984f20fa44a586ff07ca25341f081991462258a0ccc6ef0bba270a0c4c18911b50616434890e82d7251c0b4890e823314fc01a827f006e295a05bcb610f1a287466b85f30a15011e2048046812b06142048033027500e620484fd003a071401988ef016e006c0b581d100720cfc19e84750396260201cc40909fa00740e280b7003605ac01c8c0f077624440cc839e8073102427e801d038a00e449580b7003605ac68f89491c5a0f444884039881213f400e80b7003605ac0e28039181e0eec4888119129202540ccc35b18fe0d7204acc1b0682322c43d4039881213f400e80b7003605ac0e2803311de0744100853f03b227744df88d1067e00e42bf85750af624440ed8c1b06b60d7401680d310f600d42898949060e295c0638095022e260437f8b828073102427e801b003a02dc0b5833f038a00cc47781d1040214fc0cc88391076296450e835d01a600e20ccc40909fa00740e28033033223ba100c3e107ca0fa44c78981067e1bfc1c0837f022e076c48880df0afe2d84658819883b70cfc63e835a83a323bc1cd892b027e281a076c3d307aa2be40768a7a838b102427e81c5081213f405b801b003a05ac0c2c1850afa20ec50e8af901a633aa0e5c5b311fe1e2404cca491631025629f87e90fda02543c78098839306d44488a33021203dc215409981c6072204aca59144a2ffc04c86dd06760ce4398875b0129071605b801b003a05ac01988ef02770f5446a83d314f62be409d88d88357229452141898736258c09f891482d705ac01988db07ca303c1f4894b068a1bfc1f0853f0702045c0c48839105226ca0c4c967030b16cc6dd416b92ce15f4386803311b6076429f8ea282d306d4434413b836a32b2097c43108261c9205bc01b003a02dc1e98a08816f38a44878965016e28244a381b510d22be205bca7b14110286607833d0e32301c05b83ac803b007447380a081d72ef46248148818f2e4c20a40a1803a27ca02ac23f045e005200ec0a10a7e031c0198055003a0e441cd80d915f630fc01680eb02fe04440608a5307c215ba075c3910736036457d8c3f005a03ac64840d98282245a00ec0550142031c00e80d907c20fa41f28c0f07a204ba05bcafb018602da097c33f0e320eb46038ead018602dc67a820b06b503661e880d8824b05a401b40d981b204661dc8c0e81b33ab40698aad1d5a034c29f8a91187e00b40758c91006a0362075caa10e72049400a40d981a61c6415d81d90a7e324418384150fda00dc3c78573028e1cac08b833f0e321bfc61f8383011e00b4104824d193e1a2c34e8179002100de3f7884103b214fc0738036813313145ff80730dba388a00ec055018e00cc00e83e107d20f946078719067e301c1d6809902fe3ab406180b7022230744974099867e1c641d68c070132030c05b892f17da33d205bc6ff187e023c016820b193d026619f8afb01320d8200ec055014214fc06380b7003a06140d580d3006a324455080eb0e7202b607b812e806b076460f83090f1e2cda00ec01b0142031c02a80b70aea15ec2bf857303b214fc39080d9030a1c4c0e281cb04f22a8409d818918f60cdc6478035023a046400e87e9144a1f7452c86c9098a1cc439982e91cba0ec40b582e4803b076401a8415015a227444d87db10821b2464e82df003902b626280ac83970e74390803307c600cc0fd81931ed21ce464d41c58142031c02a80b7030a06ae57d819398522a420c4c8fd01ee042420e41858ae6303c38c833f0e72) (ReplayFast.packedGroup 6 0x327a179cf3d17ad07de79081f685cb123c17242f18e023ce2176c53114590bae2988f98857b1c0415e41b9898206e2174cc9d0af10b960458a6e81b718d406d42e38a7236ca170c4c709a90b7e29b846485a30e4424940bd8e8a02f2162c53117550afe3808312857b0d1c77842b98dda2f5206cccef01b10ad61a28b02856715346aa42ad8e320eba153c63f1dc50a960fa8c96854310247c242958e023c62146c4fd1b790a2e2738478850b1a6470a42838d2238f2140c34116e509fe25b861c84b30cf4665422b8e022802114c2a9060107ee1ea8187830e24320fbc1a700f621da0c3c3d3077a25140fd898a81cf194c120847701ce061c0fb421b8aa22b92108c53316b9007600e873b042108665c08a02839322b447b81c9125d085e1228ba283db0cfc48581ed12850246064834506fe270c1d5871b01222ca2108c2110e8a0072108ca071d6a00741e983bd07aa2514607890d03f70cfc0da81fa83cf0cfc4848941036a3a145d1824503ce2182105cc3f15f609141198e0481db0cfc0764201836a069c0d0807b02e221c20ffcdbf1cf633020fdc0ad1746091400a81e78016079a0f6c1ed1e1a33945d1824510da079e0b881e71d1a068403e807915aa1c740d941e78b12165c0d9c46b0e3600420cbc33f06b60d7460d8ddb0285062619f8cd2828700b400a413387c2103c1bf87690295017e02f8bc88103082443340438102074402141198cb60c9c6fd809680870204504804301020e444bf839712ca0cf41cd892907a635ac4a3408180860e6c1cb81370812020448a813f1c2d020600e873b0101039e6c7847681030074021808108120e6c1c880d9026e04fc50383d3128a347c64d8c0f018f0f244864081873606da038cc1b0ae1010e02180710102039c334840914c1020600e8043010201c42aa86fd15660074021811880e301c40634081808604cc0c480810cd2039e506897e810306240998043003a1d140408963071225f2040c01d0e8a155427e808101ce273432e8d3100d21bb42738d6481cf15546d586ed16d5020600e874513fe13f400e855508c602043a280e712f9020612086531b5602040a18a6c81cf00743a280e702b71cec50340e793f214cc276870d02b6039c1968d5c810309043298080831301c4099c0430812298400e81198e8a25f41c78926818f2fc446e407f80c6059a021c07f018e007427e840902321c04134808f026606244e785530c9201a47268ac7054204ac0968ddf064e010c58986bd032e025c2488d8f09c21152021c06904d2192415087010086335437b842b06fe363c17881968313102400e81330e02023c134846303123934095812d08ba281438086431e3e3c6402e88768313118c204801d02661c040478f548267155461e411980fe031c00e84fd023206244e78069003a154c23081331409062620486ff0e8a023c23089cd0312155432e8069171a201454c8dfd053e00bc1778196823306cc08c81db9412074600e81cb8e7e281208cc11919a206ce00e87450e76281c00e874513fe046400e80c700fe06243a2855513f21c3421889630a66360c1aa81b2836f1d14493407f823201fc00e87451a8e249a0d9c35110dd06ae38487450cc10666122823310ed065e2a981e702c2059c0968f0e83131bfc2aa8daa82db22fc69c413b9526102a08cc119018e2664487833d027605361e88946827728d47c641338cb62a1a08cc119018d049611b824b00290476276853313b5046600e87450e76281c00e87451332039e1ea890c818f23b420480b70b62236a05ec2690c8e1bfc61e82d10c520bcc5958bd50ae102de09d8e1e813718bc41140958e8a281a040cd791b5501fe494839512c901ce3a2896280e31684476404d9e9224a2025c8f1047e219a023c70116dd00de01b8239045e08fc42c403792260914119885e803b009c00e8faf13e90076013801d1242102427e801b12ba390c038401d804e27cc013801d07a6394a00ec0271ca6009c20484fd0036257400e821500e205fc01b8ccd17461aea01bc02700e224fc0da86ba803b102427e8027003a27d435d8409004e13f400e89f507a600da01cc237160d00de20484fd0036009c4ae833f006623a401b801d13ea01c40bf88c3127e06d46668afb06c225dc122887d02e2012c0e38121009a01b42b98039008d01b60b88efb1d1a034403e86f109f211aa026c409006613f45fa40478736031c0a38047154e1e2a01cc4fd004e230c204801d006627d4038893f003625740bf81b5199a0cfc1b0824510fa05c402581c717ea1024019802711d2038c1cd803709fa00744fa8071127e06d400d895d067e05fc6668361048a21f405e889113da2bec4bb870d135e23040268039082a1fa43f587ed144a296451587af175a1cc4392809b167a19f433f86b50912219443185630eb6342c2ec8782807324fc0da887d02e202f44bb839d13ea102401988e9073626bc46088c313a60c0c182830900da28ac392867d007206a4203808d05ee07fc0d581a0807323044e9877900721edc153406d8fa6011c039811d0ef101362048033004e13f400e89f500e206d400d895d067e05fc6668361048a21f40b88afb0d720eac162819d036e04ca023c7d30f1a320c1b84039935e23044e987790eba2c140398d0b0bb21dec3eb4037881213f400d802712ba)) (q (ReplayFast.packedGroup 6 0x226c3b588411bf2052c2e480d3017e045c26b8c590f0a03bc00b8b0910e107b61a28081826e02020cbc345032e05fc0db81e3016a255448a896103b2014c31981ed1f1d078e1a28b76836f2ddc1804197868a04dc1ea8081810223d2099c27512f90366204839101b102be20480730036016c0578a7a816b25744838c1b187e376c4c940af803a256c0c48e5480e7016c53d83cf0e8a0f544b181971219016e000836700e60d3c1828133125602d415089d113ea150c4fe839703c627444fa813708121bfc1a2846f0bd216cc0db8a070cb2234c2018097068a3b346f6831900b621ec27b80f902e22f0406880af175d06de023838106fe159c50140b5860a01cc1b3813312563d5c2a38409079a24442ca88d31d9a0b440da81b709ee21ec085823b00f602d40d3413380e60c144e88001072e0d9c2048053012a27d40ec83b7079a263409981ff130211fc10c41ff922227f44e88635044609e4469834f03fe0f8420184011442025c18183071292281c0da8079051a06ac27b84f510f60a1408581f103490a3627e828d188e0abc49241ab835614720ffc4091222234c27e8ecd17ca06d430f8c4703563892099c9f50a860e5c09981e393020fa41b5413393ea281c02989fd04460f3448881d90c6a09e44698397069e13f409983cb129207b46bd8c4714420c0c0f186f109ea143c2678285198201e426e84be83c706d41a288d303c607fc20184010b76025c4d882850f0107fe73f81ff050a2d3a0f6c1b50dfe16cc2a1845903d904ce1a286ff00a627f42a1863502650da608581a6860b0f3c03941c58e1a32544e9889b03b20712168c61f05a1082e6538c491f4d078e12780311dd904a628e8eaf01f2005205ec54300a61e3c4038df914d611c2039c07312ce0d9c0f1892b02522a8405e41e380e62744000853b0736014c0f1898107d2048404a89f503cf0da453c8dca83c701cc4b38367000204dc37f833d06ba0d6c52f810f1c62314205eca5f021e21ea039c07312be02f40768a7a817b272438680010736014c1de83d307aa26344a081e7041627b41b4897880e70d9c00083bd131a01cc1ea813701da255448a8f8f11ea14ec05e894b1bfe0fa409081e312ba16cc449820194f229246a941e3836a22a42a38595036e13dc30f8871021608ec03d8201016b069405a8be8817b04dc07689550a7624541ea83d30e1a1bfc1a280bd072a076401a81e312c209a43238e8f179a22720f1c5b312aa255c4a888a708b218bc1c486d30c2e1fa441c86af0d66172425187f709ae1ef46cd830b082901ce1de898d06ce00040f1807285a306d40db41879d5e38d2039c39b0e1a061c4aa894b00a60da4039895c830f11741cd83d507a61c3409b8187044a0c242d983050a7225c41f4812104fb0da453c82d104fa0dc2182c33f147604341cd870d026e1024029830506d224bc4bd897d036a091437e8641165e21d4749806c86130cfc51d810d08122bf40da824502b621f2182c70d0736014c1ce863517020e3c45583a312ed08961cd88f71202241c0298368830f0f543a2818683c70ef44c683450dfe00041ea8367026e078c1ca808112a2255c4aa80530c6a14e42d981d9068a0e6c3868133112629f4171889d112a1c8c08b87f10f6a21245c18415196a094c18283090512089408d413387360f842068381022e04ca1d1c0530a7216cc0ec839b0e1a18c422c86170d5e1acc16684d309ae0e246cd8a73023e0b8a1c4c5af0aee1d92166c5c9107e11ca0f6c6110da6310c3c58eee81031bfc1ea8af9187e2ddc52f8571021e02020f1c3d50a8e0e240f688a91f1e23d40da8595036e1bc427b84290f72042c0f1820083db0d141ea83d315f207b415e8b7714be043c43341b78b2a299c0d5c51b1d5e03e421240bd881206ac05e81b6835701cc2a386ff067a023c0d587450bd20e7c5c882cc873f043c07d8014873b25b41b489ae872b257435f8906871f131c30b89d287131bfc30882790a8e06aa1c2c28904ae046a1b3c40906ce0074784436786ce0de600e895a86cf0d9c00e89eb07aa24141e9893d04720db21b3c00106a600744ad89c513d6247c1e9893d06ce25d44f0805313d61c341cd836886db0d8c1ad8341197d0da61f4812105c50d9e1b389ea86a71d141a943679a0a0cea1aac0c115f50d4e00e89e686a3161c78e42b781ea0ada19bc5dd0c722d9c303829502db00c4212400182da281420488ed0066000439f8a0880030004668816d866e05b420480330e76102404a8032866f00040b683cf081201cc01941b38aaa00ca0b6c00111b623ac1e78e6082b701b405bc59d0b1a06ca000c409016e0004019815b039628220adc0b7069e05b400086e513d1000605b833700021024019854f020e1d14493835114ee366401e86f90a3a056c2e6816686a336ac1208a6c82b701a402e8e74800302dc204827906a200043a2815a86a302dc3728337869e05b419b80b686770f544824339821a167c27d851c866f1024019874513cd02de05b88ec866b043c07d887884571bfc115432d8206076e125835e82db00740ed816d14f50c4e1de8a0882db00744b2801d11da00740b6430187360e5c48a42ff8e02399a17ccc1b1e75028620483e107ca028212ac3e107d211d4603833f0e322a3475683ad005a030c12a40cf819e0e9217bc0090026) (ReplayFast.packedGroup 6 0x429d80a313e6009c4f485b30002023c024897f014f0fa4090809994f22dfc04c8d5280930cf4024408f8722012419e897e80a300d400b8721011e13f40288965079a0edc6a7898d07962f82028c001006a028c09b855f002e023c27e87210812029c4c683bb0772243c6a78947021a0142053c0351252028c4f98017000207644e7808f140a04dc2af89fb0c6a014c1cd8721014e02d44a38be10d323a7472b85b313f6273c494863500a614ec4678a010cc62e0422c861712fe0b3435684d10dae2f942018310816b0c1c10f8a20814f0cfc00b8719006a24a400081d9139e14ec2d98a0500a60e6c467813707c20fa41f683eb180e25fc06480a70e0235dc1c38f4104a60d8c0a282150d2e0a2439587b30ae63132053c0170e3200d4494800103b216cc27e89cf00a614ec46689bb0e4228040ef84590c2e1bac05e82cd0d5e20f426b82e9121e353c6be40a3802e00d40e5408f806a005c042c1d113d100d605380e7011e021400b8001014602fc08d8739027a00d405a80ee827b194c56e873912c6308409e85151ba9028e05380e7011e021400b8001017e028c08dcaf31319028e39c8035016a117405180ef0dfa1c641a28269187a011c28686290fce1caa051c035016a028c077c97d13e20dac4b140a393f209e401a80b5139a26dc4ea89f112c627fc0ec85b30c5e116430b86d30d5e1acc3f48839082a171425183cb01460c2c2b989450f7a315c65d85610fed00d609b83970069029e00b87390002005c04780e70e7604dc076898d014e036437f8ac5073e2bea076caa1073e3ab2073c09f002d02fe39d8016815f19cc1d940ad9bb602b2053c9f1077630a448686bf12f9023e04280170002023c4c68af30e72249c39d809f17b2043457d839b032627c2050c01d13c1023e39c809f011e1cec05a83010e32258c4f8836b1ef20f2c4be859f056a251439585bb1eb232ea047c739139a1c6404f873b081204dc19f808f1522036405a89f1124e014c09081e6811f1bfc61f8afb011e31441048f40813f007462e40858002005c1f2898d07d20f840508137003a0214724809f1ef102161e583d11296256c04288f48143028412a40858dfe02141a287190b3e0ab439583ad01922fac5948386812b1a4c3074091867e28ea039c10f01f621da02dc71b1355012652f8f3a802f01244c680170625012600b8a09079e0f4c4b2833f07aa05ac1ae401f868a02441c040178002016c00b801f13ea012404a898d026e281c09f8072812b27444fa8543026e102404a89811cde0fa41b5812112ce29e4073825306e1025600e89eb11a604dc20486ff140e17a407789671d9a029c6f64049802e24ac000839b002e007c4fa805b00922634039cc2919022602024c01d13d627d422e89d100a60e6c2a181d90092280c37e863b0bba189c129807313020fa409087d080e7102405f40498b662744029839b0a86076446889bf13ba11643198b81059a185c503898109a2134c26b86ad0d5e1acc32586ff068a01cc4b3809515621e2c3d58df9029601241ab8384812b0e6c0ec83e11b3615842d7828310661b5c3b587b506063182039c39b03121b4c4a4878b0f560c1c680401f812a005e02d8001015e01cc00b8a7b0812007c0a08279016a046c1e780ed036f1c344a583e90242065e2d9820115e9046e1e7895d009f0904546401f8ca604dc20486ff15ba1d4404785e9051614bc09f8605003e03bc02783cf0dfe102404789551cd623d47c780a7847a029a027c1d9038a0d141f083ed07d60e0408b83cf0e1a229c4a8895512c216cc22c83890a5a20cc4148a470ed620e444b814b094631d40278dc481df194c56e824119e2146408780fb0856182a00fc1370dfe17a400f8e2680831a4c303401f848233c408780fb10f9005e03980af00b6000400b8a7b003e102422e80410dfa18ec2ee862113961d443618c4080830f3c05a81370082235c0cb81d901b21c342d98af514fa227444d858307a61f6c4188d53129625f432581c8808302d40e283e907da0fac48b897112da22ac4bb897b00a60764020401f8812117405f801f124e192c56e40bf868a1bfc31d85dd0c421d4436186b715a2111438e8a44803f0f3c00f40b58a7614e44e3401f87361c3405a81d90a72071407783d5017e16cc57a895112aa258444e889b00a6116431985c70ed6202c1718471172e096c12b8de1003e046a077c3eb07da02d40ec839b038a0f542d9820b017e25444aa896100a6010205fcadd03c6192c48640b587aa02d200bc073015e016c0008a7b079e117400b80bf0a5e04dc07781b711ad02fe37e863b0bba18844e58cff0c12182c534834b017d07b638e86fa836f005c07780d90e1a065c2d98af5113a226c1e983d50fb620c41128d53129624bc19f810d16d1065e4e38977170227ba077c52f038a11741f483ed07d6245c4a5897112da22ac4bb833f00a60764020897b0dfa18ec2ee862113963104534860b017f19bc37d80818e3a1112020c5b308b218cc1c482cd0c2e134c26b8dc4802f0f3c1a286ff08ba14bc38681370812065c31d85dd052a188431386ad0082005c1ea80b503b202040f18955122a2c842d9889d14fa1dac7c7857312c637e434a80d300da0cda00bc3450a5e13f438683d5016a07640f681b703c6229c4ab8955122a014c2d98c75113a)))) (q (q (q (ReplayFast.packedGroup 6 0x25ac61f8afb1bce0424439820900e106b619f8b77006623841b281411162265c4c880e3933601b62be870d0b6613b401b812119661e241f983f103ae20cc41587790fb6287467480e300d905060a08cef123106ae4d187391d9a253a0cbc7951ca100fe4d18739007d047661f811d15f5064e4b58c291a06050448c40818e3602020c4ce3b006505fe37e850082d71c6c37d415b8b6614b2097c681025d053655a8bea82970abc46582d6828b37441548ea6827f06d405f810b10e504a63288b6281bf037c5ee411d805a03ec43982331266043408e83dd11f504765fe89a482371c6c0bd40bf81f202fa077c24b046e10a201fc03f134e24cc1e3898281d30824106837e81cf06b40d840d98a1e34fa05fc34d02b502d62c68e08815f1a342924041888a0102053c58d1979028e3408227155d02860908a74813f1e3450e80df0b0902664b28929121e0cf417c4095893a004417b4091835a084a047c2111a860472036cdb11a1601b43bf40879e4e251a042c10903b501b6102836e80971c6c05740438e36309201fc5fd07a62bfa01ac4b7010d009e6a68608802f10ec04a4001803a005c4bf83e900020e44042803713e5005e03684fd0086007400b8027087e00d44a3803f1dd6259201fc69f048e00fc74e8b0a806b007405a801d0812000409b8017008601b4013804b07a200d2025c43f0b2615140258a0f0a461be437584f709ea378c306802d10ee08246284027808601b427e8721003a005c2048027121e353c042808f128e3e4c3a987271c7e10e403e8d2a811f0074013890f010a010c390806d09fa353c2048f5b08b5009e00e89fb010a18ac00e89f3000207340bf804300da005c204833d01220f444a38d1d1252009c04785730b36162c74e8e3f01320eec4c64099928e0cf44f98e57055e28040bd85d50c6203ec27b851f06c210b410a80931ce620ea047c08f1f25009e00e8043128e009c00081cd00da1c844ec88cd137614bc2d983bb131a2f842b98e9d0a2e024c3338e5701ce0d8441c88451076280453e8215105229643f887b51092175431886db0e221cd40748cdd0bee17e429484ab18c9024e29c8a4e81230074502408f8de2203471f4085803a281439f804280db010c00e80848097151437a85df06a2283a021c01d1412334400e8a09003a0f5448783d3077a251c4c681691d5900de090853901250076036873900960fa401b801d002e000409b80430262028c4b1404b80da0244548403780da1cec473401d802e0074036854b008609e45508a5f067234c4376835b006e0f44025406d802e00740488001026e010c098806d011e027c04c83e90142259c051c1210a7206f2050c3cf0a7206da04fce2713e9023e00b854b008609e45508a5f1a621bb41ad823f006e0f4c43d406d803a023c036409985ba2602047c0170a96010c3a28a5f1a621bb402a835a803b024400e8017000204dc021813112ea0fa4090808f0e7602845fa80938b660262047c091003a25d41f48001026e010c047870d06a6028c5fa8aa11c1e32fc57c40718dfe0cf40384091802e010c37f8d990122027c0474091803a005c02186ff1b32000409b85e90436028c05f8afa8087005c02180ef0a96024439c896318260f2c4c68945079a24342cf81b50252315c27a8cba8123005c077854b0122000409b809301b2029c08d813d8dfa393a053c921122e14e42d980a68237010c39c8001026e005c077854b0126036404889f1023625f44ff8539024229e43b640218a961944010411b84aa010a049c6ff187e0cf457d8add18a2024c24a40ef813e010a048c73b008501ae757851b08723bd2028c01504662512021c0170812014407780a30a9611fc20480510086259c76680ef0002005c0518301076e26346f681b5079a234c2a58461012201ac2018401012e281c03c84e30642195c146848508fa06ac01284f710f501ae0da8be50c3e240c0d540438812000400b805101de028c2a58301079e257429c8043036d008621f848308fa02cc03580230042341a077c05100db1d1475c4051802e1024077854b023611fc204801701de152c08d804300020144036809193ea24ac50189810a7209741f4812114f20dc2036c001026e1c341de83d307aa263403683e90242024429c819681230c24483406d867e04dc2048977125e23dc0ec85390b6604340488281048a21d403685731c0626d208dc74503f6281a077c001026e023c38680ef01b2007448f897507d204841a98bf5014216cc13e40ef811e1c3400b8001026e1bfc61f833d15f600b46288209012609cc6da8bf5003a32fc43f8e0f018231e205fccbf0675024e37f833d18a2024c17d8c4f14a5028e204801b06f1023e00e89ea80a3102406c80438dfe2e8201ac4fd0e4203ba013c001004e010c4f440278736023c4944017806a02fc4c68dc9017e26340288035002e1c8420480a313e6009c1dd89e901df243c6a7810d12d102fe0288035139e000429d80170e42102438c80bf014627cc01381d90b6627a47d585731d3a353c2e288450fe2039c1e6841507a225941818947048e07f2073c3e107d225fc5f2814c817f00d4000839107360e5c021897f1252259405ec04913d1014601a805112ca3d5c01a80a313e6009c0288965002e1c841e58be1079a353a05ac3cb12c901460288035139e) (ReplayFast.packedGroup 6 0x337a002c9a3005e01d40428a0706d2258c002844b006200ac35382d305fe038a002c67b0ce207344be8a0706d2258c163870d0cce001405a811b0ae616544f88725110622344148a591082053437c8d11140a281c386852f001a23244db854b0a9e273447581211db216cc0ad8c7507e214a42e1845909e60b820a6ca0711422faa08dc8bb1cf2053205ac49b02361be445d851f14e2151c5024075805e268c042807506d2258c05a8a07058f042c07140b587560b1c05a86f91176246c2b58cbc816b0eb437882e280eb0da44b182e906ce243408580751cf202d425c8cbc86d3001c002833f073e0d8409282450d4d0d9e1ed8a06814f281401e88ea805f268c01780858e7a2812017c673134600bc04284b9014d02160858673058e281c73c88bb05d239fc65e84bd034e0cdc15489450d4e02141ec8962858f112c25a86a482230e7c1ae402f921a281c01783dd128900be1638a8d0221000e001802e82af000c0ab418b8006062a0dec0030379069600181a48297000c0a540ef800603ba0a6c00302990516001814482db000c0b64119800604620c3c003030d00ee001803a86af000c365435380061e8a15ac00305690d460018f2e8543000c150433b80062a9219cc0030e3d0cde0018dd08667000c6864273800609ca193c003064d0cae0018b8e8643000c64f43138006228a188c00313510c2e001884c8613000c2124307800610aa182c003092d0c0e00184988603000c21442ff8006232a17dc00309190be600189c085ef000c5e342f580062b8a179c00315ad0bc60018ad485d3000c55a42e580062a0204bc003012d0b8e48d8cbd0d4a15a452e4283923632f20f8c003095e12e403d816f031e213476782db03e20aa41d483a705ca025a0d7ce9112d500362db81af0b89002e3a387070505000e467800d0006002c0008e3683572cec22887ac82ff05fc0d5413d827a06aa023c0470355007e308801e85bb0bfc0d542d18c0a06aa166c5bd03550afe4e581aa857b11a40d542b98ab606aa15ac2bf03550ac615e81aa855b0ae40d542a7854e06aa150c2f103550a5630882f4851b395c0d5428997c606aa142cce303550a0e50c81aa85032b440d5427d9aee06aa13dcb67035509de6d181aa84eb33fc0d54273965a06aa137cc6d035509b662081aa84d32ccc0d5426584de06aa130c2650355097e13681aa84b71adc0d5425784d206aa12ac63b0355091e37e81aa846f190c0d542278c7e06aa112c6470355086e32281aa843318f40d542138c2209ca106c61104ed082e31281aa840b188c0d542018c4e06aa0ffc621035507f62f181aa83f717740d541e78c2211820f1c6110cbd077e50981aa83b718e40d541d98c221c0a0ebc4210ffe097a0e8c00110e504ce4758133124d00be37b89a9005e3cc20e6c3f7068a0eb20e5c5b31052296429487931125055e79781571555062e0c58144816f02dc0d041c987ee26f20e2c05d1cb106f66e881450552063416b41b78c9a2c3205dc023017506c61b1835b0dee0bca0d5ca010356102472241ad80f60da20d5c001134106960a281a282bf231466341418b3a10e46fb413d8bba2d5208ec01b1349022609080e5065e20744138a2510521f3c3b5860306de2ef41ac8149028e02441738dc3003202743b7808908b21ea401f40b986623032023c6430572011a01ec03d0e8e02e206fcdef1be502e64f380b9027a102408e80df020224344b1813f87b62ff206fc11d12c6249c05c80c70b6627fc2a78409027e16644be86ff16022ff43168651175a27e413088951092037c21688bd0786262c1fb89c2827f031c20487d5112e224c5fe411d8172041c204836306ba2a4c37c820d056638da063c40919bd02e639e8a070a9e02e46d18a070812337c4e6854f0b66224c29b889b1062210406381170a5213ac08e890d020207ac796411d940e0f244c583db0a12258a063cda9121a28dc1ed81c712c6041c0b040b98812337c4e6854f124e27fc2d988930a6e11642e3889b04a60974418897d02b628e408b898b1b52031a01ec4091c222a24722874717fa38ec66f854f1512224c230889b106202e44e6853708b204740ad89f9022e36ac6d486ed121a00f408840b99512153c57280b8823b17ac2d984630a6e1164293815b09d6045c6ac8da91cea2434083811187b6258a071c3db1219037e2fc85d513fd027e24e80130012004421284290a3500fe13d815e8067027c06f401b9322265c4588bfd19be38ec01988e1003625ac0a0803f01c502fe06183ae807f38ec01988e1003600fc66f80bf129e044419f832b023a043c3fe411d94be21ca05fc03f1c76268c019873911be37b40da80bf027e21cc03d80b5023a0024223859d0d3612fc45d8521034e13743788332823b337c71d89a30066238401f801b12d6050439c88df1bda06d405f8873023a265472b8689134201c45c08918823b22cc2a58eb30c3e0f8401b41118326260a00dce3b13462ff466f801b007d01c615d8a8f0e91006e37f80330e7234b41a28071129e006c6f6813f036a02fc439807b016a0444223859d0d36069c0d284bf01920ac2088c8b3185a220438d868905ae0c842674071806623843868c45187e2bec08e88fb048a266c2c181cf022214fc0608a5307c23a8a01fce3b00662ff466f8933007e06ac1ee88fb035a)) (q (ReplayFast.packedGroup 6 0x3a0461d403d820604b42318075042a0444031803d029a0d440a7826701061bfc6d58357024e27e46c189e68107018c01e83511552040c0a7814d03d607e40958075022209e4026890f12ca116423185b3058a27a4502864f024d018e081812b08c601d410a81110046018c14b815105ee2b74528887705ea08c437589fb1cea360c4f4403d820604b419d803d05ee106a01ec07502ce00b4081812d067604ac23181110172023c01e8877020a2ba201ec0b9011e01d40b380d302221bfc6d58add052628e401e810101fe1cf42d98118807b040c096833b00ea00b40958463007a08e411782fb010500f637f8075005a040c095811509fa1cf404f8b5107c200f2041c3cd01062efa04fc303060a0bec1ef809e811f059c3a3811100ea00b40698103025609e4026887712ca08b411885b3128e27ec04789e902020f5c4874119844a023c4f3410590ee08c40f1410395560d440828165020609cc081807515560d44082815d08c60f9427e82b7020e04046ad822d05422592081c52f020a153c081839c820b01d4148806305ee0df2081caab06a205743a389e70dfe2aec0888075005a040c486857f01a611642d98d44820703c400a409b8136273a03ac07501730e940638a0480eb1004204807517fa282203ac0b90206098c13380b504d6041437f8074820b3e1c7908f3712c901d606984090e8e0414709853109da01d40e5881c816b0d4403f80b502c1040e081829900c60bdc0aa841a8173060c03480b902060a6205cc1831506155c542806902ae14bc13380b9025a046450240b984c613b4088815d1f0e3c844b2890f05da207421e80b9131a0be4150c3d7128d060e150818305ee105c03182990546098c1bb8707054a0adc1f2418382ae060c096833b0835060e135815707021bfc0c18a0485430e74139c3a5140909ae1358273053205541ba841a84e70cf418b834504e6253449683c714fd09ce19283450812262c1df8a8e84d70174135874714a109ae1a4834704d5044612b82b502220b3414c805d00c629441394111856a04440318297055a09ca112c95f13fa0f0c4c441118542089415a811114090c0627b830083bb041428f402b8df20acc01540a5814a07742e24183864a106a062c57d103a20e45c580a50b8a060c0ee40bf818a02fa052c0a50b8910f652c88290b661b7c29386d90c2631d2052c0a50b850da651a8368840b1bdc102436994be219c1228a54865b095c1b4422188ba082a070c22101c2207a0bac34d023605d404b4315863a01dc16d418f831e051214fc53f0afa039444786dd147e2e220e2c3e10b3105ee32a8abc800f0904003805d038a05ec14f8315041903ce079812b065910ae21589e6885f0ba41d6442b885e10aa21cc23904ae08dc6ba443587de3a8a217c74713d110ae000899a87a302341e8442986fa0d1c109442587b627aa211c067053910861c8845c85c3022c17043cb8ada0f2a20fc4f506d6283a20ec33d04561bea20ac4010806007600e801a871300044d2406d871201b2044c38901110fd61c483f483bb0e240ee441387121d72208c389196d103e1c48a72881b1aac4f444078412084a202c45d05a1100e0008c7088031cf463743ed800224ca091c24102450e3610c81fb161901b654a806c81130e3404440db8712036a020c48f00810e1632d838487d716347ac43e98e820dfa1f3c5bf0e990f962df855887c716fc2ae43df8b7e16a21eac5bf0b450f4e2df855e87a316fc26443cf8b7e13a21e6c5bf09c90f2e2df84cc877b16fc2dd43bb8b7e169a1b5c58706d507e60fc836a8773137c1b543b78b220daa1d8c59706d50e9e2ca836a874b1d2c1b543a38a920daa1cec55506d50e6e2a3836a83e707cc1b543978a8a0daa1cac4b91a7504f611e813c872315441b5438f8e8e0dfa1c4c37f13b21d1c4ea4385864a2e9a1bfc00102390de637f81928123024471042e5887e15341724217821e085a18cc2ff05a50c3615c8eb104ed077e18c830d012d05561a8826702aa2aaa088c11103bd02de0b880b686d706944f943698456248a0fac21306fd01fe0fa807e85df0bbc76e436783ea09ca196c33d15560a941a882f7172a0572183c257064a2c8c17b804685c7178418342e1825a037a163ca93020e153c1ae83630df20d040b6851e850713dc0778a68839b14641af41a58002337a0bdc33d0659053637586f906a207d41fe82f482370ba41d74111808e018c17b4103882e0cec096837c816b04b404b40a187862ff2042c3f7068a2a34074811080970f0c025898a80eb2ff45c58cde80a3040c5498014800b262c03a8004805f003c15581b502f500164d18005140e00ac0288963005e0054025c3db07b224340da8944805f00ac0288963005e003c27b804b140a281c27e808507c20fdc053897d014232f4354871d07660b2405a858d01c502d60d280e2814313dc25c84b51236146c06980f90a5e151c48680a1039e27c2042c4f7075e1c7465e891b01f2038a028c35b14be049402882bb0d4d01d604289a28097005418980c3050500be042802b009619cc338849b140e00bc4b1807502e2038a03ac6730ce200ac24d802f12c6281c00a817b036a0f644a2402f94be2ddc0bd402b86960d3400a4005934600bc03a8671039a00141d983ab067e0f844be84fd134628140538e07006e) (ReplayFast.packedGroup 6 0x14ac47540e3809a0174042c06d11d501fe4fc870d0afa00f4493811f177627343928197043501d60d28a0480bb2a4c0e98a350029015674c812680a30904195403d940a007402e88eb007a2434114896315422a4c028805480bb01744b18231045e2432038c06d12f90176117805c80d30f64503405d921a0174204807517fa01c4025405d8812384402e898d00d225f4076896317fa031c03f8e07006e0f6c1f0890d07b210240268a8f0316106a03fce1100ba26340768963081200f409f890c80d301744c68e110dfe046404281bb140e038c4b1405d80ba24347088d911542297c1cf805580aa0d8a02ec409046202844b1403d88122ff41188963007a01d447583c3131a0f64204804d151e06d4517801505d203f4034870700fd00f6475803d03d6384405381010a9e0f8403f816102ce2afc5c3805d1b9d01d62048bfd07b21024547804d17fa031c46483c3131a05c40a2841b016a0fec1fc897d178203c403a88ea80e300044d1823112c6031c5fe857d02721c3439283d90cf601c4026423198362a8468a8014845f28140008bfd0452258c116c3c9131a0f7468f804c8453000409f8a04844b0aa402641778afe16cc0bb421f85a60132025c04b002905960b280c102cd077610f81dc84431bd415982e483bb183479982350602077210fc68d0d4232f20afc15f009908661a08e9e8423092c10c8b48841728d402641bf8d2a01320c7c4ed037e2c720c5c1b5031e07bc19b814503160aa40b8818d063205b445d85210de210ba104ca931bb60494028836283fb13b40908b7f0a6a2fea0d6c06d11d905a600089a5051a0c7c0da81ad03fa081460181730e3a05a443b807b05b600b40ce4169869a349408d83fb07f233845e0816916d9081618f807d169e08145b680f70769081618f8b4f00fa06d443b816d005a34ac0f8819c83fb00044d28209051a1d04504867b0d361b0c0fe8c0307c205cc73f88c7040906b618f81ac84131d0450483a5063e15cc2c1857d121e27a405b81ad837a0cdc20c86c3045102de0da8a0b035a02dc43b41fd8e1a00044d28aeb074907e61e3804c83cb0f1c4c641cb83f61a1458681ca83c700044d281d198de28220e5c281088a096c11041c3846a01320dfcda51055004e00980090022109a0c4cddb15263e1c0c1c40b06c503ae09080e50a6a03aa0bdcc29181d05de6b482ec82d708f402641638e8e23aa0acc18911c1055e52f81d0813f102451a80c702ae297c04f82451c6d027e52f84fd06c60db404f4157946a0eec60d8c8b02a9027e0878517013d055617d830507a9054e4b2812b8256258a0a8c79d0099053e33781fe829b194c18b82a7047a0a8c0128288826b0fcc20884131b5d049e2098371024e0dba097c13102ed04b618f804c81bf0ef404581e50386037a095c7470002253a093cd0b0821047e386853d0afa087c097411984f21cf4023411588b2276c29684f3023e103a088c1611866058a047c231011d01ae2a5806a820b0d3c2ff88ec82070a3c47640f3808e25fa077c4f70269034e1cb841e819706fc1e540c381de0d8204dc21516b1023e2f0817a810708ac0fe816a80eb14fc0448d9480c70954140404d928a251c3a383ec809324a452f8aa1009a01cc1b14047871209cc041892900c6011c03a81e704a62b3461f89fb05220a4c11f804915f627a41f180d31532026a041c929011e0e240418062816b0f0c20d83f71319020e2018a0912ca028c2018a0912ca099c1ed841b066e243a031c38900c601d4041840312ca0fdc05a898c81072594041898d080602d205ec96507b2282205ac3c31411028e1fb809987862632041c92313ae231a031c929017a24a41c48c3f009a08e44a3834f00c61b9c57d80c31672020c4c6406380ea23b44948389187e14d412089fb042a011c19e8d1b07060bdc08b80631f8e273a047c929153e0e22041c3c50131011e115892904ae01d45028237010610e418d8965000226941968307113e0ab414d8047131a273c202838307c2314422e89fb0196082c38986ad074a16cc1e98737024e22544f4840d143a0842041c929140a08dc115825701060cf416e8e01064e0a6c1aa804c810724a4502823704ae01d400089a5060e0c9414d8e69045617a422e82d104a101d6494803d071101a602e8e5e807b020c034803d0e8e2732034c6ff00ea0444034865d1b3204a42ab81e71009020e0418075007a273c051808f1e41028e041803d139e01a4081812d067626f417b83771f8d020e13c8075010601344b2890f1d7e020c01e89cf00ea028c0b6887701e600b42a680b51b4e11ba079c0750106243c13c804d007a273c0348bcf01e6040e555835102b903ce4f484ed04f201d4041804d12ca045c05c81530b660bb46a18528814701d401e89cf011f08241c28a04810700f44e7806901e604ac4b28aab06a2057407880c3121e0f044c683f7158100f62318075042a044413c8103022e04ac096833b007a14bc0ac8083009a11644b28f2913f6018c4f483a3014621dc1168ae9128e078c047815a8147020c03a823b128e00f408882150206045c297812b1e5227ec03189e9074609e4026896508b2056c502808f9056212405187411411020e081812b00ea1d1c041824304620052041c103007a1d1c088854f0a5e045c03a821513f2279c031c459177a))) (q (q (ReplayFast.packedGroup 6 0x263202fc38f0002268c114873d140e337c2be870d119226dc0c381370352017c2978557139a036c2d9883b112a019202fc38f0002268c11482330e7a281c66f857d03d62d1404581170b6614c40c7804b0862017c4e6408b80020e3c4d181eb1bde012a034c001071e268c052812b045208cc0f58069054e0f84045800119be009402c838f13460294095873d119226dc0c38557139a036c44a8ed8811702940958069011602341c78001134608a4119873d140e07ac788804b03ea03c4131898c80d30e3c00089a30e7a01a2052c001071e268c01284fd0e7a0172032ce9b014901661c78059041227e202cc05903660e742ab852f004a13f4000838f026e04ac46489cd13f208a418684590b660bac4148a471072225c39e8a070e1a15f474d800d014901661bf80a7004a13f4000838f13f204a437686eb0dce1cf45fe8157025607d41ec83db131a08cc0f5805900960594078806501a1029e0008cdf004a0e3c27e80a7061a27e2053c02503ba15f41c7870d09fa000409b8f13139a061c464863309da16cc22c86171ac20b7c359882910720034062406f871e27e2026c38f140d009601281dc808b0e3c0c34025871e00942a789e6804b00940d2402b871e279a012c0011c261c841c78d7f026e011405383e1009a09641c782c702560f64156802b004a032c1ed80430466050473f8cbc809b0f84390838f1afe0ab406f804d12fa0fbc4c68025804a0b1c0954025871e0f641ed823303d600941f5859d083632f40b0823c809b0e3c0c385eb1d6e27343908d7f055a01bc163812b0b66013441d82a507b60f0c119898d03d608da026c5370b8a071c17080b507b208fa022c721071e35fc156806f030e26dc46489f904ee079c0228233015a112c21f89cd0a6e1164026815b022e02ac08840ad84ee0e3c05689cd025208840ea86510dd60a6423e848301660f3a056c38f119226dc0c385b30a6e01344ed84eb164a147c055c10701ea012c095404d8c66185c35786b308b214dc2d9870d105620bc4148a47101220e444b8b970b8a170c00684d3081e13cc0c08564808b09dc1c7810103d636a40b38117008a00942ce858d197a177c056812b01560f6402640ab830e10b421f89cd0c6614dc22c882d02b5009608080250a4501be2b982ab004a160c1194025820207ac6d481670a3a2a6c01286eb14c611ec037808b016202ac077819f03922d32156c38f00790aae2b985830a460aa6080823283e70e9c11941c183e608ca068c1711a4a0bc41d980d1044a070413142338466243a040ccc702860d2c040842f00fe046213dc1bf04f50a9e03f841a854b28ac4248c530d023682119c38f121907de1c783910736108415c41f1848e07ec13b800b029e09b20a5c38f1e6d00261ec83c3071e23b44c681eb036a07dc790823310ee01ec0ce817303e20024076814a84670d340b88043033a01e403e82e90466300a0fbc1b51e422ecc0fb42a3846e0d141b342a187a21b5a0afc1c302bd043e087828d0dee095a07dc34301f6095a148c3d9025507360e6860a84d715f468b4259931a07d61e183c7003604aa0c9c00f069207d20c3c03d124d027e00d887680670e4c019401b813e000400d873d02af006c3a3805c81c719445a440c1917609ac290409f813e082c0ab810f01820d8a04fc73d0002027c06080e31c71027e546809e82b3073c0498cb117b9027e27e81a5131a2a740ac809f06b60db452f82c706c60a4437c810f066a073c0c3887b04b214bc38985830869056654e8001034a05644c682a1067a064a150c159131a0de41af810f01f60ce2135c26b06c20304180425184a2182214cc4b50972146a14bca0503bb00045fe404d83ba01320c5c18b009905a60b4804c840b081402640b7816e013204fc09f009905360a6804c8527117c026429186d20132146cf3300990a2618a804c83a7074c0264217842e0132017c02f0099077e0ef804c827b04f40264003800601320dec1bd00990a16146804c85030a1402641f183e201320a5c14b009909ae567804c815302a402640af815e0132021c043009907de0fb804c83330664026405980b20132131cbc1009906d60da804c84af2da40264251918a0132126c925009909265f6804c82f30aec0bc424599a60132121cabf009908fe185804c847b0bfc026423b935a013211ccbe7009908de17c804c846b2edc026423385e60132118cbe5009908be3dc804c80f301e4026407780ee013210dc2c90099083e167804c83f30b2c02641bb858201320cbc2c3009905fe187804c82c30abc02641458d1a013203dc07b0099050e155804c827f0c5c026413985760932093c2d90099049616b804c80fb01f4026411f8d42013208cc2d5009903f616d804c81db1a2402640e984760132071c23300990306122804c810b0924026407f863a013202eca0513ce26dc4648a0700ea007402e807f12fa082404240ad815a306c092836280ff017450286ff067a030466981f913190176502805d12fa1bfc060807f131903061fb8ae7151a3ab407480c1028501fe1e383c9009a326c486405d940a01fc4c680e311d601740fc40e3936e2324036407f936e2324076807f01c503b65468ead005a26dc46480e306ca27e4386857d007a249c15d811f177609344e68725041e220c44488291096394412382bf02fe) (ReplayFast.packedGroup 6 0x44404f8025032a008c10281e100ae054c08c892904860f9c04c82a9004a065410382e9015601e40ac823b033904660a98023032a0aa40a3802504f202dc50283c3015604b44c680b3980605640b081f50232093403d824e813f00342154091812230444764091804a31ba02cc07905d10036006800117fa016202bc05711dd0166000811d03a20036102802300de1c342be8059001a006c0958223013e14fc072839917860a7c228810d0252086c048409f82220094006c37f013e23b4102826b040a027c476872107ce08240068a950309003604f805900de18c40068153056207c2006c06f00b218c4059862d013e23b427e8205081a00320c2c21102a6008c57d820b0309086e102870d00de19fc2198ce68423081404f88ed0a7e23344dd80590afa1c3427e806f044610345e18c63053e114421980918cfa225404885b31d3508264dd88cd013e23b44bf806d0409027e000809f1349016627e80590409027e10287210046027c0a9800907cd053e0a7823e840f03d40d0807d00f605c40b98c0303ea21da0eac07d03a9081605c837e805f1bc427a802e80d70c0403541fd80362bec105807283eb1c6c01741ef961e06ac07a8523034201ec0b8830883ab36fc0ea41b981f2042c43d41ad803601220aec0f902b901d60d582350e3a1c6c03e8c0280b3011402c8075137623344f481ad01e5024629f857d0e1a081c228878d1076225404881b882ef073c0bb41ed812e023611283aa80eb01640008023013e054c08e8009030d0166000811d00b2061a011c08d004601d2046c08d00460e9206ec7430099008e06e83dd00460a5a06ec1ed004600040f7872101ba01720f7cbfd1409008e0f783dd03de0e3c0f6802301ba27a2011c1ef0e1a01bc340802319f204420f8c18515f507be000811d00b31d04026402380b2008c1f483dd0099008e1c781ed00020474334802283db054c1ec81ec802b042c07c801483db00040268bfd0805062e1ec804c818301a40c88447018105161b18a5f028905be0c583aa82bb042c43b4139815632f2014c07f047e05fc0b7817503da0672011c19501fe0d747568363068204e4011802902ba03d40ce856b169901360268a0881d7067c075410981ee0424181400f801e305a0f6c07b10ed07ae4bf838f12f907a6466815312fe07744f441e584c201ca0f0c01b013e23b20aac19d075e12ec03d831107a901de03c80f5033a05cc0b883d5047201dc0a18154829f05bc0a741ab869606aa0efc173032e068c174821b07550776072808919d501be03789fa828f064403e80f48237046c0b7809681d7066404b40bb82de0eba03bc077097212bc05d80fc813b021408f828880af0094504401982422e743ec8b4b0fa6287450a832f13a227f46a4881f028e085400c809d157a015c4f5877109da2d4c25481e8807f0394276812103fa2ef4075883315c21f3c3ed8437103e0dbc3fa82e70f4a00fa0eac07900f60ba4124887b069a05c408d41d382e221ea0e4c331065e263c1968980838f07ec20e41bd931a0dcc08841b583ca28220cbc0790345053e0d181970755018e1238255029e018a0d9c4590a7611c2033c48308fa019c1e741ab828600bc0b983b2835319d435e409b943a335c04d845081c70214071404382e2010a067c6fb019e0eba01cc1fb04aa091c1c7820103fe09d417e86bd0cde00e20cec19d0465068e0d182328343068411941a7876208ca0cfc1e1046501e603c82328337066c119407b80f608ca085c10b046504260848232833307bc119419583d608ca07cc0f9046503de07b823281ff03fc119407d80fa08ca0c8c59d046505ce0b98232831f0644119418d832a08ca0b7c16f0465062e0c6823282e305c411941159f4e04520c0c38b035503a62c080e882ef14c40bb400b8e0a002a044c535011102060e1808082d309540f8416783860942061c6f9018503861cc80e0800f193c0034133807a04ca0b2c71d0c0100be1a5802e825f04bc147415b83f60842041c3450105032e2ef80ca82b30e3c79540178c9a005a0a5c38f0d09051600d8198828305ac5be413b939e0e3c4e64129919a0e3c464411191da0e3c475410d93760e3c4db40d38b360a4a020c491008102a60698397087e0ee43268e0d164e004c02086f50151040673f823281eb069c11940f187ba027e0e98a930416027a006c3c307b20034142898c801b14fc4fd8223026e09e408288cd1376118c386857d07860f641ed8207053e11444c6812d046619ec33e867f107622540da81bd040a00346018169037225bc13840ef82762a32074c4ab09422212004c1370012052a06fc6850719037611983c7126d036e35f823281ab054c1ed82330b1a02da02ac5830b6614e41c9812102b200dc6c480dd01aa0fcc41c8845144a1dac02a40b78466054c1e180b703162632068c3db02a5032e0a2828c816f0f6c11983c3016e2632062c2ef05423b7205ac3c302a502ce75b838f139e18d44fd40b18c662732056c34503d902ae2c6823281530edc59a40a793d624ac477898101ca08743c48d41103d02961ed8a088143077c074821e811b0e3c1c4408b81d202a2034c10d0465019617483aa80bf01144944059940a00961c78001004a01644d180a502561cf4503806907b200041c789a3045208cc0f5805f012e08fc20d83f90142)) (q (ReplayFast.packedGroup 6 0x20c4e788ed00a609e40828001081a27a429e857d045604e41ed80d9010e300c048807d00321e343d68149022e09f41c38253013a030425980d70611027605980a10c5a3be203bc3f7068a08bc59c80bb023605c411f8077013a044a062c2a30131020e0418a08815b031404280d48107054c1ec80cf0de2026404d822b027202b404180870232300a067c09b02a603e41c483c3131a0fdc09c822b0002033a07cc345013100b607e802d02e2044a06cc34507ee0402011c0ff004501fe03f841b05d201e411d819681370e2404d80b881af05c40d1401b80f6006a03fc07f05d2053a04dc4030712026c00089e9141225fc06b8a091376233403681b501de23b206bc00113d226ec466806d03c1026e0a9809b013e2822014c20700b2021c1ea807d024e03f40ce83a9028600a202cc71d02e6055402c819c813f0024502409b941200044f4857d03d223b2039c14507a9018e21382be80af02dc08c403980ae027a01ac17303be00c60cc819f05d207b200dc0d7006a03f2000c37f00021cf400d4001803600740008247023a0e3c09c828b0e1205a40ff800b0306126c337806301b200c4199810e8003006c000804d00720a42002cc291301000600d803900e60134000812b071e0f0c0024073823a091c09c8129027a0a2c15f4039823a0e3c01c8add0516052c0c1809a803726ec201801a808301cc01e401b86fe282402083d900350106502801b141205e40ad8135027201ec059816d07860f6c4c680f90122019200dc13900360e3c095811d048e00e456e833d02960a2c0c186fa80730dfc08e828b02d201bc01c401b9412006c0208152830708ac09c820103fe09940d4400d85c6003204ec09d0019018e031800c81c7038c006409b838e003200cc09b0019005600a8018807f005401f4017802e0032065c0cb001902a6054800c807300e400640ef81de00320a0c14100190206040800c82f707dc006404f809e00320bcc27b001905be0e6800c82d305a40064085810a0032028c051001905ae0b5800c829b05340064087810e00320b3c189001904f609e800c82c30a34006415f82ce00320adc1c300190566122800c82a3056c00640c381860032047c08f0019001e003800c8247048c006414b850600320a3c1b7001905161ca800c827307ec006413783620032001c003001904d60ed800c825309b40064121857a003208fc15f0019047612a800c823309bc006410f9e2a003206cc0d9001902be057800c80b7016c0064027804e0032010c02100190436205800c807700ec006410b86f6003207dcbd7001903b6243800c81c3376c00640df8b56003206bc15100190356305800c81a7092c00640c588860032060c449001902de08f800c8167181c00640a18c1a003204fc60f0019025e2f0800c8117177c006407b837e0032039c64f001901be120800c80af10ec0064055887e0032024c6510019010600680db067a0f74122401b801a054c00d81e111da03bc0da4023801a2a4c0c1401b94120dfc00d8153001a008c02080491bb601ca024c3dd001a086407d825710ee043c750836b010d0106017897e8047003401b8069004607cc0e081a1078e263419f8171050d00de0068069043203ec12b887701963a84060806e804701a44bf8279140a008c681898c804700340ed81fb00820a0419f8361081605e40e580df1806052c12d80c48037003409b81fb02a624a41138b31048233b4134835f03ca11da00ac5eb001b0dfc00689bb0e7a00344dd8023003604ac02489be801b0034215837f002a1cf4011803703fa01ec0a94015806e008c1bf81fd02a6015c00a4037801a00dc00a802313d2006c09583db1c9500de01b815306fe015439e807b802a0f6c026405787b6074202ac03702a6078c024c3db002900de011801b12fe07840248393040a01545048d03006e26341f082170e320cfc60385e701a6092418981611805015601181e1003601241028015005f233402a401586fe0434200804d005e015c011808b002a027c0fe815307862634204809f04f204dc011807b000a0e3c04b407b87ee01ec37f801e812f008c0fe8a0501aa056403dc3f70462025a00ac00d085600bc01181fd02a60f0c4c6802303fa102400a8005071e03540ac401580460fdc1188091012e0e3c51c807b04be005204bc091140a02cc096815d02860eac0c78124811700bc02280468097085403c80fc805f015c09b82050046027c02581ad02a602dc4c08a0912563a1c0bd8023027e075411a81b9005e067c0cc8419012e089404581d3075500be011813f046a00bc20d819d12060fec0b883a101420c0a05bc023013e012c0d68153008a061c02f8099025a01d40ae8065033e0664048809705d205641128173075501960968207016603b40b0812500f2063403240b3840e051c037c0ab1805012e026809f0046035c20481af069e04a41e1898d01660e3c025802300ae0f0c204838f000a024403d802302c21c6c1cc8205006e01bc1f086ad1d2e0eb2059c279004602dc5028191015604b405940d782a601a40a2404b821603e40254091833e066411f82e9012e08940b7812480f70e3c011802f028e04e2037c399040a1c340378539006e048463a889d0f9e1dac3ed80e101ae3a6409a402f804607bc0d080f50a9605c403d827f06a600bc29040578122) (ReplayFast.packedGroup 6 0x1bf800100060372000c003034a0004002833d02b20f74000802d0009000e00180250006059c0024003800e391c00140078002001400180130e420014000840901b6055a001c1d1000a000401688ed039e000c4e7854306ca03cc38685830126002c41c40018172003c003800903d6009400280ef131a000412e85b30b8e38ca004c001001e001c3198409035e097408883931a25001e0048001000a017c091806f0006061c0208007001a035407d8309020e01441a0816e8013061c02f81eb000a013c0768253037900160048025000900260028009018d003e001813a8013001439e800100060014004812b071e102402288eb139a02c400084590b66150c022805307320e3c4db88c906ca013430b870d0d661abc005878b10062e5c0d980e9022a291c44b8af501ce0f0c1fa400b800211642d9882910a6296422b852d1dc22bd2004c001000a0e3c0018132800b02e46378a0902a60f645028a0902a600240008a05025a01ec0028003139e14f4504857d02a613f41ed83c3131a002c048800f07ee0d1406c8231180601f403b80fd024a1b9c1d4808502b60a540ce8a2310ed003e00088ed0006273c49480530122054c27e840d12fe106c0c0804b05d1002e001803d064a002a002cc6f000a28240a989e907b2281404c807b012202040ae8064801705ac01e80410035001605281528007001439e8002800b28143a080038006031c504800b000a000c1d2805c8017000c0548a048007002c0128003001e23bc0088d1913d50046008800a801f0004005838f002a04ac0f3800f00b900561ed800280230124145800f8042152c02a8049071e019c6cc8bcb1735002e504800b000603c4068400b9412002c001800f002223b44f48929006625fc009c33d07ba0562008c00f0016000c4768929002225fc1ee81fc802326ec017400f801608b4001400b9412001606880038006009400180c70002000c1c7800503ce002c02e4005809a00141488002801701241c780550a9600840858067011e01842478491032201aa002c04d000604ac00281990026004417b80010dfe007c04140058002000c0028049001609e400986ff002a0fdc17b83fd07fe01e400b800f189e084c1c186f7069202b408940178002067407a856b019205f40668073080e0e0a00ac0010dfe106c0bf8193002a005c0ce800f0226084c6c580e2802f000420d817f06520324214401583f2083c01d4013800600141c7802b022223244db807080170114001400580920e3c02a854b000a00840058066800b079c000400384e6000c01181531412027c001c00500062824476802d1d2226ec466806c80232a2c09f816b05360c8c13382f701d6090a001c047017a001427e800307ee036411880871806024403b86ef01be0f9a001c001000a23b429f815301ca28242be84fd020625fc00989290006021c048807f07aa004410a815b010a114443b87d302e216641f083ab0376106a008c01707cd000e000853f01ca28242be84fd0e3a05cc00881ab006201640018215010a114443b87d3038a02fa001c01102e613f4014819b000601ec1f340038e3a03f40018417075d004e545813f02d6002c03a80af18061c740b9801307f20232009c00115160834211829d02ea018443b4011806a024403f4005800a27a2005c16b151602dc01c400580aa0014034800b0a4206440558c03006e06d400080690016036c19f81d900b5002e27b80c2800b28240a9800507b2025c02a815b023e028405580350131001602a815d07b200140c880ab010e300c045814707cd001629086eb0a4222ec37a86f109ea0c040b080cb016e0252000c019003a006439e8019000a0e3c000805c800b006408e82470e1205ec0958005004a002c1ed817711dd002e002800108490016002800b06fe006408e8add027230fc57d80e10022034c084801480170064123811d000204e400e8709002600fc75881ff001612443378026807f004c00c801d023a031c0008247190e1c22009c0190256062c00c801d000a04ac02b8013181e0f0c026401380320474123870902720fdc06c82310026002a002c005007e0064123811d000204e40708137002201bc0698062807f00141bf801902a2091c08e813901c21c240088303002b109c0054011868603dc1ae4005803200740088005018d00460128018800b00140268291003100160028019000200740a68120800b00640958001000a0044088812f07b216cc05340118022118c00c801d0262058c00c811d048e0074384852f04f204ac09c80e507b223444c081c911fe077404485c1002a2a5c1f8857b06b2080c0eb803e802300641c7800113cd001600c812b023a04e402b80ad0022303c088812f07860012008c019023a04e4008834d06960c24213809c8023006412381390136010c0b280108137006408e813901361c6c38e815f00260c2404ec14104e9026e00c824703560c82041c3c3181d006620a8a090032026c19e815907ba00b661f8afb01ee043200cc38918de28240a983d9071228240a9809b018a026c0a98a090146054c50483db141200040a9809b003202640e080d90462021c60181a700fa068c0a7802d040d00661c4801901360a8c023c98d016a282200cc1530712026c50483c3131a0fdc1188345008e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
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
  intro h30 h43 h56 h58 h60 h63 h64 h92 h122 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3651,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z810,(R Z4159 u60 60),Z810,Z810⟩,Z1590,Z2579⟩,⟨⟨(R Z296 u69 69),Z3868,(R Z296 u69 69),(R Z296 u69 69)⟩,Z989,Z1867,Z2771⟩,⟨⟨Z479,Z3968,Z479,Z479⟩,Z1177,Z2126,(R u121 Z3040 121)⟩,⟨⟨(R u30 Z655 30),Z4048,(R u30 Z655 30),(R u30 Z655 30)⟩,(R Z1390 u92 92),Z2343,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R u65 Z63 65),(R u65 Z63 65)⟩,Z878,(R u37 (R u1 Z1672 1) 37),Z2641⟩,⟨⟨(R u7 Z341 7),Z3898,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1021 u92 92),(R u37 Z1906 37),Z2798⟩,⟨⟨(R u43 Z503 43),Z3992,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1224,(R Z2168 u122 122),Z3158⟩,⟨⟨(R Z701 u94 94),Z4074,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1487,Z2375,Z3483⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z905,Z1753,Z2678⟩,⟨⟨(R u65 Z415 65),Z3925,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1103,(R u37 (R u7 Z1962 7) 37),(R Z2858 u127 127)⟩,⟨⟨Z554,Z4011,Z554,Z554⟩,(R u121 Z1270 121),Z2238,(R u128 Z3305 128)⟩,⟨⟨(R u71 Z748 71),Z4100,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u30 Z1506 30),Z2439,Z3550⟩⟩,⟨⟨⟨Z183,Z3801,Z183,Z183⟩,Z944,(R Z1817 u107 107),Z2696⟩,⟨⟨Z454,Z3945,Z454,Z454⟩,(R u7 Z1139 7),Z2055,(R u57 Z2927 57)⟩,⟨⟨(R Z595 u92 92),Z4029,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1339 u94 94) u122 122),Z2276,Z3327⟩,⟨⟨Z787,Z4133,Z787,Z787⟩,Z1553,(R u121 Z2523 121),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z4165 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1606,(R Z2589 u122 122)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3876,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z994,(R u37 (R Z1888 u5 5) 37),Z2783⟩,⟨⟨Z483,Z3974,Z483,Z483⟩,Z1199,(R Z2141 u58 58),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z674,Z4059,Z674,Z674⟩,Z1395,Z2359,Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,Z884,(R u101 (R u65 Z1703 65) 101),Z2645⟩,⟨⟨Z360,Z3904,Z360,Z360⟩,Z1051,(R u37 Z1910 37),Z2803⟩,⟨⟨Z520,(R Z3996 u60 60),Z520,Z520⟩,Z1232,(R (R u43 Z2193 43) u59 59),(R u128 Z3198 128)⟩,⟨⟨Z705,Z4080,Z705,Z705⟩,Z1493,Z2379,Z3505⟩⟩,⟨⟨⟨Z156,Z3776,Z156,Z156⟩,Z909,Z1757,Z2683⟩,⟨⟨(R u65 Z424 65),(R Z3931 u56 56),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1112,(R u101 (R u71 Z1988 71) 101),(R u128 Z2894 128)⟩,⟨⟨Z570,Z4015,Z570,Z570⟩,(R u121 Z1277 121),Z2262,(R u128 Z3309 128)⟩,⟨⟨Z768,Z4108,Z768,Z768⟩,(R u30 Z1510 30),(R Z2460 u64 64),Z3566⟩⟩,⟨⟨⟨Z187,Z3824,Z187,Z187⟩,Z952,Z1824,(R u37 Z2706 37)⟩,⟨⟨Z459,Z3953,Z459,Z459⟩,(R u7 Z1148 7),Z2061,(R u121 Z2936 121)⟩,⟨⟨Z599,Z4034,Z599,Z599⟩,Z1349,(R u101 Z2310 101),Z3337⟩,⟨⟨Z795,(R Z4137 u60 60),Z795,Z795⟩,(R u63 Z1560 63),Z2537,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z849 65),(R u30 Z1618 30),Z2594⟩,⟨⟨(R u71 Z328 71),Z3880,(R u71 Z328 71),(R u71 Z328 71)⟩,Z999,(R u101 Z1892 101),Z2790⟩,⟨⟨Z488,Z3978,Z488,Z488⟩,Z1212,Z2148,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z683,Z4065,Z683,Z683⟩,Z1400,Z2366,Z3436⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,Z894,Z1726,Z2651⟩,⟨⟨(R u71 Z366 71),Z3909,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1060,(R u101 Z1934 101),(R u63 Z2821 63)⟩,⟨⟨(R Z541 u107 107),Z4001,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u57 Z1242 57),(R u43 Z2224 43),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u7 Z722 7),Z4090,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1497 u94 94),(R u63 Z2385 63),Z3512⟩⟩,⟨⟨⟨Z160,Z3783,Z160,Z160⟩,Z915,Z1761,Z2687⟩,⟨⟨Z436,Z3935,Z436,Z436⟩,Z1121,Z2011,(R u128 Z2902 128)⟩,⟨⟨Z574,Z4020,Z574,Z574⟩,Z1290,Z2266,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨Z772,Z4112,Z772,Z772⟩,(R u30 Z1514 30),Z2483,Z3572⟩⟩,⟨⟨⟨Z191,Z3835,Z191,Z191⟩,Z964,Z1842,(R u101 Z2734 101)⟩,⟨⟨Z467,Z3960,Z467,Z467⟩,(R u71 Z1163 71),(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨⟨Z631,Z4038,Z631,Z631⟩,(R Z1366 u59 59),Z2325,Z3352⟩,⟨⟨Z799,(R Z4149 u56 56),Z799,Z799⟩,(R u63 Z1571 63),Z2554,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3691,(R u1 Z38 1),(R u1 Z38 1)⟩,Z868,(R u128 Z1642 128),(R Z2616 u59 59)⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,(R Z1017 u92 92),(R u101 Z1899 101),Z2794⟩,⟨⟨Z496,Z3984,Z496,Z496⟩,Z1220,Z2158,(R u121 Z3138 121)⟩,⟨⟨Z693,Z4069,Z693,Z693⟩,Z1408,Z2371,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3758,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z901,Z1749,Z2674⟩,⟨⟨(R u71 Z370 71),Z3915,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1075 u69 69),(R u101 Z1939 101),Z2839⟩,⟨⟨Z547,Z4005,Z547,Z547⟩,(R u57 Z1250 57),(R u43 Z2230 43),(R u128 Z3301 128)⟩,⟨⟨(R u71 Z739 71),(R Z4096 u56 56),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u30 Z1502 30),(R Z2432 u127 127),Z3530⟩⟩,⟨⟨⟨Z178,Z3789,Z178,Z178⟩,Z922,(R u43 Z1773 43),Z2691⟩,⟨⟨Z444,Z3941,Z444,Z444⟩,(R Z1127 u94 94),(R Z2034 u56 56),(R u57 Z2923 57)⟩,⟨⟨Z581,Z4024,Z581,Z581⟩,(R Z1312 u58 58),(R Z2270 u107 107),Z3319⟩,⟨⟨Z777,(R Z4126 u60 60),Z777,Z777⟩,(R u30 Z1518 30),(R u57 Z2497 57),Z3578⟩⟩,⟨⟨⟨Z287,Z3841,Z287,Z287⟩,Z970,Z1854,Z2748⟩,⟨⟨Z473,Z3964,Z473,Z473⟩,(R u71 Z1171 71),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨Z644,Z4044,Z644,Z644⟩,Z1385,Z2333,Z3384⟩,⟨⟨Z803,(R Z4154 u56 56),Z803,Z803⟩,Z1581,(R Z2565 u58 58),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z4160,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1591,Z2580⟩,⟨⟨(R Z298 u69 69),Z3873,(R Z298 u69 69),(R Z298 u69 69)⟩,Z991,Z1868,Z2772⟩,⟨⟨Z480,Z3970,Z480,Z480⟩,Z1182,Z2135,(R (R Z3050 u107 107) u127 127)⟩,⟨⟨(R u30 Z664 30),Z4050,(R u30 Z664 30),(R u30 Z664 30)⟩,(R Z1391 u92 92),Z2345,Z3392⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,(R u65 Z64 65),(R u65 Z64 65)⟩,Z879,(R u37 (R u1 Z1677 1) 37),Z2642⟩,⟨⟨(R u7 Z342 7),Z3900,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1022 u92 92),(R u37 Z1907 37),Z2799⟩,⟨⟨(R u43 Z509 43),Z3993,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1225,(R Z2169 u122 122),(R u30 Z3178 30)⟩,⟨⟨(R Z702 u94 94),(R Z4075 u56 56),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1488,Z2376,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z906,Z1754,Z2680⟩,⟨⟨(R u65 Z418 65),Z3926,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1105,(R u37 (R u7 Z1971 7) 37),(R u128 Z2887 128)⟩,⟨⟨Z558,Z4012,Z558,Z558⟩,(R u121 Z1271 121),Z2241,(R u128 Z3306 128)⟩,⟨⟨(R u71 Z749 71),Z4103,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u30 Z1507 30),(R Z2456 u64 64),Z3551⟩⟩,⟨⟨⟨Z184,Z3820,Z184,Z184⟩,Z945,Z1818,Z2697⟩,⟨⟨Z455,Z3947,Z455,Z455⟩,(R u7 Z1143 7),Z2056,(R u57 Z2928 57)⟩,⟨⟨(R Z596 u92 92),(R Z4030 u56 56),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u37 Z2287 37),Z3328⟩,⟨⟨Z788,Z4134,Z788,Z788⟩,Z1554,(R u121 Z2525 121),Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z843 65),(R u30 Z1607 30),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z320 71),Z3877,(R u71 Z320 71),(R u71 Z320 71)⟩,Z995,(R u101 Z1889 101),Z2784⟩,⟨⟨Z484,Z3975,Z484,Z484⟩,(R Z1205 u56 56),(R Z2143 u58 58),Z3105⟩,⟨⟨Z679,(R Z4061 u56 56),Z679,Z679⟩,Z1396,Z2361,Z3432⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R u65 Z68 65),(R u65 Z68 65)⟩,Z887,(R u101 (R u65 Z1704 65) 101),Z2646⟩,⟨⟨(R u71 Z361 71),Z3905,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1054,(R u37 Z1911 37),Z2805⟩,⟨⟨Z522,Z3997,Z522,Z522⟩,Z1233,(R (R u43 Z2194 43) u59 59),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u7 Z710 7),Z4084,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1494 u94 94),Z2381,Z3508⟩⟩,⟨⟨⟨Z157,Z3778,Z157,Z157⟩,Z910,Z1758,Z2684⟩,⟨⟨(R u65 Z428 65),(R Z3932 u56 56),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1114,(R u101 (R u71 Z1997 71) 101),(R u128 Z2896 128)⟩,⟨⟨Z571,Z4017,Z571,Z571⟩,(R u121 Z1279 121),Z2263,(R u128 Z3310 128)⟩,⟨⟨Z769,Z4109,Z769,Z769⟩,(R u30 Z1511 30),(R Z2461 u64 64),Z3568⟩⟩,⟨⟨⟨Z188,Z3825,Z188,Z188⟩,Z956,Z1825,(R u37 Z2716 37)⟩,⟨⟨Z460,(R Z3956 u56 56),Z460,Z460⟩,(R u7 Z1149 7),Z2064,(R u121 Z2937 121)⟩,⟨⟨(R Z621 u5 5),Z4035,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1363 u59 59),(R u101 Z2311 101),Z3339⟩,⟨⟨Z796,Z4138,Z796,Z796⟩,(R u63 Z1562 63),Z2541,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,Z859,(R u30 Z1620 30),Z2606⟩,⟨⟨(R u71 Z330 71),Z3881,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1000,(R u101 Z1895 101),Z2791⟩,⟨⟨Z490,Z3980,Z490,Z490⟩,Z1213,Z2152,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z685,Z4066,Z685,Z685⟩,Z1402,Z2367,Z3437⟩⟩,⟨⟨⟨Z87,Z3724,Z87,Z87⟩,Z895,Z1729,Z2657⟩,⟨⟨(R u71 Z367 71),Z3910,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1064,(R u101 Z1936 101),(R u63 Z2824 63)⟩,⟨⟨(R Z544 u107 107),Z4002,(R Z544 u107 107),(R Z544 u107 107)⟩,(R u57 Z1244 57),(R u43 Z2225 43),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4092,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1498 u94 94),(R u63 (R u43 Z2388 43) 63),Z3514⟩⟩,⟨⟨⟨Z161,Z3784,Z161,Z161⟩,Z917,Z1762,Z2688⟩,⟨⟨Z440,Z3936,Z440,Z440⟩,(R Z1123 u94 94),Z2022,(R u128 Z2903 128)⟩,⟨⟨Z576,Z4021,Z576,Z576⟩,(R u30 Z1293 30),Z2267,(R u128 (R Z3315 u127 127) 128)⟩,⟨⟨Z773,Z4118,Z773,Z773⟩,(R u30 Z1515 30),Z2488,Z3574⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3837,(R Z270 u5 5),(R Z270 u5 5)⟩,Z966,Z1843,(R u101 Z2736 101)⟩,⟨⟨Z469,Z3961,Z469,Z469⟩,(R u71 Z1165 71),(R u57 (R u43 Z2076 43) 57),(R u121 Z2941 121)⟩,⟨⟨Z635,Z4040,Z635,Z635⟩,(R Z1367 u59 59),Z2329,Z3359⟩,⟨⟨Z800,(R Z4150 u60 60),Z800,Z800⟩,(R u63 Z1572 63),Z2560,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,Z873,(R (R Z1653 u92 92) u94 94),(R Z2618 u59 59)⟩,⟨⟨(R u7 Z338 7),Z3885,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1018 u92 92),(R u101 Z1901 101),Z2795⟩,⟨⟨(R u43 Z497 43),Z3986,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1221,(R Z2164 u122 122),(R u121 Z3149 121)⟩,⟨⟨Z696,Z4070,Z696,Z696⟩,Z1411,Z2372,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z902,Z1750,Z2675⟩,⟨⟨Z386,Z3916,Z386,Z386⟩,Z1076,(R u101 Z1940 101),(R Z2853 u127 127)⟩,⟨⟨Z548,Z4007,Z548,Z548⟩,(R u57 Z1251 57),(R u43 Z2232 43),(R u128 Z3302 128)⟩,⟨⟨(R u71 Z742 71),(R Z4097 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u30 Z1503 30),(R (R Z2433 u107 107) u127 127),Z3545⟩⟩,⟨⟨⟨Z179,Z3791,Z179,Z179⟩,Z924,Z1788,Z2692⟩,⟨⟨Z450,Z3942,Z450,Z450⟩,(R Z1128 u94 94),Z2049,(R u57 Z2924 57)⟩,⟨⟨Z590,Z4025,Z590,Z590⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2271 u107 107),Z3321⟩,⟨⟨Z778,(R Z4127 u60 60),Z778,Z778⟩,(R u30 Z1519 30),(R u57 Z2503 57),Z3579⟩⟩,⟨⟨⟨Z290,Z3854,Z290,Z290⟩,Z973,Z1860,Z2753⟩,⟨⟨Z476,Z3965,Z476,Z476⟩,(R u71 Z1172 71),(R Z2112 u107 107),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z647 u69 69),Z4045,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1387,Z2340,Z3385⟩,⟨⟨Z807,(R Z4155 u60 60),Z807,Z807⟩,Z1582,(R Z2566 u58 58),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R (R Z4162 u56 56) u60 60),(R u1 Z827 1),(R u1 Z827 1)⟩,(R Z1603 u127 127),Z2586⟩,⟨⟨(R u7 Z305 7),Z3874,(R u7 Z305 7),(R u7 Z305 7)⟩,Z992,Z1869,Z2780⟩,⟨⟨Z481,Z3971,Z481,Z481⟩,Z1187,(R Z2138 u58 58),(R u128 Z3084 128)⟩,⟨⟨(R u30 Z668 30),Z4052,(R u30 Z668 30),(R u30 Z668 30)⟩,(R Z1392 u92 92),Z2348,Z3415⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R u65 Z65 65),(R u65 Z65 65)⟩,Z880,(R u101 (R u65 Z1692 65) 101),Z2643⟩,⟨⟨(R u7 Z343 7),Z3902,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1023,(R u37 Z1908 37),Z2800⟩,⟨⟨(R u43 Z512 43),Z3994,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1226,(R u43 Z2185 43),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z703 u94 94),(R Z4076 u60 60),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1489,Z2377,Z3498⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,Z907,Z1755,Z2681⟩,⟨⟨(R u65 Z421 65),Z3928,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1108,(R u37 (R u7 Z1973 7) 37),(R u128 Z2890 128)⟩,⟨⟨Z563,(R Z4013 u56 56),Z563,Z563⟩,(R u121 Z1274 121),Z2260,(R u128 Z3307 128)⟩,⟨⟨(R u71 Z751 71),Z4105,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u30 Z1508 30),(R Z2458 u64 64),Z3563⟩⟩,⟨⟨⟨Z185,Z3821,Z185,Z185⟩,Z947,Z1819,Z2699⟩,⟨⟨Z456,Z3950,Z456,Z456⟩,(R u7 Z1145 7),Z2058,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z597 u92 92),(R Z4031 u60 60),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1341,Z2299,Z3333⟩,⟨⟨Z790,Z4135,Z790,Z790⟩,(R u63 Z1557 63),(R u121 Z2529 121),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z845 65),(R u30 Z1608 30),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z321 71),Z3878,(R u71 Z321 71),(R u71 Z321 71)⟩,Z996,(R u101 Z1890 101),Z2786⟩,⟨⟨Z485,(R Z3976 u56 56),Z485,Z485⟩,Z1209,Z2144,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z680,(R Z4062 u60 60),Z680,Z680⟩,Z1397,Z2362,Z3433⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,Z891,Z1712,Z2647⟩,⟨⟨(R u71 Z362 71),Z3906,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1056,(R u101 Z1932 101),Z2806⟩,⟨⟨Z525,Z3999,Z525,Z525⟩,Z1235,(R (R u43 Z2195 43) u59 59),(R u63 Z3226 63)⟩,⟨⟨(R u7 Z713 7),Z4086,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1495 u94 94),Z2382,Z3509⟩⟩,⟨⟨⟨Z158,Z3780,Z158,Z158⟩,Z913,Z1759,Z2685⟩,⟨⟨(R u65 Z430 65),(R Z3933 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1115,(R u101 (R u71 Z1999 71) 101),(R u128 Z2899 128)⟩,⟨⟨Z572,Z4018,Z572,Z572⟩,(R u121 Z1280 121),Z2264,(R u128 (R Z3311 u127 127) 128)⟩,⟨⟨Z770,(R Z4110 u56 56),Z770,Z770⟩,(R u30 Z1512 30),(R u128 Z2477 128),Z3569⟩⟩,⟨⟨⟨Z189,Z3830,Z189,Z189⟩,Z958,Z1831,Z2722⟩,⟨⟨Z461,(R Z3957 u60 60),Z461,Z461⟩,(R u71 Z1158 71),(R u57 (R u43 Z2067 43) 57),(R u121 Z2938 121)⟩,⟨⟨Z626,Z4036,Z626,Z626⟩,(R Z1364 u59 59),(R u101 Z2317 101),Z3341⟩,⟨⟨Z797,Z4147,Z797,Z797⟩,(R u63 Z1563 63),Z2551,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3689,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z864,(R Z1631 u64 64),Z2613⟩,⟨⟨(R u71 Z331 71),Z3882,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1006,(R u101 Z1896 101),Z2792⟩,⟨⟨Z491,Z3981,Z491,Z491⟩,Z1215,Z2154,(R u121 Z3136 121)⟩,⟨⟨Z687,Z4067,Z687,Z687⟩,Z1405,Z2368,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z897,Z1732,Z2663⟩,⟨⟨(R u71 Z368 71),Z3913,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1067,(R u101 Z1937 101),(R Z2829 u56 56)⟩,⟨⟨(R Z545 u107 107),Z4003,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u57 Z1245 57),(R u43 Z2227 43),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z733 71),Z4094,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1499,(R u43 Z2389 43),Z3515⟩⟩,⟨⟨⟨Z163,Z3786,Z163,Z163⟩,Z919,Z1763,Z2689⟩,⟨⟨Z441,Z3939,Z441,Z441⟩,(R Z1124 u94 94),Z2026,(R u128 Z2905 128)⟩,⟨⟨Z577,Z4022,Z577,Z577⟩,Z1302,Z2268,Z3317⟩,⟨⟨Z774,(R Z4124 u56 56),Z774,Z774⟩,(R u30 Z1516 30),(R u57 Z2490 57),Z3575⟩⟩,⟨⟨⟨Z284,Z3839,Z284,Z284⟩,Z968,Z1850,(R u101 Z2740 101)⟩,⟨⟨Z470,Z3962,Z470,Z470⟩,(R u71 Z1167 71),(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨⟨Z637,Z4041,Z637,Z637⟩,Z1378,Z2330,Z3372⟩,⟨⟨Z801,Z4151,Z801,Z801⟩,Z1574,(R Z2562 u58 58),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,Z875,Z1659,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z339 7),Z3886,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1019,(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨Z499,Z3987,Z499,Z499⟩,Z1222,(R Z2166 u122 122),(R u121 Z3150 121)⟩,⟨⟨(R Z699 u94 94),Z4072,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1447,Z2373,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z903,Z1751,Z2676⟩,⟨⟨Z387,Z3920,Z387,Z387⟩,(R u30 Z1087 30),(R u101 Z1941 101),(R Z2856 u127 127)⟩,⟨⟨Z549,Z4008,Z549,Z549⟩,(R u121 Z1265 121),Z2234,(R u128 Z3303 128)⟩,⟨⟨(R u71 Z745 71),(R Z4098 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u30 Z1504 30),(R (R Z2434 u107 107) u127 127),Z3546⟩⟩,⟨⟨⟨Z181,Z3792,Z181,Z181⟩,Z926,(R Z1813 u107 107),Z2693⟩,⟨⟨Z451,Z3943,Z451,Z451⟩,Z1129,Z2053,(R u57 Z2925 57)⟩,⟨⟨(R Z593 u92 92),Z4027,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2272 u107 107),Z3322⟩,⟨⟨Z779,Z4128,Z779,Z779⟩,(R u30 Z1520 30),(R u121 Z2516 121),Z3589⟩⟩,⟨⟨⟨Z293,Z3861,Z293,Z293⟩,Z976,Z1865,Z2758⟩,⟨⟨Z477,Z3966,Z477,Z477⟩,(R u71 Z1174 71),Z2117,(R u121 Z3027 121)⟩,⟨⟨(R Z651 u69 69),(R Z4046 u56 56),(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1388 u92 92),Z2341,Z3386⟩,⟨⟨Z808,Z4156,Z808,Z808⟩,Z1584,(R Z2567 u58 58),Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3654,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z833,(R Z4163 u56 56),Z833,Z833⟩,(R Z1604 u127 127),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,Z993,Z1870,Z2781⟩,⟨⟨Z482,Z3973,Z482,Z482⟩,Z1193,(R Z2140 u58 58),(R u128 Z3095 128)⟩,⟨⟨(R u30 Z671 30),Z4058,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1393,Z2356,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R u65 Z66 65),(R u65 Z66 65)⟩,Z882,(R u101 (R u65 Z1698 65) 101),Z2644⟩,⟨⟨(R u7 Z344 7),Z3903,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1047 u5 5),(R u37 Z1909 37),Z2801⟩,⟨⟨Z514,(R Z3995 u56 56),Z514,Z514⟩,Z1227,(R (R u43 Z2191 43) u59 59),(R u128 Z3186 128)⟩,⟨⟨(R Z704 u94 94),Z4077,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1490,Z2378,Z3500⟩⟩,⟨⟨⟨Z155,Z3775,Z155,Z155⟩,Z908,Z1756,Z2682⟩,⟨⟨(R u65 Z422 65),Z3930,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1109,(R u37 (R u7 Z1974 7) 37),(R u128 Z2893 128)⟩,⟨⟨Z569,(R Z4014 u60 60),Z569,Z569⟩,(R u121 Z1276 121),Z2261,(R u128 Z3308 128)⟩,⟨⟨Z758,Z4107,Z758,Z758⟩,(R u30 Z1509 30),(R Z2459 u64 64),Z3564⟩⟩,⟨⟨⟨Z186,Z3823,Z186,Z186⟩,Z948,Z1822,Z2700⟩,⟨⟨Z458,Z3951,Z458,Z458⟩,(R u7 Z1146 7),Z2059,(R u121 Z2935 121)⟩,⟨⟨(R Z598 u92 92),Z4032,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1347,(R u101 Z2307 101),Z3335⟩,⟨⟨Z791,(R Z4136 u56 56),Z791,Z791⟩,Z1559,(R u121 Z2532 121),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z847 65),(R u30 Z1609 30),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z327 71),Z3879,(R u71 Z327 71),(R u71 Z327 71)⟩,Z997,(R u101 Z1891 101),Z2788⟩,⟨⟨Z486,(R Z3977 u60 60),Z486,Z486⟩,Z1210,Z2145,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z682,Z4063,Z682,Z682⟩,Z1399,Z2365,Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R u65 Z70 65),(R u65 Z70 65)⟩,Z892,Z1723,Z2650⟩,⟨⟨(R u71 Z365 71),Z3908,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1058,(R u101 Z1933 101),(R u63 Z2817 63)⟩,⟨⟨Z531,Z4000,Z531,Z531⟩,(R u57 Z1239 57),Z2223,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u7 Z714 7),Z4089,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1496 u94 94),(R u43 Z2383 43),Z3510⟩⟩,⟨⟨⟨Z159,Z3782,Z159,Z159⟩,Z914,Z1760,Z2686⟩,⟨⟨(R u65 Z431 65),(R Z3934 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1118,(R u101 (R u71 Z2000 71) 101),(R u128 Z2900 128)⟩,⟨⟨Z573,Z4019,Z573,Z573⟩,Z1288,Z2265,(R u128 (R Z3313 u127 127) 128)⟩,⟨⟨Z771,(R Z4111 u60 60),Z771,Z771⟩,(R u30 Z1513 30),(R u128 Z2481 128),Z3570⟩⟩,⟨⟨⟨Z190,Z3833,Z190,Z190⟩,Z961,Z1840,(R u101 Z2729 101)⟩,⟨⟨Z465,Z3958,Z465,Z465⟩,(R u71 Z1161 71),(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨⟨Z628,Z4037,Z628,Z628⟩,(R Z1365 u59 59),(R u101 Z2320 101),Z3351⟩,⟨⟨Z798,Z4148,Z798,Z798⟩,(R u63 Z1566 63),Z2553,Z3618⟩⟩⟩,⟨⟨⟨⟨Z35,Z3690,Z35,Z35⟩,Z866,(R u128 Z1641 128),(R Z2615 u59 59)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3883,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1012,(R u101 Z1898 101),Z2793⟩,⟨⟨Z493,Z3982,Z493,Z493⟩,Z1219,Z2156,(R u121 Z3137 121)⟩,⟨⟨Z689,Z4068,Z689,Z689⟩,Z1406,Z2370,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z899,Z1735,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u71 Z369 71),Z3914,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1072 u69 69),(R u101 Z1938 101),Z2833⟩,⟨⟨Z546,Z4004,Z546,Z546⟩,(R u57 Z1248 57),(R u43 Z2228 43),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u71 Z736 71),(R Z4095 u56 56),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u30 Z1501 30),(R u63 Z2392 63),Z3519⟩⟩,⟨⟨⟨Z164,Z3787,Z164,Z164⟩,Z921,Z1765,Z2690⟩,⟨⟨Z443,Z3940,Z443,Z443⟩,(R Z1126 u94 94),Z2029,Z2908⟩,⟨⟨Z579,Z4023,Z579,Z579⟩,(R u30 Z1305 30),Z2269,Z3318⟩,⟨⟨Z776,(R Z4125 u56 56),Z776,Z776⟩,(R u30 Z1517 30),(R u57 Z2493 57),Z3577⟩⟩,⟨⟨⟨Z285,Z3840,Z285,Z285⟩,Z969,Z1853,(R u101 Z2742 101)⟩,⟨⟨Z472,Z3963,Z472,Z472⟩,(R u71 Z1169 71),(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨⟨Z638,Z4043,Z638,Z638⟩,Z1384,Z2332,Z3382⟩,⟨⟨Z802,Z4153,Z802,Z802⟩,Z1580,(R Z2563 u58 58),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,Z877,(R u37 (R u1 Z1666 1) 37),Z2632⟩,⟨⟨(R u7 Z340 7),Z3896,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1020 u92 92),Z1905,Z2797⟩,⟨⟨(R u43 Z500 43),Z3990,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1223,(R Z2167 u122 122),(R Z3155 u127 127)⟩,⟨⟨Z700,Z4073,Z700,Z700⟩,Z1473,Z2374,Z3477⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3761,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z904,Z1752,Z2677⟩,⟨⟨(R u1 Z389 1),Z3922,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1099,Z1957,(R Z2857 u127 127)⟩,⟨⟨Z552,Z4010,Z552,Z552⟩,(R u121 Z1268 121),Z2236,(R u128 Z3304 128)⟩,⟨⟨(R u71 Z746 71),Z4099,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u30 Z1505 30),Z2435,Z3547⟩⟩,⟨⟨⟨Z182,Z3795,Z182,Z182⟩,Z940,Z1814,Z2694⟩,⟨⟨Z453,Z3944,Z453,Z453⟩,(R u7 Z1135 7),Z2054,(R u57 Z2926 57)⟩,⟨⟨Z594,Z4028,Z594,Z594⟩,(R (R Z1338 u92 92) u122 122),(R Z2274 u107 107),Z3323⟩,⟨⟨Z785,Z4129,Z785,Z785⟩,(R u30 Z1525 30),(R u121 Z2519 121),Z3599⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3866,(R Z295 u69 69),(R Z295 u69 69)⟩,Z982,Z1866,Z2770⟩,⟨⟨Z478,Z3967,Z478,Z478⟩,(R u71 Z1175 71),Z2124,(R u121 Z3029 121)⟩,⟨⟨Z652,(R Z4047 u60 60),Z652,Z652⟩,(R Z1389 u92 92),Z2342,Z3388⟩,⟨⟨Z809,(R Z4158 u56 56),Z809,Z809⟩,Z1585,Z2573,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
