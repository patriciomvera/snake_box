import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2456849 : Store4 := (node (node (node (node (node (lf 2113570) (lf 14027432133) (lf 1007735) (lf 2113570)) (node (lf 6510092321) (lf 14832853147) (lf 141304224653501) (lf 6510092321)) (node (lf 16040583343) (lf 1603340847951945826) (lf 3522881) (lf 16040583343)) (node (lf 106115691405487) (lf 16846282987) (lf 1409068) (lf 106115691405487))) (node (node (lf 95117487743109) (lf 132506252353681) (lf 1126034062429536434) (lf 95117487743109)) (node (lf 125905692598437) (lf 16980353229) (lf 140204578693311) (lf 125905692598437)) (node (lf 106114751733905) (lf 131407143526599) (lf 3490145) (lf 106114751733905)) (node (lf 1581121) (lf 132507057873069) (lf 136350717116456) (lf 1581121))) (node (node (lf 14027202705) (lf 134155184308420) (lf 7986667575) (lf 14027202705)) (node (lf 1384489) (lf 1843297) (lf 141304224751857) (lf 1384489)) (node (lf 532535) (lf 62129454227529) (lf 3539307) (lf 532535)) (node (lf 15369576645) (lf 69826572574827) (lf 136353804124246) (lf 15369576645))) (node (node (lf 4228128799) (lf 66526963769431) (lf 8255266875) (lf 4228128799)) (node (lf 130304812916909) (lf 9445746397716005191840) (lf 3547567) (lf 130304812916909)) (node (lf 106115557187757) (lf 128108608430249) (lf 3473785) (lf 106115557187757)) (node (lf 99135754527527676485877828) (lf 62129856946257) (lf 99135754527527676485877828) (lf 99135754527527676485877828)))) (node (node (node (lf 11074084997) (lf 15906480325) (lf 811091) (lf 11074084997)) (node (lf 123158188531870) (lf 14698569883) (lf 9445872513899808129212) (lf 123158188531870)) (node (lf 62125695672361) (lf 9003074085041039229124) (lf 3342663) (lf 62125695672361)) (node (lf 106115691372703) (lf 62129722712165) (lf 1638472) (lf 106115691372703))) (node (node (lf 1433759) (lf 1761491) (lf 16980549861) (lf 1433759)) (node (lf 56627600613411) (lf 69825498701915) (lf 1153061708313116862) (lf 56627600613411)) (node (lf 8855301943827497320592) (lf 1071984270166769830) (lf 3391845) (lf 8855301943827497320592)) (node (lf 106115691421857) (lf 132507057823949) (lf 136351656640566) (lf 106115691421857))) (node (node (lf 14161207443) (lf 103367511405016791359471638) (lf 141303956185305) (lf 14161207443)) (node (lf 1044928033423917192) (lf 12986944728738600452128) (lf 141304224686273) (lf 1044928033423917192)) (node (lf 532521) (lf 57731139051561) (lf 3441009) (lf 532521)) (node (lf 1026932878649892996) (lf 69826438324327) (lf 131956697071716) (lf 1026932878649892996))) (node (node (lf 6375858207) (lf 14564384969) (lf 16980598971) (lf 6375858207)) (node (lf 8707709976289488437388) (lf 6913040483) (lf 3244303) (lf 8707709976289488437388)) (node (lf 138551150198956) (lf 136904835899561) (lf 3219847) (lf 138551150198956)) (node (lf 119310502125705) (lf 13577312605488242360368) (lf 119310502125705) (lf 119310502125705)))) (node (node (node (lf 1122313) (lf 53331750395977) (lf 2007251) (lf 1122313)) (node (lf 11208532131) (lf 68725987057755) (lf 69826438225983) (lf 11208532131)) (node (lf 106114751783081) (lf 9003074083391570215076) (lf 3195211) (lf 106114751783081)) (node (lf 105015911309487) (lf 62129722662989) (lf 1884262) (lf 105015911309487))) (node (node (lf 5435957257) (lf 14430134419) (lf 8121147495) (lf 5435957257)) (node (lf 100616656707747) (lf 123710025195735) (lf 141304359002337) (lf 100616656707747)) (node (lf 12550824099) (lf 66527500755045) (lf 3539301) (lf 12550824099)) (node (lf 1153027620231151792) (lf 132507057627309) (lf 138551351017536) (lf 1153027620231151792))) (node (node (lf 118209782210711) (lf 119311441649815) (lf 136905574121688) (lf 118209782210711)) (node (lf 32438747504683) (lf 123710025212113) (lf 141303956119745) (lf 32438747504683)) (node (lf 1531963) (lf 132506789404901) (lf 3539313) (lf 1531963)) (node (lf 179227241021511) (lf 140203907735783) (lf 139653412798566) (lf 179227241021511))) (node (node (lf 10671579287) (lf 16711950553) (lf 16846250171) (lf 10671579287)) (node (lf 7449468971) (lf 15504023779) (lf 3211559) (lf 7449468971)) (node (lf 69823350956063) (lf 132506789159081) (lf 3441021) (lf 69823350956063)) (node (lf 8560262138234951729288) (lf 132507192074417) (lf 8560262138234951729288) (lf 8560262138234951729288)))) (node (node (node (lf 110512261177481) (lf 62128917192721) (lf 2056371) (lf 110512261177481)) (node (lf 8338730055520019054755) (lf 8389402717) (lf 14093884496544365527102) (lf 8338730055520019054755)) (node (lf 97318390276241) (lf 108203214782563847118798886) (lf 3490135) (lf 97318390276241)) (node (lf 140200551833775) (lf 68726792429613) (lf 2080894) (lf 140200551833775))) (node (node (lf 11879456905) (lf 120960776290500) (lf 8523800663) (lf 11879456905)) (node (lf 127005875364007) (lf 140202699612375) (lf 141304358969537) (lf 127005875364007)) (node (lf 104465887019174) (lf 62129454243913) (lf 3457383) (lf 104465887019174)) (node (lf 1613893) (lf 8855504637150434525356) (lf 138551887888456) (lf 1613893))) (node (node (lf 120409073868947) (lf 972895731106496662) (lf 8389615675) (lf 120409073868947)) (node (lf 1053937981860438178) (lf 123709890961569) (lf 3219847) (lf 1053937981860438178)) (node (lf 9224227824150620029098) (lf 132506789404873) (lf 3375481) (lf 9224227824150620029098)) (node (lf 15436677319) (lf 1080995317913796782) (lf 15436677319) (lf 15436677319))) (node (node (lf 14966841503) (lf 8255168603) (lf 208915598884956) (lf 14966841503)) (node (lf 11745452199) (lf 15504007331) (lf 3359035) (lf 11745452199)) (node (lf 69823216672815) (lf 109412288176133265261609002) (lf 3383707) (lf 69823216672815)) (node (lf 1925339) (lf 9445818464107210014896) (lf 1925339) (lf 1925339))))) (node (node (node (node (lf 1204357) (lf 14832771277) (lf 974947) (lf 1204357)) (node (lf 123708011454623) (lf 14967070931) (lf 9445872513900345131228) (lf 123708011454623)) (node (lf 1450033) (lf 1603338648727339076) (lf 3547567) (lf 1450033)) (node (lf 106115691405471) (lf 16040943787) (lf 1490998) (lf 106115691405471))) (node (node (lf 148437157003280) (lf 1080987069898653896) (lf 16980582645) (lf 148437157003280)) (node (lf 125905424130181) (lf 1135030266232520908) (lf 1153061709118554334) (lf 125905424130181)) (node (lf 132504104607913) (lf 1071984270166999238) (lf 3514795) (lf 132504104607913)) (node (lf 4362592289) (lf 139104127639781) (lf 138549740404776) (lf 4362592289))) (node (node (lf 7674638256168252833928) (lf 1761367) (lf 2039929) (lf 7674638256168252833928)) (node (lf 128104447402149) (lf 53332690018385) (lf 141304224751841) (lf 128104447402149)) (node (lf 450601) (lf 62129454227497) (lf 3285391) (lf 450601)) (node (lf 13490495621) (lf 69826572574823) (lf 138552827412566) (lf 13490495621))) (node (node (lf 6375612447) (lf 66526426882121) (lf 17114833147) (lf 6375612447)) (node (lf 130304812884133) (lf 9445746397716005126304) (lf 3227913) (lf 130304812884133)) (node (lf 139101174472891) (lf 136905372803301) (lf 3506553) (lf 139101174472891)) (node (lf 99135754527527676485877768) (lf 62129856946225) (lf 99135754527527676485877768) (lf 99135754527527676485877768)))) (node (node (node (lf 13221568645) (lf 15906611405) (lf 1666398940256026706) (lf 13221568645)) (node (lf 123158188531856) (lf 16846119067) (lf 9335178535360133824700) (lf 123158188531856)) (node (lf 62125695672337) (lf 9003074085041039229092) (lf 3408201) (lf 62125695672337)) (node (lf 140200686117047) (lf 62129722712109) (lf 1753174) (lf 140200686117047))) (node (node (lf 11678236816) (lf 1794259) (lf 2072821) (lf 11678236816)) (node (lf 56628540137507) (lf 69825498701911) (lf 1148555359906676926) (lf 56628540137507)) (node (lf 12550856883) (lf 1071983720075411622) (lf 3424613) (lf 12550856883)) (node (lf 141300197744829) (lf 132507057823917) (lf 138550679928886) (lf 141300197744829))) (node (node (lf 1237015) (lf 103367511432038939215052822) (lf 1153058410180968664) (lf 1237015)) (node (lf 1044931881915957384) (lf 12986944728738332016672) (lf 141304224555201) (lf 1044931881915957384)) (node (lf 991297) (lf 66528037642313) (lf 3457393) (lf 991297)) (node (lf 1630279) (lf 69826438291503) (lf 136354743648356) (lf 1630279))) (node (node (lf 10805829787) (lf 16711885015) (lf 17114816747) (lf 10805829787)) (node (lf 3288719399) (lf 7181475939) (lf 3260687) (lf 3288719399)) (node (lf 1564735) (lf 128108474212521) (lf 3375485) (lf 1564735)) (node (lf 8560262142083443769540) (lf 13577312604388730732592) (lf 8560262142083443769540) (lf 8560262142083443769540)))) (node (node (node (lf 145138219352073) (lf 62128917192781) (lf 2007219) (lf 145138219352073)) (node (lf 11476983971) (lf 6510321755) (lf 14093884496544902529118) (lf 11476983971)) (node (lf 132503030849705) (lf 9003074085041038983332) (lf 3342667) (lf 132503030849705)) (node (lf 140200551866551) (lf 62129722662957) (lf 1966192) (lf 140200551866551))) (node (node (lf 5436219409) (lf 14564352197) (lf 8121147479) (lf 5436219409)) (node (lf 100617059377319) (lf 140202833862875) (lf 141304359002305) (lf 100617059377319)) (node (lf 1499191) (lf 57731273498697) (lf 3359079) (lf 1499191)) (node (lf 1153027620231151776) (lf 139104127590605) (lf 125357748158536) (lf 1153027620231151776))) (node (node (lf 117658348609682) (lf 122609976533143) (lf 140754200363224) (lf 117658348609682)) (node (lf 32438613270563) (lf 123710025212065) (lf 141303419248833) (lf 32438613270563)) (node (lf 1414197357364863018) (lf 136904835916005) (lf 3359091) (lf 1414197357364863018)) (node (lf 179227241136199) (lf 140203907735727) (lf 139654620758136) (lf 179227241136199))) (node (node (lf 14966579355) (lf 16711885001) (lf 2072701) (lf 14966579355)) (node (lf 7449600047) (lf 15772459235) (lf 3522861) (lf 7449600047)) (node (lf 69823216705591) (lf 136904835670185) (lf 3473789) (lf 69823216705591)) (node (lf 8560262142083443753096) (lf 141303419363505) (lf 8560262142083443753096) (lf 8560262142083443753096)))) (node (node (node (lf 92368641532036) (lf 132506252353741) (lf 1859795) (lf 92368641532036)) (node (lf 95119098552483) (lf 15101305051) (lf 14093884494345342271550) (lf 95119098552483)) (node (lf 132503030833321) (lf 108203214755541699262988326) (lf 3375457) (lf 132503030833321)) (node (lf 140200551833759) (lf 59930162339885) (lf 100066832859176) (lf 140200551833759))) (node (node (lf 14026940553) (lf 134155184308434) (lf 8523800631) (lf 14026940553)) (node (lf 819750800968704162) (lf 1008928926708973726) (lf 141304358904033) (lf 819750800968704162)) (node (lf 104465887019158) (lf 66527500755017) (lf 3506535) (lf 104465887019158)) (node (lf 55530505183301) (lf 9298226494919463764140) (lf 125358687682646) (lf 55530505183301))) (node (node (lf 102265185853586) (lf 999917328870719638) (lf 8523833451) (lf 102265185853586)) (node (lf 1053944579064422562) (lf 123709890896033) (lf 3326211) (lf 1053944579064422562)) (node (lf 9224227824150620029082) (lf 132506789404841) (lf 3408249) (lf 9224227824150620029082)) (node (lf 15436792007) (lf 1144046262788374702) (lf 15436792007) (lf 15436792007))) (node (node (lf 1318945) (lf 14967087323) (lf 1711436586065690716) (lf 1318945)) (node (lf 16040452267) (lf 1053968771944571042) (lf 3522875) (lf 16040452267)) (node (lf 69823216672799) (lf 16040960235) (lf 3408255) (lf 69823216672799)) (node (lf 15705260236) (lf 9445818464107209818288) (lf 15705260236) (lf 15705260236))))) (node (node (node (node (lf 1335443) (lf 15906513101) (lf 1007715) (lf 1335443)) (node (lf 123708011454609) (lf 16846151899) (lf 9445872513900345131196) (lf 123708011454609)) (node (lf 62125695688749) (lf 1603340847951945796) (lf 3178821) (lf 62125695688749)) (node (lf 140200686117051) (lf 15772442795) (lf 1523770) (lf 140200686117051))) (node (node (lf 1302673) (lf 1008921229187940496) (lf 16712114405) (lf 1302673)) (node (lf 1026915284114751620) (lf 1826911) (lf 1153061709118554302) (lf 1026915284114751620)) (node (lf 132503030800529) (lf 1071984270166999206) (lf 3539297) (lf 132503030800529)) (node (lf 1441187619047604256) (lf 139104127639725) (lf 109963377180726) (lf 1441187619047604256))) (node (node (lf 10403111059) (lf 103367511432038939215151174) (lf 8121032793) (lf 10403111059)) (node (lf 792726454291169416) (lf 12986944728738600517712) (lf 141304224751809) (lf 792726454291169416)) (node (lf 991287) (lf 66527500738633) (lf 3375473) (lf 991287)) (node (lf 15369609413) (lf 62129856897071) (lf 139652339056726) (lf 15369609413))) (node (node (lf 6375596059) (lf 66526963769417) (lf 16980599019) (lf 6375596059)) (node (lf 130304812884109) (lf 9445746396616225063072) (lf 3162383) (lf 130304812884109)) (node (lf 139100906021037) (lf 132506789388457) (lf 3539321) (lf 139100906021037)) (node (lf 99135754527527676485861384) (lf 13577312605488510992464) (lf 99135754527527676485861384) (lf 99135754527527676485861384)))) (node (node (node (lf 11074117765) (lf 14832738445) (lf 2056437) (lf 11074117765)) (node (lf 2886000675) (lf 9224371956933029675162) (lf 9445872510601273245884) (lf 2886000675)) (node (lf 91880723694654925561987088) (lf 8707908163813707907236) (lf 3424585) (lf 91880723694654925561987088)) (node (lf 140200686117039) (lf 59930565189677) (lf 1835104) (lf 140200686117039))) (node (node (lf 1187857) (lf 1728659) (lf 2007269) (lf 1187857)) (node (lf 56628540203047) (lf 53332690001951) (lf 141304359002361) (lf 56628540203047)) (node (lf 12282388643) (lf 1908841) (lf 3457381) (lf 12282388643)) (node (lf 141300197744817) (lf 139104396091597) (lf 109964048269376) (lf 141300197744817))) (node (node (lf 100615985488019) (lf 122610110881991) (lf 140754200461544) (lf 100615985488019)) (node (lf 1044931881915941000) (lf 12986944727638820388896) (lf 141303956250849) (lf 1044931881915941000)) (node (lf 991273) (lf 62129453998121) (lf 3482023) (lf 991273)) (node (lf 56630687899719) (lf 132507192090855) (lf 131956831289446) (lf 56630687899719))) (node (node (lf 10805829783) (lf 136903762043081) (lf 17114816731) (lf 10805829783)) (node (lf 4228259887) (lf 6778806307) (lf 3326223) (lf 4228259887)) (node (lf 69823350956091) (lf 136905372803273) (lf 3391869) (lf 69823350956091)) (node (lf 7969930299079227113608) (lf 132507192107241) (lf 7969930299079227113608) (lf 7969930299079227113608)))) (node (node (node (lf 92918464454789) (lf 62128917192777) (lf 2056419) (lf 92918464454789)) (node (lf 12013854883) (lf 68725987057741) (lf 14093884496544902529086) (lf 12013854883)) (node (lf 132504104607919) (lf 1892455) (lf 3359063) (lf 132504104607919)) (node (lf 140200551866543) (lf 68727060930605) (lf 2031736) (lf 140200551866543))) (node (node (lf 10805715085) (lf 14832787653) (lf 8121147447) (lf 10805715085)) (node (lf 127005875314855) (lf 140202833862871) (lf 141304358969585) (lf 127005875314855)) (node (lf 4228309031) (lf 57731273498665) (lf 3408231) (lf 4228309031)) (node (lf 1153027620231053472) (lf 139104127590573) (lf 131954818023496) (lf 1153027620231053472))) (node (node (lf 3959676955) (lf 999917878962176198) (lf 2056315) (lf 3959676955)) (node (lf 58827831877675) (lf 123710025113761) (lf 3162371) (lf 58827831877675)) (node (lf 1414197357364863002) (lf 128108608659625) (lf 3506547) (lf 1414197357364863002)) (node (lf 127008023060679) (lf 140203773485287) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 12819095703) (lf 136904298930377) (lf 1711436586065690716) (lf 12819095703)) (node (lf 12819243183) (lf 15369789603) (lf 3178801) (lf 12819243183)) (node (lf 69823216705583) (lf 8855486620552901755048) (lf 3506557) (lf 69823216705583)) (node (lf 181426532859980) (lf 141303419314353) (lf 181426532859980) (lf 181426532859980)))) (node (node (node (lf 109960827576452) (lf 132506252353737) (lf 1859763) (lf 109960827576452)) (node (lf 125905424130211) (lf 16980353243) (lf 141304358887615) (lf 125905424130211)) (node (lf 106114751766673) (lf 108203214782563847118569510) (lf 3408225) (lf 106114751766673)) (node (lf 7084410014100092207262) (lf 132507057873125) (lf 109962437656616) (lf 7084410014100092207262))) (node (node (lf 11879587985) (lf 134154915823812) (lf 7986798679) (lf 11879587985)) (node (lf 1035923583082487970) (lf 1144037465621479582) (lf 141304358904001) (lf 1035923583082487970)) (node (lf 100617260679318) (lf 57731273269289) (lf 3539303) (lf 100617260679318)) (node (lf 178125984563269) (lf 1957999) (lf 126458199326806) (lf 178125984563269))) (node (node (lf 119857371898002) (lf 1777753) (lf 8523833435) (lf 119857371898002)) (node (lf 1417261) (lf 123709622460577) (lf 3350935) (lf 1417261)) (node (lf 9224227824150619963546) (lf 136904835915977) (lf 3424633) (lf 9224227824150619963546)) (node (lf 1646665) (lf 1144045712696983726) (lf 1646665) (lf 1646665))) (node (node (lf 6509830175) (lf 14832853203) (lf 208915598770268) (lf 6509830175)) (node (lf 12819226791) (lf 1876069) (lf 3277119) (lf 12819226791)) (node (lf 96111964126363120197550110) (lf 15906726115) (lf 3441023) (lf 96111964126363120197550110)) (node (lf 1679437) (lf 9445818464106941382832) (lf 1679437) (lf 1679437))))) (node (node (node (node (lf 10872832132) (lf 14832738501) (lf 1007699) (lf 10872832132)) (node (lf 123156108132496) (lf 14967070875) (lf 9445872513900345000124) (lf 123156108132496)) (node (lf 26941055115281) (lf 130307497435301) (lf 3227975) (lf 26941055115281)) (node (lf 106115691372719) (lf 1941613) (lf 1572928) (lf 106115691372719))) (node (node (lf 1433745) (lf 6107619411) (lf 2040053) (lf 1433745)) (node (lf 1368103) (lf 53332690034775) (lf 1153061709118423230) (lf 1368103)) (node (lf 132504104607889) (lf 1044962122311188646) (lf 3375461) (lf 132504104607889)) (node (lf 106115691421873) (lf 139104396091621) (lf 117659958689846) (lf 106115691421873))) (node (node (lf 12013723795) (lf 103367511432038939215151126) (lf 1693419988264484952) (lf 12013723795)) (node (lf 1044931881915957412) (lf 12986944728738600517664) (lf 141304224686305) (lf 1044931881915957412)) (node (lf 8120705079) (lf 66527500738601) (lf 3408241) (lf 8120705079)) (node (lf 15369543813) (lf 69826572574767) (lf 126459138850916) (lf 15369543813))) (node (node (lf 4228112407) (lf 15101272279) (lf 16980599003) (lf 4228112407)) (node (lf 8707709976289488486564) (lf 1859683) (lf 3211535) (lf 8707709976289488486564)) (node (lf 139101174472877) (lf 136904835899593) (lf 3187075) (lf 139101174472877)) (node (lf 119310502125765) (lf 13577312605488510992432) (lf 119310502125765) (lf 119310502125765)))) (node (node (node (lf 13221798021) (lf 1712209) (lf 2007267) (lf 13221798021)) (node (lf 1306097770826088483) (lf 1810525) (lf 2089087) (lf 1306097770826088483)) (node (lf 97318524526761) (lf 9003056068993060733092) (lf 3490121) (lf 97318524526761)) (node (lf 140200686117023) (lf 68727060930661) (lf 1867876) (lf 140200686117023))) (node (node (lf 3288473609) (lf 14698602707) (lf 8523817079) (lf 3288473609)) (node (lf 10846928735012546469922) (lf 69825498701855) (lf 141304359002353) (lf 10846928735012546469922)) (node (lf 12282388627) (lf 62129454243941) (lf 3506533) (lf 12282388627)) (node (lf 869299194305052832) (lf 139104396091565) (lf 125357211287616) (lf 869299194305052832))) (node (node (lf 118209782145171) (lf 122610110881943) (lf 140754200461528) (lf 118209782145171)) (node (lf 1400875) (lf 123710025212121) (lf 141303956250817) (lf 1400875)) (node (lf 8120705065) (lf 66527500509225) (lf 3506545) (lf 8120705065)) (node (lf 179226167279687) (lf 140203907735787) (lf 136354877866086) (lf 179226167279687))) (node (node (lf 14966595743) (lf 15101272265) (lf 17114816699) (lf 14966595743)) (node (lf 7449485359) (lf 7181492323) (lf 3522851) (lf 7449485359)) (node (lf 69823350956079) (lf 136905372803241) (lf 3416479) (lf 69823350956079)) (node (lf 8560226109437932765320) (lf 132507192107217) (lf 8560226109437932765320) (lf 8560226109437932765320)))) (node (node (node (lf 110512261111941) (lf 53331750363153) (lf 2056403) (lf 110512261111941)) (node (lf 15235113123) (lf 6510321741) (lf 14093884496544902398014) (lf 15235113123)) (node (lf 106114751766697) (lf 108203214782563847118798918) (lf 3424599) (lf 106114751766697)) (node (lf 140200551866527) (lf 62129722466349) (lf 2064508) (lf 140200551866527))) (node (node (lf 10805715081) (lf 1098999269854691524) (lf 8523800679) (lf 10805715081)) (node (lf 127005875298467) (lf 140202833862815) (lf 141304358969569) (lf 127005875298467)) (node (lf 105015642742935) (lf 66528037642343) (lf 3424615) (lf 105015642742935)) (node (lf 1153027620096835744) (lf 139104127393965) (lf 136352864600136) (lf 1153027620096835744))) (node (node (lf 6107389979) (lf 999917878962176150) (lf 8523849851) (lf 6107389979)) (node (lf 129205167038635) (lf 141302345474265) (lf 3195139) (lf 129205167038635)) (node (lf 7010609527555859234970) (lf 136905372803303) (lf 3252619) (lf 7010609527555859234970)) (node (lf 14362935495) (lf 140203773452463) (lf 14362935495) (lf 14362935495))) (node (node (lf 14966579351) (lf 1117015867454570696) (lf 208915598884972) (lf 14966579351)) (node (lf 16040468655) (lf 15772475619) (lf 3326257) (lf 16040468655)) (node (lf 69823216705567) (lf 9150634525732254580904) (lf 3359103) (lf 69823216705567)) (node (lf 1794253) (lf 9445818464107210014928) (lf 1794253) (lf 1794253)))) (node (node (node (lf 3020038157) (lf 132505178546321) (lf 1728691) (lf 3020038157)) (node (lf 95119098552453) (lf 16980386013) (lf 140204578824415) (lf 95119098552453)) (node (lf 132504104607917) (lf 131407277777063) (lf 3440993) (lf 132504104607917)) (node (lf 9371810785588751483038) (lf 139104396091627) (lf 125355600674856) (lf 9371810785588751483038))) (node (node (lf 14027071633) (lf 134155184259268) (lf 7986798647) (lf 14027071633)) (node (lf 1035927981531652258) (lf 1144036915530088606) (lf 141304358772929) (lf 1035927981531652258)) (node (lf 104465886920854) (lf 66528037642341) (lf 3441003) (lf 104465886920854)) (node (lf 13758963909) (lf 62129856929895) (lf 131955757547606) (lf 13758963909))) (node (node (lf 270349) (lf 53332287348809) (lf 8523833403) (lf 270349)) (node (lf 1351139265060642828) (lf 9445746397716005191888) (lf 3416479) (lf 1351139265060642828)) (node (lf 9224227823600260169882) (lf 136904835915945) (lf 3449251) (lf 9224227823600260169882)) (node (lf 44535120453701) (lf 1974385) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 6509830161) (lf 16846135515) (lf 141304224719085) (lf 6509830161)) (node (lf 16040452263) (lf 13134568226422340206660) (lf 3350935) (lf 16040452263)) (node (lf 106115691405495) (lf 16846266603) (lf 1376296) (lf 106115691405495)) (node (lf 5167947789) (lf 9445818463007429755056) (lf 5167947789) (lf 5167947789))))))
set_option maxRecDepth 524288 in
private def p2456849 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ba60e1823c8593020416446e186f61b82373c35f0899119e233829d090d19ae139866a8a6714cc18b46e5862e14ec29b85190afa091420386d28dc7108c262844e8dc304041ec46df8a3214ea36ec4ad094903f6178832681f309ac2f740d981fa03fc252409381f2024c06c4113824a044a31cc12b0c711b6e209823a8db3089c2f04613825a04bc003430f885a0704187840f0c251b5e24985f38be60f922fac08b0bea0f9a36ac5010ae611da369c4390556124a368c4770bea0f92367c44d082604ea366c32706461b2e07f80ba8d930e5408486768823104418446c785f202dc19246c5831604ea361c2ed06011b0621483a7090519ee025867a82f7029c18c417982f605e427346bf80fe0b3235ec3b50852122a030c06100c6125a358c45f055e1ac235dc45f02ea0f1c24a46b9800a014a35bc07700a51ad61e1843709251ace1c482eb06011ac60bb84968d5f17cc1f346ad85d20cd4180450b8ade142a355c61707cd190617883530615176622f85028b9b0c8c19380ff07b5145e2498517048915a607b83d88abf085c10885548aaf10e43204503886e0f0c24a41d18046140c0e8426d84da09021d7c167075e12222aac2a9055e181a083c107003e037a26cc3570899034606884d889db04241f541d389da074a2a6c117035d152e2c482630b15150621682f3084114fe21685cc8413082c104823e8a4700540214311885a0c42283c40d082e08f227fc413083e08fa02cc059000d13de27f84f68a07155c28341958ad20652047c503011d13ce28184f28a1b157c28645198a461462287c5230a1d14e62a6854a89df153429c440b8aaa102a1bcc53f06f113a62a08378811f13bc047402389d2008a0efc25f03bd10fe21f85d88a0b0dc428246438662190a31bc3650c6d05f60c9817c8ca310ac328460b884e182a2fec4250bf91aa60c584bd03691a9e1e186a585d20c620bec46f095505760ae817c8af3005406244fb8a0613ea27cc57909f11a8e027813a8d43046401545538af2154a34fc5770ab11a7615282548d37014409d46998832129a13fc27f04f6129a34bc41902711a560a6857e8d2710c419b8446812b0254210415b80ba056a0efc2c503be0912348c3ab061b028418644eb88ae11e20aec4eb0045055e0ae841902ad0a0613f828102b51a3e0a285828adb0d641e883fc89bf137c2b6468d816604e2345c16b077a125213ec27d04f609522e8c42f0ba11a260c481870055166e0a2814d0b3518660908618862706640cd802a861b0c4c207830c8d0f0bc43414567854a095a282c12509ab006406541bd88ae125a000c1bd0a0a159c26a80008d0b10cc19f84468abb02d4192849d027115262ae855f0a91138e2ab84e28d070f441914681875a120a33fc1170361197e22c8513853211e20fac51303e90906212865e847308e420882408cfb14b4180467b814e04f233cc4cf0bcd19de23b86758bea0faa339c0b10c09188e0e6831a89cb043427280228a5b188c2964671871e11da273c4e7004519be17483168cdb11942f2863f082e10340e2823e8cd70d742254669816a04e2333c44709ea190a332c4c50899198e027813c8cc30edc32e465f86ce112a32ec167098a12222e8c4310ba1196e1b883fe8cb302c409c41bf882e10340df8269046d036e07c809301b511ee23d84050601195e1aa80c68cab0c04202847686c710941b184cf0899194614e86508a2b15e428a4543825605fc0ad44fd85020172275c4eb0a8613f2329c33f071e111c2ee8476807b00f40154651845608fa327c42d0146071c187464d87021082089c1130055192e1ce864985e60c22093c3d1016a0c9208ac127022a00aa323c21f0055191601e80f70055190e17483008bff08641f5449b83b60d840eb408b88ae11da044c089004a022a24cc49b08021262246c45f02a51226244840d091914461e183e4832f12cc2ff41958a2207d20c1c195032e00aa0c0c181030519061558496834b05ac0d2463f88ca119c0fd463d8aee15aa31dc18d031e00aa304c0cb01220332299c6090a6518e60bf813a8c6f046c05080cc8c6b0bc41844633833604ea318c209040e120a317c463090518b621284508c57108c22844df89be156c223462983aa0962313c457073211da312c45908f1188e2a685728c4310b40e0830e8c3f062c2524183830600aa30ec0b30c37061c09f4529822202cc06544f589ea14a230cc1110055185e2a3856f8ade14a230ac3af0909184e20d823c8c230754193460f88520ed4242452b8abe14aa306c12307f9182e135844e8c1315e42a24607804607d427385690a21181609c813d00ea014a301c1b90479180620d8233061d17fe23184848bfb0d4c22645218a4614822fdc2c70bf315b42b7851c8bef08a412c45f58bda151a2f9c5770a8914de2af85368aef15e42bb45f18abe157228bc57d0abe145a2f7c22904a9154e2a9840a89db142426ec02309ba13b22f6c56f0ad917ae29385e98af214ca2f3c36f089914062a6852c89c3138428045e5853a178e15081fa8bc307d428984db8002137426d45df88b211da2eec56d09eb15bc2ad44e589ca159c27a44d98046139c26bc4d909ae00022edc35b016a032a2ecc0ad078a0c622ebc213052e0b322eac2610b1517360e082368b8f17342e383370b91173619f83310b99) (ReplayFast.packedGroup 6 0x162c21b84e10b210b0e12e82c28a371264249816b02da10dc2c28591025619a2270c0b50e6a0c9420784508817085c16543e3839213342c684c10b2e010c289859886f30ccc1748622859f0f242c841e183ee0782111c1bb0bc107de26781c9884e179a0d2c5eb062d039623781930949038628c840a81130efc06a83788017002c0624081825e014a021c427008501d634183d103ae0934251404380ea1b9c2c8844f0bce164c226832d0e2e163c31d85890392165c23185f90086121c24283870102163416784a70dc2128a040c46305d20b0410a860b053a162c21e81cd0a660ef429d40438b0e118c2c782e9089e09742c9844d065a162436f858d042a010c1c38483051e0204166851b0a4a17a4270860b0b1610f40e68317077a0f8c0d284a4808716242c9858d042a161c231858f05d2113c12e844d065a182c2c5843d039a14cc1de84a5094601e415282bb03ee07e414e822309060ee407080e5028202242c1808106261bec02186ff0a3d14ce29983e48dbf09c422745f988c61c5c2c786e70b22113c12e85e70b261134196850d04e2163410a846305d21c4429385e90c16162c21e81cd0a160c5c0dc83bd0ca214ee25284a300f20aea286c38707261214186c1670b010bfe138858c839301d42f385930e2e163c1c786e70b220ba4227825d089a0cb431d85890c16162c21e81cd039211dc22a840708b2161417f84a7094a0a941de82450dbe0c5a17fc193030a07863728582839315c4295873682030a6404085f880eb12e42c381410b0618ec25685970972161c25b858d096a164c2c48075053202042c881c906d20bfc2c780030201072619c8427042a114412e826b059a162c28e851f039a17b4286847d03c206e418641018b1212b42cb84b50b2612dc2c68743045a04bc21382fd06820e3c0e4825d089209ac080858b0b22073429d80a70272064c2c284590da91d0e213800705fe04b4058845104d6181229dc43d05d214ec18d804b0a6a04ec2f681930e8611da17fc427042a0cb4224836906be163c2c8838f05d20bfc20f82290b16181412f843d039a029c285831b037214d411c85ed051e11f217fc23d047606e414782ff0a5a11f20e4c23d0476081c0e445f9859a17e423e453b887a0e3c174831b0a6a14ec2f6851908ee101c12446ff8a1a004437f46d5871e1b5439b4749818e00240654673825a19ca3a3c12d0cb11d16226840d094d01c61ca808a808b0114038455d8272032c00c8688827b005c05180cc820302d409c855d03260c4c207813d02021142186c387072a0e3c2c0830d0b1d1d0e22c85848beb0e3c2fa4741871e1c7439b473f841e0b1239ec17f03611cee21184ad08991ce60c683d309491cde1c7871082f310ec0bc84e7055e125a388c2e9065e0c02372c1410b0d1a9e21b86a68ccb108c332404d825e01321f9c43707e518ee2138710809b1a24026802a8a2f00ac31d81b500de129a24ec37b07b90fce1e1856b0bd20ba41978318809b013409d42c3884e1142128c019019901c6038805283d315cc29c856b0aee0cbc1e185110586124a0cfc57f0292161a09ec025004e0c9c1948737099e067a01cc0c700720322094c04500b9040609e825103d2181406480cb0006001408c80a480eb109c05a835f0dca01d40808139083a0c9c38881d682030d7c228849d0dce02d40808321064e07a406480cb0c0a0fcc09443218dce02d41af83210e6e145c1f980ca893b02d41af8325083a181203ac6e506be114405a8003000a04bc09e813900ea1274383832503d20bc406480cb014a03d4350449d816a04bc09c86e506be114412e86e7093a012426684cf098216342c585990b0e165c15586638102193622b82990bf5012609781390202127409e80490e6e19341ed41ad825e198a094c12d025606b4003819f013e00940944737883a0bdc09c849d07b51cd605a835f0e0e0c94128841d02791cce051809d000d1b961af87208a2f02d41af8707064e107417c813d0272001c03a8101002a00aa0f4c1e903ad01ae0e6843904be0aac37284050812145a01ec06b00791cc61d6872f873e07ea0cbc3b5032d1cb614982a9058d1cae10a82c48e5310ac11d467d8cfa189a153c29305520b120efc2a703bd1c9e1e7861e8e4b177404544f589ea0c021ebc3d7031a129234cc3510c8f0bc421483088adb0f3417b8324806315b43918646805f00bc01883ea8c8b062c0d981b10d321912343c3510d0d1c8e1e884a300f21292390c26b08a11c7e213822904d608ea38ec52d01151abe28183c30d5d18f625a844c837b18f40de450b85fe142c0f0451388ae144a38dc16b00f606ba316c3530c591c6608486748da70ef436943f1831604541f886338c3e12a420c80770c651a66036806f0d311c5e2128369089919d633a847c8e2b129c127813a8e2706e411f471186e61c3e13984508e1b0f1c1e086068bf717ec23c470b8bf211e2384c21506721442383c35f0651067e24e8101033d1c16053831c8cef0e3c1a086768e070dcc22847018c7a022a37fc339039a078a37ec32f086e0f0c33746a7865e1a9a0f6c1ed03720bfa34cc69902751bee10a82ca8df3140c20283168de708a411d445b88b61bca37bc229046d1bd61e185030932116c2aa46f388ba181a378c1bb03c11bbe20483168ddb0af4375c29d0475)) (q (ReplayFast.packedGroup 6 0x9ac2c582ab04ba198a1d5c06b0b150e16135827305f7162c0358588812f0e1404b82fa871704241d54089871602220cbc429032d0eae19a83aa863310dc18c4461886e193a1f1c26b0c55092621e8248811311840444165865e0f8a06bc16501ad0de621e83788c0310b4300419782ce065a311c05100550236046848c8beb0ff41ff839f07b911c61b8811304a202cc063425186e2044c128802a88bb140c34f869287af0f0c19785f482b7024c0fc847102b50eae1c983d6874b189c1cc862284630eac1ff40e78462013c12b40d7874a035c07342a988ba0aa424b464f878617a42bb86f88c8b10ac11586ea8c5718ac215822901f217dc03b86ec8c571cd431545d1866219ba296c38f068611d429683048b670aac12f872a8b5306e41c38304838b0a740e2431987860c622b3c70d08b61252048c3270646024436543198bd215dc18c84050d69126e223869f0d69091e19d81cd048d101e24d8446849707041b581f0848f111c2ac85150496101a067c5670d690266067809880cf019c12345a18cd615ea26fc4690856108219cc42d067111e626f84788a67026c062810f0d4113c605980c4815f135c27880ae880f15dc203449b8a42158a203c5150bd209142038409092e1c4418d44418e6604fa21ac4230a65102e2ac8446880701fc20540f7864e0ca417b80f687ab0be43a1408181020f54218859087ab020421a85830b520f542d085b3056a191425f849a87ab020421a85830b660f542d480810802168405a8645031604fc09c85d1099a107420c858d0b2e163c2c484410dde164c1c782150da20ef420146458102183e0a585868b4316842bf45b3810210cc2c543d5810210d41ea858288830cb437f85b286ab10741aa861287ab16a42d080810866162c2bf844107aa161a2f1c1670c1d16a6040842f0b3116860a680808883052c040c0810b29106e2d485a088070cac12984aa8103191420180810c16193a040c60b0bfa163c2f184410102165c36e832d06ae106c2c946dd884e1132040c18b0cca118c04086dc8bc7182c21c44038c8a12e42e986450972100c1358438880719142678593084e178c25c84c508a20cb42cb85990b1e100c1c7871c8bc712e41a985e28e9b11b415c84a28883160c220858a8dbb118c36e46458c8a16523a5c3f7008301041fc4743816e0c9a322c6450e73010c0cf47378a820712327c58b087a164220dc403071e14ac2b8841a8877166421d85828c8b067c322859486ab0d54327473586be0dcc0ec46458872174c1af816e8873166421c858a8bc7166421c81708ba7166421b85908ba302d40d684cd0071126e05a818b0d2e129a192c32b09360c922e7c35b07a20ca22e4c5d10ba5170625984630c8916f62e08431086616f22e0c5c1087a173a1eac0b5031604fc09c8419082608a425983d5094e0ae412785e3047516d605a87490c25079e11d81e7047d16ce2d985c9068a16d22d9c34b067e16ca399c0b300550f5623583d4868f0d3c1a385b2838b07140fd46ef897a0f4430f43d587aa187a201c4030ddd1c8617a8420890b121c242829d03f51c5620684130e291916322861e8e37062c253824f027604fc09680d901790206253831f027e04e403b80808e23029c387c16b027d1bfe1e883248d7f08a435f46ef871e0c0232bc7330cad00e61aa82f10e66193c01c468388461a0a370c03b0082032a36fc35f08a11afe134853e8d570db4229469d86860c0234cc56f042d1a0e261844e8cff086435f4673839a0912125c04b049519ae2f685128c2f12f430b46498556155c38d82c68c8311dc311c5710a56190a30bc18b0951179e13184468983108c26085e6858705bc16181d687af0f5c38845a98b36050c2d446158bd215dc37e86b503961a7207bc0f707b5184622b85568a37146c1a1834d0b65146e2e483490b6913861c78304890b121410584868837100423b43d787861aaa102c3fd040a0fe2079c49701e6124a185c39d061502ee1948323082a0be430f83d70175104620d841083d310dc0f443f586be13820efc22703bd0fc61fa83f08233046428d4511885a144209ec36b027917e625e87388af3109c335455d874e1a6229dc4250c810ebe26483ae8a67130430a4529874a121219cc1c104790cce17483330601092619c81cd0a2a17a4377824881fb02d407e4525824209421dac3b501d1147e0bf812b0271146e04f8578899b0d8405a81d50a360c9c09081110999146e05a83610c22107405a83610ab914460e0836b0c9103f61aa80fc899b107406442cf8a5202cc08882cf0012031a1f1c393042e185c288404582fe11a402242cf804e007429440c98d121a6c0154039807200740644191825602cc0c88138808b058c0958543008a04ea0bdc17b02710b0e213870e852b04e4148c41f04a9085e1c9871083ef059c33f41e182420054066406b86720f0c03541a3800a19ca0b6c1c9099a0dbc02185990b1a05b415581718b1605be213872082db0a441b7863b0b120724266858d03c20b0c1f185750a4215ac2bb80430b3213042cb845703ee161c28d851f02d605b40b881a302de161416382cb02560a5410b81390c0e02d4167451f8a360ef428f429186de0724266858d03c20b0c1f1856b0aee13042cb81f70b0e010c2cc845705220aa428d83bd0bf6068c28fc557092e) (q (ReplayFast.packedGroup 6 0x9d422946dd8d1202141b746d380ae1782366c083010a00aa34fc69f09251ae633686c0886710cc18745cd8da60c8a05ec13f025a02f216ec22105ba1732348c6b9017919ee1b88690836f0ad4253418182c206dc0d8808503010c76115829b0a7d075611481d48493073420c85e9049219ec18e46cb8286160a363c0fd016a06b40eb4421898a1c5a145c6950b290a26144828b08410fa61e2810507d11a66041802a8b230d7422841d583aa16421f7c3ef09451a4610e83fe8ce713141a9844c890f0a7c2434247886e091a15fc38f057d112625c844881e3117c078406588be01922e4c43d0ce5127625e849c8b1b0d9434844af899212ba160c4370b91021e160808685470b041514277858209da112c2c104490af616082bc85770b0415d42e385c61632170c2e10b190b7e16f858c85cb0b942c64085810a1632041c0830b190ac6158858c85370a6c2c642d985b21632133c2670b190b6e16d858c85bb0b742c642218442163216ac2d50b19087610e858c85a70b4c2c642d185a2163215bc2b70b190ace159858c856b0ad42c6421b8436163225dc4bb0b19134e269858c85af0b5c2c6429f853e1632263c4c70b1912c6258858c89a313442c644bf897e1632261c4c30b1912de25b858c8997132c2c6426f84de1632257c4af0d0115262a483e484eb09d42c6468b8e7619943404499884e15e424c844a8d03183c2c384f582821662202c0bd02711006200840509ea111a018c1150061056e0ad82ca8cdf17ac2ad4505816a048c2828689062d081e103820303e5191e1a882f10d7918a61e884a48bcf1074195440b87a2128a088c2690c5100f623481630c8e05fc2a181b3022200f2025c04b08150c4e1d18510833b0d6c2648123073e0f341fc4055875601520c1c4c90d0103d612e823c80f30f441ad84a509460fe43a58079030603d4189819c8b9b1a240da404b8bd20f0c19b81cd0e0a012a163c6990a6902de05b866f0d1604e2140c28103f50abe1578061058d112626784490b991646134825488c30dc410f85e68097073419d83c30492012c3878460893b0f4c0c684a8862b0c5424e4569862a15a204bc315012d03ee18a80fa866b0cd42c844d989b2164218bc3170b21049e0938590817702ec2c846bd8dfe164223ac4750b210e0e1c185908beb0c542fa46698cd2164207ec0fd0b21024604885908b7b0c542de435586aa16422dac5b50b21172618a85c88ba70c542e946ad862a1c6a31ac6350b211a8e377859087ab0f542c84325864a164232bc6570b2100e601c8590899b13342c84321864216421fac3f50b210126024859080eb01d42c84031806216422e6c5cd0b2115b62b685908af315e42c8455d8aba1642350c7070b211a7637385908d0f1c8c2c8462d8c5a1642341c6870b2119f636685908a7714ec2c8466f8d8e1642314c6290b2102e605c8590816f02dc2c841d583aa164218fc31f0b210f361e6859085f30be42c840b5816a16421bac31506e90d4e1a9859086b70d6c2c8435f86be16421b0c3610b210dde18a837686bb0d742c8435986b2164205ec31501790f6618a83d8817f0c5405f432b86561642194c3290b210c9e193859086470c8c2c845c7862a171a1e8c3d10b210bde17b859085e30bc42c841db862a076a1eec31507b9076618a81d88bb7176c2c8435186a216421abc3570b2117f62fe85908cd7048c1b283fe8a5f118c0c584b3094d14a6211844e859705fc0958158857f15d429782be852f059c2944101871e0402076c215054e16cc15582970596100c03e870d01da0fa2331c1670d7906de0db81b3023a060232cc3950e31189e259861e826304c40bf8658893b087c013837107fa1274313464782c61cf2317c4af0c5d0dbe0db81b3031218620bbc17706dd184625c84a681e7115c27580f30ad517ae2f6856f0c8d11ee2b785ed08f517762ee847c83c3028c0f0431786b616d433440d185320c5a02ac45f02aa123402a80d08177133c1ab83d1017516862d08610886b0de42f58332877f059c21a41ff8736037c0ff8304866b0f44072424d849a075a0d2c08105d20cd40d286ac862f0e5423e4241843e0ff2032c17702aa019424b4175877e0c5a0a9c273048103c60ba815301e2125224cc26b03ad116e13586f6852b17a42bb86a70dfa140c35a80a7039605ac152829481db124c24c80ed08b5196e14c84788cab02c4299423186ca08c2327c6970949049e1ad81268c8f0e6432a463d80da014a315c587029f053c2bf441187520ffa119c2330821173e09786a288eb02d42e74257845e0ae412b42bf88ea101434e4285850a0afa313c21f0cb5179e00c81ee87db0db431e43838c620ecc32340fb870603ec1ec43e387da120a1d5c0d309190c3e1a285e68037052c0a0400984e60d9c0e081f103d600ec00d8009061d0e1622b867086df117c02a8154862f0bbc18b4369814e1a9a185c3990cf909c6179830a828303dc2ca40f38aee03ca07bc1490afe03dc0a08597084e123c38184510dbe1a0c2c4836f0b2216341f183ab0b25050607b81490afe109c0a0858f06d211420a0c0f70292109c2bf84510dbe0dbc2c887410b2503de0a4857f0c4e165c07b81410b0503de139826b03ae09c42c68427091e13040d18593070a16441af86e7016a1c1c07b80490e92001a313c2710b1a) (ReplayFast.packedGroup 6 0x111c2ad856f0e260bd20a3c0e5026f183c2ca40e58986016203ac29f04750056263801505fe14a202ac6cb0afd005614580750b32006c2c38123053e131c35c859501ca1a3c02a81b5002a0fcc069405580ea166400d8587024603940b184c7053e0ebc04180850352051c22084130832107c09784830306120439740158b1201d42cc801b0b0e0a7c1d784c70d72165434781370246160407281630b0a0b8c17281b502d61a240c4802d00aa053c12685db016a0d6c1ea8015014a031a0a7c4c700ea0a7c35c858f06660e1c13382850611015629384f900a9051e091808503521b341f080b309b504de09184c70442087416e8689036a0b6418b82d50166076426d812785220f82072c4c7053e12241d6863f090d01e634786dd0d2901d614f84c700f20eb41cf81fb0566039416f807505fe165203ac079075a0e7c0fd82b301ca12742c384c705be118c360858f028e160c03a826f0b1103961d6839f03f60acc23184c707dd01e62638463061101d603a81270b2d01d603c808100ea0cec0ee81d9026e156c2f680e50326047a072c079010201d419d81dd03b204dc2ad85ed01ca047e32f858481cb020403a833b03ba076409b85590bd20ba409580e5077a05ea03cc08100ea053c08f846b08da07ec10d846f0b0a049c2cb833b03ba076409b855b0bda052c3128587051e01e424e414f8316183a09bc1dd061e111c12e85ef0a95047e25384a5036e0c3c1de811f0b15049e08a860e823f15640e682ca822b0774221818b0a5e184408a811f03f60a0c15c827f04ee1ca208fc3ad0581045629780798c22062c03a82b3056e07ec08a821b023e163c1d4807907f5047e0c581dd08860bf403c82050c9e0ddc059852280f30f4c29a407581020f4419a85850632165c03a8415081a11ac236812703f615fc03c858f026e128408f83b10b0208040a7862a84030d3c337868c829f0ad415b832b022a02e429a411f8afe11ac23681fb029e161c1a7830f0ab617b408f85eb0b01047e08f83fb0cbe086a09bc6170c5501e61a883a9040101d619a85850632165c22c81dd01021a8c314840b00f20e1c23b85710be20c3c2c7864706a21a0c17883a9073a04dc03a81d704ae07ea187c345061e1a3415a858a80f301e4315431987a2077423186270b0e0c640eb84750c550c661e8874d0e62118c03c814e837f119431f85e5037d0bce11483390b110bbe0d0860e8203085408040ef87d603bc1f242cb8bd20b2621885d0858310ac150862e85771a7c22341c58aba071435c42ad884e134427d422b8282161a112c22b0a7d02fe17c8006814302842c0403b844a1b84013803b0c1202fa144c73502dd0226177808885030d54334420d86961a32033c2ad00cd058603d81b502d6155a01cc6c7016a00e207fc37b0645036638582c4808f12e40c580ff093e056c15d81f907b2036430d8139008e014a0adc18b005201dc05ec0bd0d8900c625a84d906ae103c20685f90d0e00c403a4131823e1602074c2a10305035e0b0858081930a3c172409785320b22049c4cf0d55017615084fe80b3109c27440358b8204ac01e817f023a11a426282cb0b2a04e402c80d701260e8c17980350a2216642c485bf0b15016601e84c902fe04ac2348139014e1704262811d058216542e386dd0596025c10684470ab217a401a85bb0b320c642c9403582fe04ac2348543027202cc01e813101921a6c09085cf035e01740ad803500b20a2404f847f01d1083609585d50452137a06bc663022e02841da820d025605fc06b828084f31454113855304f217221cdc2670bdd06561c6839b032901e634383d106b601e430c83f88757117c0aa83ab0da5010602082248bff042c2ff42f5867e0c1204ec09d05e91bbe34785948ddb09942ca4073850e01cc15d46bd8452099c11d431d84de0c72019c3e700660f92352c4010ca5034e05a836101a51a66269867a806700cc2724635825a1c821b4c66906d204e224ec4bd093a1b341714611897a11ac393456d814e1a9405a42f585ea15b22c8c42704e616422e2c3530c6913ee17f844a89d30bfc22740ff83161844254841908d60f6407f8138803f007c02a40d58792035427484fb0919148e25f85228a7b062c30f84a908da0aea257c4af0d7217d415082248a6b134c291c6cd03690fce34481ab024904ee20f822d045218f409d438587e60e1216cc4cb05b21a640da43b582ce0ed2240c481036a01b431e808700b60ac414642d9810a132c0da42d785ae0b640da44db827e06d431e808500da000c00280a5018a11c400e44d582d206c2005c00f0015034e0c486890c321352047c3790a6a15bc29e82e906660e6c1c681f509b6034c047432b8d7a0f441ac81d7065513c605a832482fb0374052410f821e13c206dc0fb095605f423580da801b0034291450b83760e6c285431985560c622dfc5f3099516ee2df85c50d4e16ea375c27b05751b9e1168006890f10ac24345a98b52120a36ec4cb06de1b74041861903611b7e09186df09a606c236fc4d30db91a36132844689b3133c26c411d816a147a010c11d004203a2310c265068a11e22b6c36b0c410f86344868d01910b7626982dc83db083c1f081ec862b0d6c05a856c861310ac14f848284030c2410083f6824b049418a45f384c60aac1234453878617cc2ec427586e6)))) (q (q (ReplayFast.packedGroup 6 0x1abc18285790372162422d82370b1609741558020808f008c2c1840d0d1e165433c8045828615fa021c69d089a0cbc2298373006b08542c4402f80461a3a012c63f076e11940118583028a16542f2865c8047004c2ca8423004615fc0148025006a1b8c22684d90ce609741ae85930b1e1624017804308aa1194234863f0b0a07f42cc84230052113419680150c1617942c58439055600843308580804308541c980210dae15142a8854f07820f1c27c84f30a4205dc083805c80870054009859500520094211803509b2164c371844d005e16641ae8589042a008c339858f065a09742bf850d0c16162c02284390556161422f86d707820f1c01b8581021200842a285510a8e153c27c84f30ade14840bb810703fe017201bc167052e1212017c4630a5e062c313831f027204fc097824f0d6d00a625684c50d01009602184690b0a00bc2c3863f004a004c2ca842300461b8c1b1858f03fa119422a8419002a113401485d30b320ba41b6858904ba15fc30585e50b160ebc0e682ab0b0200dc113808f014e02a409c86d902d60e3406a40438026165430580130b2a00bc2c38025077e160400a842300461b8c22680290ba616641b1858f05d20db42c4832d04ba15fc2c58045039a0aac2c2845f006e089c04780a9007e1b641c683c9034900fe108850a806f0384122402988c614bc31386ad02b61bac1f140258046004c2ca8423089a00942c7866d06ce00a401ac587005f008c0a4857e805316242c980150c16162c0358599008e189a012c0130b2a108c227844d00460bf413983748047004c2ca802300861662011c0130b2a13042c98423002a006c2c384c50dc6113434e83730b1201ac135858a80430e4c27640138d2a0bbc2c38015002619b40118589007200942c9812309920d9435c8115059e12bc01085e503c208d43098540804b005417785870026008c2c48081041a158429c85630a4215642f485f10696099433680350b0a10ac012859908be0f0c03c845d0e1208a40b583870c6a173c00381c701460c44173841d02f5009600a82150cda12cc30f852f032e0ef4152858107ca1bec20182c507d202241cb807d0526181a011c5870cda00d42c28081002a03f40e0836b0042164c18985e50d7e162c2ea80230b3212cc30f818b07b215a40da80270052021a011c3370556117c24d40218856132435c864b0bc9004e1778587006a16142158081002a163c01b859908be004c2c480210d121d1c0118331004a029c059804d000e070c0178593024613241b881b50bea01ec09d820f047e08f4147825d080e0b32017c02f0d4e09742ea85370452188c2be80ce804b117c34480230e8e04e420f812f000e070c012859301ea00ba012c12306e21d22011c081016a141426686690b26162c2ea841d067e0aac19283bd05750086009858905de161c0908019004202d41b080ca80430bbc2c380370026162401185930032009401a85850b32117c00a858f085600bc12e85d5052a06fc2938643070e0e4c2c081670caa122c14e82bd01ce001c04f8020805f0f0c19f8081088e117415d855902d60aac2f483690b16107c134861480471324092850480270bbc2c380350b0a00dc2cc845f002a163c0408265068a111c2ac855b0ac613e42bb856f0a1e148401785930246132401f802d002602d40ce835b0bca16d43a480c7016e0ebc0524013802a1ac422f80c10b0e015c0b582a9092e12541e583c90abe008c30384e30376004c0f24057802a1ac40fb81b50b0201ec3968333032a03c4273403f8246077434481b5062e04ec04381d90be601b4037825b0b1500be04080370b3200541778587006a16142c7834504ca111c2ac85770d62158429c85630a42143c2f486bb007e16040178391071201740168057014e1a9c05a405d842a016e153860680af045c0b38689027e06bc0368086805f0854060870900660fac05a83bd09ca00b4017868903c60da40e585e6807f005410a83930e120f941f583c1021603b415381d309ba1bc40fa40378b1e0bbc2c38081002a118c259861f0b820ef40b38581006e162408a83450b260e4c10a8549041900de17785870b82163c0b385810966118c30f83bd031610ac0408015006e164c19f8393007e111c2ac855b0ac217a42b785390ada190c1f3813906c2040c2da403f8e8e09742ea82290b9e1ba4003403783161d1c2e081670966118c21581230c2217e41b886a90bca145c292813b007e00dc052800f03ce07ba01ac1630069005602d8014803f149c29884f90aee13cc0aa806501e2007c02b85670216037a02dc4b109961a0201ec01b0b0d005621580e50b2a00542c98147053e1a3c34a803d029e120c02e858f07660e8c0fd805b00ea166418e86bd00f103f6069828080f3162c2c481d7009603f203ac2b30a5d012e1a580810095016e12e805b044a152a02dc2b1045e039c14682e10106016a02ec29f01ca165434a868f00ba097403a86bd047208b42a581c30346001a02ec0e50b2a00542c9833f05fa0a7c0a78483028e01e40b385810d2a1a3c04086bd00ba0ee41bd837d088e156c2b7821709e101760728595053e053c24186950d1e18c41c386bd0412017411c858b045a09bc3028589014e10d405a414f828e03942ca807902ce160414f8081002a164c20b866d0b1e0cfc1c9807504ba) (q (ReplayFast.packedGroup 6 0x60204fc05d013d044e3478112824f044c08a81550d1d046e34a8112818b046406241158c1e044e2ca816900b102ae05585e080070874001867a81b70cfc1c7804e814702cc05140b78b1e036c05b8592805704ec1ac8197040a00aa03dc17f01ae01ec0c886cc81c7134413a408380a602141b7805d0c3201440b981190241014e0aa816d01061b34059861d02721a5c097812101c6014a081c2a5024205dc1de81148007000c16f400b801608f2074c16b0bb2034a072c15b02f503160ad81808147058409c4097854a025a015c02b0206051c09d817a810b05540b681b48007000c074402b82ce058c015406f86e20874269860c800700140018136809f1774223401d885e165c0de84ea801b0d6c05a80c68007046c36f800d000600540bf820b053607ec028804e8007048c269818d05ae06d429a808501060b4c059861b08e203140ec801d0006049c029400d82360034269812300de05540da853505a6053c0bb406f8236003436f80490246082c00a80e500de0c1c05180fd016a1b1c32b40a386ca1b7c09184d3002a061c16b81b50126028c04282db03d604ac1f081da81cb046c00686df009200142ca8015073a0c542cb83a50b1d003608d80050b2a082c00a829b03f60e7418a804f001a006c0ac85b0801b039408d839d06fe0dec027817b030605840af82d105a6038c0158113034600340be41878d12061c0d3822103160ff2090c1550301046e002828a8207048408d81fa803f001400f828a80ef09a403b401f803e1414074c0050ddd025617c8094808310ac233401f81aa0534020801f0b110106264804101d2167a020c0150cda07141d3835102060f3402040e9899206740e2858e803f005404084c9068a032c2ad856f0afe067400f80e903f610ac14e85a90ca1065e1ac8240831b048c18b418589921ae20acc3a50b5d03fe0ef822281ef0d4c07f80f6827f085432c40bd827e02f407d815880d30f0c2b585730bd215dc29c843f0d6a01a428140bd823204fc0c24077817a075403b8645031906561de82a50305064e213827306e6112a0c7c25900ee063624782bc8317123c1ee4189891e0f6a0c2c4ab0b31060e25185988303129c2cc417b894a16620bbc4a90b3105ce15b859882db12fc2cc4169896e16620b3c18f0b31058e0c6859882c306642cc415f833616620adc1850b3105560c58598829f0f4c2cc4149879e16620a3c3d10b3104fe0c98598827712f42cc413589661662092c4b90b3104862368598823711ac2cc411988de166208bc4630b31045621e82488223098c123410f885e0aea086c43d04f103860d580e0806f10ac01b40bb86a602ea083c39305e9040e214838281d310ac07440f982461a62047c043011d03de21285c481b70d1c06d40f581ee16640d0873881cf052c07340ed819e1652073c1410b32068439c859481cb12ec2cc40e3856a1662020c04107ed038634481a704420ffa06ec14d0b29036e28d80050b6e0d242e540d5800a1652067c0050b2502b61148269067101ae2dc806b0b85009610b802502ca149c05681350432084c2bb86f480d301a401940cd851203e2065c3450d19030e21786ba817b08a408840bb85e218b42fe844901fe14ea05bc3410b3902a610d84108127048c1b282cf0a6900160548587099e182c049858b0176097c00282ab016e05b42bf84570152161c267842709b20cf41b1858f05d20c2c09885130c9a15ac2bb8160817702a42c384cf00b1024e05485870b1209cc04940b7816e05b42bf40b78b2e02c601186ca800b00142cc40a9800a110c27a4005800a1ce2018c0230b05001605880a90062030425a8583000a0162058c143006102a625a860a806312d40e4857e800b00c40c581d7015202ec1e98005016218f402986a902b60fc43a240b1831602f2002c005025e1012018c18b06da0fb404986cf0e8a104c20687150062056c09c85f90d2102a60c586330a79029e1b28270814b16b426285b88137119404d40298052160201bc0370b01028e06e84d4813f06042c0409b852e1602047c2310b0102262c68580810f04642c0407b8a9a160203cc65d0b0101d631b858080df03741dd405d822e160202bc3b70b01014606e8168809f0e842c0404981c61602023c09b0b01010e08d8580805b0c9c0248320805319b42f14025858e1a9a00cc445029a052c0a2826104ca097404084430b12161c2ea8583051613340098597004a161431c817f0322147c028804f0c461d1c14c8619000e04f42c7801904a2164c1c7847d0ae614042778217005900660e18019009e014409580130b2e027c06185810472141c0f981f1074a13f40af821f04a6036c2cc4025828a160c2ea80130b2e09942c4814b0b0e110c14584cd088a0534130825d0102116414c865f0ad615c42f4852b05e6163c17480430b020094014802d013e1b5418180070b2606e407383710472081c13d82a2805b16242c38581004a00a408b84cd05d2043c06280cd014e15b41b8831b0b26072c0e7838f078a07b42fb85090cea188c27b802d0219010e1cc86408053005c00c8007025e0f82012c12d0e8e02c41f08189003214ca010c0150b2d007e01186ef08ca011c2c985e50cda163c01285810726005423185990046160c234858502e618fc0fe843b08aa105c2068029008615fc1a18109003e) (ReplayFast.packedGroup 6 0x400180cf0b2215fc2c4835f0b6605c200cc0010d1e00f401b84430516000c00c8001085e163c22b82990cb61884198802f0109006e31d8005003500562c8800500020cb405b82c3059e02d400a401b816a0d7c16782c3002b0c9c19482f703110036213826b04521c7c11e828f037214b2001c001001a08ac0a68002801b000c060802d0515002e26884e8800715fc000803d0016038c2ca801300ba068400580030002163c217833f00420e3c006868f0b0a177c2b5857309f215dc29c80c300ca03a401983c306c216d4334400d802601ec347400b8002006c010800b0b0e00b42ca400b800210bc22180030b1e0e3c22b80130dde183c02e807b0b0a177c329856b04ba152c27c8229052a02d40d6800d082604b40058006801b02d40d6801300020f84334808702d6001c05f848d008e0262001c57f000200f406785950b26134c00980430002008422b842f001a09bc07c806f00060e1c1de82a50e02124a006c001085e164c269858f019e004c2c481450dde027c2c2800d002a162c21981cd0222156427c85e90aee03c41bc82c90922023405740158026134c00681d90dbe0004021801504ce08a412a82a5004e05ac0d48689003a088406440278452099c2698535036a009c16986db07c1003636f804306b60634006804901c1009613e818f04a9004e01286950002004c22b8053004a10bc2c786530062077401a80010026115c029802507be0214221858f04ba152c37783a5061608a408e80b505d619c42c2856b0ae213e42958107037206ec11e8413027205ac1d54031806a009434a8589006200fc13780010026115c02980250886163c33886ef0ad615c406985e90a560da40838413083e180a01fc05f002500c60098053004a04042c74013802600842c780530002009421783df010a0e4c13280cb042a10042ac855b0ac615842bb856f0a4214e408386b30bfe03bc0dd82150aaa1bec030805a80270084009814d0049004e0128031007e16e400985a4807f00c401a8053000200942c78393024e00fc02c80130b4613342e140598b5601dc2d3403f8b1e009402983930002049c1ef8085085e0aac1308685080215642ad8561021e14542bb856f0a720f1c2ab83010bfe1024122806703a100d601e800080630514012c0010282161c2ca802d00a6000401884570b1e00941a18063006a1b22018c03f0062165a01fc143004b165400081410b0e0094016c4d100b100962ca858f0002009422b80530daa018c1c9802d0b120d0410a830b0da20b9c1de85830afe0fd4278402d8b1e014c0318589068201b2012c0210b2a109c03180010282161c02983df0b1e009401f85a30b7216ac10a81650d3a0d7c05a82c3059e00b4350403f800205042c3859500a6109c2c784c5007e018c2c440258b2e165400081410b0e109c029858f098a009401fc21502ca00fa012c59500c600040a085b9014a167421180250d3901b602982150002115c2c783930616022c33b82ed0ad60414085857709ae05e2031c06300da16442ca406d8002014c1c5858e80c7165431d857e80bf000422b80530daa163a012c00100a600942c7405380a6163c07684430002017c23983a50b26183c37786950dbe0474028405f8042014e0768001085e163c221805308ae0e9414c86210b26183c34a802f0ddd014e07684430dde00de0098596805f14142c4402b82aa017408c80d70c7204ac08e8543035e01b405e828702510006000814d0002163c017809700a602042ca80ed024a0d0c1c78299057e11f428c85210ae2109c305852b089e162c35984e10d8609cc07f8588800300bc000809700a6163c14c80370afe01740318593027600ac22c858502b6035c0d8402b81020a64310858900be00aa031c0810032036a02fc331003211e201bc02f00a60a642c78001012e06842bf859501da04942138193071e11f4227844d0b1215cc2ba825d065a085429c85210cfe0b140778675059a018c272402f8b2e000404b8135022e00da015c147026200aa000c0ab029a000404080ab088600bc04b80530b1e006402f80850236165a02fc57f0dde05540c6401f82320392000c0ab005e025c00f8117026a02142c7808100a6164c1c98019088e15942ad85630ac213cc2b785210a72041c18085ff05da135c000807d00be139c08280de8003033400040b180461bba055c02f012e014c2c780ab01aa049405880ed072604241a18597053219d410a85790b1102c605880aa81ab0374055c57f005e025c2ca8125084e1a7201fc69d0afd00be029858f007e00bc2cb8019022900be017803f80a6163c01f80d50156037206ac0b1007f15fc2c78053007e1654055c0cf042e14ac2b880d10b2d00fe04b80530b1e04d409b80d50b261654371825d004616243058583065e020417482170a4e17a42c581cd021a0de40ba803f015504de2ca83730cc904561cc8114824f006408a411b87320a640274115866210c4333410181020cfc1c980190d49025e04b86e5006100062eb8000819b085437d819507c9025e2cb8587012e052c07640978b0e052c2c3858f071e067c02985950c76162410a8299020211f412f85750b16148404b80cc82270d7c3454053802a014a042c58f067e164a029c11b022a049c0898053010a017409b8127022a05b402881b2826f04640b6861902e6))) (q (ReplayFast.packedGroup 5 0x1622007c001000e165421b858906761a342ad85ed0a26165a004c001000e164c01384c9003a01dc09183ff040600ea003c001001e001c262803303b60022007c0b1000f001c00784d1008d003e06e8001000e01a40ed857f04de017c01c8017001d001e0038001001201a40ed40098c760022003c59705161654000805f00360a6403481db0b7a17543778133003200dc2c9812308c200d42c58007025e0114051804c808b0a640d0845709d61684155856b0aea17ec07985770a42018403f80510c9100de0008337006d006602f801900ba019401a80c70a4a001c059804c808301cc07d8156807f0d3409f4029899600a201bc395009d003e373806280070e54392400180060204007805b00060124009805300b20004262844b0932024433e8327006e0252007c0030092004c040800f024a1132007c0030102165c22b8049055a110c0768053001e0e54045856b02de0b0c2bb85cd0b15003e00180810002160c042804480030124002801300a611341618451024a01ac191844900f207e41bd8001007e003c3098040810b012403282c300d5000e2ca860f0dde000c1454027804e164a040c0f50b0d01f6376858880a301440a8815c80f3014c193832301720e040c4400181ee000203bc185000101d6335800080df029c000406d81520002035c0bb000101a6056800080cf024c000406581420002014c0290001018e19c800080bf0274000405b8cda000202cc4210001015e38b800080a70bc4000404986a60002023c1530001010e047800080831cdc000403f8466000201ec0890001002600480008073092c00040378c02000201ac13d000100ce1368000806301d4000402f873a0002013c365000100761d3800080370704000401986d6000200ac4250001004e2168000801b0a3c3124003800203f401c4001800200641158013004e109c0188003000200642c780ed0e82165a001c01d0046000400c822b003a009c00a85910b1e006c00180ed0b12165c1c78457053211ec28e85b3001a162a00dc0190026000404081410006163c2ca80cf00360f0c1978035005e115c14c851307ae0e141c7856b0ae615d407581e90aee14e429082af006500d62138001003208ac0098030805f109c06780030002168c31d81d900d600961358229004a1bca00dc001003208ac2ca801b0afd00762c1801d004e050c00080190456109c009802f006313141868041013607ec00080190456004c02b82a100f100be2c780cf065e000400182e900320504009859708ae144c1c78068803b160c0a1801d004e165c089857e804f00642ca401d8002006400182990a2615d429081430b2a) (q (ReplayFast.packedGroup 4 0x442c4858b042a00fc00285850cbe11642b5810301b100460018009024a015c2bf400f80060024092805700a9001606b8004801b000c00481250c150016000800300120494002815b003e01040624009800600b40008007000600140ec800905f6164a004c0150049000e2ca800900420024001816d08e61bbc0418694800705340048021000200440078007001a090c2a580030d25003e006800f028a160c00080070486152c0258588801b162c0088009000e0034010800103b2115c038856b0aee1ad4152839a801b15fc00480290022165c000800904ce004c00381d908ae1bbc03d85ef0b0a0a9435a857b0bda003435e40118b2615fc00480270dde134c00380670dbe00040c3802f01c1003e000859302620024269800703b2003c2a5857f004e01940368013073601bc15881fa801f000400485930862005c19d84470ac6143c2bf84d3007a010c0dc820f03ca004401840098b2a1bbc011869500021bbc00483df001e001c03e86930ab617b42cb80d10056047a004c0190046006c00c80090835006e00c80230032003c2c9859b026a007403b802702460fe40a485e480331654000800f000e01f437785930b120cec2cb8001027610c414c865b088e053402784550ac615fc1c381210a4201d4152873e801f02c40074017800e) (ReplayFast.packedGroup 1 0x1ce161c00180150016003c00080230b2d000600080030012049400a800f089e0974226832d02aa003414c8007019e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456849 : (runProg 5 (evenMask 217) (s2456849,get4 s2456849 0) p2456849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h14 h26 h28 h58 h64 h76 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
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
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3895 u12 12) u76 76)
  have u67 := (R (R Z3896 u12 12) u76 76)
  have u33 := (R (R Z3946 u12 12) u76 76)
  have u97 := (R (R Z3947 u12 12) u76 76)
  have u39 := (R (R Z3949 u12 12) u76 76)
  have u103 := (R (R Z3950 u12 12) u76 76)
  have u106 := (R (R (R Z3951 u12 12) u42 42) u76 76)
  have good : Claims4 f s2456849 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R u101 Z1932 101),(R u57 Z2919 57),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R u14 Z774 14),(R u101 Z2311 101),Z3199,(R u14 Z774 14)⟩,⟨(R u71 Z1175 71),(R (R Z2563 u18 18) u58 58),Z3619,(R u71 Z1175 71)⟩,⟨Z1581,(R u101 Z2740 101),(R (R Z3941 u12 12) u76 76),Z1581⟩⟩,⟨⟨Z285,Z2057,(R (R u121 Z2945 121) u123 123),Z285⟩,⟨Z903,(R u106 Z2372 106),Z3253,Z903⟩,⟨Z1225,Z2632,Z3762,Z1225⟩,⟨Z1606,Z2783,Z3996,Z1606⟩⟩,⟨⟨(R u71 Z370 71),(R u106 (R Z2169 u74 74) 106),(R u57 Z3015 57),(R u71 Z370 71)⟩,⟨Z970,Z2435,Z3301,Z970⟩,⟨(R u28 (R u26 Z1395 26) 28),Z2659,Z3809,(R u28 (R u26 Z1395 26) 28)⟩,⟨(R u106 Z1752 106),Z2808,Z4144,(R u106 Z1752 106)⟩⟩,⟨⟨(R u7 Z713 7),Z2229,(R u57 Z3123 57),(R u7 Z713 7)⟩,⟨Z1117,Z2484,Z3339,Z1117⟩,⟨Z1528,Z2683,Z3862,Z1528⟩,⟨Z1839,Z2862,Z1839,Z1839⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1937 101),(R u57 Z2926 57),(R u65 Z64 65)⟩,⟨(R (R Z807 u76 76) u78 78),(R u101 Z2320 101),Z3208,(R (R Z807 u76 76) u78 78)⟩,⟨Z1195,Z2588,Z3651,Z1195⟩,⟨Z1585,Z2754,(R (R Z3948 u12 12) u76 76),Z1585⟩⟩,⟨⟨(R u71 Z330 71),(R u121 (R u106 Z2093 106) 121),(R u121 Z2977 121),(R u71 Z330 71)⟩,⟨Z921,Z2385,(R Z3262 u123 123),Z921⟩,⟨Z1232,(R Z2645 u123 123),Z3776,Z1232⟩,⟨Z1635,Z2791,Z4047,Z1635⟩⟩,⟨⟨(R u65 Z428 65),Z2194,Z3095,(R u65 Z428 65)⟩,⟨(R Z1020 u92 92),(R Z2459 u64 64),Z3305,(R Z1020 u92 92)⟩,⟨(R u28 (R u26 Z1405 26) 28),Z2663,Z3828,(R u28 (R u26 Z1405 26) 28)⟩,⟨(R Z1761 u97 97),Z2817,Z4154,(R Z1761 u97 97)⟩⟩,⟨⟨(R u7 Z725 7),(R u106 Z2251 106),(R u121 Z3138 121),(R u7 Z725 7)⟩,⟨Z1128,(R u57 Z2490 57),Z3385,Z1128⟩,⟨(R (R Z1551 u78 78) u90 90),Z2688,Z3868,(R (R Z1551 u78 78) u90 90)⟩,⟨Z1853,(R Z2884 u64 64),Z1853,Z1853⟩⟩⟩,⟨⟨⟨Z141,Z2022,(R u121 Z2933 121),Z141⟩,⟨(R u65 Z840 65),Z2332,Z3231,(R u65 Z840 65)⟩,⟨Z1213,Z2592,Z3663,Z1213⟩,⟨Z1590,Z2765,(R (R Z3955 u12 12) u76 76),Z1590⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z2106 121),(R u57 Z3001 57),(R u7 Z341 7)⟩,⟨Z945,Z2409,Z3293,Z945⟩,⟨(R u121 Z1279 121),Z2649,Z3783,(R u121 Z1279 121)⟩,⟨(R Z1654 u92 92),Z2795,Z4077,(R Z1654 u92 92)⟩⟩,⟨⟨Z538,Z2205,(R (R Z3102 u92 92) u123 123),Z538⟩,⟨Z1025,Z2463,Z3309,Z1025⟩,⟨Z1447,Z2674,Z3832,Z1447⟩,⟨(R (R (R Z1788 u3 3) u33 33) u39 39),Z2837,Z4161,(R (R (R Z1788 u3 3) u33 33) u39 39)⟩⟩,⟨⟨(R u71 Z742 71),(R u106 Z2261 106),(R u121 Z3149 121),(R u71 Z742 71)⟩,⟨(R u7 Z1145 7),(R u121 Z2516 121),Z3500,(R u7 Z1145 7)⟩,⟨Z1563,Z2692,Z3876,Z1563⟩,⟨Z1868,Z2892,Z1868,Z1868⟩⟩⟩,⟨⟨⟨Z186,Z2031,(R u121 Z2941 121),Z186⟩,⟨Z859,(R u14 Z2345 14),(R Z3235 u64 64),Z859⟩,⟨Z1220,Z2616,Z3722,Z1220⟩,⟨Z1597,Z2771,(R (R Z3959 u12 12) u76 76),Z1597⟩⟩,⟨⟨(R u71 Z366 71),(R u106 (R Z2165 u74 74) 106),(R u57 Z3011 57),(R u71 Z366 71)⟩,⟨Z961,Z2420,Z3297,Z961⟩,⟨(R (R Z1389 u92 92) u123 123),Z2653,Z3789,(R (R Z1389 u92 92) u123 123)⟩,⟨Z1712,Z2802,Z4112,Z1712⟩⟩,⟨⟨Z644,(R Z2220 u123 123),(R u57 Z3112 57),Z644⟩,⟨(R Z1072 u69 69),Z2474,Z3320,(R Z1072 u69 69)⟩,⟨Z1495,Z2679,Z3858,Z1495⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2855 u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u71 Z751 71),(R u37 Z2290 37),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u71 Z751 71)⟩,⟨(R u71 Z1167 71),(R u121 Z2529 121),Z3589,(R u71 Z1167 71)⟩,⟨Z1571,Z2722,Z3881,Z1571⟩,⟨(R u101 Z1901 101),Z2907,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1933 101),(R u57 Z2920 57),(R u65 Z21 65)⟩,⟨Z794,(R u101 Z2313 101),Z3205,Z794⟩,⟨Z1182,(R (R Z2565 u18 18) u58 58),Z3620,Z1182⟩,⟨Z1582,(R u101 Z2742 101),(R (R Z3943 u12 12) u76 76),Z1582⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z2058 u103 103),(R u121 Z2973 121),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z906,(R Z2379 u78 78),(R Z3258 u123 123),Z906⟩,⟨Z1226,(R Z2641 u123 123),Z3763,Z1226⟩,⟨(R u28 Z1612 28),Z2784,Z3997,(R u28 Z1612 28)⟩⟩,⟨⟨Z386,Z2170,Z3052,Z386⟩,⟨Z1000,Z2440,Z3302,Z1000⟩,⟨(R u28 (R u26 Z1396 26) 28),Z2660,Z3823,(R u28 (R u26 Z1396 26) 28)⟩,⟨(R u106 Z1753 106),Z2811,Z4145,(R u106 Z1753 106)⟩⟩,⟨⟨(R u7 Z714 7),Z2231,(R u121 Z3132 121),(R u7 Z714 7)⟩,⟨Z1120,Z2485,Z3353,Z1120⟩,⟨Z1530,Z2684,Z3863,Z1530⟩,⟨Z1843,Z2863,Z1843,Z1843⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1939 101),(R (R u57 (R Z2929 u25 25) 57) u58 58),(R u65 Z65 65)⟩,⟨(R (R Z810 u76 76) u78 78),(R u101 Z2322 101),Z3209,(R (R Z810 u76 76) u78 78)⟩,⟨Z1198,Z2589,Z3653,Z1198⟩,⟨Z1586,Z2757,(R (R Z3952 u12 12) u76 76),Z1586⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2978 106) 121),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z932,Z2388,(R Z3263 u123 123),Z932⟩,⟨(R u121 Z1274 121),(R Z2646 u123 123),Z3778,(R u121 Z1274 121)⟩,⟨Z1636,Z2792,Z4048,Z1636⟩⟩,⟨⟨Z493,Z2195,(R Z3099 u123 123),Z493⟩,⟨(R Z1021 u92 92),(R Z2460 u64 64),Z3306,(R Z1021 u92 92)⟩,⟨(R u28 (R u26 Z1407 26) 28),Z2664,Z3829,(R u28 (R u26 Z1407 26) 28)⟩,⟨Z1765,Z2824,Z4155,Z1765⟩⟩,⟨⟨(R u71 Z733 71),(R u106 Z2252 106),(R u121 Z3142 121),(R u71 Z733 71)⟩,⟨(R u7 Z1135 7),(R u57 Z2493 57),Z3386,(R u7 Z1135 7)⟩,⟨Z1553,Z2689,Z3873,Z1553⟩,⟨Z1865,(R Z2885 u64 64),Z1865,Z1865⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),Z2025,(R u121 Z2934 121),(R (R (R Z162 u2 2) u3 3) u12 12)⟩,⟨(R u65 Z849 65),(R u14 Z2333 14),(R Z3232 u64 64),(R u65 Z849 65)⟩,⟨Z1215,Z2593,Z3670,Z1215⟩,⟨Z1592,Z2766,(R (R Z3956 u12 12) u76 76),Z1592⟩⟩,⟨⟨(R u7 Z344 7),(R u106 Z2145 106),(R u57 Z3002 57),(R u7 Z344 7)⟩,⟨Z948,Z2411,Z3294,Z948⟩,⟨Z1341,Z2650,Z3784,Z1341⟩,⟨(R Z1655 u92 92),Z2796,Z4108,(R Z1655 u92 92)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z2214,(R (R Z3103 u92 92) u123 123),(R (R Z541 u67 67) u76 76)⟩,⟨Z1028,Z2465,Z3310,Z1028⟩,⟨(R (R Z1469 u25 25) u30 30),Z2675,Z3833,(R (R Z1469 u25 25) u30 30)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u39 39),Z2841,Z4166,(R (R (R Z1791 u3 3) u33 33) u39 39)⟩⟩,⟨⟨(R u71 Z746 71),(R u106 Z2263 106),Z3158,(R u71 Z746 71)⟩,⟨(R u7 Z1149 7),(R u121 Z2519 121),Z3534,(R u7 Z1149 7)⟩,⟨Z1566,Z2693,Z3877,Z1566⟩,⟨Z1870,Z2894,Z1870,Z1870⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z2051,(R u121 Z2942 121),(R (R Z188 u67 67) u76 76)⟩,⟨Z891,(R u106 Z2356 106),(R Z3236 u64 64),Z891⟩,⟨Z1221,Z2618,Z3758,Z1221⟩,⟨Z1598,Z2772,Z3982,Z1598⟩⟩,⟨⟨(R u71 Z367 71),(R u106 (R Z2166 u74 74) 106),(R u57 Z3012 57),(R u71 Z367 71)⟩,⟨(R Z964 u67 67),(R Z2430 u103 103),Z3298,(R Z964 u67 67)⟩,⟨(R (R Z1390 u92 92) u123 123),Z2655,Z3791,(R (R Z1390 u92 92) u123 123)⟩,⟨Z1724,Z2804,Z4141,Z1724⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z2222 u123 123),(R u57 Z3116 57),(R (R Z646 u69 69) u78 78)⟩,⟨(R Z1075 u69 69),Z2476,Z3327,(R Z1075 u69 69)⟩,⟨Z1496,Z2680,Z3859,Z1496⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2856 u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩,⟨⟨Z758,(R u101 Z2304 101),(R (R Z3183 u30 30) u58 58),Z758⟩,⟨(R u71 Z1171 71),(R Z2537 u97 97),Z3596,(R u71 Z1171 71)⟩,⟨Z1572,(R u101 Z2729 101),Z3882,Z1572⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2909,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u101 Z1934 101),(R u57 Z2923 57),(R u65 Z31 65)⟩,⟨Z804,(R u101 Z2316 101),Z3206,Z804⟩,⟨Z1186,(R (R Z2567 u18 18) u58 58),Z3632,Z1186⟩,⟨Z1583,(R u101 Z2745 101),(R (R Z3944 u12 12) u76 76),Z1583⟩⟩,⟨⟨(R u71 Z320 71),(R Z2059 u103 103),(R u121 Z2974 121),(R u71 Z320 71)⟩,⟨(R Z915 u90 90),Z2382,(R Z3259 u123 123),(R Z915 u90 90)⟩,⟨Z1227,(R Z2642 u123 123),Z3764,Z1227⟩,⟨(R (R Z1630 u30 30) u64 64),Z2788,Z4038,(R (R Z1630 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z2191,(R u28 Z3072 28),(R u65 Z424 65)⟩,⟨(R Z1017 u92 92),(R Z2456 u64 64),Z3303,(R Z1017 u92 92)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z2661,Z3826,(R u28 (R u26 Z1398 26) 28)⟩,⟨(R u106 Z1755 106),Z2813,Z4146,(R u106 Z1755 106)⟩⟩,⟨⟨(R u7 Z720 7),Z2240,(R u121 Z3136 121),(R u7 Z720 7)⟩,⟨Z1122,Z2487,Z3382,Z1122⟩,⟨Z1535,Z2686,Z3864,Z1535⟩,⟨Z1844,(R Z2880 u64 64),Z1844,Z1844⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 Z1940 101),(R u121 Z2931 121),(R u65 Z67 65)⟩,⟨(R u1 Z823 1),Z2325,Z3210,(R u1 Z823 1)⟩,⟨Z1203,Z2590,Z3654,Z1203⟩,⟨Z1588,Z2760,(R (R Z3953 u12 12) u76 76),Z1588⟩⟩,⟨⟨Z334,(R u121 (R u106 Z2100 106) 121),(R u121 (R u106 Z2980 106) 121),Z334⟩,⟨Z935,Z2389,Z3291,Z935⟩,⟨(R u121 Z1276 121),Z2647,Z3780,(R u121 Z1276 121)⟩,⟨Z1641,Z2793,Z4067,Z1641⟩⟩,⟨⟨Z531,Z2201,(R (R Z3100 u92 92) u123 123),Z531⟩,⟨(R Z1022 u92 92),(R Z2461 u64 64),Z3307,(R Z1022 u92 92)⟩,⟨(R u28 (R u26 Z1409 26) 28),Z2666,Z3830,(R u28 (R u26 Z1409 26) 28)⟩,⟨Z1773,Z2833,Z4158,Z1773⟩⟩,⟨⟨(R u71 Z736 71),Z2257,(R u121 Z3143 121),(R u71 Z736 71)⟩,⟨(R u7 Z1137 7),(R u57 Z2497 57),Z3390,(R u7 Z1137 7)⟩,⟨Z1557,Z2690,Z3874,Z1557⟩,⟨Z1866,Z2886,Z1866,Z1866⟩⟩⟩,⟨⟨⟨Z179,Z2028,(R u121 Z2939 121),Z179⟩,⟨(R u65 Z851 65),Z2343,(R Z3233 u64 64),(R u65 Z851 65)⟩,⟨Z1217,Z2594,Z3716,Z1217⟩,⟨Z1594,Z2768,(R (R Z3957 u12 12) u76 76),Z1594⟩⟩,⟨⟨(R u71 Z362 71),(R u106 Z2148 106),(R u57 Z3003 57),(R u71 Z362 71)⟩,⟨Z952,Z2414,Z3295,Z952⟩,⟨(R u28 Z1346 28),Z2651,Z3786,(R u28 Z1346 28)⟩,⟨(R Z1657 u92 92),Z2797,Z4110,(R Z1657 u92 92)⟩⟩,⟨⟨(R u14 Z602 14),(R Z2217 u123 123),Z3105,(R u14 Z602 14)⟩,⟨Z1032,Z2470,Z3317,Z1032⟩,⟨(R (R Z1470 u25 25) u30 30),Z2677,Z3840,(R (R Z1470 u25 25) u30 30)⟩,⟨Z1799,Z2843,Z1799,Z1799⟩⟩,⟨⟨(R u71 Z748 71),Z2266,(R (R Z3179 u58 58) u64 64),(R u71 Z748 71)⟩,⟨(R u71 Z1163 71),(R u121 Z2523 121),Z3545,(R u71 Z1163 71)⟩,⟨Z1568,Z2696,Z3878,Z1568⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2903,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z2054,(R u121 Z2943 121),(R (R Z189 u67 67) u76 76)⟩,⟨Z894,(R u106 Z2361 106),Z3246,Z894⟩,⟨Z1222,Z2619,Z3759,Z1222⟩,⟨Z1600,Z2780,Z3987,Z1600⟩⟩,⟨⟨(R u71 Z368 71),(R u106 (R Z2167 u74 74) 106),(R u57 Z3013 57),(R u71 Z368 71)⟩,⟨(R Z966 u67 67),(R Z2432 u103 103),Z3299,(R Z966 u67 67)⟩,⟨(R (R Z1391 u92 92) u123 123),Z2657,Z3792,(R (R Z1391 u92 92) u123 123)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u42 42),Z2806,Z4142,(R (R (R Z1734 u2 2) u33 33) u42 42)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z2223,(R u57 Z3117 57),(R (R Z647 u69 69) u78 78)⟩,⟨Z1076,Z2479,Z3328,Z1076⟩,⟨Z1497,Z2681,Z3860,Z1497⟩,⟨Z1818,(R Z2858 u103 103),Z1818,Z1818⟩⟩,⟨⟨(R u14 Z762 14),(R u101 Z2307 101),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u14 Z762 14)⟩,⟨(R u71 Z1172 71),Z2541,Z3610,(R u71 Z1172 71)⟩,⟨Z1574,(R u101 Z2732 101),Z3883,Z1574⟩,⟨Z1905,Z2910,Z1905,Z1905⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u101 Z1936 101),(R u57 Z2924 57),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R Z806 u76 76) u78 78),(R u101 Z2317 101),Z3207,(R (R Z806 u76 76) u78 78)⟩,⟨Z1194,Z2586,Z3645,Z1194⟩,⟨Z1584,Z2753,(R (R Z3945 u12 12) u76 76),Z1584⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z2076 57),(R u121 (R u106 Z2975 106) 121),(R u71 Z321 71)⟩,⟨Z917,Z2383,(R Z3260 u123 123),Z917⟩,⟨Z1228,(R Z2644 u123 123),Z3775,Z1228⟩,⟨Z1634,Z2790,Z4042,Z1634⟩⟩,⟨⟨(R u65 Z427 65),Z2193,(R (R Z3073 u58 58) u64 64),(R u65 Z427 65)⟩,⟨(R Z1018 u92 92),(R Z2458 u64 64),Z3304,(R Z1018 u92 92)⟩,⟨(R u28 Z1401 28),Z2662,Z3827,(R u28 Z1401 28)⟩,⟨(R u106 Z1758 106),Z2815,Z4153,(R u106 Z1758 106)⟩⟩,⟨⟨(R u7 Z722 7),(R u106 Z2250 106),(R u121 Z3137 121),(R u7 Z722 7)⟩,⟨Z1124,Z2488,Z3384,Z1124⟩,⟨Z1541,Z2687,Z3866,Z1541⟩,⟨Z1846,(R Z2881 u64 64),Z1846,Z1846⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2011,(R u121 Z2932 121),(R u65 Z71 65)⟩,⟨(R (R Z833 u18 18) u25 25),Z2329,Z3211,(R (R Z833 u18 18) u25 25)⟩,⟨Z1209,Z2591,Z3658,Z1209⟩,⟨Z1589,Z2764,(R (R Z3954 u12 12) u76 76),Z1589⟩⟩,⟨⟨(R u7 Z340 7),(R u121 Z2102 121),(R u57 Z3000 57),(R u7 Z340 7)⟩,⟨(R Z938 u3 3),Z2392,Z3292,(R Z938 u3 3)⟩,⟨(R u121 Z1277 121),Z2648,Z3782,(R u121 Z1277 121)⟩,⟨(R Z1653 u92 92),Z2794,Z4073,(R Z1653 u92 92)⟩⟩,⟨⟨Z535,Z2203,(R (R Z3101 u92 92) u123 123),Z535⟩,⟨Z1023,Z2462,Z3308,Z1023⟩,⟨(R u28 Z1412 28),Z2667,Z3831,(R u28 Z1412 28)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),Z2834,Z4159,(R (R (R Z1787 u3 3) u33 33) u39 39)⟩⟩,⟨⟨(R u71 Z740 71),(R u106 Z2260 106),(R u121 Z3144 121),(R u71 Z740 71)⟩,⟨(R u7 Z1139 7),(R u57 Z2499 57),Z3486,(R u7 Z1139 7)⟩,⟨Z1562,Z2691,Z3875,Z1562⟩,⟨Z1867,Z2888,Z1867,Z1867⟩⟩⟩,⟨⟨⟨Z183,Z2029,(R u121 Z2940 121),Z183⟩,⟨(R u65 Z856 65),(R u14 Z2344 14),(R Z3234 u64 64),(R u65 Z856 65)⟩,⟨Z1219,Z2615,Z3719,Z1219⟩,⟨Z1595,Z2769,(R (R Z3958 u12 12) u76 76),Z1595⟩⟩,⟨⟨(R u71 Z365 71),(R u106 Z2164 106),(R u57 Z3010 57),(R u71 Z365 71)⟩,⟨Z958,Z2418,Z3296,Z958⟩,⟨Z1384,Z2652,Z3787,Z1384⟩,⟨(R Z1658 u92 92),Z2799,Z4111,(R Z1658 u92 92)⟩⟩,⟨⟨(R u14 Z609 14),(R Z2219 u123 123),(R u57 Z3106 57),(R u14 Z609 14)⟩,⟨Z1058,Z2473,Z3319,Z1058⟩,⟨Z1494,Z2678,Z3854,Z1494⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z2850,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R u71 Z749 71),(R Z2274 u76 76),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u71 Z749 71)⟩,⟨(R u71 Z1165 71),(R u121 Z2525 121),Z3551,(R u71 Z1165 71)⟩,⟨Z1569,Z2697,Z3880,Z1569⟩,⟨(R u101 Z1891 101),Z2906,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u14 Z261 14),Z2056,(R u121 Z2944 121),(R u14 Z261 14)⟩,⟨Z902,(R u106 Z2367 106),Z3251,Z902⟩,⟨Z1223,Z2627,Z3760,Z1223⟩,⟨Z1603,Z2781,Z3993,Z1603⟩⟩,⟨⟨(R u71 Z369 71),(R u106 (R Z2168 u74 74) 106),(R u57 Z3014 57),(R u71 Z369 71)⟩,⟨(R Z969 u67 67),(R Z2434 u103 103),Z3300,(R Z969 u67 67)⟩,⟨(R (R Z1392 u92 92) u123 123),Z2658,Z3805,(R (R Z1392 u92 92) u123 123)⟩,⟨(R u106 Z1749 106),Z2807,Z4143,(R u106 Z1749 106)⟩⟩,⟨⟨(R u14 (R u10 Z663 10) 14),Z2228,(R u57 Z3118 57),(R u14 (R u10 Z663 10) 14)⟩,⟨(R (R Z1102 u18 18) u30 30),Z2482,Z3331,(R (R Z1102 u18 18) u30 30)⟩,⟨Z1499,Z2682,Z3861,Z1499⟩,⟨Z1819,Z2859,Z1819,Z1819⟩⟩,⟨⟨(R u14 Z773 14),(R u101 Z2310 101),Z3195,(R u14 Z773 14)⟩,⟨(R u71 Z1174 71),(R Z2562 u58 58),Z3613,(R u71 Z1174 71)⟩,⟨Z1580,(R u101 Z2734 101),(R (R Z3940 u12 12) u76 76),Z1580⟩,⟨(R u37 Z1912 37),Z2911,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2456849 ok2456849)
