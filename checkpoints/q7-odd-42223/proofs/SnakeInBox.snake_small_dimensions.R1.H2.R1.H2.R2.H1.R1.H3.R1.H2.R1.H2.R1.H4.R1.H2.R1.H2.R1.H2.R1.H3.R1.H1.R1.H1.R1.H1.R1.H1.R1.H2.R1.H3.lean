import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2186356 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (lf 2886000675) (lf 4899512325) (lf 1941613)) (node (node (lf 1155085) (lf 10200973336) (lf 1155085) (lf 1155085)) (lf 32438747504683) (lf 15906611405) (lf 1007699)) (node (node (lf 86321931657349) (lf 13422362676) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446957) (lf 48934106603593) (lf 3358995)) (node (node (lf 121506572181645) (lf 13422420040) (lf 121506572181645) (lf 121506572181645)) (lf 104466222637226) (lf 106390194929471084095537232) (lf 3547567))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (lf 3557105701) (lf 1646665) (lf 68726792233005)) (node (node (lf 9961593105864873607174) (lf 10469408796) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11068262641749675245580) (lf 62128917192721) (lf 70926889607277)) (node (node (lf 118209782161559) (lf 13893025846) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607917) (lf 14967087323) (lf 3440927)) (node (node (lf 6375596055) (lf 1695868) (lf 6375596055) (lf 6375596055)) (lf 34638576148527) (lf 7315726435) (lf 3260747))) (node (node (node (lf 13221798021) (lf 11543085063) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 114362699792580) (lf 132507192058031)) (node (node (lf 5436219409) (lf 11274715176) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488486540) (lf 5839167571) (lf 70926889525313)) (node (node (lf 10330573015638421454868) (lf 126456320278586) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 169328347856916) (lf 51132995575837) (lf 3375405)) (node (node (lf 53328528793625) (lf 15033401440) (lf 53328528793625) (lf 53328528793625)) (lf 140200551833775) (lf 108203214755541699262988326) (lf 3473751))) (node (node (node (lf 22541666230281) (lf 1106004) (lf 22541666230281) (lf 22541666230281)) (lf 57727649128487) (lf 5436448837) (lf 111225898279995991999184944)) (node (node (lf 84672462880915) (lf 11543150636) (lf 84672462880915) (lf 84672462880915)) (lf 11745452199) (lf 12544200349672429617172) (lf 3547567)) (node (node (lf 120407194837147) (lf 13422362691) (lf 120407194837147) (lf 120407194837147)) (lf 104465886920854) (lf 140202833862875) (lf 3424567)) (node (lf 123705863954585) (lf 12953575585) (lf 7584161833) (lf 3539297)))) (node (node (node (node (lf 548899) (lf 3408241) (lf 548899) (lf 548899)) (lf 11476967587) (lf 112713432342661) (lf 8389501035)) (node (node (lf 42334217805837) (lf 10201096216) (lf 42334217805837) (lf 42334217805837)) (lf 10994736874783114616866) (lf 663631) (lf 679987)) (node (node (lf 1237015) (lf 14362001460) (lf 1237015) (lf 1237015)) (lf 62126769446929) (lf 48934106505241) (lf 3293463)) (node (node (lf 8117414157133615939724) (lf 126457259802696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 104466155389082) (lf 106390194929469984315408416) (lf 3162439))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (lf 3557072901) (lf 44535120453641) (lf 131957302050988)) (node (node (lf 1302663) (lf 10469531676) (lf 1302663) (lf 1302663)) (lf 97318390292645) (lf 123709085556937) (lf 14020102025499227553884)) (node (node (lf 7895918115861830975622) (lf 126456051843126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132504104607889) (lf 1810525) (lf 3211559)) (node (node (lf 10805829783) (lf 15033172052) (lf 10805829783) (lf 10805829783)) (lf 106115691405495) (lf 7315726373) (lf 3244369))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (lf 127004935774371) (lf 114362699792520) (lf 140203773452463)) (node (node (lf 11879456905) (lf 11274838056) (lf 11879456905) (lf 11879456905)) (lf 3288719403) (lf 102157552558725185994768402) (lf 3187075)) (node (node (lf 10268893333) (lf 12885450816) (lf 10268893333) (lf 10268893333)) (lf 1499191) (lf 123709890977949) (lf 3522861)) (node (node (lf 35736342732817) (lf 17047535718) (lf 35736342732817) (lf 35736342732817)) (lf 1581121) (lf 15973802182) (lf 3277149))) (node (node (node (lf 79790579942186610048679940) (lf 15033491552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 10920688686960707141640) (lf 6241755205) (lf 111225898279994892218925104)) (node (node (lf 29139004465171) (lf 11543412780) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 103367511432038939215151126) (lf 3227913)) (node (node (lf 981871590655615122) (lf 14362001475) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499305) (lf 140202699612375) (lf 3359035)) (node (lf 123705863938201) (lf 869299194305052832) (lf 7449976939) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (lf 29139809902627) (lf 56630687899719) (lf 7584194637)) (node (node (lf 112710479126669) (lf 10201235480) (lf 112710479126669) (lf 112710479126669)) (lf 102815948431523) (lf 1712335) (lf 7986667575)) (node (node (lf 47830836387863) (lf 1015860) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783085) (lf 53332287234073) (lf 3490073)) (node (node (lf 2214846491) (lf 688207) (lf 2214846491) (lf 2214846491)) (lf 106115557073053) (lf 1013431976714698912) (lf 3375433))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (lf 92370051022980) (lf 48933166948361) (lf 62129856929895)) (node (node (lf 927837191354318982) (lf 10469670940) (lf 927837191354318982) (lf 927837191354318982)) (lf 103915460059301) (lf 123709085556881) (lf 1711438235534458972)) (node (node (lf 13745439023113) (lf 105565599039546) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 51133398294557) (lf 3408169)) (node (node (lf 12819095707) (lf 2080852) (lf 12819095707) (lf 12819095707)) (lf 140200686117047) (lf 1603340847951921188) (lf 3391829))) (node (node (node (lf 1237127) (lf 12886007872) (lf 1237127) (lf 1237127)) (lf 6715398561535624495238) (lf 876611) (lf 9372026984762097385646)) (node (node (lf 7674638256168252833928) (lf 13892911144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3154468903) (lf 51132995624981) (lf 3285391)) (node (node (lf 10805780617) (lf 13893107776) (lf 10805780617) (lf 10805780617)) (lf 11437260579116744491030) (lf 1826911) (lf 3375413)) (node (lf 53330676293657) (lf 70922862469153) (lf 130857387475110) (lf 3277151))) (node (node (node (lf 92918464454789) (lf 16107233392) (lf 92918464454789) (lf 92918464454789)) (lf 10920940892388331929608) (lf 7315496973) (lf 1085498367919390896)) (node (node (lf 46731190542357) (lf 131952938975276) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622125) (lf 122609976533143) (lf 3244301)) (node (node (lf 10478164982626875818004) (lf 15435874371) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1384601) (lf 9371954918371161129118) (lf 3309887)) (node (lf 106113677861009) (lf 811075) (lf 8255299691) (lf 3408231)))) (node (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (lf 29140078370853) (lf 127008023060679) (lf 62129722466349)) (node (node (lf 253969) (lf 131951596797976) (lf 253969) (lf 253969)) (lf 129205167022243) (lf 1712209) (lf 8389615675)) (node (node (lf 84023517438318590189256710) (lf 12214362166) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766697) (lf 8255168603) (lf 3277083)) (node (node (lf 2080595991) (lf 15435874383) (lf 2080595991) (lf 2080595991)) (lf 35738356244527) (lf 876643) (lf 3490121))) (node (node (node (lf 11074117765) (lf 10201653272) (lf 11074117765) (lf 11074117765)) (lf 56627600613411) (lf 99135754527523827993837576) (lf 132507192090855)) (node (node (lf 3288473609) (lf 131951865233436) (lf 3288473609) (lf 3288473609)) (lf 130304007577765) (lf 132505178546321) (lf 17114579134)) (node (node (lf 18143619751945) (lf 13893058618) (lf 18143619751945) (lf 18143619751945)) (lf 3691405347) (lf 53332555767837) (lf 3522857)) (node (node (lf 14966841503) (lf 14362312790) (lf 14966841503) (lf 14966841503)) (lf 105015911309471) (lf 1892455) (lf 3539285))) (node (node (node (lf 22541129293829) (lf 13422878792) (lf 22541129293829) (lf 22541129293829)) (lf 1384489) (lf 1925325) (lf 62129856716849)) (node (node (lf 82814444134824463330082835) (lf 126455112319016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449600047) (lf 12544200349672429731908) (lf 3350935)) (node (node (lf 10404368998033204142098) (lf 126456722931776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437512784544503480342) (lf 52232909938719) (lf 3506485)) (node (lf 88521357631641) (lf 11806492703664705503264) (lf 62129454243913) (lf 3408225))) (node (node (node (lf 110512261177481) (lf 2080903) (lf 110512261177481) (lf 110512261177481)) (lf 11342749833) (lf 14027432077) (lf 974947)) (node (node (lf 29139004465157) (lf 12482723892) (lf 29139004465157) (lf 29139004465157)) (lf 35737416605737) (lf 14430027926) (lf 3244303)) (node (node (lf 121506840682651) (lf 1015875) (lf 121506840682651) (lf 121506840682651)) (lf 11585104751532957909018) (lf 70925010329693) (lf 3440961)) (node (lf 8264866511433774596240) (lf 46734412161093) (lf 16040960235) (lf 3359083))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 548869) (lf 548869)) (lf 6644129827) (lf 5704884293) (lf 7584194667)) (node (node (lf 24740957921293) (lf 100065759117336) (lf 24740957921293) (lf 24740957921293)) (lf 32438613270563) (lf 14832738445) (lf 1007667)) (node (node (lf 85772108734610) (lf 647220) (lf 85772108734610) (lf 85772108734610)) (lf 35737416572945) (lf 48934106603545) (lf 3211543)) (node (node (lf 6936696433977169445004) (lf 13422461000) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 104466222637210) (lf 106389051217826615441096736) (lf 3178821))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (lf 2751766533) (lf 44535120453701) (lf 132507057873069)) (node (node (lf 1187975) (lf 100066027552796) (lf 1187975) (lf 1187975)) (lf 11068532859376786292772) (lf 101553310987325458780586000) (lf 70926889607261)) (node (node (lf 118209782145171) (lf 12214501430) (lf 118209782145171) (lf 118209782145171)) (lf 132503030833297) (lf 14832853147) (lf 3178785)) (node (node (lf 6375858207) (lf 2080847) (lf 6375858207) (lf 6375858207)) (lf 34638576148511) (lf 7047241797) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 425991) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 936859236700815496) (lf 140203907735727)) (node (node (lf 10805715085) (lf 100066832859176) (lf 10805715085) (lf 10805715085)) (lf 8707709974640019669132) (lf 6107603027) (lf 70926889394241)) (node (node (lf 10330573011789929414664) (lf 131953878499386) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1387137825643986964) (lf 68725718556701) (lf 3391789)) (node (node (lf 53330676293663) (lf 17047486560) (lf 53330676293663) (lf 53330676293663)) (lf 140200551833759) (lf 108203214782563847118569510) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 14362001415) (lf 40133852274697) (lf 40133852274697)) (lf 57727112241161) (lf 6241787981) (lf 111225344864161882050265136)) (node (node (lf 1220629) (lf 100067101294636) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 1761367) (lf 3383707)) (node (node (lf 102814874558611) (lf 13423370312) (lf 102814874558611) (lf 102814874558611)) (lf 12953510041) (lf 140202833862871) (lf 3473719)) (node (lf 123708011454623) (lf 12953559217) (lf 7047028777) (lf 3375461)))) (node (node (node (node (lf 9518817198302440767492) (lf 3441009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11476983971) (lf 109964384813188) (lf 7315742765)) (node (node (lf 9887797112474236461060) (lf 13087473688) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736881380318601250) (lf 647239) (lf 13651140118577370775602)) (node (node (lf 30238247673875) (lf 15033172020) (lf 30238247673875) (lf 30238247673875)) (lf 91882494582086001678942224) (lf 53332287332425) (lf 3375385)) (node (node (lf 8117414155484147122316) (lf 131954818023496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557187757) (lf 123710025212113) (lf 3211591))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (lf 95119098552483) (lf 57729259986953) (lf 130307833036972)) (node (node (lf 1433735) (lf 13087506460) (lf 1433735) (lf 1433735)) (lf 103915728511147) (lf 132505178579145) (lf 1711438235534573676)) (node (node (lf 7896026205551422750854) (lf 131953610063926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7084346957107568115856) (lf 53332555817045) (lf 3227943)) (node (node (lf 12819112095) (lf 15435874388) (lf 12819112095) (lf 12819112095)) (lf 106115691405487) (lf 7046996005) (lf 3342673))) (node (node (node (lf 319495) (lf 12482723847) (lf 319495) (lf 319495)) (lf 127005338443943) (lf 114362699776136) (lf 9372026984762366017742)) (node (node (lf 11879587985) (lf 13087604776) (lf 11879587985) (lf 11879587985)) (lf 3288719399) (lf 51133264076883) (lf 3195139)) (node (node (lf 10805780631) (lf 13087801408) (lf 10805780631) (lf 10805780631)) (lf 34638307581975) (lf 123709890863261) (lf 3178801)) (node (node (lf 53330676293661) (lf 16107143280) (lf 53330676293661) (lf 53330676293661)) (lf 35738356162593) (lf 15973802150) (lf 3162463))) (node (node (node (lf 79791760533807327459983364) (lf 15435874311) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10920940892388331929636) (lf 7315497029) (lf 132507192107217)) (node (node (lf 46731190509587) (lf 117659287601196) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 103367511405016791359471638) (lf 3326217)) (node (node (lf 981886983952621714) (lf 14362894422) (lf 981886983952621714) (lf 981886983952621714)) (lf 1499289) (lf 140202699612319) (lf 3391803)) (node (lf 106113677893777) (lf 565315) (lf 7315742819) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (lf 2751766563) (lf 98530627489893313900199942) (lf 7584194605)) (node (node (lf 112711552868493) (lf 117657945423896) (lf 112711552868493) (lf 112711552868493)) (lf 129204227498147) (lf 1695943) (lf 1684411688424226870)) (node (node (lf 47832447000599) (lf 2080820) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849709) (lf 1794139) (lf 3522841)) (node (node (lf 2214846487) (lf 1695828) (lf 2214846487) (lf 2214846487)) (lf 105565801250972) (lf 123709957996704) (lf 3408201))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (lf 94569275629700) (lf 57729796874249) (lf 62129856897071)) (node (node (lf 1187857) (lf 117658213859356) (lf 1187857) (lf 1187857)) (lf 95119232770189) (lf 132505178579089) (lf 140203773386943)) (node (node (lf 48929945346069) (lf 12482797626) (lf 48929945346069) (lf 48929945346069)) (lf 3557187619) (lf 68725718605853) (lf 3424553)) (node (node (lf 14966579355) (lf 123159664394326) (lf 14966579355) (lf 14966579355)) (lf 140200686117039) (lf 1603338648525766692) (lf 3424597))) (node (node (node (lf 1368199) (lf 1105987) (lf 1368199) (lf 1368199)) (lf 8486285992611741450374) (lf 876635) (lf 9372022478413690945710)) (node (node (lf 1543675923) (lf 11274977320) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 46734814781461) (lf 3293443)) (node (node (lf 720660063086346376) (lf 12885590080) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437512784544503578662) (lf 53332690034775) (lf 3391797)) (node (lf 53330676293649) (lf 1441187619047604256) (lf 7584161895) (lf 3318163))) (node (node (node (lf 110510650499205) (lf 1015815) (lf 110510650499205) (lf 110510650499205)) (lf 10920940892388331913224) (lf 14027432133) (lf 132507124760752)) (node (node (lf 29138736029701) (lf 11543740460) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622121) (lf 14899929286) (lf 3326221)) (node (node (lf 88521223397525) (lf 15436636262) (lf 88521223397525) (lf 88521223397525)) (lf 105565331456152) (lf 9371950412022486253726) (lf 3350935)) (node (lf 123705863905425) (lf 1614019) (lf 7449960491) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3228023) (lf 1597587) (lf 1597587)) (lf 24741763391493) (lf 7896134315035445444742) (lf 8389501005)) (node (node (lf 385041) (lf 10201563160) (lf 385041) (lf 385041)) (lf 1053937981860438178) (lf 62128917192781) (lf 8255266875)) (node (node (lf 84023517546408279781031942) (lf 13087719478) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 97318390276241) (lf 6376087579) (lf 3326235)) (node (node (lf 4228112411) (lf 16107044943) (lf 4228112411) (lf 4228112411)) (lf 35738356244511) (lf 811043) (lf 3162443))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 13221601413) (lf 13221601413)) (lf 30239724216359) (lf 99135754527527676485877768) (lf 140203907735787)) (node (node (lf 5435957257) (lf 10469998620) (lf 5435957257) (lf 5435957257)) (lf 130303739076749) (lf 132506252353681) (lf 140203706269886)) (node (node (lf 48930482233365) (lf 12482936890) (lf 48930482233365) (lf 48930482233365)) (lf 3691405331) (lf 68725987057741) (lf 3195179)) (node (node (lf 1318945) (lf 17047404630) (lf 1318945) (lf 1318945)) (lf 140200551866551) (lf 65428391780391) (lf 3359063))) (node (node (node (lf 22541666164741) (lf 1105999) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663461) (lf 1925339) (lf 70926084186161)) (node (node (lf 10134659219) (lf 131952670539816) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 12544200349672429731860) (lf 3449251)) (node (node (lf 10404369013426501156891) (lf 131954281152576) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12819292327) (lf 12913153249393756454942) (lf 3522869)) (node (lf 106113677910173) (lf 1441222253865205792) (lf 62129454243881) (lf 3440993))) (node (node (node (lf 110512261243017) (lf 85772107743256) (lf 110512261243017) (lf 110512261243017)) (lf 11879653513) (lf 14832738501) (lf 974931)) (node (node (lf 46732801187861) (lf 12885426228) (lf 46732801187861) (lf 46732801187861)) (lf 26941055115281) (lf 122060220711062) (lf 3260687)) (node (node (lf 121506572230805) (lf 1597564) (lf 121506572230805) (lf 121506572230805)) (lf 11585104749883086422042) (lf 53332690051105) (lf 3473729)) (node (lf 1335331) (lf 5167980613) (lf 15906726059) (lf 3539307))))) (node (node (node (node (node (lf 286727) (lf 3342703) (lf 286727) (lf 286727)) (lf 87650737709102135901454371) (lf 5704818693) (lf 68727060930667)) (node (node (lf 24740957888517) (lf 102264782405656) (lf 24740957888517) (lf 24740957888517)) (lf 58826892337187) (lf 15906480269) (lf 811091)) (node (node (lf 83572884127876) (lf 1695796) (lf 83572884127876) (lf 83572884127876)) (lf 62126769446953) (lf 53332287348809) (lf 3227927)) (node (node (lf 8117288054694580748428) (lf 117661166649416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 855787295844155546) (lf 106390194929471084095537184) (lf 3195205))) (node (node (node (lf 1409359877) (lf 3277179) (lf 1409359877) (lf 1409359877)) (lf 29140078338053) (lf 40136939708425) (lf 132507057627309)) (node (node (lf 1302673) (lf 102265050841116) (lf 1302673) (lf 1302673)) (lf 11068532859376786292748) (lf 101553901283135817486237712) (lf 68727732019293)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607913) (lf 14967070875) (lf 3359011)) (node (node (lf 86441664369572614550798358) (lf 2080975) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11732417495893935505438) (lf 7315677253) (lf 3178833))) (node (node (node (lf 1105927) (lf 1105972) (lf 1105927) (lf 1105927)) (lf 88859811084653856798556166) (lf 936859236700815496) (lf 140203773485287)) (node (node (lf 14026940557) (lf 102265856147496) (lf 14026940557) (lf 14026940557)) (lf 8707709976289488437388) (lf 5704933395) (lf 70926084087873)) (node (node (lf 10330573015638421454856) (lf 12483264570) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1387137825643986964) (lf 68725718491165) (lf 3440941)) (node (node (lf 35736342732825) (lf 131956831289446) (lf 35736342732825) (lf 35736342732825)) (lf 7084410014100092207262) (lf 108203214782563297027211302) (lf 3539287))) (node (node (node (lf 40134926016521) (lf 14362402902) (lf 40134926016521) (lf 40134926016521)) (lf 57727112224777) (lf 7315529805) (lf 111225898279995991998988336)) (node (node (lf 29138736029715) (lf 105564659515436) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 103367511432038939215151174) (lf 3178761)) (node (node (lf 120409073885339) (lf 688195) (lf 120409073885339) (lf 120409073885339)) (lf 1581239) (lf 123710025162911) (lf 3506487)) (node (lf 88521223381137) (lf 12953559201) (lf 62129453998121) (lf 3391845)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (lf 93469629776035) (lf 112163408068740) (lf 68726792478765)) (node (node (lf 95117487743109) (lf 109961363914776) (lf 95117487743109) (lf 95117487743109)) (lf 102816082665643) (lf 778319) (lf 7986798679)) (node (node (lf 47830433718291) (lf 15435874356) (lf 47830433718291) (lf 47830433718291)) (lf 91882494649641645491191824) (lf 53332287332377) (lf 3408153)) (node (node (lf 8117414157133615890572) (lf 13422788680) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557187741) (lf 123709958095056) (lf 3227975))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (lf 95119098552453) (lf 57729796874309) (lf 131957301805228)) (node (node (lf 1433759) (lf 109961632350236) (lf 1433759) (lf 1433759)) (lf 97318390292621) (lf 114912724066449) (lf 1711438235534573660)) (node (node (lf 1253401) (lf 12214829110) (lf 1253401) (lf 1253401)) (lf 8855301943827497287824) (lf 68725987057755) (lf 3309863)) (node (node (lf 14966595743) (lf 16107044948) (lf 14966595743) (lf 14966595743)) (lf 106115691405471) (lf 7315431461) (lf 3227987))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (lf 127005338427555) (lf 630851) (lf 8855513644349823500462)) (node (node (lf 14027071633) (lf 109962437656616) (lf 14027071633) (lf 14027071633)) (lf 4228259887) (lf 48933972369429) (lf 3227907)) (node (node (lf 10268893321) (lf 109964048269376) (lf 10268893321) (lf 10268893321)) (lf 65425170161703) (lf 123160135155916) (lf 3211569)) (node (node (lf 35736342700049) (lf 17047617648) (lf 35736342700049) (lf 35736342700049)) (lf 70922862583857) (lf 130857387475110) (lf 3211615))) (node (node (node (lf 79791760605864921497911300) (lf 15436144742) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 89464347790445215167578120) (lf 5167947789) (lf 132507124990160)) (node (node (lf 46732801122323) (lf 123156845821996) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 103367511432038939215052822) (lf 3178765)) (node (node (lf 1286173) (lf 15033172035) (lf 1286173) (lf 1286173)) (lf 1581225) (lf 140202699579551) (lf 3244351)) (node (lf 123705863938193) (lf 581699) (lf 7315742763) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 29140078338083) (lf 98531217785703672605851654) (lf 68727060930637)) (node (node (lf 95118293049477) (lf 123155503644696) (lf 95118293049477) (lf 95118293049477)) (lf 129205167038635) (lf 1827023) (lf 8389615723)) (node (node (lf 47832446984211) (lf 102266795671606) (lf 47832446984211) (lf 47832446984211)) (lf 132503030849705) (lf 6376104027) (lf 3195163)) (node (node (lf 4228128799) (lf 14362001487) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 123709823778976) (lf 3424585))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 99135754527527676485877828) (lf 13503521126143666798638)) (node (node (lf 1140957193) (lf 123155772080156) (lf 1140957193) (lf 1140957193)) (lf 130303739125925) (lf 132506252353737) (lf 17114710238)) (node (node (lf 18143619768329) (lf 109963645616186) (lf 18143619768329) (lf 18143619768329)) (lf 3557187603) (lf 53332555767885) (lf 3457321)) (node (node (lf 12819095703) (lf 126458199326806) (lf 12819095703) (lf 12819095703)) (lf 140200686117023) (lf 1603340847549022244) (lf 3473749))) (node (node (node (lf 1630343) (lf 1597575) (lf 1630343) (lf 1630343)) (lf 8486322024707362447494) (lf 12175328519692063703106) (lf 1974385)) (node (node (lf 1812111379) (lf 117659019165736) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 51133264076869) (lf 3318163)) (node (node (lf 1269787) (lf 117660629778496) (lf 1269787) (lf 1269787)) (lf 11437512784544503578646) (lf 53332690034719) (lf 3424565)) (node (lf 87046200935750735069642768) (lf 1441222253865320496) (lf 7047274569) (lf 3342687))) (node (node (node (lf 110512261111941) (lf 1106044) (lf 110512261111941) (lf 110512261111941)) (lf 11879653543) (lf 14832771277) (lf 132506990543024)) (node (node (lf 46730922074117) (lf 17047060524) (lf 46730922074117) (lf 46730922074117)) (lf 62125695688745) (lf 122060220711062) (lf 3162383)) (node (node (lf 88521223397517) (lf 16107044931) (lf 88521223397517) (lf 88521223397517)) (lf 1531963) (lf 1843297) (lf 3375425)) (node (lf 123708011454609) (lf 1630403) (lf 7181459499) (lf 3506535)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 3020234789) (lf 8486430125394151096454) (lf 8389500973)) (node (node (lf 385055) (lf 17046896664) (lf 385055) (lf 385055)) (lf 1053944579064422562) (lf 62128917192777) (lf 8255135803)) (node (node (lf 118207768879251) (lf 109963377180726) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833321) (lf 6107586587) (lf 3440925)) (node (node (lf 6375596059) (lf 16107823216) (lf 6375596059) (lf 6375596059)) (lf 35738356211759) (lf 7181492323) (lf 3195211))) (node (node (node (lf 11074183301) (lf 11274616839) (lf 11074183301) (lf 11074183301)) (lf 56628003282983) (lf 99135754527527676485861384) (lf 132507192090799)) (node (node (lf 3288604689) (lf 17046929436) (lf 3288604689) (lf 3288604689)) (lf 6936768500368374268044) (lf 8265082710607389065360) (lf 140203706269886)) (node (node (lf 48930482233353) (lf 117660227125306) (lf 48930482233353) (lf 48930482233353)) (lf 3959840803) (lf 68725987057693) (lf 3244331)) (node (node (lf 35736342749213) (lf 126458870415456) (lf 35736342749213) (lf 35736342749213)) (lf 140200551866543) (lf 108203214782563847118798918) (lf 3408215))) (node (node (node (lf 40133852209157) (lf 1695879) (lf 40133852209157) (lf 40133852209157)) (lf 22542605918217) (lf 1053962173398220994) (lf 62129722499121)) (node (node (lf 10403094675) (lf 11275305000) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 12544182333624451366932) (lf 3482023)) (node (node (lf 10404369013426501148690) (lf 12885917760) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819292311) (lf 12913148743045081579550) (lf 3359031)) (node (lf 123705863954589) (lf 12953575613) (lf 57731273269289) (lf 3490145))) (node (node (node (lf 6198790635083801870468) (lf 92369177608216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 792726454291169416) (lf 15906480325) (lf 974899)) (node (node (lf 46732801122309) (lf 548916) (lf 46732801122309) (lf 46732801122309)) (lf 62125695672361) (lf 122060220711062) (lf 3293455)) (node (node (lf 121508719730843) (lf 2080835) (lf 121508719730843) (lf 121508719730843)) (lf 105015911211163) (lf 53332555735073) (lf 3506497)) (node (lf 2617548835) (lf 5704851525) (lf 16040943787) (lf 3162479))))) (node (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (lf 11208532131) (lf 97926090784102505085681668) (lf 62129722712109)) (node (node (lf 42334217674757) (lf 105563317338136) (lf 42334217674757) (lf 42334217674757)) (lf 10994520702001000833058) (lf 8707854109071898083468) (lf 811059)) (node (node (lf 85772108734596) (lf 688180) (lf 85772108734596) (lf 85772108734596)) (lf 62125695639569) (lf 53332287348761) (lf 3277079)) (node (node (lf 8117414157133615939732) (lf 123158724870216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103366643761306) (lf 106390194929471083827036192) (lf 3227973))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (lf 3557138469) (lf 57729796874311) (lf 131957302051020)) (node (node (lf 1433745) (lf 105563585773596) (lf 1433745) (lf 1433745)) (lf 11068532859376786243596) (lf 101553901350691461298487312) (lf 70926889492573)) (node (node (lf 6715326495144419672198) (lf 123157516910646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132503030800529) (lf 122060556427418) (lf 3424547)) (node (node (lf 10805829787) (lf 14362001492) (lf 10805829787) (lf 10805829787)) (lf 11732412989545260630046) (lf 7315726405) (lf 3211601))) (node (node (node (lf 73735) (lf 12214255623) (lf 73735) (lf 73735)) (lf 88859811120685952352403462) (lf 110514207752328) (lf 140203773485231)) (node (node (lf 10805715081) (lf 105564391079976) (lf 10805715081) (lf 10805715081)) (lf 1433647) (lf 5839151123) (lf 3162371)) (node (node (lf 10330573015638421438472) (lf 17047175226) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 169328347742228) (lf 105181121531399715726917660) (lf 3457325)) (node (node (lf 53328528777241) (lf 15436054630) (lf 53328528777241) (lf 53328528777241)) (lf 9371810785588483047582) (lf 131407143297191) (lf 3490139))) (node (node (node (lf 40134926082057) (lf 15033171975) (lf 40134926082057) (lf 40134926082057)) (lf 57727649128457) (lf 5436448781) (lf 111225898279995991730552880)) (node (node (lf 46730922074131) (lf 109962706092076) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 103366625961301253300994070) (lf 3211529)) (node (node (lf 102815008776339) (lf 1597524) (lf 102815008776339) (lf 102815008776339)) (lf 12282306713) (lf 140202833862815) (lf 3522871)) (node (lf 106113677893785) (lf 12953460897) (lf 1925227) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 1630279) (lf 8389533805)) (node (node (lf 95118293082253) (lf 10201194520) (lf 95118293082253) (lf 95118293082253)) (lf 129204361732267) (lf 909391) (lf 7986798647)) (node (node (lf 30238650343447) (lf 16107044916) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526761) (lf 48933972287513) (lf 3424537)) (node (node (lf 1302559) (lf 17047289928) (lf 1302559) (lf 1302559)) (lf 103916399599773) (lf 123709958095008) (lf 3342663))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (lf 94569275629730) (lf 44535120437257) (lf 1957999)) (node (node (lf 1695903) (lf 13892812828) (lf 1695903) (lf 1695903)) (lf 130304007577771) (lf 132506252353741) (lf 1711436586065690716)) (node (node (lf 18143619768341) (lf 17047142454) (lf 18143619768341) (lf 18143619768341)) (lf 3691421747) (lf 68725718605909) (lf 3375401)) (node (node (lf 10671579287) (lf 1015892) (lf 10671579287) (lf 10671579287)) (lf 140200686117051) (lf 1603340847951921220) (lf 3375445))) (node (node (node (lf 1122439) (lf 12885426183) (lf 1122439) (lf 1122439)) (lf 127005875298467) (lf 876621) (lf 9372026984762365821102)) (node (node (lf 14027202705) (lf 11274936360) (lf 14027202705) (lf 14027202705)) (lf 7449485359) (lf 51132995625029) (lf 3252619)) (node (node (lf 10268876937) (lf 12885549120) (lf 10268876937) (lf 10268876937)) (lf 65425170161687) (lf 121510666272924) (lf 3309873)) (node (node (lf 53328528744465) (lf 2080892) (lf 53328528744465) (lf 53328528744465)) (lf 70922862583841) (lf 15503769766) (lf 3244383))) (node (node (node (lf 84122371432581) (lf 16107044871) (lf 84122371432581) (lf 84122371432581)) (lf 10920940888539839889416) (lf 7315628109) (lf 132507124990128)) (node (node (lf 29139004497941) (lf 126455380754476) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 103367511432038389123694614) (lf 3195149)) (node (node (lf 51129505521677) (lf 15033983072) (lf 51129505521677) (lf 51129505521677)) (lf 1581209) (lf 8265145767599913156766) (lf 3277119)) (node (lf 123708011454621) (lf 680003) (lf 7449960547) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (lf 3557072931) (lf 98531217821735768159698950) (lf 68727060930605)) (node (node (lf 112711552966797) (lf 126454038577176) (lf 112711552966797) (lf 112711552966797)) (lf 129205167055019) (lf 1958095) (lf 8389615707)) (node (node (lf 47832447049751) (lf 105565330604086) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607919) (lf 6241869851) (lf 3244315)) (node (node (lf 6375612447) (lf 15033172047) (lf 6375612447) (lf 6375612447)) (lf 35738356244535) (lf 843875) (lf 3457353))) (node (node (node (lf 13221568645) (lf 10200743943) (lf 13221568645) (lf 13221568645)) (lf 30239321546787) (lf 99135164195684672269221896) (lf 13503516619794991923246)) (node (node (lf 2214731785) (lf 126454307012636) (lf 2214731785) (lf 2214731785)) (lf 130304812884139) (lf 123709085524113) (lf 17114710206)) (node (node (lf 48930482233367) (lf 12482895930) (lf 48930482233367) (lf 48930482233367)) (lf 3959873587) (lf 68725987057749) (lf 3506473)) (node (node (lf 14966579351) (lf 131955757547606) (lf 14966579351) (lf 14966579351)) (lf 105015911309487) (lf 1603340847951675428) (lf 3490133))) (node (node (node (lf 1122313) (lf 13422362631) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 1794253) (lf 62129856913489)) (node (node (lf 5570256915) (lf 123156577386536) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 51132995510293) (lf 3326211)) (node (node (lf 32437673615379) (lf 123158187999296) (lf 32437673615379) (lf 32437673615379)) (lf 11437512780695877238806) (lf 53332690001951) (lf 3473717)) (node (lf 87046201075363972919820304) (lf 1441222253865320480) (lf 7047274537) (lf 3375457))) (node (node (node (lf 110511187435657) (lf 2080775) (lf 110511187435657) (lf 110511187435657)) (lf 11342766217) (lf 15906513101) (lf 1007735)) (node (node (lf 46732801155093) (lf 12214255668) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446959) (lf 14899929238) (lf 3211535)) (node (node (lf 103914654638235) (lf 16107724912) (lf 103914654638235) (lf 103914654638235)) (lf 11585104751532957909034) (lf 53332690051153) (lf 3408193)) (node (lf 7084274890716363292816) (lf 1613893) (lf 109412288176133265261609002) (lf 3539303)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (lf 29139809902597) (lf 8486466157489704943750) (lf 7315497005)) (node (node (lf 647215) (lf 92369446043676) (lf 647215) (lf 647215)) (lf 1417261) (lf 62127843385361) (lf 13946297033705294348346)) (node (node (lf 118208171548823) (lf 12214460470) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766673) (lf 104576584825608357357961242) (lf 3490077)) (node (node (lf 4228112407) (lf 1015887) (lf 4228112407) (lf 4228112407)) (lf 35738356211743) (lf 6913024035) (lf 3244363))) (node (node (node (lf 13221666949) (lf 11275395112) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 114912455614601) (lf 140203907735783)) (node (node (lf 5436088337) (lf 94569274638376) (lf 5436088337) (lf 5436088337)) (lf 8707655931444491223180) (lf 8855378520966094717072) (lf 70926889525345)) (node (node (lf 10330320810210796666888) (lf 123157785346106) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 169328347856932) (lf 68725718556749) (lf 3309867)) (node (node (lf 35736342749209) (lf 131956428636256) (lf 35736342749209) (lf 35736342749209)) (lf 140200551866527) (lf 108203214782563847118798886) (lf 3424599))) (node (node (node (lf 40134925950981) (lf 688135) (lf 40134925950981) (lf 40134925950981)) (lf 57727112241189) (lf 1679437) (lf 111225898279995991999184976)) (node (node (lf 10403111059) (lf 17047027752) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 12544200348022960848916) (lf 3514795)) (node (node (lf 102815008792731) (lf 17047224384) (lf 102815008792731) (lf 102815008792731)) (lf 12282290327) (lf 123710025195735) (lf 3408183)) (node (lf 106113677910169) (lf 12953575601) (lf 7584161865) (lf 3514795))) (node (node (node (lf 7379454317793297612932) (lf 94568200896536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1400875) (lf 13758931085) (lf 1007715)) (node (node (lf 86321931657363) (lf 1597492) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605713) (lf 53332287348821) (lf 3326223)) (node (node (lf 121506840682645) (lf 2080963) (lf 121506840682645) (lf 121506840682645)) (lf 855787295844155546) (lf 53332287299617) (lf 3522881)) (node (lf 2885984291) (lf 46734143692805) (lf 130857723322538) (lf 3211631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd524e8c30107a9 0x155c1cf84e90d12 0x18cc2df49d3822e 0x141c27546338486) (w 0x2c24eac6910226 0xb024ebc1ed03ba 0x1d2a4ecc38f06fa 0x1d4a4edc6f51042)) (q (w 0xc9c33949dd9056 0x1a6435549df8976 0x278e36d875493c3 0x1e7a4f2c45b0a9d) (w 0x2c22a86cd103a 0x29405383c493cf 0x27ae41587b093d3 0xd023bfc6e10efd))) (q (q (w 0x203c3f449ed865e 0x16c44f8c75713df 0x1b3636786cc93e7 0x208c37b46cf8016) (w 0x27d600580a10d96 0x1d724fbc81f0ef1 0x27ee3ba89f9906a 0x1f8c4fec8350fdd)) (q (w 0x8fc2d885bf13ff 0x28063478597043a 0x20a2501c4bb0b21 0x281e3bb8a059056) (w 0xf5a504c3d70d5a 0x7445044a0b940e 0x283602b80d09413 0x164a507c3310681)))) (q (q (q (w 0x1b7c3db4a1183e6 0x28564f1882c9427 0x285e19886af0682 0x1d4450cc221067d) (w 0x8fc1a9875d0dc6 0xdb44664a1b865e 0x287e30086ae943b 0x28860f181f50161)) (q (w 0x342511c227067d 0x86419f4a25811e 0x28436c86fe944f 0xb1237fc78f0db3) (w 0x57c1c14a29811e 0x1bd441086e49457 0x1a2a372c0a100da 0x175c4c44a2d9026))) (q (q (w 0x28c62a186ac945f 0x1364519ca130eb1 0x1a0c2d485a7067e 0x13622d4c6ad0d62) (w 0x1d543d9833f0b56 0x16a62d4882d0db6 0x204c51ac835104d 0x1c32409c68b0d5a)) (q (w 0x1d4e3a98a379056 0x1b843ad4a398286 0x1d8640f87608eb7 0x28ee0d780df024d) (w 0x28f629c81cb0b09 0x20223b3c6e10ecd 0x20ac3ec4a3f940a 0x290e2c28a419052))))) (q (q (q (q (w 0x1df43eec7df0fb9 0x291e50383da948b 0xe54524c5510d71 0x1bdc411879c9497) (w 0x1c2a526c0a108aa 0x201a527c75d106a 0x6cc0b44807906a 0x294e4fc872e94a3)) (q (w 0x1f9a52ac5630d69 0x12d42ca4a57903e 0x21844c980b094b3 0x297625a844894b7) (w 0x1cea4b3c967003d 0x27743bb473b9046 0x1d5440f874494bf 0x1d0e415874294c3))) (q (q (w 0x173a38ac8230e29 0x150c3574a638832 0x299e25a867494cb 0x1f6a534c4c109b9) (w 0x11cc20647db8db6 0x1c22535c449088e 0xebc1c146d58daa 0x29b641587e48e13)) (q (w 0x203c3a34a6f9012 0x1d5a538c82f0e8f 0x6ac0584a738dba 0x1f7c4184a7585ba) (w 0x1fa440787b494ef 0x29ee1d680b094f3 0x111a53ec9f10b65 0x1ada53fc3f307ea)))) (q (q (q (w 0x203c4174a818762 0x2a1634086ac9507 0x1a643564a8789be 0x2a2e4ff85c09513) (w 0x1ada546c41909f1 0x6b40fb4a8f8c7e 0xd1a548c58d0b2a 0xf6a549c3db14be)) (q (w 0xb8c0584a9594be 0x2a6651984dc952f 0x16223f7c8070fdd 0x2c2403c6bf0a6e) (w 0x165254dc3b3076a 0x17b41454a9d8952 0x2c254fc2a1054e 0x6ac54b4aa1861e))) (q (q (w 0x69c54bc383070e 0x29ee1d58a7a9547 0x2a960af83b90705 0xde2553c291070d) (w 0x1ae2371c6e30ed2 0xefc0584aa98ac6 0x1b7c38f4aab877a 0xede1db83808e3f)) (q (w 0x3823cec79d08a9 0x14bc26f40e182c6 0xa341db4aad8986 0xedc55280b0876f) (w 0x2a9634186ac876f 0x1b7c41687b7150d 0x1b7e3aa87590db6 0x20b4543c81f0f65)))))) (q (q (q (q (q (w 0x1a2435684df155f 0x2ac636f83450d06 0x2ace0f381e912ad 0x19ca558c5371561) (w 0xcfa55ac643062a 0x2ae62d98ab793e2 0x137255dc67f0d06 0x3dc28783410d12)) (q (w 0x10e405d8434957b 0x2b0626084e8957f 0x193c17582e50701 0x207c4164ac38bf2) (w 0x2b1e50a86aa958b 0x16c2564c8230d95 0xcc419f4acb8b2e 0x1b243cd8454959b))) (q (q (w 0x32c16f80b08f37 0x2b4625d8592959f 0x2c2569c4b90161 0x164a56ac329062e) (w 0xc540584ad78296 0x2b662af84f6862b 0x1da256dc9f9104d 0x6ec1eb4a35946a)) (q (w 0x2b7e2af84f295bb 0x2c2570c11f09ed 0x1dba571c1ad0196 0xe9c572c6fb1002) (w 0x19c2514ae78142 0x1b2439187a503aa 0x9cc16a80a10dea 0x5a2364c0bf04d6)))) (q (q (q (w 0x8ca06ec0dd0a46 0x1eea117c22f0022 0x3dc1a34233906a 0x74452386aa95d3) (w 0x17741374aeb8d86 0x8fc1354aed847e 0x19fc3554aef8bae 0x20a4579c5b115e3)) (q (w 0x12c1ab47e58fca 0x281c1ea4af58092 0x2bde34c83970d56 0x2be6347823f06a5) (w 0x2bee2f2849d0875 0x16c257ec331144d 0x20b43f486af0cfe 0x1d543ab86db0dba))) (q (q (w 0x2bfe4fb870e8db7 0xd4a580c7df0e21 0xb12581c23b0742 0x1b443d04b05812e) (w 0x86c13946d188aa 0x1e8607b84dc8437 0x143c583c067028d 0x2c1e0e38b069613)) (q (w 0x29a2585c3fd09c1 0x142c5854b0d87fa 0x16cc34284dc9617 0x2c4629c8b0a961f) (w 0x2c4e28681d10281 0x16da58ac05704e5 0x50258bc3fd0bbe 0x165c2d7457b8af6))))) (q (q (q (q (w 0x2c6e53687309633 0x115251bca370f61 0x103c2e74b1d8f3e 0x12742c44b1f846a) (w 0x27de4fb87329643 0x2c1a591ca450b11 0x207c3994b0781e2 0x2c964fb82728e67)) (q (w 0x2843d288210de9 0x1b7636e8734964f 0x1e4a594c753028d 0x1bdc0504b2b93ba) (w 0x1b863708712965b 0x1aaa387c81f0e1d 0x29dc38847138c1e 0x1fa654187e88e23))) (q (q (w 0x1fa42d74a838d52 0x276e4ed80a0965f 0x2cc618f83110161 0xdfa599c4110b81) (w 0x1a441aa437f82be 0x28fc3344b358226 0x273259cc6ab166f 0x2abc26d4b3b8c1e)) (q (w 0x1cd259fc6af167b 0x1a2426d473594e6 0x2c625a0c34314e7 0x20ac3c94b1987fa) (w 0xd0a5a1c7b10872 0x2d1e1108b45865e 0x2d26087810b13e9 0x136a5a5c32f067d)))) (q (q (q (w 0x27ec59a4b4d8d02 0xe5c19b83d3169f 0x2d4e29b84da96a3 0x2d562ce859f13cd) (w 0x13745abca790b5d 0x2d66260850107fa 0x1abc5adc7e90b61 0x1ab25aec6830d0e)) (q (w 0x2d865a98b5f955e 0xd025b1c32f06ad 0x2d9e0a38b658ea6 0x16c23f2c82b0fc9) (w 0x165c2eb8aef1636 0x51457f83da96d3 0x2db611a836096d7 0x2dbe11085e104e5))) (q (q (w 0x2dc628680f716cd 0x4fa5b9c9fb07ad 0x11525bac3410ea6 0x14f435647a38f46) (w 0x2de651984da96ef 0x27f43974b7b8682 0x26ec348892e96fb 0x2724347892e96ff)) (q (w 0xcbc0778b749703 0x16143ed87be9707 0x1f6e31f85c88f7f 0x2e1629b88290d61) (w 0x1ba203dc07b0895 0x1ac3cf86e9903a 0x1a5c34a8b6f08aa 0x9b222ac60f0d52))))))) (q (q (q (q (q (q (w 0x172c225823500ae 0x1f9c2d8859712b2 0x88422a882d103e 0x3dc443807b118e) (w 0x183c4a78949109e 0xdc4443426d929a 0x154435a895e88ab 0x2e1e20784ea8f3f)) (q (w 0x160432f862f0f3d 0x2e1441587d91012 0x2e2629b860f0d7e 0xe541dd8b35122d) (w 0x24c4341895f0d72 0x160454486a90aa2 0x1f7c3ae87d91062 0x1ec43db88351056))) (q (q (w 0x221c07b8b530f5e 0x2e242f088c706e2 0x14dc260860f0d7e 0x254c47d895712b6) (w 0x1ec627f89528ebb 0x136407e83f704d9 0x20ac398853716a6 0x254c47d860f170a)) (q (w 0x44c48b426d8d7e 0x231c03d83bb110e 0x257c11083f70d6e 0x19fc56085b10b5e) (w 0x2a2435489310cee 0x1edc3ef88310fd6 0x2e1441587bd04da 0x18bc32b86590f3e)))) (q (q (q (w 0x126430786bf0f62 0x12744a684a10936 0x254c29b84c111f6 0x13942ab80a080f7) (w 0x1104411840f0dee 0x19e42cd800b0d96 0x88433085b105ea 0x221c1b888c70bc2)) (q (w 0x3dc07680fd07ee 0x1ecc3f38b5309b2 0x20ac40f87bb1012 0x209c414882d106a) (w 0x1afc4a78949109e 0x1ac429b84c10c1e 0x183c35f87b100f6 0x12744a684a10932))) (q (q (w 0x1ee4a9853711f6 0x2a136c81d0f0d 0x1d7232bc8210d8e 0x255c3d8895b00f6) (w 0x23c0f2818c80f7 0x1bde31f85ca8d8f 0x172a3aec3310689 0x8323c3c24b0c82)) (q (w 0x92611582490522 0x1e7e11582910579 0x112a3d8c5fd0535 0x2b1435647b387ee) (w 0x18fc35a47558eaa 0x1f9e08484f68f77 0x2dea3aac7550681 0x1ab2414c67d0cf6))))) (q (q (q (q (w 0x19242e54ac58cee 0x1274334424b8496 0x2e2626084ea970b 0x1a0426c4b8b881e) (w 0x29dc3584b8d8d5a 0xe341c147b78f6e 0x125c248867294ef 0x279622c89e4971f)) (q (w 0x2c25c8c0e30681 0x11025c9c3c10786 0x13ca5cac3f307ea 0xcbc5134b978ac6) (w 0x2d7436d833e9733 0x2e761c688a29737 0x2e7e23d84750881 0x11725d0c52109e5))) (q (q (w 0x19cc33a84810bf2 0x2e964168a1e9747 0x136a5d3c62f0ce5 0x47427b4ba98982) (w 0x1a1426985b2823b 0xd0c39a826a89a7 0x2eb620c84f29757 0x2a6c058831107d1)) (q (w 0x18ec3118670975f 0x2ece31f86729763 0xe2c5dac3af07d1 0x10361f9840c976f) (w 0x19c25cacb951745 0x23c0c14ba38c4a 0x289625c8a249773 0x2be2291c5230705)))) (q (q (q (w 0x12042a64bbb865e 0xc840f58a24977b 0x1bee40086fa977f 0xe961d28ae50141) (w 0x13ea400c2f5060e 0x12442c944fb8832 0x3ec3aa4ae5892a 0x2f0632286b68eab)) (q (w 0x1c8e37a88210e45 0x108e2c0842309c9 0x19ba391c7230141 0x28ac56a4bc38c7e) (w 0x13625e2c3af071a 0x2f145da4bc789a6 0x2cc5264bb5871a 0x11d42408670978b))) (q (q (w 0x2f2e110887c9793 0xe025e6c63b0d6d 0x2f461c78bcf852a 0xd825e9cb3d0d59) (w 0xb025eac05100a6 0xd025ebc4810906 0x148435c4a7394e6 0x2f6e41686ac97b3)) (q (w 0x1c5a5eec2eb0161 0x1b360ac800b0d9a 0xa4c106471781fa 0x289603b8a248527) (w 0x2c25efc2910701 0x28b25f0c3230626 0x12d42c64a2d906a 0x1a1c2d84be38ac6)))))) (q (q (q (q (q (w 0x2f9e41686ae97cb 0x1da253ac0cb14e9 0xde43a88769906a 0x2fae11f826e97d3) (w 0x1b3a365c6cb0015 0x2fb619a8333043e 0x1c0a3aac5430ea9 0x282381c00b1592)) (q (w 0x44c27446fb8df6 0x10642e44ac98982 0x2fc62b1858e97df 0x16fa5f9cb4d0d59) (w 0x12dc0584bf58b2e 0x28ee0288a3a97ef 0x1ec206ec17b01b9 0x13c03f47b185ca))) (q (q (w 0x10761fa841c80ff 0x106a329c4970ca5 0xfd420f441b87ea 0x15be24a856e883f) (w 0x19422b9c4950ae5 0x125c3274651892e 0x192e24b864a8c9f 0x15c21f9c3f30815)) (q (w 0x14c12b440b892a 0x946029825084af 0x94a2b8c4970c99 0x14c12a425380a6) (w 0x49e028812684ab 0x4a2095c0510255 0x124425e412980a2 0x124624884be897b)))) (q (q (q (w 0x2b8a03ec04f00f9 0x125c56744bf892a 0x46602481188c9b 0x129a08dc0490235) (w 0x122425144a78912 0x104e02684128947 0x105a20ac04d0829 0x11c0344417809a)) (q (w 0x1ae023806a80d3 0x101a036c04700d9 0x12342ad440787d6 0x1576246855c8ab7) (w 0x129231bc48f0c6d 0x123c31a44a58912 0x13261f784c88c6b 0x91a122c04b0489))) (q (q (w 0xea453b42478096 0x18ce347863294ef 0x1b92564c5031591 0x175c50046e5808e) (w 0x29ae53f8a6a9403 0x2b0a057c0af1545 0x142c5834a7f892e 0x2b0e1f88b549547)) (q (w 0x2d224e9c69113a5 0x2e3c5ca4acf8092 0x2006182880095c7 0x1b22211c5050845) (w 0x1b5c00545058912 0x2e369800a8d93 0x282369c6f90141 0x1bf405046d78dea))))) (q (q (q (q (w 0x36638080d88143 0x8120d2c7210349 0x1c9410246f58e4e 0x13263d684c8840b) (w 0x17da28fc7c70a3d 0x1fe42fb46f98ff6 0x1bf640a868a8bef 0x1a2a380c8170d15)) (q (w 0x206c349468b9032 0x1a7e412869e8d27 0x81206cc83501b1 0x20d42fb4205906a) (w 0x1c8640787968bef 0x2032392c80f0fe5 0x1f7c3cc4727901e 0x1e663ef87c28f2f))) (q (q (w 0x1daa28fc7df0a3d 0x20ac37e476b9056 0x1e5640f87948dfb 0x1c0237ac81f0de9) (w 0x1e043a44701903e 0x1ce63c087388e93 0x1f2a3c0c8210f11 0x20843fe47899042)) (q (w 0x1b5e41086d68f5b 0x1e12377c8230ddd 0x208c36547859046 0x1e76411879c8d97) (w 0x1c123c6c81d0f19 0x20743954705903a 0x132640e84c88e57 0x2a349c81d0d25)))) (q (q (q (w 0x1f4c050400b8fa6 0x1bae3b986ea8143 0x1c6a379c7730de5 0x1dcc364471b8ee6) (w 0xfd61fa801e8d93 0x7a3b9c963003d 0x25fc00f47c39196 0x1f2e455801e8f8f)) (q (w 0x7a3e9c973003d 0x23fc00f47df92d6 0x1fe64a5801e8fe7 0x7a3fdc91b003d) (w 0x25ec00f47fd9116 0x203e4b7801e901b 0x117200fc977003d 0x4c22e401b8036))) (q (q (w 0x7600e845c8027 0x104a22ec85508b9 0xfb420a441387da 0x105e1f68416882b) (w 0x1052209c48b0825 0x122c20b44158916 0x1076249841c882f 0x107a20dc4930835)) (q (w 0x1541fa441f8926 0x117642e845c87eb 0x1f0a249c8590ee5 0x21e43e34773907e) (w 0x1f1e41d87ca8f87 0x1f7a3e5c86d0fa5 0x21844b347d390ca 0x1fce42287f28fbf)))))))) (q (q (q (q (q (q (q (w 0x1fea3fcc8510ff1 0x20e43fe47fb9092 0x203643a880c8ffb 0x7a407c869101d) (w 0x1a44564401f90e2 0x2be05480ae902b 0x148a1dbc38f076d 0x6542824817871e)) (q (w 0xa5400d87f88a0b 0xa5400989510522 0x4c118481992a2 0xb0415e8623003a) (w 0x1b3c30d8b1c9037 0x207e00d87de903b 0x264c14882950026 0x208e19783529043))) (q (q (w 0x227a412c32f06a9 0xdfc058482b8442 0x183c46d437f94f6 0x20ee2cd8a2c906b) (w 0xdfa42ac5991459 0xc461c58311063e 0xe0242ec07101a1 0xee41c248618776)) (q (w 0xcd436743b982be 0x59453b488b8666 0x1dc25c80d09157 0x23fe1dd83889197) (w 0xd0448dc9dd0ebd 0xe0a4a5c32f104a 0x19142ff496382c6 0x25ae36c87d492cf)))) (q (q (q (w 0x19d24b7c38f1451 0x181452649738976 0x12ec2ca497785ee 0x265c43389f492f7) (w 0x23c15e497f92da 0x37c0954a77871e 0x23244fa4ac9835e 0x2bfc0a34b07919e)) (q (w 0x122c37f84169693 0x2d561ff84e0882f 0x20525c7c237159d 0x2e3a5cacb351496) (w 0x7440f4b8f8476 0x7400d87c6903f 0x110e20c84428f8f 0x2c2421e84d70b11))) (q (q (w 0x143403385e5093a 0x126c5264bf983a2 0x2ff62b189ce97f7 0x1fe25ffc0f70681) (w 0x300600e801b0026 0x7400d80130fe5 0xd0c595843c9807 0x136a595c22107fa)) (q (w 0x5bc0a04c05898a 0x140c260811309b6 0x301e02d826e82df 0x302603385e504e5) (w 0x302e03081cf028d 0x2caa606c91b0685 0xff45874b2b8bc6 0x15ec26d4c0f8bc6))))) (q (q (q (q (w 0x8841a1457b902a 0x3dc3af89dd1823 0x70411d84169827 0x1794584826f15f6) (w 0x2bee2868c0b00ce 0x13e411a810906a1 0x2bea60ac4190b9e 0x1d5c58087970dba)) (q (w 0x2bee07b83430eb2 0x2634033849d1655 0x2be44dc89c7182a 0x304c28680f7166a) (w 0x19c5768afa9657 0x3dc1a187570dba 0x173c11a826e95f7 0x304e20c844700ae))) (q (q (w 0x8fc60bc5970b81 0xfdc60989c70d1e 0x263420985e1161e 0x302c369878d15f6) (w 0x2c0450986dd13de 0x1d443ac875713fa 0x3dc4cf88730686 0x2bee11084e30a1a)) (q (w 0x8cc5808a130af5 0x130428687510eb2 0x26e4608857b8226 0x2cac1d183a115f6) (w 0x226c4d780f7066e 0x3054607898c95f7 0x9ba595caf9138e 0x19c0a1834b0bc6)))) (q (q (q (w 0x8fc2eb8c169833 0x18fc4e38c1b8d1e 0x1e3460c84130d6e 0xe541d183a10da6) (w 0x1b744f78c0b1656 0x27e44fe8b011426 0xd0c3a887590eae 0x3dc19b899f10e6)) (q (w 0x26e2595c4e30a1a 0x8841a18b2b0af6 0x251419b8afb1396 0x2bee44d89af01ee) (w 0x2cae369878d0829 0xe8411f806700c2 0xd5c27581430746 0x27e41198b01166a))) (q (q (w 0x1a4419b87510eb2 0x13046088c198226 0x27045f889b90a06 0x244407b89cf15f6) (w 0x267c44d8945066e 0x1e8a57dc9af10e6 0x16ca608c52b0a6a 0x3f44f34c1d87fa)) (q (w 0xd7c5464c1f81da 0x1e543878bf89843 0x2fe63be87dd0ef2 0xf62385c2330e15) (w 0x2fe618281d117f2 0x74009801b0ff5 0x4240a147fb9242 0x309610e85b09847)))))) (q (q (q (q (q (w 0x16c2482c9051805 0x27ac5854c0393de 0x27bc2d94c278e1a 0x29b43c94c298f6a) (w 0x14e46138aa29857 0x175c2d84aa381e2 0x8645494c278b2e 0x30be3928756985b)) (q (w 0x22a618ca95141d 0x30ce3d0802d08da 0x50a61ac73504e5 0x1f1a61bc049008e) (w 0x1d4c58447c78026 0x143c6074b0995d2 0x25464a88c009873 0x300611a810906c1))) (q (q (w 0x30ee50989ef181d 0x284c1a186890f41 0x16cc3f687eb0eb6 0xe5431786b6987b) (w 0x207e009881e987f 0xcb2620ca5f067d 0x172a621c0ad014a 0x2932622c26b046a)) (q (w 0x14ac26d4c478806 0x16642d84c498986 0x1cac1234c4b8c06 0x18dc2dd8ac0989b) (w 0x15442b186671372 0x2c3c201858f0946 0x312c5d58135027a 0x8842f08b6f1812)))) (q (q (q (w 0x313e4e789c101ee 0x31461388c010285 0x1b643d58805189d 0x1c9c3bb83d50732) (w 0x8cc50986dd13de 0x27740e881bf039a 0x30c43a887590eae 0xd944ae8305141e)) (q (w 0x26bc48880f70662 0x251444d899f10e6 0x88461c4805925a 0x12942c34c4f81ee) (w 0x2c3c3d585510806 0xe6c13386d90d72 0x51c17989cf072a 0x14346058c3107ae))) (q (q (w 0x2c044cf887303a2 0x27bc3ac87dd1426 0x283c4ee87770eae 0x2702133c22101ee) (w 0x272c210826714b2 0x99c627898c84cf 0x1d643ab8a1313de 0x3dc1b2895d141e)) (q (w 0x226c4a288051222 0x99e57d892d135e 0x4c00e801b0ee5 0x99c46e480591a2) (w 0x16dc201879c84cf 0x101436548d19896 0x134c5164afb89ba 0x28b2629c2130b36))))) (q (q (q (q (w 0x75a62ac3ef07e2 0x1c0c08d41d78e46 0x315e07b8a0e8e07 0x1456261851509b5) (w 0x31660df81a10281 0x316e179839907a9 0x31761f783eb09b9 0x151e36887c90a8d)) (q (w 0x1f2626d846909b9 0x11ac2704c5f8f3a 0x1224246858698c3 0x1b2419e883a98c7) (w 0x1184270483b8f46 0x123c3334c6588c6 0x11c0a24c678912 0x167c2e04c698092))) (q (q (w 0x315419b891898d7 0x136c3e4854698db 0x7f412345478a2a 0x1840e68146848f) (w 0x2db61ca8b6c98df 0x2c72638c2130b61 0xe5435b4c739116 0x4c00d801e98eb)) (q (w 0x16424cec99d003a 0xbec1394c77895e 0x207e4c9881e85f7 0x74009801b1019) (w 0x2c9c2514c799342 0x131407384dc964f 0x180c2d687a30d92 0x18443ce46038c22)))) (q (q (q (w 0xd52308cc4b11a2 0x25c24343a38746 0x9cc0fe827091a3 0x1a743e487a298f7) (w 0x9ca34ec6810d36 0x1b4a63ec05b0446 0x2e3c1aa4c7f839a 0x16c10d4c8186a6)) (q (w 0x320e0e68c308437 0x321661b8c5d1499 0x211a638c59b18e1 0xfac26c4af595ea) (w 0x19c21c4c8787de 0x70408781449913 0x322e0e683da8383 0x25b45264c8d8606))) (q (q (w 0x25f45264c8f90ce 0x130c26c4c9190ee 0xc363a7830c9927 0x1b2a3a7c33715f1) (w 0x2c3a64acb2d0422 0x29b44f584050446 0x6fc16c8a4c992f 0xf5434a86970a7e)) (q (w 0x323435586b107b6 0x326e12785ca9933 0x1b3a64ec73b1659 0x1ad264fcb1d0b36) (w 0x43c1d14ca18c76 0xcdc58143a3866e 0x328e0c883789607 0x22c2652c6991461))))))) (q (q (q (q (q (q (w 0x328c1eb4ca78a7a 0x6842c24ca38736 0x16646124ca98326 0x32b626284dc9957) (w 0x32661828c990cc1 0x26ca514c31f1451 0x323a657c9870832 0x2a1c26c4c8f932e)) (q (w 0x2a1c2704cb1905a 0x291c3564cb3905a 0x32d634c81d1060a 0x2d4a504c5371411) (w 0x14dc65a4cb78a1a 0x12840e78806996b 0x140c5d441cf8a1a 0x23f45a187a0900f))) (q (q (w 0x143c1f683ef07d6 0x14dc65986a89973 0x140c5344cb38a1a 0x22841c888e094d3) (w 0x23b41c888b49977 0x32fe3cc8764997b 0x130c2978cb10d59 0x56438d87a29963)) (q (w 0x33061bb83790bda 0x178c2d7868509b1 0x28dc0a14cc387fa 0x942663c4dd198b) (w 0x17262e785c905d2 0x2a22664c61d1849 0x333662b8ccb942a 0x1e8c62982230d91)))) (q (q (q (w 0x1a2433d84c509a6 0x32c426c861b0c12 0xff42f18b0b1986 0x20b452b8a87104e) (w 0x134e28585370d5a 0x1aac629ca15067d 0x197a667c60f0442 0x1aaa668c6ab147e)) (q (w 0xfa2669c9ef105e 0x335e1908cd58722 0x251a66cc62f0b79 0x205466dc93d0ac6) (w 0x326266ec5510466 0x278c3938777105a 0x884574875713ba 0x28fc3304c998c1e))) (q (q (w 0x338632386b699bf 0x2052671ca470d61 0x2e8a3dfc50d0f7e 0x164a5d1c3230966) (w 0x339632185631442 0x339e19c833b0d95 0x87417e861316d1 0x44408689f499d3)) (q (w 0x2c742ac86d299d7 0x33b614c820c8ab3 0x2fda655c60b1955 0x2fde2c785950ace) (w 0x1d8a677c4af0b29 0x12d42254cf18e4a 0x8f437f841299e7 0x30f237fc5bf0b7a))))) (q (q (q (q (w 0x2a641a14c3d8442 0x30f4343868519eb 0x87c64a4c3d8442 0x33de61785be992b) (w 0x2af64ee89eb1579 0x205218ac3270629 0x33d265fcb35197e 0xd0a67ac0270052)) (q (w 0xc43d04cf98452 0x1c344ee89eb0686 0x33d60798cf5028e 0x2a4c1ed80271691) (w 0x29e42db4b4981e6 0x33ee1fe85e31616 0x33f617382e90d6d 0x33fe1eb8a5f18ad))) (q (q (w 0x3c42a18b3d1949 0x3296393877a967b 0xd025b8c1d116e1 0x340e5a98d019466) (w 0x3416286832f01ee 0xe7c683c1c307ad 0x1c06380882c9a13 0x342e48a86991259)) (q (w 0x9c2592cb2507b5 0x336435a4d0d93ee 0x34463cc87f49a1f 0x502689c1c70281) (w 0x198268ac4e90e16 0x1a142d94ca5994a 0x28b43a84d1789be 0x231450d88f89a33)))) (q (q (q (w 0x28dc0a04a1b86e2 0x30f251bc1c509b6 0x1adc4a34c3d81ee 0x347639a8c089a37) (w 0x2ffa68fc0f71295 0x284c3b24d2193ba 0x349617e8c089a47 0x2d1a693c7990eb1)) (q (w 0x1ef2694c0f70af6 0x34b62728d2b93d6 0x50a697c4c109b6 0x41a527c357149e) (w 0x1702081c103001e 0x1c942d9843904ba 0x1ef43e08a6d0e42 0x34c64f584da820f))) (q (q (w 0x1982699c32f1431 0x297c1a04d358c26 0x34de0e580fb07b6 0x179624e85e50ccd) (w 0x16f269cc5510d69 0x15ec5ff4d3b8822 0x41a69ec32f01ee 0x307a083c5d50b2e)) (q (w 0xf12295c52b0a6a 0x1ad42e581b919fa 0x309a69fc63f0d6e 0xb7c3294c278442) (w 0x2c226a0c6750cda 0xb4c5734b0981ee 0x351634285b49a87 0x222a5fdc4a117f5)))))) (q (q (q (q (q (w 0x27f43c844018802 0x13926a3c4350b7a 0x1bb40454d498982 0x161a6a6c6d71a97) (w 0x8641394a45948a 0x354623d840c9a9f 0x251a6a9c49d0b0d 0x29d468d4d558c86)) (q (w 0x21344eb8d550ce6 0x150c49d4d1b9272 0x12d452c8d1b114a 0x344427648a58a52) (w 0x290652085809a23 0xa7268dcd310fb1 0x5122fdc2bd0bf6 0x1ab2698c3d715fe))) (q (q (w 0x3dc5a94a439486 0x14dc5b04b538982 0x2fb41a04b618982 0x1a543554bed868e) (w 0xbdc4bb8a4d1aab 0x35563028d549aaf 0x9aa6acca99068d 0x334a6adc5e10442)) (q (w 0x357611085b71576 0x326636085e11931 0x14a42c9880719b5 0x74449f8a59096a) (w 0x12d449f4cdb8376 0x18043408675196e 0x24fa6afc6b10d5a 0x22964a28537114a)))) (q (q (q (w 0x336c6af82ef1525 0x1d6450980f7128a 0x336e57489e3105a 0x158c554835d09ed) (w 0x1b0c49f89471abf 0x2294403893d19b6 0x313c49a8c991286 0x1d643ab8a1313de)) (q (w 0x221407b822115d2 0xd941b588c51262 0x212c499893706d2 0xff461e4cdb928a) (w 0x2de63408b789ac3 0x3dc55286ad17fe 0x1d6c5438a729ac7 0x3dc6b18833105a))) (q (q (w 0x2cde59b86b09ac7 0x2b2a66dccdb1275 0xcfa565c60f0442 0x27745368be597ca) (w 0x183c1108b6f0e62 0x222c07283409acb 0x359e59686d30d96 0xcfc6b4c0f31115)) (q (w 0x336c47c4d6b868e 0x35b633f85ae99b7 0x1ed2687c5511a1d 0x154c5264d6f8e4a) (w 0x74c1ed45538aae 0xcbc66745578606 0x336c48a894511f2 0xe740e98a4c9ae3))))) (q (q (q (q (w 0x35ce1ea83db1a12 0x8841fe8abb09a5 0x34fc4a34d758bc6 0x183c2cb89431282) (w 0x1d5c4f785b70b66 0x178c1fe82211a66 0x336c48a89451276 0x2bb421285c09aef)) (q (w 0x13626bcc68f047e 0x35f63f88d7b93d6 0x14ec34a877f1ae5 0x2cdc59c88110a5a) (w 0x35da59bc6c10cd2 0x35de44288f906de 0x96e1a9825b067d 0x1aac237852d1639))) (q (q (w 0x1a5c3564d7f8d5a 0x16bc61584349b03 0x35dc1b888c49857 0xdc44424d77910a) (w 0x36161b788849b07 0x333c3ab867f1805 0xcbc2f082211a66 0x24c44a286c111f2)) (q (w 0x231466d89151b0a 0x175c36d4d879b06 0x34fc1108d331282 0x250c49d88f9114a) (w 0x35dc49a89451b0e 0x231466d89151b0a 0x30fc2df48a59b06 0x8fc2eb85971436)))) (q (q (q (w 0x34fc3a8894113fa 0x183c4a188f91a66 0x24546c28885128a 0x22946c188c519b6) (w 0x250c3608d70910b 0x24f44a084190fb6 0x221433b86910d1e 0x24c46bb8935128a)) (q (w 0x231466d89151b0a 0x96c1ea48859b06 0xcbc3bf875b0ece 0x2216442894684b7) (w 0x229607380f50d95 0x3dc47c4a1b8286 0x9c452983589a7f 0x23e42878d609ae3))) (q (q (w 0x2e226bbc8851276 0x360e34781130822 0x3616304821313cd 0x2b8a6bbc5dd1aed) (w 0x29642c98d878a42 0xdc03e80c70192 0x362625a84410892 0x362e28685370b09)) (q (w 0x6d435c4d8d83a2 0xd5c34385c09b1f 0x1f143e087670e4a 0x33c42e04d918d1e) (w 0x13ac344868506ae 0x44c28484111b22 0x35dc49a4d918d1e 0x42420784f89aef))))))))) (q (q (q (q (q (q (q (q (w 0x27e44fe83570b82 0x165c07b8b470ea2 0x8fc34788851276 0x364e66d8915065e) (w 0x141c4f58b531275 0x36241ab893f0ebe 0x364c49e841f0226 0x9640968945109a)) (q (w 0x8fc34785b9110a 0x336c48a832f1aee 0x2d1c4f88aca9aef 0x2454442894501ee) (w 0x24ec6bb894319b6 0xd5a4a1c5d711f2 0x44c1978b531a46 0x35de19788f89a47))) (q (q (w 0x49a6c9ccdb122a 0x13cc00c8d95836e 0x365e20c8a8d0b92 0x284c4f78c4f126a) (w 0x3dc5a387590eae 0x4b449e893b11f2 0x221466d891504b2 0x2e2249ac9431282)) (q (w 0x27e41198357163e 0x140c07b8b470ea2 0x250c4a0893b11f2 0x24d408986911b26) (w 0x24d666d8915110a 0x27d24a1c25d0285 0x1e7258fc23b046e 0x156a627c52d0a76)))) (q (q (q (w 0x3dc49d4d938f9a 0x245447c832f16ea 0x25da6ccc88519b6 0x366e18489778c2a) (w 0xcbc07b8a3917fd 0x367628181131473 0x221466d891511f2 0x2a1465b4d9f9276)) (q (w 0x28144f585370d86 0x2dc41b68930950b 0x24541978935118a 0x24ec44288f919b6) (w 0x36642b187e69b43 0xdb449883d1128e 0x367c49e8935118a 0x2b121e8cda1127e))) (q (q (w 0xf2c2c783550a52 0x13dc0848d990376 0xdb449883d119ba 0x27e449a88c5128a) (w 0x2ffc4f1882d0ea2 0x23e466d8915065e 0x368449f893b110a 0x23121e8cd9f127a)) (q (w 0x1572562c93506da 0x1a5c3688cdd8fa2 0x338c35684650d2a 0x14dc6c581c10b12) (w 0x1c3c3bb8a050a1a 0xf6c3be87dd0ef2 0x138c49d81d10d86 0x336c48a8933126e))))) (q (q (q (q (w 0x24c449f888507a2 0x5126ccc945158a 0x366449e81130a0e 0x1b0c1ed87790e1e) (w 0x336c48a893f03a2 0x2b1449883d1110a 0x6d45ee43d1928a 0x1ae435a84f713d2)) (q (w 0x24f44a389e98ac6 0x213456283d11b3e 0x24f21e8ccdb1272 0x27e41198b9513d2) (w 0x23e41978bff0ea2 0x336c48a8939109a 0xf6a426c3c9110a 0x24ea49cc1d10d86))) (q (q (w 0x24f649f884d909a 0x27a644289451272 0xe741cf842f0dc9 0x1a041aa80bb09b2) (w 0x162407a81310cee 0x14dc54286ad154a 0x744361893b0a1a 0x28143ee884d127e)) (q (w 0x1ddc3be89f913d6 0x251449b89e90eea 0x24d44428cdb122a 0x34fc442413187a2) (w 0x2934310830a885f 0x1ac434a869712ee 0x213636b874b0d5a 0x25de34a860d0d55)))) (q (q (q (w 0x14ec6ab87a30616 0x1b5c3a5884d0a5a 0x1b0c1ce839f0db2 0x10be217893a8e97) (w 0xf5c3bb8a851275 0x2514361888503a2 0x1d6c1a088f8909b 0x10bc426874b1066)) (q (w 0x24d409883d10172 0x212c4a28cdb122a 0x24546bb89371266 0x24c2098c93d19b6) (w 0x4c64a38131158a 0x149a1e8c67f0d5d 0x6e435b442f82c2 0x2b4c425c63f0d6a))) (q (q (w 0x12d4339484d9766 0x24ce0ed80b0910b 0x172a49ac31d1609 0x18e45f749378c72) (w 0x24ce0f58932927b 0x1b3a4f4c2210b6d 0x1a1c2d94ac5842e 0x3a41a04bdd867e)) (q (w 0x8a444586cb01d3 0xb2c2df4cdb842e 0xe743694d3f859e 0x3040d186d29aef) (w 0x30616685890b0a 0x366632483b30d6d 0x195e32b8783080d 0x187419f86830d55)))))) (q (q (q (q (q (w 0x14cc6c04d9f844e 0x327e2cc8c9e9b03 0x368626e86850b5d 0x368e34a86090d55) (w 0xd5a6d2cb4d0d51 0x86446149439286 0x2e5c3e94da791c6 0xfd600d801d07ea)) (q (w 0x36a617182e70419 0xcc434c8be9067d 0x36ae18283d497d3 0x1aba3e3c8af0f8d) (w 0x2774502833f0d06 0x27ac5368b0e915f 0xff42ef86671012 0x3ec0778890961f))) (q (q (w 0x3c00c82309b5b 0x1b0c36289ca9b5f 0x255403d895c9b63 0x143c2f18d6080f7) (w 0x26a46d9c8d71ac3 0x201a657ccaf112a 0x20b45f94db58a86 0x2fce3ac89e31426)) (q (w 0x1ab26dbc0370819 0x2b6c3564db98a6e 0x1ae256dc33715f2 0x1740a34dbb8ac2) (w 0x6bc094405d81e6 0x56434d8378835f 0x36f637d8719149a 0xddc0ff82c913e9)))) (q (q (q (w 0x17da6dfc1d30796 0x224a32ccbfb0cb2 0x3706448889509fe 0x370e28685031365) (w 0x370c4d48507134d 0x140c4aa4dc19b82 0x165c2e985be9b8b 0x37262fc86529b8f)) (q (w 0x16126e5c6010ce9 0x174c2d84d1b9a36 0x373e3078dcd8b2e 0xecc6e8c6430d6d) (w 0x4c434c86ae9ba7 0x375e25c86749bab 0x37661d789a514f5 0x376e4a9830111d1))) (q (q (w 0x2f4a6eec47d0819 0x136a6efc0f10a86 0x1ede07885430f6e 0x346e0e585391a35) (w 0x10346f0c47d0ce9 0x198451f86a89bc7 0x6ba51fc60f0a6e 0x85436740df81be)) (q (w 0x37962fe8388835f 0x373a3f7c7ef0cc1 0x1ac2669c60f19a6 0x28145c64de78fd2) (w 0x379c58c4b8d93d6 0x89c1a24de78a6e 0x37ae1ca86b89bd3 0x10440898d110b79))))) (q (q (q (q (w 0x18bc69c4d118d1e 0x255a69cc5bd09da 0x1ada6f6c6bf0d82 0x37c60988def8776) (w 0x19ca6f9c9ff0b79 0x35fa6e4c6751b92 0x165c5994df59b46 0x175460b4b338baa)) (q (w 0x89c3098dcc982f 0x106e02a841a9bef 0x37e605f80bd0cc9 0x344243817902d1) (w 0xac415482b50706 0x2340078041006a 0x165c2ea85b0811b 0x16340f689e48563))) (q (q (w 0x15c420e84b70b26 0x37f63078d5c9bf7 0x1b0c6ffc5371ac5 0x197432c4e018a1a) (w 0x7400d87c28cb3 0x2d940a0465d934a 0x17746c84b658a12 0x380e1b888de9b23)) (q (w 0x3642702ca150d61 0x1fa43574d91847e 0x1a641cb8ada8fd3 0x2dce5b9882295b7) (w 0x344a703c39707ad 0x1ac2689c1130a0e 0x20b45444e098d7e 0x38361cb894a9c17)))) (q (q (q (w 0x1e4a707c295070d 0x35bc26e4e119af6 0x104428083fd0b82 0xcfa6b7c5970982) (w 0xa341c04e138e6a 0x28de2a18a369c2b 0x2cd470bc7670d15 0x3dc60683569c33)) (q (w 0x82c1294c0d865e 0x2694009865c9c37 0xe640e986d28cbb 0x1f0a70ec3d507b6) (w 0x6340c3809502c6 0x15420e4e1f871e 0x107e02a841e883b 0x105a057c0a5015d))) (q (q (w 0xe445144417809a 0x2c662ea8b189453 0x2d4a658c6971961 0x189449a4b538a1a) (w 0x36363618d8c926b 0x2c1a6c1c5011b05 0xe341bf4b07907a 0x32464d18c9086ff)) (q (w 0x32d25fcc6c517f1 0xfac32b4cb58d86 0x2b2e2ed8aca8caf 0x2fda5b0c4ff16c1) (w 0x12342ac4ae595ca 0x2fde0248cea8ab3 0x2c7a504c6c31411 0x12342a94b1f8096))))))) (q (q (q (q (q (q (w 0x2fee2448bfa8aa7 0x3442675c5d51bcd 0x3c40b74d118a12 0x348e2838d2282df) (w 0x3026bcc5dd1af1 0x1afc51f40c198c6 0x151e2468546947f 0x1962631c0551bf5)) (q (w 0xc246ab46598912 0x20ee1f5883a9aaf 0x18a631484590c59 0x173602980550b99) (w 0x3392316c6c11bf9 0x17846b24ce5892e 0x28de0788a369acb 0x318a2a3cc5d0a8d))) (q (q (w 0x1b046ab4c63814e 0x379e0b285269aaf 0x3ec26084ff16f5 0xda446e4dfb8a72) (w 0xd1c49682211bfb 0x1d6c711c9ed1c43 0x2c4607d8b110f72 0x2d1c3ac8c3b0ead)) (q (w 0x358444d836b125a 0x18fc4e74c3b8442 0x16d4300866f1c4b 0x142c1fe84dd0d0a) (w 0x8d41ce83529c4f 0x83c10b827d159e 0x15c031867b1c4e 0x2c4c02e814709ba)))) (q (q (q (w 0x27e45808a1313de 0x25e43a887590eae 0x74428583fd133e 0x5940c54e27865e) (w 0x38a62b489ce8317 0x226c4ae8e271259 0xdc41b68369063a 0x142c61d8e2311ba)) (q (w 0x18943118c789877 0x1d643cb84349c57 0x19b42f18d330932 0xdac71588dd125a) (w 0x30ec07b889b06e2 0x142c1fe8e291c4a 0x62261dc98d1382 0x6cc23c847507c6))) (q (q (w 0x2c425e832b097e 0x19bc067827505b6 0x34cc49644bd8cda 0x226c3f6836b0eb6) (w 0xff42f18d6113d2 0x3dc7138ae8897f 0x9d444d895d125a 0x23741b8836d06d2)) (q (w 0x172c25e8601097e 0x2c4445d88751342 0x23cc113898d1382 0x26bc4888c3b1c4a) (w 0x103c20e84f717fa 0x1d6c19f44bd89f2 0xcbc11f85c10fee 0x24b411085d70d1e))))) (q (q (q (q (w 0x165c1b8836b11ba 0x2d1c61785c0897f 0x2c462cb868f047e 0x2c45c98cfd06c1) (w 0x51c02b844b0972 0x158c4e0850d03a2 0x16cc4e783f70ada 0x1d643ab8b0113de)) (q (w 0x24b41b2895d15d2 0x21d44d088dd1622 0x226c07b859709ee 0x103c54689c7097e) (w 0x12f448889af09f2 0x7441a583d29877 0x12d417789c11626 0x18bc300866d0cde))) (q (q (w 0x1de42e085bd0b62 0x278c4fe8b0113de 0xd0c3a887590eae 0x2574496868f065e) (w 0x165c61d836d06d2 0x271c25f889b01ee 0x26bc27c840f151a 0x19ca61dc4bd1222)) (q (w 0x8d4317827d087e 0x389620785c10b7a 0x38943fb875b13d9 0xc741b4892d0d1e) (w 0x89c11088f311ba 0x3dc2cb8c3b041e 0x2a344e384bf1136 0x24444d784f9081e)))) (q (q (q (w 0x38a47154c3b897a 0x2702712c31d0cea 0x112c02b8b7117fa 0x19cc2fc862b08fa) (w 0x38941b6895d0cea 0xda4496832f09ee 0x226c61d85d711ba 0x103c54689c7097e)) (q (w 0x12f44d7891109f2 0xc542b689ce97fb 0x13dc43a89a117fa 0x271c61d85d711ba) (w 0xa9a5fec4bd151a 0x293430082ff016a 0xb1c32185e70cde 0x2c463c810f0a6a))) (q (q (w 0x2c4c6248583062a 0x1f743a3856d0ad2 0x1d5c4e78b011426 0x89c1a18b710eb2) (w 0x267c43989a112f2 0xcbc07b855110ea 0x7442868369125a 0x19ba2c1c36d12ba)) (q (w 0x2c47158e258c86 0x21d44d0856d0ad2 0x23cc18e89cf1c4f 0x12e425589c10b06) (w 0x23745fe8499096a 0x12fc44d8c3b0bae 0x13e4546840f138e 0x12f44d7891109ee)))))) (q (q (q (q (q (w 0x19bc31d8c78897b 0x15a47138e2b0966 0x2b4c20e44bf939e 0x1ad40da863f0c86) (w 0x1d9c3f645838d72 0x2c462eb8b1095a7 0x273a5fec38f0705 0x268425f84f30b06)) (q (w 0xdca25fc4bd10ea 0xc845f08125023e 0x21d44d084bf063a 0x1ae44e7411f897a) (w 0x49625e81b5036e 0x103c20c8b11138d 0x12e403e8a6b097f 0x3dc6b0800f131a))) (q (q (w 0x23744d7889b024e 0x13c42c14c3b925a 0x2bbc4e389cf0fb6 0xbe469987570dba) (w 0x49461d836f12ba 0x12f443a89a1125a 0x244408f88f3044e 0x2c04589411f91ba)) (q (w 0x388c25a87591382 0x257407b8d61131a 0x47c1b583651136 0x244425e810911ba) (w 0x160c5cb411f935e 0x2c4c4e789c10ac6 0x3dc71187591602 0xdc41b6889b12ba)))) (q (q (q (w 0x42443a89a1023e 0x47e4d78911097a 0x18fc68f868f138d 0x27045548a55072a) (w 0x1d645808b13139e 0xdc444d80f71c46 0x4964ae892d0212 0x180431f8c27138d)) (q (w 0x1ad22c1c6750ce6 0x271c3ed863f09e2 0x273c2c182ef15de 0x34cc3ab86dd13de) (w 0x12f409288dd0442 0x24b408f89af1222 0x271c20c85c8824b 0x6433a8601184e))) (q (q (w 0x21d44d0812715aa 0x12fc279458391ba 0x1d5c4f78583036e 0x3dc6b08b47131a) (w 0xdbc1b6889b11ba 0x244425e892d024a 0x2c52092c11f135e 0xfdc33a844b05de)) (q (w 0x27bc61385b30c02 0x175c2cb82210dba 0x12fc3ab8346897f 0x3dc11089c70b07) (w 0x26345318d61131a 0xd7c46e889b1ac2 0x47c092836906d6 0x47e25e8911135e))))) (q (q (q (q (w 0x1b743928d790b65 0xd5c3af876314da 0x165c197868f047e 0x35844d741258442) (w 0x12f6007812686bf 0x26864c68d611221 0x1b3a0eac72303a9 0x37d2108c21f0422)) (q (w 0x28141a3833f1ad2 0x12cc046472393ba 0x1f7c3128b05162b 0xe040b282911042) (w 0xe3c1c183b712c6 0x2b9c458818f17aa 0x2b344918dad1276 0x264442f8d33068e))) (q (q (w 0x8841ca812d1326 0x208458a87de9877 0xe040b2896f0522 0x2f541c183b712c6) (w 0xe7c49d8923071e 0x22c4526818f0736 0x180430d853d0a5a 0x20b46d186ab0d5a)) (q (w 0x26b44748c3b13c6 0xbbc179830505f2 0x1c8c3bb8939191a 0x25944c9899110be) (w 0x264e11086c3072a 0x296c14a8b15103d 0x36b40b84b15851a 0x2c543ef4c3b8a7a)))) (q (q (q (w 0x2c1258ac2911b5e 0x59440f8b150c4a 0xe3c5e883810706 0x63c0cd8c3b1162) (w 0x14ec358419b872a 0x293458ac61b160b 0xbe44d688e90336 0x323417782f3060a)) (q (w 0x1c7c3bc882d1272 0xcfc49d875913c6 0x1a0c34c86950d2e 0x4b44b2899110be) (w 0x884361825903a2 0x1c1c08d419b9326 0x5941c147078df6 0x30ee14682bc9327))) (q (q (w 0x29ec6b08bbf1239 0xb8c1b6829d1186 0xb1415e862319ae 0xcc47b88831246) (w 0x24840088101007a 0xc840bf81811092 0x2efe5da892e85c7 0x5fc6b4c8491242)) (q (w 0x8241b682309af3 0xc840c082c1058a 0xe541bb420985c6 0x1abc4138cd70ed2) (w 0x9fc47b85290662 0xb8e496860102fe 0x1d763ae8a150d5d 0xb8c15e820f11ee)))))))) (q (q (q (q (q (q (q (w 0x824300892d1a16 0x14a41908d79122a 0x1d720c0c18101c6 0x187411382098d32) (w 0x238c071852905c7 0x27ac5a0475d91ee 0x37d617189149af3 0x21245da875d1229)) (q (w 0x5fc0c0892f1242 0x374c497417f925a 0x27ac5028da48303 0x24840c089328ebb) (w 0x2a6c49741819092 0x388e1b78d889b4b 0x1b8a713cd611239 0x283c0c1875102aa))) (q (q (w 0x2454685808f0662 0x21244908bb51536 0x5fc1b7888301ee 0x335c49783950302) (w 0x37d20bfc1811246 0x5fc471892f176a 0x248c1b7888301ee 0x24b429488491242)) (q (w 0xa5c1c0417f8302 0x28440142978756 0x37d604a82c48dc7 0x1aea0bfc17f11ed) (w 0x6c43fd892f0c76 0x5fc0c381b302c2 0x38a66d283e882c3 0x2124490816115aa)))) (q (q (q (w 0xfa4175867082c3 0x21244908ad50162 0x1d1c30e82a69c57 0x23dc57e8da70eae) (w 0xfa417783251186 0x61c4718e2b0362 0x58423c84850102 0x24b448a817f031a)) (q (w 0x2064248921177e 0xb8a0b0c61d1259 0x249c49682e38a6e 0x248c61c891d14b2) (w 0x1d643ab8a1313de 0x23dc4418da7068e 0x2454071817f06de 0x230c47180811ad2))) (q (q (w 0xdbc0824081864a 0x369404083e89ad3 0x19ca040c8491242 0x31433a862b0bf2) (w 0xde40aa81890122 0xcc450787510ed2 0xfa448a8d0b072a 0x5fc4248921176a)) (q (w 0x369607180810652 0x24ba6d3c2251115 0x2fa26d2c8f71b4a 0xdb446188f70432) (w 0x2fa61138be89c57 0x24541ca8e2b1259 0x5544978bb507d2 0x2041948da5030e))))) (q (q (q (q (w 0x5fc424892111c6 0xde41ca8cd68103 0x1d443b4818902aa 0x38a60478e289b4b) (w 0x24840718a0f1b4a 0xcc468583211092 0x24540bf808111ee 0x342c714818c9a17)) (q (w 0x20419088491242 0x21244908bbf02fe 0x19cc23b866e8103 0x248629b8ccc82ff) (w 0xe12040c1810101 0xebc1c041818756 0x33360738c04977f 0x2a9a64bc0f5192d))) (q (q (w 0x222a553c38f02ca 0x2a941a040f981f2 0x1aaa685c9dd140a 0x297c6994da58cee) (w 0x29dc1bf4e2987aa 0x936103820b049a 0x2262715c60f0b6d 0x262a716c8810c5a)) (q (w 0x2f7a717c5e10bc6 0xc441e34e31871e 0xcbc5698af89c67 0x236c2e988d895a7) (w 0x175c2f089c49c6b 0x38ca71ace351c6f 0x189440d4e3385ba 0x6c40584e398582)))) (q (q (q (w 0x8ac53b83871b52 0x38ee1488017071e 0x36a417582bb0bfd 0xe1c0d883b7078e) (w 0x23c00e8a7b1556 0x5c553838f012e 0xc147144e3d8522 0x38fe480891d129a)) (q (w 0x255a720c32f1669 0x235c48589271c52 0x235c18289be9c87 0x2f8471d8e389c8b) (w 0x6c471e8017154e 0xa441c78381070e 0x54c1ae8ac89c77 0x29d416e80b10192))) (q (q (w 0x2da44e34e478362 0x2302724c8dd125a 0xcfa725c90f060a 0x1ac4419875b16ba) (w 0x1ddc5368aca9c9b 0x172c20f4e4f9b56 0x272c1828e489ca3 0x2b4c5654e4992ba)) (q (w 0x2564729c8fb122e 0xeec0f283729cab 0x393c4894e579556 0x243a72cc95f1c9f) (w 0x2a8272dc8db0442 0x2a8600b879f0636 0x38f61c78e3d17bd 0x1b046d587e50eed)))))) (q (q (q (q (q (w 0x14a40c647e58bc2 0x1f944af4e5d81c6 0x9cc24c8a0c9cbf 0xaf4300820f0cd2) (w 0x8d41064e618582 0x294c5dd4e6384d6 0x2fe44854e6595de 0x2fe64408901120e)) (q (w 0x2532733cd61131d 0x54a734c8871ac2 0x1ad42e8856f09e2 0x27ac5368bc69cd7) (w 0x18bc2f28b0f1012 0x36c4285849d1cd6 0x740bd854b1382 0xdac7198967070e))) (q (q (w 0xb7419680a50192 0xbbc103820f14ea 0x1784160831112ba 0x358444d83fd1396) (w 0x5c55389af131a 0xb0c11588dd1222 0x14a41c78e3d0522 0x193e16f864e82f7)) (q (w 0x5ee1c7817b17bd 0x121c00e8967139d 0x4455383f302f6 0x2f7a0bdce3d0522) (w 0x5ec067832d05ba 0x8ac00b82c10622 0xe3c71e82910586 0x1164206844a82f7)))) (q (q (q (w 0x2d1a587c0110c9e 0x13fc26e8e6b9466 0x112c4e080e307ee 0x2b241b98a1102a6) (w 0x2c3c43086b3125a 0x33c2608381070e 0xcb44dc80cb0192 0x172c2e782df0832)) (q (w 0xb04188820702f6 0x23744888017135e 0x38f414882c30456 0xe54732417b871e) (w 0x273c4308381125a 0x23740bd82df938e 0x83c11582ef1222 0xa4471e82c30582))) (q (q (w 0xe545ef417b871e 0x93c411892c961f 0x271c33c820d046a 0x27e45368c270b62) (w 0x398c110872f0e62 0x17841488221161e 0x1a1c33c83529cc7 0x130408984ea9cdb)) (q (w 0xe3c73189109cdf 0x622731c2ef1396 0x57c1c34e718902 0xae473188dd1542) (w 0xa4471e817b0c02 0x1c9c7304e63871e 0x24b45a387570dba 0x36c44e788611556))))) (q (q (q (q (w 0x272c18285e11382 0xe0446e891112ba 0x106c35985d09cc3 0x2fc47248ae50b1e) (w 0x39ce46e8861077a 0x2374724c5cb1c91 0x39847398a7f06d6 0x640c680e3020a)) (q (w 0x5c008817b0c02 0xaf4103820f0f3e 0xa441c08e3d1cc6 0x21847244e61871e) (w 0x2f5c00e85f9139e 0x81c10786011cc2 0x398c3cf88dd057a 0xa44553817b1c7a))) (q (q (w 0x110c4dc4e49871e 0x270444d89a11a52 0x275c23b81e5018e 0x29fc324801d1556) (w 0x26bc49685cb0bf2 0x81c3cf88dd1bba 0x38f473182bd1222 0x5c0088aa702f6)) (q (w 0xe3c1488e490702 0x29fe53f85ca9343 0x81c4d08e4990c2 0xe3c71e8e63057a) (w 0xc1416f817b0522 0x1e7c46e89cb12ba 0x398c15e8911041e 0x5ee148838f1c7a)))) (q (q (q (w 0xa440bd8bbf139d 0x257a0bdce3b071e 0x14a454142df8d82 0xfcc4808487162e) (w 0x2a724d0c9070c1e 0x18bc51f8e430a96 0x1b0448389a10b96 0x18da4d0c39511f6)) (q (w 0x202c1a986610476 0x1f8c52b87ff13f2 0x1a5c34a85b10f3a 0x268434186770cfe) (w 0x29d4555845f019e 0x259c1c0801d072a 0x23ec47b86c11226 0x8ac10788fd1206))) (q (q (w 0xbbc2dc8011154e 0x38f41c782c10622 0x5ec3078291002e 0x307c5a349a18bc2) (w 0x213c4a78949122e 0x1fb43f2875b12a6 0x1a541c085b1072a 0x1784307867f0d2e)) (q (w 0x152c6f686a8947f 0x2d1c071818d0a52 0x1fb452b875b105a 0x152c03d4a838c1e) (w 0xfdc4a684870886 0x33c5418e2b162e 0xcb44a989170192 0xe5453a82dd0fca))))))) (q (q (q (q (q (q (w 0x1784307822b0702 0xb04188845f147e 0x5ec10780171c7a 0x38ec0fd838f0522) (w 0x259c71941fb9342 0x5c553801d17be 0xa4471e838f0582 0x259e2a585948887)) (q (w 0x38a40678db1137e 0xe041ca8a751556 0x243c4ad892b139a 0x310c177844303f6) (w 0xb0400b83111c76 0x8ac1488e3d071e 0x268643089cc83f7 0xe5472f4a3f8522))) (q (q (w 0x2a0e430860f179e 0x326a60fcb0f0fc9 0xb0451f8a830c9e 0x7ec1488861041e) (w 0x5ec16083111c76 0xe3c00b82911c7a 0x307c734895283f7 0xa441c78e488c9f)) (q (w 0xe3c60f895e947f 0x17442b1841a9507 0x153400e85f90d6a 0x106c2e74c4397ae) (w 0x255c29b8cfa9937 0x37b471f87e512a6 0x6340718c9b17e2 0x326e1ca820f03ca)))) (q (q (q (w 0x275c3278bf911f5 0x310c64d8105031a 0xe041ca83bd1556 0x28fc30080191506) (w 0xa440fd82b91c72 0xe3c00b8011154e 0x38f40bd820f0456 0x1ee3f2807a8c9f)) (q (w 0xbac03d89d70b29 0x38e4107817b072a 0x745eb822b1c7a 0xa441c78017154e) (w 0x106400e847717be 0x193c2e585cf0bf2 0x2a9c0fd82b90c02 0x1d4c0a0407b871e))) (q (q (w 0x1d6c5438b408c9f 0x14343548833105a 0x29fa3a9c0f70a6e 0x38e4160824d177e) (w 0x5c55382490622 0x9361488e3d071e 0x3924160407b80f6 0x93c1248e3d1c72)) (q (w 0x28fe1c78aa70522 0x218412481fb11bd 0x28fc127820d0572 0xd4a127c38f0522) (w 0x1ddc4fc8a051b4a 0xbbc11a83d50eea 0x293215cc2bd041a 0x1a5c29f88250326))))) (q (q (q (q (w 0x1ac46aa8da505ee 0x20b41ea83d70d56 0x1d444f189f90ef2 0x2cc15c820f067e) (w 0x237c1c083951556 0x5c41a88db0d82 0x20f446488cf0522 0x230c71d832f0492)) (q (w 0x38f40bd88d3118e 0x934124824f071e 0x1ee103807a8327 0x29b458b844b1299) (w 0xcb439880c9019e 0x377411a82db1ab6 0x1ec15e82c3041a 0x5ec30789530492))) (q (q (w 0x9340c98e3b12b6 0xe3c00882911c7a 0xbbc03d82bc8573 0xa4471e895b0572) (w 0x38ec0c9824d071e 0xb0c10381fa8573 0x7ee71e8291071e 0x278c4f7882d15e5)) (q (w 0x135c4914a3f8eae 0x357451f8d33068e 0x45c4db4a7f9c9a 0x8ec5f88a4d1296) (w 0x2cc33c859909ae 0x16c42db8e6d13ae 0x14bc1ca83bd1556 0x27e44f785290a7e)))) (q (q (q (w 0x1d443ab86db0702 0x26b449589cd1a66 0x26fc4cd886f12ea 0x135e53f8db10d82) (w 0x12dc53fc0770895 0x27341b983811556 0x2b92541cdb1137e 0xe044df83bd1cae)) (q (w 0x1ac42948537139a 0x34cc4f1882d1506 0x38bc2f089ad1256 0x7ec3008ddd09ae) (w 0x9240c98e3b0572 0x440bd824d049e 0x8841c78291002e 0xf1c5ef41938326))) (q (q (w 0x93c12680a7014a 0xb6c19642b9871e 0xae403d82bd041a 0x92471e8291071e) (w 0x93c47b42b9849a 0x19f41a842db8326 0x1014715432d86b2 0x242a1a8c5e10446)) (q (w 0xd6629485370b2a 0x35c206ec0dd0b29 0x1a4471680670226 0x1ad42b189091c8e) (w 0x634240801d0bf2 0x330a06ec01701ba 0x19a440489eb14da 0x374485850b093a)))))) (q (q (q (q (q (w 0xc1436085e107fa 0x240206ec9070c1e 0x241c1ac80dd0896 0x32406580111bba) (w 0xefc0c98235019e 0x1ec15e820d070e 0x38f4553817b05b6 0xa441c783811556)) (q (w 0x2f7c1ca80170572 0x74311838f00f7 0x83c3f240dd954e 0x5ec3008bdf072a) (w 0x88448642b9871e 0x1f941acce4f05b7 0x8346d4825510c2 0x2f7c1ca80dd0572))) (q (q (w 0xa441c3815f1542 0x1b04300838f1c7a 0x218446f40dd82f6 0xa441068da904aa) (w 0x334c341833e8573 0x373c46087ed0eb6 0x1b0446c82b9041e 0xae40c988c08573)) (q (w 0x2f7c0bd80dd078f 0xa441c3815f1542 0x396c06ec38f1c7a 0xe1c0af8aa10c46) (w 0x2a9c1488e3d003a 0x268426b4a83871e 0x180448781931c6a 0x2a8446d8a8302f6)))) (q (q (q (w 0x38f4148838702be 0x7431180dd071e 0x16c206ec017154e 0x83c2cb890f15a6) (w 0xaf471a89c51256 0x236c188824d0752 0x2a845ef839512b6 0x38f4148838702be)) (q (w 0x743118601071e 0x268606e8017154e 0x27244fc8bbb125d 0x2722541c9130fc6) (w 0x9341d48a831b9a 0xa445ef8395177e 0x2a0e4d08601071e 0x394a569c2df1cb1))) (q (q (w 0x64c4ac8ad310c2 0x5ec1488a8311f6 0x3741c78bdf072a 0x88447d49a19342) (w 0xe3c10782bd0622 0x5c06e89a11507 0x237a4d0ce3d0522 0x3744d088c7177e)) (q (w 0xa441c3815f1542 0x236a06ec38f1c7a 0x2f7c0bd88c7078e 0xb045f083111542) (w 0xe1c0af8e3d01ba 0xf1e148838f002e 0xe1c0af824f0885 0x93e06e8291071e))))) (q (w 0x243447b860f16d1 0x1c9c30786608887 0x26863608dab0ef6 0x27144958e65121d) (w 0x17f3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14942159955973048942596),(9,1053962173398220933),(13,1053962173398220947),(14,1053962173398220963),(15,1080952980809744496),(46,84628054328772927114387461),(52,9740061028098951421956),(53,9740205143287027277828),(54,9740205152083120300036),(61,2676412049893152846837425982728000534343065641),(62,756688309946753156),(63,900812294652502148),(64,8892199941622394495030),(70,296760788041313190439944448717391366594693),(80,14942214005766452543494),(87,103366643687583),(96,65803925516475790999507945015663132678),(108,124824616366432827151122451),(110,71636455789562286868553885),(111,117658147291287),(112,842259452048605331),(116,1387137825643929619),(124,119988322805688494993874950),(129,10470228117),(131,849262534061875136229701877801),(140,10256777031044749778962),(141,10256777044239291965458),(142,122060220342419),(143,16174997628),(146,31435871668052555634909206),(147,819742003801809042),(148,963857191877664914),(149,963870386419851410),(152,1523770),(176,100062873436205),(183,841883854731547916005938503693),(189,7600900826617349382268),(191,132507124736176),(192,7121289991997915218074),(197,66499000599488434212601996),(201,69823066983571452188663861),(205,309514329371816496479424815129),(210,126940679326662691903455254),(215,982944340424173133789904551940),(224,84628386437721347741392904),(231,106390084321065884673318929),(234,1947304454500553425822304321011718),(235,1947304459941199242945950717706246),(253,584377521609683061204575297577),(258,124825206662251983023669283),(260,37782916774040687840886804),(264,119988322805682997972582406),(269,89464347790447414392070149),(279,11544101029),(281,3383639),(290,10847144907794660253730),(291,10847144912193109418021),(292,1040434329870999715),(293,140203236122793),(294,69823067010600747205419165),(295,69823067060140343106494621),(296,819750800968704162),(297,1035923583082487970),(298,1035927981531660455),(299,1035927981531652258),(301,1072094764001091355656017322025),(307,66497783024292733092102268),(310,3252549),(329,1058441031329284259),(331,1058452027922145455),(344,1603340847884607524),(348,313091516699218798606217527652630999343144),(365,126450682634277),(367,1144019867126440049),(369,37782510914145868839231508),(381,89464347776934416151093256),(390,122105640140007374858846224),(392,510089633756252594936701231238),(394,8892258482369363951750),(406,1396149973036613654),(424,13134644792562733621253),(428,5152301530435833985238112584146981),(431,558486489525461017),(447,510089633756239082487679156358),(465,11437512782895235981337),(466,193137991266184144307630505990),(475,62266579616690819971547270),(476,6936818045461833441437),(483,62267206824003725008543784),(488,1711436585126092892),(505,13423386756),(506,631420150498008127156727611478),(512,119988581132171368913592326),(515,11953868503918762827780),(517,1144037465621479582),(518,13691822212),(521,179226167279687),(522,179227241021511),(523,3763523139640452431888),(525,14362935495),(526,15436677319),(527,15436792007),(529,479174399717941774146602776945495844134981),(535,999920078253449373),(545,569507428808262345856850927652),(554,105564458188824),(558,128657491853447),(584,1080978823225868432),(585,900808995714924616),(593,12396644407632368042000),(594,12396716465226405969936),(595,12396716473473078755344),(606,819742003801809029),(607,128457260601557108140711977),(612,14647120165776485146642),(617,21270183535845799598320161641931808774),(619,1471349883906675475084586225291747792544943481502984118308),(637,1040453574143320214),(642,3300651862799550348130901652447504217611141126),(650,12544213862120780636180),(655,129661795582611912733114394),(657,995415926924345531),(661,17614238568164229386743450646725435398),(675,56494705102122083458993476406652141588),(681,2150175607069896720337866078683142),(683,11806492721257092816913),(684,8032096675049588280127517135863814),(685,1576312652513886238),(686,1576312102422495262),(695,1008928926708973726),(696,1080995317913796782),(697,1144036915530088606),(701,93393098625440303915671572),(705,596749970494228270751131402260),(724,2596457946014932521491053295345714),(740,1040440377788924066),(742,15973802119),(754,911162558709727160407928733737),(763,124826092376219787239112746),(765,4807396597741761843174516936949900),(769,31058169933763471569580068341419046778761868525572),(776,7971868421699069399618304646594596),(788,16108069036),(790,37783101295529569072619561),(793,108203030288100962167349295),(794,1648379043718709294),(795,1648378493627318318),(805,1144046262788374758),(806,1076457628526428294),(807,11400484171913575448596),(808,1144046262788341934),(809,1144045712696983726),(811,207996898847158477818741964804),(812,37726371512884956802973384372658518878577282498566),(814,139653681987788),(837,15938536383717355175986),(841,1787994479853748278),(846,8276064954694311554513083642109972),(847,14757953772948514619450),(867,66497856833785376866992273),(868,15089733908562725355524),(869,14499438098204019703812),(870,1825580282690812405835944039596036),(871,14647012050793696116740),(872,14794766178158820032578),(873,14610172612439680614406),(874,3318039),(875,14351918195407746891782),(876,15089787958356128956422),(877,11400650846886532186148),(878,3481897),(879,93394242494713510052266004),(880,3547417),(881,13540261456164526620678),(882,193140408490553001469529890820),(884,3252489),(885,3350793),(887,3219725),(889,3350797),(890,127243058301481241373081635),(891,140203907670182),(892,130568490019389275818967082),(893,14794640053176776130566),(894,15385134061506068627506),(895,32702415028987189600061777988242621852080230498310),(896,14056968488198980911154),(897,1744450650320982405170890815881220),(898,3252503),(899,1744480360882367976155257424183302),(900,1148524020469555354),(901,2810137),(903,3449113),(904,3121433),(905,1711438235534573681),(906,3219739),(907,122515776477763327340115357399514867712006),(909,3350811),(911,3514653),(912,3481929),(913,567612258207661202856248856886606716674054),(914,3481959),(915,3481969),(917,3252519),(921,3449129),(922,2531625),(924,3547433),(925,3219755),(929,3416365),(931,3481901),(932,3547437),(933,4237311745022750506392440503135045280143114246),(935,11437445230550361497641),(937,2596457951153457591195980693536793),(938,38690238463172448319062045),(941,3547445),(942,1032480683002407275170045272084),(944,3449143),(947,3547447),(948,3383611),(949,3416379),(953,756693807639068712),(959,3547457),(960,3187015),(962,3219781),(963,132506654728361),(964,3187039),(966,3252551),(970,3449161),(971,3514697),(972,3514711),(973,14352044320389790793794),(974,14499618272979467206722),(975,56826413396899792099238028),(976,102761941677051505598177305),(977,15053020595190753755202),(982,3187055),(984,131403183644834),(985,114362699284549),(987,316950432973813390959104466969),(989,140203907670238),(991,2596388618048186531751827274465305),(993,139648849559684),(995,1053962173263609884),(996,12544182333624451440660),(997,1035916984536039526),(1001,963859390498111574),(1005,140203907670214),(1006,3514721),(1007,89070240825428),(1010,37783101313542318113234980),(1011,14899929111),(1012,1607853794636169308),(1015,108505815185863076356096048),(1017,89070240825396),(1020,864780198695960640),(1021,1053962173263822902),(1022,729666712316706840),(1024,279798025256529416402686427142),(1026,1053962173263708200),(1027,12544200349122673451028),(1030,89070240825468),(1031,1008895386771816544),(1033,316950433490457340159290130482),(1034,12617996332616766644249),(1035,8154447273364171366557),(1036,65893984305373307922112576),(1037,40047415448407145074525127906449227916),(1038,20771398479256600583629474769317969924),(1039,128657491853396),(1040,8043699253277296517204),(1041,11437512784544503603238),(1042,11437512784544503603222),(1044,4390739469092807680020),(1045,756690502862282780),(1050,1080956277935153192),(1053,37726371519691933227391263385283316031883854266372),(1061,140203907670175),(1062,631422266339499335696111747206),(1066,15237560108916996194354),(1070,62870636635070970534658181),(1072,1148521271623344298),(1090,1085498367181136048),(1093,14647012061241271173124),(1106,118780098020886115820675078),(1109,986394433817075869),(1111,15385147566806989709348),(1125,72845197015620544632070284),(1128,71334740861516989100040349),(1151,1148520721598988442),(1154,128657491853364),(1165,2548021),(1168,38690238350582458037477401),(1177,7600927848764735201414),(1178,72845344643623477736407197),(1179,132506923622566),(1180,11806479210458210762777),(1182,1085496718316462281),(1185,421996660355358394052522362193109764456468),(1189,4353710854812477866004),(1192,1053962173263904832),(1201,855787295844049043),(1203,1013424279126278301),(1205,12949965645805820968966),(1207,71333523232275341860118673),(1209,1085497267669303441),(1211,1711438235534450733),(1213,1085491220019675281),(1215,554626153516774707917492453380),(1225,986392784616775837),(1230,1080992568060772464),(1232,309519166034501288314603438121),(1256,11806492730053186011181),(1257,846844682201284956692020650015),(1258,103366736637259346346434585),(1259,8301962670360853979270),(1260,584365431650461100515561529484),(1261,11252865191024542220294),(1262,3416373),(1263,1085498367180873873),(1264,1711438235534458939),(1265,3449141),(1266,15772393628),(1267,2150158270771006118228631549427716),(1268,13134568226420125245481),(1269,3416405),(1270,169328482099220),(1271,3481957),(1272,2924853),(1273,1391671665465507876),(1274,1582191371073917402547305542893572),(1275,2629929),(1276,3383607),(1277,2629943),(1278,3383655),(1279,2941285),(1280,4058770141604397555753),(1281,8892344075504718184593),(1282,3416445),(1283,3121473),(1284,37783433305407044301864985),(1285,1715941831134920736),(1286,7674638256168252833801),(1287,169328750534676),(1288,1013431975908941969),(1289,3514709),(1290,3121461),(1291,37783433354950488090910740),(1292,169328347856937),(1293,65304004585526153747135320181203599366),(1294,109964115378216),(1295,1711498158918287452),(1296,8301962680807086891142),(1297,169328347856941),(1298,596747853952022052270171693201),(1299,1387137825644060713),(1300,8707732492637753811089),(1301,855787295844065437),(1302,15237560108916392214578),(1303,1035937872505012265),(1304,14020102025499227365405),(1305,2793781),(1306,3121467),(1307,309511609325692414002767011862),(1308,26599504225741490708725768),(1309,100065961246871),(1310,871548476862227118711416299549),(1311,11400664367031531667492),(1312,115154907121677145612157008),(1313,316950433490362762368092143648),(1314,97021019827457707723063328),(1315,1715941831134806048),(1316,17114316895),(1317,17113538623),(1318,2150158270771006118235229424582662),(1319,2393542227302386202213211216969736),(1320,1004422574141300882),(1321,2548009),(1322,140203706294487),(1323,3449189),(1324,1085491220020011168),(1325,95668115996756),(1326,1085491218744918152),(1327,2629941),(1328,2531629),(1329,127008023060646),(1330,14020088513050138288157),(1331,1085497267669508272),(1332,12544177830023884120084),(1333,110514207260804),(1334,3416421),(1335,3023205),(1336,3121453),(1337,102770058275972434868215828),(1338,927846538478362758),(1339,56523776100114064710279313),(1340,2924885),(1341,7600927858112328761478),(1342,1391669466039353380),(1343,936859236566245521),(1344,140203706032311),(1345,34231414130436105322625723557436792869),(1346,126035128817739416312422420),(1347,3449173),(1348,1711438235534327867),(1349,107900983300638041969311782),(1350,127008023060630),(1351,140203907670206),(1352,68010194857569609359491216),(1353,38688024543114886778191892),(1354,1391682657964130336),(1355,62266616528186768629039238),(1356,11400484201054459166740),(1357,9408767325230800699526),(1358,1013430876196380832),(1359,6085460710890110692861538700902412),(1360,510088122598960060052230357132),(1361,3579051196402905620505),(1362,1711438235534327859),(1363,986391134342504605),(1364,140202833797310),(1365,9408767324131020636294),(1366,12544348970109400285204),(1367,3121493),(1368,316950432567971501190817284116),(1369,725165861937872960),(1370,1148550410090700969),(1371,196266382737444),(1372,3837364157482021568548),(1373,553999933335052324),(1374,15384967403578830790681),(1375,99135754527523827993837585),(1376,103367511432038939215175702),(1377,255045572327589054522597621764),(1378,119988322805680797674160132),(1379,1391682661991268460),(1380,117659959255191),(1381,13134644792563941679145),(1382,169328750534692),(1383,1582191373794443236556237485244420),(1384,1085491220153893009),(1385,76773873658265339802665001),(1386,8892258491165993844870),(1387,1013431975908941975),(1388,123709756727446),(1389,316950432789363953623858864169),(1390,1441240400035061822),(1391,123709756727494),(1392,122060220391577),(1393,8892326058906380476592),(1394,77077323026168209804099718),(1395,193137688850243785514731831302),(1396,1387155418031357977),(1397,37783433354953237272592409),(1398,89464311009554755215458312),(1399,10920936392637465042980),(1400,1711438235534458979),(1401,114861087521699731826606116),(1402,1396215947962236935),(1403,38690238400111058822291504),(1404,11437445230550093021225),(1405,65305221530102373437800687510730457094),(1406,1387141124380270633),(1407,2629913),(1408,3514649),(1409,11437512782895236112425),(1410,14020102025498287939661),(1411,415961757322706005379592093700),(1412,25692367130158954212229145),(1413,12544222869869589766164),(1414,12544182334724164362260),(1415,846779545894019135),(1416,3800344561398210437140),(1417,84628386424216046014742548),(1418,1711438235534368845),(1419,13134590746618426368036),(1420,1603340847884705865),(1421,2924841),(1422,14610298737421724516418),(1423,1582191373794258791636246970105860),(1424,871548477452536442068228710432),(1425,97021019827456608211435552),(1426,316944084526660255639478206472),(1427,1947311891813782304172406491709446),(1428,11400484171913575432200),(1429,252563344724350988826827685894),(1430,14462598659850004201478),(1431,1715930838636183620),(1432,7600927850414807957638),(1433,13208400238162756575270),(1434,11437373172956055093273),(1435,1393950400484699764411160911033982307113762822),(1436,316950433490434827659516706864),(1437,139654083879021),(1438,316950432235930115561029345305),(1439,309521886043754414385807376404),(1440,841892317396766186440424194068),(1441,103064763441271372811632648),(1442,1387138925356941332),(1443,1387138925356982292),(1444,316939248823404318968938438661),(1445,169328482099236),(1446,12544339963460102823956),(1447,11843201542577665228825),(1448,26296534919090384597680153),(1449,102763306790158905553362969),(1450,102762089264516543759417349),(1451,1535786853541363780),(1452,32644834493762917246771220),(1453,1715930838636183588),(1454,4612172464367922995236),(1455,1535797850067124316),(1456,38690238463179047670816788),(1457,11437512780696078565398),(1458,215423631687444204203330945044),(1459,26598323611591230288461832),(1460,3984960620922673635364),(1461,316939248823381792174238777352),(1462,100615380787239),(1463,10920981427534227120136),(1464,29319587364910404303265800),(1465,316948315767091964934095159328),(1466,16020111928430140967780360),(1467,14020102025499227463709),(1468,11400641830890110623764),(1469,27808540860944495759736852),(1470,2941225),(1471,139652339515511),(1472,139653413257335),(1473,16624685518704097037041672),(1474,911162558709718157058575507504),(1475,103370499912665271219404822),(1476,103367511405016791560798230),(1477,103370499912665271219429398),(1478,126035239624308497970798660),(1479,1582191373794258791633498526580740),(1480,169334790332466),(1481,9408767324130752200838),(1482,846844688030451579284428832793),(1483,140202833797318),(1484,1387138925357015081),(1485,4612172464367923011620),(1486,7121294495598011400220),(1487,121509793833158),(1488,121510733471942),(1489,1085498365838729361),(1490,1891642144013107292),(1491,132505111232623),(1492,12544200349672563974164),(1493,257507548283359593711190442004),(1494,127008492937417),(1495,5172524538564969086168087057793158),(1496,9408924974308643963053),(1497,1148550411634475184),(1498,631422265417103577517823074438),(1499,9408708775136103604384),(1500,56825896815999337094086801),(1501,11437445230550093045801),(1502,130307162087642),(1503,1148524020469555370),(1504,140203505017022),(1505,1148550411970207920),(1506,2941211863021529687805143822876678),(1507,7221379649562174636765574978633749),(1508,1085498366912733360),(1509,756688303839027224),(1510,140203907702974),(1511,1058450378654703789),(1512,1058450378587480221),(1513,316950433490340241070950596628),(1514,12752183431),(1515,8154384221869138354346),(1516,140202565394622),(1517,1891582220629393500),(1518,13135468946345599344676),(1519,855787295844180131),(1520,8892258482369632387206),(1521,9408924968811891450057),(1522,13135468948547038519332),(1523,1891580571160510556),(1524,4611965274043435032602),(1525,89464348038150891455676424),(1526,119997251088368065889599494),(1527,130857387614409),(1528,1148541614803312800),(1529,93394242494713510253731860),(1530,13208400242012188368934),(1531,1764762774112797123438590556241924),(1532,594280738806729653205749538852),(1533,2292174757820739162940200003551238),(1534,855786745148711066),(1535,1387155418031472665),(1536,104465885880343),(1537,1914089222240485412),(1538,12544200349672429223955),(1539,89464347758918368374235141),(1540,89464679944432381115793433),(1541,84628386437713650757304337),(1542,292179540974397115527594188822),(1543,881516069912867802284160221204),(1544,123314344747336099095494722),(1545,732930326656033150554448666660),(1546,93700274384280239817023538),(1547,13208400238161817026598),(1548,420603628787006256175701531918310716899334),(1549,1612345296145539113),(1550,13134550208724221894692),(1551,31240651139917927807694599869815922724),(1552,1040449724912951463),(1553,10330856773201271357448),(1554,13134568226422138445865),(1555,1603340847884443689),(1556,1535784654115209252),(1557,267426484172910318936398544964),(1558,316932297057197157435354382356),(1559,2941237),(1560,38688024570139234126790676),(1561,56497625724535842859483891440925409293),(1562,11400556238304780255240),(1563,1261056275853246471),(1564,881516069802133277053852786708),(1565,56826413396900891879309452),(1566,31435318319780686702387225),(1567,17113669695),(1568,176475173437476),(1570,89469292342050336423616548),(1571,17614096571487847244258675841193607174),(1572,12544222869320035377172),(1573,1603343596932366372),(1574,14647174191377277050914),(1575,118781573940590636859768898),(1576,402940849268354554979701151309569401716744),(1577,209460522270756),(1578,1860053724232704050),(1579,1387155418434150425),(1580,84628312650750550461325332),(1581,11806492703664504168489),(1582,1531272257522393108),(1583,65305221574669726230795419363173744660),(1584,102762716471831098466869268),(1585,72544367756496607901180049),(1586,12544182333624384331796),(1587,13577380161131920351280),(1588,1261056276323049479),(1589,108203214755541697383677987),(1590,15237830327094399754299),(1591,84628054292737532555853841),(1592,1603340847951454243),(1593,2150158270771006118239079124484100),(1594,17114710079),(1595,8892344075504718553248),(1596,128657491853436),(1597,10920940892388331905032),(1598,10920940892388331823109),(1599,980472087565787576298069237766),(1600,421969742677092898114105378711087295365124),(1601,316932297278580605966199455761),(1602,31060032041904160473561125012703293039438213578768),(1603,1531274456747122755),(1604,812120101089475198925517692953),(1605,11806492703663765790737),(1606,11806492703663296028689),(1607,554629177676250378731163729936),(1608,76770700660638330011238416),(1609,12544200351321898524740),(1610,12961311729172319095035640455412973574),(1611,126034354013955922254307333),(1612,20771479556897906320140004203283292166),(1614,11031504262140027600902),(1615,245139331487481008941919420420),(1616,140203907703006),(1617,792376530542399082087926087711),(1618,97021019899524099196387376),(1619,702630267856855124),(1620,106390194929469984315006999),(1621,1603340298195673129),(1622,12544182333623511449619),(1623,571996005338304935880305590325),(1624,4722929482856751865924),(1625,2596457951153457591195981700079636),(1626,309519165554800374005033672729),(1627,102763306790157805840179220),(1628,3837305613436584140808),(1629,869298635421351964),(1630,8265010643660253265948),(1631,28412966877252667945926681),(1632,28683330126454147512456834814838538996538088325138),(1634,12581075788782494711816),(1635,217903139613466025860607934472),(1636,13134644787615803744297),(1637,1391682661991022651),(1638,12544200349672429264915),(1639,38690238463187841481850921),(1640,316950433490434828759296966736),(1642,7121298993149721706653),(1643,8892199942721302167709),(1644,108207678930658481849253958),(1645,983043179517860691706351165446),(1646,1801492083791020062),(1647,115154907193743536816980016),(1648,140203504681135),(1649,38690238400125902631862304),(1650,631422266634732816967113646214),(1651,14499438109751106387972),(1652,508963386433052713),(1653,38690238400131952093601865),(1654,1058448727910678691),(1655,1085491220020043936),(1656,2941239),(1657,1085491218744901768),(1658,217903139613398485610763853829),(1659,93393873492284639728648230),(1660,1387137825643855877),(1662,17114194087),(1663,316938342129080146442427039769),(1664,187470289715220),(1665,309514329519480531507009175572),(1666,37782510914158513357234201),(1667,11806492721257092988959),(1668,11806492721257092931615),(1669,15385161086951720656916),(1670,11843278096073809510408),(1671,886442141503232741825787453510),(1672,2231322579063310946032723608133657),(1673,84628386433217747979804692),(1674,2393557092557860895820887300947988),(1675,881516070503195144439139172372),(1676,11400637341584805478450),(1677,2596388618048038948790389746933780),(1678,93393688858179925933588505),(1679,35666447904377508301316118),(1680,1878047777414856729),(1681,2535593383625391394698074006011929),(1682,89464679944430731848351769),(1683,2810165),(1684,29319661241959791401967641),(1685,2810197),(1686,103065279977135281921474630),(1687,292182262422707962826025648148),(1688,316939248823444842569021964296),(1689,169328482099241),(1690,111225898279995991730290733),(1691,316941969644422260778479255581),(1692,487341179099910319049438164106234877755414),(1693,886400735498763035597200875593),(1694,3579060210200169848857),(1695,108203214755541699262816303),(1696,9372031486712725946576),(1697,193137688850243783865464389638),(1698,1603340846542389284),(1699,19608344260406572436250161416688418884),(1700,103367511432038939215175750),(1701,14315015690164528848900),(1702,1582216129874555527191914881269764),(1703,89464347812967062064930824),(1704,14832672900),(1705,871548477452536443167740338208),(1706,1711438235534499947),(1707,517249969199395741771411336494911381028870),(1708,26599504347346928864100372),(1709,10920981427534227120166),(1710,38690238400132499902996521),(1711,140202833797303),(1712,382846104058011673),(1713,38690238328066110912897049),(1714,4612194954325560467464),(1715,419240837358325359305714266051415610802180),(1716,106112872497284),(1717,119997251088368065554096134),(1718,1603349094557614148),(1719,292185285143080864320627982356),(1721,3568293473951001783873481628482616606197153798),(1722,21270183473945170598315365130217791494),(1723,980472087565864149586362368006),(1724,1032535083446714748774889324564),(1725,15384998937023700680772),(1726,13245176624473392693316),(1727,8032775076166156840076030987845698),(1728,1711438235534319645),(1729,103366957998189880329822233),(1730,170159296017521807157260203128828180086788),(1731,8892335067754902659248),(1732,8892344063958369763480),(1733,871548477895258300936567914521),(1734,106390084249006641368277017),(1735,140202632011927),(1736,3800421132487614603289),(1737,1765463836863447070),(1738,1004402782663532690),(1739,8523364146486831284376),(1740,140203236270255),(1741,20771479616322655426023469252228661254),(1742,3210116305033915211784),(1743,14020912675081622560813),(1744,881516070650823141874752585748),(1745,208915800236139),(1747,119988322805688496067747846),(1749,11806492730053186011177),(1750,83566440718357),(1751,11275640979),(1752,131950053171265),(1753,67706044436820298564018201),(1754,102763306745121806009704468),(1755,13691822217),(1756,14020102025499227463765),(1757,140202833830078),(1758,234970917046957106232311787439121556788302328103043078),(1759,1924905699427054138844654218362020541764606029068599607300),(1760,123159664853081),(1761,1008923970248548377),(1762,7896071203610115440665),(1763,13208400243661858463782),(1764,9372031483412445790382),(1765,132505111232621),(1767,1603350194404778020),(1768,140203907334319),(1769,140203907358895),(1770,1711470121371664476),(1771,1085497266058690705),(1772,869299743993495686),(1773,864785694039113777),(1774,15906414724),(1775,316950433490322225022971912217),(1776,1085481873164509360),(1777,1085481872627466372),(1778,1076489516310028442),(1779,999920078253678749),(1780,1387137825644060692),(1781,17114579007),(1782,1008911878305325169),(1783,140203705983159),(1784,140203705950266),(1785,107900983327660189825122374),(1786,71333560125763489279221893),(1787,1603343596663513133),(1788,111225898279995991998603281),(1789,3579060210200035606557),(1790,12281937960),(1791,38690238350584109049749529),(1792,4612122914324849532953),(1793,17046904872),(1794,1391682661991153756),(1795,11806492703664504234016),(1796,14020088508102336061532),(1797,1891582220629147707),(1798,35665710021103761037115412),(1799,1058449279075852442),(1800,12138371980050819596356),(1801,163281033904164),(1802,855787295844196525),(1803,11474424317879643684914),(1804,2474746155116667824822939088732185),(1805,1035923583283822759),(1806,65803276479368473629441959649234632710),(1807,628940037776913479627451900052),(1808,1387176858575347732),(1809,8892344063958369968296),(1810,1148550411969757359),(1811,60453005978409947709644825),(1812,38688024583651132856205353),(1813,13134644792564008910884),(1815,131954817966121),(1816,855786745148760221),(1818,131956831748201),(1819,131956831232041),(1820,4888600518603797476624914449760396),(1821,8892258487867190567069),(1822,7600900826617349382285),(1824,11437373172956055117849),(1826,8855446054062535483441),(1829,1080956273908154417),(1832,130856246632614),(1833,475423985822573473003137908777),(1834,569510453225794283564383584297),(1837,131952670539813),(1838,6936696433976229470229),(1843,9371846756102727606297),(1845,1535757713060208660),(1846,1396170314471628838),(1847,846786653429897556466059370521),(1848,71636418824001700930732172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2186356,get4 s2186356 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2186356 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21845fc89a11ca9 0xf1c1278e350ca2 0xc445f082dd0c5e 0xb042ff820f05de) (w 0x57c55080dd0586 0x745ef8387072a 0x5c55382911c7a 0x2a9206ec17b071e)) (q (w 0x281419f83471cba 0x1b046d5877713ba 0x110c1ca8a751caa 0x38f40bd8bdf05de) (w 0x3952127c38f002e 0xb043008c1f161e 0xa4471e817b049e 0x954106424f871e))) (q (q (w 0x96415e838105ba 0xa4471e824f041e 0x38ec5fc420d871e 0xbbc1ca820d041e) (w 0x24ac72d8b68849f 0xb0c3008625138a 0xa4471e82ef049e 0x83412c80dd071e)) (q (w 0x256c26b890e849f 0x1804312820f1c6a 0xa4471e82c1057a 0x3740bd838f002e) (w 0x2f7a106c20d04b2 0x8361c7820d049e 0x1894127c2b911b5 0xa443cf82c1118e)))) (q (q (q (w 0x231c1c7824e8573 0xc8c55588de849f 0x37410682b9049e 0x38c41c78e3d02f6) (w 0x57c738424f802e 0x93c1158aa10586 0x83471882b914ea 0xe3c00b82911c7a)) (q (w 0x412106c0dd02f6 0x24cc068818d029e 0x4400c82ed06fe 0x374160847717ae) (w 0x5c18882bd040e 0x53e148838f1c7a 0x16dc4d583fd1311 0x1d5c4fc89ef1776))) (q (q (w 0x38d44898b470ea2 0x41403b892f11be 0x7ac068818d01c6 0x192c0a7839514f6) (w 0x18043128477041e 0x1e7c16082bd17ae 0x641068311177e 0x5c00882911c7a)) (q (w 0x83606e8459071e 0x8ae4ac8ad312b5 0x53a127c2df1399 0x1f944e6414f8752) (w 0x2a0a115c8df0456 0x396c16f88df06b2 0xae459d822a8573 0x5ec00b864b029e))))) (q (q (q (q (w 0x2a8443080dd08b2 0x38f4148820d0772 0x1894160414f871e 0x38044df417b97c2) (w 0x8ae4d6890f1132 0x53a15cc19f0281 0x8341dc817b161e 0x5c1488e3d01ba)) (q (w 0x1ec47d414f871e 0xe3c0fd8625121e 0x53c0c9824d01ba 0x53c12481931182) (w 0x37dc1138ab680f7 0x125435a89a481bb 0x2adc613414f892e 0x27c456641fb8442))) (q (q (w 0x1632106c221184e 0x42c1ab42498a52 0x864151424d8676 0x298415142c385f2) (w 0xbc417f8b2c85bf 0xbfc52642ed8f3a 0x10445458b1886b3 0x884137437f8b2e)) (q (w 0xf1e1168df48773 0x1b62221c23f0659 0xbe449c449583a6 0x135e17c8aee892f) (w 0x192e03586e90da5 0x1f2328c219068d 0x394108479f806e 0x82c12849a19afe)))) (q (q (q (w 0x29ee55786a8934b 0x2a0e1fe860f09b2 0x2c72545c6e900d5 0x3e41a34aa18422) (w 0x2a9e30b86aa81f3 0x1ac2557cb1f06ad 0x1ac22a2c6150a8a 0x7f44fa4ad38c2a)) (q (w 0x2c3e20884e493eb 0xf6a59dc1131a3d 0x11125fcc1d30612 0x29bc32f444587ee) (w 0xff43d04a6f9632 0x16142318586983f 0x19f462083da88c7 0x19f470982729883))) (q (q (w 0x326e6b089ac9887 0x16ca661c11f1395 0x30845314cd39636 0x30862f085b094c7) (w 0x262267dcc9b1315 0x28cc1a14d719ac2 0x26146b089a69b4b 0x1d645098cb69b53)) (q (w 0x35841a1898d130e 0x88433d867d01ee 0x37d65198bfe9b9b 0xd0a709c5491bcd) (w 0x8842f0860f13e6 0x9ba716c6790cfa 0x38c611a87570dba 0x20d460f83fd16ad)))))) (q (q (q (q (q (w 0x233446e850f0bbe 0x195433d867911a6 0x1434287898696af 0x29ee53d8cb69c67) (w 0xc0471dca9517fd 0x38fe4f785ae9c7b 0x2c4a721ca33183d 0x85c40e4e4781ee)) (q (w 0x143c7218bfe9c93 0x1024256844a9c87 0x1a444dc440980e6 0xf40c64e4d925a) (w 0x25c15e8bd71c9f 0x395607b8e2c97af 0x395e461892b1246 0x396648b869112a9))) (q (q (w 0x397648b868f12b1 0x2b9a4f9c9f3067d 0x53c4eb4e5f833e 0x2c60a780b093af) (w 0x2a5a1dbc14f076d 0x53c5104a97829e 0x2b560a78ad49443 0x2ed25f0c14f17c1)) (q (w 0x53c54d4bb5829e 0x2aae0a78aaa9537 0x2e4a5d7c14f175d 0x53c53a4b93829e) (w 0x760a7801c94eb 0xc4240dc14f1035 0x53c5984311829e 0x6e0a7801a9663)))) (q (q (q (w 0xc52009c14f0025 0x53c4994315829e 0x21360a7884c9267 0x38e21fac14f07e9) (w 0x53c0c94e39829e 0x5ee0a7817a8327 0x2dda03dc14f00f5 0x5120a7c6770d86)) (q (w 0xf5c1a7874b00c6 0x2c043bc882d1272 0x14440e8875913c6 0x2dde6d18a4c869f) (w 0x272c4d783051c75 0x28144d083409c77 0x3104302877713ba 0x217c4b28aeb1272))) (q (q (w 0x8ac70083051322 0x19dc33e81d11c76 0x380446949a1825a 0x1c4a4d0c9a111ba) (w 0x13ca71dc677105a 0x88445f4d959b2a 0x1a344e34e61844e 0x399634689249cc7)) (q (w 0x2712731ce631371 0x26da734c92b0d1e 0x26d2738c92b0d22 0x3992739c9290d22) (w 0x29141eb4e658d1e 0x1a344d94a4583a2 0x1a3446a4e75937a 0x1a344db4e7791b2))))) (q (q (q (q (w 0x178c5174e79938a 0x23342ea88d8945f 0x1a444c24e7b945e 0x1a344c24e7d923a) (w 0x1a444614e7f9312 0x3a0646388d506ca 0x3a0e4ab8365124d 0x310c3ab865b1805)) (q (w 0x19e433e8221067e 0x1a344ac465b80ce 0x39947394c0392aa 0x39ce34788c29ccb) (w 0x3a1635a8c631725 0x3a1e02a85631552 0x307a744cd611cfd 0x1a3c4d54c1f8a1e))) (q (q (w 0x1a3c4964e8b9246 0x196c6674e8d938e 0x196e33b867d1306 0x3a3e0e886c507b5) (w 0x269a626cc4d0de1 0x3a3a748c9ab0d1a 0x1b046674e938602 0x94274ac6770cfa)) (q (w 0x1a3c4934e97840e 0x1a4c3694e99937a 0x3a6e2b484fc8d27 0x26fa74ec68f1311) (w 0x1c8c3bb4e9f8d82 0x217c0cd822107ae 0x66e469899112ca 0x26a2391c6c51641)))) (q (q (q (w 0x3a2473b4b21983e 0x2d5c46d4e899d22 0x26a46fa8b2096af 0x307a590c67b0cfa) (w 0x35844d84df59466 0x1afc6674ea191be 0x2c6453c8c1e9d47 0x3dc29b882894f3)) (q (w 0x260a752c95d12a6 0x254a753c98d1caa 0x393272ac95d1caa 0x1a444914e579cae) (w 0x15c5b34ea9934e 0xfdc52c8cf30376 0x20a43d089c30a52 0x27344af8a131c02))) (q (q (w 0xd0c71683650eb2 0x88407b898f125e 0x26c475086910a06 0x19f44e789bb11be) (w 0x36c44d04eab8cf6 0x172c1ad86b69343 0x2684757c63f1d5b 0x370475583731d4a)) (q (w 0x3a8a752c12d0aea 0x2132751c6770cfa 0x212c02a841b15aa 0x3a8c7388eb18fb6) (w 0xd946cc8e811c9a 0x3a8e7558ea50792 0x3a0472ace5512b5 0x3a5475789be9d4b))))))) (q (q (q (q (q (q (w 0xdcc4ab88d71382 0x36ec63c4eb3825a 0x12a425b86451726 0x15c11a844b0b96) (w 0x30f46218bab07ee 0xc14110850301ee 0x26bc1af898d0bc2 0x19f443a89cb1372)) (q (w 0x3ade4eb8ae49d6b 0x3ae635b8bd50c92 0x1acc02a89d70b1d 0xd6c1e085cb0b9e) (w 0x14a42a188b91d72 0x26dc07b85031052 0x20a675a8e95135a 0x19c5ff873504e1))) (q (q (w 0xc14753865b046a 0x106c67d8e2f0b9e 0x1cd633e8eb51052 0x20d43608ac717fd) (w 0x1cd446d88d311ba 0x4b41b986770cfa 0x3a947558ea31d66 0x4b41b98ead0c7e)) (q (w 0x3dc4d347359d56 0x395c73886911c5a 0x36647408eb11c9a 0x3aac39a83c906ca) (w 0x270464c89be8e6b 0x265c4b688671352 0x395446348299342 0x19dc3608712958f)))) (q (q (q (w 0x173413a884c9cab 0x3954738863f0dee 0x284c4168c1f1cfa 0x3aa45ff875913c6) (w 0x393472c8b7f0496 0x19ec33e836906da 0x285472a42758e6a 0x298c4c7473597fe)) (q (w 0x26847594a639d42 0x3ab46af863f158e 0x9d4096837314c6 0x395e750898e94c7) (w 0x39f646e835f1319 0x196a740cd6111d1 0x33ec7178ea71ac2 0xd946cb8e7d16ae))) (q (q (w 0x196e096827514c6 0x20b43578537194d 0x206c730833f13c6 0x18045de8105030e) (w 0x64008816b018a 0xebc339866f02fe 0x32bc2b483dd07c2 0x2b5405889a504a2)) (q (w 0x172c52a86b50d6e 0x1f6c31f884b00aa 0x395c6cc8e7d0cb6 0x19f453183651b2e) (w 0x9d4271812d0cee 0x268441488d6820b 0x173c13b84488cb7 0x263c4e68419096a))))) (q (q (q (q (w 0x284c4168c1f1caa 0x2ffc4e1875913c6 0x273c4d8895f1c02 0x41413a867b0cfa) (w 0x9dc0078a6a9037 0x173c27981b7024e 0x26320dbc419151a 0x19ec33e89af1c86)) (q (w 0x85c6848d669053 0xbdc184877f00ba 0x2bac419870f067e 0x74471d8511069e) (w 0x26a44c1860f1caa 0x26444b2885f1246 0x20a436086770cfa 0xd3e590898680bb))) (q (q (w 0x4b41158e0100b9 0x245a02ec34f1052 0x1744d0c9531a0a 0x176414867b069e) (w 0x12643bf8add0b25 0x1b042ef8cd11066 0x26b44c1860f1caa 0x307c4c54a638cee)) (q (w 0x278c509882d1caa 0x19f45318bff0eb2 0x2532414c8290cf6 0x18bc41489531c86) (w 0x2aa42b183950d6a 0x96433d867d00ba 0x4141b481b71036 0x291202ec12d04ea)))) (q (q (q (w 0x380436189830a22 0x19cc24c834f1342 0x1adc18a8551072a 0x212c52a85cd0d6a) (w 0x6dc02e863f023e 0x4b433d83691036 0x273202ec10504ea 0x273c4d8895f0e6a)) (q (w 0xdb402e42758cfa 0x12d425f405d820a 0x2ffc4e18757020b 0x257c72b82751c02) (w 0x273c4e488df1362 0x270213ac05d0cfa 0x126474386670d8a 0xfdc4e5844b088e))) (q (q (w 0x1c9c5b785b300ae 0x1d5c2dd86dd13de 0x3dc18283431756 0x271c4d789cb0442) (w 0x19f446e8e631d1a 0x16ee02e8e350cf2 0x173673b8e951cf1 0x2c22ddc5bb00ba)) (q (w 0x1ad40da82eb18c6 0x158c02a881b89ee 0x196c2dd8aa9172e 0x16ee563827500ba) (w 0x13ca2e6c5cd1cc5 0x196c2b185bb083a 0x9d402e8ac70b9a 0x17408f8e628b77)))))) (q (q (q (q (q (w 0x36247008e748b9b 0x4b420f8c031d22 0x196e2dd85cd00ba 0x380436181d10335) (w 0x20a632180b08337 0x2e4c35c86b70ada 0x14402a84f89343 0x2ffc25f875694c7)) (q (w 0x66c4d488d7137a 0x173402e86770cfa 0x3dc3da8cb6958f 0x254c4ac8e83097e) (w 0x268425c8ac7118e 0xdcc1a48d5f14c6 0x173402e812d0cf6 0x196e32d85bb04ea))) (q (q (w 0xd3a563c05d1d11 0x254a0cdc6770336 0x17340cd88c71b9a 0x2b1c5cb865b0b76) (w 0x17413a865b083a 0x1741b48e648337 0xda449742758336 0x66c02e89c90d1e)) (q (w 0x1741b48e8c8b77 0x1cd474545cd8336 0x4b433e822b06d2 0x1afc53d465b80ba) (w 0x3dc30787358a6e 0x196c4a9895712b6 0x17340cd867b0cee 0x2aa42b1881a8cb7)))) (q (q (q (w 0x298c02e865b172e 0x1aba32dc2750b76 0x14a40d5864d1b96 0x2aa42b1858d0b26) (w 0x20b474c84b514aa 0x39747008bff13c6 0x173432d83691d16 0x19f413a8a630b76)) (q (w 0x9d60cd805d0cee 0xd3c70083691d15 0xda472e434f80ba 0x9d40cd805d069e) (w 0x390c748419b8b9a 0x16ec0cd8b971cfe 0x9d420e867b0cfa 0xd94497419b80ba))) (q (q (w 0x66c02e89c90d1e 0x1741b28e8c84eb 0xd94745434f8336 0x3dc2868d028b77) (w 0x17433d867d0b76 0x3a622ddc34f0336 0x66c02e85bb06ca 0x3dc7168e788b77)) (q (w 0x107c7488e771c46 0xd3e1a7819b00ba 0x1ad425b8ce518c5 0x2aa42b18a9b09e6) (w 0x1742dd834f14c6 0x23621a7c19b04ea 0x2e5c2dd45cd9ce6 0x1741a7841d158e))))) (q (q (q (q (w 0x1760cd836d04ea 0x19b20cdc1090289 0x28fc19f42758c7e 0x16ee31f8a54869f) (w 0x193619484b915c5 0x1f2a32dc4190fb5 0x206e00d801d0026 0x6c009801d101d)) (q (w 0x6c00e87d294f7 0xeec1b04ac78026 0x2bae0b28a7a95bb 0x1742590c9f10b69) (w 0x2ad40584b578c8a 0x300e30e86da956b 0x329e02e836b1139 0x8841fe85e31571))) (q (q (w 0x19e433e89af131a 0x19e42f18c1c995f 0xf545b6826899a3 0x33961fe8b2e96db) (w 0x19dc35685371361 0x273c69986c3142a 0x340e46f89c3125e 0x12d4546814d0891)) (q (w 0x27bc668898f0832 0x34cc74a8757139a 0x24bc4e789b10442 0x2e044af8d0311be) (w 0x2dfe02e889d16fe 0x19ec1fe850b09b1 0x2e062ef8b2e8cf7 0x17444e837116fd)))) (q (q (q (w 0x3a5444c4b7f994e 0x329e02e887d1136 0x1aaa2f2c3050bc9 0x3a544c64cd199be) (w 0x1dc0584cdf919a 0x357e0e18dbe9a07 0x2dfc757836b194d 0x37361b588869b7f)) (q (w 0x2ae26dfc05d1b7e 0xff455cc6790cfa 0x224c34688969c5b 0x224429b8bda9c77) (w 0x2f2c361833f13c6 0x19dc33e88951136 0x1746e6836b00ba 0x390e294859497b7))) (q (q (w 0x234c41a8ce51ca9 0x36fc1b58e3a99cb 0x329c4434dbf80ba 0x158c02e87bb06d6) (w 0x2e5c082841c8f77 0x2f2c653833f0eae 0x17433e887d112e 0x48427b41058f76)) (q (w 0x221a3ddc5630243 0x2f6c6df87bb020a 0x19ea082cb7f00ba 0x19dc361853716be) (w 0x4161b481048cf7 0x1eee33680cf0cdd 0x289619181e51449 0x2d7e461869111a9)))))))) (q (q (q (q (q (q (q (w 0x9d25edc2111aed 0x324067844b1bba 0x94442680b10022 0x3a547388cfd1096) (w 0x14c5af8e651c9a 0x3a547264ca79cb2 0x329c20d87db1ce2 0x329e5af8e651cb2)) (q (w 0x393474a86f71ce1 0x329c5af8e651cb2 0x440a68a6a96bf 0x329e20c85c909f2) (w 0x35de35685371359 0x4145af8ca706e5 0x1b0c6dc4ca796fe 0x2b5c27b4db98cee))) (q (q (w 0x36e474c8563096a 0x3a3474a8e691d16 0x88419f89e3105a 0x19f46538e5d0b9a) (w 0x2dfc082837316be 0xfd600983f495af 0x53a40bc8171bcd 0x1a4a0a7c1cb148e)) (q (w 0xf540ca834d05aa 0x1d5c3938c4118ce 0x19f419f89e30ef2 0xd343608cae869b) (w 0x11c03286dd04d6 0x19f419f8c430eae 0xc145bf8b5f09c6 0x41466f86551c5e)))) (q (q (q (w 0xd362dc822115ae 0x237446685df19c9 0x2b5c33c8655069a 0x1a4e33b8d76869b) (w 0xf543498395151d 0xf12523c779105a 0x212c67e82510326 0x20ac31f85cb0d6e)) (q (w 0x278c19f8e611cb6 0x53e33e814f148e 0x1aac34986011785 0x1d6c50c41938cee) (w 0x53c17781931066 0x53e5af867d1986 0x2d7c0a786c31985 0x2ae41fe89ac829f))) (q (q (w 0x64e4c58e2f1cb6 0xff42f182211571 0x18fc52a89a9130e 0x53e5af814f0326) (w 0x2954469867b11ad 0x237446d88cd0c7e 0x4145af834d029e 0x254a0a7cad716fe)) (q (w 0x25342f182211c5a 0x53e56b814f118e 0x3a2a0c9ce9d1239 0x39ec1108ab907fa) (w 0x2b5c0a785cd0326 0xdc444d414f820a 0x220c34888928327 0x173602e8371069b))))) (q (q (q (q (w 0x19f62e68371036d 0x1a4e1ce82f707a9 0x2e0250cc01b0ff9 0x18fc44c8e550c1e) (w 0xff444a85630d6a 0x223444d88910cf6 0x19f42e6805d0cf2 0x53c0828b7f06e2)) (q (w 0x11560a7805d08aa 0x1736441868f112d 0x1740a7845506e2 0x15a435a4105820a) (w 0x11561b7889c829f 0xd3602e83650699 0x22341fe85e31571 0xd941a68d971122))) (q (q (w 0x1741b68bcb10fa 0xd942e6434d86de 0x4141b7805d069a 0x7c40ef80b080bb) (w 0x77e5ad86aa820b 0x22630c8089054d 0x2eca0f8c56d0161 0x7940a9434d8972)) (q (w 0x28622e6c10100de 0x1ae233cc013003a 0x2afc03441f183e2 0x6b40c140698872) (w 0xbe461641ad8366 0x8841fe8d588cf7 0x27ac5e38b0a8cfb 0x14aa50cc3fd14da)))) (q (q (q (w 0x286460785990b36 0x29b44f582210b66 0x3e419f452b87fa 0x1345c4886281f3) (w 0x122c5954a198092 0x2ae610880f8948f 0x2b5e0de81c90da5 0x1f7a06cc15b01b1)) (q (w 0x3274144415b845a 0x14e407d8ba89657 0x2d7e17c83da96b7 0xd841c082e104a5) (w 0x2e0617c83d496ff 0x82e1b0820b0701 0x540b18bb90161 0x2ee60278d029753))) (q (q (w 0x13b6024804d09d9 0x752105c20b16fd 0x7640c14b7f816e 0x2f1e1708e1a83b3) (w 0x29ce4ee89eb14e5 0x3ec6fd868316c1 0x41e1fe810696c3 0x34645664c2d920e)) (q (w 0x40407f880e9883 0x319e18186d29887 0x32762cb85d71991 0x3a2653c53d1a15) (w 0x762074cab9066a 0x12e422441d982be 0x1a0c33f89f29573 0x31061988c4093e7)))))) (q (q (q (q (q (w 0x3252657ca051511 0x89c1a34c9598b6 0x310634c8c409993 0x16ca627cc4f1659) (w 0x45458f4cdf880a 0x38fa672c35306aa 0xcb2681c7b50cfe 0x12526acc0490096)) (q (w 0x3ec4f644958386 0x365e11f8b329aef 0x2fd266fc22319bd 0x13145bd4bf5847e) (w 0x58c707801a9b73 0x14ae285852a9b7f 0x5a20aec15d02e1 0x142c39141698362))) (q (q (w 0x1c8e0768c048363 0x301626084c50231 0x177c1fe8e110869 0xe040b483869bcf) (w 0x37ee14a801282d3 0x32b2707c30f1875 0x3f467c4cad81da 0x36e60768db899f3)) (q (w 0x101467c8a3309c1 0x2a6467c4e1181fa 0x91254cc0fd080a 0x13d44d34e1b83fa) (w 0x38b603d87f289eb 0x3e20bbc1770711 0x3e659686d319b6 0x1a4c05e8cdb837a)))) (q (q (q (w 0x105271dc3d507ae 0x3a46334e3f8f16 0x319e3bf875b07b6 0x208c05e82cb13e9) (w 0x2c7a05ec3d507ae 0x38fc5c449f580ca 0x393653e8b4a9c7f 0x32b60768d011959)) (q (w 0x2f2680c2f31921 0x2f6017882501a6 0x34e511861d1c09 0x96a176c2ed1ae5) (w 0x1b0c684855717b6 0x34061818d0097b7 0x1a5c30d8d731c06 0x21dc6d186ad0d62))) (q (q (w 0x342429b89a312fa 0x270c497895f0d86 0x3b45ed8e029c0b 0x20cc3ad8b4b13da) (w 0x268c4be88771c0a 0xdac497895f139e 0x39225edc9b11386 0x3f407686950d2e)) (q (w 0x342c5a586ad0d62 0x2f6c3bb89dd140a 0x24bc4d1897d10ee 0x14dc4af86c306d6) (w 0x244c4e789b11386 0xbb668482ec97b7 0x3816234846f0b6d 0xfac4b287a11111))))) (q (q (q (q (w 0xcd46dc43ef87de 0x35e64ee8d789b73 0x2ba24edc9db0615 0x5626d3cbff1b4e) (w 0x31ca0acc4c3098a 0x277468583410a5e 0x16e02d814698e7 0x1eaa1acc97706b1)) (q (w 0x19413946eb8dd6 0x392617286528f57 0x39561f883eb0b69 0xf6272cc0231a99) (w 0x2c8e18484a11646 0x39765c4870b0285 0x1c1a02dc0f500b5 0x73459647078092))) (q (q (w 0x165c2eb8c249cc7 0x35be2ea8d6e984b 0x2c3a734c52f0d59 0x2972739c4c10a02) (w 0x295c6d04e75883e 0xff4355882d150e 0x35546394e778c1e 0x1c440a04c73940a)) (q (w 0x2af41ff8c728e23 0x143c6b1853f01ee 0x15242a58dbe9cf3 0x1840338b269cfb) (w 0x2db66118b6c964f 0x1992611c0311115 0x17843164e7f8946 0x58c73e81868c5b)))) (q (q (q (w 0x2540b187f29d0f 0x61e03d818d030e 0x4f409c8c65164d 0x275c0c4413d808e) (w 0xfac1f885ae964f 0x9c409e866898cb 0x20bc39c8a870e4e 0x4c209ec833105a)) (q (w 0x2dda744c75b18ae 0x278c3bc882d191a 0x21bc46d8e5b15d2 0x2dde48789751336) (w 0x3a2e6d58a5f15d1 0x28c263fc1bf18fd 0x1c460e280f10e22 0x110a1bec37d0305))) (q (q (w 0x286a518c7670212 0x323463d8b2d17ee 0x286e3bf86e10e72 0xbbc0dd8ae314b1) (w 0x3a3625a83d507ae 0x342748c54915c5 0x1de45b64e9580de 0x278c1e58b010dba)) (q (w 0x2ba458487590eae 0x2c26033850f01ee 0x9225b6c75b15d1 0x334c57742498aa2) (w 0x3a662cb82f9043a 0x38c74ec5011619 0xc2417b8cda9d43 0x1dfc3ad83d507ae))))))) (q (q (q (q (q (q (w 0x3a8e1978bfe99b7 0x327a731c1bf1cc5 0x36842d780e701ea 0x3a9628783fd0bbe) (w 0x378a268c4d113d9 0x22026f1c27b00ea 0x28cc5864ea786e2 0x2dfa519c50113da)) (q (w 0x1b40a24b0d808e 0xc241ec4b7f81ea 0x7241ed43d9839a 0xd02758c3091d57) (w 0x2692759c0ed066a 0x17441149a585c2 0x209602e88249047 0x36fa711c36d1c45))) (q (q (w 0x1a345994dbf871e 0x2ae603c8ab89667 0x39ca523c04d148d 0xe3c73e4e738d1a) (w 0x347e02e8d1e9cfb 0x303275ac6c11b55 0x1a346b74c0d80ba 0x4962ee81249adf)) (q (w 0x2da2706c05d1c19 0x1b145fc4b698442 0x2cee3488b3a97f3 0x365a2f2c6c50bc9) (w 0x175c5fa4d978d22 0x32b619a8cac97eb 0x252a743c38f1d0d 0x1a44691494b80ba)))) (q (q (q (w 0x387e03d8e1e9a47 0x2ea21bfc5d506fd 0xfc464f4ba9871e 0x396605a8e58993f) (w 0x2dca0c3c38f030d 0x17645374b7380ba 0x96e02e825a8bb3 0x3862537c6c51645)) (q (w 0x178c2954b238d22 0x236052808c8a57 0x2d6a672c69119c9 0x1a3c5fa4b5b89fe) (w 0xdfe346837e97eb 0x1f9270cc0471cb1 0x17462047e58442 0x29be0e98a6e9883))) (q (q (w 0xd62046c4570119 0x130c28f435985e2 0x48e09180e08a3f 0x2d1a72cc4b70891) (w 0x12c2e04eb99236 0x385c57c4ebb809a 0x297c0744e178b2e 0x34cc48d8bba94bf)) (q (w 0x27d602f89f49d7b 0x2cae17c83031655 0x9a23d5c3030f55 0xc0c7554ebf816e) (w 0xfec30d8d5c9d83 0x222c68c43fb8bc6 0x23426aec05d1ad6 0x2fda468c4af0c4a))))) (q (q (q (q (w 0xbe45924d6b8472 0x31a438584ec964b 0x31a61b488d689db 0x19d2761cc550ea1) (w 0x16742de4ec58c4a 0x1b5c3d284a69d8f 0x23c1be8a769d93 0x2c9e04b8b2686fb)) (q (w 0x3b2e29784c317a5 0x3146370873918a1 0x3b36310860d0f45 0x28ec2934ecf8a5a) (w 0x2ca41a344fd89fa 0x2b32768c0ef1653 0x178c61a8ed38442 0x35844854c358442))) (q (q (w 0x37d462b4ed59352 0xe3c4704df58982 0x28143894ed79142 0x3b6e18088da9db3) (w 0x23bc03d8dbf0f95 0x3b7e11083469dbb 0x1b4c419875b1b4d 0x6fc0e682f106b2)) (q (w 0xe226d3c3d707aa 0x3c468d42b7856e 0x3b8634385b49a37 0x2b3a26bc21d09ad) (w 0xd4c1aa82430482 0x5400687fc9dc7 0x3b9e07d83469dcb 0x1bf2649c52f1925)))) (q (q (q (w 0x85419f46fd99ce 0xd1a673c6cf1116 0x339c774c0fd044a 0xe040be83889dd7) (w 0x5f62a4801d0532 0x283a14cc07b0f95 0x16ba68cc3311a32 0x324c64f85b31b0a)) (q (w 0x3bb625d885c9b0b 0x16ca777c07901a1 0x308c5744ef1993e 0x3bce47e8a4c9847) (w 0x1dc2734c6971cd1 0x2b4a08dc11b0daa 0x11ac36846d58a7e 0x1ac45c68c870d2a))) (q (q (w 0x281473489eb0d5a 0x3bd6554896895a7 0x21dc4338aa910c5 0x3be62ae84629def) (w 0x2bfe6378aff1919 0x147a637c5511029 0x1ac228fc6970a5e 0x368c526853f0c36)) (q (w 0x1f646c54c8d9cd2 0x2aa44754a85950a 0x1a0451b4d8b91da 0x46c5b547118e22) (w 0x2bfc03083a701ce 0x1884358411b8132 0x2dae55489248c43 0x3bd64b68ef512f9)))))) (q (q (q (q (q (w 0x1994330842d0945 0x39fa216c09b05b2 0x22a73fc09b05b2 0x3bee15282a30056) (w 0x109c2ad812f09cd 0x10b473f8cb114d2 0x1bb437787890f4e 0x198401584670116)) (q (w 0x1c9c15282a30cca 0x20bc1198749150e 0x185c4138833105a 0xb4c16c85030982) (w 0x19842138e7e8057 0x8cc40484e50cca 0x3bec2ad87410e86 0x1b4437987a50fa2))) (q (q (w 0xb4c16c87a30f36 0x109e29f8620854b 0x119e4b488631499 0x3bba273c52514a1) (w 0x3b2c5264621862a 0x8cc739474395fe 0x1e9e390843a8f13 0x29465268d571915)) (q (w 0x20a273fcd550daa 0x20a635c86b70ace 0x3bbe2458d491329 0x4f431882470a09) (w 0x1ce43028cd11672 0x4e450d413d9066 0x20cc09e874301ea 0x130459e83970736)))) (q (q (q (w 0x31fc39583cb0a06 0x152c501413d8732 0x3a8c484424793ae 0x1d6c4138233102a) (w 0x2cc41445059066 0x14144248ae70e57 0x209c1198a191dde 0x18fc73286b90aa2)) (q (w 0x1d0e1ca8aa90d6e 0x159c414831512e5 0x44c68a4a1b8d72 0x1f4c07b84c1167b) (w 0x540068017108a 0x205469389ec99a3 0x21143e98efd81ee 0x3bfe00a800d002e))) (q (q (w 0x1aac3008a1b1092 0x2aa435c85510e86 0x8cc40a4743872a 0x26dc4f685510ea2) (w 0x24ac55480f71bd6 0x2352780c395121e 0xdca6d4c9091b52 0x3c041e4812d0e86)) (q (w 0x3dc2608d148e87 0x6540cf88f716d6 0x18fc7328743073e 0x2aa435c86b70aa2) (w 0x20a23a1c3951e02 0x107c1b98f039572 0x26142a8863f1dfe 0x2aa46f58f010d6e))))) (q (q (q (q (w 0x1d0c287850316d6 0x1d0e1e4812d072a 0x29646b7cd6f1239 0x18fc451892903da) (w 0x2f4c35b8ddf0a52 0x3dc41484c10a06 0x23dc495884916d6 0xe543a182d5073a)) (q (w 0x7b45068b668e87 0x22cc07b832f090a 0x2cb2242c90907ea 0x23f44868ac30dfa) (w 0x3dc07380f51206 0x20542768d150f7a 0x150c24284c10226 0x1804357852f0a7e))) (q (q (w 0x3994668831512e6 0x121625d80b30a0a 0x1c944868bf51181 0x205468a87c101ee) (w 0x36246d484c10226 0xe7c6688829090a 0x159c2a88dbb025a 0x107c31d862f0d72)) (q (w 0x2aa435b863f1cca 0x2cc72f4485872a 0x3dc41484c11a2a 0x247c423884916d6) (w 0x15441e7848511ee 0x1adc31f8e650d72 0x12161ca87431552 0x238c11382df15d1)))) (q (q (q (w 0x19d216fc6010c4a 0x36246b744ed862a 0x3dc25782df09da 0x21245b587fb1252) (w 0xb54169839d11ee 0x159c6dd83cd025a 0x18fc20f863b0d72 0xb7e1ca8aa90d6e)) (q (w 0x3bfc37ecf031b11 0x143c2818b6b130a 0x18fc20f82df090a 0x4b435c86b70aa2) (w 0xb7e1ca87431552 0x140c242c1130c9d 0x3c023a1c0f71d46 0x265423342df85be))) (q (q (w 0x2bd44818ef288cf 0x1f143ad87671d46 0x358a506c467102a 0x14fc48283f50a06) (w 0x1cac5064ac388be 0x2aa41ce839f1dfe 0x1cae1ca86b90aa2 0x1e8448e83f70881)) (q (w 0x1d641198a131ce6 0x2ffc28184af0ea2 0x23dc5b587fb1252 0x18ec35c85511b76) (w 0x2aa435b863f083e 0x3dc2818b3c941b 0x2b0c48283f5079e 0x18ec506872b08be))))))))) (q (q (q (q (q (q (q (q (w 0x1ae435b8dbb0aa2 0x1a5434b8f01072a 0xb7c34186770d02 0x3a8c0e68a9485bf) (w 0x24244ca84671b36 0x119e3608ef71dea 0x366c395ce6307b5 0x240c42188fd0f3a)) (q (w 0x1f143bf875b1d46 0x39a43558467102a 0x15442828d550daa 0x1b042ba8aa90d72) (w 0x3b2c29f8a5088cf 0x1b046aa80f71ac6 0xe741cf8466952b 0x31cc3bb4467872a))) (q (q (w 0xc24561cb4907b6 0x358c29f80f7039a 0x67c68a4b3d8d82 0x3dc5614bd3832a) (w 0x2b0e3608d630a7e 0x17dc3ad868717fd 0x355430288271066 0x2ffc6118a688bef)) (q (w 0x20cc416875b150e 0x2c74389860581ee 0x2f4c57382d30bee 0x358c765853f167a) (w 0x154431784c10a06 0x2aa435c86b7124a 0x2464423805d01ee 0xe5423388f7123e)))) (q (q (q (w 0x1caa233c2df0d82 0x1b546ab877f0f3a 0x154456085050f8a 0x242435c85030226) (w 0x240c42188fd1552 0x2cf464245f78d82 0xfbc07b86970d2a 0x2aa4777472b825a)) (q (w 0x1cae33b872b091a 0x1a5c34a86c114a1 0x2944554899494a3 0x1b5439585031dea) (w 0x284c3bc882d15ea 0x278c4fc82331602 0x17dc75187510eb2 0x15d41ca839d073e))) (q (q (w 0x1a5433b86830d82 0x1e9421645f78d2e 0x1a94395879b1aae 0x29a440386d517a6) (w 0x284c393882d0a06 0x24942a882331602 0x1d443ac875713c6 0x3dc5ff8aa90d72)) (q (w 0x23dc48f8919108e 0x1b042ba83950bee 0x1a5434086770d06 0xb7e16f84670d2e) (w 0x14dc216ca491485 0x3232233c90b03a2 0x26cc2b680b10166 0x1ae435b8b950c86))))) (q (q (q (q (w 0x278c4fc8233105a 0x21a44b688670ea2 0x38041978ea3132e 0x119a2fbc12d0456) (w 0xe7c2fb890b0a1a 0x119e16f8395073a 0x17de47b8e01124d 0x17142df842b0825)) (q (w 0x167c67a897e8857 0xd2c085842b0d0a 0x3dc02e8b670282 0x2c043a889fd065e) (w 0x1b643c78ea30eb2 0x112a215c867132e 0xdcc27680791bba 0x10ac28789870812))) (q (q (w 0x29ec05884b30166 0x2e544d985690ada 0x26f43a889f90466 0x190c31f832f1d46) (w 0x242c434862f0c76 0x1b0c1e786b90d6e 0x4b41ca822b08ce 0x17dc1cf839d0792)) (q (w 0x292c521440985be 0x242c0e8850d0a6e 0x10ae20486c105be 0x39a46ab8c8b191d) (w 0x1de44168d550daa 0x265c4b6886713c6 0x1b042158e011d46 0x17dc1cf839d0812)))) (q (q (q (w 0x11ac5e2440985be 0x2e342b686b10162 0x1efc3ec8909140a 0x74428685371b1a) (w 0x240c42188fd1216 0x323a215c551108a 0x2c422f84678166 0x26cc2b4856d14f6)) (q (w 0x1d444fc8233172a 0x10ac7008ea310d2 0x1ae435b863b0c86 0x167e36a8a508857) (w 0x1f843ec877f140a 0x143429b8bfb0b12 0x210c47e890b03a2 0x1a9634b86951206))) (q (q (w 0x278c3bc882d0b3d 0x3a8c4cb896d10ce 0x10ac11586a51c02 0x1a5c34a8683025a) (w 0x2c420184668857 0x370c509856d09be 0x3dc7518b7b0eb2 0x242c434822b0c86)) (q (w 0x1b0435186b90d6e 0x1a5434b842b0d86 0xe5420486830d02 0x17dc1cf839d025a) (w 0x130450642df85be 0x2932204c92b16d6 0x10246aa8d571906 0x247c5448e690a7e)))))) (q (q (q (q (q (w 0x3dc2fb88471232 0x315c4f1882d0662 0x1b04204442b91ee 0x23dc2fb83310856) (w 0xb7c1cc839b072e 0x7b44b342df872a 0x13046ef84099142 0x12ec55489090a06)) (q (w 0x18ec48288451052 0x1022215c6b71b76 0x1dd2204c5030e22 0x36241ed89010f12) (w 0x67c5738369059a 0x4b421586990812 0x154442189030692 0x20a425d80b30d72))) (q (q (w 0x36ec31d8905108a 0x1adc31f890d083e 0xe54554890905be 0xfdc2ee8c888813) (w 0x12ec50d84871182 0x241445080910a96 0x21144148dbb0c76 0x243455489090822)) (q (w 0x2c62215c6b70c7e 0x29b4390842b0c02 0x240473987bd0f82 0x22842a5842b94b2) (w 0x243420481bb038a 0x36ec31d863f120a 0x140c35c85510d6e 0x10261ca8aa91212)))) (q (q (q (w 0x1dda233c3691c95 0x243c23383db1db2 0x1bd22cfc40905be 0xb4c02d89e70426) (w 0x8d41b483a71182 0x4343688add0ede 0x2b0436a8109033e 0x1de41198a050e1e)) (q (w 0x119c1ed87750eee 0x1a5434b86990262 0x167c34186770cfe 0x23f442189030692) (w 0x140c16f86b90aa2 0x243c1ca8aa91212 0x185409e405b8812 0xda446085e10cc2))) (q (q (w 0x15d416f882f0e4e 0xf2c47e88431206 0x355436a8a4c827b 0xd24573813d1cd2) (w 0x23f4421890305be 0x259a09ec1cd037e 0x3b5c5e789050962 0x2c44508dbb11c2)) (q (w 0x84e42286b90ace 0x4c4109802b154d 0x15d409e82c70732 0x1adc3178aa91212) (w 0x6ec204890f072a 0xf2c0e681bf038a 0x1b54152413d80b6 0xb1c109802b0c2e))))) (q (q (q (q (w 0x1a5c34c813115ce 0xf2c09e86770d2a 0x6ec0e281bf039a 0x140c204890f00b6) (w 0xe5455489090982 0x240c2ba82df0692 0x279a02dc8fd1086 0x7b4215413d9cd2)) (q (w 0x2114414816d0a96 0x84e55489090a06 0x2404204cab91b11 0x3c42a18d2f0822) (w 0x241434682131142 0x18ec281890d083e 0x20a448485510c7e 0x4b455486b90d6e))) (q (q (w 0x243c109cdbb108a 0xe5402d842b8d82 0x167e6c48da880b7 0x1adc31f841f025a) (w 0x5aa30ac3691552 0x4a4129818515ba 0xfcc0078011007e 0x39cc58488d8807f)) (q (w 0x398457487510466 0x275c048803f11a2 0x159c2a88dbb1052 0xda46c486430d72) (w 0x1adc31f841f025a 0x140c6b185291552 0x2f541ca82df00b6 0x28fa0b5c39505be)))) (q (q (q (w 0x3b7c51782210c02 0x275c048803f090e 0x5ac46688591052 0x159c6dd80f7095e) (w 0xda46c486430d72 0x1adc31f841f025a 0x140c6b185291552 0xfe1ca82df00b6)) (q (w 0x39cc56e8e890f89 0x4a43e582530926 0x4b4009801b003a 0x227c33e88ac8123) (w 0xda46c48091007e 0x13042818d630a86 0x18fc31d841f0c2a 0x1adc2a885670c86))) (q (q (w 0x4b46dd8aa90d72 0x16c07b82df072a 0x3a746958e72807f 0x6ec5ea8ae48123) (w 0x396c16382cd1526 0x236c64d898b16ee 0x14a4297853f06d2 0x13042818bd31ac6)) (q (w 0x2aa435c89b70aa2 0x17416f8395007e 0xae201fc05b01ee 0x20b473f4129832a) (w 0x616734816b8ef2 0x23520cacd0b0eed 0xb7c15cc3691932 0x2aa44ca886300b6))))))) (q (q (q (q (q (q (w 0xfc2ba83951dea 0x5ac4f18c5687e7 0x1ef4739416b95ce 0x68c5e9467d9cf2) (w 0xac6aa82a48d4b 0x2cf40b5402b8c2e 0x30da0b5cd630a5e 0x140c2718a190e16)) (q (w 0xc40058770854b 0x29a4005c333074e 0x3acc5748bff18ae 0x1f143de875b13d6) (w 0x1a94271816b1dde 0x3dc15284c10a06 0x34b41f7403180ba 0x2db237ac05d07da))) (q (q (w 0x199c53b88111cc2 0x81c24c80cf09ce 0x94c71a85950032 0x23fc06f8add06d2) (w 0x195409685710bfa 0x12c42ca40cf8c5e 0x1954717827081bf 0x81c06f8804840f)) (q (w 0x1ef43988ac1026a 0x6ec6b185291cf2 0x17407b82a51586 0x4b426085030dea) (w 0x3264466420786d2 0x17407b82a5040e 0x4b426085030dea 0x33c5e08ae506d2)))) (q (q (q (w 0x4c40dd8bd50162 0xb5416683991586 0x1bd4018809f058e 0x1adc2a88567054a) (w 0x358c2948dbb0d72 0xfcc27184c10a06 0xd241ca812d007e 0x16c07b805d05be)) (q (w 0xfe2468eee8063 0x27e5548615136d 0x2f54067ccfd0161 0x4c45738add0166) (w 0x327a103c349072a 0x2dec67a852f0a7e 0x81c34c83311a32 0x42435282a50ace))) (q (q (w 0x140c2608d15021a 0x154402e80f7079e 0xc4360809f0d72 0xfce1ca82df00b6) (w 0x2ffc62b800b09b9 0x1ef43ad89eb15d2 0xd241f98eef0f8a 0x1bd435282a51552)) (q (w 0x130468a810d025a 0x17407b83cf0a06 0x1b0404f86b90aa2 0xe5416f805b0062) (w 0x152c4eb80de8017 0x23fc00c801d09ce 0x2c41b48bc704a6 0x39644c540df8ace))))) (q (q (q (q (w 0x2ca21f9c05700ce 0x171c46d83f31cb6 0x2b9467d43f38c7e 0x139c0be88db13ae) (w 0x23fc00c84590c76 0xfcc5e3825301be 0x2b745ea83690162 0x2c16383990262)) (q (w 0x13042818d150212 0x1adc2a88567013e 0x16c07b805d0d72 0xc46dd83cf0d82) (w 0x372a005c2df072a 0x1b0c49c86b105de 0x28143f0877f0a6e 0x2c4858d8d0fb2))) (q (q (w 0x12cc1ca86b90aa2 0x26842b4863b120a 0xb7c1ca86b90d6e 0xf1c7164031908a) (w 0x392c4708ed70c02 0x3a4c704812305de 0x1dfc50288a11d1e 0x1f843ec80e301e2)) (q (w 0x1b0c0e88d8d150a 0x39a466e405b8a6e 0xf6c3bb8a0515a6 0xb7c02d81a308ce) (w 0x143436181d11206 0xc4115890b0a6e 0x4c4096800b1212 0x1ba45bf8b1280b7)))) (q (q (q (w 0x333406081b10e0e 0x2a1c3ee8e8f17f2 0x20b4418877f0dc2 0xe6c65a86ad1066) (w 0x8ac02d86990732 0xb7c1a4812d0062 0x74448488431206 0x242c29b850d0d86)) (q (w 0x298457440318016 0x261a02dc2190586 0xc8c762409f9daa 0x27bc64e40c18966) (w 0x362c10c8ae90eae 0x29ec1b488d70182 0x1ae44d089bd0ad2 0x8ac35b863f0c76))) (q (q (w 0x26cc4348395025a 0x2c16f80311c02 0x265c64c8c6881bf 0xb7c091c86712da) (w 0x6c60058e0102fb 0xc4700817d01bd 0x7346a140318016 0x3dc33d805b037e)) (q (w 0x281436a8c7280b7 0x362a06fc777043e 0x235c53d80c1193a 0x26841b489bd0ad2) (w 0x1adc31f863b0d72 0x26cc434812d0456 0x1b040c2417d9c02 0x82c24b8ed6830b)))))) (q (q (q (q (q (w 0x2b0408483691182 0x1f8434682330efe 0x363468d890d0fae 0x1ae435b85510c7e) (w 0xc428184c1072a 0x23e4005890b0d86 0x183c671421f85be 0x1b0c0e883691c96)) (q (w 0xb7c10f890f0a6e 0x10b210fc00b1216 0x1b0c29b821f0d32 0x2c1ca890b03a2) (w 0xa8210fc0310a06 0x1d5c50987471866 0x3b3457486f30eb2 0x3dc57f821900b6))) (q (q (w 0x16e6b185430a5e 0xe3c05289930add 0xb4c02d88ed076e 0x150c57388b5059a) (w 0x265c1a48d6315fe 0x1a94433896d10d2 0x235c35c805d01ee 0x1304281893f06d2)) (q (w 0xe5416f803109c6 0x16e005821f1c02 0x23fc0d985250add 0x34540848add178e) (w 0x18fc1b4805b079e 0x26fc35c86b70aa2 0x140c26084e3072a 0xb7c07b805d0062)))) (q (q (q (w 0x2c10f8e01127e 0x33d202dc21f0362 0x167441d8c8f039a 0x18fc56089bd021a) (w 0x26fc35c86b70aa2 0x14bc29f8a69152a 0x8cc5098779105a 0x1d443ac89e316f6)) (q (w 0xe6462b83311a32 0x219c352805b0d32 0x380407b899712da 0x1304281821f00ba) (w 0x2e00583950062 0x2d9a018c82d0309 0x32340e683db0172 0x351460f405b81ee))) (q (q (w 0x33cc113898f07fa 0x1804312847d11ea 0x22120c2c4af0cea 0x18c058898f0c7a) (w 0x3242031c8790166 0x1b920d8c52f0a7e 0x6c42708e1107fa 0x61432e85e700c6)) (q (w 0x13dc2af8565062a 0x3dc43c89a311be 0x9641b9406380ae 0x2d9c0a0810900c6) (w 0xc44e6805b079e 0x284c4f78779105a 0x1d643ab89e31602 0xe741cf832f1d46))))) (q (q (q (q (w 0x268c43b812d125e 0x270c07b83c912fa 0x18e00589131c02 0x10643ab84bf1391) (w 0x395c76f84b51b12 0x3dc096836911be 0xda464c88de8363 0x18c10fc1b1139a)) (q (w 0x270c4be89a310ee 0x18e00589131c02 0x18940848ad90cb9 0x19cc47a813f0bf2) (w 0xbbc17f80b90cea 0x21dc64681cd07b6 0xe02129c97d1346 0x31c13f8a9102ee))) (q (q (w 0x23d467982270546 0x1204312847d14b2 0x12d422c8d410c02 0x28ec15b852282ef) (w 0x18ac2af84f70b1a 0x103215bcd410cba 0x15c3728cf30042 0x18d42e2834b16ea)) (q (w 0x2843c688030826 0xb7e197805d0da6 0x9dc0b18ced0f85 0x33cc1c4827900ea) (w 0x20c1fb827f117a 0x89c15385b50546 0x188c33a40838c3a 0xb7c04188f5063a)))) (q (q (q (w 0xf340bb82b70bce 0x27242cb8253079e 0x12d41b981b704b2 0x1de44168031139a) (w 0x27f4580874713de 0x1d443ac875713c6 0x24bc1ce839f1d46 0x25f44d18877025a)) (q (w 0xe541e489bb01ee 0x263c4898e011386 0x27fc2d740838016 0x143c10f808282ef) (w 0x268c43b89bb00c6 0x251c70089c312fa 0x25aa031c00b1226 0x20540a0855b039a))) (q (q (w 0x1d6429782331602 0x3a8c0898b7b0ea2 0x268c43b839d065e 0x130428186a51c02) (w 0x2c489805d01ee 0x275c52c8e568107 0x150c57388bd058e 0x21dc6b18aff0a52)) (q (w 0x140c35288791346 0xda446f805d0982 0x38044e18083125e 0x87e005891301ee) (w 0x284c02b87b30f41 0x88425a87591652 0x87c1e78e571dbe 0x270c07b836911be)))))))) (q (q (q (q (q (q (w 0x140c26089131c02 0x87e0058083125e 0xb3428184c10055 0x197425885908057) (w 0xe3c05289930ae6 0xac47a8bd1076e 0xb3445e8ac313ae 0x14bc29f8543058e)) (q (w 0x2cf46b1816b0a52 0x24bc10f89cd049e 0x130428186a50106 0x268c43b806309c6) (w 0x3dc02e897d10f2 0xf244a38e011386 0xae00583951226 0x20b43bc833100b5))) (q (q (w 0x327a02dcc5713c6 0xf3c67a8141021a 0x34643e4852f00b6 0x26ec2608503100e) (w 0x284c01889cd0362 0x24bc3ac89e31602 0xe6c1cb8c570662 0x270c01586990732)) (q (w 0x25f402e8e0101ee 0x2c43b89a31226 0x1a0434286588017 0x354c372802909ba) (w 0x51c62e855d0b0e 0xa637d87d11892 0xa1c6a9800100d9 0x51c62480290aba)))) (q (q (q (w 0x1bec3e886d30dd2 0x2702014c0a10e7e 0x2702015c9b91552 0x9aa02dc8bb0a96) (w 0x3212031c5e1043a 0x130c26d406d9892 0x5ae00589108107 0x15c210fc80b0cc5)) (q (w 0x99a129c5fd05ca 0xd841b48cfd13ae 0x9e61cb892c84cf 0x249a143c4a10b11) (w 0x170a15bc93f072e 0x12944e384290866 0x1adc31786550c7e 0x38f41828028858f))) (q (q (w 0x161c23182c71396 0x1b643d287d50aba 0xf6c1a580b90dae 0x7447238c4916e2) (w 0x3dc02e83950056 0xe5c005899f10e6 0x27f4197839f073a 0x1f745098b010ea2)) (q (w 0x3a8c4f187790eb2 0xcbc5ca402982d6 0x3a8c3a8823313f2 0xb7e08f8db0858f) (w 0xb1c01589b90052 0x14340b583950016 0x2c1ca82c70056 0x140c015402982d6))))) (q (q (q (q (w 0x46c6fe42c78a1a 0x3dc0948ae70612 0x2c496899f10e6 0xf1e1828dfc8237) (w 0x46c387877907b6 0x744005892d06ea 0x2c1e38c308237 0xccc38143c781ee)) (q (w 0x1c3c7598bff0282 0xf6c3bb877913ba 0x3dc04e82cd1692 0x46c005897910e6) (w 0x47c4e583c7128a 0xa449682c702d6 0x2c01581d11372 0x26e401582df072a))) (q (q (w 0x33da04ec00b072a 0x237476f85970bae 0x4241b08369046a 0x18bc31f8d15138e) (w 0x17435c86b70aa2 0x23741108a928237 0x4241038369059a 0x1ae42a885671a2a)) (q (w 0x1a944cf88731382 0x46c4e583c700ba 0x24b407b809d0982 0xe5400582c70052) (w 0x222c690420782d6 0xc243b687771692 0x21cc57383a717f2 0xb7e0058979133e)))) (q (q (q (w 0xccc4f386030df1 0x31243e486830d0e 0x27744f58eb317fe 0x2d241ed87770efe) (w 0xb6416682d31526 0x272c1e3820705be 0x25e44cf88730236 0x13043528029125a)) (q (w 0xe5400582c700ba 0x81e0b580f7013a 0x17740338c510f89 0xda44c688dd1ce6) (w 0x31e44e3854b14b2 0xb7e163863b0c7e 0x14a4560810904cd 0xcc43a88b7b0466))) (q (q (w 0x174096837518ae 0xb1c43a816b01ee 0x2742608029125a 0x15444e081c51176) (w 0x2c10381d10d72 0x3b7c46e4267872a 0xa471043a786d2 0xf1e005816b01ee)) (q (w 0xfce3ab86dd1ab5 0x99c57382d5078e 0x1a94439899f039a 0x2374163805d0982) (w 0x154416f89cb06d2 0x22ec6dd86b70d72 0xe540dd83cb038a 0x27410381d11382)))))) (q (q (q (q (q (w 0x5ac07b8029125a 0xfcc76f42078016 0xda41b088dd046a 0x15444e58d150212) (w 0xf3c1e686b90236 0x24b404e84c1040e 0x5ac07b805d0052 0xa61ca800b058e)) (q (w 0x273a04ec33116f5 0xd62005c00b0052 0x355a014c4271cd2 0xfd20b5c6d51cd2) (w 0x43c2ae42078c76 0x1f741aa87d11b1a 0x1ddc3be89f915a6 0x1a0c33b86970eea))) (q (q (w 0x74429b8a0907ae 0xb1e2a58c7684cf 0x156a133c00b04cd 0x1b6445287d51d96) (w 0xce40df82cb1cc6 0x2cd419683d707aa 0x209c41989f90efe 0xb7e08985030016)) (q (w 0x28241eb8683169d 0xf621b0c00b03a2 0x2c41982df0efe 0x6fc0b542df86c2) (w 0x317a1e3c3d707aa 0x80c2ad87cd114a 0x67628d819d0bea 0x1aaa1f9c5491405)))) (q (q (q (w 0x229457d43f59416 0x73401489da8853 0x2c1eb83d5037e 0xd8636183608053) (w 0xddc1bc8a190339 0xfc43b589eb0f32 0x2c8c3af8765091a 0x44c19b8355197e)) (q (w 0x1a6428184c109c6 0x2be46788c1a833b 0x12242468a44885b 0x99e286800b04ce) (w 0x672219c6c31d3d 0x14a42c8419d8d22 0x15440978499100e 0x104473984eb0876))) (q (q (w 0x118e0dd84c10d1a 0x2952233cd0d07a5 0x158c2718e13040e 0x243459d8928840f) (w 0x24346c18908892f 0x1dd41198ea31202 0x28b2250c77713ba 0xd8413344a58d2a)) (q (w 0x28140b542678d86 0xf5c1ea87bd037e 0x243c48486c11b06 0x210c47e8901121a) (w 0xd86250800b1206 0x26dc01886c10d25 0x43c4f1899512d2 0x347c7518b3b0092))))) (q (q (w 0xd8600584a106c2 0x156c6ab86050f9d 0x3164297853f07aa 0x19f46b187770e1a) (w 0x3dc28786c11cf2 0x2474494892b124a 0x23dc48c8847123e 0x2c2ba8b9706c2)) (w 0x361883a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,46733606772761),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1080952980809744496),(20,34714232180086052529835142087851614036142353227782),(21,1148522366906400854),(24,571695147906733516524789480485724849643526),(31,12618536781614682906703),(45,995408225913012252),(46,974901),(49,10920981424785246724134),(52,54503702640835042062978554688285376516),(53,9740205143287027277828),(54,31060032041905323548057436814092083870615958880272),(61,102815948365981),(62,756688309946753156),(63,900812294652502148),(64,8892199941622394495030),(65,12544200351321898524692),(68,90673605782061409068417053),(70,4219248810406530747288944932692101),(72,3800452665383601119252),(78,27808540860944496162414612),(79,1008916274136555545),(80,14942214005766452543494),(87,103366643687583),(88,95668115996806),(94,239480746281926739306990242286626627932257829204959238),(96,132504909881489),(103,1148509724804776070),(105,4722929483404158582829),(108,562193327265861663952377045139369488449555),(110,508963386298875949),(111,3579443849707508091607682350645021497450725382),(112,842259452048605331),(116,119997251088368065889673222),(124,6247175296520074595593909734342662),(129,10470228117),(130,869290396399902854),(131,849262534061875142826972987433),(140,10256777031044749778962),(141,2843673076587243123109532330945853496150401044),(142,122060220342419),(143,16174997628),(144,122060220588185),(145,4543712875055453883654915270025241),(146,3800358072197092548630),(147,819742003801809042),(148,10330573032681254363156),(149,963870386419851410),(152,1523770),(158,4237315833064019497415760846988604950899113988),(167,140203706245335),(172,10404346509172259651611),(173,6383334648561112596564),(174,47193313717680913458562447735689216018),(176,100062873436205),(180,8043627195683057139858),(181,517250467903340023716184819304467255246854),(183,841883854731547916005938503693),(187,1616851646834032708),(189,596749063320563530166000779398),(190,3969879770574948269352266196088303004523339801),(191,132507124736176),(192,7121289991997915218074),(194,484618587837566025332545004859421958250521),(195,66497819940298878983766068),(197,66499000599488434212601996),(201,11342413848),(202,11843386224799486746644),(205,10330856773201741160456),(206,309514027251132128707582812185),(210,126940679326662691903455254),(214,8228094621026117386380),(215,982944340424173133789904551940),(216,628946386039608168756732665881),(219,8523364146486831292568),(224,84628386437721347741392904),(231,106390084321065884673318929),(234,1947304454500553425822304321011718),(235,1947304459941199242945950717706246),(236,56826413320329801267052684),(239,38690238463185096125726756),(248,9408807855977038741638),(253,486445388162023465),(258,124825206662251983023669283),(259,77077913344504265241485469),(260,37782916774040687840886804),(261,69520245237368733740368022),(262,486445388564701225),(264,119988322805682997972582406),(265,631422266118066307430009438233),(269,89464347790447414392070149),(271,126941380519152061321445424),(277,8855446045268389003329),(279,11544101029),(281,3383639),(290,10847144907794660253730),(291,596755109204184317711155863686),(292,123709017546845),(293,140203236122793),(294,11437512780695071825939),(295,1144046259633397885),(296,819750800968704162),(297,131957436235947),(298,1035927981531660455),(299,1035927981531652258),(301,130870942632534542138122281),(307,4612122914324849549337),(310,3252549),(314,1148550411970207952),(316,819723306264944699),(323,871548477452536442068228374545),(329,1058441031329284259),(331,1058452027922145455),(332,69520134489333801914761318),(338,4353823461293957480455),(344,1603340847884607524),(347,8264979114614571147327),(348,2386428843706842362475479507007473056139649030),(353,90673421260580225223573545),(355,8892344075503711551645),(365,126450682634277),(367,285109740804475192763668686283988011092305847152484358),(369,37782510914145868839231508),(374,3568293473951001783873481628482616606197129222),(381,89464347776934416151093256),(390,122105640140007374858846224),(392,58337570675921678262050950),(394,1085464828318040198),(406,1396149973036613654),(422,9408924972109150945425),(423,38690238400132498896338980),(424,13134644792562733621253),(428,4237315833063694961530337038417313806034386950),(431,558486489525461017),(432,42374010713469497377856200072602591257),(446,31739131955413126791725489957255676049),(447,3984960638517342969894),(465,11437512782895235981337),(466,193137991266184144307630505990),(467,1387209298865987604),(475,6899906537417474179206),(476,10920940895137110999048),(483,4237577170420660711684271446716709529893150726),(488,1711436585126092892),(492,96718788444595699803430929),(503,1531307442095808565),(505,72846082666534101612470417),(506,38690238463185093508186144),(509,4722929475159163576361),(512,119988581132171368913592326),(515,11953868503918762827780),(516,8892344063958369632401),(517,1144037465621479582),(518,13691822212),(521,179226167279687),(522,179227241021511),(523,3763523139640452431888),(525,14362935495),(526,15436677319),(527,15436792007),(529,479174399717941774146602776945495844134981),(531,14020102025496744271917),(532,65305221530102373437800687511066001414),(533,5172571579377590633892843574689817),(534,3800344565246635425833),(535,999920078253449373),(537,1080987064529297473),(545,11437445230550092947478),(546,936859236700323909),(554,17047232536),(558,128657491853447),(561,31243389071119652129816180221734464554565227454472),(563,257511175503540295367743766536),(578,93392766584030482925821972),(584,1080978823225868432),(585,900808995714924616),(586,123616244075262640916799494),(587,69519949702099004274753561),(593,12396644407632368042000),(594,124826203092712476155461682),(595,12396716473473078755344),(606,819742003801809029),(607,128457260601557108140711977),(612,14647120165776485146642),(616,11363613230905243918389),(617,21270183535845799598320161641931808774),(619,10920936398135492976681),(627,122606016749714),(630,8892393607400615297158),(634,999907978994434132),(637,1040453574143320214),(638,67103500542410880582074520),(642,14057382806169686827033),(650,12544213862120780636180),(655,15827869416879370706970),(661,8458004990782919618244763107794950),(674,14020102025498623320093),(675,56494705102122083458993476406652141588),(681,2150175607069896720337866078683142),(683,11806492721257092816913),(684,8032096675049588280127517135863814),(685,1576312652513886238),(695,1008928926708973726),(696,1080995317913796782),(697,1144036915530088606),(701,93393098625440303915671572),(705,596749970494228270751131402260),(719,596755108909004884035540533273),(724,2596457946014932521491053295345714),(733,1148550411634614487),(740,1040440377788924066),(742,707149264204210309),(748,316946806270231605254772359241),(754,111225344864155832655814697),(763,67706561076258751088345113),(765,4807396597741761843174516936949900),(770,983039544587026542780024561670),(776,7971868421699069399618304646594596),(784,4888575758291153446160486982844550),(788,16108069036),(790,4612194962573038624809),(793,108203030288100962167349295),(794,1648379043718709294),(795,1648378493627318318),(805,1582206226354241226135316910358532),(806,8892326058905910648977),(807,11400484171913575448596),(808,1387137825308483604),(809,1144045712696983726),(811,207996898847158477818741964804),(813,1148550411634532553),(814,139653681987788),(828,1053962173263577112),(837,15938536383717355175986),(841,11806492730053185953839),(846,8276064954694311554513083642109972),(847,14757953772948514619450),(867,66497856833785376866992273),(868,15089733908562725355524),(869,14499438098204019703812),(870,1825580282690812405835944039596036),(871,14647012050793696116740),(872,14794766178158820032578),(873,14610172612439680614406),(874,14020102025498623385677),(875,14351918195407746891782),(876,15089787958356128956422),(877,11400650846886532186148),(878,3481897),(879,93394242494713510052266004),(880,3547417),(881,13540261456164526620678),(882,193140408490553001469529890820),(884,3252489),(885,2760969),(887,3219725),(889,3350797),(890,45942649529606367502426165),(891,140203907670182),(893,14794640053176776130566),(894,631422266118115887165132177542),(895,32702415028987189600061777988242621852080230498310),(896,14056968488198980911154),(898,3252503),(900,1148524020469555354),(905,1711438235534573681),(906,3219739),(907,122515776477763327340115357399514867712006),(909,3350811),(911,3514653),(912,3481929),(913,12544200349672429494291),(914,3481959),(915,3481969),(921,3449129),(922,2535603291982183773509575847911444),(924,3547433),(925,3219755),(929,3210116305033915269145),(931,3481901),(932,3547437),(933,4237311745022750506392440503135045280143114246),(935,11437445230550361497641),(937,2596457951153457591195980693536793),(938,38690238463172448319062045),(941,3547445),(942,1032480683002407275170045272084),(944,3449143),(947,3547447),(948,3383611),(949,3416379),(953,756693807639068712),(959,3547457),(960,3187015),(962,3219781),(963,132506654728361),(966,3252551),(970,3449161),(971,3514697),(972,3514711),(973,14352044320389790793794),(974,14499618272979467206722),(975,887301495770448009),(976,102761941677051505598177305),(977,15053020595190753755202),(979,128452205653182433972502536),(981,89464347903048400192700433),(982,3187055),(984,131403183644834),(987,316950432973813390959104466969),(989,132507124990097),(993,139648849559684),(995,1053962173263609884),(996,12544182333624451440660),(997,1035916984536039526),(1001,963859390498111574),(1005,140203907670214),(1006,3514721),(1007,89070240825428),(1010,37783101313542318113333289),(1011,14899929111),(1012,1607853794636169308),(1015,108505815185863076356096048),(1017,89070240825396),(1020,864780198695960640),(1021,1053962173263822902),(1022,729666712316706840),(1024,279798025256529416402686427142),(1026,1053962173263708200),(1027,12544200349122673451028),(1030,89070240825468),(1031,1008895386771816544),(1033,316950433490457340159290130482),(1034,12617996332616766644249),(1035,8191340761511590469789),(1036,65893984305373307922112576),(1037,1053968771273293926),(1038,20771398479256600583629474769317969924),(1039,128657491853396),(1040,8043699253277296517204),(1041,1396149973036736550),(1042,1396149973036736534),(1044,9408924968809877602438),(1045,756690502862282780),(1050,1080956277935153192),(1053,37726371519691933227391263385283316031883854266372),(1061,140203907670175),(1062,77077913371518164545159302),(1066,15237560108916996194354),(1070,62870636635070970534658181),(1072,1148521271623344298),(1093,14647012061241271173124),(1106,118780098020886115820675078),(1109,986394433817075869),(1111,15385147566806989709348),(1125,72845197015620544632070284),(1154,128657491853364),(1165,2548021),(1168,38690238350582458037477401),(1177,869290396399935622),(1178,72845344643623477736407197),(1179,132506923622566),(1180,11806479210458210762777),(1182,1085496718316462281),(1185,421996660355358394052522362193109764456468),(1189,279253417023684628),(1192,1053962173263904832),(1201,855787295844049043),(1207,71333523232275341860118673),(1209,1085497267669303441),(1211,1711438235534450733),(1213,1085491220019675281),(1225,986392784616775837),(1230,1080992568060772464),(1232,9408924963311849701510),(1234,100067035119783),(1256,11806492730053186011181),(1257,846844682201284956692020650015),(1258,103366736637259346346434585),(1259,1013405584475791494),(1260,584365431650461100515561529484),(1261,2271823009066154195719340926566406),(1262,3416373),(1263,1085498367180873873),(1264,1711438235534458939),(1265,3449141),(1266,15772393628),(1267,2150158270771006118228631549427716),(1268,13134568226420125245481),(1269,3416405),(1270,169328482099220),(1271,3481957),(1272,2924853),(1273,554002134774226980),(1274,1582208708279871308746537518120969),(1275,2629929),(1276,3383607),(1277,2629943),(1278,3383655),(1279,2941285),(1280,4058770141604397555753),(1282,3416445),(1283,3121473),(1284,37783433305407044301864985),(1287,169328750534676),(1288,1013431975908941969),(1289,3514709),(1290,3121461),(1291,37783433354950488090910740),(1294,109964115378216),(1295,1711498158918287452),(1296,1013416030708703366),(1297,169328347856941),(1298,8892235962171398496401),(1299,1387137825644060713),(1300,8707732492637753811089),(1301,855787295844065437),(1302,15237560108916392214578),(1303,126457259827241),(1304,15975560468005214674985),(1305,3210116314929654308884),(1306,3121467),(1307,309511609325692414002767011862),(1308,26599504225741490708725768),(1310,871548476862227118711416299549),(1311,11400664367031531667492),(1312,115154907121677145612157008),(1315,3763460089245669244944),(1316,17114316895),(1318,2150158270771006118235229424582662),(1319,2393542227302386202213211216969736),(1321,2548009),(1322,140203706294487),(1323,3449189),(1324,1085491220020011168),(1325,95668115996756),(1326,1085491218744918152),(1327,119997730703713982338015238),(1328,2531629),(1329,1761415),(1330,14020088513050138288157),(1331,1085497267669508272),(1332,12544177830023884120084),(1333,110514207260804),(1334,3416421),(1335,34155733486843122430754833),(1336,3121453),(1337,15384998937023700443156),(1338,105015240040582),(1339,56523776100114064710279313),(1340,32644797541725225087311897),(1341,1053965472738410592),(1342,1391669466039353380),(1343,936859236566245521),(1344,140203706032311),(1345,2596457951153642036120371067502665),(1347,3449173),(1348,1711438235534327867),(1349,14647039066893768007684),(1350,127008023060630),(1351,140203907670206),(1353,38688024543114886778191892),(1355,6936818033366131671174),(1356,3247009808024741494789),(1357,1148524020670529670),(1358,1013430876196380832),(1359,6085460710890110692861538700902412),(1360,17614096554156082120614530692296097798),(1361,3579051196402905620505),(1362,1711438235534327859),(1364,140202833797310),(1365,1148522920890466438),(1366,12544348970109400285204),(1367,3456776132010745004018079223040450416768843780),(1368,316950432567971501190817284116),(1369,725165861937872960),(1370,77077913267917779721388166),(1371,196266382737444),(1372,1085478024403820689),(1373,553999933335052324),(1374,15384967403578830790681),(1375,99135754527523827993837585),(1376,103367511432038939215175702),(1378,119988322805680797674160132),(1379,1053962173935091798),(1380,117659959255191),(1381,13134644792563941679145),(1382,169328750534692),(1383,1582191373794443236556237485244420),(1384,1085491220153893009),(1386,1085473624947933318),(1387,119686534126683053747314694),(1389,316950432789363953623858864169),(1391,123709756727494),(1392,122060220391577),(1393,8892326058906380476592),(1394,77077323026168209804099718),(1395,193137688850243785514731831302),(1396,1387155418031357977),(1397,70730425507637967457575008),(1398,89464311009554755215458312),(1399,10920936392637465042980),(1400,1711438235534458979),(1401,114861087521699731826606116),(1402,1396215947962236935),(1403,38690238400111058822291504),(1404,11437445230550093021225),(1406,1387141124380270633),(1408,3514649),(1409,11437512782895236112425),(1410,14020102025498287939661),(1411,415961757322706005379592093700),(1413,12544222869869589766164),(1414,237708063293524588113074257929),(1415,846786653983331405525146026057),(1416,3800344561398210437140),(1418,1711438235534368845),(1419,13134590746618426368036),(1420,1603340847884705865),(1421,2924841),(1422,14610298737421724516418),(1423,1582191373794258791636246970105860),(1424,1391671665062608932),(1426,316944084526646744840596094984),(1427,4564086916403296427452000604733574),(1429,17613853133046236291952358486117171206),(1430,14462598659850004201478),(1431,1715930838636183620),(1432,869292046472691846),(1433,1612345297286537254),(1434,11437373172956055093273),(1435,1393950400484699764411160911033982307113762822),(1436,316950433490434827659516706864),(1437,3210116308882340356121),(1439,309521886043754414385807376404),(1440,841892317396766186440424194068),(1441,103064763441271372811632648),(1442,1387138925356941332),(1443,1387138925356982292),(1445,169328482099236),(1446,12544339963460102823956),(1448,26296534919090384597680153),(1449,102763306790158905553362969),(1450,102762089264516543759417349),(1451,1148547113099509926),(1452,32644834493762917246771220),(1453,12544222867120810532893),(1454,4612172464367922995236),(1455,11806492703663564595232),(1456,38690238350583559293935645),(1457,11437512780696078565398),(1458,215423631687444204203330945044),(1459,26598323611591230288461832),(1460,3984960620923009237033),(1463,10920981427534227120136),(1464,29319587364910404303265800),(1465,38688024583651132856123424),(1468,11400641830890110623764),(1469,27808540860944495759736852),(1470,2941225),(1472,11806492703664705478697),(1473,16624685518704097037041672),(1474,911162558709718157058575507504),(1475,103370499912665271219404822),(1476,103367511405016791560798230),(1477,103370499912665271219429398),(1478,126035239624308497970798660),(1479,1582191373794258791633498526580740),(1480,169334790332466),(1481,1148522920622030982),(1482,846844688030451579284428832793),(1483,140202833797318),(1484,1387138925357015081),(1485,4612172464367923011620),(1486,7121294495598011400220),(1487,121509793833158),(1488,121510733471942),(1489,1085498365838729361),(1490,1891642144013107292),(1491,132505111232623),(1492,463042169349179571497212215443),(1493,257507548283359593711190442004),(1494,127008492937417),(1495,631407757643095328478094033030),(1496,9408924974308643963053),(1497,1148550411634475184),(1498,77077913200373681049804934),(1499,9408708775136103604384),(1500,905319193217540233),(1501,11437445230550093045801),(1502,130307162087642),(1503,1148524020469555370),(1505,1148550411970207920),(1508,1085498366912733360),(1509,756688303839027224),(1510,140203907702974),(1511,1058450378654703789),(1514,12752183431),(1515,507612242114560930430376452229),(1516,140202565394622),(1517,1144037463540572278),(1518,13135468946345599344676),(1519,855787295844180131),(1520,1085464828586475654),(1521,9408924968811891450057),(1522,13135468948547038519332),(1523,1891580571160510556),(1524,4611965274043435032602),(1525,89464348038150891455676424),(1526,119997251088368065889599494),(1527,130857387614409),(1528,1148541614803312800),(1529,93394242494713510253731860),(1530,1612349146650828841),(1531,1764762774112797123438590556241924),(1532,1441214009675620369),(1534,855786745148711066),(1535,1387155418031472665),(1536,104465885880343),(1537,11400650844686703239204),(1538,10256772556582583205911),(1539,89464347758918368374235141),(1540,89464679944432381115793433),(1541,84628386437713650757304337),(1542,25691703047370651400871958),(1543,881516069912867802284160221204),(1544,123314344747336099095494722),(1545,732930326656033150554448666660),(1546,93700274384280239817023538),(1547,13208400238161817026598),(1548,420603628787006256175701531918310716899334),(1549,1612345296145539113),(1550,13134550208724221894692),(1551,12544168821175697711129),(1552,13134590746619298521124),(1554,1603340847884378153),(1555,1603340847884443689),(1556,1535784654115209252),(1557,267426484172910318936398544964),(1558,849262534061875136229701746729),(1559,2941237),(1561,56497625724535842859483891440925409293),(1562,2693490376279889092616),(1563,1261056275853246471),(1564,881516069802133277053852786708),(1565,56826413396900891879309452),(1566,31435318319780686702387225),(1567,17113669695),(1568,4612127416274806808612),(1569,8264871014483444801632),(1570,89469292342050336423616548),(1571,17614096571487847244258675841193607174),(1572,12544222869320035377172),(1573,1603343596932366372),(1574,9924807708507631837218),(1575,20771337609745775615846075549136060422),(1577,209460522270756),(1578,1860053724232704050),(1579,1387155418434150425),(1581,11806492703664504168489),(1582,1531272257522393108),(1584,102762716471831098466869268),(1585,72544367756496607901180049),(1586,195720318353475),(1587,4828285573015055189520772096381924221338755078),(1588,123157584019496),(1589,108203214755541697383677987),(1590,15237830327094399754299),(1591,12618577296968697438233),(1592,1603340847951454243),(1593,4649879619236978002401397196725577715013435396),(1594,17114710079),(1596,128657491853436),(1597,10920940892388331905032),(1598,10920940892388331823109),(1599,119686534126683053747281926),(1600,421969742677092898114105378711087295365124),(1603,1531274456747122755),(1606,63140926257723473749746318571101880326),(1608,76770700660638330011238416),(1609,12544348970109601751108),(1610,29231460100489830252755498278593605801784301977606),(1611,126034354013955922254307333),(1612,20771479556897906320140004203283292166),(1614,1603350193733214249),(1615,29924234800717893378031620),(1616,140203907703006),(1617,792376530542399082087926087711),(1618,97021019899524099196387376),(1619,126035239624311244400599060),(1620,106390194929469984315006999),(1621,1603340298195673129),(1622,396363501016621075),(1623,1878071421747036219),(1624,4722929482856751865924),(1625,2596457951153457591195981700079636),(1627,102763306790157805840179220),(1628,3837305613436584140808),(1629,869298635421351964),(1630,8265010643660253265948),(1631,28412966877252667945926681),(1632,28683330126454147512456834814838538996538088325138),(1633,14429421680),(1634,12581075788782494711816),(1635,217903139613466025860607934472),(1636,169328347815956),(1637,1391682661991022651),(1638,12544200349672429264915),(1639,38690238463187841481850921),(1641,1337626270510907428),(1642,7121298993149721706653),(1643,8892199942721302167709),(1644,108207678930658481849253958),(1645,71947061700085864401974235575804469254),(1647,13134550208724221632517),(1648,140203504681135),(1649,38690238400125902631862304),(1650,421964591918609231565097876458729044574212),(1651,983017480915911197966488092676),(1652,508963386433052713),(1653,38690238400131952093601865),(1655,1085491220020043936),(1656,2941239),(1657,1085491218744901768),(1660,1387155418031472645),(1661,8855337936882267136025),(1662,17114194087),(1663,316938342129080146442427039769),(1664,628905579811949209898700840990),(1665,1535795100147056708),(1666,37782510914158513357234201),(1667,11806492721257092988959),(1668,11806492721257092931615),(1669,15385161086951720656916),(1671,886442141503232741825787453510),(1672,2231322579063310946032723608133657),(1673,84628386433217747979804692),(1674,2393557092557860895820887300947988),(1675,881516070503195144439139172372),(1676,36876591371245432701624340),(1678,93393688858179925933588505),(1679,3136225745947647483926),(1681,309514329482587028516182999065),(1682,89464679944430731848351769),(1683,2810165),(1684,29319661241959791401967641),(1688,316939248823444842569021964296),(1689,169328482099241),(1690,111225898279995991730290733),(1691,316941969644422260778479255581),(1692,487341179099910319049438164106234877755414),(1693,886400735498763035597200875593),(1694,3579060210200169848857),(1695,108203214755541699262816303),(1699,19608344260406572436250161416688418884),(1700,103367511432038939215175750),(1701,14315015690164528848900),(1702,1582216129874555527191914881269764),(1703,89464347812967062064930824),(1704,14832672900),(1706,1711438235534499947),(1707,517249969199395741771411336494911381028870),(1708,170428463505415),(1709,10920981427534227120166),(1710,65965413987459128811088709012177338372),(1711,234973840262091569683185329389895085664624758602383364),(1712,382846104058011673),(1713,38690238328066110912897049),(1714,4612194954325560467464),(1715,419240837358325359305714266051415610802180),(1716,106112872497284),(1717,140210792108072178981203864664251935358980),(1718,1603349094557614148),(1720,69520613784884556159328281),(1721,3568293473951001783873481628482616606197153798),(1722,21270183473945170598315365130217791494),(1723,1387155418165714973),(1724,126033911292098154030465044),(1725,15384998937023700680772),(1726,13245176624473392693316),(1727,8032775076166156840076030987845698),(1728,1711438235534319645),(1730,266421884743309765389869078470343937524476193867350020),(1731,8892335067754902659248),(1732,8892344063958369763480),(1734,106390084249006641368277017),(1735,140202632011927),(1736,3800421132487614603289),(1737,1765463836863447070),(1738,7932991764487086465170),(1739,13208332675371313324073),(1740,140203236270255),(1742,3210116305033915211784),(1743,14020912675081622560813),(1744,881516070650823141874752585748),(1745,208915800236139),(1746,1535756613347213332),(1747,239464121667312872026722508014378372757226232326856710),(1749,11806492730053186011177),(1750,83566440718357),(1751,11275640979),(1752,131950053171265),(1753,67706044436820298564018201),(1754,102763306745121806009704468),(1755,13691822217),(1756,414379549934395411),(1757,140202833830078),(1758,234970917046957106232311787439121556788302328103043078),(1759,8043699253277296402579),(1760,123159664853081),(1761,1008923970248548377),(1762,7896071203610115440665),(1763,13208400243661858463782),(1764,9372031483412445790382),(1766,105565397712920),(1767,1603350194404778020),(1768,140203907334319),(1769,140203907358895),(1770,1711470121371664476),(1771,1085497266058690705),(1772,869299743993495686),(1773,864785694039113777),(1774,15906414724),(1776,1085481873164509360),(1777,8892267502764637364361),(1778,1076489516310028442),(1779,279802257419356886624773939270),(1780,1387137825644060692),(1781,17114579007),(1782,1008911878305325169),(1783,140203705983159),(1784,140203705950266),(1785,107900983327660189825122374),(1786,3210116314929922744345),(1787,1603343596663513133),(1788,111225898279995991998603281),(1789,8043699253277296517253),(1790,12281937960),(1791,38690238350584109049749529),(1792,4612122914324849532953),(1793,17046904872),(1794,1603338648190296100),(1795,11806492703664504234016),(1796,14020088508102336061532),(1797,1891582220629147707),(1798,2398342472200383283220),(1799,56826413392396192471875724),(1800,3394597273062567460869),(1801,1013431976647418013),(1802,855787295844196525),(1803,302093036697710027078204014633),(1804,23576857594766550171230217),(1805,10847144907794660253733),(1806,65803276479368473629441959649234632710),(1807,76774906955189633609343124),(1809,1085491218744918209),(1810,1148550411969757359),(1811,60453005978409947709644825),(1812,38688024583651132856205353),(1813,13134644792564008910884),(1815,131954817966121),(1816,11400839995867630174216),(1817,1008916273667153945),(1818,131956831748201),(1819,131956831232041),(1820,596752992329490790159773663372),(1821,3568538480910886336815164209257860048185696262),(1823,7951551351285401217082552576704534),(1824,11437373172956055117849),(1825,123709018079325),(1826,8855446054062535483441),(1828,1144045712696983723),(1829,1080956273908154417),(1830,3837364157482155810852),(1831,66497856797758229383839877),(1832,130856246632614),(1833,475423985822573473003137908777),(1834,195720318050340),(1835,1144024267789606937),(1837,131952670539813),(1838,2393542236975084175330592359088136),(1840,94569274712101),(1841,118477608307068424572575750),(1843,9371846756102727606297),(1844,1711438235534319701),(1845,1535757713060208660),(1846,1396170314471628838),(1847,846786653429897556466059370521),(1848,1080981570527879280),(1849,12618036868861838139465),(1850,8892366595151720161416),(1851,2596457951153642090163566595874836),(1853,126457260343401),(1854,8302030231502895423635),(1856,6346008753268895064089),(1857,123151745286198),(1858,5172608729671569603221379003900038),(1859,68008977214817165452148883),(1861,2596428229408364333000144277766169),(1862,792354471225291885740789604414),(1864,72846082662024457422766237),(1866,62870636594534725597626501),(1867,819750800968704165),(1868,31435871645540055190446121),(1869,1148538315932745878),(1870,1531271707766628372),(1872,1531305792761405513),(1873,1387155418165714969),(1874,3969995448134999559057698750239226141209731078),(1875,11341824024),(1876,117659958960212),(1877,11806492703663765823505),(1878,140203706343607),(1879,140203907670199),(1880,11806492730053185740817),(1881,169330495365139),(1882,11806479219254303899689),(1883,77077323026168209804075142),(1884,1400649724239093780),(1885,13208400238713586335751),(1886,463904850171043881),(1887,89462281723582112904519697),(1888,11806492703663296061457),(1889,1391679362986172466),(1891,108203214782565496453390406),(1892,2271867584580155762065474714730502),(1894,123315045777652445849600045),(1895,1010196855010560369844457848877),(1896,26598323548540835773751304),(1897,169328750534697),(1898,1008859097988407321),(1901,8855193795855399624744),(1902,569518312055557765267955957804),(1903,169328347783188),(1904,1603340845535617060),(1905,421969743184182849975524084990973204103172),(1906,89070643503128),(1907,1387155418031357981),(1908,1387155418031431685),(1909,983017481616946023962465419270),(1910,596755107506921725645905035397),(1912,59152755405880320047005803218288558084),(1916,58493130974839546321409194641043226654),(1917,6085386449600359341903236829511696),(1918,3468379745757912539161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2186356 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14142ad869705bd 0xf5436c816b0faa 0xb7e360800b0d26 0x10e421d83f91d91) (w 0xb2c2cb85c487f3 0x23644ed8411059e 0x1fc402e80f7054a 0x1e841ff8d5c859f)) (q (w 0x1d643558a130bd6 0x2fb430286950422 0x50c63f8a4d021a 0x369c167806705e6) (w 0x17407b82a50982 0x140c6b1853f0a5e 0xf5c0e681bf07aa 0x32e2108c70d0016))) (q (q (w 0x25c446485dd00ce 0x8444f58c1e859f 0x19c3d342118982 0xfc46785dd0f82) (w 0x844244848b1332 0x846281805d059e 0x31fc52686051b45 0x25844c088cd05e6)) (q (w 0xf540df81cd0422 0xa9432a800b07ae 0x14fc297805d01ee 0x13aa108c5031ac6) (w 0x1804616837f1ad6 0x44010829d057e 0x2ec4068807f006a 0xbcc17c88e1011e)))) (q (q (q (w 0x23f4481812d05de 0x1044260850f1182 0xd6059868d1202 0x1e4c138823d07f1) (w 0x145203fc5dd0e62 0x39cc275855b025e 0x1b643c887d50466 0x1044260850f07f2)) (q (w 0x1e5c231429d8d1a 0x9c439787370466 0x1fc4f5829d047a 0x19c2878575037e) (w 0xfe203fc4110bba 0x8cc3ca84eb0222 0x119c3ba8779047a 0x12ec01a807f07a6))) (q (q (w 0xeec5c989d70166 0x1774208868d0782 0x10ac28780670982 0x24044608909121a) (w 0x228442289031086 0x44632a85750016 0xa761638ca11035 0x1f741dd8a491b19)) (q (w 0xf5c34c877d0262 0x242c0e886c31412 0x1a6468c42bf8016 0x6ae0d583c4859f) (w 0x4c21bfc56909f9 0x24521fcc00b19fe 0x26da215c32f0662 0x2b1a21dc92b1676))))) (q (q (q (q (w 0x2c5a231c7fb1676 0x1b141eb4467844e 0x2cec4d9448983a2 0x13ae02a8b968943) (w 0x28da27ecdb3130d 0x20a2282c4c10226 0x192435b45239726 0x36d22adc0b11726)) (q (w 0x1c344f5855d81e2 0x6560ca83d68b0f 0x23dc48582671221 0x24a413389c68b87) (w 0x128448545c5937a 0x125e24b89b48943 0x243a250c4a1124d 0x380415f443b8876))) (q (q (w 0x179e1dd81308b8f 0x28141aa86830e25 0x17ae3ba877713f2 0x29b450286d51d49) (w 0x2a1c6d045f593d6 0x20b4417813913de 0x6fc20b8c8d0872 0x1e4c1eb869307b2)) (q (w 0x177c65885f50eee 0x4e6287800b07fa 0x295c3bf882d078d 0x10321e3c00b0fda) (w 0x25cc093847d001e 0x29d4063835d0896 0x2e5c25d841d0b26 0x13dc0da80510162)))) (q (q (q (w 0x16ec52a8aa90c86 0xa221cc12d0ac6 0x1de441688230486 0x219c3a889e313f2) (w 0x3af4751896d132e 0x170c2fb85c51c02 0x12e431045c58016 0x17542eb898711ae)) (q (w 0x1fc469f45f590d2 0x9641fe89db157a 0x219c4cb84fd130e 0x29ea301c59700ba) (w 0x180c25c80c11762 0xbbc476808f0bea 0xf546d381bb037e 0x25b432a800b07ae))) (q (q (w 0x14bc0598867132e 0x17d62a188b50a7e 0x29b462b85e702f9 0x1bfa0bec77713ba) (w 0xda431788d70bae 0x38cc3f884b90ce6 0xbbc6b18d0b0a1e 0xf5c1ea85f5037e)) (q (w 0x26842cb80b302fa 0x21a44de805d01ee 0x171c15f899710ce 0x1954271800b0b8a) (w 0x208a2f3c5690ada 0x170c2fb8ea31236 0x172c35b823506b6 0x16d22fac00b0c7e)))))) (q (q (q (q (q (w 0x276c10784050c3a 0x15c05c827d1dc6 0x3dc02e8b6707a6 0x347c087832f0b2e) (w 0x1de43ab89ef1d7a 0x208c121823513c6 0x2c751875113f2 0x384435385b48c07)) (q (w 0x7347718229080a 0x165c02e800b0c06 0x27bc3a889f9065e 0x28b2301cea30eae) (w 0x3752265c6a30996 0x1adc33783bd0c02 0x846ee46058c86 0x375c03c8ee30896))) (q (q (w 0x181405880b30972 0xc543018e330996 0x278c46b89f9105a 0x3a8c1978ebd0ea2) (w 0x25b42b686550016 0x1744348867132e 0x1b0c4de85971216 0x3b7a302c5f50bce)) (q (w 0xda446b8c2713e2 0x375c27e461581ee 0x18744768be106d2 0x249c4d086150c02) (w 0x242c43489bd0c0a 0x17d42b685e70d86 0x13143b48cc08bcf 0xb3c30d87510986)))) (q (q (q (w 0x6fc34c8c570662 0x4c42cb8615038a 0x26f402e80f707ae 0x5f41dd896d132e) (w 0x2c2e285c7057e 0x1ae42fa865509c6 0xd74493417d8bce 0x3dc27b81091296)) (q (w 0x1ae40be86c31216 0x5f600584390bce 0x2404360860f0271 0x240c47e88f7121e) (w 0x35b473b41399086 0x183c28783fd0bbe 0x24ac48e86c1078e 0x252c48c8847123e))) (q (q (w 0x2eb41ae813901ee 0xbac0588c630b72 0x6d402a86b50212 0x158c5548b9709ee) (w 0x4e60be84e30016 0x10e601887790d25 0x25b44cb886713c6 0x38047518d1f021e)) (q (w 0x1b0400585c30bee 0xafc3f28c688b8b 0x8ac30785c50b8e 0x2c096817d0272) (w 0x5f632a8cc30273 0x17160588aab1ba1 0x244449687e71a3d 0x3a145cb45c78ac6))))) (q (q (q (q (w 0x158c2ba84e30056 0xae2b184f700a2 0x26341b4835f11b9 0x158c2e3802b175a) (w 0x4e4488817d0016 0x270424489ca8057 0x3a8c6fe892c80a3 0x1443bb89dd1dbe)) (q (w 0x2c48880f70056 0x398a015c17d0272 0x27ac214832d0486 0x1ef419d83390ece) (w 0x205465f8d150f8a 0x44c28184c10016 0x8f45fb41398d22 0x24120becc7b04e2))) (q (q (w 0x91c0f6832d87e6 0x154455583bd1942 0x67409c88a10262 0x210c2ba800b0a0a) (w 0x84c47e8903108a 0x4e601589090a06 0xcee2eb83691181 0x3a741fe80671685)) (q (w 0x362446089010822 0x4e447b833b06d2 0x107c4848503025a 0xcb209cc90d0056) (w 0x277c2fc86b3048e 0x12ec1de83bf09da 0x91e4228aab03da 0x36244608d911201)))) (q (q (q (w 0x4b40ce8131048e 0x27dc0be419d8aea 0x19c1ea807f1a62 0x23044808111006a) (w 0x12ec0f683691b12 0xf041dd833b0166 0x22840ce88f70a46 0x243409c80f101ea)) (q (w 0x1954005812d083e 0x23f448188451086 0xac48485030426 0x3ab418a8372806b) (w 0x212c20d84b51766 0x211401a863f0fb6 0xd601583c9025a 0xd403fc2bf0b85))) (q (q (w 0xf640df82de806b 0x44c34885eb07ae 0x37c2088c6c10016 0x1aac33086990c5e) (w 0x1ddc3bd8a050e4e 0x230472585e11d6a 0x183c08888f706d2 0x240c47e890f0d82)) (q (w 0x2c2ba89091086 0x244403f80350056 0x8a420285b4806b 0x27bc2768ee30c02) (w 0x1d5c46a80b313f2 0xcbc75e88290ea2 0x265443289691d46 0x1ae42b3805d124a))))))) (q (q (q (q (q (q (w 0x36ec31d8463095e 0x1adc31f84970b2e 0x212437e891c80ff 0x125c03f8b3b0122) (w 0x1adc2a8863f083e 0x1fe07b812d0d72 0x2fa438a81590851 0x23ac0e28e630262)) (q (w 0xc5418e83d3077e 0x42c432860305de 0x1d645098d1f021e 0x208c12180290482) (w 0x20b43bc875113f2 0x25a44318ea313c6 0x3af446a8655132a 0x36da014c02b0016))) (q (q (w 0x297417781119bc2 0x26141e984b50882 0x125c014850f026e 0x2c68f807f083e) (w 0x249475189e30ef2 0x208c11a86f70056 0x2494751875113f2 0x2472014c02b0016)) (q (w 0x13b43008a791572 0x389a09bc4bb1092 0x2aac09b88c31b12 0x165c1678131077e) (w 0x174096841f092e 0x33a09bc84901ee 0x212c2e5837313be 0x2cec42481370c7e)))) (q (q (q (w 0x4b403f80290982 0xd4015800b0792 0x107c1b4859e8053 0x84203fceaf025a) (w 0x1de44038c270d4e 0x1d5c4f18a1313de 0x2444668edf0eb2 0x362435c855101ee)) (q (w 0x3abc20f812d06d2 0x358446c40cf8056 0xda46c480cf1312 0xac757841f025a) (w 0x26242048522819f 0x37d4167859710da 0x130406783bb0262 0xa4757841f00fe))) (q (q (w 0x3dc02e802b025a 0x30042df4029806a 0x1fe11989fd09d2 0x235c2eb8edf0ea2) (w 0x18fc4de859706d2 0x1ae435b85510c5e 0x12846e180f700ba 0xac4d984c10016)) (q (w 0x33e01a80291c02 0x26f40868b8b0fb5 0x14bc29f8233193e 0x2743a88a990b2e) (w 0x4c462b8331059e 0x219c26080cf0776 0x370c25089b3132e 0x174015800b0052))))) (q (q (q (q (w 0xa601a8e0101ee 0x347c4f1810f0871 0x218c4ca89691d46 0x33e360800b124a) (w 0x110440484990cbd 0x16bc11483f718e6 0xd842cb85d31b9e 0x14fc307841f092e)) (q (w 0x247c1e385031ac6 0x17407b82a50d82 0x10ec0678b3b1232 0x39da09bc00b0056) (w 0x183c2ef8b590cfe 0x1adc1de81308273 0x4dc2cb862f059e 0x247475b824b092e))) (q (q (w 0x230c45185290272 0x2cec3db8d631092 0x1f9406784c10a06 0x2c21d86c10c1e) (w 0xd407b805d0056 0xae44db40cf8052 0x4de431899512d2 0x23344c589811931)) (q (w 0x1a0c36086aa82fb 0x3b7c5ff88db106a 0x67607b8751104e 0x2362108c59700fd) (w 0x1bd410889c51932 0x1ae435b85510c5e 0x140c260805d025a 0x21b475b88b68423)))) (q (q (q (w 0x5f42cb85290a86 0x37d4167809d18aa 0xeec09886990662 0x8cc01f82110782) (w 0x13041b48e35033a 0xac09b82a50a06 0x4e2108c05d01ee 0x3dc6b088db0d82)) (q (w 0x2e7c57241398a06 0x11042248db7018e 0x156c207817d096e 0x159c32486f51a92) (w 0x2f5435c86b70aa2 0x140c260805d025a 0x10545c4417d86d2 0x327c58e810d0f1a))) (q (q (w 0x2a642cc852f0a7e 0xcc4167809d18aa 0x5f41dd81310d32 0x674119803f0272) (w 0xa9410885b906d2 0x33c09b84c10a06 0xd407b805d0056 0x48c115403f8052)) (q (w 0x3804014803f0942 0xd4015800b025a 0x24b459d89b88053 0x1544317807e807f) (w 0x263203fc6b90d6e 0x24463c854b14b2 0x7142a8863b1176 0x36ec35c86b70376)))))) (q (q (q (q (q (w 0x140c26080f70236 0x37d4204898c8123 0x271c04883bb0262 0x4b42918eaf083e) (w 0x1112048c8751372 0x12e46a48a69081e 0x15e41198a1300ae 0x1d443ac8b71131a)) (q (w 0x315c1988df5013a 0xeec5c9813107f2 0x2444e081d10236 0x26e443a84c10a06) (w 0xa401f80f700ba 0x246005802b006a 0x4d40e285471581 0x1de41398c4b07a6))) (q (q (w 0x8cc50986dd13de 0x1d443ac875713c6 0xc142f082211dbe 0x1742ba836911ba) (w 0x2c01a803f01ee 0x140c26080911396 0x276014802b1372 0x1443bb89dd074d)) (q (w 0xa401f8091013a 0xac005803501ee 0x10743018e8c8053 0x25f44d188771392) (w 0x3a8c4f187790caa 0xc542af89cf09f2 0x347c08484f70aca 0x24bc4898b3b1376)))) (q (q (q (w 0xae01488790016 0x19d406384810b29 0x2c432e84bb030a 0x21e418a8787126e) (w 0x137c20289e6806b 0x1a0434a869708be 0x18042fc86af0cba 0x3a3426586750ce6)) (q (w 0xac2cb8241096a 0xc5401a89c9083a 0x25f443c89a310ee 0x42c19780f700ba) (w 0x1d5c4f787591426 0x8d44f1882d0ef2 0x3a8c3a889f91046 0x15942af89cf09f2))) (q (q (w 0x26ec68f810909ee 0x2c49789131676 0xf2409683730052 0x270c13389ce8057) (w 0xae014892f0056 0x284c6a48249100d 0x1d6420780358466 0x3b7c25a8d890ea2)) (q (w 0x140c1b488df1cae 0x17407b81b11376 0xac014812d1226 0x273c70089128057) (w 0xae014802b1386 0xf24018824f0d25 0x27344be89a310ee 0x2c68f810f0052))))) (q (q (q (q (w 0xc675189e30ef2 0x93c75a80df1d15 0x268c43b800b0792 0x3dc01489cd12fa) (w 0x24bc1b488de8017 0x244c018800b007f 0x2e014802b139e 0xa6038822d0085)) (q (w 0xae354867f1841 0x2c9a018c56909ed 0x39f44b18dbf077a 0x159c058405182c6) (w 0x11dc2a5885d0b22 0xaf416282950c4e 0x8b404a8e0f13ae 0x2766788bf48123))) (q (q (w 0xdf2067ca2b0161 0x37e05889d70636 0x10ba08dc56309ed 0x8a456241238ad6) (w 0xf5c4fd8824826b 0x269c24289ec826f 0x5f608d89a68273 0x1a5c2da846906b1)) (q (w 0xf6c355839f0cfe 0x27bc3bc882d07ae 0x89c069875713c6 0x25944d7861d1446) (w 0xcbc474899110be 0x61600589071246 0x1ddc0cec9dd1445 0x241c6ed832f07b6)))) (q (q (q (w 0x6c600583c911d2 0x8462a8862f1a21 0x207c0f6854b19dd 0x159c321863b14b6) (w 0xe546f586b71b76 0x4240be42138016 0x1d444fc8355166a 0xcbc4d682131446)) (q (w 0x26bc48386c100ba 0x23a449189a90016 0x31fa0bec1850016 0x1dd467383d505e2) (w 0x2d2c1128d66830b 0x25dc100828a8427 0x1d1c41683570546 0x1d443ab89e313f2))) (q (q (w 0x1cec30e82271446 0x3aa4596832f0226 0x264442f8907134e 0xe541ce83cb1552) (w 0x7360e681bf0016 0x39407989dd0309 0x39044a5875f13f2 0x14a406941858226)) (q (w 0xcbc0c289a717e2 0x264442f8965120e 0x6160e681bb0016 0x7365a582150425) (w 0x61600581851351 0x269c2b182c7040d 0x288c3a889f9166a 0x241c197800b135a)))))))) (q (q (q (q (q (q (q (w 0xf3c4d4800b0d82 0x2c1ba81bb030a 0x2c491800b11d2 0x2fc20c2c00b135e) (w 0x2cd435789a70a52 0x1d444f189f9105a 0x2c483861d1446 0x26bc34c8337072e)) (q (w 0x26a400588e90016 0x61409889230016 0x5f60be81bb0016 0xbfc3a58a150399) (w 0x338a0c2c39f073a 0x1a5c76689e70a76 0x39436786c91afe 0x27b44bb8215044a))) (q (q (w 0x1ddc4ee8a051696 0x73636181d11272 0x217c4b28907030a 0x84a0c2c00b1322) (w 0x43c10a82ff05e2 0x241c4128b4b039a 0x2774005899112ca 0x1dd44fc8d590eee)) (q (w 0x61436181d107ae 0x5f400589af030b 0x24e45fc874a82fb 0x2c0be88e8839b) (w 0x5f4005892282fb 0x81e1138b4a82fb 0x84e58e86971afd 0x2c469836902f9)))) (q (q (q (w 0x1adc10886b882fb 0x26a45cb89a68423 0x4244a54225883a 0x8ae2b184f71bd6) (w 0x26a2121c9a9134e 0x2d9402b898314ba 0x138c089841f1706 0x71400585b90486)) (q (w 0x269a123c0ef065e 0x18fc4d542498b76 0x90c59a83950d6e 0x27e4197800b048e) (w 0x26b407789ed0ea2 0x2c4588923120e 0x91e00588b08487 0x90c00581851245))) (q (q (w 0x26bc00588e902fa 0x7140d841858016 0x26bc00589230d82 0x5f40c2800b1162) (w 0x1c943cc8d3882fb 0x283a0c2c7630eca 0x234a0d8ca89142a 0x2c0be824386d2)) (q (w 0x147428d84e882fb 0x145c079881c8497 0x1aac0ff85ed01aa 0xde45078acd1512) (w 0x1da44ee8a0506ee 0x1a641eb87750eee 0x193c4f640d58662 0xae6005890684cf))))) (q (q (q (q (w 0x8ae491822b1351 0x1adc2b6864314b5 0x73405989ad0d72 0x24e41eb83950e96) (w 0x264411581d10d86 0x20b43bc896510be 0xae449189ed13c6 0x373c12241cd8016)) (q (w 0x28400080270e5a 0x142405c86e513b6 0xa7c1ed8139027e 0x1d64580885f1322) (w 0x278c3bc875713de 0xd5c720839f073a 0xcbc02e89a70226 0x26bc4f6875113f2))) (q (q (w 0x3bb4048422b8016 0x2547078a5b0636 0x258c3ef800d045a 0x714458838f00f6) (w 0x39d2048c00b0376 0x1b044c189ad0c7e 0x4fc115850900ae 0x1adc2b380910272)) (q (w 0x1d6458089a91bd6 0x1d444fc8e41072a 0x44c706813113da 0xae449181cd134e) (w 0x5f400588d3135e 0x74428381388123 0x248c0e689a70122 0xda400589af0572)))) (q (q (q (w 0x56a048c00b11a6 0xef41df80df00a2 0x158c55480551c26 0x1461c7807b172e) (w 0x190c52d80c10025 0x15a42b687df0c76 0xe546f589630d6e 0x48a09cc38f00f6)) (q (w 0x20845558a5b17b2 0x9f470782bd00e2 0x341168095126a 0x42411a80e10fbe) (w 0xc7409c813716e6 0x2082038c38f00f6 0x25bc0148a7708fa 0x383c52d80298636))) (q (q (w 0x15b43ef822d012a 0xe546f589630ad2 0x279a070c38f00f6 0x1f346bf86971df2) (w 0x35540fe86cb0d9e 0x277450287dd1696 0x1ddc3be810f0266 0x384244813716e6)) (q (w 0x217c4c88071135a 0x39407984e312ca 0x22c402889a90d86 0x4b407182b91b5a) (w 0x8b401440718016 0x1c44914029812a 0x12d474840718016 0xc74124822517c6)))))) (q (q (q (q (q (w 0x1b0c36089a9135a 0x7444d440e189c6 0x36b4458805100e2 0x2c09680e30572) (w 0x1d7c2948cae80a3 0x4bc4d4835517e2 0xe5c06a81bb03a2 0x22c407080510262)) (q (w 0xae402e8dad065e 0x217c4c8817d025a 0x2444d788d312ca 0x296a028c00b1246) (w 0x383c6dd85670052 0x258c3ef822d012a 0x62a014c07b071e 0x6b42b7407197b2))) (q (q (w 0x1f7c04a802900e2 0x1ec1ca8deb12c6 0xa435c4071871e 0x37c0518a5a8053) (w 0x83c01483bd077e 0x1b0c4ee89a91696 0x1c472081370ebe 0xe3c00589a70226)) (q (w 0x1c600589af0572 0x1f7c006822d01bd 0xa474383bd077e 0x1c40dd81d11352) (w 0xa6005807b071e 0xc2c22980990d99 0x2d4436082c90512 0x1b2c3a6837901aa)))) (q (q (q (w 0xddc0ff86cf0e7a 0x2d2c19786990ed6 0xe5c720875f13ba 0x4ec12586cc80e3) (w 0xde40ff8071037e 0x1dac3cc8b4b06ee 0x39043af876513ba 0xa40988699072e)) (q (w 0x3cc072832f1162 0x3aa408982b91b5a 0x4b44918051134e 0x217c4c8817d053e) (w 0x2c4d788d312ca 0x90a014c09101c6 0xc2014c0290016 0xbc41ea4051824e))) (q (q (w 0x1b8c31a4071873a 0x8841394091891e 0xe41c881828133 0x209201cc22f007a) (w 0xbe476d40d58342 0x3861cb874e81bf 0x18a072c32f0ea9 0x45c523406385fa)) (q (w 0x18aa079c4e909ca 0x2272091c45708b6 0x344a097c9b10016 0x14346ff413381e2) (w 0x4e60e583da826f 0xe3c499828d0301 0xa5418882c08277 0x56e1988a22827f))))) (q (q (q (q (w 0xf541eb81bd1aad 0x3b1a0bec6c11b02 0xbdc0ea41818c62 0xeac70a418b8612) (w 0x6b625c86728343 0x6f61c082530d6d 0x1aa20dfc26d0f51 0x1ac20e2c6950c12)) (q (w 0xbd452641cd8c2e 0x2cbc35441d5860e 0x7fe63a844283fb 0x257a099c5870265) (w 0x253422584b91342 0xdac44388511ac2 0x1a045f3422592b6 0x32dc443422b93c6))) (q (q (w 0x20b4357868106e2 0x14dc3ac89e31426 0x90e53e8344845f 0xda44638d611b99) (w 0x12ec72184e08493 0x1d644eb80b11426 0x245c20e89ed0f0e 0x13dc12484f90aca)) (q (w 0x256c1fe842110a2 0x94e1b489168497 0x2c4457684250b65 0x1b742f182210b2e) (w 0xafe5a3875713de 0x8d433782ef1755 0x208a163c6f70c7e 0xb2611a86b7072a)))) (q (q (q (w 0x3722167cc291d39 0xb7e06480a70972 0x25642cb85d700fd 0x2d4c260863f0f5e) (w 0x2e4c4ae89550d6e 0x254c4af850d1342 0x1d403988c706e6 0x174443895b10a2)) (q (w 0x2d4a03fc95711f6 0x143407b8113198a 0x15b421f8ab485eb 0x1c3217bc4f709f2) (w 0xbdc084814314e6 0x143429b82f512aa 0x254c4af895d01ee 0x15c443895b10a2))) (q (q (w 0xda448b895711f6 0x2d0203fc07f00fa 0x3dc28687570f6a 0x254c11084bf0a6e) (w 0x12e403c88c712ba 0x221c4ad895900fe 0xdca03fc95711f6 0x18fc37b8ead04ee)) (q (w 0x1fe4ad807f12be 0x8d44aa8d23122d 0x18fc37b84191d5a 0x9de4ae895b0fb6) (w 0x1714498822f18ad 0x19bc33986010972 0x1adc35a81b9062a 0x8be07b895b10a2))))))) (q (q (q (q (q (q (w 0x6d40188b3b12a9 0x6d62b586b9072a 0x107c2b68d8f09ed 0x6d44a884ab0892) (w 0x14400941b592b6 0x107c6ee847d001e 0x12e455c8dd70896 0x190c0da83150162)) (q (w 0x245c1b9822f0c76 0x25744ad807f10a2 0x255c4a9895f04ee 0x89420f4051910e) (w 0x175c61e83f7088e 0x25640288369118e 0x254c4af850d04ee 0x23ec03f8957110e))) (q (q (w 0x8cc5c58a5c80a3 0x137466387af00ae 0x103c72e407f8982 0xfdc679844100ae) (w 0x1fe25a811300fe 0x28e408482f712bd 0x2144679805700f2 0x3dc02e807f12aa)) (q (w 0xba412b41b592b6 0x3774008804104fa 0x164a020c6730cea 0x6a62b284f70352) (w 0x6d46f18041062a 0x214403f8955036e 0x221c07b805d096a 0xdcc48b88fb12a6)))) (q (q (q (w 0x7da020c95b00a2 0x13c42c9858d1d22 0x3774679844100f2 0x6a41b98127001e) (w 0x46c4af407f896a 0x6a418a84ed00fe 0xdcc020850312aa 0x254c25a888710a2)) (q (w 0x309a020c95b00a2 0x1742cb85d71be6 0x12d42c1895880ff 0x1d620d4c22112b6) (w 0x140c1a38751006a 0x8840d4841912aa 0xda44638d89081e 0x221c4a980f70082))) (q (q (w 0x14447d805d096a 0x2dc0eb403592b6 0x50c2a1812905aa 0x138468f826706ae) (w 0x1d6427c8a130212 0x3a8c4aa875f0e1a 0x213c4a78a33157a 0x143c07b895d0aea)) (q (w 0xcbc02e83fd110e 0x163a020c249122e 0x229c12589d709e2 0x284c27085290a86) (w 0x3dc4288ea30eb2 0x92448b83fd0a1e 0x10420d841d0f0e 0x257447d824906e6))))) (q (q (q (q (w 0x2534443895b12a6 0x27b448b4041806a 0x231c3dc83690eb6 0x3dc29b8d611616) (w 0x25344a9895d11f6 0x221c01a804112ae 0x1ae40d98382806b 0x60a020caab0b8a)) (q (w 0x304047854d02ca 0xe3c02081e50d8e 0x18fc5fa895880a3 0x8d437b41a98c5e) (w 0xe545dd882312b2 0x27e44fe81a90d6e 0x23ec4ad8d330ea2 0xdc4463836b122e))) (q (q (w 0xaac1c44035806a 0xd44af41a98706 0x1a2c3b38356806b 0x6de07a8b54836b) (w 0x7de19b83a3155d 0x17745998b7d04dd 0x8be31f8dee844b 0xff42f18cd315d9)) (q (w 0x18bc33142498b2e 0x95e50984e08497 0x6d62cb823f0369 0x77a133c30704e1) (w 0x77e1a789f30d0e 0x30d212ec25d1c35 0x55c0d2427180ce 0x398c5fb85590736)))) (q (q (q (w 0x16f424584130dae 0x9b43c087ad0c6a 0x195c20387830f0a 0xfac030823d0472) (w 0x32ac63e826b08d6 0x37dc2d98ebb0132 0x1742cb85d703f6 0x27f44f182270662)) (q (w 0x1d5c4f786dd0ea2 0xbe4138800b02b6 0xa9c23685b682af 0x183c0fd41a58c3e) (w 0x9c6215833e847b 0x15145268d571d55 0x2b9213bcd551b02 0x67c08c427d9442))) (q (q (w 0xac208cc35706a6 0x1fa2158cb3313fe 0x104421642e98c3a 0xba61748c9c85eb) (w 0x73629e86bf0399 0xbf41a28a61054d 0x1cb412e42f78432 0x2dc37280a10822)) (q (w 0x4a416a8943004e 0x2e241a181430282 0x1d6c3708e4106ae 0x1ebc3dc89f90466) (w 0x44c07b832f00ba 0xec23f840c84bb 0x4360868e3e8077 0x13cc56f856917b5)))))) (q (q (q (q (q (w 0x39a458e430780ba 0xd2185c977084e 0x3acc09e432d8bbe 0x183c2ef85ae827b) (w 0x1ab476786aa8677 0xdc40148896869f 0x34a1acc9c911b2 0x107a069c6c30a6e)) (q (w 0x33cc220814d0236 0x7a445b414d896a 0x1abc294854314b2 0x5341fb85b50cfe) (w 0x27bc41680d3137a 0x2d2c197875713c6 0xdac4d5861d1252 0x272410e890d138e))) (q (q (w 0xa44e440d391de 0xe3c09d818886c3 0xde451a86aa86fb 0x23c2fd8a28874f) (w 0x1ae21d5cb310162 0x188c312881b0ad2 0x25041d789c88783 0x14842a743c78d32)) (q (w 0xf1c55489c88797 0x86e17e821a878f 0xf6634b852d0d51 0x355436a8e691ae5) (w 0xfe61918e9487e7 0x25c76e8aab1325 0xe3c4368095011e 0xdac494440991de)))) (q (q (q (w 0x16045c687d8884b 0x102213c6c30a6e 0x2364069838f144a 0x10a64e4886d06e2) (w 0x26644b8886b1ae9 0x26244e386c3121a 0x26ac00588970852 0x10be1b888d8885b)) (q (w 0x26ac0058897085a 0x4ae09585cc885b 0x10bc21cc5571929 0x21ac6518eb3067e) (w 0x225c198899912e2 0x209c3b486990016 0x2a24419875b0efe 0x271c36189ab0a6e))) (q (q (w 0x10b6486842d1282 0xe7c1ce8303188d 0x2a4c36f86950d2e 0x2d1c11080e5032a) (w 0xdac46c89c71252 0x26644b8886b06e2 0x14e448680fb0396 0x2c44b842d116e)) (q (w 0x39436189c681cb 0x14440338ed081cb 0x39607289aa832b 0xb020e5c33106f5) (w 0x24cc09d828d02ea 0x7c654d81f08583 0x394216c36d12b1 0xb940bf881a8877))))) (q (q (q (q (w 0xa5e4c98381052e 0x36bc14d83c10589 0x1494273856f0032 0x1adc35c80c30bfa) (w 0x2efc1c180af1ba6 0xebc1f4886d0082 0x10ec07289590aea 0x1044e442e59392)) (q (w 0x256443682e50652 0x14345a642e581ca 0x284c41686af1356 0x34cc077875913c6) (w 0xd941b78929112e 0x10ec46c80e512b2 0x23bc30e853d121a 0x22dc172838b138e))) (q (q (w 0x2722172c0e512b2 0x2ed46e443c1976a 0x29c19481eb0972 0xe34067443f90da) (w 0x21b4172843f1bb2 0xa5a067c0e512b2 0x37641c680cf062e 0x256443682e5087e)) (q (w 0x35844d540cf81ca 0x262448681e7112e 0xb9421d88d9019e 0xb941e080e512b2) (w 0x33e072895910da 0x3dc1d18c0b00d9 0xdbc58188970a1a 0x186c30483651252)))) (q (q (q (w 0x2c04509882d0d5e 0x1d443ac89e313f2 0x266434c8537067e 0x884072895900ba) (w 0x2504198843b11b2 0x271c4d5890d019e 0x33e1d4838080db 0x39607f81010531)) (q (w 0x24341b589ed1251 0x183c35888330eb6 0x14dc03689c50d7e 0xa5e4d580e3138e) (w 0x4da0b9c1730275 0x1b44e2890d0d7e 0x271c4d58297112e 0xa6609a8b1c852f))) (q (q (w 0xe6c1cc8c4f1511 0xc5e16d835885cb 0x1d6c18b8b4b0849 0x24344ac86b11066) (w 0x14dc307836f138e 0x27144e389ab0d7e 0xb6c0ef439980da 0xf0648688d91c6a)) (q (w 0x632212c6bf138d 0x10ee4778409071e 0x225a21fc50d1355 0x2a221ccc43f0732) (w 0x2fcc6bb443f8a6e 0x2fcc4f6444581f6 0x34240b583f288a7 0x5ae3628779105a))))))))) (q (q (q (q (q (q (q (q (w 0x1b44e2830506b1 0x339c21d894086b3 0xf6c36983970376 0x2fe46848693017a) (w 0x1744cc897110d6 0x27143628297121a 0x16b470440bd80da 0x2f43bb8a05171a)) (q (w 0x278c3b08b4b06b2 0x22dc22980fd02d6 0x271c29b8db9088a 0x2f6c362836b1252) (w 0x26644b8886b12b2 0x1b44e2857500ba 0x26ac1b7890d0732 0x271430783c0817b))) (q (q (w 0x1afc09b89aa82d7 0x243405e8897138e 0x2d3205ec06d138a 0x2de43a942979426) (w 0x271416d860f168e 0x143405e852900da 0x24a44e3890d01ee 0x25641b6836511b2)) (q (w 0xaa05ec9ab0016 0x2f2015c8310fd6 0x2f603689c5084a 0x2f605e8371112d) (w 0x1b44e286bf02d5 0x26aa036c0bd138e 0x2f644b890d01ee 0x225c4ac800b1355)))) (q (q (q (w 0xe664f18ba486b3 0xb6c30786db15d1 0x96444b890d1c6a 0xc8447743c1938a) (w 0x180430e84b50cea 0x26d41e386af0782 0x278c509882d100e 0x2f44e388970eb2)) (q (w 0x26f44d5852906b2 0xb6c57443f380da 0x26ac44b890d07e6 0x225c48689ab1ae2) (w 0x24346b0889687e7 0x2a72212c9ab1312 0x338445b881b03de 0xf041d985431b76))) (q (q (w 0xd644e3886d04fa 0x1b44de842507e6 0x9f64d586551392 0x22dc5338543143d) (w 0x107c0f783e7078e 0x9f44e28e2314b2 0x27b44f1882d1356 0x271c03689bd1252)) (q (w 0xfcc1ac80bd121a 0x2f61ac8365084a 0x2f446c83610859 0x3a458e40bd912e) (w 0xd662a18a7284fb 0x24a21b0c3131c49 0x6f41ca83bb1c76 0x25c4435877f0eb6))))) (q (q (q (q (w 0x1b044e4890d1332 0x1ac20dec9c7138a 0x1b040de88330c1e 0x6f64e38543138a) (w 0x12ec4bd83cb1421 0x26ac0de804103e6 0x26f405e88b710da 0x2b421e0c9c900da)) (q (w 0x1bc11843c783e6 0x7cc04980d1058a 0x189425788290646 0x27245ef81bd06e2) (w 0x1b44de886d1356 0x1acc5d1406f817a 0x6f40f984b10b26 0x21b44d589c91556))) (q (q (w 0x1bc05e806d137a 0xe0a037c8b70782 0xe02049c01909ce 0x1adc35c80930f62) (w 0x6f636089d08127 0xb6c0698a2f1805 0x6f44e2837111b2 0x24a46bb89e30ef2)) (q (w 0x23bc04983950776 0x271c45b854300de 0x24344d580bd1392 0x34e6bb89aa80df) (w 0x21ac13b88330eb6 0x1b04486899912e2 0xf061ce839f138e 0xf043bb89dd01a5)))) (q (q (q (w 0x277413e40d3921a 0x1ddc6c08d550a8a 0x1b0412d8eb51066 0xf061b880bc84fb) (w 0x21ac069827d11b2 0x22dc486899912e2 0xd9c05e40d3938e 0x1b040b580d31252)) (q (w 0x2f2069c9c7138a 0x1404607436786d6 0x232c4d5898901f6 0x206c50989ef0906) (w 0x18ec3ac875712f6 0x34cc4da81f30646 0x2aa44148dbb0d6e 0xdc44e488d905b6))) (q (q (w 0x21b406983671252 0x243405e806d137a 0xf240378393116e 0x15845e4881a81a7) (w 0xf1c4bd8bb10d66 0x7cc4368be10976 0xc8e03689bd017a 0xc8c4e2827d085d)) (q (w 0x21ac4e483bf1556 0x2f44cc897110da 0x1bc1c988b7138e 0x243406983950792) (w 0x24a41dd89c880df 0x5aa037c0d300de 0x271c4e286c10782 0x152c6fd8e3881a7)))))) (q (q (q (q (q (w 0x6340b28be10f96 0x1ec0c181d91d0e 0x23bc204838f01ca 0x26f405e81e910da) (w 0x2d7451340e580da 0x20a20ecc61d0db6 0x764294897b1556 0xb6c2148e7b01ca)) (q (w 0x24344e3886d11b2 0x26f405e806f03d2 0x2f41b880d300da 0x158c14e406f9392) (w 0x22dc4da851303d2 0x3b407d85011de2 0x186c26f84d901fa 0x16cc4f486850d4e))) (q (q (w 0x21ac4c48e7b07fa 0x2f403689bd1332 0x34e46c82db121a 0x5446db847b0b29) (w 0x42408d841f0892 0x5344948397104a 0x26ac06984b506d6 0x1d5c4fc8a1313de)) (q (w 0x236476987510eb2 0x1b044e489c506e2 0x2f403689bd121a 0x34e0378941138e) (w 0x29644f185291c15 0xdc418b816b159a 0x26ac3aa88b703d2 0x1bc4a086990662)))) (q (q (q (w 0x2f44e3890d01a6 0x3232036c06d137a 0x20b46518c5b0f56 0x278c3b486dd0ef2) (w 0x3b4c16d87510eae 0x25c443588d91cf6 0x1a6448683311332 0x34c4e3806f1282)) (q (w 0x2f403683711312 0xdbc4ac406d9356 0x2122036c0bd00da 0xdac424406f86ca) (w 0x3b940058a5a817b 0x2ac0548017017a 0x1bc42840bd8146 0x19c5f5406f817a))) (q (q (w 0x34e23c8490817b 0x2112041c52f0105 0x365c3fb875b1a66 0x13c22440e580de) (w 0xdc441c411b80aa 0x9641b687f90052 0x53600b800d002a 0x1bc42282211c99)) (q (w 0x5400687df07fa 0x1b441f8597002e 0x54602a814d0fb6 0x46e42c84ab0235) (w 0x3584422415182a2 0x54443c416b8fbe 0x17742e7886c82a3 0x21e214ec05500a6))))) (q (q (q (q (w 0xa7408d414d829a 0x46e0a8814d107e 0x2a40518d6114b5 0x1ada0a8c8450156) (w 0x34a4422429d875e 0x5c0068015101e 0xb6e0378a6310ca 0x112c42283f71879)) (q (w 0x219416d85030952 0x54442c804f14c6 0x296c08d88710bc2 0x54605580a90146) (w 0x5460a8836f1071 0x543ef83fd0c59 0x21d442c8017001a 0x5400687f9108a))) (q (q (w 0x46c0a88871002e 0x1540278a6a8237 0x46e08d8151801a 0x46e08d814d107d) (w 0x14dc5418d0309b1 0xb6e1fe850b0d7e 0x194a18bc5b90839 0x16e420f43238b72)) (q (w 0xf0631f806c86cf 0x1b21e3c5cf00d9 0x174403643cb8b96 0xfce2dc857087cf) (w 0x1b212ac5b904a9 0x191403644098c72 0x107e324806c883b 0x1b2212c64100d9)))) (q (q (q (w 0x2a3403644198832 0x10b637b806c8853 0x1b2217cbb300d9 0x304c036443b982a) (w 0x117e622806c888b 0x1b2231cbc300d9 0x1f6c03644698b92 0x11b6425806c88d7)) (q (w 0x1b223cca8f00d9 0x24f4036447f926e 0x12165f7806c8907 0x1b2244c84d00d9) (w 0x16e471b44979b32 0x132e27d806c8943 0x1b226ec65b00d9 0x9d403644fb96ae))) (q (q (w 0xd361a6806c84eb 0x82a282c5b91cf5 0x3ab4036420b8b72 0xb1e163806c8a0f) (w 0xb7a036c22f00d9 0x16e4724422f8b72 0x154072846a85bf 0x343e184eb0fa6)) (q (w 0x338a28bc017002a 0x6ec406860f0d82 0x15842c685930a52 0x14c07284fb08ba) (w 0x1f0c27587d300aa 0x108408d80a30922 0x1fe428b801f060a 0x14e00b8015001a))))))) (q (q (q (q (q (q (w 0x14c072ca6b0925 0x543b98055009e 0x124a029c00d002e 0x46e3b9815102d6) (w 0x34029836f0ffa 0x14e0a68017002a 0x5c00a800d0235 0x5467358e9c8237)) (q (w 0x11429587f11b2d 0x203c037885310b6 0x5c006801500a6 0x216c022852a82d7) (w 0x5c029880f10a6 0x27d2022c00d002a 0x5446ad8b6f01da 0x1d7c3de873113a6))) (q (q (w 0x214c42d8305008a 0x14c407850b00de 0x11600b800d002a 0x11400f816b08d5) (w 0x1dcc02a8a630fa6 0x1740298bdb0ff2 0x46c3fe87f306de 0x296c00a800d002e)) (q (w 0x39405180ab0152 0x13c00b800d002a 0x7f2006c14d00aa 0x183c16d86810d0a) (w 0x14dc35f85df07fa 0x1a0c3448b3e802b 0x1165a686ae802f 0x1d644f18a13105a)))) (q (q (q (w 0x150c07d8017068a 0x190c1d986ba809f 0x1566ca84f880a7 0x1f7a037c0ef13d9) (w 0x24aa051c7fd0016 0x20648b88a30102 0x2764146808d0161 0x5e45988bd7058a)) (q (w 0x11d4240809502be 0x31aa046c00d071e 0x3405840a98826 0x2c60068dd88157) (w 0x2a5a072c00d076d 0x3456a411b801a 0x5460068be0829b 0x2a6a0b5c00d1769))) (q (q (w 0x345554179801a 0xb6e0068bae83fb 0x29d21dbc00d1725 0x34188445d801a) (w 0x12460068b308623 0x24ca18ac00d0629 0x342444493801a 0x5ee006817a8913)) (q (w 0x13b2082c00d0209 0x342e244eb801a 0x146006805089db 0x10209dc00d0275) (w 0x3409f4041801a 0xdf6006837c827f 0xb021d5c00d0755 0x340f842c1801a))))) (q (q (q (q (w 0x36006817283e3 0x5a20b9c29f0c51 0x5a600c829100f6 0x13ee00880191ad1) (w 0x34fc1dc80610db1 0x104c4fe86dd0f1e 0x44c08787510eae 0x30345a28b111756)) (q (w 0x165c197805d01ee 0x17a40484517847e 0x2bbc1dc8c270172 0x396c43786dd13de) (w 0x1741ab819f0942 0x2fd416c823f065e 0x236c4fc8bbb13fa 0xb3405c864a8943))) (q (q (w 0x2eec0cf8aef0772 0x8fc197805d06ae 0x1d4425087568173 0x27321dcc8db1a66) (w 0xdc44ad88990052 0x235a250c25906da 0xdb4741890b168e 0x2ba444a451b92ae)) (q (w 0x1843798c328a3b 0x14bc2a184d50f46 0x32ac3428b6f034a 0xbf40ec82f70b6e) (w 0x235c19785e11842 0x1b743a3836d1d06 0x255c3ac87571426 0x265c07b800b0a3a)))) (q (q (q (w 0x2254113860f12da 0x319c0748ad68a3b 0x297c58e40e98eb6 0x35546c0854504ee) (w 0xe7c1ce80e91066 0x1ae2074cded04fa 0x101405c427d82f2 0x14ae05883828a47)) (q (w 0x7f416e83b70789 0x1ad433787bb0372 0x102433745478d6e 0x153e1e086b48813) (w 0xa22adc00b1351 0x15e64e1857184b2 0x1ac21a2c6db0689 0x57c1be45838a86))) (q (q (w 0x161e1888491055a 0xcbc476819d0ebd 0x26cc21d809e833b 0x235c197809f9c82) (w 0x167c1b788948b3f 0x27bc4e088d7193a 0x6741978a230eae 0x27c44a459f91da)) (q (w 0xdb42cf409f865e 0xdc444a459f92ae 0x2be421645ad8af2 0x270c4df85ad11ae) (w 0x278c3bc859f037a 0xcbc47689c11446 0x6760ce8823046a 0x3384321817f14f5)))))) (q (q (q (q (q (w 0x37b20dec643029e 0x8642f08af306de 0x270447689bf0c2e 0x1d5c4f189ef105a) (w 0x23b41b888d71732 0x27bc28e89a88b3f 0x26fc2cf8a230eae 0x147619789c111da)) (q (w 0x15e42cfc36d12ad 0x327423c89c28af3 0x27bc1ca857911ae 0x22544e08a230eae) (w 0x16e61b88579865e 0x16ee07d854316f5 0x15e22dfc59708d5 0x135c23c45c386de))) (q (q (w 0xe5402e895717b6 0x2e643ab86dd0af2 0x135e2e185b911ae 0x11d623d84750895) (w 0x23b40ce84d70a39 0x11ee249816a833b 0x225426bc55b1d05 0xdac493451d833a)) (q (w 0x67628e819d0ab7 0x118420381bf0945 0x374c23d8092837f 0x6760ce890a88c3) (w 0xe9c1fa81910315 0x77a0c5c69915ee 0x16b42cf447b826a 0x18943118aea8947)))) (q (q (q (w 0x6741c882c10276 0x15e66e981f08a3b 0x1ed433f89ef0675 0xc6c18780aa8b3f) (w 0xc6e5ae8344861f 0xff420280b9058d 0xcbc096899710ce 0x345c25188d70442)) (q (w 0x27e44e086db0c02 0x1d5c4f786dd0ea2 0x235c3ac8a130442 0xb2421642c78946) (w 0xb1c2eb82c98782 0x1d444fc84a311ae 0xb1c1b78bda858f 0x35dc07d805d0a86))) (q (q (w 0xb1e4e0836b124e 0x13c3ac85a704ad 0x128c46b8221068e 0x26a407d89c10a86) (w 0x284c2ae89b284af 0xd1c1fb8759088a 0x235c27e8221187a 0x1cc416388950946)) (q (w 0x26a407d89c106b2 0x145c26b434584ae 0x265c4338ed50442 0xd664d484a311ae) (w 0x95c4d482c7112a 0x6402a4257868a 0xd6200cc41908d2 0x135c1a480190bae))))) (q (q (q (q (w 0x225412b8e331b82 0x26a425188d7058e 0x4fc57540559216 0x124a12bc19d0306) (w 0x44c66b89b3037a 0x2eec1ab83951386 0xc84507875113f2 0x235c11f805d033a)) (q (w 0x6f6485832f0946 0x2eec3af89dd0a35 0x24fc28e83e9072a 0xd9407b8927037a) (w 0x22d425188d71216 0x2c4ab8cbd0642 0xa7c02a89a9112a 0x3ae404f41bd833a))) (q (q (w 0xfa449380f7072a 0x128c46b83651216 0x2c4ab8cbd0642 0xa7c02a89a9112a) (w 0x26ca04fc1bd033a 0x249c2128743090a 0xd940dd849309fa 0x255c0de809f1216)) (q (w 0x26a425188950016 0x11e204fc055116a 0xdbc1e58bdb05ce 0xd6c1e241bd884a) (w 0xf041e586b708da 0x1740de8bdb058f 0x3af20dec36f1216 0x6f41b58927056e)))) (q (q (q (w 0x255c25188d706ea 0x39320dec90b06de 0x165c11085dd07fa 0x175c2918e4c856f) (w 0x27e41108597056e 0x34cc3ab86dd0ea2 0xdbc0288bda856f 0x1ec621890b00ba)) (q (w 0x27c0ce81bd127e 0x235a028c055116a 0x1444df84a3199e 0x270448583310d32) (w 0x10cc1b7895680ab 0x27e4e0805100aa 0x26cc6e084c11831 0x128c46b899710ce))) (q (q (w 0x27c44a80f718ae 0xd94493890b1352 0x1444df80551bda 0xfdc22240559382) (w 0x17841108acb13d2 0x27bc02a84fd0c1e 0x225462b87570dba 0x235c4e0890b013e)) (q (w 0x1444df89a90946 0x203c5de8e4e80ab 0xaec1c2816302ca 0x15449f807b056a) (w 0xaa4188409f833a 0xe40468256837b 0xe2c25182c1031a 0x67401e81bd012a)))))))) (q (q (q (q (q (w 0x3b5428b84968073 0x2acc2498927112a 0xe415a809f10c2 0x219c107890b0bc2) (w 0x26a425188d7132e 0x203c1e48051137e 0xe2c1d78bdf12c6 0x15449f89c3033a)) (q (w 0x124c2488c3a8073 0xaf204fc38b03b6 0x2eda12bc38b0622 0xe412b809f055e) (w 0x2f7c4b1880f012a 0x6744e1838b075e 0x1c22154c055127e 0xaa451480ab02be))) (q (q (w 0x25401c8257051a 0xebc5ef8963101e 0x24fc4e1819d0716 0x37042dd403980aa) (w 0xf24741836f065e 0x13044e08039116a 0x270c0f889a91366 0x674146831f1216)) (q (w 0x189a154c055127e 0x14402182c508fa 0x15449f82950716 0x1b6a021c2a9033a) (w 0x83c574860f0bc2 0x7e406380c30086 0x41444a8103015e 0x26fc25188d7176e)))) (q (q (q (w 0x150c4e1838b00a2 0x24fc0ce828d1352 0x22d448582a900aa 0xe2c5df89c10072) (w 0x15449f89c3033a 0x278c7518e828087 0x4140b888950e3a 0xf2407d8bb70376)) (q (w 0x26a401c88b50a86 0x5545df828d1382 0x203c38481670922 0xe2c1d78bdf0086) (w 0x67402a893f1386 0x156c44a40399216 0xe44ab89a90016 0x1b546aa8aa08087))) (q (q (w 0x28147598b4b1cd2 0x2c345b7405593ba 0x36ac1ed8693073e 0x3a402a87770e62) (w 0x2c722890b0086 0x26fc01c89571bda 0x25b443389a900a2 0x128c46b89c1132e)) (q (w 0x10e20783c68073 0x183c2f0822103bd 0x15610c8b2480a3 0x2be11085d703bd) (w 0x2462074c16517f9 0x3b4c46e41039bde 0x123c2de4105928a 0x1b0402841718916))))) (q (q (w 0x2c441b2891e833b 0x2c4a780f70916 0x7e41b688ce83f3 0x223c4c8800b129e) (w 0x253c005899083f3 0x5c46178b4a8553 0xdac2cb8221123e 0x5c62eb81f900ba)) (q (w 0xabe6998c2f17e9 0x7e40b88371119d 0x253c01489a282e3 0x9641b8836d111e) (w 0x3f3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(5,5704785945),(6,7121285480700766822549),(9,128657491853445),(10,563012082338537545),(11,37782916774056632907096084),(12,7933005275287042326630),(13,128657491853459),(14,128657491853475),(15,1080952980809744496),(20,140192094945305),(21,1059715363866708168012323954724),(24,140202431144086),(26,12885819456),(28,1835104),(29,1613965),(31,17046093864),(32,1148550408748621968),(33,11140907079),(34,940937193163728710173769506836),(39,37782916756040582982565917),(40,576529479363895337),(41,1148550411030372527),(42,316944084526682775836973858824),(45,995408225913012252),(46,974901),(49,1333127615128870950),(52,54503702640835042062978554688285376516),(53,9740205143287027277828),(54,1148550408681480294),(55,1387138925356883993),(56,11806492703664235733037),(61,102815948365981),(62,756688309946753156),(63,4058770141605404254249),(64,6936795488423919403036),(65,12544348970109601751060),(68,90673605782061409068417053),(70,547231461933678811951114969221),(72,33854018603800831694340102),(73,9408695264887715496092),(76,10920940895137580785672),(78,1400679964164415529),(79,58337570657902331346264204),(80,14942214005766452543494),(81,729666712316706881),(84,7261909810680061145029287881261091),(85,11678236816),(87,4722929492203607072809),(88,106115691405456),(92,28319894875150206604183701587982755738666244554756),(94,732891939128613175295111102489),(96,132504909881489),(103,869298094726373546),(105,1080978822956974221),(106,11437409201753074081823),(108,562193327265861663952377045139369488449555),(110,508963386298875949),(111,1080956273908129837),(112,11437445232199628939305),(114,842273747243344016),(116,986392784549552285),(121,465525886129820184426455963180521574744080),(124,6247175296520074595593909734342662),(129,1148548759413088310),(130,1387210951086800949),(131,849262534061875142826972987433),(134,65139108669730006770340270708363567123),(136,1085481872627466377),(140,6288235307460345269194200354848786),(141,846779545088639120),(142,122060220342419),(143,16174997628),(144,122060220588185),(145,15906594988),(146,3800358072197092548630),(147,819742003801809042),(148,10330573032681254363156),(149,529893348768813499840428384389),(151,17046896705),(152,1523770),(153,37782510923167361879220249),(154,14647012061240331747334),(155,4722929486155085160473),(156,11806492721257092874269),(157,7121285480700766822554),(158,34714098375614861224401835252000894991211515920388),(159,584378730055891841214181515404),(166,132504104607902),(167,140203706245335),(168,132503030833310),(171,31132238197547801583624217),(172,10404346509172259651611),(173,169328750534701),(174,47193313717680913458562447735689216018),(176,100062873436205),(180,981888085410554019),(181,9408924951217490362525),(183,841883854731547916005938503693),(184,6912860213),(185,16108068909),(187,1616851646834032708),(188,140200686117008),(189,72845344643623477803466892),(190,517282369375238859581440539372018961981446),(191,132507124736176),(192,108203214796076295335501894),(194,51678910642772820878224011584212615190),(195,66497819940298878983766068),(197,95792390545798822978253346716655119578046471025655814),(201,11342413848),(202,240182432473111279504160170009),(205,10330856773201741160456),(206,563012080190791721),(208,869298094726308013),(210,107605466460562917945614372),(212,855786745417277594),(213,7084410014100092207265),(214,1085498365570318481),(215,982944340424173133789904551940),(216,4722929483404561260564),(218,302093036697710023229577699350),(219,102762089264516543759458309),(222,7121285482900595450013),(223,29017319088586640263872516),(224,84628386437721347741392904),(226,1711438235534450780),(229,11585104749883287748634),(230,14020088508101597437981),(231,106390084321065884673318929),(234,18777495598732707710884511605890203654),(235,1947304459941199242945950717706246),(236,37782769200084799092760612),(239,4722929492203674181668),(248,1148536115432898704),(251,3456776132010745013923110694575492904293367812),(252,1384527),(253,486445388162023465),(254,140200551866512),(255,93701159931524692765384726),(258,124825206662251983023669283),(259,169328482099245),(260,37782916774040687840886804),(261,57430913249740347497693287),(262,486445388564701225),(264,5172484897581976183271150592647193),(265,8032775076166156768013487872507970),(269,89464680084042320296747013),(271,126941380519152061321445424),(274,31133049917330842047512584),(277,1391681011582730323),(279,9372031467465299009639),(281,3383639),(286,4612194981813686779945),(289,31435687178092720689545236),(290,10847144907794660253730),(291,85766269272089),(292,31132976130362243992027144),(293,111229993457179255739383856),(294,11437512780695071825939),(295,1144046259633397885),(296,819750800968704162),(297,105564458188854),(298,819750800968704103),(299,58337570657905630082474124),(301,130870942632534542138122281),(302,6916519578589406715916121169666054),(307,89464680084040121072099336),(310,3252549),(312,1387210952025743396),(314,1148550411970019430),(315,4237577170420660711682155383806012112672890886),(316,819723306264944699),(318,140202632290448),(323,871548477452536442068228374545),(329,1058441031329284259),(331,15827860408580403011604),(332,2150158270771006118239078185058310),(334,140203706032315),(338,4353823461293957480455),(340,12885549081),(343,495452587551006761),(344,3984960638516537376804),(347,255041340644394950117187321862),(348,4362502169),(351,3800358072197092548628),(352,584366036150313937223810293917),(353,90673421260580225223573545),(355,9408924950667667554406),(356,11438129876102898180149),(359,257521150064055970524324724756),(365,77076142290416910214611088),(367,1144045712696500327),(369,37782510914145868839231508),(370,4237315833064019527126321420898362420329840646),(372,4612235514212950319145),(374,3568293473951001783873481628482616606197129222),(378,31133049917342388060569641),(379,279807091831205613651263389708),(381,89464347776934416151093256),(387,8080642287069205569589),(389,980563363789814047049249210413),(390,122105640140007374858846224),(391,97318390276254),(394,132503030800542),(395,13423403111),(397,37782916828102025311191060),(401,1144045712696524903),(406,105560163295296),(413,13134644792563606298692),(422,9408924955614798553190),(423,8276163991409976885158448925786157),(424,13134644792562733621253),(431,558486489525461017),(432,1148550411969749165),(435,14362927207),(446,66498041364285305107202188),(447,77077138554231571273400472),(460,1391742585374982236),(465,11437512782895235981337),(466,193137991266184144307630505990),(467,316950433490412284369592270874),(469,3914970575181014553035995478212765),(475,140200551833744),(476,8855193821697546838069),(480,140203907735654),(483,13288915046),(485,15973269606),(488,1711436585126092892),(492,14020102025498287939675),(499,130855172620390),(503,1531307442095808565),(505,1080995317913337959),(506,38690238463185093508186144),(508,596749969461467362784718192773),(509,4722929475159163576361),(512,119988581132171368913592326),(515,11953868503918762827780),(516,1085497268340392038),(517,1144037465621479582),(518,13691822212),(521,179226167279687),(522,179227241021511),(523,3763523139640452431888),(524,118210990497894),(525,14362935495),(526,140203773485158),(527,140203772993638),(529,479174399717941774146602776945495844134981),(530,132507191599206),(531,309514329740854972841485434945),(532,118210990096486),(533,102266795630643),(534,140203907137638),(535,1148550410090709094),(540,29231460126353284001037765573573995962395544141830),(541,93699684025365060502609970),(543,14020102025497549643835),(545,11437445230550092947478),(546,732925490436223289398076448804),(553,316950432383517580598587072532),(554,17047232536),(558,12819243169),(559,89469291770092084235935780),(560,77077913200375332196540588),(561,1148550411969757286),(563,107598567396298148807090221),(565,140203907399782),(566,140203907080294),(570,121509793833096),(572,140203907334246),(573,8052433563082687043745164596232198),(575,132506923090022),(577,1085496717242605670),(578,130856313757798),(580,9408924955614798790758),(584,106114751766686),(585,106114550341789),(586,123616244075262640916799494),(587,140200685985894),(592,16107511920),(594,124826203092712476155461682),(595,12396716473473078755344),(606,819742003801809029),(607,128457260601557108140711977),(612,14647120165776485146642),(613,999917328266346598),(616,11363613230905243918389),(617,21270183535845799598320161641931808774),(622,1148550410560675942),(627,122606016749714),(629,1085497266528395422),(630,1148550408681275536),(634,999907978994434132),(637,12953346197),(642,109962437927015),(643,140203705950310),(650,12544213862120780636180),(651,141574580173754088311842112190673158610950),(655,15827869416879370706970),(661,869298094726135952),(674,14020102025498623320093),(675,1148550412104466624),(679,140203907596390),(681,2150175607069896720337866078683142),(683,11806492721257092816913),(684,8032096675049588280127517135863814),(686,12544348967910376710169),(695,1008928926708973726),(696,140199074471961),(697,1144036915530088606),(700,1148550410560610448),(701,93393098625440303915671572),(705,14020102025498287841309),(707,8117436689976502100125),(719,12581242475850884522052),(724,2596457946014932521491053295345714),(735,140203907399779),(748,316946806270231605254772359241),(754,111225344864155832655814697),(776,7971868421699069399618304646594596),(793,108203030288100962167349295),(794,1648379043718709294),(795,1648378493627318318),(806,8892326058905910648977),(808,1387137825308483604),(814,139653681987788),(828,1053962173263577112),(837,15938536383717355175986),(841,11806492730053185953839),(846,8276064954694311554513083642109972),(847,14757953772948514619450),(868,15089733908562725355524),(869,14499438098204019703812),(871,14647012050793696116740),(872,14794766178158820032578),(873,14610172612439680614406),(874,14020102025498623385677),(876,15089787958356128956422),(877,11400650846886532186148),(878,3481897),(879,93394242494713510052266004),(880,3547417),(884,3252489),(885,2760969),(887,3219725),(889,3350797),(893,14794640053176776130566),(896,14056968488198980911154),(898,3252503),(905,1711438235534573681),(906,3219739),(907,122515776477763327340115357399514867712006),(909,3350811),(911,3514653),(912,3481929),(913,12544200349672429494291),(915,3481969),(921,3449129),(922,2535603291982183773509575847911444),(924,3547433),(925,3219755),(929,3210116305033915269145),(931,3481901),(932,3547437),(937,2596457951153457591195980693536793),(941,3547445),(942,1032480683002407275170045272084),(947,3547447),(948,3383611),(953,756693807639068712),(959,3547457),(966,3252551),(971,3514697),(972,3514711),(973,14352044320389790793794),(974,14499618272979467206722),(975,887301495770448009),(977,15053020595190753755202),(989,132507124990097),(993,139648849559684),(995,1053962173263609884),(996,12544182333624451440660),(1006,3514721),(1015,108505815185863076356096048),(1017,89070240825396),(1020,864780198695960640),(1021,1053962173263822902),(1024,279798025256529416402686427142),(1026,1053962173263708200),(1027,12544200349122673451028),(1030,89070240825468),(1033,316950433490457340159290130482),(1034,12617996332616766644249),(1035,8191340761511590469789),(1036,65893984305373307922112576),(1039,128657491853396),(1041,1396149973036736550),(1042,1396149973036736534),(1045,756690502862282780),(1050,1080956277935153192),(1053,37726371519691933227391263385283316031883854266372),(1066,15237560108916996194354),(1093,14647012061241271173124),(1106,118780098020886115820675078),(1109,986394433817075869),(1111,15385147566806989709348),(1154,128657491853364),(1165,2548021),(1168,38690238350582458037477401),(1180,11806479210458210762777),(1201,855787295844049043),(1211,1711438235534450733),(1230,1080992568060772464),(1234,100067035119783),(1256,11806492730053186011181),(1257,846844682201284956692020650015),(1258,103366736637259346346434585),(1262,3416373),(1264,1711438235534458939),(1265,3449141),(1266,15772393628),(1267,2150158270771006118228631549427716),(1268,13134568226420125245481),(1269,3416405),(1270,169328482099220),(1271,3481957),(1272,2924853),(1273,554002134774226980),(1276,3383607),(1278,3383655),(1280,4058770141604397555753),(1282,3416445),(1283,3121473),(1287,169328750534676),(1289,3514709),(1290,3121461),(1291,37783433354950488090910740),(1294,109964115378216),(1297,169328347856941),(1300,8707732492637753811089),(1302,15237560108916392214578),(1304,15975560468005214674985),(1310,871548476862227118711416299549),(1311,11400664367031531667492),(1312,115154907121677145612157008),(1315,3763460089245669244944),(1319,2393542227302386202213211216969736),(1321,2548009),(1323,3449189),(1330,14020088513050138288157),(1334,3416421),(1335,34155733486843122430754833),(1336,3121453),(1343,936859236566245521),(1344,140203706032311),(1345,2596457951153642036120371067502665),(1347,3449173),(1348,1711438235534327867),(1349,14647039066893768007684),(1359,6085460710890110692861538700902412),(1361,3579051196402905620505),(1362,1711438235534327859),(1366,12544348970109400285204),(1368,316950432567971501190817284116),(1371,196266382737444),(1373,553999933335052324),(1375,99135754527523827993837585),(1379,1053962173935091798),(1380,117659959255191),(1381,13134644792563941679145),(1382,169328750534692),(1383,1582191373794443236556237485244420),(1389,316950432789363953623858864169),(1392,122060220391577),(1393,8892326058906380476592),(1395,193137688850243785514731831302),(1396,1387155418031357977),(1400,1711438235534458979),(1402,1396215947962236935),(1403,38690238400111058822291504),(1406,1387141124380270633),(1408,3514649),(1409,11437512782895236112425),(1410,14020102025498287939661),(1411,415961757322706005379592093700),(1414,237708063293524588113074257929),(1415,846786653983331405525146026057),(1416,3800344561398210437140),(1418,1711438235534368845),(1419,13134590746618426368036),(1420,1603340847884705865),(1421,2924841),(1422,14610298737421724516418),(1423,1582191373794258791636246970105860),(1424,1391671665062608932),(1429,17613853133046236291952358486117171206),(1430,14462598659850004201478),(1433,1612345297286537254),(1434,11437373172956055093273),(1435,1393950400484699764411160911033982307113762822),(1436,316950433490434827659516706864),(1437,3210116308882340356121),(1442,1387138925356941332),(1443,1387138925356982292),(1445,169328482099236),(1446,12544339963460102823956),(1449,102763306790158905553362969),(1453,12544222867120810532893),(1455,11806492703663564595232),(1456,38690238350583559293935645),(1457,11437512780696078565398),(1459,26598323611591230288461832),(1460,3984960620923009237033),(1463,10920981427534227120136),(1469,27808540860944495759736852),(1470,2941225),(1472,11806492703664705478697),(1474,911162558709718157058575507504),(1475,103370499912665271219404822),(1478,126035239624308497970798660),(1479,1582191373794258791633498526580740),(1480,169334790332466),(1482,846844688030451579284428832793),(1484,1387138925357015081),(1485,4612172464367923011620),(1486,7121294495598011400220),(1487,121509793833158),(1488,121510733471942),(1491,132505111232623),(1492,463042169349179571497212215443),(1493,257507548283359593711190442004),(1500,905319193217540233),(1509,756688303839027224),(1510,140203907702974),(1511,1058450378654703789),(1515,507612242114560930430376452229),(1518,13135468946345599344676),(1522,13135468948547038519332),(1530,1612349146650828841),(1532,1441214009675620369),(1534,855786745148711066),(1538,10256772556582583205911),(1539,89464347758918368374235141),(1540,89464679944432381115793433),(1541,84628386437713650757304337),(1542,25691703047370651400871958),(1544,123314344747336099095494722),(1547,13208400238161817026598),(1548,420603628787006256175701531918310716899334),(1549,1612345296145539113),(1550,13134550208724221894692),(1551,12544168821175697711129),(1552,13134590746619298521124),(1554,1603340847884378153),(1555,1603340847884443689),(1557,267426484172910318936398544964),(1563,1261056275853246471),(1564,881516069802133277053852786708),(1567,17113669695),(1568,4612127416274806808612),(1572,12544222869320035377172),(1573,1603343596932366372),(1574,9924807708507631837218),(1577,209460522270756),(1578,1860053724232704050),(1579,1387155418434150425),(1581,11806492703664504168489),(1582,1531272257522393108),(1584,102762716471831098466869268),(1586,195720318353475),(1590,15237830327094399754299),(1591,12618577296968697438233),(1592,1603340847951454243),(1596,128657491853436),(1600,421969742677092898114105378711087295365124),(1603,1531274456747122755),(1606,63140926257723473749746318571101880326),(1608,76770700660638330011238416),(1609,12544348970109601751108),(1611,126034354013955922254307333),(1614,1603350193733214249),(1615,29924234800717893378031620),(1616,140203907703006),(1618,97021019899524099196387376),(1619,126035239624311244400599060),(1620,106390194929469984315006999),(1621,1603340298195673129),(1622,396363501016621075),(1624,4722929482856751865924),(1625,2596457951153457591195981700079636),(1629,869298635421351964),(1632,28683330126454147512456834814838538996538088325138),(1633,14429421680),(1635,217903139613466025860607934472),(1636,169328347815956),(1637,1391682661991022651),(1638,12544200349672429264915),(1639,38690238463187841481850921),(1642,7121298993149721706653),(1643,8892199942721302167709),(1644,108207678930658481849253958),(1645,71947061700085864401974235575804469254),(1647,13134550208724221632517),(1650,421964591918609231565097876458729044574212),(1651,983017480915911197966488092676),(1652,508963386433052713),(1653,38690238400131952093601865),(1660,1387155418031472645),(1661,8855337936882267136025),(1662,17114194087),(1664,628905579811949209898700840990),(1666,37782510914158513357234201),(1667,11806492721257092988959),(1668,11806492721257092931615),(1671,886442141503232741825787453510),(1675,881516070503195144439139172372),(1678,93393688858179925933588505),(1682,89464679944430731848351769),(1683,2810165),(1684,29319661241959791401967641),(1689,169328482099241),(1690,111225898279995991730290733),(1691,316941969644422260778479255581),(1693,886400735498763035597200875593),(1694,3579060210200169848857),(1699,19608344260406572436250161416688418884),(1700,103367511432038939215175750),(1701,14315015690164528848900),(1702,1582216129874555527191914881269764),(1703,89464347812967062064930824),(1704,14832672900),(1706,1711438235534499947),(1709,10920981427534227120166),(1711,234973840262091569683185329389895085664624758602383364),(1712,382846104058011673),(1714,4612194954325560467464),(1721,3568293473951001783873481628482616606197153798),(1722,21270183473945170598315365130217791494),(1723,1387155418165714973),(1724,126033911292098154030465044),(1725,15384998937023700680772),(1726,13245176624473392693316),(1730,266421884743309765389869078470343937524476193867350020),(1731,8892335067754902659248),(1736,3800421132487614603289),(1737,1765463836863447070),(1739,13208332675371313324073),(1742,3210116305033915211784),(1743,14020912675081622560813),(1744,881516070650823141874752585748),(1745,208915800236139),(1746,1535756613347213332),(1750,83566440718357),(1752,131950053171265),(1755,13691822217),(1756,414379549934395411),(1758,234970917046957106232311787439121556788302328103043078),(1759,8043699253277296402579),(1762,7896071203610115440665),(1763,13208400243661858463782),(1767,1603350194404778020),(1769,140203907358895),(1774,15906414724),(1778,1076489516310028442),(1779,279802257419356886624773939270),(1780,1387137825644060692),(1781,17114579007),(1787,1603343596663513133),(1788,111225898279995991998603281),(1793,17046904872),(1794,1603338648190296100),(1795,11806492703664504234016),(1796,14020088508102336061532),(1799,56826413392396192471875724),(1800,3394597273062567460869),(1803,302093036697710027078204014633),(1804,23576857594766550171230217),(1806,65803276479368473629441959649234632710),(1807,76774906955189633609343124),(1811,60453005978409947709644825),(1812,38688024583651132856205353),(1813,13134644792564008910884),(1815,131954817966121),(1816,11400839995867630174216),(1824,11437373172956055117849),(1829,1080956273908154417),(1830,3837364157482155810852),(1832,130856246632614),(1833,475423985822573473003137908777),(1834,195720318050340),(1837,131952670539813),(1838,2393542236975084175330592359088136),(1840,94569274712101),(1843,9371846756102727606297),(1844,1711438235534319701),(1846,1396170314471628838),(1847,846786653429897556466059370521),(1848,1080981570527879280),(1849,12618036868861838139465),(1856,6346008753268895064089),(1867,819750800968704165),(1868,31435871645540055190446121),(1869,1148538315932745878),(1870,1531271707766628372),(1872,1531305792761405513),(1873,1387155418165714969),(1875,11341824024),(1880,11806492730053185740817),(1881,169330495365139),(1882,11806479219254303899689),(1885,13208400238713586335751),(1886,463904850171043881),(1887,89462281723582112904519697),(1888,11806492703663296061457),(1889,1391679362986172466),(1894,123315045777652445849600045),(1897,169328750534697),(1904,1603340845535617060),(1905,421969743184182849975524084990973204103172),(1907,1387155418031357981),(1908,1387155418031431685),(1909,983017481616946023962465419270),(1912,59152755405880320047005803218288558084),(1917,6085386449600359341903236829511696),(1918,3468379745757912539161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2186356 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27e4164819d1335 0x233c0b88d330ea2 0x253c4cf89a303f2 0xad61b5836f123e) (w 0xaee4c08d611321 0x35243e2875b168d 0x3dc00c89950a06 0x1234245805d1322)) (q (w 0x223c0fc88cf02e2 0xd9415d891f056a 0x7e446782b5111e 0x5c615a888f0552) (w 0xa720fcc419078d 0x5ae0b584930c86 0xe20f7c1ef0071 0x7a401c41ed83da))) (q (q (w 0xaa6254803883d3 0xe215ac54b0071 0x158c01c42bb895e 0xc462b08038857b) (w 0xe21a2c5670071 0x162c01c43598aca 0xdd625a803886b7 0xe2219c4b70071)) (q (w 0x12c401c44698976 0x12362a480388917 0xe2247c55f0071 0x78401c41e383c6) (w 0x7760ee803883c3 0xe20fac1f50071 0x165401c41f383e6 0x12a62c680388947)))) (q (q (q (w 0xe2257c58f0071 0x164c01c44b18b22 0x12d62ba856e8073 0x1532205c5750815) (w 0x184c23344b78aea 0x12ee3468b0e88cf 0x2f2230c3af08c1 0xbcc59540bd8bba)) (q (w 0x13f634c8cce89af 0xaa1d3c699074d 0x8640ec402b8c1e 0x146e3478e1683b3) (w 0x3ca0dac68f0369 0x1a3c77140f38d22 0x145e2eb85168a3b 0x9da291c1711ae9))) (q (q (w 0x109433942778d82 0x30aa2a4c0ab029a 0x240a2a5cde70d0a 0xdd433a417182e2) (w 0x156e15e8ca08a9b 0x157e25780cd0951 0xe22b0c4190881 0x1596219856383ea)) (q (w 0x23922b3c1e30155 0x2c22b7c87f0016 0x34743284575811e 0x248a2c5c2fd0432) (w 0x128a2c6c8a301f6 0x5c457343e587ca 0x16460b88ace8b1f 0x1b4a2c9c1711001))))) (q (q (q (q (w 0x5c458e459582e2 0x16b60b88b8e8b4f 0x2822dcc1711831 0x5c459640a182e2) (w 0x170e0b886fa8b77 0x1e8a2e2c1710db1 0x5c43ce45c782e2 0x172e0b886d08b93)) (q (w 0x18422e6c1710f35 0x5c441d45cf82e2 0x179e0b88c808ba3 0x1a720ebc17103ad) (w 0x5c426945eb82e2 0xe960b883a489a7 0x35ca2fac1711981 0x5c46a645f782e2))) (q (q (w 0x17f60b88b1e8bf7 0x36f2301c171166d 0x5c4608460582e2 0x18560b88d5e8c23) (w 0x125230fc1711c39 0x5c4672449582e2 0x18a60b88c9e8c43 0xbb2316c1711c31)) (q (w 0x5c407c42ed82e2 0x18c60b88b0c81f3 0x336a26bc17109ad 0x5c428e463982e2) (w 0x18f60b88ef08a3b 0x279a31fc1711919 0x5c4766464182e2 0x19260b88d848c8b)))) (q (q (q (w 0x9da0bec17102f9 0x5c40fb427782e2 0x7560b881d483ef 0x972185c1710615) (w 0x5c409e425d82e2 0x10e60b88438827b 0xd3a172c17105c9 0x5c428b434f82e2)) (q (w 0x2e60b880b88a2f 0xada0c5c1710315 0x5c414c42b782e2 0x5c60b882128533) (w 0xe840ebc0b703ad 0x15ec59a87431b3a 0xd043a889f90746 0x2e12109c05d0662))) (q (q (w 0x9b42d343418d8a 0x3bc2c5426d880e 0x7d40f185488743 0x11245cf8db6880f) (w 0x106420385610946 0x3bc483454986ea 0x20b457885b48ac3 0x2d2c3ab89e313de)) (q (w 0x192e15e86b88b17 0x193e3128623103d 0x12c2329c699142d 0x207c33581f50902) (w 0x1ae465086b502f2 0xdb450088d28caf 0x19cc491862f0782 0x534055846906ca)))))) (q (q (q (q (q (w 0x18040918657068a 0x19d232bcdd3053e 0x534055865988d2 0xca432c465b868a) (w 0x196632d86b902f2 0x1ad40bc866b0ac5 0x158e6e986590d72 0xc44327865711d1)) (q (w 0x158e6e986590ac6 0x14f4296853b0c09 0xddc357810b05a2 0x20b41d183551046) (w 0x1d444f189f90ed2 0x248c21582710d32 0xe541d783b11276 0x9c602e885f12ca))) (q (q (w 0x11e435b862f055d 0xd94491836d11a6 0x26bc110827085a3 0x22442b1866f0c02) (w 0x2cc1b688d306de 0x9c616881790652 0x9c431782af0781 0x234c16883b11246)) (q (w 0x9c64d8890706da 0xb461c681ef07d1 0x1104224822f0f3d 0x11a401c422f86ea) (w 0x78c0fa80aa8ac7 0x193e0a886708c0b 0x3ad430785e11949 0x189a32bc6c1060a)))) (q (q (q (w 0x19d222bc45708b6 0xe6c6834627863a 0x9ac5be8b328cb3 0x14c2b380388cb7) (w 0x14e1ba82bd0aca 0x78e0f183590071 0x159e0ed83ad07d1 0x197e2a7846d0969)) (q (w 0x2c12333c0b10701 0x7b405546458c8a 0x19be09483a48cd7 0x142338c19d12a5) (w 0xaf427946778d7e 0x19f661f8ebc8cf7 0x241c49189b1055e 0xdfe5d0837e8d3b))) (q (q (w 0x11ce2248473088d 0x2b3227cc4f91375 0x1f0a070c0e11236 0xc2a351c10101fe) (w 0x3acc77546a599ce 0x1b361ba8ae28d8f 0x99a368c3750945 0x1745b1426780c2)) (q (w 0x1b5e11381de8da7 0x26ea111c223180d 0x1d4a36cc529100e 0x884307802b052e) (w 0xae286853701ee 0x1d4c3418da51699 0xa5e286853701ee 0x254371c9630f85))))) (q (q (q (q (w 0x1b8a372c07b058a 0x1b8e03d8183007a 0x1ec0b1808d0f85 0x3a6074865c811b) (w 0xe2c0de82c10dc5 0x594046865c837b 0xe1415981bc811b 0x13da0dec08d0716)) (q (w 0x102c27b42b38a42 0x26ec159865d056a 0x2d143a889f91c82 0x1f0c07f80db113a) (w 0x60c071803d1226 0xeb41d4808f125e 0x83c0de83950162 0x23409d807b0716))) (q (q (w 0xad435f802a81b7 0xc6446f8321139a 0xe2c51480b10dca 0x244c351889d01d2) (w 0x1b941c282ad0306 0xe2c06d8a290162 0x4ec4d889cf00f6 0x1d7c2f340db811a)) (q (w 0x2c411080b31af2 0xdb466b88df072a 0x1744be84571c22 0x1434455892f065e) (w 0x38c3518913113a 0x4ec4d8852900f6 0x120432e848d011a 0x15d40c140e981b6)))) (q (q (q (w 0x197429080e9102e 0x23409d80db0902 0xac4d8408d8716 0x244c46f89cf0d7e) (w 0x19740bd822d139a 0x594146809f0f86 0x124c0ba889d02c6 0x79c09d81ef034e)) (q (w 0x23403d838b1c3e 0x11dc06880aa8057 0x2f5c01982c5051a 0x58c0af87c3007a) (w 0xce03d80970312 0x5941be808f0a55 0xac00680330cba 0x361c5808d0b0e))) (q (q (w 0x145c1e581a11d2d 0x33c49788771ac2 0xe2c09f820f0bf2 0x95c11688df1226) (w 0x36fc3e18295012a 0x1ec006845908b6 0x34ca006c4551362 0x100c320402b8db6)) (q (w 0x1aa433f85af19be 0x2a2019c1c518e2 0x43c2ca85910f1a 0x18dc331403d8226) (w 0x27e204865c811b 0x87464e8b1b0179 0x2f630e86d68153 0xcfc5ee840102e1))))))) (q (q (q (q (q (q (w 0x18244ee8a6d140a 0x54404f40cf83be 0x128c24783590576 0x75c0a1409f895e) (w 0xc0c04c40db8282 0x2fc2c040e980ca 0x108c07940bf8b0a 0x2fe05f84c109b2)) (q (w 0x3ce263811509d1 0x43e11a81090da5 0x2ea209dc1f90996 0x7f41de83bf03ca) (w 0x4fe1c780ff12c6 0x50617f82f10b29 0xe20b8c4330945 0x5ee0f981758866))) (q (q (w 0xedc0fe82eb0355 0x2aa0d3c6b50d72 0x50430f41ab8866 0x2814363830a8283) (w 0x7cc0f080aa837b 0x165c2ea8c1c83af 0x7962e48d9283c3 0x36820f3c7c90a2a)) (q (w 0x1d643ab8a1313de 0x182430d829884af 0xab61138242852b 0x238c4708841056d) (w 0xb22159c87f06d6 0x23d4162c75113f2 0xdac47182b31a66 0x21fc1b888bf11c2)))) (q (q (q (w 0x2382159c8f111d2 0x23cc1b888bf033a 0xbc41b788e485e3 0x35f2159c87f0566) (w 0x18bc6a385bd0aee 0x41c73985510d6a 0x4b42b788e8820f 0x145c47442f18566)) (q (w 0xbfe73082b31082 0x8d41198b87078d 0x44c5a38c0d0ea2 0x23ac260850301ee) (w 0x4b400c88e91cc2 0x17447188bf0566 0x238c17f88be8617 0xd9447088e70616))) (q (q (w 0xacc74082f106da 0xbc4470836d117e 0x143412e8b528567 0x82e1dd820a85e3) (w 0x318201dc03b0895 0x44c36942ff8a7e 0x94017826e8617 0x1a5434b85a6805f)) (q (w 0x67e0cf859284df 0x4f636a8d550279 0x3e218cc2bd0835 0x18e47588693073e) (w 0xa1a07cc75b0efe 0xe7c1aa428783a6 0x7f21c2cca906fb 0xd140d543a982f6))))) (q (q (q (q (w 0x6ae30284af0946 0xeb629281b30969 0xaf4325856502f1 0xd5e2fe83568803) (w 0x16da204cc490c81 0x8d4369440b844e 0x26b2211c113078e 0x774335445784e2)) (q (w 0x1ffc2aa85c888b3 0x16f416b86350122 0x2462cb8ebb182e 0x74e0e181d30b75) (w 0x1a625386eb00d1 0x220223bc0ef1991 0x1206483836f1546 0x11e466b80a90565))) (q (q (w 0xeac1498904894f 0x242410780c106fe 0x364412a82490566 0x23dc21083170152) (w 0x5ac460888100ce 0x31427d818c8153 0x19cc0bf8251096e 0xf04216841b029e)) (q (w 0xed41ef80a908d6 0x124c25383dd02f2 0x5448784211ba6 0xd9447b8911120e) (w 0x1204450836f1102 0xca054c36d1182 0x29b45028ccd07b2 0x1cd2019c53713d6)))) (q (q (q (w 0x1a0c19c878b114a 0x1ef44ea8b95082a 0x140c35f80330ebe 0xce30785e10982) (w 0xb42124c56504f9 0x4c422583af0192 0x136445081f707ee 0x27ac64b855d199a)) (q (w 0x1f143de80b30ece 0xd141ad88150156 0x6ac29482490aa2 0x1a4408985e10066) (w 0x242424b85030982 0x24444898019120e 0x243c48088fd1086 0xdbc440836511ee))) (q (q (w 0x1aba019c36d1182 0x210c66686cf04de 0x325c50289eb11fa 0x29b42d7840318e2) (w 0x2ce2ed860f0b2e 0x29c05681ef05b5 0x150c0d588a11976 0x7de15985290a6e)) (q (w 0x7fa12ac3950885 0x99c111862f007a 0x1fc43988bf50c66 0x176c11f868f0ebe) (w 0x1004484403d8b2e 0x244c059850d0a06 0x7de0fb89128167 0x7dc059803d1225)))))) (q (q (q (q (q (w 0x220448088fd1086 0xd9447b8ce906de 0x243c1b688c10066 0x1222019c911120e) (w 0xcdc0da847907be 0x374c0b588f90d32 0x130409989131142 0x42412a403d8226)) (q (w 0x24142b480310d72 0xacc3fb80c10ece 0x17e43178a0117ea 0x12e433a86730c02) (w 0x244c6e981f10652 0x220401e89090032 0x23dc1b688c106de 0xcc483891106ca))) (q (q (w 0xe2c0d040319202 0x153433985f90646 0x2aa01ec3750642 0x6ac1a283110c9a) (w 0xc44898dd30492 0x942018c9010066 0xd9c6a8847f0022 0x11d4224844b120a)) (q (w 0xaf41a283111772 0x244c0eb80390946 0x2c440836b06e2 0xdd401888fb120e) (w 0xb7435b40339202 0xcc059c6430ce6 0xce489890106ea 0x18bc20f87ef17e9)))) (q (q (q (w 0x6862f083bd0d6e 0x2ac482847502e1 0x75c1a283111772 0x6d61d486b882e3) (w 0x27946a8800f0255 0x2ac21984a30896 0xaf41a281711772 0x4c40d081d7036a)) (q (w 0x392c360860f15ee 0x24444898033121e 0x23dc48083711182 0x241c005888106d6) (w 0x5da019c03111f6 0x10641fb8c1b0b2e 0x4ae224844b081e 0xc1409584990c05))) (q (q (w 0x244447e88430bc2 0xdac47b83711182 0x2c44080770066 0x240401888fb120e) (w 0x120c2eb812a82e3 0x23040b8890f0972 0x1dc1b588f706e2 0x23ec483800b1102)) (q (w 0x1eea095c9010062 0x1804307890f0c76 0x244c05284b50256 0x4ae22d80331222) (w 0x2ac35b81b31bc9 0x4ae489812b03fa 0x12ac0b8c2ab0ce9 0x183c30e890f0566))))) (q (q (q (q (w 0x2fd402141778c02 0x209c11989fd1a92 0x13fc4d281770d62 0xe241c189050d22) (w 0x6cc2b5862f1212 0x7f405586b70ada 0x154429b88f71182 0x392c2f086608087)) (q (w 0x1c9c5fa8479121e 0x1ac4413882f13fa 0x12e40b841779182 0x183c30e890f0566) (w 0xaca0b8c1770c02 0xfcc1fb80c11d32 0x12b40fc844b0bae 0xe0c2928905096a))) (q (q (w 0x23dc46089a502e2 0x5c631780a50d86 0x243c060c0c10565 0x5dc482860f0c3a) (w 0x18bc0b883890a4a 0x5c636188f70d6e 0x19cc23e81510c55 0x29425c87bb0896)) (q (w 0x38245038eb482ef 0x1acc0bb890f0c1e 0x10c03b8171072a 0xdc446089130256) (w 0x2c440836b1202 0xcc36189070a6e 0x10e01888fb1222 0xdc44608657121d)))) (q (q (q (w 0x2c4408deb1222 0x10c35a862f120e 0x4ae01888fb1226 0xd9c27b8a310fed) (w 0x12e41e0844917ea 0x18bc0fe80770256 0x10c35a86b91bd6 0x24041b888c11226)) (q (w 0x2c440836b11ee 0x10e01888fb120e 0xf5448782ef0911 0x10fc419877f1d6a) (w 0x10c47c839715b6 0x24041b888c11226 0x2c440836b11ee 0xcc36189070a6e))) (q (q (w 0x10e01888fb1222 0x10b42768adb11f1 0x2bdc0d081308257 0x4ac4878e4b0c1e) (w 0x10c05380ad19fa 0x23dc01985370d86 0x244c1b8836b1182 0x241c00588811222)) (q (w 0xe02018c03111f6 0x1a4405f4033877a 0x75c24c84a28087 0x1ac41a086690a52) (w 0x4c45028727077a 0x3ad457b87770ef6 0xc475388c11c96 0x19544898395025a)))))))) (q (q (q (q (q (q (q (w 0x35c26440bf8d82 0x142c1fe842681af 0x10404a83f88257 0x1ec1c7813f0fe6) (w 0xe545c088c0827f 0x187467584791d4e 0x22840dd813f0566 0x1ddc3ec8a3d0b0a)) (q (w 0x1b0c1fe812d171a 0x54487850b0a6e 0x241c489812b0932 0xdc4460412b9222) (w 0x23e434c84d3027f 0x241c36188fd1086 0x35f42de41719222 0x13cc48484110982))) (q (q (w 0xc5c2cb868f0c5e 0x15442a786b50baa 0x142c48781710256 0x244421080150a6e) (w 0xc4489890707fa 0x7f40eb85628257 0x35ea0b8c6b9077a 0x12ec25187bd0a52)) (q (w 0x1404235846903e6 0x242420d84ed0982 0x5c42a882bd068a 0x5c648380310842) (w 0xff426c859f1505 0x18a20bbc5010982 0x10f419d85b7004e 0x8cc39089ef01e6)))) (q (q (q (w 0x183c2ef87af0f6a 0x29b419d40278d22 0x19a459c88090cfe 0x38c0c382b30602) (w 0x128c24c80271d3a 0x183c2ef83fd1086 0x14fc29785290a02 0x1b040bb85431142)) (q (w 0x5dc2a188a103d2 0x2fc32540278d82 0x7a445040bf9226 0x14a42a18551095e) (w 0x2fc4848177004e 0x243c2ef860f0d82 0x241c1fe891102e2 0x9e09580311226))) (q (q (w 0x20cc3bf8eb5027d 0xe5c34c86c10e26 0xb1c173842c817f 0x146c09f417188f2) (w 0xc5c33d89090982 0xe5c05f890f02e2 0x9c47c8699066e 0x10841e489130256)) (q (w 0x9e01889071222 0x23ea05fc529095d 0xdac47b802706de 0x4ae1c582b2804f) (w 0x165c208868d020d 0x41e26083fd0bc6 0xc5c6c8867b1211 0x23dc01884211102))))) (q (q (q (q (w 0xc6435a413f86ca 0xaca0c3c3c108d6 0x4fc47d41a18642 0x61c44089070016) (w 0x23ea09fc0310842 0x4fc460802906da 0x2c47d413f9102 0xc409f89070152)) (q (w 0x23ea09fc0271102 0x126425841bb8572 0x1e5c274843d0aa2 0x19243f187eb0466) (w 0x130426c85290a7e 0x1a1c1ab41f787fa 0x10f419d8197093e 0x1c844f784e9028a))) (q (q (w 0x1ee43da82330dc2 0x22840f781f70f5e 0x331c07a80e701e2 0x130447e884300ce) (w 0xff42ef86910226 0x39c29f8628828b 0x1364649833b01ea 0x13044f58a6d1d3a)) (q (w 0xd940dd40e787fa 0x39c3af814481eb 0x24442848843002a 0x3d447b836d1182) (w 0xc40dd813f121e 0x183c2a540e7920e 0x19ec20785df07fa 0xe429484991222)))) (q (q (q (w 0x1ae40bc81f50abe 0x243c15e89070a1e 0x242401881bb027e 0x6ec01880a901ce) (w 0x27f46878e728063 0x2a634684110466 0x9e01880271101 0x75c01c40319226)) (q (w 0x16e02d8c7881cf 0x315a07ac02910f9 0x43c1e3413f8eb6 0x269a087c4190852) (w 0xb920a2c8930016 0x1d1c4168a9f12ee 0x8c1a3875713c6 0x1b0c0018001004a))) (q (q (w 0x3b0c1724003808e 0x17456686990662 0x17ec54f41978d86 0x16ec39d8009089a) (w 0x1a5c32285f68377 0x163c0dd81f5869e 0x125409c8977032e 0x11c2dd873b0006)) (q (w 0x1b0c1ea83db0386 0x2d2c566858e832f 0x11c10c83d50eae 0x155c17c83db0386) (w 0x20b40cb41f78d86 0x222c19f819793c6 0x1d1c39d80030376 0x8640fb85bb0b2a)))))) (q (q (q (q (q (w 0x70c2ab83d50272 0x11c17c86c307b6 0x173434b834e8007 0x24641b588888377) (w 0x222c62981ba83ff 0x1bc437686f303fe 0x8c238860d0116 0x8643a382a10546)) (q (w 0x259432041bb808e 0x2a94296853b0a6e 0xcfc01283350666 0x20bc3ab89770ca2) (w 0x86403882d30376 0x24e42ab83d50272 0x9602382f90d86 0xc3a381971599))) (q (q (w 0x86417c802503ee 0x163a001c6c30aae 0xc5cc82690096 0x1ce43ad8afd0432) (w 0xf6c0e1855707aa 0x9617c877f0d86 0x4e6361897703e9 0x39720cbc42d1315)) (q (w 0x6ee08980f70a06 0x1a6462085a10d5d 0x12bc0da85290262 0xe547148db103ae) (w 0x2d2c4f1882d0d72 0x128a0dac5e11396 0x26745dc82a908ea 0x13fc0eb8311068a)))) (q (q (q (w 0x8cc0da85511a92 0xdbc01a8b4b0ea2 0x39c426081bb1132 0x103c20e841f136e) (w 0xf2c0fc8031135a 0xd240cb842d078e 0x98c130825f046a 0x65e2f185e1047e)) (q (w 0x9ba0dac3110491 0x332c56641bb8d9e 0x7de6c3803883eb 0x18fa0ffc19708a9) (w 0x12c36185571a12 0x101426f42238476 0x22f40e480fb0c42 0x63c1a582b507a6))) (q (q (w 0x15cc29484ef0cba 0xe425185510a42 0x1304111837503ae 0x263c20781f91376) (w 0x10942f183c71362 0x284c3bc882d0796 0x1d644f189f90466 0xcbc4e78b4b0ea2)) (q (w 0x25f444e803100ba 0x195423f81ff006a 0x65c130825f046a 0x17844e641c9847e) (w 0xd20e4c1c9032e 0x65c2f081f9825e 0x10da0ffc1c9025a 0x263c0db83ff0afa))))) (q (q (q (q (w 0x26ec20b85ad0032 0x70460581470286 0xd2412c850d0af6 0x4b4131823f0476) (w 0x65c4d8897d0392 0x1d6450987971602 0xe463789ba8287 0x263c1ba8549080e)) (q (w 0x50c2f085e3139a 0x3dc5a287510466 0x65c12f823f1362 0x50e01881ff0392) (w 0x39a02dc48d00b5 0x12e453f40e786ea 0x6de2078cd8828f 0xab20e0c6c51a6d))) (q (q (w 0x1b0c21f41c98662 0x88e05487e283ff 0xdd420342499632 0x97e1ba83e484ab) (w 0x98e23389f102b5 0x224a124c5970491 0xb542c742678cf6 0xa4e17e8d3484fb)) (q (w 0x2e2050c0a10619 0x1d9c39c8b47005e 0x2fd411087f70eb6 0x124466a402f847e) (w 0xfb41f885c08557 0x3560d180d4855b 0x68e16b82d91045 0x13a146c28d0565)))) (q (q (q (w 0xdbc4ad404f8c3a 0xb1e07687168573 0xb4626c80a90f5d 0x2c640e284650121) (w 0x20b47398abf086a 0x8cc4fe872113de 0x13643d787b5150e 0x130429b83fd0baa)) (q (w 0x3932048c41109fe 0x36e46758cb1052a 0x165c1fe850b0a6e 0xa5617583f2838b) (w 0xe4a16bc06105f5 0xe3c15942db853e 0xb961c882b285bb 0xaca173c31f0565))) (q (q (w 0x8b415942fb863a 0xc3631282b2845b 0xaca18cc6230565 0xa7c14d4097812e) (w 0xc7614f832a8537 0xaca148c2910565 0xc4c1594095812a 0xa3e14782b28627)) (q (w 0xaca047c08f0565 0x2f3c15940e581ca 0x5460a882b2863f 0xaca190c4910565) (w 0x28a4159432b9032 0x1ee03d82b28667 0x48a19ace0f0565 0x2ff41594123853e))))))) (q (q (q (q (q (q (w 0x24e14f80928673 0xaca160c2c10565 0xc3c159433b86c2 0x6a60d482b2861f) (w 0x11820b4c1690565 0x27c159429f853e 0xd0631382b2813f 0xaca1a7c64f0565)) (q (w 0xf4159400d801a 0xaae15582b2807b 0xb42159c3fd059d 0xb3e260859707fa) (w 0x6e00d80130145 0x245c491800b1105 0x24634680908147 0xb4662a87af190d))) (q (q (w 0x3ae26280eb09b5 0x236a00dc01d0035 0x644db43578942 0x22641788cfb06b7) (w 0xee41a4886f06ae 0xd422b836f0942 0xd8635f890f0d86 0xd8449583650069)) (q (w 0x15e21b0c6c30d7e 0x249400c84bf0972 0x1d643ab8a1316a6 0x4b46b08ae9123a) (w 0x220a1bfc8c30442 0xd422b837f06de 0xd9401a836d125e 0xd3420d437f806a)))) (q (q (q (w 0xf040bf434d88d6 0x5ac566813082ff 0x3ec3f6887b0eb6 0x2f2c44682bf03c2) (w 0x20c14c416b90fa 0x95c50986090c36 0x32b44f682430eb2 0x143c1fe883d1192)) (q (w 0x90e07b832f1ac2 0x13414cc2210a2d 0x19d2026c0f71622 0x12e44f686810732) (w 0x14dc6e981f116f6 0x233402988dd0a1a 0xb12029c0f7065e 0x3dc0298b47009a))) (q (q (w 0xb8c46e42bf84e2 0x2014098855b0632 0x118c0bf829d029e 0x90c08f42e38782) (w 0x358417185970baa 0x9c13880f7057e 0x5ae210816a8487 0x27a418c89f115f9)) (q (w 0x53c30086790262 0xf04231817f053a 0x9c42f183fd02d6 0x53e121887d004e) (w 0x7c401784b9174d 0x223426e85d71ba6 0x90c41b887d029e 0x8420a7c36f004e))))) (q (q (q (q (w 0x5fe21085050b2e 0x5fc1ca81851c81 0x104402e81130a12 0x5fe21085050b2e) (w 0x21f20c2c22303c1 0x11ac46a817f06de 0x230a0bfc4210836 0xdb40bf81f186ca)) (q (w 0x5ac07b81c882ff 0x4c41e085970a0a 0xf8c2b6829f0d76 0x53c1ef814d0342) (w 0x9c41fe836d0842 0x3584441416b86de 0xdbc138816b1186 0x115a0b5c36d06ca))) (q (q (w 0x195444181c99ac2 0xdbc1b2816b02fe 0x5fc32a81c88423 0x56c05041c982d6) (w 0xb34032875b074a 0x196c11281170fee 0x7244498d9705ea 0xcbc11f81250092)) (q (w 0xf2432a836f0422 0x5fc23585e30442 0x9c210816b0836 0x195414c845680cb) (w 0x24741b7888d10ae 0x2860138a8100ca 0x964050814f0699 0xed40a681ad123a)))) (q (q (q (w 0x19454086b702f2 0x5340d68065143a 0x28635b8179076a 0xdbc446830b004d) (w 0x8fc3178985013a 0xf040328365123a 0xd9448e814f0142 0xba04ec25900ca)) (q (w 0x53e2eb804d106e 0x5ae0d581b50d99 0x53c0bfc37f1259 0x18bc03283c90caa) (w 0x19540bf41ab8782 0x5fe01383650792 0x9c40b581ab004d 0x374c04e836f06ca))) (q (q (w 0xbc446e409d8142 0x20f443e805311aa 0x1941b2836d1186 0x374c0b5836f013a) (w 0x27450e8271004e 0x34f443e405380ca 0x5fc0a7809d91aa 0xc941e0862f00ca)) (q (w 0x53435c83450af2 0x284029832902f2 0x14e013827106de 0x222c218855909c9) (w 0x1e6419f85b30d12 0x182402f875b14da 0x1fd418182f30c36 0xac411287f70fe2)))))) (q (q (q (q (q (w 0x165c02e8b330cb6 0x20f202fc4110442 0x10d2032c83706e2 0x11bc3c88abf00d2) (w 0x104416780a90492 0x17541fe85970a02 0x17540c280290452 0x14c01a80270b2e)) (q (w 0x19ec46a40698caa 0xc5c034826706e2 0x195402980350052 0x2861b888d280d3) (w 0xd401480691122 0x1a60c3865500a6 0x1a446683711119 0x195402980350052))) (q (q (w 0x175c33e802e80d3 0x1a40138857123a 0x53e0c3836b025a 0x5ae491858d0565) (w 0x3af449287fb056a 0xaf42ee85970442 0x5e61ca84a30072 0x75c22e82eb0ce5)) (q (w 0xdac034802702f2 0x1fea0bcc14f030e 0x9c0bc82bb1d7a 0xe540c3836b00d2) (w 0x1a74054892482f3 0x165c7698ebd0ea2 0x11a40fe81310bba 0x1ad432181d70072)))) (q (q (q (w 0x2a61ca83070622 0x5e431d83190a8d 0x61c0a783170152 0x1a4013805306d6) (w 0x5860b081fa8153 0x128c29482e91259 0x10ac0fe81f308d2 0x3af405481610d06)) (q (w 0x1a40c3836b004e 0x5ac49240a9872a 0x165c2ee82b5055e 0xabc3fd41618442) (w 0x2ac23484a302c2 0x190c188834503ae 0x192c35b86b90c5e 0x61c0a780a9179a))) (q (q (w 0x2a6034802706d6 0x53e446800b1305 0x14c0548655006a 0x224c07788b282c3) (w 0x1d6c2de83470822 0x16cc3f187ed13fa 0x1164061848707ee 0x30e2cb805d0946)) (q (w 0x304049c2db0125 0x1ae41a280ab056a 0x30602986b70c86 0x30c22c80930619) (w 0x175c11080c10946 0x190c05584690c5e 0x1adc35c834502c2 0x9c03480a90c96))))) (q (q (q (q (w 0x1ae4188801b00a6 0x14c01a80a9179a 0x10444d340938caa 0x27f44f785bd03c2) (w 0x4c476987510eae 0x1adc31781610126 0x165c11085d70c96 0x24e034802700ba)) (q (w 0x13d4060c5dd1a75 0x55c1a7862f0d66 0x1740a781e11122 0x18041108597062e) (w 0x27bc3a889fd041a 0xedc2348ed30eae 0xd741e183bb0262 0x61c049825906e6))) (q (q (w 0xd401380690152 0x1032034c65500a6 0x44251814708ea 0x11741e284ed1772) (w 0x10bc2368cfd04a2 0x14c1e083cb08f2 0x1a41b5837106ea 0x112415e83668023)) (q (w 0x39a03bc07702f6 0x4403b80ab068a 0x4603483750166 0x2ac1a281a70071) (w 0x3c1ae812680ef 0x112c6ee836709ee 0x1174063854d0892 0x442a786b90072)))) (q (q (q (w 0xdd40598077014a 0x10ba007c05300d2 0x31c065844906ce 0xd9c1e085068127) (w 0xc9c06483730892 0xc4404984a315c6 0x4403b800f057a 0x14c03483750166)) (q (w 0x197c0918150801f 0xf04242842f04ea 0x27745028d9e8023 0xe54034c3d50eee) (w 0x2ba03bc6c30d6e 0xba054c0f50c3a 0x217c46989230bae 0xdac0a980e31562))) (q (q (w 0x1dc31780a9025a 0x13c41fb8cc30d86 0x89c224844b06ce 0xbbc19381510192) (w 0x108432a8053006a 0x3c0528011004e 0x11040398ddc805f 0x1e407a40738892)) (q (w 0x1de05280a71772 0x1da01dc03b01a1 0x1cc207803b00fe 0x19cc33a862f0c02) (w 0x19540298035005e 0x3c0528011004e 0x11f431d8012805f 0x19cc33a85691bba))))))))) (q (q (q (q (q (q (q (q (w 0x31c06580930896 0x52c25e402f805e 0x29433a803b1bba 0x1a40a8403b8896) (w 0xd74361803b05de 0x11241b384f71986 0x9c32a8053006a 0xe5400780a50022)) (q (w 0x4c201dc02f0d72 0x19d41dd8601041a 0x1e4064807706e6 0xbc35c803b1772) (w 0x14c01a80270022 0x294053800f0caa 0x226c0ff88908023 0x226c00589ae805f))) (q (q (w 0x1a60778ca68077 0x22c40728ed30261 0x24e43bb89dd00d2 0x2b32034c6c30016) (w 0x3b43bf875b0872 0x1b0c0ff81b11066 0x59c27340738a6e 0x6a407286b900ef)) (q (w 0x222444880730262 0x3d41db8069106e 0x9c01a803b06e6 0x1da034c18f05de) (w 0x1040d486b905ba 0x230a03bc15103fa 0x2bd41ea8073072e 0x20cc4fc8c6d0efe)))) (q (q (q (w 0x1b0c0ff8699104e 0xabc496407980ba 0xabc491409391ba 0x10ac049807911a6) (w 0x1a41b580770262 0x3c32a8053006a 0xd0413a80270022 0x63c336862f05de)) (q (w 0xde2034c67502a2 0x1941ca8891058e 0x1ae410b8dad0052 0x15ac5668a0f1da6) (w 0x1da462a875b031e 0x2cc41388330156 0x1b0c34c851313c2 0x195401a803b0036))) (q (q (w 0x180402e8011001e 0x14c034830d0632 0xa609880270662 0x1cc30a8e071185) (w 0x3f40768af5159a 0x1da462a877f0eb6 0x209c41981b113f2 0x1a6403c81ff0a6e)) (q (w 0x1ce198805d0d86 0x234a03bc20d11b9 0x11b403b8073041a 0xdac05980ab031e) (w 0xd4098802906e2 0x44007865500a6 0xa60348601004e 0x4c1b38ddd0881))))) (q (q (q (q (w 0x11e435c856b0ada 0xc3401481fd09da 0xa600880690632 0xc7422481110881) (w 0x2cc014805306e2 0x13b435c856d06ce 0x1a600881fd08f2 0x11f403e827b0ce9)) (q (w 0x6c2248441006e 0x14c01a8bcd0ad6 0x15b41b380690caa 0x7f423c84ed0d72) (w 0x56c01340378022 0x18744f088330eb6 0x1b0c01480370262 0x14c01a800f0076))) (q (q (w 0x339c0a040698caa 0x24c36189e080f3 0x19cc33a862f0c02 0x2ac18e882d08da) (w 0x89c56680b313c6 0x1a41b8836b004e 0x4401480370262 0x3c32a8053006a)) (q (w 0x1b0c30e89e08023 0x24b407082c88053 0x27e4416802911ba 0xd4566875113c6) (w 0x89c007865500a6 0xe2400e829a8053 0x1ae405681b30ad6 0x4c40fe84ed179a)))) (q (q (q (w 0x4425584b90052 0x76013836b06e2 0x2b1c40f86c316c1 0x15ac2b687c70126) (w 0x1adc35c82dd0c5e 0x13b40208bcd08f2 0x1cc40f402983fa 0x1ae4317856b0126)) (q (w 0x11b40c78bcd0d6e 0x1cc34e88d2806f 0x6e435a862f0126 0xde0c7846d006e) (w 0x2b34020c22111a5 0x20cc0c8875b00e6 0x1a644f083a707ea 0x18041ca80770d86))) (q (q (w 0x33f419d86b70796 0x10ac01b80ab0c86 0x9c00e80290262 0x14c01a837106d6) (w 0x12ac25c800f0caa 0x15ac055401d8022 0x1adc35c801b0c86 0x18545664029979a)) (q (w 0x3f407683d507ae 0x6c43b4877f0eb6 0xbc29b88271066 0x15c403288891122) (w 0xe541db837304b2 0x4425584b90052 0xec34c800f0d86 0x740298655006a)))))) (q (q (q (q (q (w 0xa2017c0270662 0x14c01a813103fa 0x4425584b90caa 0x9ca008c02f003a) (w 0x278c36e87790006 0x86417c833f0eae 0x28b406b837a803b 0x17a42ce85ed0182)) (q (w 0x171429d852d0b8e 0x155c54489e10b2a 0x1de4416865918b6 0x1d444f1876913fa) (w 0x1a64361833100ba 0xbe02981708053 0xbc036805306e5 0x126452086b0805f))) (q (q (w 0x2244339850b0a6e 0x15440178571062a 0x151c236854f0c02 0x1b0c008814f0782) (w 0x14c01a800f0076 0x1804675402f8caa 0xbc3618547006f 0x15c44488011029e)) (q (w 0x14c01a803b001e 0xdc0a740658caa 0x3c01d86c30022 0xd42b88891005e) (w 0x13aa034c65500a6 0x15b400d84ed0966 0x195402980350ad2 0x196032863b00d2)))) (q (q (q (w 0x440a780910289 0xd4007803b0d86 0x2224017865500a6 0x1a433a406d9122) (w 0x20c43ee85810932 0x19418a813103fe 0x142c36185510ada 0x224429b8011029e)) (q (w 0x15c4036803b001e 0x19632a8053006a 0x1a6361865900f1 0x162430a81350c3d) (w 0xbec01b86750932 0x1f7432c8acd00d2 0x3f43b4877f0eb6 0x6c441388331062))) (q (q (w 0x4c434c833103fe 0x222441b802f0d86 0x142c01d85371b72 0x2244008814f001e) (w 0x195402980350ae2 0x28143524069804e 0xb741aa875f13ba 0x59474d81830212)) (q (w 0x12cc06680c50036 0x19d200dc32f00ba 0x3f443d801b006e 0x28c22980e31b5a) (w 0xefc0fe83bb062a 0x328403486b9072a 0x14dc6dc806d00ca 0x20dc44488910a16))))) (q (q (q (q (w 0x1b0c0a78571004e 0x14c01a800f0076 0x4401783170caa 0x53c29180268037) (w 0x20dc008800f0d86 0x6c005887d1112 0x195402980350076 0x241c00d8040806f)) (q (w 0xa45664041806e 0x82c386819a8053 0xb741fd869d019e 0x65445880290262) (w 0x19c2ee80550082 0x259446981d10a22 0xdc448890710be 0xec361802f0036))) (q (q (w 0x19540298035029e 0xdac00dc011001e 0x27e434e82c88053 0xa44918b4b0ea2) (w 0xdc448388d30442 0x8e4461402f8036 0x8fc48c40378482 0x3f430a40419192)) (q (w 0x2d2c22983d507ae 0x1a643618331072e 0x1d6c3bf88270ed2 0x20b454387231066) (w 0x2bd202ac53703fe 0xb44413805513f2 0x17434c853703fe 0x26e202ac3490662)))) (q (q (q (w 0x165c40940659986 0x6c402a84cd0592 0x1a64361833100ba 0x7fc41389f90a6e) (w 0x3c32a8053006a 0xdc44614055805e 0x154769801b06d6 0x1940ff88330eb6)) (q (w 0x14c01a802f001e 0x14dc40940558caa 0xcc402e86c30d32 0xadc1b888dc80d3) (w 0x24b4439801b025a 0x106c2df80690052 0x154260801109c6 0x14c01a800f005e))) (q (q (w 0x138c20d846b0caa 0x2372014c01100aa 0x15627f898d020e 0x233415b836b1239) (w 0x15429b82cf10ae 0x13fc00d812d0a0a 0x106c235802f001e 0x6c1b8801109c6)) (q (w 0x1a61b8801a80ab 0x714036c5231185 0x1fc42cb805d1d76 0x1b0c29b83fd171a) (w 0x10415640778a16 0x1fc402e850500ee 0x1b0c29b83fd171a 0x211c03640418a16))))))) (q (q (q (q (q (q (w 0x1041e082c90206 0xff45c6875f06d6 0xa409880110a16 0x14dc02980350d86) (w 0x195400d805500ca 0x3e034802f001e 0x24745a582b70589 0x215c466836b0442)) (q (w 0x4b40088069001e 0x3e013802f0036 0x46007836b125d 0x6e0ff8a151da5) (w 0x13e2014c2d30585 0x25f443b89cf00be 0x494084823f0bc6 0xd4007898f062e))) (q (q (w 0xf3431f402f8caa 0x39b4135839f073a 0x144c15a865c8083 0x3f407d8641117a) (w 0x27c29484df01da 0xf1c212841b03ae 0x10411a847f0796 0x166c300861d0c36)) (q (w 0x16dc07486850b32 0x1b744f7882d1c9a 0x278c1fe89f91426 0x26c43a887590eae) (w 0x88401789cf1a66 0x263c46f85e30062 0xdbc01a887712fa 0xbe008800f0caa)))) (q (q (q (w 0x273c4be88770a45 0x3c4e786c30062 0x263c4d88655006a 0xbc00788df001e) (w 0x3c4e7402f86de 0x15624a813880a7 0x17e17c8b5f00e2 0x342458a8d010bed)) (q (w 0x1966d1897d10ee 0x13bc2dd834b1d7d 0xf541ed8415073a 0x172468081e50f16) (w 0x162a034c97d10ee 0xdf2036c61b0806 0x1940344071822e 0x8846d18e6900da))) (q (q (w 0x1de43ab86dd0466 0x1c426089e3105a 0xcbc699875113f2 0x2dc2dd406580ba) (w 0xf4c0a1823b0132 0x1b743a889f91046 0x34cc4f187790eae 0xfdc35085b480d3)) (q (w 0x15c314844b145a 0xd2c2dd826900b2 0x13bc08a8069073a 0x34040f2878b082a) (w 0x25f443b84210b92 0x27bc36e82330442 0x27e44dd80710eae 0x1741978d330ea2))))) (q (q (q (q (w 0x6cc19c40598d86 0x3ec07388bd0372 0x153455681510626 0x28b4300861d0b4a) (w 0x17429786970d5e 0x1b600789b10062 0x100c29f83d10b69 0x166425240778c36)) (q (w 0xdd4036807700b2 0x26ec26080650d86 0x20b44d882b7021e 0x278c4fc8a1313de) (w 0x34cc3a887590eae 0x3c43b8421025a 0xc4110832f00ba 0x16632a836f006a))) (q (q (w 0x135c23a80570131 0x128c29085990cba 0x75c07383751882 0x26ec212801b0982) (w 0x10ec23f83cb1362 0x8d40a182370332 0x208c412837906ee 0x3844fc87690dba)) (q (w 0x1d443ab83970d32 0x273c02c8d330262 0x237c018832f0442 0xbc1b7803510ee) (w 0xdc4008800f0caa 0x44007812e8023 0xbe07b82128037 0x1d6c4f78ee11bd1)))) (q (q (q (w 0x89c30e87b90f6a 0x1a145908de880b3 0x89c02c8c1f0d12 0x16630e83fd01ee) (w 0x196008800f1139 0x1b6008800f045d 0x1e664e81e11199 0x89c574875713de)) (q (w 0x1941b3806d04e2 0x22f203ec01106e6 0x7bc098869914ca 0x1b4412f80a70cce) (w 0x17e4571832305be 0x153433986010246 0x1e41ba81e3029a 0x1d5c4f189ef105a))) (q (q (w 0x195403e845715d2 0xdcc1138065001e 0xd940fc40798022 0x44007865500f2) (w 0x19541b681f880f3 0xc203ec011001e 0x1b4203cc07d00f2 0x44097803504aa)) (q (w 0x1b64048c655001e 0x284c02c898f0032 0x115c07b8ae90eb2 0x89c097803506ca) (w 0x3c32a80790062 0x14c03e80650022 0x3c32a81f880a7 0x3c73340798022)))))) (q (q (q (q (q (w 0xc432a807908ae 0x1f400788df00ca 0x27e00788de8127 0x1fa051c5290ca5) (w 0x180403e806d081e 0xc41ba86730c5e 0x1e40d080930a9a 0x7dc048407f80a6)) (q (w 0x14c03c81a104aa 0x4c2048c09306ea 0xf425480f70146 0x2374402848f08ae) (w 0x244036807f06ce 0x15343008319061a 0x1e40d0809306ea 0x19403e80530062))) (q (q (w 0x27a01ec00f0caa 0x9745ad405386da 0x1434439811f1372 0x3c0088031113a) (w 0x1b632a8457007a 0x19c4c7804d0031 0x1b40998b671376 0x14346d6805306da)) (q (w 0x195422b889d038e 0x3c00883650062 0x3c1b2892f007a 0xd94007892f065e) (w 0x2e7404040678062 0x1b61e4832f0856 0xbfc0e585ed1921 0x14dc682804502b2)))) (q (q (q (w 0x20b43b4800f139e 0x1d444fc83a313c6 0x1d645098c4900ba 0xf428680f71d46) (w 0x16ec2e287150bd6 0x2c0c1d18c0b07de 0x27e45808a1315ea 0x143475187510eb2)) (q (w 0x24bc036805d01ee 0xc4029845700ce 0x3c008803d06ca 0x4444e81310caa) (w 0x8ac5bd4045801e 0x1b429b800d1732 0xd940298067125e 0xc407b8045001e))) (q (q (w 0x115c01e80650a1a 0x47c4dc400d8caa 0x34a4300800d00f3 0x3c1b28053125e) (w 0x115c01e80650062 0xb041f4407d8caa 0x86419981a10162 0x8c203fc38d041e)) (q (w 0x2c42f383330042 0x159c16082ab072a 0x1ee1c681a100f6 0x1fc5a2857b00f1) (w 0x19407b804500fa 0xc40298457125e 0xf432a800f06ca 0x1e430e800c80f3))))) (q (q (q (q (w 0x1b402e836d00f6 0x2c04605875113f2 0x2d143ac8a1307de 0x24bc022807d00fe) (w 0x3c1b2805300ce 0xf4032850d01ee 0x44018865508ae 0x360078067117a)) (q (w 0x1954006801b0069 0x3e2a88efc801b 0x3084008c5df1199 0x32a4523401b8b62) (w 0xf62a98d4909d2 0x2d2c75981350b29 0x229c2b888bc808b 0x14e1b8836d10f6))) (q (q (w 0x19600683611241 0x227c006823d1171 0x22ec451832f00a6 0x79a013c8bd004e) (w 0x13042818d290252 0x22cc72088151896 0x8cc5808a1313de 0x1d643ab801913f2)) (q (w 0x35845a388ad0ea2 0x22a401880f71056 0x178401388a310f6 0x14c44f800d1172) (w 0x67445d40279162 0x14c44f800d1172 0x91c4534053914e 0x9e013836510f6)))) (q (q (q (w 0xc2033c2eb03ad 0x9e013836f00a6 0x208a029c69b10a9 0x68c33082cb059a) (w 0x1e60f7802680db 0x1ee17e82190111 0x1f62a180fb0635 0x273a03fc36512bd)) (q (w 0x244c00689cd00a2 0x3412789ce8103 0x24bc040807f0792 0x341ab403f807e) (w 0x206684859480ff 0x184420981810489 0xe7c1c289d31046 0x1b2c2ca878f0e52))) (q (q (w 0xcbc02e81350d92 0xdb446f4089842e 0x273c307807d0442 0x257c489800d139a) (w 0xd8409b40918016 0x12ba049c00d1226 0x14a400c89bb001e 0x88461c831b131e)) (q (w 0xd2446f860f1596 0x3dc096800d139a 0x9c005895f03de 0x27bc3ac8a130122) (w 0xfc4898ea30eae 0x273c005895f06da 0x3c04989ce801f 0x208c5298d5a801f)))))))) (q (q (q (q (q (q (w 0xfe182823b073a 0x2734028836f049d 0x22747018913001a 0x9a007c9cf001e) (w 0xe7c0be409185ca 0x20b4349854504ee 0x3c4d840938ef2 0x27342f088de801f)) (q (w 0xdc4007c00f001a 0x4bc1b6895e813f 0x9a007c00f013e 0x89c027409f83d2) (w 0x28e29b8e08809f 0x2332052c22d0669 0xd5c46e88d3002a 0x27745118030802b))) (q (q (w 0x29e06f83db0eee 0x2a61ab8dcf11b9 0x2b648b81251299 0x16545b785e51515) (w 0x1d5c1cf86dd0e4e 0x6746998e2910e6 0x17c4e5403f807e 0x237202fc92b12ea)) (q (w 0x16a057c9111a9e 0xdc43b9405b82da 0x7e006801f033a 0x140c260801716f5) (w 0xa41ea401781ee 0x20cc3bb8749004a 0x1b0429b8e09115e 0x9610c86170602)))) (q (q (q (w 0x2262014c9dd0379 0x182c2d840b1801a 0xd6457040b38b32 0x3060788560816f) (w 0x30e29f861b0d5d 0x27840c586391065 0x1f2063c32f072e 0x226443e88910bc2)) (q (w 0x349c5a240c9801a 0x24b407b8219102a 0x26bc46e89b91136 0xee01d895c8197) (w 0x38ba02dc05b004d 0x99452740cd801a 0x3dc0898503181a 0x2262067c32f0286))) (q (q (w 0x63401340d78bc2 0x81413082a281c3 0x166c141833d18e2 0x3bc32840e5843a) (w 0x3be15e800e81cf 0x26ba081c7010d55 0xc44d680f5033a 0x3c096800d0ae2)) (q (w 0x26bc33880a081eb 0xf2400689ad0062 0xca050c0f51122 0xb740134033851a) (w 0x41e1cb835281eb 0x170c2e58535050d 0x2400285190d3e 0x12c3698846800b))))) (q (q (q (q (w 0x29c477d40498092 0x25e429b86170d62 0x74c377873b0516 0x243498bf907b6) (w 0xc0469b8451089a 0xcbc00689750d8a 0x12e4ee82068013 0x1ddc4e883970011)) (q (w 0x344ba86c50096 0x28b44f184d08013 0x17bc77d87410e8a 0x181c33285f30be2) (w 0x17429a86110afa 0x6bc19f4111865e 0x17ea08bcee91d66 0x47e15182a10c32))) (q (q (w 0x1af4021862f1b8d 0x13fc51683ad000a 0x1b4c08c8c0509c6 0x80414282030712) (w 0x1c10a811f04fe 0x1fc402e800b0002 0xe5400787d90f7a 0x1c1419783011a6e)) (q (w 0x61ce839f0b2a 0x47c2fd844f0515 0x162dd873b153e 0x181c77d85f30cc9) (w 0x137c2bf84c305da 0x3f4043802d09c2 0x44439d8a9f000a 0xf6c2e285bb0dde)))) (q (q (q (w 0x1d6450983011a6e 0x165408b87570e8e 0xcbc1ce839f17f2 0x4440988001044e) (w 0x34dc2e285bb0dde 0x1d6450987511012 0x20b402a87570e8e 0x2fe42ca811713c6)) (q (w 0xf6c1ce832f073e 0xc0405080310012 0x278c416805e8003 0xc400083571732) (w 0x60068db1001a 0xd5a002c00d1b61 0x3400289d11702 0xd5c5fc8594800b))) (q (q (w 0x44ee8b99022e 0x141cb839d073e 0x2840188009065e 0x12c3bb4001801a) (w 0x3a000c0310002 0x1e05580058066 0x3a004c00d12e9 0x2c050402d8622)) (q (w 0x10e006886e8067 0x2e62025c00d1315 0x202000c0011236 0x65c13e40558d26) (w 0x155c5af82690386 0x1ddc39883d50006 0x37c10c802903ea 0x7429b800f001a)))))) (w 0x7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,450639493149328531522593300486),(1,1873436842019590902722914661708311599618793478),(2,103366643802156),(3,846779544887230508),(4,917571),(5,5704785945),(6,241),(7,254),(8,900812292034994216),(9,128657491853445),(10,1080973873006780456),(11,37782916774056083151298585),(12,7933005275287042326630),(13,107601777399998347423268900),(15,48967141055677158451060789),(18,309519165554800374004631052329),(19,1277980),(20,1032480683002303678082615451654),(21,309517654655811792449929814052),(22,14967070816),(23,1764780104669363918892026678157318),(24,52),(25,532505),(26,12885819456),(27,819747498070695971),(28,122059750637664),(29,12886147196),(30,1186378350422754708341137731275094258158468929740072621143587314335750),(31,1427401518614660641966748671920728282807533572),(32,2329625218695202454386392480566117252527212431660760039430),(33,917511),(34,6247192627680698409428046712012806),(36,170436516552711),(37,13422690376),(38,31132976125858645170003993),(39,4612082381927397826589),(40,576529479363895337),(41,15237542088469494849586),(42,8032626523360999759972740571987974),(44,4612068864531445948441),(45,1053963817161850908),(46,974901),(49,1333127615128870950),(50,4612122914324446879769),(51,1076465325107781728),(52,7950865515576941490215090930302982),(53,9740205143287027277828),(54,7464694295657967330057755931615279),(55,1387138925356883993),(56,93696104843584061894443039),(57,3691814533500314819079933616627742),(59,14021128846211784744996),(60,106113677393948),(61,90673605782064157847527453),(62,37782916828098177020493853),(63,917544),(65,12544348970109601751060),(68,5434054276344476264654705684667327616224017311248536142054535427356571647971889823748),(70,61151911447828160451754000649919266862),(71,86321394720812),(72,106115556016156),(73,8518928983966859759799353009741830),(74,86321126219820),(75,112710479093804),(76,10920940895137580785672),(78,529889117306813666386657058856),(79,88520954478620),(80,688193),(81,14020088508102336061525),(82,56826413392393991502209068),(83,72541747859383006678851616),(84,13135162736757658943524),(85,11678236816),(86,495234050868572360939860729878),(87,89466709315994856957779976),(88,10201464856),(89,1603340298195673124),(91,118208171548768),(92,3457018417376734189751849780252853524896989188),(94,576529478759915565),(95,122056528887901),(96,1946361877),(97,1711436586065502285),(99,1427417852666956528693585959084398412485033990),(100,415993796993205564601362784280),(101,529893349137725847370073546797),(102,13422633001),(103,292185586784230933925944696857),(105,1080978822956974221),(106,1396168114978594847),(107,1080947480499396632),(108,562193327265861663952377045139369488449555),(109,381132203472411013419583788318041982533638),(110,508963386298875949),(111,1080956273908129837),(112,8117414157133011845148),(114,1022646077916202674487325696035),(115,11363433064927097757721),(116,89464347903048400998047761),(117,12544200349672429297683),(119,14967038048),(121,103367511432038939214929939),(122,103916398542876),(124,8782600305185820018014753734762502),(129,316950433490457345657250922546),(130,1387210951086800949),(131,93696104744501571557408806),(134,65139108669730006770340270708363567123),(135,11437949710127570804789),(141,846779545088639120),(142,122060220342419),(144,122060220588185),(148,10330573032681254363156),(149,106115557187628),(152,1523770),(154,14647012061240331747334),(155,4722929486155085160473),(157,93699942342886915729449013),(158,517280375594122132157962007074600975908868),(159,1950105371855462425),(161,57728051781671),(162,117657945423937),(167,109961363914817),(173,169328750534701),(174,47193313717680913458562447735689216018),(180,981888085410471980),(183,841883854731547916005938503693),(185,16108068909),(186,999909628933447776),(187,38690238422643902245412937),(189,999909628463685728),(201,11342413848),(206,563012080190791721),(207,34154478955102280762974214),(210,107605466460562917945614372),(216,4722929483404561260564),(219,108207679295457748314808418),(221,309522187094500574044067250180),(223,29017319088586640263872516),(224,279803768465860852531505528861),(230,14020088508101597437981),(231,106390084321065884673318929),(234,2292174755704602402217194485432326),(236,4612154443369726451753),(238,88521357631584),(239,4722929492203674181668),(240,1603338097897578532),(242,32040076422541273087885342),(243,56494339993990114453495406719695831060),(246,88521223315552),(248,106114146811944),(253,486445388162023465),(259,169328482099245),(260,37782916774040687840886804),(265,14457078617451429223563482547464863750),(269,89464680084042320296747013),(271,126941380519152061321445424),(281,3383639),(293,111229993457179255739383856),(294,11437512780695071825939),(296,819750800968704162),(297,105564458188854),(299,93393504530372770472165396),(301,130870942632534542138122281),(305,4169347006762819428397),(310,262470492258837264976979705860),(311,1783494180170465346),(316,819723306264944699),(327,129204361715756),(328,102815814148140),(329,111225898279995991730266153),(330,1080995317913477223),(331,316950432973853923353804701721),(338,4353823461293957480455),(340,114912724066400),(346,121509793472608),(347,31132976049296351187632134),(348,131951663906880),(353,90673421260580225223573545),(363,89464347776934416151158801),(371,106114751537196),(376,309514329482587028516182892550),(379,279807091831205613651263389708),(391,97318121750572),(399,1058450378654703660),(400,106114751643692),(405,65893984305373307787018284),(406,105560163295296),(418,140202699120736),(424,13134644792562733621253),(427,16107044904),(429,594271974094789698205684383830),(431,558486489525461017),(432,131950053400673),(464,34154847867463557793947673),(465,11437512782895235981337),(466,19345137664821423367127046),(467,38690238400109409554808858),(470,122609909063777),(476,8855193821697546838069),(483,13288915046),(485,15973269606),(499,130855172620390),(509,4722929475159163576361),(516,3791270979592454923379585587350416290236907524),(517,13134568226420125245485),(522,179227241021511),(524,118210990497894),(525,14362935495),(526,140203773485158),(527,140203772993638),(529,93699056390201944461189145),(532,118210990096486),(533,102266795630643),(537,114912455172192),(541,93699684025365060502609970),(546,732925490436223289398076448804),(555,12952928340),(559,89469291770092084235935780),(563,13134590733973237178413),(569,112713432350856),(571,1387137825308385305),(573,8052433563082687043745164596232198),(581,114912723607648),(582,121510732996704),(592,16107511920),(593,120960239009888),(599,122060555944032),(619,262462935181043952552486617094),(638,38690238422625758021566505),(654,6287802012729674287392267459231748),(655,15827869416879370706970),(657,2596457943596822560280321294934022),(683,11806492721257092816913),(686,12544348967910376710169),(687,122060555821152),(690,999909631148040288),(705,14020102025498287841309),(709,38690238400112707821281316),(712,163424709612943488351884935172),(714,1783450743219552262),(724,2596457946014932521491053295345714),(732,51343216404663848929828644010869293062),(733,1765436344710070278),(739,1837526928123854914),(740,1769972933713297474),(741,1806001730732261442),(742,1751958535203815490),(743,973128469445687182570593730596),(744,4605269960899894192796785007392835296508821508),(748,316946806270231605254772359241),(762,3501383072076922298811920849330194082114535442),(766,163424709428498568361369796612),(770,106114550341728),(784,51509349569727833335590680667038547972),(788,3652860692343604428804),(790,2804112281281264459785),(792,29015916919841163728584713),(793,108203030288100962167349295),(798,7220795337631801182715327836897284),(799,7707632599819759925162888185118726),(800,262470491963644302907209203716),(809,4612172457768638652436),(823,46524764862992544648847651942919438342),(827,563012082338275369),(828,1053962173263577112),(837,15938536383717355175986),(841,11806492730053185953839),(873,1396146124611698710),(874,14020102025498623385677),(877,11400650846886532186148),(878,3481897),(879,93394242494713510052266004),(884,3252489),(909,3350811),(911,3514653),(915,3481969),(921,3449129),(924,3547433),(925,3219755),(931,3481901),(941,3547445),(942,1032480683002407275170045272084),(948,3383611),(953,756693807639068712),(959,3547457),(966,3252551),(1006,3514721),(1020,864780198695960640),(1027,12544200349122673451028),(1030,89070240825468),(1041,1396149973036736550),(1042,1396149973036736534),(1050,1080956277935153192),(1230,1080992568060772464),(1262,3416373),(1264,1711438235534458939),(1265,3449141),(1268,13134568226420125245481),(1270,169328482099220),(1271,3481957),(1273,554002134774226980),(1276,3383607),(1278,3383655),(1289,3514709),(1297,169328347856941),(1302,15237560108916392214578),(1311,11400664367031531667492),(1323,3449189),(1330,14020088513050138288157),(1335,34155733486843122430754833),(1371,196266382737444),(1373,553999933335052324),(1380,117659959255191),(1381,13134644792563941679145),(1382,169328750534692),(1396,1387155418031357977),(1408,3514649),(1409,11437512782895236112425),(1411,415961757322706005379592093700),(1419,13134590746618426368036),(1434,11437373172956055093273),(1437,3210116308882340356121),(1443,1387138925356982292),(1445,169328482099236),(1456,38690238350583559293935645),(1460,3984960620923009237033),(1480,169334790332466),(1484,1387138925357015081),(1485,4612172464367923011620),(1493,257507548283359593711190442004),(1500,905319193217540233),(1509,756688303839027224),(1522,13135468948547038519332),(1532,1441214009675620369),(1540,89464679944432381115793433),(1552,13134590746619298521124),(1554,1603340847884378153),(1555,1603340847884443689),(1563,1261056275853246471),(1573,1603343596932366372),(1574,9924807708507631837218),(1579,1387155418434150425),(1582,1531272257522393108),(1586,195720318353475),(1592,1603340847951454243),(1596,128657491853436),(1614,1603350193733214249),(1621,1603340298195673129),(1622,396363501016621075),(1624,4722929482856751865924),(1625,2596457951153457591195981700079636),(1652,508963386433052713),(1660,1387155418031472645),(1661,8855337936882267136025),(1668,11806492721257092931615),(1675,881516070503195144439139172372),(1682,89464679944430731848351769),(1684,29319661241959791401967641),(1689,169328482099241),(1700,103367511432038939215175750),(1701,14315015690164528848900),(1706,1711438235534499947),(1712,382846104058011673),(1714,4612194954325560467464),(1723,1387155418165714973),(1745,208915800236139),(1752,131950053171265),(1756,414379549934395411),(1762,7896071203610115440665),(1767,1603350194404778020),(1787,1603343596663513133),(1788,111225898279995991998603281),(1794,1603338648190296100),(1796,14020088508102336061532),(1800,3394597273062567460869),(1811,60453005978409947709644825),(1812,38688024583651132856205353),(1813,13134644792564008910884),(1816,11400839995867630174216),(1824,11437373172956055117849),(1830,3837364157482155810852),(1832,130856246632614),(1833,475423985822573473003137908777),(1834,195720318050340),(1837,131952670539813),(1844,1711438235534319701),(1847,846786653429897556466059370521),(1870,1531271707766628372),(1872,1531305792761405513),(1873,1387155418165714969),(1881,169330495365139),(1888,11806492703663296061457),(1907,1387155418031357981),(1918,3468379745757912539161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2186356 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x9443980011259 0xfac04940018142 0x1b046bb89e30dbe 0x254a00ec54301f6) (w 0x3425040258142 0x20606280d280bf 0xd82043c4570049 0x128472d4093801a)) (q (w 0x31634880f28143 0xee2069ccfb06ad 0x178414940f38942 0x1366b0804c8223) (w 0x1c208bc3eb04d9 0x1a4406740718d22 0x41e19b8106819f 0x13f208cc33101b9))) (q (q (w 0x2c15b411f8662 0xbe005802e8247 0x36a092c00b0425 0x31740f340db986e) (w 0x2e611080b8824f 0x3a097c3bb001d 0xebc00741338762 0x50620f800e8273)) (q (w 0x3a0a3c56d001d 0xecc007414b8ad2 0x5461da800e829b 0x3a0abc3bf001d) (w 0x191c0074159877a 0x59e20e800e82c3 0x3a0b5c345001d 0x1ae4007416d8d6e)))) (q (q (q (w 0x3e35a800e82e3 0x9a0b1c163004d 0x594013415f82be 0x25e04b802682cb) (w 0x9a07fc0ff004d 0x7ac0134179871a 0x406080802682fb 0x9a04ac095004d)) (q (w 0x76c013408f811e 0x606246802682ff 0x9a0c2c2b5004d 0x774013418783da) (w 0x6260c480268317 0x102013c183004d 0x61c08d404187e2 0x157c0c580aa8237))) (q (q (w 0x3bc2794183895e 0x106473789548317 0x63620c8dc5081e 0x63e007829502e1) (w 0x1d603a81690ff1 0x2ac0c3843301a1 0x5a43fc8095014a 0x5940b180f500ea)) (q (w 0x149a03ac15f061e 0x62204ac181005a 0xcac04b81850236 0x3d403a8387012a) (w 0x221c0c6842280eb 0x8cc087895506e2 0xcfc06e875113f2 0xcbc01a805d044e))))) (q (q (q (q (w 0x174c0db409591f6 0x19fc087818b001e 0x5c532895501de 0x221c4fc89fd105a) (w 0x150c1b8875113c6 0x23ec02e80fb13da 0x25e01a895d0c1e 0x63c0c18161001d)) (q (w 0x14a44fc810f01de 0x494329875112aa 0xdc444380f71d46 0x2574307800d109e) (w 0x25c03a8931006a 0x1d612988fb012a 0x165c28e86330cdd 0x6ec65940958ba6))) (q (q (w 0x19942d5824d0936 0xb3416c806d05aa 0x6c402e8129074a 0xa5c10b832f1c22) (w 0x73c404870d0ebe 0x183c286875d0fb2 0x10a204bc0f70a6e 0x25404b88250212)) (q (w 0x1fc438687d9039e 0x1d7470889550ebe 0x3dc28682f10362 0x24c4a4884f110e) (w 0x257430780750a6e 0xdc447d832f006a 0x4a406d407584a6 0x3a8a04ac591104a)))) (q (q (q (w 0x143c4ae860f04ae 0x94c1b8888701ee 0x1d44a683fd065a 0xd1a03ac8fb006a) (w 0x27a404bc7ed0eb6 0x178447d822101ee 0x29603a88c7006a 0x23ec11080f7012d)) (q (w 0x38c204bc075118e 0x111c1e3834300ae 0x309c61084190d0e 0x3dc11085e1012e) (w 0x231c6b0894d006a 0x2941fb807511f6 0x173c0868628812f 0x27bc0418c271842))) (q (q (w 0x1d643ab82331426 0x8842f0805d0ea2 0x20e2818d6101ee 0x100c04b8955068e) (w 0x252442780a5080a 0xd447d80f70442 0x25e4ae8075118e 0xd404b860f12b9)) (q (w 0xf9c077841a812f 0x2c5a052c167001e 0x183c110894d156e 0x312068c32f12ba) (w 0x15444aa862909aa 0x43c6108e2b06a2 0x27e411989ef095e 0x1d5c294853f0a5e)))))) (q (q (q (q (q (w 0x34469986db0ea2 0x27c427836b122e 0x183c47d822100fa 0x231c01a85e112ba) (w 0x34604b888700ea 0x394c056819f16d1 0x213c1b58acd122e 0x183c04b88870442)) (q (w 0x34456587ed0eb6 0x1d4463803511f6 0x33e405c40ad92ba 0x23ec4278917065e) (w 0x1ce4056842106d6 0x1f8c3f689f90eb6 0x17844ae80d11596 0x1d446388fb006a))) (q (q (w 0xd204bc097110e 0x1d446388fb0cee 0x5b201ac95d012e 0x4da03ac3950c5e) (w 0xd401240978126 0x5a40b28386806b 0xaa056c0f50522 0x4bc128402b8442)) (q (w 0x2adc4f440b982b2 0x4cc0b840d18442 0x5440a680aa81bb 0x46e1138b9a821b) (w 0x2f92007c0ef001d 0x20b43ad812594ae 0x278c09241299066 0x53613c8944824b)))) (q (q (q (w 0xe0a0a8c00d02e5 0x5660ab80f502be 0xf9a0afc13902e1 0x4e40b641659ca2) (w 0x60e0a0860482d3 0xc8209dc0ef0275 0x4e40b883e902d6 0x5f40bf80068313)) (q (w 0x5fe07a838282fb 0xe02097c12f063d 0x6220bcc13902f2 0x4ae09581690306) (w 0x5c20afc0ef02bd 0x3720c1c565021a 0x9bc08140dd81de 0x32c429f8629026a))) (q (q (w 0x13042808177195a 0x8a41fe860f00ba 0x176405280128207 0x2e40c081850932) (w 0x12bc01c862f0ee6 0x3bc007811d02e2 0x77c056810311aa 0x233406385df118a)) (q (w 0x67430788c9107a 0x4e197809f025a 0x12bc03880ef136d 0x1724294823b0b76) (w 0x3a473486ad0082 0x27e436e882d0c12 0x278c51f8abb1c9a 0xfec1fe87510eae))))) (q (q (q (q (w 0x2844c58d33019a 0x4c4ba886f06ae 0x3522009c32f013e 0x7943c684d5082a) (w 0x1a5c34a826f0d62 0x8cc516882d00e2 0x174c20185a313f2 0x77c2c5875113c6)) (q (w 0x183c197805d1696 0x1d46fc40b98982 0x165418483db07aa 0x1dfc39380710d26) (w 0x209c419882f13f2 0x3acc09a813d00eb 0x8a410b860f065e 0x3b408a80d8823b))) (q (q (w 0x35542e586410e32 0x20b40388e690daa 0x4743a889e313f2 0x130405c82170452) (w 0x55c05540b9865e 0x5c40bd80d985d6 0x2e446a80ef001e 0x232441e80c7118a)) (q (w 0x1084096819d0c1e 0x40407f801e823b 0x2b40028bb902a6 0x7e04f80f502b2) (w 0x1a641cb85f513c1 0x42408a801f0262 0x1e2c0f2841509de 0x26dc2e484c100e2)))) (q (q (q (w 0x43c03b8e691b46 0x1da411989ef105a 0x1d443ab89e313f2 0x3cc1ab80a11a66) (w 0x4c210811d12ea 0x147a009c32f00ba 0xe7c06a88250332 0x3f4076863d0bfa)) (q (w 0x1a9c342804109be 0xff407489e91c9a 0x21bc4ba898b019a 0x1d64509875113f2) (w 0x1d5c4f780770dba 0x34cc4f1882d0142 0x9a020c6c106ae 0x2b240a480ab011e))) (q (q (w 0x3d40ac801f000a 0x1cec034401f813e 0xddc11b828909ae 0xe5c0838b0300a6) (w 0x1c400f81310d32 0x10409d89b70982 0x34cc3a889f90ed2 0x1b0443780f306ae)) (q (w 0x4e197805d0026 0x4c461819d1255 0xd4006802506d6 0x33400883568027) (w 0x7e1b5892a8023 0x4405e86c10082 0x4405e86c1135a 0x67408e88c28083))))))) (q (q (q (q (q (q (w 0x29c318826881d3 0xcbc398839f073a 0x24ac0148e290286 0x3a44ba886f06ae) (w 0x89c09680bd06d6 0xd4009804101be 0x8ec3164029801a 0x18b2053c27304d6)) (q (w 0x50c4118269073a 0x1dc4db8071014e 0x27bc416810f054e 0x278c4fc86dd0e8e) (w 0xcbc5b487510eae 0xd5c113861d040e 0x37c01486c1003e 0x3401a80130082))) (q (q (w 0x24b2009c031004a 0x23c070805b025e 0x4c400281590156 0xd1c6998acd01c6) (w 0x3a844dc40058442 0x12bc04080ef01c2 0x8d4052805b0946 0x1b744f7826b03c2)) (q (w 0x143ac87571426 0x263418285e10442 0xa604f80311396 0xf9c24581410155) (w 0x3bc016841b18f2 0x16c25184af02d6 0x9ac0f08235014a 0x4143ab86dd13de)))) (q (q (q (w 0x27c4c6802901ea 0xc142f080310442 0x3d409840299396 0x161108acd000a) (w 0x10602d81670795 0x3bc331862f02c9 0x10425184af0932 0x24b2040c5e1184e)) (q (w 0x10409180a586d6 0x58414785fe8083 0x5ac01680ab18f2 0x128c25782a90866) (w 0xa404086010082 0x9cc023872713de 0x1d5c36e826b046a 0x884182809f000a))) (q (q (w 0x944e585e10062 0x2374009800d006a 0x81c05240058026 0x119c4c640298eb6) (w 0x1064e580290fda 0x1fb46fb81670bfd 0x1d14161827f0052 0x5444e58613024a)) (q (w 0x11e10e803100b6 0x2ac0b382e10bfd 0xb46fb808118f2 0x2044154843302d6) (w 0x184c25184af0fda 0x27c4e581730052 0xa602382f90062 0x102016c6130101))))) (q (q (q (q (w 0x272a014c0310052 0xa401240418bc2 0x4c00680050082 0x1600988dd006a) (w 0x4e019819d0161 0xd401880331136 0xcc43e4029800a 0x160028029118e)) (q (w 0x3c257806702e1 0x2ec046402981de 0x1b9c3ff806b0136 0x18fc1ce8620808f) (w 0x1a2a02dc0711d82 0x572033c5a50d42 0x171c1e781150e36 0x1a5c34a88230da6))) (q (q (w 0x1f41048a650286 0xcbc038805b00ce 0x674021800900ba 0x1c7c3a889f90eb6) (w 0x278c41680770ef2 0x137c202875713de 0x88477387591426 0x7c07d85430982)) (q (w 0xc4006819d136e 0xe54034401f804a 0x5ac28981710b9e 0x5040b380ab18f2) (w 0x48c19780710796 0xc140248221125a 0xfac22584330552 0x284c07d84df07ee)))) (q (q (q (w 0x1d444fc84c10eb2 0x8d404c805713de 0x1d5c36e830504d6 0x13ba02bc2211dce) (w 0x1a40f284150696 0x48c19780710f16 0x1744bc892d0b9e 0x312c18280490982)) (q (w 0x15c29885410442 0x27bc3a8823313f2 0x1d6450980fb1d3a 0x1d5c36e830504d6) (w 0x3a744c682211dce 0x1d6450980fb1372 0x272c01882211dce 0x34020836b001a))) (q (q (w 0x3b9a02bc035000a 0x7c02b405b8442 0x7e01a8025000a 0x33402583fd1a2d) (w 0x19e079813a80af 0x15c03381211255 0x1d5c4fc8a1313de 0x3ec02d87510eb2)) (q (w 0xc40068221033a 0x15e012854301de 0x1a1426f85290051 0x284c07d83fd0b66) (w 0x1d5c4f782210eb2 0xa6018898d00b6 0x5c417580b70155 0xa4077817b001e)))))) (q (q (q (q (q (w 0x15c002800d0082 0x9401a8005003e 0x226c0ce8880803f 0x2c00f80b10016) (w 0x230a00fc035004a 0x160c41980f906d6 0x20f446488350d82 0xcc43e807f001a)) (q (w 0x231c00288dd0062 0x5c2002c025003e 0x7e077800f01b2 0x1a014c18702e9) (w 0x77a003c0f502b2 0x7405c85df0206 0x1b04018832f018e 0x222444d80b10c1e))) (q (q (w 0x940058883106e 0x15e1b88369028a 0x59a02dc3710009 0x53c24c86790bb2) (w 0x18bc01c8181030a 0x3c0c3855f0052 0x31c00e8131003e 0x20dc44480ef1106)) (q (w 0x226c05886c10c1e 0xda401880250016 0xd4002805700b6 0x2e2a880c4800b) (w 0x224a007c36f0009 0x174422284af0016 0x8cc36e888d00a6 0xfdc1fe8405099e)))) (q (q (q (w 0x30c294852f09aa 0x3440fd87510eae 0x1a6456681291736 0x178430781890262) (w 0x226c41b80b11122 0xcbc007887d1796 0x24403c803100ba 0xd94441400b800a)) (q (w 0x2e002800b06de 0x2784469813f1065 0x34ca00ec60f00a2 0x2cec3af88d313ba) (w 0xa94017401f9c82 0x1902014c05d01ee 0x312c26a80db0216 0x2c0c1d1835118e2))) (q (q (w 0x27bc11085e101a2 0x14bc29f89f91602 0x1d5c46a896910c6 0xa432987510eb2) (w 0xcbc02e80f718ae 0x5ac25740298c1e 0x14a41ca83e90642 0x269c2f0802b003e)) (q (w 0x4c41e4802911a6 0x1403c80910312 0x194a00fc60f0062 0xaa014c0f7017e) (w 0x4401488d3017e 0x183c00f80ef0306 0x2440c481310062 0xd6a00fc00500f2))))) (q (q (q (q (w 0x34c4d6804d005e 0x4c400f83570086 0x24409683490312 0x7e018800500f2) (w 0x140c1d18b0301b5 0x26e44fc8b010226 0x2d1c00c87510eb2 0x1341af80f7131a)) (q (w 0x3400f88dd135e 0xc402e81890262 0x1404880790792 0x7e1a4800b025a) (w 0xa61b28e271185 0x2492017c3651245 0x101400c80398106 0x82429f80d103f6))) (q (q (w 0x1784098842b159a 0x24640c4860f0442 0xd9449588c3108e 0x4b40488079001a) (w 0xbc018802901ee 0x2e002800b003e 0x2c014c3651259 0x342005c005003e)) (q (w 0x21f4448888d07fa 0x14008836f065e 0x7e30e8031001a 0x27bc2e78cab008d) (w 0x14bc6b284051016 0x33a406881250eae 0x2e6406b802b05fa 0x21f444480b11122)))) (q (q (q (w 0x187400f8421001e 0x34018832f044e 0x7c1b7889a803f 0xbda00fc00b000a) (w 0x23342e682d71a96 0x3dc02c852f080a 0x3814059840b0dba 0x1d5c4f7861d0236)) (q (w 0x260a015c2271446 0x34c01588d31a4a 0x27bc72a86dd0022 0x18741138a230eae) (w 0x8ec26a80948057 0x46c2058c7105ae 0x89c2f080630436 0x2c043a889f90c3a))) (q (q (w 0x1d5c4f786dd0eb2 0x11e07b832f1446 0x3bf405980d5024d 0x26dc06784c10a06) (w 0xd240fd8019008e 0x1874096800d044e 0x1d64509875113f2 0xcbc511875713de)) (q (w 0xe540b8404781ee 0x235477e8b350aa2 0xf2402380a90032 0x4b40068349000a) (w 0x27bc72a875113f2 0x89c1978a230eae 0x92a023c00b0c3a 0x102c16b845f037e)))))))) (q (q (q (q (q (q (w 0x7ec2f082fd0436 0x108402388d3010e 0x1b744f787270056 0x89c30e8a230eae) (w 0x7c006832f0016 0x1c9c01640478062 0x2eac3ab823513de 0x272c07b82fd168e)) (q (w 0x11c46e89af0082 0x1403c800d003e 0xc4197800b044e 0x98c0bc8130803f) (w 0x22c37886e900d6 0xa8c05a802304fe 0x27cc0618745054e 0x89c0948d65024a))) (q (q (w 0x24aa011c2fd0c3a 0x3400280b106c6 0x226c1b1892c805b 0xd8c4914041800a) (w 0x14600280479122 0x1443e83631185 0x14c2f0802280a7 0x14016804100a2)) (q (w 0x8e018801f0016 0x34c01586870035 0xe200dc61d044e 0x211c495801906a2) (w 0x327403b801b06ca 0x278c4f7882d1caa 0x89c30e8ae90eae 0x14014812d001a)))) (q (q (q (w 0xc4011801f0016 0x7c400f8005005e 0x322005c01f000a 0x14307801b86de) (w 0x2c200fc0310442 0xf2400f80238572 0x359200fc00d000a 0xe8c2dd81d500c2)) (q (w 0x14cc09885c91606 0x31946258e050256 0x17843078dcf1736 0x1d5c4f7822100ba) (w 0x34cc3a889f90092 0x15744db402b8692 0x34c4d680f30032 0x284c00f812d0056))) (q (q (w 0x340028d330eb2 0x4c200fc3490062 0x5c32988d502be 0x150c07d836f10fa) (w 0x1400f88d3106a 0x1f200fc031001a 0xae11085e10c1e 0x341e480470046)) (q (w 0xb6015802e8047 0x3742a18807136d 0x284c016892b135a 0x8c06083470eb2) (w 0x7c4018800d0442 0x226a00fc005003e 0x140c2dc4023801e 0x4c400c89b90982))))) (q (q (q (q (w 0x1346b0812b131a 0xd245a38023025a 0x3ec43988dd000a 0x7c4d780290016) (w 0x7e018800b000a 0x1874113801b0009 0x5c1ad80d28037 0x4b400685430056)) (q (w 0x2cc29981168047 0x86c03d8e2b03b2 0x8c04383a10bc2 0x8e30e822703f6) (w 0x5c008801911a9 0x234c054854300fa 0x1b743a389ef0046 0x6c096806f0eae))) (q (q (w 0x89c0068349065e 0x6c00f40118c3a 0x26da00dc00b0062 0x26b406e8543002e) (w 0x1874006802d1256 0x37428188d4802f 0x5c46988c3009e 0x2c00280110036)) (q (w 0x26e2008c01f0062 0xd9400c892d02de 0x1d1c4f782a7184a 0x1d643ab8b011426) (w 0x226c1af80e7131a 0x272c30982fd001e 0x89c00888dd135e 0x2c0028031003e)))) (q (q (q (w 0x59c0b6400b801a 0x2c1b68004801f 0x2e0a0816c800b 0xc0c03b8da30079) (w 0x1f843f6883305e6 0x130412d8e290f8a 0x148c091853709fe 0x272c4db892b0142)) (q (w 0x36c41ab80090086 0x38a4496401180ba 0x22200bc19d060a 0x1c9c3ee81df00da) (w 0x16a44fc823313fa 0x36e4413882f1062 0x13fc2608a6f1c22 0x108429b80a3065e))) (q (q (w 0x237441a88c311aa 0x5c464883d002a 0x2c1a008cdb10022 0x2fe467c8eb3006e) (w 0xd4c21d8d090d26 0x20cc4fc877f0eb6 0x230c051832f104e 0x5c00a88dd106a)) (q (w 0x5602e800d1b62 0x12c3a889f90875 0x48c291832f1a66 0x2402189cb1256) (w 0x36c4008801506ae 0x532008c031001a 0x11ea00ac39502fe 0x130403a8db90b52)))))) (q (q (q (q (q (w 0x2354051832f09fe 0x183c464883d1186 0x5400bc19d0a6e 0x6e1ca8171075a) (w 0x4c40a6839b00e5 0xcbc0e0801a803f 0x23744968001060a 0x5e0068db1002e)) (q (w 0x2d84197800302fd 0x10c4e589b71256 0xeb400b83570012 0x7c0b8800d1b62) (w 0x1400883950062 0x842ab803e8007 0x58c4f1880d0ef2 0xc1449680151696))) (q (q (w 0x56056819d0442 0x1dfc3ad8bf90089 0x28c1ce839f1066 0x20f446e88351186) (w 0x70400a40179192 0xc14496832f0002 0x346d88017033a 0x10642394001803e)) (q (w 0x2c025899d1772 0x24ac0918523001e 0xd5c00480431396 0xc0a3814b0002) (w 0xe540b8816d0c5e 0xd40188db10022 0x940028373001a 0xe1b580128003)))) (q (q (q (w 0xd4001836b0075 0x21f2001c0310002 0x6000800306d6 0x600080330069) (w 0x152001c3691105 0x2004cb4b026a 0x1b0c004400b86e2 0x1d6c759877f17f2)) (q (w 0xc30780a31066 0x2c01288371112 0xd400080050062 0x2001c00100be) (w 0xd401980030326 0x77a001c36d0003 0x184c2e988dd0126 0x89c002800300fe))) (q (q (w 0x24c05e40098062 0x442005c00d1396 0xd94317892d0126 0x202c08c813102d2) (w 0x2c6fb8ce914ae 0x1401880090bae 0x3ac20440098002 0x234a005c53901e2)) (q (w 0x41b7887d026e 0x2007c0050126 0x3c46e401186de 0x26b2007c0310006) (w 0x3405889cb012e 0x22c1d18c4c801b 0x86c16b82810c5a 0xa8c0d280af00c6))))) (q (q (q (q (w 0x1b744f780e5054e 0x1d443ab874513f2 0x17444d815b024a 0xbf43098259044e) (w 0x24c08f40138bc2 0x3c008800d0026 0x4e00280090062 0x87a00ac0190195)) (q (w 0x2634604849d0e66 0xbf412c889b002a 0x3430985e10cee 0x5c41b2862f0aa2) (w 0x4c098813902d2 0x2400080050022 0x260078031044e 0x31c4655850d0015))) (q (q (w 0x1d5c50989ef135e 0xa9c23b80850eb2 0x21cc4bc889b00f6 0x4a409281cd0e8a) (w 0x178417e8613044e 0x3c0048011001a 0x2372004c0050062 0x26e2005c00106da)) (q (w 0x134694898d0032 0xdbc1b2889b1ac2 0x2c12c89af0052 0x2e00080050062) (w 0x41b7836d10f9 0xfa41738006801b 0x5f2003c1390122 0x19dc058400f8122)))) (q (q (q (w 0x3400580050022 0x2e44013400d8062 0xe9c41981550eb6 0x4c4215808f13c2) (w 0x4e4099810d07c2 0x72008c091072a 0x2c00286bf0006 0x51c04e88d28027)) (q (w 0x230c1f481710642 0xd9404880050006 0x4c400780090002 0x183c35f80110026) (w 0x4b4005800500fe 0xe0048001001a 0x2c0028065010d 0x3c0034011801a))) (q (q (w 0x400880078262 0x47c003400f8012 0x4002800f0d7e 0xe001800b0012) (w 0x1d6c037836d1185 0x1fc3078e091066 0x21a003c53d06ca 0x340058005012e)) (w 0x400280070cee 0xc40058003001a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h50 h63 h89 h92 h105 h113 h123 h124 h125 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R (R (R u121 (R (R (R Z2945 u89 89) u105 105) u113 113) 121) u123 123) u125 125)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u116 := (R u124 (R u122 (R u92 Z3093 92) 122) 124)
  have u108 := (R u124 (R u122 (R u92 Z3094 92) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2186356 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z823 1),(R u50 Z1728 50),Z2753⟩,⟨⟨Z247,(R Z3942 u90 90),Z247,Z247⟩,Z1025,(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨⟨Z477,(R Z4022 u90 90),Z477,Z477⟩,Z1197,Z2225,Z3401⟩,⟨⟨Z696,Z4103,Z696,Z696⟩,(R (R Z1495 u89 89) u125 125),Z2456,Z3620⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,(R u50 Z879 50),Z1818,Z2773⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3962 u90 90),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1097 u30 30),Z2031,Z3160⟩,⟨⟨Z529,Z4040,Z529,Z529⟩,Z1223,(R u101 Z2304 101),Z3463⟩,⟨⟨(R u7 Z723 7),(R Z4129 u126 126),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1564,(R u50 Z2542 50),Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3901,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,(R (R Z1865 u108 108) u116 116),Z2839⟩,⟨⟨(R u7 Z344 7),(R Z3981 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1126,(R u57 Z2067 57),Z3279⟩,⟨⟨(R Z569 u28 28),Z4060,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2347,Z3527⟩,⟨⟨Z765,(R Z4151 u126 126),Z765,Z765⟩,Z1597,Z2618,Z3721⟩⟩,⟨⟨⟨Z158,(R Z3922 u106 106),Z158,Z158⟩,Z977,(R u37 Z1906 37),Z2881⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z3999 u90 90),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1167 71),(R Z2143 u58 58),Z3339⟩,⟨⟨Z629,Z4079,Z629,Z629⟩,(R (R Z1393 u89 89) u123 123),Z2411,Z3575⟩,⟨Z791,(R u92 Z1638 92),(R u50 Z2660 50),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3827,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u65 Z843 65),Z1751,(R u50 Z2758 50)⟩,⟨⟨Z267,Z3946,Z267,Z267⟩,(R Z1046 u5 5),(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57)⟩,⟨⟨Z493,(R Z4026 u90 90),Z493,Z493⟩,Z1202,Z2232,Z3428⟩,⟨⟨Z702,Z4109,Z702,Z702⟩,(R (R Z1499 u89 89) u125 125),Z2461,Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 Z884 50),Z1825,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u71 Z327 71),Z3966,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1103,Z2048,(R Z3179 u58 58)⟩,⟨⟨Z541,Z4045,Z541,Z541⟩,Z1228,Z2329,Z3500⟩,⟨⟨(R u71 Z736 71),(R Z4133 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1580,(R u50 Z2554 50),Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3906,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z947,(R (R Z1869 u108 108) u116 116),Z2850⟩,⟨⟨(R u71 Z366 71),Z3985,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1132 7),Z2086,Z3318⟩,⟨⟨(R u92 Z575 92),Z4065,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1341,Z2359,Z3534⟩,⟨⟨Z772,(R Z4161 u63 63),Z772,Z772⟩,Z1606,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3746⟩⟩,⟨⟨⟨Z162,Z3926,Z162,Z162⟩,(R Z991 u28 28),(R u37 Z1910 37),Z2885⟩,⟨⟨Z446,(R Z4008 u106 106),Z446,Z446⟩,(R u71 Z1174 71),Z2193,Z3353⟩,⟨⟨(R Z647 u69 69),Z4087,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u124 (R u92 Z1429 92) 124),Z2420,Z3589⟩,⟨Z797,(R Z1656 u128 128),(R u37 Z2703 37),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,Z866,Z1773,(R u50 Z2765 50)⟩,⟨⟨Z288,(R Z3951 u106 106),Z288,Z288⟩,Z1054,(R u101 (R u71 Z1988 71) 101),(R u57 Z3015 57)⟩,⟨⟨Z500,(R (R Z4032 u90 90) u126 126),Z500,Z500⟩,Z1210,Z2241,Z3437⟩,⟨⟨(R u7 Z707 7),(R Z4114 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1540,(R Z2485 u128 128),Z3652⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z914 u90 90) u114 114),Z1833,Z2807⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3971 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1107,Z2052,(R (R Z3184 u30 30) u58 58)⟩,⟨⟨Z548,Z4050,Z548,Z548⟩,(R u57 Z1242 57),Z2336,Z3509⟩,⟨⟨(R u71 Z745 71),(R (R Z4139 u63 63) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1586,(R (R u50 Z2563 50) u58 58),Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3910,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z964,(R u37 Z1883 37),Z2857⟩,⟨⟨Z386,Z3989,Z386,Z386⟩,(R u7 Z1141 7),Z2124,Z3324⟩,⟨⟨(R u92 Z589 92),Z4069,(R u92 Z589 92),(R u92 Z589 92)⟩,(R Z1362 u28 28),Z2382,Z3563⟩,⟨Z777,Z1626,(R (R Z2646 u113 113) u123 123),Z3754⟩⟩,⟨⟨⟨Z179,Z3932,Z179,Z179⟩,(R Z995 u28 28),(R u37 Z1915 37),(R Z2909 u128 128)⟩,⟨⟨Z453,Z4013,Z453,Z453⟩,Z1184,Z2214,Z3375⟩,⟨⟨(R Z675 u30 30),Z4093,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u124 (R u92 Z1440 92) 124),Z2432,Z3611⟩,⟨Z801,(R u37 (R u1 Z1678 1) 37),(R u37 Z2714 37),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,Z875,Z1799,Z2769⟩,⟨⟨(R u7 Z304 7),Z3956,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1067,Z2011,(R u57 Z3112 57)⟩,⟨⟨Z515,Z4036,Z515,Z515⟩,Z1219,(R u37 Z2290 37),Z3446⟩,⟨⟨(R u7 Z716 7),Z4122,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1555,(R u57 (R u50 Z2493 50) 57),Z3658⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3896,(R u65 Z67 65),(R u65 Z67 65)⟩,Z921,Z1842,Z2833⟩,⟨⟨(R u7 Z340 7),Z3976,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1115,Z2056,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z557,Z4055,Z557,Z557⟩,(R u57 Z1250 57),Z2342,Z3515⟩,⟨⟨(R u71 Z751 71),(R Z4145 u126 126),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1591,Z2594,Z3715⟩⟩,⟨⟨⟨Z153,Z3916,Z153,Z153⟩,Z970,(R u101 Z1892 101),Z2869⟩,⟨⟨Z410,Z3994,Z410,Z410⟩,(R u7 Z1149 7),(R Z2138 u58 58),Z3328⟩,⟨⟨(R Z621 u5 5),Z4074,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1366 u28 28),Z2395,Z3569⟩,⟨Z785,(R Z1631 u28 28),Z2653,Z3759⟩⟩,⟨⟨⟨Z186,(R Z3938 u63 63),Z186,Z186⟩,(R u92 Z1010 92),(R u101 Z1935 101),(R u57 Z2920 57)⟩,⟨⟨Z457,(R Z4018 u90 90),Z457,Z457⟩,Z1193,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3385⟩,⟨⟨Z682,(R Z4099 u126 126),Z682,Z682⟩,(R Z1470 u30 30),Z2438,Z3616⟩,⟨Z806,Z1723,(R u101 Z2729 101),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u1 Z830 1),(R u50 Z1729 50),(R u50 Z2754 50)⟩,⟨⟨Z261,Z3943,Z261,Z261⟩,Z1028,(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4023 u90 90),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,Z1199,Z2227,Z3424⟩,⟨⟨Z699,(R Z4105 u106 106),Z699,Z699⟩,(R (R Z1496 u89 89) u125 125),Z2457,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u50 Z880 50),Z1819,Z2783⟩,⟨⟨(R u71 Z319 71),Z3963,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1098 u30 30),Z2033,Z3161⟩,⟨⟨Z535,(R Z4041 u106 106),Z535,Z535⟩,Z1224,(R u101 Z2311 101),Z3469⟩,⟨⟨(R u7 Z725 7),(R Z4130 u63 63),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1565,(R u50 Z2544 50),Z3670⟩⟩,⟨⟨⟨Z87,(R Z3903 u90 90),Z87,Z87⟩,Z935,(R Z1866 u108 108),Z2841⟩,⟨⟨(R u71 Z362 71),Z3982,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1127,(R u57 Z2070 57),Z3280⟩,⟨⟨(R Z570 u28 28),Z4061,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R Z1312 u28 28) u58 58),Z2348,Z3528⟩,⟨⟨Z768,(R Z4152 u63 63),Z768,Z768⟩,Z1598,Z2619,Z3722⟩⟩,⟨⟨⟨Z159,Z3923,Z159,Z159⟩,Z980,(R u37 Z1907 37),Z2882⟩,⟨⟨Z440,Z4000,Z440,Z440⟩,(R u71 Z1169 71),Z2170,Z3341⟩,⟨⟨Z631,Z4080,Z631,Z631⟩,(R u92 Z1426 92),Z2414,Z3577⟩,⟨Z794,(R u92 Z1643 92),(R u50 Z2663 50),Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3828,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z849 65),(R (R Z1762 u106 106) u114 114),(R u50 Z2760 50)⟩,⟨⟨(R Z269 u5 5),Z3947,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1971 7) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z496,(R Z4027 u90 90),Z496,Z496⟩,Z1205,Z2234,Z3432⟩,⟨⟨Z703,Z4110,Z703,Z703⟩,Z1528,Z2463,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,Z891,Z1828,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u71 Z328 71),Z3967,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1104,Z2049,(R (R Z3180 u30 30) u58 58)⟩,⟨⟨Z545,Z4046,Z545,Z545⟩,Z1229,Z2330,Z3501⟩,⟨⟨(R u71 Z739 71),(R Z4135 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1581,(R u50 Z2557 50),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z950,(R (R Z1870 u108 108) u116 116),Z2853⟩,⟨⟨(R u71 Z368 71),Z3986,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1135 7),Z2118,Z3319⟩,⟨⟨(R u92 Z578 92),Z4066,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1358,Z2370,Z3545⟩,⟨⟨Z774,(R Z4163 u126 126),Z774,Z774⟩,Z1614,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3750⟩⟩,⟨⟨⟨Z163,Z3929,Z163,Z163⟩,(R Z992 u28 28),(R u37 Z1911 37),Z2888⟩,⟨⟨Z447,Z4009,Z447,Z447⟩,(R u71 Z1175 71),Z2194,Z3359⟩,⟨⟨(R Z651 u69 69),Z4088,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u124 (R u92 Z1430 92) 124),Z2424,Z3591⟩,⟨Z798,(R u37 (R u1 Z1666 1) 37),(R u37 Z2706 37),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 Z868 50),Z1787,(R u50 Z2766 50)⟩,⟨⟨Z289,Z3952,Z289,Z289⟩,Z1056,(R u101 (R u71 Z1997 71) 101),(R (R Z3024 u60 60) u63 63)⟩,⟨⟨Z503,(R (R Z4033 u63 63) u90 90),Z503,Z503⟩,Z1212,Z2276,Z3439⟩,⟨⟨(R u7 Z710 7),(R Z4115 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1552 u90 90) u126 126),(R (R Z2486 u108 108) u128 128),Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z916 u90 90) u114 114),Z1837,Z2813⟩,⟨⟨Z334,Z3972,Z334,Z334⟩,Z1108,Z2053,Z3257⟩,⟨⟨Z550,Z4051,Z550,Z550⟩,(R u57 Z1244 57),Z2339,Z3510⟩,⟨⟨(R u71 Z746 71),Z4140,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1588,(R (R u50 Z2565 50) u58 58),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3913,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z966,(R u37 Z1885 37),Z2858⟩,⟨⟨(R u1 Z389 1),(R Z3990 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1143 7),Z2126,Z3325⟩,⟨⟨(R Z594 u108 108),(R Z4070 u106 106),(R Z594 u108 108),(R Z594 u108 108)⟩,(R Z1363 u28 28),Z2383,Z3564⟩,⟨Z778,(R (R Z1627 u28 28) u30 30),(R u50 Z2648 50),Z3756⟩⟩,⟨⟨⟨Z180,(R Z3935 u126 126),Z180,Z180⟩,(R Z996 u28 28),(R u101 Z1932 101),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z454,(R Z4015 u126 126),Z454,Z454⟩,Z1187,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3380⟩,⟨⟨Z679,Z4094,Z679,Z679⟩,(R u92 (R Z1441 u90 90) 92),Z2434,Z3613⟩,⟨Z802,(R u101 (R u65 Z1692 65) 101),(R u37 Z2716 37),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3853,(R u65 Z32 65),(R u65 Z32 65)⟩,Z876,Z1813,(R u50 Z2770 50)⟩,⟨⟨(R u7 Z305 7),(R Z3958 u126 126),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1072 u69 69),Z2025,(R u57 Z3123 57)⟩,⟨⟨Z519,Z4037,Z519,Z519⟩,Z1220,(R u37 Z2291 37),Z3449⟩,⟨⟨(R u7 Z719 7),Z4124,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1556,(R u57 (R u50 Z2497 50) 57),Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3898,(R u65 Z68 65),(R u65 Z68 65)⟩,Z922,Z1843,Z2834⟩,⟨⟨(R u7 Z341 7),(R Z3978 u126 126),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1121,Z2057,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z559,(R Z4056 u106 106),Z559,Z559⟩,(R u57 Z1251 57),Z2343,Z3519⟩,⟨⟨Z758,(R Z4146 u63 63),Z758,Z758⟩,Z1592,Z2612,Z3716⟩⟩,⟨⟨⟨Z155,Z3919,Z155,Z155⟩,Z971,(R u101 Z1901 101),Z2874⟩,⟨⟨(R u65 Z415 65),Z3995,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1161 71),(R Z2140 u58 58),Z3333⟩,⟨⟨(R Z623 u5 5),Z4075,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u92 Z1372 92),(R Z2406 u63 63),Z3570⟩,⟨Z787,(R (R Z1632 u28 28) u30 30),Z2654,Z3760⟩⟩,⟨⟨⟨Z187,Z3939,Z187,Z187⟩,(R u92 Z1013 92),(R u101 Z1936 101),(R u57 Z2921 57)⟩,⟨⟨Z459,(R Z4019 u90 90),Z459,Z459⟩,Z1194,(R (R Z2221 u108 108) u123 123),Z3386⟩,⟨⟨Z685,(R Z4100 u126 126),Z685,Z685⟩,(R Z1472 u30 30),Z2439,Z3617⟩,⟨Z811,(R u50 Z1724 50),(R u101 Z2736 101),Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3825,(R u1 Z10 1),(R u1 Z10 1)⟩,Z833,(R u50 Z1732 50),Z2755⟩,⟨⟨Z264,Z3944,Z264,Z264⟩,Z1030,(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4024 u90 90),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1200,Z2228,Z3425⟩,⟨⟨Z700,Z4106,Z700,Z700⟩,(R Z1497 u125 125),Z2458,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3870,(R u1 Z37 1),(R u1 Z37 1)⟩,Z881,Z1822,Z2795⟩,⟨⟨(R u71 Z320 71),Z3964,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1100 u30 30),Z2034,Z3166⟩,⟨⟨Z538,Z4042,Z538,Z538⟩,Z1226,(R u101 Z2317 101),Z3477⟩,⟨⟨Z728,(R Z4131 u63 63),Z728,Z728⟩,(R Z1577 u63 63),(R u50 Z2547 50),Z3689⟩⟩,⟨⟨⟨Z88,(R Z3904 u90 90),Z88,Z88⟩,Z940,(R Z1867 u116 116),Z2843⟩,⟨⟨(R u71 Z364 71),Z3983,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1128,(R u57 Z2074 57),Z3284⟩,⟨⟨(R Z571 u28 28),(R Z4063 u126 126),(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1313 u30 30) u58 58),Z2349,Z3530⟩,⟨⟨Z770,Z4158,Z770,Z770⟩,Z1600,Z2620,Z3724⟩⟩,⟨⟨⟨Z160,Z3924,Z160,Z160⟩,Z986,(R u37 Z1908 37),Z2883⟩,⟨⟨Z443,Z4002,Z443,Z443⟩,(R u71 Z1171 71),Z2191,Z3351⟩,⟨⟨Z635,(R Z4085 u106 106),Z635,Z635⟩,(R u124 (R u92 Z1427 92) 124),Z2415,Z3578⟩,⟨Z795,(R u92 Z1644 92),Z2666,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z859 u89 89) u113 113),(R (R Z1763 u106 106) u114 114),Z2762⟩,⟨⟨Z285,Z3948,Z285,Z285⟩,Z1051,(R u37 (R u7 Z1973 7) 37),(R u57 Z3013 57)⟩,⟨⟨Z497,(R Z4029 u90 90),Z497,Z497⟩,Z1206,Z2236,Z3433⟩,⟨⟨Z704,(R Z4112 u126 126),Z704,Z704⟩,Z1529,(R (R Z2482 u108 108) u128 128),Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,Z902,Z1830,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u71 Z330 71),Z3968,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1105,Z2050,(R (R Z3181 u30 30) u58 58)⟩,⟨⟨Z546,(R Z4048 u126 126),Z546,Z546⟩,Z1233,Z2332,Z3505⟩,⟨⟨(R u71 Z740 71),(R Z4136 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1582,(R u50 Z2560 50),Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z956,(R u37 Z1874 37),Z2855⟩,⟨⟨(R u71 Z369 71),Z3987,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1137 7),Z2121,Z3321⟩,⟨⟨(R u92 Z580 92),Z4067,(R u92 Z580 92),(R u92 Z580 92)⟩,Z1359,(R (R Z2376 u106 106) u126 126),Z3546⟩,⟨⟨Z775,(R Z4164 u63 63),Z775,Z775⟩,Z1615,(R (R Z2643 u113 113) u116 116),Z3752⟩⟩,⟨⟨⟨Z164,Z3930,Z164,Z164⟩,Z993,(R u37 Z1912 37),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z450,Z4010,Z450,Z450⟩,Z1177,Z2195,Z3372⟩,⟨⟨Z652,Z4089,Z652,Z652⟩,(R u124 (R u92 Z1438 92) 124),Z2427,Z3609⟩,⟨Z799,(R u37 (R u1 Z1672 1) 37),(R u37 Z2710 37),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,Z869,Z1788,Z2767⟩,⟨⟨Z290,Z3953,Z290,Z290⟩,Z1058,(R u101 (R u71 Z1999 71) 101),(R u57 Z3110 57)⟩,⟨⟨Z509,Z4034,Z509,Z509⟩,Z1215,(R u37 Z2278 37),Z3443⟩,⟨⟨(R u7 Z713 7),Z4116,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1553,(R (R Z2487 u108 108) u128 128),Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,Z917,Z1839,(R Z2830 u63 63)⟩,⟨⟨(R u7 Z335 7),Z3973,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1109,Z2054,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z551,Z4053,Z551,Z551⟩,(R u57 Z1245 57),Z2340,Z3512⟩,⟨⟨(R u71 Z748 71),Z4142,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1589,(R (R u50 Z2566 50) u58 58),Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3914,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z968,(R u37 (R Z1888 u5 5) 37),Z2859⟩,⟨⟨(R u1 Z392 1),Z3991,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1146 7),Z2128,Z3326⟩,⟨⟨Z599,Z4071,Z599,Z599⟩,(R Z1364 u28 28),Z2386,Z3566⟩,⟨Z780,(R (R Z1628 u28 28) u30 30),(R u50 Z2650 50),Z3757⟩⟩,⟨⟨⟨Z183,(R Z3936 u126 126),Z183,Z183⟩,(R u92 Z1001 92),(R u101 Z1933 101),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z455,(R Z4016 u63 63),Z455,Z455⟩,Z1189,(R (R Z2218 u105 105) u108 108),Z3382⟩,⟨⟨Z680,Z4095,Z680,Z680⟩,Z1447,Z2435,Z3614⟩,⟨Z804,(R u101 (R u65 Z1698 65) 101),(R u37 Z2719 37),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u50 Z877 50),Z1814,(R u50 Z2771 50)⟩,⟨⟨(R u7 Z314 7),(R Z3959 u63 63),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1075 u69 69),Z2028,(R u57 Z3124 57)⟩,⟨⟨Z523,Z4038,Z523,Z523⟩,Z1221,(R u37 Z2294 37),Z3454⟩,⟨⟨(R u7 Z720 7),Z4125,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1558,(R u57 Z2499 57),Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3899,(R u65 Z69 65),(R u65 Z69 65)⟩,Z924,Z1844,Z2836⟩,⟨⟨(R u7 Z342 7),(R Z3979 u63 63),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1123,Z2059,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z564,Z4057,Z564,Z564⟩,(R u57 Z1253 57),Z2345,Z3521⟩,⟨⟨Z761,Z4148,Z761,Z761⟩,Z1594,Z2615,Z3718⟩⟩,⟨⟨⟨Z156,Z3920,Z156,Z156⟩,Z973,(R u101 (R Z1904 u69 69) 101),Z2875⟩,⟨⟨(R u65 Z418 65),(R Z3997 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1163 71),(R Z2141 u58 58),Z3335⟩,⟨⟨(R Z625 u5 5),(R Z4077 u126 126),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u92 Z1373 92),(R Z2408 u63 63),Z3572⟩,⟨Z788,(R u92 Z1633 92),Z2657,Z3762⟩⟩,⟨⟨⟨Z188,Z3940,Z188,Z188⟩,(R Z1019 u116 116),(R u101 Z1937 101),(R u57 Z2922 57)⟩,⟨⟨Z460,(R Z4020 u90 90),Z460,Z460⟩,Z1195,(R (R Z2222 u105 105) u123 123),Z3388⟩,⟨⟨Z688,(R Z4101 u63 63),Z688,Z688⟩,Z1487,Z2450,Z3618⟩,⟨(R u1 Z814 1),(R u50 Z1726 50),(R u101 Z2742 101),Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z840 65),Z1734,Z2757⟩,⟨⟨Z266,Z3945,Z266,Z266⟩,(R Z1044 u5 5),Z1957,(R u57 Z2927 57)⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z4025 u90 90) u106 106),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,Z1201,Z2230,Z3427⟩,⟨⟨Z701,Z4107,Z701,Z701⟩,(R (R Z1498 u89 89) u125 125),Z2460,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 Z882 50),Z1824,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u71 Z321 71),Z3965,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1102 u30 30),Z2035,Z3172⟩,⟨⟨Z540,Z4043,Z540,Z540⟩,Z1227,(R (R Z2325 u105 105) u125 125),Z3481⟩,⟨⟨(R u71 Z733 71),(R Z4132 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1579 u63 63),(R u50 Z2553 50),Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3905,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z943,(R (R Z1868 u108 108) u116 116),Z2847⟩,⟨⟨(R u71 Z365 71),Z3984,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1129,(R u57 Z2080 57),Z3317⟩,⟨⟨(R Z572 u28 28),(R Z4064 u63 63),(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2353,Z3531⟩,⟨⟨Z771,(R Z4160 u126 126),Z771,Z771⟩,Z1604,Z2639,Z3739⟩⟩,⟨⟨⟨Z161,Z3925,Z161,Z161⟩,Z989,(R u37 Z1909 37),Z2884⟩,⟨⟨Z444,Z4005,Z444,Z444⟩,(R u71 Z1172 71),Z2192,Z3352⟩,⟨⟨Z637,(R Z4086 u106 106),Z637,Z637⟩,(R u92 Z1428 92),Z2418,Z3579⟩,⟨Z796,(R u92 Z1649 92),Z2700,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,Z864,Z1765,(R u50 Z2764 50)⟩,⟨⟨Z287,Z3949,Z287,Z287⟩,Z1053,(R u37 (R u7 Z1974 7) 37),(R u57 Z3014 57)⟩,⟨⟨Z499,(R Z4030 u90 90),Z499,Z499⟩,Z1209,Z2238,Z3434⟩,⟨⟨Z705,(R Z4113 u63 63),Z705,Z705⟩,Z1534,(R (R Z2484 u108 108) u128 128),Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z912 u90 90) u114 114),Z1831,Z2806⟩,⟨⟨(R u71 Z331 71),Z3970,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1106,Z2051,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z547,(R Z4049 u63 63),Z547,Z547⟩,(R u57 Z1239 57),Z2335,Z3508⟩,⟨⟨(R u71 Z742 71),(R (R Z4138 u106 106) u126 126),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1583,(R (R u50 Z2562 50) u58 58),Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3909,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z958,(R u37 Z1876 37),Z2856⟩,⟨⟨(R u71 Z370 71),Z3988,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1139 7),Z2122,Z3322⟩,⟨⟨(R u92 Z586 92),Z4068,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1360,(R (R Z2380 u106 106) u126 126),Z3550⟩,⟨⟨Z776,(R (R Z4167 u63 63) u126 126),Z776,Z776⟩,Z1616,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3753⟩⟩,⟨⟨⟨Z178,Z3931,Z178,Z178⟩,(R Z994 u28 28),(R u37 Z1913 37),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z452,Z4012,Z452,Z452⟩,Z1182,Z2196,Z3373⟩,⟨⟨Z667,Z4090,Z667,Z667⟩,(R u124 (R u92 Z1439 92) 124),Z2430,Z3610⟩,⟨Z800,(R u37 (R u1 Z1677 1) 37),(R u37 Z2712 37),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 Z873 50),Z1791,Z2768⟩,⟨⟨Z293,Z3955,Z293,Z293⟩,Z1064,(R u101 (R u71 Z2000 71) 101),(R u57 Z3111 57)⟩,⟨⟨Z512,Z4035,Z512,Z512⟩,Z1217,(R u37 Z2285 37),Z3445⟩,⟨⟨(R u7 Z714 7),Z4118,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1554,(R u57 (R u50 Z2490 50) 57),Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3895,(R u65 Z65 65),(R u65 Z65 65)⟩,Z919,Z1840,(R Z2832 u63 63)⟩,⟨⟨(R u7 Z339 7),Z3975,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1111,Z2055,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z553,Z4054,Z553,Z553⟩,(R u57 Z1248 57),Z2341,Z3514⟩,⟨⟨(R u71 Z749 71),Z4143,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1590,(R (R u50 Z2567 50) u58 58),Z3713⟩⟩,⟨⟨⟨Z141,Z3915,Z141,Z141⟩,Z969,(R u101 Z1891 101),Z2865⟩,⟨⟨(R u1 Z405 1),Z3992,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1148 7),Z2135,Z3327⟩,⟨⟨Z611,Z4072,Z611,Z611⟩,(R Z1365 u28 28),Z2389,Z3568⟩,⟨Z782,(R (R Z1629 u28 28) u30 30),(R u50 Z2651 50),Z3758⟩⟩,⟨⟨⟨Z185,(R Z3937 u63 63),Z185,Z185⟩,(R u92 Z1004 92),(R u101 Z1934 101),(R u57 Z2919 57)⟩,⟨⟨Z456,(R Z4017 u90 90),Z456,Z456⟩,Z1191,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3384⟩,⟨⟨Z681,Z4096,Z681,Z681⟩,(R Z1469 u30 30),Z2437,Z3615⟩,⟨Z805,Z1712,Z2722,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z878,Z1817,(R u50 Z2772 50)⟩,⟨⟨(R u7 Z316 7),Z3960,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1076,Z2030,(R Z3129 u63 63)⟩,⟨⟨Z526,Z4039,Z526,Z526⟩,Z1222,Z2299,Z3456⟩,⟨⟨(R u7 Z722 7),(R Z4128 u126 126),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1559,(R u57 Z2503 57),Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3900,(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,Z1851,Z2837⟩,⟨⟨(R u7 Z343 7),Z3980,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1125,Z2060,Z3278⟩,⟨⟨(R Z567 u28 28),Z4058,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2346,Z3524⟩,⟨⟨Z764,Z4149,Z764,Z764⟩,Z1595,Z2616,Z3719⟩⟩,⟨⟨⟨Z157,(R Z3921 u106 106),Z157,Z157⟩,Z974,Z1905,Z2880⟩,⟨⟨(R u65 Z424 65),(R Z3998 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1165 71),(R Z2142 u58 58),Z3337⟩,⟨⟨Z628,(R Z4078 u63 63),Z628,Z628⟩,(R u92 Z1375 92),Z2409,Z3574⟩,⟨Z790,(R u92 Z1637 92),(R u50 Z2659 50),Z3763⟩⟩,⟨⟨⟨Z191,Z3941,Z191,Z191⟩,Z1023,(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨⟨Z467,(R Z4021 u90 90),Z467,Z467⟩,Z1196,Z2224,Z3390⟩,⟨⟨Z691,(R Z4102 u63 63),Z691,Z691⟩,(R Z1494 u89 89),Z2453,Z3619⟩,⟨(R u1 Z817 1),Z1727,(R (R Z2748 u113 113) u125 125),Z3820⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
