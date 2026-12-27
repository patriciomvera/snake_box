import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2225677 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10469343260) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 5839167571) (lf 974935)) (node (node (lf 1302663) (lf 12483067962) (lf 1302663) (lf 1302663)) (lf 1499315) (lf 119311441764553) (lf 2105537)) (node (lf 118209782145171) (lf 1564735) (lf 8265145767599913156766) (lf 3408201)) (node (lf 14966595743) (lf 56630687899719) (lf 7047258185) (lf 3473785))) (node (node (node (lf 78582687194285503361908741) (lf 100066832859176) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 128104447385737) (lf 102762974726248130400632900) (lf 8523833451)) (node (node (lf 14027071633) (lf 1597519) (lf 14027071633) (lf 14027071633)) (lf 1499191) (lf 6241869907) (lf 3522821)) (node (lf 720660063086346376) (lf 140200686117047) (lf 9445746397716005191888) (lf 3391829)) (node (lf 106113677910173) (lf 114912455614661) (lf 69826438324271) (lf 10470088732))) (node (node (node (lf 1368199) (lf 12885426220) (lf 1368199) (lf 1368199)) (lf 11068316684945203691532) (lf 103367511405016791359471638) (lf 140754267373756)) (node (node (lf 46731190509587) (lf 117661166649416) (lf 46731190509587) (lf 46731190509587)) (lf 532535) (lf 53332555816989) (lf 3195163)) (node (lf 981871590655615122) (lf 8657575985) (lf 13134604255219359170628) (lf 3408225)) (node (lf 8265006124671624773776) (lf 745551) (lf 1712305) (lf 1695751))) (node (node (node (lf 6198790635083801870468) (lf 13893025846) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040583343) (lf 5973401685) (lf 9445881521099734106302)) (node (node (lf 14295474325) (lf 17047347326) (lf 14295474325) (lf 14295474325)) (lf 9224227824150620029098) (lf 53332690034775) (lf 3309881)) (node (lf 103914386137229) (lf 1728707) (lf 131407143526567) (lf 3359083)) (node (lf 55528357404707) (lf 1712335) (lf 2023651) (lf 10200907800)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 5839151123) (lf 8523800631)) (node (node (lf 1695919) (lf 13087801408) (lf 1695919) (lf 1695919)) (lf 12550856883) (lf 119311441666201) (lf 3187075)) (node (lf 7896026205551422750854) (lf 69823350956087) (lf 1843297) (lf 3195211)) (node (lf 12819095703) (lf 7896134315035445444742) (lf 15638257865) (lf 3219847))) (node (node (node (lf 10000375941) (lf 13087604776) (lf 10000375941) (lf 10000375941)) (lf 1044931881915957384) (lf 102762974726246480931749908) (lf 8255135803)) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (lf 3691307031) (lf 14967087323) (lf 3162383)) (node (lf 972865490711134344) (lf 105015911309471) (lf 9445746397715736690848) (lf 3539285)) (node (lf 123708011454623) (lf 119311039013063) (lf 17114718439) (lf 1105964))) (node (node (node (lf 40134925950981) (lf 647212) (lf 40134925950981) (lf 40134925950981)) (lf 7449485359) (lf 119311441649815) (lf 69827243663455)) (node (node (lf 46731190509573) (lf 139651399532616) (lf 46731190509573) (lf 46731190509573)) (lf 532505) (lf 53332555702301) (lf 3522845)) (node (lf 18143888236565) (lf 1153027620231151792) (lf 13134604255219358924836) (lf 3539297)) (node (lf 3422871587) (lf 1794255) (lf 958547) (lf 14228185172))) (node (node (node (lf 24740957888517) (lf 12214632502) (lf 24740957888517) (lf 24740957888517)) (lf 106114751783081) (lf 53332287348761) (lf 2105473)) (node (node (lf 47830433718291) (lf 126458065109076) (lf 47830433718291) (lf 47830433718291)) (lf 35738222026797) (lf 69825498701855) (lf 3350935)) (node (lf 8117414157133615890572) (lf 55530505183301) (lf 9076870068535266394310) (lf 3285391)) (node (lf 11342749859) (lf 1712209) (lf 2056403) (lf 10201096216)))) (node (node (node (node (lf 1597587) (lf 13892812828) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 14295916691) (lf 17114783959)) (node (node (lf 3288473609) (lf 116561118134336) (lf 3288473609) (lf 3288473609)) (lf 12685041829) (lf 123709622395033) (lf 3285391)) (node (lf 88520954929301) (lf 69823216705583) (lf 106389051217826615441096736) (lf 3440973)) (node (lf 53328528793629) (lf 44535120453701) (lf 128108541313192) (lf 3408255))) (node (node (node (lf 13221798021) (lf 116559507521576) (lf 13221798021) (lf 13221798021)) (lf 58827831877675) (lf 990910679573217476) (lf 17114816731)) (node (node (lf 10134659219) (lf 1597540) (lf 10134659219) (lf 10134659219)) (lf 135802505322663) (lf 14967070931) (lf 3293455)) (node (lf 32437673631771) (lf 140200551833775) (lf 7181475939) (lf 3473751)) (node (lf 123705863938193) (lf 8560262142083443769540) (lf 1144045712428351662) (lf 12483354682))) (node (node (node (lf 92918464454789) (lf 819244) (lf 92918464454789) (lf 92918464454789)) (lf 7449600047) (lf 8191327264458147414166) (lf 115457138711704186634747966)) (node (node (lf 10537312403) (lf 14362992726) (lf 10537312403) (lf 10537312403)) (lf 94902964506261946789871642) (lf 15101305051) (lf 3227943)) (node (lf 51129237020685) (lf 1153027620096835744) (lf 61029942616103) (lf 3457381)) (node (lf 12013838499) (lf 6241787981) (lf 1007715) (lf 819207))) (node (node (node (lf 253969) (lf 12482797626) (lf 253969) (lf 253969)) (lf 12953460905) (lf 6510288981) (lf 8657838145)) (node (node (lf 84023517438318590189256710) (lf 126458199326806) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953559227) (lf 123710025195735) (lf 3506497)) (node (lf 6375612447) (lf 46734412128261) (lf 9076870068535266164902) (lf 3359091)) (node (lf 56627600613411) (lf 12396576851988690042896) (lf 1728691) (lf 13892780056)))) (node (node (node (node (lf 872488965) (lf 10469802012) (lf 872488965) (lf 872488965)) (lf 92919941079177) (lf 8043744303020015894674) (lf 16577650871)) (node (node (lf 10805715081) (lf 126456722931776) (lf 10805715081) (lf 10805715081)) (lf 12617924756) (lf 1008925627905540248) (lf 3350935)) (node (lf 119307817394327) (lf 106115691405471) (lf 123710025212065) (lf 3342673)) (node (lf 53328528777233) (lf 99135754527527676485877828) (lf 7181459499) (lf 3539327))) (node (node (node (lf 319495) (lf 126455112319016) (lf 319495) (lf 319495)) (lf 26941055131661) (lf 990910679573102740) (lf 2056381)) (node (node (lf 7748434236364146507923) (lf 17047249022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1107986125593821334) (lf 16846119067) (lf 3211543)) (node (lf 87421711769747) (lf 9371806279240076607646) (lf 15504007331) (lf 3277149)) (node (lf 123708011454617) (lf 8560262142083443769480) (lf 16040927409) (lf 1105987))) (node (node (node (lf 92919001391241) (lf 12214362166) (lf 92919001391241) (lf 92919001391241)) (lf 16040468655) (lf 9076798001593970114710) (lf 140204578693311)) (node (node (lf 10268876933) (lf 1695844) (lf 10268876933) (lf 10268876933)) (lf 94905178115550791936065562) (lf 15101304989) (lf 3359031)) (node (lf 103914654638235) (lf 680003) (lf 108203214755541699262988326) (lf 3408231)) (node (lf 15235113123) (lf 663631) (lf 811059) (lf 17046683655))) (node (node (node (lf 9961593105864873607174) (lf 13893058618) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959873587) (lf 6510288969) (lf 17249067233)) (node (node (lf 100615985504407) (lf 139653010145376) (lf 100615985504407) (lf 100615985504407)) (lf 12953559197) (lf 123710025162911) (lf 3195205)) (node (lf 6375858207) (lf 117111478853765) (lf 57731273498697) (lf 3375481)) (node (lf 88859811084653856798556166) (lf 14027399313) (lf 7852564565) (lf 10201366552))))) (node (node (node (node (node (lf 1106053) (lf 100066027552796) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 6107603027) (lf 974903)) (node (node (lf 1433735) (lf 126456320278586) (lf 1433735) (lf 1433735)) (lf 1532083) (lf 119311441764505) (lf 17248821441)) (node (lf 118209782210711) (lf 35738356244511) (lf 9371954918371161129118) (lf 3457353)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 7047258153) (lf 3506553))) (node (node (node (lf 10000343173) (lf 102265856147496) (lf 10000343173) (lf 10000343173)) (lf 792726454291169416) (lf 102762089264516544363790356) (lf 8523833435)) (node (node (lf 14027202705) (lf 1695939) (lf 14027202705) (lf 14027202705)) (lf 3691405335) (lf 8255152219) (lf 3547567)) (node (lf 7969714099905612644488) (lf 140200686117039) (lf 8302034753247350751392) (lf 3424597)) (node (lf 123705863954589) (lf 119310502125765) (lf 69826438291503) (lf 11274616839))) (node (node (node (lf 1630343) (lf 548908) (lf 1630343) (lf 1630343)) (lf 11068316686594672459788) (lf 103367511432038939215052822) (lf 2089087)) (node (node (lf 15944596496389) (lf 123158724870216) (lf 15944596496389) (lf 15944596496389)) (lf 450601) (lf 51133398294557) (lf 3244315)) (node (lf 981886983952629915) (lf 96718788228421268288176160) (lf 13134604255219359170596) (lf 3440993)) (node (lf 1335331) (lf 876623) (lf 1153052362061512880) (lf 1105999))) (node (node (node (lf 7379382255801213173892) (lf 116560447045686) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1450033) (lf 48934106603545) (lf 9445881521099733975230)) (node (node (lf 14295408773) (lf 117661971955796) (lf 14295408773) (lf 14295408773)) (lf 9224227824150620029082) (lf 69825498701915) (lf 3359035)) (node (lf 6936696433977169445004) (lf 1859779) (lf 127008828350631) (lf 3441003)) (node (lf 55528357437477) (lf 1695943) (lf 2023635) (lf 100065759117336)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 102157552558725185994768402) (lf 7986798679)) (node (node (lf 927837191354318982) (lf 109964048269376) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282388643) (lf 123709622493385) (lf 3195139)) (node (lf 1253401) (lf 69823350956079) (lf 70925010329681) (lf 3244363)) (node (lf 14966579351) (lf 8486430125394151096454) (lf 15638257833) (lf 3416479))) (node (node (node (lf 11074117765) (lf 109962437656616) (lf 11074117765) (lf 11074117765)) (lf 1044931881915941000) (lf 102762974726248130400518164) (lf 2089211)) (node (node (lf 3422724115) (lf 14362894422) (lf 3422724115) (lf 3422724115)) (lf 93696104730988573316399126) (lf 14832853203) (lf 3211535)) (node (lf 972865490711117960) (lf 140200551866551) (lf 9445746396616225063072) (lf 3359063)) (node (lf 88521223381137) (lf 114912455614601) (lf 16040911023) (lf 12214255623))) (node (node (node (lf 40134926016521) (lf 1695788) (lf 40134926016521) (lf 40134926016521)) (lf 7449468971) (lf 122609976631495) (lf 69827243663423)) (node (node (lf 86321931657363) (lf 14227767375) (lf 86321931657363) (lf 86321931657363)) (lf 335897) (lf 51132995575837) (lf 3359011)) (node (lf 51129505521691) (lf 1153027620231151776) (lf 1892455) (lf 3375461)) (node (lf 87650737709102135901454371) (lf 1794243) (lf 1007735) (lf 14362001415))) (node (node (node (lf 42334217805837) (lf 126456051843126) (lf 42334217805837) (lf 42334217805837)) (lf 11879702697) (lf 5973401673) (lf 8658083937)) (node (node (lf 47832446984211) (lf 139652204838996) (lf 47832446984211) (lf 47832446984211)) (lf 35738222026781) (lf 69825364451415) (lf 3375425)) (node (lf 1302559) (lf 55531042054213) (lf 9076870068535266394278) (lf 3309935)) (node (lf 11342749829) (lf 53331750395977) (lf 2056371) (lf 13087473688)))) (node (node (node (node (lf 1597603) (lf 116558702215196) (lf 1597603) (lf 1597603)) (lf 22542605918217) (lf 14698602707) (lf 17114783927)) (node (node (lf 5435957257) (lf 117660629778496) (lf 5435957257) (lf 5435957257)) (lf 12013838485) (lf 1008925627905638600) (lf 3293443)) (node (lf 84122774184073) (lf 69823216705567) (lf 106390194929471084095537184) (lf 3457357)) (node (lf 53330676293663) (lf 40136939708425) (lf 7449960547) (lf 3441023))) (node (node (node (lf 1105927) (lf 117659019165736) (lf 1105927) (lf 1105927)) (lf 11678343330) (lf 990910679573217428) (lf 17114816699)) (node (node (lf 10403094675) (lf 15435874371) (lf 10403094675) (lf 10403094675)) (lf 855784546461073558) (lf 16846151899) (lf 3326223)) (node (lf 32437539397651) (lf 140200551833759) (lf 6778806307) (lf 3490135)) (node (lf 123708011454621) (lf 7969930299079227113608) (lf 1958121) (lf 12885426183))) (node (node (node (lf 92919001325701) (lf 17046683692) (lf 92919001325701) (lf 92919001325701)) (lf 11879702699) (lf 9076798002144061571222) (lf 115457138711704186634616894)) (node (node (lf 14295408787) (lf 15033172047) (lf 14295408787) (lf 14295408787)) (lf 94905178124558541550665770) (lf 14832853205) (lf 3309863)) (node (lf 85835946946058649289785356) (lf 1597507) (lf 61029808365639) (lf 3506533)) (node (lf 15235063971) (lf 6241755205) (lf 1007699) (lf 1106020))) (node (node (node (lf 647185) (lf 13087752250) (lf 647185) (lf 647185)) (lf 11879653521) (lf 53332287332377) (lf 2105599)) (node (node (lf 87421443301523) (lf 139652339056726) (lf 87421443301523) (lf 87421443301523)) (lf 12953559227) (lf 140202833862875) (lf 3522881)) (node (lf 6375596059) (lf 55531042021381) (lf 9076870067985174806694) (lf 3391859)) (node (lf 56628540153895) (lf 12396644407632502292496) (lf 1126035161941164210) (lf 116558433779736)))) (node (node (node (node (lf 2483200005) (lf 126454307012636) (lf 2483200005) (lf 2483200005)) (lf 128104447402149) (lf 1744981) (lf 1144050110474928310)) (node (node (lf 11879456905) (lf 139650862661696) (lf 11879456905) (lf 11879456905)) (lf 11946721428) (lf 1008925627771322520) (lf 3416479)) (node (lf 119307280507017) (lf 140200686117051) (lf 123709890961569) (lf 3227987)) (node (lf 53330676293661) (lf 99135754527523827993837576) (lf 13355992209000575549482) (lf 10200743943))) (node (node (node (lf 581639) (lf 139649252048936) (lf 581639) (lf 581639)) (lf 26941055082509) (lf 1761367) (lf 2105533)) (node (node (lf 1220629) (lf 13422420040) (lf 1220629) (lf 1220629)) (lf 1107989974220062870) (lf 9224371956933029675162) (lf 3277079)) (node (lf 120407194837147) (lf 1581121) (lf 126459072495778) (lf 3318163)) (node (lf 123708011454609) (lf 8560262142083443753096) (lf 2105577) (lf 1597575))) (node (node (node (lf 110511187435657) (lf 13087719478) (lf 110511187435657) (lf 110511187435657)) (lf 12819226795) (lf 1777753) (lf 140204310388927)) (node (node (lf 117108257235077) (lf 15435874383) (lf 117108257235077) (lf 117108257235077)) (lf 94905178124557991190806554) (lf 14832803997) (lf 3408183)) (node (lf 121506572230805) (lf 811075) (lf 108203214782563297027211302) (lf 3424615)) (node (lf 8338730055520019054755) (lf 647239) (lf 679987) (lf 17046757502))) (node (node (node (lf 1187975) (lf 116560715481146) (lf 1187975) (lf 1187975)) (lf 3691405331) (lf 6510288921) (lf 17249067201)) (node (node (lf 118208171548823) (lf 15435874404) (lf 118208171548823) (lf 118208171548823)) (lf 1581245) (lf 140202833862815) (lf 3211591)) (node (lf 10805829787) (lf 109964384813188) (lf 57731273498665) (lf 3408249)) (node (lf 100616656707747) (lf 15101206673) (lf 2023543) (lf 126454038577176))))) (node (node (node (node (node (lf 1204357) (lf 102265050841116) (lf 1204357) (lf 1204357)) (lf 100617059360931) (lf 5704933395) (lf 8523800679)) (node (node (lf 1433759) (lf 139650460008506) (lf 1433759) (lf 1433759)) (lf 1466531) (lf 123709622509769) (lf 17248821441)) (node (lf 6715326495144419672198) (lf 69823350956091) (lf 9371954918370892693662) (lf 3490121)) (node (lf 12819095707) (lf 98531217785703672605851654) (lf 57731139051561) (lf 3539321))) (node (node (node (lf 11074084997) (lf 105564391079976) (lf 11074084997) (lf 11074084997)) (lf 1044931881915957412) (lf 102762974726248130400632852) (lf 8523833403)) (node (node (lf 7674638256168252833928) (lf 14227767363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228309031) (lf 8255168603) (lf 3383707)) (node (lf 972865490711134356) (lf 140200686117023) (lf 9445746397716005191840) (lf 3473749)) (node (lf 106113677910169) (lf 128106595147973) (lf 13503516619794991923246) (lf 11275395112))) (node (node (node (lf 1122313) (lf 1597484) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 119311441748167) (lf 70927023726687)) (node (node (lf 46731190542357) (lf 13422592072) (lf 46731190542357) (lf 46731190542357)) (lf 450585) (lf 53332555767885) (lf 3391773)) (node (lf 981886983952621714) (lf 106115691421873) (lf 13134550210374361710628) (lf 3490145)) (node (lf 2617548835) (lf 876635) (lf 1007733) (lf 1695879))) (node (node (node (lf 7379454313395251101828) (lf 117659958689846) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737416622125) (lf 53332287348809) (lf 9445881521099197104318)) (node (node (lf 7822122132367603810436) (lf 123159530176596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 9224218816401005428890) (lf 53332690034719) (lf 3391803)) (node (lf 8117414157133615939732) (lf 1613893) (lf 131407143297191) (lf 3211631)) (node (lf 55528088969221) (lf 1827023) (lf 2023603) (lf 102264782405656)))) (node (node (node (node (lf 1335431) (lf 109961632350236) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 14430150867) (lf 7986798647)) (node (node (lf 1187857) (lf 12885549120) (lf 1187857) (lf 1187857)) (lf 12282388627) (lf 123709622493337) (lf 3227907)) (node (lf 1677910025) (lf 69823350956063) (lf 70925010329633) (lf 3260747)) (node (lf 14966841503) (lf 8486466157489704943750) (lf 128108608430249) (lf 3359103))) (node (node (node (lf 11074183301) (lf 11274936360) (lf 11074183301) (lf 11074183301)) (lf 32438747504683) (lf 121510599237843) (lf 2056411)) (node (node (lf 5570207763) (lf 15033983072) (lf 5570207763) (lf 5570207763)) (lf 105015642841255) (lf 16846135515) (lf 3244303)) (node (lf 1269787) (lf 140200551866543) (lf 1859683) (lf 3408215)) (node (lf 106113677893785) (lf 119310502125705) (lf 17114718383) (lf 12214919222))) (node (node (node (lf 79790579942186610048679940) (lf 14227767340) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243495) (lf 135804653068487) (lf 69826438225983)) (node (node (lf 10268876947) (lf 14228774996) (lf 10268876947) (lf 10268876947)) (lf 1405158271735889944) (lf 12839366271999406604316) (lf 3457315)) (node (lf 15944730714125) (lf 9445602264933595480224) (lf 57731273482311) (lf 3391845)) (node (lf 11208532131) (lf 14631420098) (lf 974947) (lf 14362402902))) (node (node (node (lf 9664831620) (lf 139650191573046) (lf 9664831620) (lf 9664831620)) (lf 12953460911) (lf 5973401625) (lf 8658083905)) (node (node (lf 47832447049751) (lf 123159664394326) (lf 47832447049751) (lf 47832447049751)) (lf 33539064438813) (lf 69825364418591) (lf 3408193)) (node (lf 2214846487) (lf 55530236715013) (lf 8781695141208057757862) (lf 3342703)) (node (lf 92370051022980) (lf 53331750395921) (lf 1859795) (lf 109961363914776)))) (node (node (node (node (lf 873787397950718084) (lf 117658213859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288670217) (lf 14430134419) (lf 16577781975)) (node (node (lf 5436088337) (lf 123158187999296) (lf 5436088337) (lf 5436088337)) (lf 12684927125) (lf 1008925627905638552) (lf 3318163)) (node (lf 119307280507029) (lf 106115691405495) (lf 106390194929471083827036192) (lf 3178833)) (node (lf 53328528777241) (lf 57729796874311) (lf 8255299691) (lf 3473791))) (node (node (node (lf 73735) (lf 123156577386536) (lf 73735) (lf 73735)) (lf 12483674283) (lf 972894631594852500) (lf 16846119099)) (node (node (lf 14161191059) (lf 15436636262) (lf 14161191059) (lf 14161191059)) (lf 1107989974220161190) (lf 14967070875) (lf 3490065)) (node (lf 50031738724379) (lf 7084410014100092207262) (lf 7181492323) (lf 3359067)) (node (lf 106113677861009) (lf 8560226109437932765320) (lf 1958097) (lf 12886007872))) (node (node (node (lf 110511187370117) (lf 102266795671606) (lf 110511187370117) (lf 110511187370117)) (lf 11879702695) (lf 9076770979996205891734) (lf 115457138711704186097745982)) (node (node (lf 86321931657349) (lf 15034081376) (lf 86321931657349) (lf 86321931657349)) (lf 94905178124558541550665754) (lf 14832853149) (lf 3326247)) (node (lf 85837127663781805736280084) (lf 565315) (lf 108203214782563847118798918) (lf 3539301)) (node (lf 12013854883) (lf 12249052440094493409292) (lf 1007667) (lf 15435874311))) (node (node (node (lf 647199) (lf 109963645616186) (lf 647199) (lf 647199)) (lf 12953460881) (lf 5973385289) (lf 17249067233)) (node (node (lf 100615582834835) (lf 15033204832) (lf 100615582834835) (lf 100615582834835)) (lf 12685107357) (lf 123710025195679) (lf 3547567)) (node (lf 4228112407) (lf 97926090784102505085681668) (lf 1908841) (lf 3473779)) (node (lf 56628540137507) (lf 15101206729) (lf 958565) (lf 117657945423896)))) (node (node (node (node (lf 4630683653) (lf 139648446742556) (lf 4630683653) (lf 4630683653)) (lf 97318121824393) (lf 46734814781461) (lf 13872528069060857757784)) (node (node (lf 14026940553) (lf 13422362691) (lf 14026940553) (lf 14026940553)) (lf 103366039732372) (lf 1794139) (lf 3449251)) (node (lf 88520954912905) (lf 106115691372719) (lf 141302345474209) (lf 3277139)) (node (lf 53330676293649) (lf 99135754527527676485877768) (lf 1957999) (lf 10201653272))) (node (node (node (lf 1122439) (lf 12214255660) (lf 1122439) (lf 1122439)) (lf 11068316686594672508964) (lf 103367511432038939215151174) (lf 17248788669)) (node (node (lf 15944596496403) (lf 13893173320) (lf 15944596496403) (lf 15944596496403)) (lf 9076653868811560468630) (lf 1810525) (lf 3293463)) (node (lf 102815008776339) (lf 4362592305) (lf 57731139264581) (lf 3342687)) (node (lf 7084274890716363292816) (lf 647245) (lf 1908945) (lf 13422362631))) (node (node (node (lf 110512261177481) (lf 109963377180726) (lf 110512261177481) (lf 110512261177481)) (lf 12819226791) (lf 53332287348821) (lf 140203773386943)) (node (node (lf 14295441557) (lf 15436734566) (lf 14295441557) (lf 14295441557)) (lf 105016045559979) (lf 1008927827197329564) (lf 3424567)) (node (lf 121506840682645) (lf 1614019) (lf 128108608413863) (lf 3457383)) (node (lf 1351717) (lf 778319) (lf 111830139851395718072385586) (lf 85772107743256))) (node (node (node (lf 1302673) (lf 117660227125306) (lf 1302673) (lf 1302673)) (lf 3959840803) (lf 5973286937) (lf 141304358772929)) (node (node (lf 118209782161559) (lf 17046683748) (lf 118209782161559) (lf 118209782161559)) (lf 12953559197) (lf 140202699612375) (lf 3227975)) (node (lf 10805829783) (lf 116561454579844) (lf 7047274569) (lf 3424633)) (node (lf 127004935774371) (lf 1008921229322158224) (lf 1040503) (lf 139648178307096))))) (node (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (lf 127005875298467) (lf 6107619411) (lf 8523800663)) (node (node (lf 1695903) (lf 12885450816) (lf 1695903) (lf 1695903)) (lf 1466515) (lf 123709622509721) (lf 3162371)) (node (lf 7895918115861830975622) (lf 35738356211743) (lf 9371950412022486253726) (lf 3162443)) (node (lf 14966579355) (lf 127008023060679) (lf 7047028777) (lf 3187075))) (node (node (node (lf 13221568645) (lf 11274838056) (lf 13221568645) (lf 13221568645)) (lf 1044928033423917192) (lf 102762974708232082422267924) (lf 8255266875)) (node (node (lf 1204243) (lf 14228676692) (lf 1204243) (lf 1204243)) (lf 4228309015) (lf 104576584825608357357961242) (lf 3293449)) (node (lf 972861642219094152) (lf 105015911309487) (lf 9445746397716005126304) (lf 3490133)) (node (lf 123705863954585) (lf 110514274869385) (lf 13503584176538449985582) (lf 360455))) (node (node (node (lf 40133852209157) (lf 13422362668) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 122610110881943) (lf 70927023726655)) (node (node (lf 46730922074117) (lf 126457259802696) (lf 46730922074117) (lf 46730922074117)) (lf 532521) (lf 53332555767837) (lf 3440925)) (node (lf 1286173) (lf 141300197744801) (lf 107598678058756990325784612) (lf 3514795)) (node (lf 2886000675) (lf 12175328519692063703106) (lf 958563) (lf 14227767303))) (node (node (node (lf 24740957921293) (lf 123157516910646) (lf 24740957921293) (lf 24740957921293)) (lf 35737416605713) (lf 6510288983) (lf 9445881518900173848766)) (node (node (lf 1237015) (lf 14227898452) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 69825498701911) (lf 3522875)) (node (lf 8117414157133615939724) (lf 46734412161093) (lf 135805189808295) (lf 3244399)) (node (lf 55528357404677) (lf 1958095) (lf 2056419) (lf 105563317338136)))) (node (node (node (node (lf 1335443) (lf 10469629980) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 14698586323) (lf 17114783975)) (node (node (lf 5435957261) (lf 13893107776) (lf 5435957261) (lf 5435957261)) (lf 12550824083) (lf 119311307448473) (lf 3252619)) (node (lf 84628054144109948558278664) (lf 69823216705591) (lf 106390194929471084095537232) (lf 3342667)) (node (lf 1318945) (lf 1646665) (lf 15638012073) (lf 3383707))) (node (node (node (lf 13221666949) (lf 13892911144) (lf 13221666949) (lf 13221666949)) (lf 32438613270563) (lf 121510599237781) (lf 2056379)) (node (node (lf 82814444134824463330082835) (lf 819267) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105015642742935) (lf 14832853147) (lf 3260687)) (node (lf 17044376608787) (lf 140200551866527) (lf 6913040483) (lf 3424599)) (node (lf 106113677893777) (lf 128106595147913) (lf 140203773452463) (lf 12482723847))) (node (node (node (lf 84122371432581) (lf 14362001452) (lf 84122371432581) (lf 84122371432581)) (lf 7449468967) (lf 9076798002144061571270) (lf 115457138711704186634747998)) (node (node (lf 117108257235091) (lf 14362001487) (lf 117108257235091) (lf 117108257235091)) (lf 1531963) (lf 12839352759550854397980) (lf 3211559)) (node (lf 51129237069845) (lf 1153027620231053472) (lf 61029942616135) (lf 3424613)) (node (lf 11476967587) (lf 5436448837) (lf 974931) (lf 15033491552))) (node (node (node (lf 10470137988) (lf 105565599039546) (lf 10470137988) (lf 10470137988)) (lf 106114751733905) (lf 53332287332425) (lf 70927023611969)) (node (node (lf 84022336846697872777953286) (lf 14362116182) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35738221912093) (lf 105785658223678075989245982) (lf 3440961)) (node (lf 4228128799) (lf 55531042086981) (lf 9076843046387410583718) (lf 3482023)) (node (lf 1368103) (lf 53331750363153) (lf 1859763) (lf 10201194520)))) (node (node (node (node (lf 1089541) (lf 123155772080156) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 14698569875) (lf 16577781943)) (node (node (lf 82209907429036952849055752) (lf 12885721152) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12617924772) (lf 977398781112287384) (lf 3326211)) (node (lf 88520954929289) (lf 106115691405487) (lf 106390194929469984315408416) (lf 3211601)) (node (lf 35736342732817) (lf 57729796874309) (lf 7449960491) (lf 3506559))) (node (node (node (lf 188423) (lf 11275108392) (lf 188423) (lf 188423)) (lf 26941055131685) (lf 990909030104334484) (lf 2056413)) (node (node (lf 10403111059) (lf 17046683715) (lf 10403111059) (lf 10403111059)) (lf 1107989974220161174) (lf 14698569883) (lf 3391763)) (node (lf 10404368998033204142098) (lf 9371810785588751483038) (lf 6913024035) (lf 3195229)) (node (lf 123705863905425) (lf 8560262138234951729288) (lf 1958065) (lf 1597447))) (node (node (node (lf 110512261111941) (lf 105565330604086) (lf 110512261111941) (lf 110512261111941)) (lf 12819243183) (lf 9076798002144061472918) (lf 115457138711701987074490430)) (node (node (lf 10537345173) (lf 819279) (lf 10537345173) (lf 10537345173)) (lf 94905178124558541550600218) (lf 15101305045) (lf 3522861)) (node (lf 85837127663781805736230924) (lf 581699) (lf 108203214782563847118798886) (lf 3359079)) (node (lf 15235080355) (lf 1695823) (lf 811091) (lf 15436144742))) (node (node (node (lf 647215) (lf 12482895930) (lf 647215) (lf 647215)) (lf 1466419) (lf 5973385241) (lf 17249067201)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 1548475) (lf 140202833862871) (lf 3178821)) (node (lf 6375596055) (lf 97926681079912863791333380) (lf 7047274597) (lf 3252619)) (node (lf 88858040197222780681601030) (lf 123709085524113) (lf 958549) (lf 123155503644696)))) (node (node (node (node (lf 4630814725) (lf 11274649640) (lf 4630814725) (lf 4630814725)) (lf 97318121808009) (lf 51132995510293) (lf 2056315)) (node (node (lf 11879587985) (lf 13423370312) (lf 11879587985) (lf 11879587985)) (lf 12617810068) (lf 6376104027) (lf 3514795)) (node (lf 119307817394313) (lf 106115691372703) (lf 123709622460577) (lf 3375445)) (node (lf 88521357631641) (lf 99135754527527676485861384) (lf 69826438324327) (lf 10469212167))) (node (node (node (lf 1237127) (lf 12482723884) (lf 1237127) (lf 1237127)) (lf 11068316686594672508940) (lf 103367511432038939215151126) (lf 1810621)) (node (node (lf 46730922074131) (lf 116561655005256) (lf 46730922074131) (lf 46730922074131)) (lf 4362526761) (lf 53332555817045) (lf 3522841)) (node (lf 837756402579759250) (lf 8657575997) (lf 57731139018789) (lf 3375457)) (node (lf 8264866511433774596240) (lf 876621) (lf 1908913) (lf 13422878792))) (node (node (node (lf 110512261243017) (lf 12214460470) (lf 110512261243017) (lf 110512261243017)) (lf 16040452263) (lf 48934106603593) (lf 9445881521099734106334)) (node (node (lf 10537312389) (lf 17046683727) (lf 10537312389) (lf 10537312389)) (lf 105016045559963) (lf 1826911) (lf 3473719)) (node (lf 121508719763613) (lf 1630403) (lf 131407143526599) (lf 3506535)) (node (lf 24741763391523) (lf 909391) (lf 2056439) (lf 92369177608216))) (node (node (node (lf 1433745) (lf 123157785346106) (lf 1433745) (lf 1433745)) (lf 3959840787) (lf 123709622509781) (lf 2105569)) (node (node (lf 100615985488019) (lf 139653412798566) (lf 100615985488019) (lf 100615985488019)) (lf 1548445) (lf 140202699579551) (lf 3375433)) (node (lf 12819112095) (lf 1630279) (lf 7047274537) (lf 3449251)) (node (lf 100617059377319) (lf 1728595) (lf 974951) (lf 92369446043676))))))
set_option maxRecDepth 524288 in
private def p2225677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x296c03287db11720b04436893b122e0ada52dc05314b30b1c41d4a5194a2295e52680990fb606940318023004a295617d829e94a3226c16487fc8e1f1c3c1e34a4f881a10d248bc5e30bca02e448b829a949b05fc0be8a4d10da293c1598a510ffa017c0d28a5390760b1c44d4a5185920b2c44d883b05f6086414b4a4f949a0a044364a4d858a0b0c3fe805f1075292e20684810865292626984ba948f0fbc1ce498585720adc12e8984948b0acc10c829a94870be414f4a418bbe0ad251fc40108be0dac2138a3d8ea2150251dc5d3084928e60f782b894370dac50d4a3783f6252a51ac3810ab11afe0ca85168d471a8c35f4a338a5e1552518c2fb145f037414c4a2d81c20a62515c0fd024d094e12982349453080c15a4a278c3a1d344f44a2592d21092511c101057128860c28142943f180c436470b8e160f1a50ec4010841286e2978540943303f422a4145816e051250bc4c7142528562a385d7084d284e2378a1092eb0dac4ba4a1186d6108a507c5ff11fd283607e82b69417045c111494f8c5622e4470894e8e1b07ec15a4691878e1a443864a0983de15620a2c18302891dc60d38770940f03f415c49f789a627da395c78f0e552816144831505c5280e0598a01895e05024ffc1b504de0d3a4fec2f105060a5a4fdc18113f3027c04549f7881e10da4fac2fb0c8127ce279865e93e3103c21849ef81b610d24d3c62b134d2046408880b079927b613a826d01151c1e1fc808a84b3027c12c808a8d131a2438383c693d703f41c3845493d317d4297854293cf0e342c6838893cb061409f46578b2615020c3c187096a140a32ac401087d024e1cd80930731172e32b85cb0ca9278e31282d293c319fc47249df8b5a09ac2e1477f84be096411447238efe1c8a4ccc1b9133127762fa883693b7186415b49d9870e11624ebc67f0c81275638483c693a70a0414c49d185fe0a624e7c613056d27362ba861c865b0cb4197808a939719d427b86110cc5272626d840d0865271e3408350931b0c5c4c649c58d020d224e1c4e70ca5270619582b6937f07fc19382b2937b034414c49bb87ea124429549b986460c9404549b78452073411549b5862a0ada4d9c1ff011526c613582288d8b1e2c36249af85821f8a4d6c5f50ff126ae3098333056d26a61018226934f16a433049a58ef618724d1c3870c2a11524d0c7570ab1267e1608862933b0adc4cdc5df05c526663418350932f0d440bf8348932b07ec14582b8932714bc2bb854693230c843098660931f0054393c35d06be0eda34fc5ff0e4e187434f8782931b0c6404547518ea21dbc392498183fe260418e898b8bca0aea4c4c1fb05160aca4c3c257130b05fc045498384d6022a4c0c31d056524661f083e307711b2635186c88e9b24643a6497f84d2022a4bec78b0e9925ee0f482968d7b103c21946958d2a1af24bcc37d076d1a7634e874292ef11844bac401084d25ce1c383b88857131c238842a8d831e24360497185f60a624b7c287019a0a624b6c955112125ae24780cf024d25a6494877a92cf163c11348a7914e00524b2c3f50771258e3e488cd0115258620880b892bf227c3df89168e9f1dfc3a7487390e61ec400a495d913619d444a495b892225660dc812892af09c4114495581ba123c093495384e2170a4a8c78d0e7d253e31683cc929b0c3c32946ab80f20f1c35587890e11252e15a82b90312041a4a4c4db0c811d163a38744928f103422a4945850e034c14c475b8efe1d6a4a1c80d1283131c49fc19b0a251e363c7878c927b18bc2f9477d8efe1df249dc287050a005249cc4e70a251b763bf86dc926f1e4c496c77f0e5d24ae20785f2924f11b44604923881a113a48fc0cf082210ca3b8c1b701151ace3b885dc8d3301e434c86b2923706a40dd808a921f1a7c393490587f6149a11cc9050472184c32d885d0b6e248c306c2fb069108e649589050b521efc45e889f0b5a198c11c86410b6616dc17d83cd1116248c42e833301160a043df889f058e0b2441587ed00b208ac34d89170637105c2f94239917a227c487880d0472211c17782ed11160c6c43a4239913e22f449688bf124e230c487880d097a16a446385ad0b3a1efc2d985b70c7e211c46283cd0bf212ac11c888b064a0c84045885d03e620ac1a88099123508e646283010b52231c44f82c110ba0cac14088750be608e434d891e83e7183429781e303e6150c49ac5570eaf1d2c390c78f0ead1b663c786d88d4b001400781ec8d37074c29d42398bf211c42ff819b0ce218743bc877b0efa1a9434d869d0dc61b1439086ef02ae10941a182390ba6176c169493382ae05540348133026224c600080790d161e24355468f80021a36347868c925f1dbc3a846f38d461bca496c4d3079924ae48285a9124a231a494c78b0e41249e26883cc924b15dc46249058cbe184c42e890512470b04445492180fa01fc19a491f81760a7248ec001078e1a343bb870a920b197c309885d0f7e227c16182c510561fb417d8904923708a411581cd041d24663c5877a922f07a40f58014922b162c1018228922721d4440887b06d61082488c1cf0465108e21185c90855243e26a83cc921b130427085129217119c23d87f49213238c23388e4920f21942338866920b179414b8299019a03640f4801492071eb4480c2c10f69) (q (ReplayFast.packedGroup 6 0x228e44788a2957f10044e1430d86160c343494abd87e21a2438a4abb8736151c55cc97d0e012ade3aa8546952f1904546c62d13a929ee01681ec94d3189418288b494c7078c2a149e98162041a4eac86100260024008876e938711cc06284c7084926fe12e820c937b189445a499b85020a5a4c9c8b510c924c632789370879249e1f783eb0a6d22e60f187e0916b181c4e148b18d261bf41c248ad8a5e1562455c58506d625e229bc4e309d21aaa0e5c22f0a6e072a444c84b00122222453c0110e75228e009801100121d8a450c0790ed613ba44fc2871379222600880130e65216e00980110ee51e260098788908b08c41e3482989be144a405c22d12611fae38f873f0846145c1b283e907750ba63e4880105d220123e4c2eb05de20fa04bc06707de025a09ec0cf01ea04f4090899300b2022a3dcc7b911a91f1645e847911a91f0e3b9846d0ec11eee48588ed08da1fda3dcc46711a11ede3db89270fd91ede235847d0fe91ea622884530c2a0e2a3d0c5310d651e3e2f2899a851f14cc359413d851e1044079813d01711e2e2f884368adb15b42f085708f1300443bb478786ba10da00ac7cf00291dce3ce87728edf1eb43b747638f6a1d8a3bbc7c9114d1d863e687608ebb1f5c3ae47478f421d1a39dc7d30e751cde3ed87368e6b1e9439a47338f521cca38ec7bf0e391dd631689e88e270f8c4df43cd8f8a0f32374c7c30e2500ce01986e886bf010c1af43538f720d4a1c6c3e307190e261f1838887170f8c1c5471b8f8a1c6a1c2c3db07090e0e1ed8382870b0d5c1c2438386ae0e0a1e6c7bb0799004e00983cc801300241e6401180220f3200ac8ad00291dce3f580148edf216c00a4763911200523b0c8ab00291d7645a80148e8f202c00a473b9162005239bc8b900291cd641480148e67211400a471d913e005238dc8a300291c4e45080148dd31edc00a43cb879600521afc35f00290d4e1a9801486c30d8400a435d86ba00521b1c36300291a5e37486968dab1ba436a40798e7601e2000c73b00011a9e39d86a688171ddc20546d18eee1b4237ec7770df91c463c489d48d171e2434546f98f121cda37ac7890df11a863c386a080431bd401046d78dea1b5a35bc78b0d6d02be3c580ae8dcb1e2c37240978e8e025a382c7470e651c0e3a387048d5b1dbc35646a98ede1aa2366c76f0eb91b2e3b787028d6b1e3c35a44a78f1e129a0e5c78f039517763ba85dc8d6f1dcc2ee459b8ec6166a35ac7610b35129e39a84a688171c6c20546b18e3a102a1eac71107a91ab638983d483971b2c0e546a98d9a072a057c6b7015d025e35a809680f31ac403c46a18d5201e2349c6ad00f10086350802080031a4c00046978d2e0002499c2ed126528fe2328a96942b29b453d49798bf228521e3c3df078d1c9e2fc8a3e8af71c9c4bc41f38af607ca20ec5c9083910ae2fb842a933b0a244ce4a4d8b1e298a524c60f14d11a160dc868493d3103c52449e78aee27a24dfc35f13cd264e14489be92ef17dc4bb45a78bea264a0fbc03903ed03be01b80ee83f300e40fc440b86b2102a2d2c3df0b4d0fc61ec83f086ef0d541bb44ef87be16921bac3dd09dd01361aa8374806b00d4026438580760e121c1c03b07050fce1ec83f281e300dc078425987ce09624fdc3e513f5019601e806480c300f40304063807a018a1fec3e107f9041e01f8106821300fc0844105807e0412106c0410419082e020820a841f01041074909951a2422281c3e50a0510661b0841886f70d741bd469b86c61a6a29dc3630a75141e1f285068a030f94280450587ca14121c6c35f07190e261af83888b630f9c2d8438b86be0e2a501c03d1499056e0ad8a02830f0f940c34ab5864219ec1a74ab3910615f443a49bb8c2a0e1c2b446af8d5e01e2342c68513751a2e34580009563014411146e78dea1b9a371c78f0dc5261e04f8986955f040415b47098ef61b0e2be861c8d671e3c359468d826e000434686c2878f0f1c2d287090f121d92556c78d0ef12aae014806e9553118423b87f4954f186408182b6954b17ac3314aa3895a12a43314aa18ef6273243cc0fd08a11ec643c87b0953f0e1c44c4a9d83aa17ca54dc4ed09d61aaa54cc41d08412a5e287839108792a563e684df08a12a4e03f807d0671115e1f283e10a51114622885e308ad2a462eb84248ed3039c09246af8ed21aba50fc5fd143d2a3e23884770fed2a36238846111d9221625684af05c521fe43f888509ce21f253dca7b07990df61ae837c951716242d485c2883b175c20e8546951310042124a8781ce19524d9c2b7056a03e44d94a8581ea0482541c0e702412a0625584a9089d283e2fe8a0e94ff017c0944a7d863e0c740454a7994f2161c2be883894f70d741af83b094f320ac2bf88c694ef09bc4bf4a75855e088a539c3310666022a538c0fd025129be30e84410e561de24b9c05f12e5199e02c80a48ccb199c2ef866494db0f9c1f085c294d710042204a69840216bc2b54a6784e20d3a3d8c7b10115299630c85f294c709cc530c05d0451138620384e108791a1e3c386870001297e02f822894bb039c2204a5b8c1e16a42b44a57873210f439586fe8e5f144c34ec69d0e5d294622a84570826140a526c09900460474031493b85fe0a7a48bca4d02f605fc0be80990fb6295c44d8a51023a) (ReplayFast.packedGroup 6 0x39c0228bf98176049a5fbc22b04aa083a5fac0d917e707ac14d410996ea042248bc91703812fc6470801300221cda5f7c52f0af2150a5d0c31712220b923c7cba10f1d2d26395872116921102558c26f15612fb61b584268707139c271838292972f044a5438980860e225f5c28903fe0c9c15a4be98be2113a028c26f00a208aa5f3c0c5142d2f9629c81fd0ad52f8e17b897a915b15e44564a37801e28da35ac2310d692f861bd843697bf105408082b9056e02e40ff8185066d2f7620a810108b12f6e1f7819d0a2d2f661f78514946b15e42978a3497af0fbc1cf4bd586d20db448e4b8d89ce2e342e9843c97a70ae40c482b497a3063422c4bcf9252285a5e6c5b10b852ebe40c80df175d2f2e3828752979317e450d4bc788222f142f8829a978b07a40f5836097870dec21a4bc1807e010415c4bbf83fe0cc415a4bbd8176077414d4bbb966a11025dcc225004a08a2386c28b0e192c165828440976f0fe41da418384060ae205bc0b703052ed60e381f68617181418585a30ca12d0e0cd84c716852ece0f481eb0e6d25ee142897a97630c3c4de42f585ea0a625d7c73b01a220625d6c62f05060bdc1714bab83d60a7a5d4c37d07692e9e17c89d2974b10cc21880d306b92e8e18a834897430c5c11982e4973f0c8c2d6866096872d0c28942a78c0e139c395878d0caa0a9c45a4b9d89ce131c5b24b9b87ce0f9432f4b9984f20c3c1554b9787c20f8c5c383b0972b0bdc14b4b9380be08aa5c8c35906aa10a25c7c05d04552e3633788b48307060c0834b8b8516081c15c4b89824a008c094455d8aba0e2a5c3c02706f9288e418883508ba20ca4c5c28b06bd24c61468a22875b0eb41c442b393160aca3adc3810c0e1194273875b0ba2175c49849538d02254a4fcc17b13f115c630a858d070e15c25c2c08701120ce2579c6310c222bca5c1c2ed05a92e0633d832106912dfe21385d70a812df64be89e696f713042718512901314c440442bb84de09a453e808b01f20aea5bcc0f512d5269e07e86190906251a37bc681069d16be30785ae8d0f18ac5b6860f134e27b41918706809b1a1c37b804c8b5f16bc191866096ef03e40944b75825605f409342478492091c2ab4b738ce6183c4d34b7186d625da5b7c27104491c1e5458b6d0e0d2a960d6835084b30c84309834b06922a9412c4b6d8b52183c5b5c65f031a19825b4c59f0d552d9e142828710e52d9632989510a252ae62a08ab907312d8e494842096c30dac52b469d8d3a143a5afc55916bb1b343924b2189be2c82552c17d03022a925adc023005a089a5acc0270062089a5a1cb430e8102a605480ee947f1d1451f84208d3b1a7421e4b5786ca1502552caa5056d2d5659a844294a3114422a8a510be206345534a3984ee28e25a6c62116992d4e200843c96a30e642aa87210dfd2d3e2068430969b188c3554b4b81ae0a625a4c5d70aa92d1e269843293df0de44f742138af214bc1094b458c5a134c3204b4392521092589c4e70a1d084e396873112fa1b2c36685470736084c2ac475b8aaa1d7c3ad87050f2610f42e98b1e92ff2d0c5898a7d034225fc1a44b43835e09bc1a84b4185f6274a489c92912252cfe2008425087a2cf6494872c967715043a8c7510841244e200841b166221d422f89129673034c0718872946f0a1451b4b378c5617ca59ac7050ebd2cce0f581e910e52c86590865e966317d4440425f84ba097c3304b2f8bf20dac2c28a130ea215224c1c273130526d601680e48dfb0a244da438387061bf43854b2d82fa0412595c3f507752ca62188b27886600bc1bd41d58bca17bc2b485730b1a07541054b2585020ae2591c61901fa251a590c59d0aa92c7e30384e70c9d2c76237842315920d9c3554b1b84be082a58cc5410bae108258bc801113e1cca587c81b01be2c3a58ac80301be1dba544c2810535118e2318a888b27164c3594b1394fa0d2a588c13502e12c3e40d80d10eb92c362988a6282db05b40bb85129617037c0688776961309fc20286b6960f14c42a04b058bae1562404c70b0a661a3a3cfc79f10121aaa581c5891603185c29c82070ad525e64be892906e607944bc4aff861e19422d0c5a10ca12bf623e88be939f0c844e74afb85f2200240bc81701a2037c00a4af987b20f742874af7850e1dba57ac35906aa10823e8c8d7115e1f443554ad18d022b42579c4130be52b4656889f493b318544ec4acb86a22b2c1a54af189be194a3c4c8cd0f11216e31687f10012216a453c8d9002600244534aef8c021952576c43f01ce0ada42dc7f10c5a216a56bc1990a2d133656b842507a61332575c0d101be1dca569cad304f22162574c2fb05fe201a573c4e50a252b9633b868311f12b8e17f880095c319cc46f468986c20d8c2f9428f8e1e1a2434b86f704fa0a3c1bb4adf87b20f7428a4add91be19dc44643d3884a0f4c21344cd8d221ce426644a7880604d42618ad7094d2b6e1ac8355084d234e33f88d295b31a04339889a95af100c24f842482e3100c25f84e3094d05be0b781710ca52b561ef83dd0c9d2b4e1ac835b0d652b1e31284e9158d2b463168acd905e2b32567c3050ca52b36004801300221cd2565c31f13d92b2620184bf08492b1e1898652958b04b426f84ba8f1300243c44ac385fe1902560c13305b12afe47b8abf11e1))) (q (q (ReplayFast.packedGroup 6 0x2366043898c8117021c04548d589aa228a468c18708a52336218802f086522f625985f2868f0d1c15b43d18a260f4428a488f89b6134c408486181ce212e14482b8905f0bfc36147f186ca0ed23e2c03106f51ee60f583e68e370e0421e42e397420b8a361c0d713a516ee1ff843e8b5f10441b044578802139c5a143e781b20a7a109c381042610f21f2c0e708850f8e07a82b887c3186450643c985ee0a620cec19d0d31071617d899b136a274a044c0d7174d021e0438c0911b20f842dd85bf0aea022404383c91112078c5c881c511ba162445e83c905961fc417d89d3133202ec06b80dd11aa204446684c7165d07160e288e10bfa078c1f183e50a5e279c4be877b0596115c3f885af0c3a0bec4e987b908b60d440888450838b0f941f381c48b5f1874165845b0d850f8604480870e361a042d788d90b06212c0f1882f11ba17fc4f387c512fa0f844d2482f84220f9c161886116020a0417d899b14f60a623e2c8d90b060f8c2ff89e712fa0b0c165877b10c21fc430e8b97134e1ee22d7c8d90b5e237429784578cd2160c1e482c3059621843f8828105f60a6405d80dd01ae233422b88d509ba19ac4e3445788ae124424388bd0e4e23422d7c66911b2160c10883e307ce16bc470866b11aa0b0c16588610fe2185c1408457091a124424382fb0ad2233445e88d1053214b405d872687c30f841f2845b172e135c290471b9812021a361c7f108af06e422b43d792fa2f2215fc52f070226845e441c586421992043c82f010e02261e485f5114d021e0e280870d02223c2dd86690792229c339867f0c7623842fe808907c60f8416482c10fe22184101828111ba0a5c14c86c3043207ac06e8ba88113223c3bd897d0582218410187c113ce2372043c1c5057e0f841f38087111e09c42e188d90aea162c2c7821b11ba2f8c17d82970bd62842043c1c511b2021c19d81ef07c60f942ba858b0b1e086c46e88bd181a17fc430828103f60a6c05d87c50e36034c58588cd16ba2342043ca6d042e0f5c5cd808707c602241f385ef05020a142b4820e810f0cec0448087052e0a6c17b8337058221840fd82b701621c6c3e2c0d905921fc21ebc2170bca0a6c1eb82c110c10f5e0fd82c9180e1fc20e2c2bf0792229c5f18b85038a303443041c5838a2e1444787c511ba0f5c48c4b9b8c5619cc5cd491985020a644bd8297057200b460547c183ba266a1ebc5e50bf6186430988d111c219b41eb863983ba0a5a1ebc5f50aee279c4be877b0c3a11842368299119a03743f841c5970a223c3e288dd0112021c31d86390bfe15dc2fa8c0d10c20a041eb88e1066e19b40e282b5056622f430c858f14da1f040ee821f13ce24645a4c97d08b626923e0c2270536017c4f443d78c262e6a0e2c5f50aee17fc447852f0f820f5c04480870c8619b419b82b50566186407388d108d60e0430e87790ef61cac3908b4912fa1104456859f13ce15042038409038a2f52606c2c1111d2e163e288dd07c20f9c340895304e215d42c782fb142217ac2ef862b12f6183414b8299170a07ac15c8c0b81621c6a508c8bd0a5e190425e860d142217941408b9b170928462fa897b052e0a640ee81eb0176150c38d875312de251448787f1119a11f45084be385ee0a0c14b81e90c5e0a0c172829703d61c6c0598298857f022411a8233039e2f8c15f4c09858e223a15fc2f7057d2e4616188608f8b162c5c846c3917a1f143614c07819a036438d42bf905e266c43082bf13fa223a5cbc8cd08b611d45cb88bc97d72f4c5f5808a980320945fdc2c110412c5630b820705692a5e3c88650948f1d342d349939326219a025c04b148d2a36141829892f3134c4ea40c7818e25e24e3c94f13e927161ff842482cb0a7c14b8285162900a60148165068e2fec54b41a1951a30020b3c5eb173d059601488610f5a06844f689c4827724bc4f34029805209d44e3406d86d611d45bf4029938e21843d6813b17f627b4340834b030a059c014806c82771eb4430813b13da271a09dcbfb02ca04ec4ea4af7850a2bda602c65304a2193a3b5c0790ed5300e1a8834b04ea26e2600c68113ea2fee26a89d484b72f4c15a81db04b60cda17ac0d705e916be307856d0ad2179c29c89910b5e082a5a5c05902412b6e2f28b4a899b2b6c266478f8bbe1e3a09ec00b02790e0e1ab838293d718644f54b9187c60f9c2b6428f86aa0a3a58ecb91163913361ee84cc97bb182c5fd478f8bca1e3a5eac35517a9249e1ee8926971b181c5c642a788ba0a9a5bfc5f916fd2a6e1ee8a9a894f18a4253453787ba14da5a4c60b16910e0e1ee8382809b0d5402646878ce61a1a3cfc80f0f3d025e0cc8096930b2f044c249178132245a4f5c48913d528de0068a36962318a458841cb84fa072a5e4c57917912e5e5cb8918973318245cc4b9f8cf62e7a5dfc613177d286630c8a1882e3188c0b84a698cde29a2577c46115dd24c630c8930961718645ee4aeb81c22c2a572c0d715d52576572895c8abb01042ae43ad80860eb25b3c28316cd1c4e0218712871b010c1c6438b80860e2a5f8c8e100122fc25ffc49116552ff62548506943702c4094475186d6177c32084bd0ea2286a5aec52f0bf210041c0845f06d615645ae842697f7117c1c084010bf214bc2bc836b0a8e1d2c3a9872b0e06243c220839b084e) (ReplayFast.packedGroup 6 0x222c2be838117a218743bc8a0d8e561c8421e85d30bae194c506855897a315f41c08c7c927f1e1c3a384bd127d2bc6329862510ea21f41c08b8c8f0f0d843c34acf80b206ac090416d8f1a05b20c3c28d030d29e65368c030565095e19b825704511d6e39f87430e561e343be843d0b96153c30e417187fe174c578845882db189456740a981fa18645e082b7057231140c381fb04ba0484029805906c22f44045404b94a6141453c8899112a2094140845b01522244241848f01ba224c445829900960bdc437404b8afe19ac3ad85a309ce0e0463e87b3111a0a840858ac718d61de43c1872b0e0610f4221804b081231b2054c50514f2225422d866b113220942bf85f70c3a1e0c3a2877b12521de43c6872b0f66221c44682a1021620bc40384c718ba224c273840115de144c2878425084205b4054819902920f3c35c86bb02e21c44357862118093176140845b0c3203f42448a97164a0adc1c5825d066e311c0c680bb138a116253ccc610a0a0b1c41c866f08b631744188483091e03744198a791056274c273838118f631f63cb87930e0a1df421e85c90c3931762fb82c70cde116c41787ff0336131c62e883309ce10042898b430e7e02ec3c689d318f729a417b882298bb0b1c41787ff03361e8c413882d0a0a20e4337828108b6186407e8489152e2c9415b8a791056208c12e861d103e189410683370ef21e143c181c3188e1e3436487450176317263cc28105320a5c06680d901ba04543bb81cd164931761858bdb12652a5e14082f705320a5c08a8b25039a317229ac5350b3e1adc54b4c7789aa2ea24dfc289109626fc15b4c7587d6143a639c3d7106d31c61ab83591152139c21e4c6f8f061d145ed87790f1a144c28786530b96064c1f585a3169931b635786bb01dd319e633884e984f206c1c0880c806f00dc01d8442983300f460c45058c2e0a045e085050406309c5924c5f86c60984389450588b6317c44d8825112a19ac2828c6b912e318e2fa85830c3914163bc878d0e56317c44a889b0cd620bc631889309ce31a407380f501f20454577850513a6224417b813f0eea228a634c2810c2e0adc5c5830118ba26f44374c638c2e03f42448b25171608246318c65819a03643b14c5f98be3186163883498bf2964630882f18ca19c422d8c5f01ce04544e982f7058e20cc3ff882309ce29a40cd8305126e1e5c41887050e8a123c221843f0a2a20ac2e483950c39317e33882810c2e116c59282b7171608241808c5d058e20cc3ff882309ce066c3128b65098e20c42478c5e98cb31846324c6789ce2bba632c7790f1a319c08a89d305ee3192633c7790f1a185c5c58c5d18cb0b1c4198a691045318630b80fd164a08245c5848918c1318e14082b718ba311c19b4c6181fa317e14082b718ba0cdc62380cd01b20b1c39a4c47988e0a6a62ec28117820bdc31789d318af033406c868890c3224c27382030c2e1cac3c68c570ba6189421f886110dd316e4458c598b02225a62bc4e70406185c45a864f0602167415a85ef0e252f660cc8bd898ab144c1e884bf0e21314e2738b5291630f6c4584c51806e00ec53587ca989f20545348804885b134c21685f3079a0024009801106c531363bc8c4b8f1a29a25c5c61717152a661b5897d12522a645094c498326144a623c07d02fe04840128064926f139c4de89370ca9309e5e98c26947f10043c8879712521c1451f4c458232310a06ac0cb01aa1d82621c1ab1231061e20a81010172061c5854c41853607ac5e148d1851a105408088d1017130fe10182810a7207a412d4c238a72308a61ec02500620ed24e4c0e1139130ee06980e30d1100d61cd8093006913fe27f866298233044615c009002630aa61cc4fd17512a2e1fc8a8a986f03e44d542bb84060aea608c631182113fe27f808a986b02ec0904c33836a06940454c31886a009c5e14c2f8c6213f432f4c2d831a0cd2615c0110ee519662f585e9056e19642294c2980b23092613c11b184b260c48a4c23840e15ba610cbc1131a246a60fc07f0381307660e845d08de230260ec8e308ca22fa60dcbc1131a0ad415b820901f2022a60cc05b0115305e26a8bf0982b014c10182b3057230245ad89870241304e0298b89024e261c0168222982313f43314afd88ee2bf2389c5730e2615aa607c58b0b5215b2606c6770c5609624bfc2fd12fd302e2ff860111e130262f782030ade2ee44c543a388660e8c21b4c0786560a2415e4c0383fe022a5f5c4d50c812f8e20a85f293170a344c54bd580120044009876097530044004801300292e862c3858311892e6e1f8850e972f0f345c8c01100260d725c2c011002600243ae4b2f89a62fc250ac3f91429270614489c0959718ac339864094fb0de421c4a7b80261c7253bc5ad011529ce1c5844e84b309644c84a6d807e01041594a51929e2522508c4a90cbd28360f78301056527e60e6820a93db16a42b549c78e7a0dd2043c08717d526e60438a76936b021c60149b3810e27e215dc087057525fe043897e8e0f021c38349a5810e2942343c0870d0d260e04389829343021c5654009810e0022008c087002104f6043813c8027021c0094999810e29f24c3c087130d26360438a72865b021c1964985810e26e248dc08713652466043898491c3021c4f64771810e1dc246ec0871235)) (q (ReplayFast.packedGroup 6 0x35c06e8b25056e201c448825d08e217dc26383370c3a06343bd8453125227120d5c0fd0c3202ec412857f0f6a152c144884b137e0adc0f782050652022c60c81290356201c4b684710bee131c30e87790ef61c844948a910ab1262e091866b104a15fc443888d0a96012c1508c0310de249444984e71316119c44882810536077444b8c630ef21dec395878d12fa26f42d3830106ca10d41ff85e315d924361e8890d0d55262e27386250cd6042c23885f70c3a1de43bd87830e561e343a28ac718a62bbc58f855301ce167c584812501de063c62a86b8924b186407e89a50a0a049c4c5838a82472d7c06e892516be19bc2a5804b02460a04417829b03ba0b1c41188330ffe18941828a6909ce119c0cd8b650f2212f44be843906ca169c41b4925924a2d7e6228c1f16be2424621866f105e2e725afcc43009603f430c89a506fe02ec23885f7050220bc06680d9164a0adc1af81ef040a0cdc0c6845307fe0b1c3ff8837098e14bc2bb8b5f08493116621854b188a242460f80bb0cde17dc41782c71066115c3ff4c458512186407e89bf109607345ca4c1f9806012c140882f0a0a242460f8c43858e20c260fc66f173b0b1c41187ff10661894182819b1739300e14483c8931701544c545058c3203f41d3c127024a026448c412381fa18644a3840d0716114c219843509520e9c28181810245067e0f189e682d717c44c58a188153131c40e404b82d61414025889b015223cc47f88f908b619c41408c03091e017c47582570802307c05d80cd01ae03645d9881d0e6e131c0fd819e983f012c0b5850511fe226c05488f90ce20a04601848f04ae116c14d81dd16d223f2601c45b1192124c2be80dd0536077447e85f5144d2df63b285a492cf163c4c189b6815323fc47c845b0c3203f42418489132a23ac1c588c90ce217dc2be861d0f061d1414080a9103a250426f8b0b0e6e2ecc123418782fe307c19b416b809605ac140818701ea0454510829a830f05ac44a85050096061c02f8b7d019a0364510801503f6259a5bec16b0a0a012c44a8187091e095c33688f708b62a240ee88f516d315dc5134b3196fa1dea510c1e903d600520c3c2810cda23dc22d838b118615f40c388ed09260e0406e8299053607740f481eb002a23d44b085f50c3a1de43bd872112fa22b42d381ef06ca0acc41782f713ee28820c3c619132a061c0668ab381b200520c3c281030e2fcc00a4aa19306088a506c68b0d9e07da0bac78d141905ae025828102d61a540ba80f5022a0a6c4a8c1e910ff07ac3b146958bea225a0bac16b0cd6141444c804b08b621fc44984e712a2123c02f8891080205d405d80cd01ae03644038763098e07ec0f4819f884a089c4948aa082eb123c448840100be139c335821108b60a840858121031e067c40384c70a261cfc3a0875b0e5624a4577842502ea030416680ef0d2a1b820cfc05f1566163c0cf49519126116c601487f8cd6141444c82810096116c30c848309120adc448838b11160c04054857d100e187426387790ef61e34494817108420dac44b416b809614140b580e7007e03f407a8115050221fc2fa829b125b07a40f5873a90ff0a0422d887f091e20bc4a1892d127e0a6a496c4e70cde2bbc395892d0e7e1e4c4a08b31189d250e452829a927f07a40f58776914b07a40f5876090ff19bc140845b09260a6c0f481eb0ec2229441784e70c3a24fc0b6c7450f0505ae337804b0a0a116c0b58943091e017c12b816d11d223c42738b690c3a15d443f8883033e29a44a8881a90ff139c337845b15662cc212bc5f70bea239a0b6c04b00be123c282816b071a19bc22d816d09ce238c12b887f0b1e067c40a819b098e0bac621861d0aee23ba621c3050cde1e143c186f30e8a0d0c28b826307d208ac1da8af183d60df212bc2f713a625ec06680d90ec105b602f848f0cde116c5b4861d0aea15dc622819f02da2064473866f04ae25464a8894084af29a4440416d8cde2bc443e816d0e7d067e14080d7159e04840cf8c4314f20ac412b4c458cde116c5598b3111dd2da6337845b0ef21e0c3c6874516d220bc5788c4f14d2250443d4b698f061d14337845b15662bc4598c2f713a625ec05d80cd01b21d1c3bb840116852bc6471894110292ace14082f4928705ac33782810a0a116c24980dd05320a6c0ee88a5152e250c27388c111de17d430e877b12fa2fba54bc66f11e223ec2fa861d0ef21e3453482f71105250e282816b09260a0406e88a5053219bc22d89430c3a17d446288ef05ee2f445348b30928705ac22d87790e561c843c68943152e0c0418282b310fa21d444081ef14692a5e3378af0928705ac2498925850203741e448a58f5e231c2c088fa8f5f15f4492416b8502012c2828619090612244ca8bc105720adc1c581ef04ba02a40b584df08b22c2c5e28361048f036414d416b860219bc22d87af11d2232c3e388a5117e204c2be819b128618742e285c70ca62d9463c87990f2e1e5426484c105ce2a5c37987450d9a0d0c19b8bd90aae091c0b58b68928719bc3bc878d0ca6189454b887a8f5f19bc22d87af1036066c2638b650c4a2a5c44147af8bee19bc22d87af0f2e1e4c3a2877d0c3a15f44a147af8bee19bc22d86530b9618941ef8a97100a21d455987af10e2131c637861c81530a0406b80a89807) (ReplayFast.packedGroup 6 0x67414b81d3039e17cc17082e50826288e0c28140939b0f241708297019a03640e7876e85eb0a0c17a49c586de0fc24d2c0cd01b21cd2232c57b00620eda0f2c1e508c9250e2e88542927b17945f4492589a62ea20a7c14f08410676141862f18ae0f220c9c1930339246e484882491ab2354561491780963004484c2c711430b0c42b486185060f2240ac56f0ad2073458d476983ba151a34ac283127916be1ef88a088cb0dcc2a343e590a20dac423432986120c1442a41ab86d6169a0bac3d70ef5048e2fb8862810f2f0c01884348097012c04381870355021e09188eb0246226c47c87db009619c40d58281105e20740cd84c702ea014c02c805f122e232404385f708e215f430e87790ef61e0c39589290e8a144c26f832911e610041c0842514d602ec3b441758246012c0d58c43176605d42c589a882eb048c0d5804b18862ecc47c882f103a131c2fb8471113619c40ba88f308020f9405d80d9084a1cdc49481fb0ef6273411343e5824606ac0258c4317662a220bac61908c9021e47f86170406021c5928c3f02e90ca630c80fd0a0a114c05d89c48357048c529417581ea1cda091c04b024605d40c3c2810736310c4c5417582ea2254335812305021a543da804b112211c40c386171446080c4308bd30ef2187462d805f1849061e0ba8895112211c40918695009622640c3805f11160e2c19488930c3206aa194c66b1521061e0ba88950cd60a04091804b1886061c30c8bf511261d8c0fd81e9044e0a6c2ba8328830f012c0918c4302ea226444a889108e219ac34a87b508ca0e3444984e70d52249444541758502048c0258187007a014c02c839b02ea185c511820312362c945e9808701ea022c61f8c5e8737017c029803d01ba0a6c0f485af178505d6091818700b20a0402583e50bc605d406680f50172049414c817b02b207020bac61900be014c022839b0cde269460e8281102a05d43ae88c712f6160454b48158bea307447888e3118222942bb829b0c3a02ec06b877b179e20521f2c123030e0164140804b07ca033407a891902490f960258123030e017c1c581ab008a0f941cdc8f711ca230c47688f50cda24242fa857707020dac30e839b0eb71b2c3c043e580be0164029803d0cde250c4d284e7183a19bc2fa83e511d21aa445f43e5983a19bc140891b06020f943ae81fb132a021c073893711050f9620084e7183a19bc3ad86a907ca20bc40649a5989e23ea4a1c05305021d844ca81131285061e14081230096310c4c581870c2e080c5128c2893170374093829b17ea00fc0f48bc506ba10d20c3c04b02460a040c3898b0c320e345fa8b5e9317061c025812318862894232838d124b0a042c78bf90af607ac115446581fa24940d589951315061e025812318860a042328619134a23dc47288c311da288433689090afa17dc200838105360a5c30e80d701b21de400a872b03f6110407382f7030e04a24d2c619183a19bc55984e716aa23ec47488c70b0217d44d24b55983a19bc62781758aee19bc5aa84e70cde0a0445f85f50c3a1de43c1878d0e8a29a41f2887505ea05d24bac5f912e92ace30c8c5511dd11961c5804b0246310c0d5846511ee239446188ed0cda24242be85f7070218743bc872b14d6039c0938995156511960258123071606ac512846498ab23c42bb852f18a90b7616e81da88cb30743378c43050211945fc822b136e07ac452875d0e762d5438e4c43819a03d40934bf9930609cc07c891916ed119660e866f0aea119447d88f111d2231c2fa84e7134b0dac30e87790ef61cac4948aef12ee039c5fc44658aea30743378c4f0a5e3154273882f08ca203445f85f518860f92232c9a518d202ec0668c6b01ce03e4232898318b931ae592899503de2d743bb4c6996ea049c4c180e701ea119462ec1ef044607745ee893e934b03640f58b75024e260c07389a50445315660e866f0502238c46085f506d618743bd892912fa151c0ee882f102a285c05d829a989f307447388ef118a17dc5484c038caa300a4b5c96b01b60d7a354c57d07021aa2622c513188705b430e4c2997a63092613c2611852022a0bac80d184e15f40ba4c1f807a049a548c57d1521300e2218381117d25b62c7896c830f061c1594b9d80261a225afc58f0af52d562fa857715230e0427386a98d521872512c03f008202040418a6d10960cda354c1750ef1177635485dc934b07bc23243e588ba25020bac72b07ca05d2232ca3508ca0e045aa496d87f20ee20d5c0fd1349048e0d58123009625b441288991446224c548889101ba119c3358b5f07fe28925afc43315db134c4514a91880211c43358a25944a1de46354a2589ce1cac3c6843f01ce31a2511c2810c2e03f428289a5171626fe066898b81b20d7a4b6c66f0246012c4b680bb058e20e406680d701b203744c587ff106220cc51185f708ad262e30b80fd134a2e2c1af496d8246012c16388390502141441984670502141441984e70c2e2f0433783c9105e208c14d87ff0c4a0c14534819b0f2e2d9438284bd098e20c421c843300620ffc208835d087e039c5c54123824606ae41a82c71129048e09188250afe19ac4c581ab11260ca623380bb01ae03744038891098e17dc2008a250c3906ae4c580bb024619ac412857f0a96012c30c80fd134a0dfc1c581ab0502)))) (q (q (ReplayFast.packedGroup 6 0xf2459982c710450f264b78a6d05020f2401680d7058e1b1c0f483cb0c5e2eb41708141010a08ca363c7350c5e073c17046c5860229b41828295058e0bdc4118b3301ea0acc10c81ff0d8902ce3f2886105ee18bc5d6802d05c202cc0e787728c7b0a0418286c7052e0c045368281060a0b1c17b882305362fd4066887303f6262407c81131541148e291863d0a511b1e48387e48d8b1dc4090466f8ffe07ac3a3453f8802118421244578c2e28a21f8c023005e2caa1cbc81f03d207ac399408f8c860cec025808f05d30b243fb408f8592245c22b86430676012c54788b90fbe17dc3f787e90f360774337864306760b0448689070fc6189438480bb0e321f8417487dd0336131c3d48b6509c614fc1a186eb0dda1bbc378878d0d8a24a43be874502ae10ac30e851700d6023c1cb83f08a7f1f74263819b017617dc11d81570d8e1c8c3be87f9085614fc30e48b98676190c02588b908ad245e22b86430676012c48b48b991721fe248bc30503ba243648382c90fc9241e1418b9488af190c19d841b08ad16862fc85a091a31054080845290ff2f4c55047eb839a07b23d5c2870e651ea633784e918022d943a089290b8a28ea38bc62d111116862c28a9887e30fc438b87150e221a8431085a088af0b2402587f7151e0b1c16087df0fc6115c384471985fe25ec5724457817617dc337871905fe1f7422b87f50ff22da43fd858b04062d6c49880e48e3302ec14085f70cde0a5c4bd86e515ca1fe43ee84570fea24c41018b690ff51c26140866f10c20a6414d87e505fe1b9431283050fba066c2638b6509ce1fd430c8bde88af19bc22b46e583d207ac3b946df8c32234236ec6990a6e1c645cd424d849a155a36dc06702a51b66320865789aa30aa2ddc62309c6194a2b8c47b151e1fca078c0dd12de0a7c14c85f1050a021c4f78736809703c4025855d90da1546160889a87cf25ec4b78bb307ce1cda2a4c0cd01b21cda277c86705822252116c287019a0a6a0a5c97b0f7205264b7801481e303c444a804b0582219a078c91701e2052450982e701ba012c42b8ae910c221bc420830f04f2119431287b3110e223422d8483091e19ac449888b09ce26f43cc87970dce1d145c189e317b204c409a822d04622434355814b18e9119645183ed881e2d1a1cdc5810cad0dc606e839b13161044620414981e2245c025837105820522155c00b0f51052606e866f179e05941948855033618940a48865120e264c27382ab0f2e2d9402f89550e0a12f407385bb08650526206814900be25544f780f715ee262a0a4c0dd081a10cc25e8435179e215431281650336051c19487ad0cde217423c8b6509be1ea42a4837b00a605242ae43718096245c078845b0906123c16082ab8cde219442e8bcf10aa29a43c9877d10d217d44b941f9964e2d3a0a4c12b16ea027c0e040f18f562fa443f866b0f56245c49985f708e2284c57482f7098e21bc312830f01e2139c49b89bd16ca039c51f818f14fe222a078ca1305ee21bc13c830f10822ba426382e708e217dc44980f10ef218742ba8c591116017c0a481ef03f20aac0738129024e063c05d87ea83f3189426387b3110e223436d86df0dba1b943c98b8313c62b1c3288135045a08c444b8577078e13bc035836f0d59052602f8575044e225c2328577153d03c64498279061e189417384710bee1ecc443888d02161b64371878d16222e0c4f18ac70ca204cc116822f046205243a0874312521df430e81f9173203c435c868b0e2203241b8842a83f316740f78551113215c462d414982662b1c1878625098e11c43d98887111a042c0a48b9901e21ae435d87110d5e0fb456b41498ca61ed43d98887111a08440f781491116017c2c78229044e260c14a8b748293131c23885f7124e145c0cc814900f22c7436989290e1207e2519c577146530062748c4890ff1eac43f8be98582224258cc97b12de1ddc49f83e690ff19ac3d589171266284c57482f7098e21bc43f830f0c4a17dc22d866b0926224c02f84e7080224dc1538b6501ce1c7c0c78c350849284e4bd896f0f721d8a43fc5f708b61224445887f15d2131c44b836b0b0218743bd89c5925225f458c487f8bee21fc44b877b12e7160430e487f925217dc43f8807098e225c2c08a1701762a640ee829e90ff25ec06b889f10fe0a7a499c2c10f5521661ef83dd0b951eae025885710c6245c0918be9107a2f3c19484710cde05940cd84c710aa18945b284e710ca13a426f82eb10d21eac1a186ef0de21df43a2861d0a2e15d42c0857707d221744b9886a8f571eb43d48549098e066c238885f10b21eac131826504ce1a8438a855d15ee1dbc14d81c3017624cc36386c50e461d042158a13138a145a2aec05317ea08ac111893d0b1e15723d4c0cd082a03dc093805f0f512fa6025883d009611c442b866f10b21eac48b81650336131c1778bcf065221543128b6509ce2194244885d10d216041b5861d0ef21e143bd87830f1a1bcc4be87450ca20d0c32b851704ca249a5e7c2f7050625ec1e48bf5019a1dba0b2c80302ca0bfc44f854983d207ac3b7416590060bfc44f81648a8b15142e3854896ab169c44c4a2385c2288c17244ef89de0f1c3b683ed0d312c6e20788889567134c5664a9789a6229a529ca53001e0672548c71f0841294e317828305ee) (q (ReplayFast.packedGroup 6 0x14d249bc46f12e9202623588089267185c49b42bf8c160afa22ec45d1265264e3098c208dbb2be436e47518bf21d42023c203008d00861b68020931706246234989830e15ea324c5e10c9121fe5e0887e82e3173c0b845358c0a14d24bac5f9153125ce3058c029013182c5e8435b86b620224b6c617187d25960018c12926f000c60a42bf8af20afa1cdc5f50735129e2fb84a683cb17e40f249338c0e314a15dc6170575249630b8c1a922f179460446598c2619621e4c60b0791244633d89b481ff0a3407f453f8bee14fa22fc60b08bd22c601d88b091b7123c4f748d180ba25b245cc60b146922ce0da8b4a915f186446845718a1215c244ec4d712491f563088c2e8f53184c60347718c2627023b4c61718451c6617d897a8e270be456d470985022bda375c71910c11b1602c82228853175c2144141905e0a2431782f7175a274c170896f14da241c06c81cf0796050404289108c7b186450340a7880217e44ba871f07021cac52e80a68b3700440048a7a89f318b440844ed87622e1c1dc44eb89da1a4a023c1ff042e2f32010c06903ce011c0108ab68273163c4c1832903fe089207fc0ff027202e2194c58f13062e3c04542eb83f6089202bc66d00ad053e248805f0dda049c07e838c824708c42cf859a81670df41d940578166015c27589af05820d9c2c5833b1206023c20d88690246148c02f8bff15e2017c248858b0456089c4c18b7501b20ca2091c3670836048c23a858106d618743bc877b0dc624a44be8bcf02ca215431282eb0a822dfc2ec85d7029e0b52275c05709d613e431e86bb858221aa35ccbf716b118f619d8903011e106c31e852300be12442c786ed17fe0e3457886af8b1e017c2488227045609544c1877101f604a231ec2c1083621a4091857d0c79148e160885c89f3015c4d744eb80ae0d9e19d890917f5096e02c812a814f1c8429788ad14721aca02bc057011e190c19d8281014e0d9c12d80ef09d60cec321808f01de231c1c684f889d7185c1018a25056a0ae45e980f50c92309c389425b80ae029c047825b058e13ac41c425b86ce0a040478643067617dc163882b107220cc30b840108c2289412d85230536082415a82b904c2039c07a86b90d5e074c1b146b98ae615ac1bf857514dd096e41786170502190c19d80d9019a1cd412d8b148d5f0154018858917fd096e5c582070a7203e412d8295039e1abc19b826116051abe3178695144612dc172425b8502096a291c4910ee2049409580f9183113ae14084ea86cf0e3c140808f0c860cec29180ef07120d9c30b8203144a0ae407a86490b1615ba1b3c4750bee0a043ea88db116623ec478836b0b0220bc253881b0ef624a44be83668c93179c29c8bf50d11148e23a82c70bee0a0404787a3104e20b441c883706d61604253877b125225f441787ff06ce20cc275c48701fa14145c589a486cf17dc2008977084202ec06480c10996130c14d88090ed1096e483825a814f015c05980a7011e152c140864306760d9c077838d09d618945fa84f910ea0bdc4b7897b0e3903be14084870c3203f428280ef132a26fa275c54b011e0e3441784eb09f3124402f86ec89d717dc44e87bd118a230440688470aee1004230861d0ef21e143bd878d0de624a4328830b0ca6167c0cb8a9b07a7132c1b78420832f0bbc0cb86ba86cf023c16385f70c860cec41586eb092220bc2bb87ff07a620cc23083670c3a18943bd882312fa241c266c1dd13cd0f4e41784910502186407e8505144a0adc59280d9019a294c12e87350ee20cdc0e6812909f20a5c36283ab0a450d9e2bb882d0f4620ac2fb840108c218743bc877b0f1a24a432886530b3e137c275867f07ea148425e853f084202ec00e80c106de21841478822814f152c02b80b3011e190c19d838f07161abc05380ef8502121c30c80fd0a0a2864512899501b203341b040a78bee15f425387790e421cac23a82810542314435c86a90702029c2e886490aa9029e27684eb070210042fb857d094e1de4395847508821e3442c87830e061dec4be89290f0a1bcc04785090ca20c2c2cf8381080211d42fb8bf5014e0a6c05d83d30999029e23a857d03ba07a40d588af0e76029c1b380ee87a7100405d80cd12ea0f4c39d87d112f6065c42882e70d77099c1a146b98bee15f4253877b12fa2f2447746af8afa0b1c2fb84a718e61dea1b3c6b90d761c44357836701251bb62c789648dd70b1c41b46c5890e21e2253c4750c39117e200845f0e35015e047864306760b1c3ef80570ff6185c140820317a60ae415a8a250cfe162c61286c5130627a45dc8861066e01fc03183f50dd9015e3fc808f058e1f7c2fb8643067615dc29786eb0fda163c1fa84a70c32121451286c503de07ec0ff805707722cac1bf83650ab21bc63ac86ef92fa1502253c281155217dc2bb861d0ef625f449487790f1a14bc3f087ef0fd21e6c05985430a8207740f381e106de243414b829b0c4a2c2417f80bb0ca21a3c3ee84a70b3e1c2a376ca25056a2f4c4c1808b04c2170a375c5770d8f17dc31ec47502ea187202bc48500ae017431e87728d8b18641408bd31262260c37282248c7b022c27c88d0879315e45ae43298f5a08040fe877114361dba059c309060202cc19487e305060bdc31789cc81670c14180808f050218f405986c512de) (ReplayFast.packedGroup 6 0x2c44c088af10361a0c463c35106960c7c4dc481b91e223dc55f8195103522be47887d7031e237447b8abf1037131c234c72308d11a160448b950ff50226457863505f60a0414b89d301760d1c60588f1011203744b7881b11d22e3c47d883918c61dec494853f16e212f426388c70d0a23da457c34711e218d4140846108da23a451887fa910703d4066805f130230cc09047eb86920d2c13688dc868f18d45a086190c6a0d1c441831513fa29fc0168aa10eb90d1e31a87bb172e2c3c3f58b850c3218d414087d7052a00b43ae8a7f020224c4180831f0642266418e88ff041a18944dc821b04322e641a38351115e1a0c47b48af941e23fc20a81470ff623a423b86190a12131c0ca8b6509be27344578b0b075201bc0524347868e02845e64b998cd219ac1a881bb11ed2e5e3f587fb170a18d4007800701ca0be44bd8b95859620e25c2c63505f62e5407180d30eba103430c8281052e074c2f9862d17092e565a086349473120c06e85048fd718d4140861901fa0ae417d89d312de0a5c06c8b8f0fd51eee17d899a8c6b226416487fb172a28e447b87d70cea18ac31a81b70f762e12542c0cd15092e5647f8899172a23a402bc2c900ad2e5644c8a3911ee2e543fd848d030e2e5a5cac2c9113128e644c8a390c8614242fe804b172928e644c850905021f5c47f8613129e2e544178a39172e264c5fa807d00b22e6400780cd045a03d4621819d164a04841be821b01422e6c20a848901720e2c0a184b508b12e6e1c683b509252e66140899300b22fd43098b8f0eba07ec43f4a3994722e5e163883894730a0406e829b0c261f5c5e381e914712e5616487fa97231a941164b8f97ea07a43ae46c5851607ec3628992970f03d41468acf1325275e17b89d686ef09842d8401d803a0dda5b4c05f0b1a089a4b5c05f0906186407e89a7132a25ac09349178b16245c22b4b2d882a03dc22a4aff86a20d240da88d89017189416a89e3026204cc4054a5d85f60d424f9c1b506a1009e5e18435000a009a3abc8b90eae2fba16ec2dd0ff522ae08880b116590de61bc8b908e2b0f34009800900220d741b084308b430bf426d89490bd218b438a84368b0b17c41ff8a5d0571107e3128afe818f0d945768436817f161406385f912fa24a42d088ab017e107a46ac8d5100d11a63a18468804f009c08446df87f2170a16ec0ef0676190c3ce8ad705821f8c14089f305ba0a6c37281e90dbd0b76101828108ae0fc414a853905ba25b25aec4e7088527ce4bd8b5c8c6318c44f94b5d87e20a6236fc41108b61b7c26b8a2496b3103c615474d8e9a15125aac4d318552d2e30982b5149a2632125c31105a6092c3284a5195b2294259ec58b13db183c4f64b2b96562cf25a3c62f0c812cf606e8ad69657034c4a84b2781e6241606681208f7713cc26889048dbf116c36f87ba963b09ac12f82228d73009c35c4b178b16296a578c60f15e104260848126962b00fc60f4af7912e21040f1882495e316a42b949d181c21e2c4e84aeb85022fca572c75d15b715dc39d410782fa041a56bcad3104a0b2c3f34ad385920b1c3ef4ab796aa225a557c63109752aa606e848d02552a860e681d105692a7e0db8c3300952a6e30083810afa156254cc28105691dae1ef876b0b490d5e1ab8359088129fe1468aae94fb080c6074a7b8e1a1cca53bc0df01a21cda539c0df162d107e26284bf083e0c2a529c41309fa114a51ec4b30a0d273624d8a7293970dac51e49bf930e026411449898aee20da458c4d1079922a61b28575076918d6309898d0c6921ee585813e8f9705fc19a47c980ba0ed23e3c397052d1bb633189cb18711abe3208aa30d5d07660ec82328d5f0f3435744198be612c420c46af802226fa0efc1df03e2072a046c08d116119e65b88b3d08bd18ce46786328c6b19e4331866109f629da319c8a90f961aaa275c6330c6a2fc2185c35b0a8d053e13e822f13c503be02b87f301de204c163883105fe2c62077c0570fe6294c04782c7106203bc17382ef13121f22077c8e710621f1c46585fd0cda190c19d82c110c60a040778bf5109a238c58c82f710f618944e688e9071a1abc0a787790f0a22fc3c686f30dda194c18581970da213aa4e6c281030625b407a87768ddb1e34390866d0616273445c827d03ed1abe2fe866d0c860cec160886301de238c4da88bf0922163c02f8c430dda24fc02186ae936b17d42c0846b0c3920164b7897b100a0bd406b89b4900b2014337890694df216c5614a698016000c3b94a5380ae0c0418488630fe60c140a0887a80af17f402b408f8bfa190c19d804b011e1fca43ec7e510fa24e614083e088d311a449c4a3f913a1902466c8cd172e10c251dc5ed0a72289251cc53b0be51a36346868f09921c2a51ac2f710c210bc3204a2985fe28b238ac00906f51a86316878887e71a8438a83f2944b23345d24a1b853e0a5c1428aea940f036c53e49ef80620d72357c49100be1bb44d486af0719273637187210f1a0b4c45c830b176925d602f805317850fc607180d30ee5053e0a784910b1e0fc44ba403b807600e42ac476d8daa1db2438c8710c4a2b4a0c1c617030527060ec853a937f00245ce49b596660a7a4c4c28317ea25bc4bd87328ea320bc3ff40c38af21d42023c21b008d0086061802092eb017c4c445358c42))) (q (q (ReplayFast.packedGroup 6 0x30ea4c7c003137124460018910931b000c4d9498780062f12343c0030d0d183e001860e9307000c4c1468980061a224c2c00313410d76001835c86c7000c1b143cb80060f2a4b6c003131d0d86001836092c7000c4cc495b8006261a4acc00313190cb6001832c92af000c4c248e180062382499c00313f5236600188d88117000c045480b85da202a492c16b01fa2e22014c8570052200a0b7c4e902de144a48bc481089d23a6001876f0e12184c344471580060b243b9833b0796190c2fe804b0e2a23a248ac2f7168d1c56284848d113a1c523e4c58f07f21f222a5c56f0ad2080c25640898b5a0c8c3324043808602221bbc54b06ed1d762a5875c9203152c4e048ff962e022247dcaf1011123c65b4808891bb245c04448b1967a0222425c54b156d20564f680888d73152c35c47db94fa02223e9ca3b01111f3e2a58bcc8f9b2f9404446498c9202220c1c1830111115e22b80888f87205404447bf971602223dac96d01110aee15d80888f63249404447ad951602223d4cc2501111e962a58a0e8ed31da4044479d92660222383c9d901111a6e4f580888d0f1c1c04446319376022230dcb730111185e4d480888c2b2db4044460f8d0e02220eac1d5011116c658180888b572c0404445a9949202222c8ca5b011116364d18088841308240444201840202222b2c565011107f60fe8088840f081c0444387870e02222c5c5ab0111157e2af80888a7314e40444203840602222b3c5670111162630780888ae71854044456f8b1602222b6c58d011115ae2a585908ad3185c04445638b120222106c54b0419083e2a5820e8ac315cc044453b8ada022226bc56b011112b62b78088879b15a4044438d8b5202221c5c5630111020e2b080888103152c34d407b8a9614ea020c54b071900fe2a585b0807b152c1c5400d922a0222005c54b0c35000e01f800d0006002c03d88b1002a19c43da800d0016000c03d89d70eee00fc33484d7008200f41e684d1095a12a400a866b08e21cdc480863f0fa60b0c3d28271045216cc2c5858f0cbe022406187be80f700fc334807b0fb619b43da88dd13e901ee3d8862b007e19a44fa40438c1e16a4318403f89ae0b0403d8083010200fc4b187a909ae00f400687b511f606e4554403f8f52010c01f841b0f5a1f343e182c90f3a121c22884f711e21f6a3e1c4d70f521eb43e687b5001a23ec01e803f090e25623d6c7ad0f860bec3da47c38582135a3d6c00d0006002c3d6876300ae003400580030f521cdc4a78675116219023d6c7c30f3a1eb43e947c3858a135a3d6c7a909ae180c01e803f037204844ad80bb0f7e2dc44b489b48f531eb442584d70c06010c01e800d000600fc00580150f8626443d48777139a131c47f83650f620b0c4ab87a50c3a1dec3c189290e8a1f3c3e684930a7e02ec090818f0a2e240e1f4858f07691f3e006800300161ddc24487ce9203010c01f83ff080224043e648ff89ae0a84481800d0016000c3d48777002a273426387ad1096135c30182fb12ae18743bd892912fa10ac21080bb0bae0a7c0ee88fe92af135c16187a5008200f42ba8956939b135c15089030006002c0068747132206b401e803f01ae04823d4c4d70542240c17d8003001600344c880dd0f86120c3e6848f0f7e00543d6884b09ae180c14c85eb16ce1ea430e87790f1a273439b88f713af134c1e649cd89ce1afa4c8c00d11f6135a4a6c68113e92406308845891ff151c3e947c3801a135c3e188fb858a29a247bc67713e91f3e3df836b0fa51f0e006800b000623dc3bb80150f5a212c26b8603008200f401f87b102522c540c781ad01761d1c26387c30c3a0b0c2ba88fa8f871eb4021803f0ef61e0c49487450a7e2a5428947b19202135a3d6c45b09ae0a8401e800d000600fc00582c512061e7409488f703721ddc23880148f5316043e944d78f5a020c26b82cf0f52184c04087b1066e29b23d8c7b10f5a1ea430987db0c2e177c2f2800d0006002c17d82970fa62b940ee88ff0cd219ac4fa88b10f9d1ec63d687a90c321f34006800300161ec43e148ff8f5a1ea42fa8617011217ec51348fb92ae1e9246ec62d07991ec601e803f08b6119c09481b90f9d1ea63d680030e122f0226bc7ad0106020403d87b109ae1ea2425c5f50fa51ea601f80411095135e3d6803f0082020403d80830f621ea446e83150bf6177c3ed800d0016000c3b184d700960b2453444d791e2135c4eb48f781ba2c52478c00d0006002c474c0570eed237653687ac915f0bcc57f834b04de236244cc05f01fa206c4c08c3290d7184c31583210cee198a41ccc33023226020c8c4c70321206e2448a708ff719dc4c847eb86960d4413a88d889ff18444c284fe8faf0bf4552475d87f201fc2c78bcc82cf09c433d8ab50c2627fc619816713251aee1798ba285c71034241843281130b8c44c80890d751afe312894c8d0b01fc04281be85c70bec3428089058a21aa0adc28310c2241c18c815b05c51a163fd896f0d0a20e404482c310d51a164bd87b90eb918d6071829e832306442894347898e1afa044c6350fae0bec60688ff011219a433588f70fd6268418e88dc811318d417d8281052e274c01680890ff60d1c4a2875d03d22e521a3c0890ff618d414082fb052e274c01687d7181a23fc1a388e90bee1a1438c8b0f0eba) (ReplayFast.packedGroup 6 0x10c1408b0e80872a7c46588df0c5612cc446804307860f041de807700ea01cc1ee83db07b20a6417f879f0ce60e3432f8ab709fa13cc4678471098e1004300869c956b17c416382c1053620b442f818301ea261a54fc4b3111a216455a80dd07da2a7c4678601160a119c5814a9f881a2a7a582c4b3111a037458289d3161f0b0442f4b058966223442c80dd00860f0c1e083bd00ee01d403983dd07b60f6417f879f160a066c28a873f0e5610f422182c707fe039c4168975024d2c16259888d10b203741f68b03913a2c061bc8438956b1fbc2598ab18592223254fc3790869216624788f889670bec2598669156a2a7a259c3c307820ef403b807500e612cc42c87d089670bec34084b315fe2a2c3208ab709a6232c2fb83dd07b212f428787430efa18742fe8ab090b30f7457f83d909660bec3408a8b0c8212f4287873f0f1a160c416860f04e2237c1a4830110b12bfe3408af385f62a7e5068a8b8c5a2ada506c9d70c8112ce34082fb08b6074450388cb08ee1fbc0dc89d70965282e27b865e896727d429284b3156d281e4e68a3e83a3116c17d83c307820ef403b807500e611ec23384710fde18cc46580dd146225bc206829f086a07444df49d789a22ada354c2ed1515029e30580a68c0b1814354424b8c4a092a01cc0391419233624588cc8e37182c38d46078c0e2d72402c211100923b62c78a0a8c1305fc476414b8912052a0dac1b513ad107e304841e8d7f182435f49cd89162a7a044c67b011114a603f89cc8a13123c50344938a12124a24dc509093512562848494837f14240df41c18a12070226ec50909b91266284849887fb14241fe45038a12140a280c5090a01005629480148a4f149c00a45258a4a0052290c521002914ae2958014836f06dc00a41bb837600520d1c1a30029069e0d38014835306a400a44f189e20052268c4d10029147628e80148a37146c00a41b98372005223fc47f0029121e2438014890b121400a44918922005228fc51f00290fee1fd801487ef0fdc00a43f587ea005228cc519002913ee27d801489eb13d400a44f389e6005227bc4f7002906c60d8801489b3136400a448d891a005233fc67f002919d633a80148cfb19f400a41b383660052341c6830029122e245801480872ad400a86690cda237c0218ab695e3134c55b4ae587ba0f7c30f862b0c9e237a55fc05711952ade009801100121ba255ac671111a19ac558c60f11bd2aa6179868104e226ea54fc5e90c5a233254ac573070e12b247cc2c90fdd0aee15d88f8951f10045b04a6d87be0f6c1ec852f0af20dac5a84a5f8a5e15e44fd4a5b8e561c8421e8a458bae27ea51dc9fb166a10f2510c9fb0a5e235a505c27114bd2816235871a93f70f6c1ef855493f3193428949ef88b60ee24d1c08115e5225633d8894933b26640ff8a0b130123e652d800c91eb279c3d648ed82fa05ec4ce48e581ea1dc2461c58f172522ce06e829a87c70a341f14447888e12ea458c53903fa22c212dc1b504b522564888349036a255a433c25513f120d61408981116626644b18a45024116a63ed87a900be0e22277c20304e229344b188dc85d326fc21a404b831a0d2a00ac4ef18ee012c44a868105d20bec00a85a910ce205e4cd89850b721fde35281c48b7329b40d2c1a511c1044617d899b13a600b435281ed038a04443df45a9802a0b0c41a44ef8096225434082fb13f50ba64f7804b112a0bec51f804b1475052e1c38b2c811f120c282404b802a3182023c38d0cbd005602384ef002a0ba40a582911442011c07a81830bfe012c3158613010217cc20b8010802b0ba40858047112a08b42d4829b17ea037400a808f11f216e43098993132a1b1402c8115134516e602384ee8b530ba4116814b05ee011c2f785e50bd60a041428867002a180c029804b0ce62c742d4820f0446089c4c185b916d51a162b7853a8b1b12042c642e9808e0ba444a45a98ade186c30a85a90669052644e89b2818718ac30980810be5011e17d8719140a239454a8817028e052454787f70d0209c452e83490d0a05fc0458099014223d454f828701620a5c55489a10f521d7402388c312620ae4476840101852aa61628866953f0bec38c8a950292205c0a38a05038a039451080511562083c2b7414981b2052254ac2fb05320a7c1438a20940b251400a8a210c6926364f286628d7718bc17986bb062a28141a582691319233644e88cc9517053c4054a7d933204a2538c5390ad20a2c2f9496b92d600f44d34105820a06240be834c94db26141a4831d133129a617989ba94b7237402c89629493258c1a741678642059a51dc6811129289607c82b2941f080c47849fd81f2022a4fdc64113df18b45d442e381ba0b8a4f6c3810c1629ac5e58bc893d71cac3908b0493b30d2c12a817d013e022a4ebc26f0ccd231e20685730be5000e00188c692ff000c4bf48af800622ba44cc003113120e600188388fd7000c3f544ff800613fa0b3c00302cd220e0018882939b000c54f437980060de24e0c003169526fe00189ee9377000c57f49b9800626fa3e9c0030fa5259e00189668653000c19449b38006289209cc0030271192600186489353000c5e349a380062fe23c3c0030f0d0676001819c9343000c60642bb80060aea4ccc00318651ea600187a884b3000c12c49918006)) (q (ReplayFast.packedGroup 6 0x2438a43bd8b7226121cec53f12ee131c1b2849107ee0eca0fcc4b11179074625b84b90be505b63f0814985922102086c2fb0cee01de138834880eb10340fc4073870e245a025c52501421482021c16d021a0524446804b008613dc46f8abf029222340e88b028087043446981d10292012c02185250a4202841fa803d08a205f4039840d139210cc06e81bc80e7043446981d10a420fd445d80430bfe0f0c1e083bd00ee01d403988cb08ea0e720e8c149111a0434025848711f105b608689d682932a2c086868305f62832086c04b008605241ed888d05f61c640b686690cd6237c4a78611021a2e7c138891109fe083c1a48ab7137216cc3ea416d87ba1fbc021814907b6223438c82fb07860f041de807700ea01cc1ec85ff03a20f7c3748945113e232c3cf85f7068e05b437f43df87ba1fbc1ed888d05f605240f5899b058a217a1eec14907b6223438c82fb12de1ee437443db8ce20524025804307860f041de807700ea01cc1ee83df07b617fc31982c10592217c3f78619050225ac07e882f0c7a26545fa88cb0f3e07bc3748057128210544a7873f0be61c84296855a8c67116c2388b031195052641682c7105a012c02183df111a0bec34081490cd618cc46f894f119618445cf85f7109213fc46b81f304ea2e0442f4149911a1a0402181d10bfe20b40a486cd15ca27d425e88d715f205b463146cd808617fc3ca87930d9a1df44fd85c70dfd13ee1b585f9157105262bf8042821b223417d86430eb5012e02183c307820ef403b807500e613ec025810d111a19c446784670086250c39f82c105922b7c42f87ef0336203a086c1491196233c02584670086182c1ee83db0c6604344a1877914421bfe086861c8c670bec33588df15e22b2a0a4c3db07ba010c467860b0096119c5a987310d9a0f0c1e083bd00ee01d40398149021b010c1e183c1077a01dc03a807309f5012e467804b021a2bfc44644fb8aee1f421ceca6d0fa10436021860b07ba0f6c08688cb0592100423087ef087a1cc4366863311760fd41ce88d30922148426884fa821b234c0868a3b0dfe21dc46f894f140f2274503852094772274290866d11be253c503c3f50b6a2ca42f1865e821b123447c404b91a6043446f88cf0096223433688770dfe2afa43bc66d00860f741ef82f7157e21dc44e83050b961e44404897d1176122c54f843911ae0d94458c52f0bea15dc2a046ff913a010c30583dd140e190445d880915c9012e08682fb0dfe190451e818100951bfe26885190096141a086c4f30086233c30583dd07b6043445d84fb11621bfc510c5c70b9228ea4a1c60b07ba0f6c52d48b188b6118423688cb0fde227406e8b008dff010c30583dd07b60e743ac875f12fa1c145a9843d11960ffc2eb848b113a10c45ab88d689f7010c259c577114d0e765108042829327ec29787d0821b13ec467810d0e621b34319410d87b2010c2be88cf08d60f6c0a486ff07320d941ce860b07ba110c259810d0fdd18ce021860b07860f041de807700ea01cc52f87d08967010c467860b07ba0f6c38d8b5307fe232c06e8ab08293182c1ee872b0e42291438d404387860f041de807700ea01cc02188bb0292237c31585890ce60e3432f84b308f211ac27b86328967010c45d814911be19cc3158589071a197c45887ef09660f0c039807700ea0ef41e082ff0f3e0bec4468a5709ee066c3388adf0e7e1cac16382c1105a250c42f4a57808622ec0a488df0ce618ac2c4838d0cbe185445887ef07b60f64467860111ae17d42c08a8f1196037452b83ff0bae2ac41b28ab8956327dc21a85010919295e02188bb11621fbc467814911be180446b8581151e232c06e86730c5616241c6865f0c2a12cc17d888d07ba0f6c1ec8a5706ca27dc280848d113a2ad42194a8f87ba0f6c1ec8a8e92870a041ee83db0406060c31e80e7119e18042358442916312cc17d8ab08967052446f862b07860f041de807700ea01cc25986010c0618cc458885f13360b243f789d301fa00b406687bf11d122c6259860310be052446f862b111a1d6e56e82588967052446f862b09661d6c57886408eb7052457044b38966010c45d83c307820ef403b807500e6232c3e8847507b60f642c0836b07321d6c25344b38292237c315804311760f6c1ec86690c8212f457888cb08ea17dc46b858106d60e6455c87010bae2d8a0a4c9430966010c45d85810bea17f41ee83df02920bec17b888d10ee2afc18285cb0f261df430e82c1058e0b2422d885f105a061c3f74149808622ec259814911620a5a0a4c5fd07be0a04141828510be21dc0a48aad083d22c645889438cd219b43358af3111922c602188bb096617f40ee83c307820ef403b807500e6250c41688b118c626d40a4847d058618cc14281cd0fde18f442f48b18b0217d42fe88b09287010c45d84b30b0217d42fe81dd03d20524458c7790ef61e344be894315a905262c085f507860f041de807700ea01cc253861d136a232c22d84790c6610340a444b387860f041de807700ea01cc3e840438966010a42cc4f710f112ce259888d0ad22c3a021c4b3111a010c45888cb10b22c0e16487ef058e0b04416818710bd2a7e06e88f8916312cc02b888c808722c4021480f905e203a458c4b3111a0b243f788df019a036437482c7116220b2021c4b3111a) (ReplayFast.packedGroup 6 0x245c47e829111d617e400d8725125224bc3bd80a90922152430e8577084e23da054c91711fa0a4447585f90a66187405485498ce2250a054c53300be23f414888eb0bf2234c1b2858f00be15142a081dd0a5e230c30b82710ab9006e18d88c900be006c1b280a90a92234e2c783f50775152614888eb06362324054853309862074263801b06ca017c48b88fd0bf2247444d8671033618743c187450a2e0fa42c783ba81530c6c464805f122e0a444758491091223cc261881d098e14fc05d88d310da0a045448bb301ea0484294891880370c6c46488fd052223ac2fc801b0a66124424488f30802130c05484208a67017c2ba88fd0aee132c48b853303fa15245ba88b7825620d6294808a8a6723f42bb857500be23c41148bb3130603345ba44cb840226c2213c28104062f4c3d4401b8636232402f891711fa0a4447585f900362074213897d0ef6187433484cb11360b04417886c8997035c17c8a43035a2a945d98b27131d109e06b88fd0a8a077449d401b91fa0a4447585f9116e1f64213854100362dfa213c31b119223f414888eb0bf21d2c39584cb0176033406c8977084e1cdc47983ff050a253c48e85f31136075c160863d10d9132e02f891711fa0a4447585f9099623cc2008421098e124448e81271136039c1608a6b10da0dfc5758b5e8997017c244812701fa03dc43682c1106a226a261c2ff07cd01b623a858106d617e42a0806d0037151458385d70a66006c06084210d2e130c26584b686370c6c4a1c91d113524f607f8bb30f750c6e14888eb08ea0cec160886d05020f9c5fa82f7126a253c47e8bf1127a07ec03d831b0e6d24f631e82b911e6039c4f649358f6a080c3cf8736922f17fc3008a1f040623cc140863c8523245c5d983e70522077406e88fd11ee03fc0c3808f01ea226c246848f11e6060c33888c90c162cc44da492589722df248ec2fb07cd245e06e8a8911ef21b4469c3e705f61542013c48d0866009c0958519127920d65d98a5481ff033407a8834819703d40658acf01fe022a44ac3f5076506c60d8808a91071354561485f8afa23da304c2f1130a2e8c30488e08d4313cc0234615808e185428040a5814a225444882fb0d42217c3f98883059620c242fc0a5112a224417d8795077a217c4184895858e0b2416088310fe603bc43188eb050221ac0c180fd0b51220e052856f04e20bec4418a5d069201fc03e80990142234c3d485c3071a0ce21e1c3cf0d2102961e187f305960f0c3f98831014a225444882c510c60c84086489587860b243f9475f8b6a1992052c83107861fcc05288bf0efe1d7c162886291070bec52e889f0692202e0bf81be8eff09cc3ae475f87861fcc492827112c618321e1c0a5117e0f0c1fc888305021d7c418877f132623aa3afc883101623ac435875e9107218c44182c31061220e431879517d11dfe08580ef0f2a22421e1c10b014a22fc1e188eb01de224440588310b1e017c13888ed172626dc2e1893f0efe220c107480b821603bc44882fb077a217a1e1c3c3101620c4161886b10c5202e1e180a5117e202c1388891133e21ae1408c369017017c2c78085118626dc114893f041e0a1c07a89aa8787029445f88e70aee14bc2ff875f1062163c02f89830786170c114822b011616740f781dd126a23d23afc2c71122238417d88948787163c4ef40a5814a218c1e18891058620c43ca875e8d431a84405475f814a218c16287f28787267c052c0a511c60a041c7803d078623ac4a7875f05fe0bdc43548f789be13dc338847903363112435c6190f1218fc27e841309762c2c4c6475f852e268c3c443c38786203c44843c3814a238c30c838f007a0bec3dd89d3077a1fcc1e1849b059620c449f80b1016a1152052c38f11ce14bc23588f70502245c4758613014a22444e7832101ce2a640f78a9b0ebe1c144b984df10d5029647b891711d6184c14088e70a5e17fc16382c910621fcc4c9827300b224740f78a9b0e421de44da8671036e0fec052882f17ea01ba48ecb25044603d449f491791ee245c48e89258592224248ec8f7122e042c47385f50c0a0f0e17d8985078606ca302c46b0cd6139c30249178fe603bc44882fb077923de43182c311ee20c247cc1e706da151a47bc86305820b1446fc89111af1e543f948d38c5e056c4fa48cf864a255c4c781bb06a1232e4b181bb0005227e50d889f127d22f609981350c6522ee1a4834b0352263a0d9c99b06920d2c0d981a9038a263c352488d8b160e3419b487789ee113a42fc2c310c521262fa854313ce14b4354482d835206ec045464f955a193a407c2c901dd202e4f0870b0c811fbe3a1850e8f3f15a41f1479585f62c623adc60113691c461fa83b88e1f0fec00a451f87f6147c52446ed8c221bb2385c4d10f111bfe07e89188dd303f40dc8129124a016c4b183e08d9b12d428146ab85f2227a354c2810ad217ca023c589008d01ce2b9840d00e51a6631588f68087010c35446938086202a348c043157902fe02180be8d1b010c3464633808624721f9c04307e50c2e021830a8b73010c5a6435b80860d6a0c9c04303250c36021830c8ab7010c355428f80860a3a27fc0430d2112e60218710896f010c38743df80861a6203cc04300f10f76021870a87b7010c34943d9839a08321e1c1bb12c50f0645180110026))))) (q (q (q (ReplayFast.packedGroup 6 0x1de3408076806f1134289401d8b02214200bc78d0e56139c2eb843d0ba2154c58f400b89ce119c335860305820b0c162801d012a002c2e285c90bea22d43cb88090e0a10fc073883711be1fe4462805f12a9002e04a8643054210ec00e800b058a0b0c16084670cd6180c00b8625006e18743bc878d0c4a154400780eb11be2514076c2f705f621ba075c7df033a208a01bc577106e15dc44b87f91552220200bc0950876007416282c30582139c233866b0c0622d43cc87970f261b9c38287450efa31c401b861d0aee20dc00b88df128a0bec44b40958bee007416282c30582119c3358603033202540e782a70ef2262430e40958bee180c335846705820b0c162819905f6100400e84e7087603ac38f873f0ef218742be857701da1e443cb870518e22bbc22e82a30a9a14d435b86250c4604dc26384210a1e144c04a83c281db0bec20084e7176222d42e581370c4618842d1854f098e064434e84210a2602541e787d081d717dc301866b08ce0b0416182c503320bec200801d09ce10ec395878d054e31c401b8aef08ba2ec42e580ed026e168c2a784c70c3a1dec3c189290e8a10842878513012a0f3c2dc401d81d6189430f801d01e6180c16082c3058a147c27384670cd6066417d81cf026e131c17d82710d0229741a489f5031e144c0ad89130e8103ae00e80f30c060b0416182c50a3e139c233866b116a0a9c3cb873f0ef21c1430e845d033203ac17d82710d0229740c785150a260e5426387ed154a2032075c82b136a20da00ec0f30802180c16082c3058a147c27384670cd60e3c0cc80eb039e22d415387910f2e1c7c39f87790e0a1874577845d05460e1435b86fb0dea007425e8ad0839f1f7c30f862510460bec14182f5120e21844b7802d0e6a073c1708ad081d7180c335846705820b0c162851f01e6066420d84e7054215b4075872b0f1a11745d885cb06fe167417d853b026e080426381d505320a5c05d81eb043214fc1be83b50e460fa43f740eb8e3e180c335846705820b0c162851f01e6066420082fb01d6189409b84c7084a02ec14c82870a6504de40287dd0dd61f92075c6030cd6119c16082c3058a147c079819905f61de430e873f0e3e0e3c20084e7087622d43cc87910f2e1b9c3828c7115de117407680eb05460e1435b86fb0dea1b0400e84bf098a131c25c81370b3214c416d88050ff1007621284210a1e14f41e7801c8333100427387b3110e20943f38a1315d20bdc263884110de189413c8bb1054e2d943cc871f03321b9c21280c9008504d602f848f025503ce16082c3058a04d407987df104a0bec4b740f3826a0b1416088df128a03cc0d9c2fb0fcd03ce14380d3128a0b9c208860305820b0c162851f08ce19ac32181b3112e0bdc437862504f22ec43cc87930dce1df416a861d136a04b42ba80f3111506ce17d894481e702e402f848f01e606ca09ac60305820b0c162851f09ce119c335843b0aa21e643cb87930dce1c143a2877d18e200dc30e85750c060a8400b87df10622094518854905f617bc2f285f1050a0a7c39a87c311b60e2200bc66b0aba1f9c4488a1312a215241738ae9053614cc4208277050a18940a78b8305a61d8c09a8131026608c400b86930d1a130a2aec71911ae15244d48a5503d61b944df873b086a1604247871c8aa32ec429985490fe622443ca88308a93037407187730fce1c643ef453390c2208c4378b3314a9147e2fa85f7112e20dc17d897b0ff2239c4b780dd0e7607ac52a44c396ca113604a850e88531a0c0dc834e87e71f743ff848d030d0f9e13883e70d060d221f3c683119506860d0880287af11e430e43b9850e2f8a18cc0c906e610a40f242e185c20b9418c8a0086370c6c56c83998036296218dcc17129e2b0a0d9c4cb116d04ee002800f01a626cc21b848b06f5006e00d87fd0592226c18d881d11360e64140801b0ffa0ee43dd82fb0e3223ac0e288fd03ba274c4a780b50162060c0d9813b11e6186403d85f2827717e420089c302761c920d9c2fb12ba232c0d943bf8d06147a11aca3703f6178411181db00c601fc11a43b985f625144bd8bb30c6a1cda1ccc01b0ffa0b2444d894f0732006c3fe82c915b10e6617d89f50636006c1388bf114ba0d24268817f02b62a4c0df431b85f21aac4bd8bb314ee290a00dc91d1136006c160886c85231dec054c92912fa01b200dc31b003602a4464891d07ce0bdc14888eb08ea23f42c0836b0bca2fd448b87d9126a186429788f307020ee43ac872d0e0222e42aa845f14d6024c1cc824f02ee0fcc1df876a87730a44475801b0152232448e85e517ea0f9c17b893507ae23f218dc01b01522324261881d123a226c14888eb08ea23f42c0836b122e17e41608549098e21b425386190ef623cc4948a1c8153006c48b88fd052223ac2fc805f0152116c24884890a9223cc200831b0aee010400584c30c3a24f440e877b0f06226c26389290e8a066c210851706ca240a18dc01b0ad223da054c05f00360f9c2f28bf5052202a42b6857b0ace23c4114829516ea260a054c2910152017c00d85e517ea01045af40a980361864436805f0bca2fd4148858f0af611341558bb3118609c42a8401b8636232400d845b052223ac238846111e6017c2c788d307ea0df41dc8007006203641c38a890d71006e18d88c900be) (q (ReplayFast.packedGroup 6 0x1407e82ad12ca05aa10fc167000a03f40948b8900be01640b5863d03fe080c110808a836b059c002861901fa121c0da816b0c7a07fc101821f1232022c29a8221831a00f443c421f80b208660db8128836b001424381670c3203f45c48965036e0ab448c416792720012065c0cb0009047e2b7879c8197186407e899501aa0a040c18b2513b631940ff8505091200f405c8bf50ec502e6282848701fa105406580b91616061425a86cd0ee2050a06dc057103900160b38613000a003c14581fb023e229443f400581b600141ae802f15d5001606d8167051a264c02c800506f62de41be40db82ce035444980db0ce206d40078220836b059c140899317ea01640db8a850ec1036e0da858f118215bc2ff88ef0bea15d410c877b12fa036c5e488e281b7059c30988ef036a15bc2c7821f07c6096c3b080db15d5096e0b3861307c6088645281aa843f15d42fa85ff118208643bd897d03f6086c5e488e301b62a2210cc4a70c3a238c22d8186836b06d4140821902ce264c110825b000a087a12dc167132601f402c86130ec203d44728c43019a2e1c09081b70926258403d81d1028508860b3899300b209cc4db421f80b201f44c188a5045508660b3899300fa16a20dac1670502264c4e087c90082080a0b3c0d5112623cc33685fd02160a0407788ef01ba061c2fa829b08b6123c0ee88a5118203d42c08a27030504f602c808a824f121c42c411f80a601640da8760819f059c14680d511161ebc2ff810b019e01644c988c90cda231407785f512d6061c460845b023e123430e813d0ef2312c43a40cf82ce03d414680d51116042c06780ef1192264c0938671036e2412093c167051a035444585ff0f5e042c06780ef1192264c45f88c50bea03d401e8c43019a116c0908b870c3a063c0db880d0f06124c263874510522c2a067c5ff0f5e059c46285f501ea0a3406a888b019e2584090812702f6116c24686710c3a1dec4be894502b20a6c0e081dd0a52169c472836513ee050a0dac28b132506ae14586c504e6264a0b3c95f02ce06ac14080d51116042c54480dd01b203bc38e801b03f6184c43f41ab85020354445810b00b208844c981aa82cf0354445810b0502059c02980590e3a264c0f481ab919205c645980ee82cf03fc38e816181b22baa07fc1fb03d2089a06ac0ff02e2035410f811700b2258c37b40ff81aa0aec12d84c301fe226407e86190c7a24c401e81b504320acc4ca85f108b200b424383210796140a07fc16104de03fc0d5821901ea096c2fb82bb01aa23b40b381eb089906ae0b0825b0986263c0dc8167097e10a434185070952258c1fd852a82c30d140d580f504b60acc07f841b11da124c0b043459072096c261898f01fe106c00388ed092610a41df868312c6199c3eb806e835720e422d825b01fe17dc15d85ff01aa0d1456d81ab12fa1dec30e866905f6000a0d5c73b03ba06ac476871c84b703fc20d80d5057607fc0fd82170a9203d407c80fd055e26fc04580410a3e035410b81ff13321524157834f0cd20aec07e804103f603d44df80e7043607bc1db825b005a1d8422e871c8a3f147c214454983fe26642a48681000515260da829501a9147e3e4849289870c7c51240ff81aa10fc07f893e897f06e421486830e1e258a21fc28114610d160f580d485630da455c426f83d2035210ec4670c3908664c08a7c836b26044cc812082c3258c13780d5130226640b88121005a0f9c1df866702c201ba0b8c0d5043201644b182b281b7033c06d876081ab059c00d82bb02ce1a0425f8003087e130c10e8129024209c4461834f045615d43d2803d05620c0405d845b01aa03743358345092622fc2fb861d05fa1de43bd81711019035634084bf087e07ec261821d025204840da8271069e258c24383bf01aa15221a2c7a5007a02ec22d80dd0cd6124c1a288e70bee129c17e87790ef620640b8c78d1252131c0b88424868b17d430e87790ef61e34494817117da02920dac54d0d0212fc00184c3043a0484094851f14ce0d144b18161077e06d22a6c21d0d0212fc00184c3024204a428f8a67068a258c1df85499556199a29ec14f0d25087621f84bf0d02016410e8a488a6b017c24881288a3f0aec34084bf0006059c28f8a6712c60d143ae45338c3a2ab44de451f8876130c25f851f0a66258c02c8493025114ce261843f097e1a044ff834f14f208742498b76898710fc0ff8681098510fe34084bf000610fc4c783451449147e06e8a88898703e415789ff011512fe04a899c88bb11ac1c0857d0bfe27ac3bc861d0b8e17245dd8a9a84b7266412d89fd024911363b0871d0c0a1cda21fc223133a016452443c388fe10343088876872b06dc0d3808a870b10441b0432d8592106c077894e85c3184424386ed0cbe012c170852485eb197c33182e192b20cb413087ca85b706dc1fb8014854f14e40fe8a948547149c29283f5092d0a8624583f50a55073e44e84388333123444e891e826f037407740f385f625bc3ff87190e8e19bc06c8a54812b09a44cc400b80160c3c1848301058a0b0c07980951046209434082f315a225bc5d682f5140205ec3f5409580160c04184830f058a0b0c079809501da284a04ac00b06020c2418782c5058603cc55480ed012903ce3f387e50fbe0bcc03b40eb83fa0f2a04ac82310de) (ReplayFast.packedGroup 6 0x197a05fc2850f5500762c083d7126e1dea00bc16b03a6005c25f801d01860f8423e4017817e214c06185fd002e211c20881dd051a035440f858710a20f943a684a682d7030c17d801d035102fe00e80c30cfa184c19082811532273c17d846c803b1044061801d10a60c843098aa105020c744e7401d885210440b5866b0bfa005c42381dd051a1e9c00e881f0b0e129c3bc877b0e5611343f080bf10a100760b580e70cd617f400b884708220a342fb8211003a0e5c3bc81010e56319a0b5c281018605ac37e883f0c4a190c00b828d08360adc15c8301063e05b4427819101aa080c24d803d0575064633585fd002e211c208828d103e161c253877b097e0e9c1f0416d8cd617f400b8847051a17dc30288b504061e4c40f877d0b0e129a0b5c017108e0a342fb85690c3218144274017818605b42088281002e214c309839d139d005e14080c304421f8406a881f041a213c300816d05b60e3c2148411051a210c3d3816b056e005c389880082d719ac06180d5103e10a4226872b10a21de46314017898e139c33580d5080218042fb82b3056e05ac0f78569048a15fc30e87790ef61e0c390801712521d142ab84210a1e00dc0c8859f079e1b72110c28d041a213c200816d05b610442fb80c304420acc0e68281139e214c1df866b032a131c23489c284431044061822104220e5c0588b40873b2a8418ecb41005a02c4399420d82da104430c8a7f15421ccc0168025063a08343f0431d891228aa106c2cb02da186453f8397082105b616d841101860c7418f84b5073a147c3f082cb103e0e5c0b681e9041a24c228fc99909850e76061832110a619ac18a883f0602213c4de87930efa12fc1ce83bd0fc1130e60c881a841b030c1908963063a1dfc106439d851a17dc1ce822085b712fc16d447d87ce207a16dc0c303520c7418f882d0d0611f20d4c0c30d060d2c0d48348814706e424886e906960d44190831f12c6028c16d8bfd0a5512fe17d80c288530a34061845b08ee11c421444b58d02030a23ec8e106a111b64ec8348835306a4470444d851a039c07e8c6688231eec06143e185961f8200ec0c301aa1f8423e801d0c390e7606180d50fc2074c19088530bfa213c236861d073a0074423439d82da15dc428428d8186213414082fb14620e743f082218596207a0e9c0c30642214c18e86690cd620b417d898482db080c2b6828c811319ec044882d0a4d059e2aa8559049e07da061c71702ce213458d80c28293103420885e30502261c14d80dd146e2642061c84102ce21340b688470186214c0a485690c32213c1f0828101ba113414d822103d212fa0a4c84102ce21340b680c310a6211c14085f302921f8406e844d096a0a6c002822103a612fe302811e81870a0430985f301860f8425ac281089a1924101879e81870a0416487e101ba113414d82110185117614086130be601ec140800f03ae252a061c0c3072d1156377877a82db21040b3884d02da0f8220ac4df09ce2274245867f07ea14821fbc6a505350f8616487e0854f15b4153439d92f610544e9416d891e061c2264167908217dc0b684b507c2015c429886b09860cc44ac8c19073a0abc0b3867107ee115439980cd045a310c09081dd0912214435280a1109e080c10d8601008215dc1da861d06ca291a22ac28117ea11321fbc1fb0899059e2488166873b05b4420805710a6130c1988959073a19a4338839507ee09bc444439d9082117402b88530c2605b41f18ae310d6130c1988c1912b20f8422a82810c7a213c108839710a20a6c50784bf017601043bd89290739130e420805710a621040b68613089a0a0415b80f517ea29ea22ec16d10820a04163845c897f18046318139103d0f8623883e0874f0a0425f884f0c7a07344b783a713a512fe49489d301762dc442844b5908211340b6841b0502210410880050876015c4298bbf13262fd402c845d096a08b40d58732896b0e5c14a8c4301ea124c1ca812088bb25bc3e3445590821136163881e87c30a040b6884108b6118423a884f000a211c1f0863d026e059a214c46108ea1f8442786e9108d10564a280e30e650f66549880a877f200457d8a73174d0e9e06c8732869f134c2078b28868b134c4f842d180d2019c13c853c8577115422884b10a050ab617d83e68187104414080c2851b0c7c4b1898f14c104762c7811c84df13cc2688526844317d44284199902a0e342b181718712158208fc48d0332047a0b3c2af04ba022c60c821882c30a041d3413781f20214140810b02ce04dc0b58170826f059c085813702fe059c07c82810216262c0b0812482d70acc15b83d90ad1059e4358a5882c3123c077411f937e073a08ec05f09221c42065c7c900620ca205cc2d10baa0b5a002c00501fa18644ca811d091202e401e82031262047c1af40b9800a032c0b3828d126207fc06680b88197059c00280fd0c3205ac22c818d023a120c0da899502c21ddc1e580cb0a061d1c4ac80d7159d032e002811d091203f406580cf043f0a040c140cb836a131c06585f7000a015c07e861902d611641408183003617fc42f416b800a17c420a861901fa26542f48bf50d110476002861901fa2654110811d14322cb41b0411d844200140b5821f0c3203f4282811d132a310c1af425b83ba04e2110c00502d60364282416b82ce))) (q (q (ReplayFast.packedGroup 6 0x182c1c0872b0e422c8422f410d92b2198a05ac1e3002d020e4ac82b480a3098c3434037806e301436e402385f61c6402885890046295414c81eb0bde0a1c1af859080a319dc17d81530c56096438c810d12ae0c8c10789b880470bec011829703d619dc0a9869902ba18ac12c87190d5e26443448957064602d40dd89b9041e17cc26e80831421008e33b82fb02a618ac12c88ab0d3205742f2829302e601445ad802312ae097c11589330cc505ce14982870bca19dc17d81730d321c6431583cb01ca0d7c44e842f128e18545cf820f16dd05de07981a082e7054c4cc832304d20d220b6c4b703861a5a0b3c21112f6251433786350e8d054e1a58351064a263a079c2c501e61f72049c9a1003501e634086ba806b1cac20386b3094a1c6a00cc38108d614bc2ff85f50b0200d40f3809702a62aec3aa897d00321b5c3bd861d067e090a01ac38108d614bc2ff85f50b0201e40a985470e961d543a9897d05820b1c16487210dae1c0c3bd8035117218740e3833f047901e61c0846b0a5e17fc2c081e303c2024c03c87310d960b041648034812714bc2fa85810de101e60f081e3070211ac29785ff0bea160445c8555049e01e404987010e0625f43c1839b0c3a19b416085a50eda059a03cc8b90b0214bc0f081e305820e042ff8555049e00ec2358167063a1b4c1ac835700f205dc38d41538a5e17fc2fa85810a8e25f41a0877b136904be2ff85810d8e01c41c782c7004d02ae41987df134e20c2013c03d05820b2401380ab017206d4243883281731fcc23f87f4804f20843f1886510c6103424180dd06e225d401340ab807a02ac0da87f30fea186449184f1185502ae41987df164620c204bc5f50b0223e2038c5ff0bea160423c86710c3a1de43bd87830e4225f43a282db06aa0da40c9819b058e01c413282670582025c05580b9078a0aec1c88244817314bc2c085ff00760f6c36883df0e7a156c4f381e103ee22e42ab859f06e902ae29785810bfe11e42fa861d0ef21c8401d83db0da21e0c3a2877b12fa14541c8815302cd025e0c9819b0bfe160423c85f50ce218743c18745012e130457340978bfe160423c85f50ce218740c9809705920b0403882ef03360b1c16d836b0f061d143bd897d0ef21c84371852f071e00f4055855507020e4428a817313ce077411b80b9025d054e0f089e6815717fc2c084790bea19c430e8193012e01c413282ef03360b1c16d836906d60d543c187450ef625f43bc86e3071e00f40558381072214542748173124a0b2416085950b2e279c16b81dd025f0c24486800502a620c2055c5f50ce217fc2c084790c3a1dec16d835506d201c4132878503260b04177819b058e0db44be86c90ef21c8445689e703c202ac097803882a700144d388328157078411d81f70072054c36780ab015a05b425c4097867a01c60c982ef0ce2066c2ff858108f217d430e87850de60b1c16d852f0ef21c8401d87830e8a0d0c1268071115a22e42ab83910726072428a809702f2193413d40718b0217fc29784790bea19c430e87790e42064c177819b0f0a1bcc1a1824d05820b1c16d836d06d20d5401d87830e8a1b5c18381dd03c207dc36886d500e20f6c0338097074e08fc1c984b70b2e1552038c301059201c4181831f051a0c2641087e3179e2152183c5810bfe11e42fa8671144d0aee1ce851683270b1c16d819306d60d9416082c905760b543f987dd09b627420e4c4790ce217fc2c085f50c3a1e0c3a283a7078a14bc3bc872100760c3436883070ed6193432583090a26145425083910d6622b40e48166860f17fc2c084790bea19c430e87830e8a1de4390852f09ca0c1c2898515094612841c886b3039222b2186c767061a16921d3cbdb07de0e7624f8514860f05e418385150722059a13dc3df138d064e2ff858108f217d4338861d0ef21c8445c852f07021554127872b09c20b6c1b4836b06aa00ec3c187450ef625f43c68193161a17fc2c084790bea19c430e877b12fa1de4395878d0f061d14297872100760b6c1aa836b06d20e042aa84e11172093c0c989e703c20db41ce86f90d16133c2048bdb02da09ec18e439d849e1b3c16081f6832712e427f84b70eca1ce40c985a5099e27e45c6431f8bfe11e4338861d0ef21c8439582c1063b17fc1c08555049e00ec0b380390da6102403c844102ee281216dc52f0b0217fc23c85f50ce2115430e42d5800a1d4215dc165104109462108405080618ca126c25104990a36483887c806b059c01a86a70da50916297803b115a155412785370b4a1dac3b284e509710836309861110c906c617686251706053c45e41a3834606c20e9c5f508662d2442441718a72081c2b485b102e105ae17f820d03a609140b5888a848b083426d8245129203841464245848a19fa146c5e90c5a0de421b42458d020834070824513a6215a122c4db01c2292c449800b14a1074e0e9820c84431a04052420d9122083441882fd05860b2c43186c30fe5083644882fd113d074e26d838f01c20bfc5168a1b0f8a1e2a0d4c34f114505ae34080e10b41025604a88ae817f09e4187862505aa2b1435f4017802e20f4162816b10820bec00b883d0fc225bc05f82c3072d02fe0b5884105f60a7c14b80d9017d0646206847f086505b62ca8592826b037409a416b802e0b0441e40c38b6a) (ReplayFast.packedGroup 6 0x201c34083bd032e106c14089d3038a0bf4058818281471a0c3dd80a30fed06ae0cb832d00ae2074339804706122b2a0cbc259100e0b0412c880700ae20740cb81ab04bf0b1c3ff41ab9006096440382c90fba0a041968bf504be264c1ca8059150a23a40f481aa832f200c12c880705921f741408057103a184c2ff85f70ce20b1c16a87ff002e10ec4c9804100b2098c0ee81e9103219bc2bb852f00e2033407a83e3101a04840f7821b032d098e12c8807058e1ffc16487dd10060a0402b881d17ea0cb411681ab11d1096627c83070ffe0c34138868110320cec2ff85f715d21eec4fa83e704b2024c1a481dd097a19ac4b1801d04c62032186c30702ed0c262548810860f106c161880304220bf6340833b05f90c0e2bb85ff144d0bf6574881685e30d942d342e180360b2c41d41f385fa07cc453427585e20b844dd827511b10b861a581a513750b76352808108310b6e40182fd005106d60da8228859b01f43e480cb06f902b605686b08563004c1584001818a032406082cd00021b8216bc40501821092167c46908c50aee42b82c90fc50ac6008800905921dca149c0dd07e10a36200852f06d6054c54841c7838e225a13dc92912fa10942eb8a6284d3184450542678656115a096c2fb0259065e05081970fe2151a12fc281177d07ce3168bea83b308c41204095812a29a20d9c857000a20920c8c0dd0321069e1fa84910cfe227406e82a10a420fb40d385068133134427981a0804730ac42d894d0d0206cc3f284a910b6008c04c80470ff906ce25784ab05f6216c14188850d2a0b9418b81d880471fe400187e310b60bec4fa84d3095212ac25787f30bf2005c0d987e501321ff432f859d0b6607cc01187de83670a0c34a890105c904be26e89f4825b19f409740bf817e1f7a04cc85b0d020264167864300061a0417d87e3003e0b0c3ef827114ba0f641a440bf85f61c644a283f10dca2952013c0270fcd026617e86d881130fac158400384be04b43f387f90006026417d87e70d0202fc5a089850112057408840bf817e26843fe40bf8fbe007c2b880bf0cd62cc4631409983ba1eea001c7f9025a1f9c340825f0fe617dc00f8571017e01e4138897f0fca1f7426381b3000626841a4818f0ffa0c044b1866b0c4a098c04c8b650fda126c00684df09ce007401e87f503ba29d422841b3825a06ca131c6810efe13ba12fc12d0fce09163408b55011104b619d8ad7004e1ff44d68281003e19c405f824512b20ccc339898304be04b40ee87ed0ff2163c02e89c10f5a0fe447a81ef0aee14bc0cb425f866619cc09c812d0fd9091619d8ad7004e1ff4339828108ae0adc315801f0cc6062c60889e90a020a6c04081f8825f233c45d40b989e2149200fc67f005e1ff400f87e7025e022642d89f4805f04bc61584f304be02243f3867f0a4209bc31580470ff2091416087e30c2602e433187ed12b2122c242809900820ed4140837d187a00bc14d425f985613cc315867f07f616d432f86650c26255c124c7e305821f9a122c12f048a184c3f18c2b0b7a0b0427980890fcd091633f862b0b6630ac279865e832f1d2c4be87210ef6156430e837f13dd04be2688c2a825b1fe405cc12f017204b412287e6825f04b43f3862b0bea065c05c857d0c2602fc00b8c2b09e61344331865f12b21674025845b0c3a04bc3bc838104bd065e1c780b9007a18ac09687e70ce21fe40cb836b0fe60f0c5ac845c832f184c09687e70ce21fe4315838f017200f400b8c2b003213cc26888830fea198c48a8b0b08262794557412d8c260c846158aa30d3102e61c6838f0c561fec05c83890fb62b5a070c4b1109102e61c680b8817f17f42ff86010ffa1fd41c6867301731f5461540758ac618c2013c33b15ae009c07782c112f61f8c1f889d2804f009c00f864305fe1f7409687f8803f216c3fc80ef113a009c33685fd067617d400f867f147e0b9c1e0840f122a1f943128305058e1f7c2b780750fda0d3c2c0847f0c3a0e243bc86e30f1a02fc32887e30b3a080c29d407581de227419d83c1081e007c24589b314e226ba00fc0270bfa17d433685770c3a1dec4be87850de61de43c687210e561b8c29780ef113a106c19d87e90cfe28fc17389e70a82005c1e0801f03c20d940f1840f13ee0d14070848b017228d43ee87ed0fca2a6c18280bf032e0c72013c0ef16aa2b4c22d80ef004e242c23c840d0fda26cc14281e905821f8c30c81fb17a604e2013cad305ba116c0778643067619fc537807505821f8c01389cd07ea1dfc0a48521037a13d4466402795a6084416e80ef08361fb4235802680eb116c15080750f6d04b63fe866d01de17f419d85f515ae0b043f182f7050204b430e85750aee16042b4820308ae1ed43f68bd3111a0fc45aa853b13520e8a096c33b05ee1f941828625002e2b5c0cd82e70cda03bc2fe879b0fd21de43c287830dc61e3437987450ca619441a1819709be1674124826304ce18ec2e183c107d21dd428b812d09920b5c118853684cf163c2b780710fd9099614b8b2b0531097e390824f8bfe28ca122c071002d08ee27b82e0846f193c30e41f78cae1f720e4c013001200441af41c785921fe20e1c53906c506d64db820e83430fd433a8520832709e418789e282f322745a7861109ee19d449183a10a4105ce30c844e82a7)) (q (ReplayFast.packedGroup 6 0x1e439a85f700ae006c309808300fe021c419863d01fa075c32c812914a60e5433884c708e2029c059845307fe1094494877b09661872059c44b0be5029e43c8a1909be0ffc5a14087810e20da04dc4610bee1c7c494872b0ef629ac30e80e70ce20862043c0070876010419d8ad700aa03744188367050204dc02780d90e6a015c00d808301760054032882b07f202ca041c6130116081404140658a5e15dc230801b0c2617dc2ff80a702ea2dc430f861d0e3e19a40a9405586762b5c1b38007009e00541408505025620cc41b80550036184c032882b013620c414d8397010e006403885e906ca0e5421c83310a321474331409b86762b5c1b382810a0a20cc032882b000e20dc1b58019002d01961b3833b15ae20bc1b38a8906ce015400d861305020cec56b8007009e20dc282804110660054095813703ba01941ca8331154226fc44a40658aee17d42ff833b0ce2119c0e0861d01421dec1d9897d05e10156003836705020cec56b804f106e14144198015025617fc09b82c90c8603bc294829b072e28a40e0889d08720d9400c81a71055013e14080cd07ed005600385ff06ce0cec56b813705020b2400a80551056013c01e843b0a0a21e405580d70bee015c03c801b024e131c42f404f9066001c19d8ad706ce04dc00a80551056013c0f780650176037441883c9106d0196544836680ab015460c82050e69013e0e680250e69005600385ff06ce0a0419d8ad70c7a20cc00a85e30c26006c33680571062037421a843305360d9441b81dd0bea15dc2d3897d0ef6087444e401586ce0a0419d8ad70c7a001c15a8065000e20dc2bb85f506762b5c1b382810572045c08982b50c7a20cc2ff82c9105615ac1c0846b01e2006c041804f013a026c08f861d0cd2170c32e86710029047e4158381106e1de40ba872b106216145e140f188d619b407789b518621de4395858480cb20dc2bb85f5060220cc2ff836706762b5c09b82c900b630644ac83270036208c33680ef034e00c62338532800f0d9c19d8ad7026e0a042b48065000e00c460c82090f3e0ad40e1873504c216ac1d785608063001c1b3856906762b5c62181c30e6a1efc10380fd0062037441880570332006a018c36706762b5c621812b000e1cd43df80fd106618042b48207038600c40cc8137067614a441781c080630d9c140833b15ae310c0958569000e1cd410382b503860194164839501e2098400d85ab0ac203bc1d281ce800f01941b3833b15ae04dc14082c9000e036402a8505025620cc3008031003614a4077829b13a614240af81c1023d00c61b3828106762b5c06c806500aa04ac3d880a102c200c412341618ac60eea032c3670ad20cec56b813705020b24415806503b6310c0f380d902c214144198389106e18042fa858104a61ec40db867102ee1dec4be825911f60abc30d4259906e20ac29685ed05360774043854706d620c2129c2810a0a0e242b4801b0a5203bc045829b0412021c15a85ed04c215820f3c5690502070c39a87bf040e03f415a8833071218042b088fb04c220d20edc36702562a1409480dd01b2070c39a80fd1062081c1c4805711f6006a032c36705020cec56b81db00ca009412341db86ce15a419d8ad70502013c0ed81610a0a03d41c481c30e6a081c3b485b30ac1076e0668113038b1efc39a40f186762b5c1b382810f6206dc03f8613026e016c261812b150a03640e18735040e0662028c82b002e2b344418079025e014407882ef0036183c412412f89a22b4441280570d42006a028c147105611c4078801b129e183c30d8047104a0c0426f8671033625043a483670de60cc4028834281e3106c4158057104a2b4417d80f1025e12a425581111042002c4198573070e2a043838489038a041414386a501620a720e2c38704da16dc318853b0a72082a088c2fb02222612078c63715a1036e296852f0a9502e626880b8814712242b980da8037005c1cc889b0d02006c41d88fd03c603c44a780a3119211d41b5839911360bec2c18641097a15143a9890f084602ec5a082c310d903c61cc889b05f623ac17087fd12de28bc06e8285053e26fc597878a81470e6444d82fb038a028c07888ea8147028c436801b058620ea051c41b063601e447e83991136006c41d85830bea0a0417d87bb1682028c01686a50176131c23881ed01ca073431e88f30c0214fc494877b0c3a19a41de40f1891e03c20e2c2e10ff9059e2bb838c8283163c36f4079828201e440981670ffe0b2c16187dd087e200a0b3c0791026050419d8ae902cd05de2c083d68283201c00b8819028205dc03881c5101905de0bb8806838b01e440982c9058e0b043ee87ff1006065e247818682f30f0c23f8179007901362a1854103ce078402641778582200c03c881305920b1c1f94141900e050412f414b81ba0b241f8414180f2204c0b382f7100e01e4409856f0582200c2b4828108ae080c0c184270312223444784d70a761f4c22483ac81e710342c640db8ada017c153814b12d901e603c880305820b0c079880680f305dc03c87ff058e0b2c40387dd062a050203cc1770512065c03c826701b6201a0bbc19702ee2ba416480570fba20742c482c705821ffc401820305020f8c5fa86490e8e07a4362825303b506ae31387a082ef06ac40381c510060b0c0bb41c58356) (ReplayFast.packedGroup 6 0x15143aa87530dae1c0c487839f0092085411e8243045e08c403582510c6605442028bec818714ac293845b0922121c26f84b11116224c424836b0e961d4c395890f0caa117c4bb80e70d5202ec09081c3004a2a22059c019003617f433f802f09a218b40598017122a19042db85c10b7e14ac293845b09be13d42788983010603c400f848d0922026407780a5174217d40f188931116030c1b582c303de09542a288570eae0cdc3a582810ad21cac54382b681e3042c33f802f09a202cc2e0852709ea260c56b40b38cfe00bc268862d0c82027c4ad8019003619fc01784d10c5a220c059801f037a05ec0be818109761dd42f885e3014a015c16282b710ad02ce017862d0cfe13442df85c10b6e005c4ad80190036042c1ca826b04aa020c059852109be12c427880f101ba1af2078c5fd013203bc05285f50b06078c4498461018613b41bf8b530e5a25f442489088187224c2008389111614ec1b582128167042c246811901de0acc4504085810a06f2055c27d045e07c42ee402f8032006c01783c08133225c02b88e680df0dac1b78373051d011e2988542805f00bc00f82cb058a2b3415689d4805f06e433f82fb130a0d444ea827105862b3200cc67f0c5600644fa8019008e00bc268812d00970b2c56640478c7e00640dc891080330064315867f00de026407e88a309e6281c0d085210a4a012c448888b07d2011c3af4099803218ac33f806f058e0b0404c80ab09e613441a782390a421494025875f014a0fa402340ab8026002400888e881330264009800900220ac4566835f023901be00c862b0cfe01bc0598a070342134438580130012004423080ab0c221d82059c4f709e6004c004801117aa0d8423088cd0f1101be03784f709e62f54235859a80df0064315867f140e2bf400f823908d611d4385823b11c5011e086804705e9006603784f709e6005c4518013001200445ea82b106c60d7c248848d0b361e2400c88ff058e2b32037c45b0c5619fc03783e907f60fd408680b3091a08e43af80a50186011e33f862b008e196c0788381022e21a41608896822f14bc2bc84fa80330064453410d8c260432089c2b1114502ce0178117058a215a037c62b0cfe02cc33186650bc6184c2d6811300de022c08f851b072a05ec25d82b0823f19fc137811e80df18ac059867f0cc619940898613024a149c13784d90012275415882c3159a09cc0378666824b18ac059867f0cc6199408985ad072a045e164802e822716b4309867f01fa215c2938395058a00ba059c62b0cfe011c089807f016603f429381b70346049c44888a3024a045a093c02f024e0cac097c2c50575049e20d862b0cfe011c07e807d1242228c0938485082600f443d8aae824f01fc0208497059a2b5a059c11300fe18ac33f804708b6049c164801f0922121c0db82390a4e09bc25e84d9016617dc2be812f1242184c14688a6825f0044009862b05060bdc1198a22824f044c33f8127091a06dc3858526824f044c315867f008e0ac408b80a5024b28fc16f8774822f18ac49080a502f2103c22e41138c5619fc08980a5147e2274246852702fe06f40ac816b0eea0ac2089c9590226045c268811f8582275208bc62b0cfe011c08982c9003e124411c89590a4e0bd432d80f1002e006408ac2c110d1044e4ac862b0cfe011c22d8857112e03f429382f50c22224c162801f0922222c4f682a9057d03f626888a280330dac00c40f18cfe18ac13480fd0cca03c4449895703760fec059852681fb13cc33f862b04d22f52078c67f0c56197c160820c816713445ea40ab86c20d7c22d846110ee1d82053c58b0bca17bc100856f09ad020e0038082810f0bfc03c408385f62092027c125075a048200ac0bb01ae14fc2638078800f0cec56b8367000e20bc03c400793ba001c22d836706762b5c1648015009e10ec2438489015619c4263882b010620dc1b58087014e17342e78b3a814f131c338801d03ba2a22043c45b0176036450b869f010d013e41b83670502013c418833b15ae037414d81dd000e1234338848f105620cc300858110c2029c411801b060a00c2053c6130b02123433880dd050218ac00b8071085a19cc30a840f03a5013e419800706762b5c02b801b009e19a43388491105618ac00b883706d600640978acc809f20cc300800708b60cec56b804f092220ac041861d0ef624a44be88370f46209c0364087819a04540e240839056016e2c08836809f106c41980070926013c4c48367009e131c300800708b618743bd892912fa14fc05d88370502133414d404f898e066c02b801b0802180400a800708b60d9c140833b15ae1ec402d804f0a2e0fa4041861d0ef624a421083650ac60ed2041c2810f62016c2ba8769076a269414083f70aea1da44df8a8880ab1c8c3be842111521872027c05b098e100430087410e8624a43be84210c3a0d942ba8bb6802b001c22d833b15ae0dfc00a883300820e243008491091e19c40cd883100ae1004263894f009e137c397843c809f0d9c4188057003619c42b4837f000e0a0402a82b90aca013a02ac8310c02116c0738a6b0e5620dc3bc861d02ce013e339865e802b001c1b3828106762b5c24186190c7a12242228831007a015c1c58b370035001e1b3833b15ae04dc14080070bfe013c00a80550176037406b80d91062)))) (q (q (ReplayFast.packedGroup 6 0x2d62fe866b025a1de43c686e306a600cc0e183850f02223c31b86a912f2002c3b088c704ee2d9c176830f083e1afc0c9824b0b7608c449383c7014f132403583690d5901b62fe866b07ae1e0c3a287790f1a11e409b8c0517b216ba02bc27103890076000866b0bfa015c34080a5003a053c0de862d05f627d4018805b106e09c40e7405b942e25a409640578d02029400e814f037a095c05d8057014e016a02bc62d0d0206fc05d800108de131c2fe866b0c3a1dec494897d15ea029c3d1806d106d00760a781bd0d02000405281d1098e1a04052821100ae00042fe866b016a00720e8c62d0d0206fe01889f480af015c029414f837a18b400088c5117e17f43358471037e07444158ba118c61dec340801713ea12f40a741d1837a18b4340827105f627d40e7ca5d014e0d24501817f0282003408e8190837f000433585fd117e06f412b80bb037e029c41541c583460d42053c2710d020bec5a0886114ba25c41a480a7038305fc0c841bf800211c43de88c50c5a12743408ba118c61dec494897d002e27d40f184bd0062107416b80cb0a86049c1ad41bd8d02000405288a70b360dac2c085fd0cd611e4096877b125225f45bf85450176077452a41bb8ac61b7a0dcc4890081057e0af817c8317293c4494185831606120dbc4df0305037e01681ed0ec602c410f40d181be03443b141af8b3a006a0a3c147037d06b60a381c082c7051c26e40e5828e03920a1c147028504fe0a3813e80f3058c03c40df81be01e20aec15d00f1069e0d78078834706b403c41a185f201e2068c0d100f1035e06b80788333190c19b41918c860ce20c2c6430a0500fe321803e8037197c00d41838cc6006a0bec661003505ee197801a82f30c9400d41778646006a0bac331003505ae199801a82d313f400d41678642006a0b0c38d0035057e195801a82b719cc00d41598cee006a0aac5890035054e308801a82a3184c00d40558bee01520a7c5f904f5052617682d082830bcc0ad413b8bf22cea09bc5fd046d00d63058034803b17e400e40cb8bf20c6200cc601003101f603e80ca81df131c077412f8c4e1ad2096c5f502ed049e2fc83d2824b11cc1a3412384e6050208fc8d7022104762b784ca81c7038c57541198bd2052208bc28108ad001e1638006822303ac448410d8422242451c8ad6820f05540ab8069117903c61408a9908da0ada077c0c5032a055a048c09117ad03ae407801b0ce6029206dc6710001030e2f58a40817319ac00040b787b6156c347823104fe2b02059c16900f102ae136806f069102164cc83510b6e14ec0ea8867052d01be2c5825d0a75015e34081f30221014e1618868809303d439d403189aa01e2017cb0d0c65008617d85ef038625c40168296803319ac0184001800200bc316867f09a227d2007c5d904fe09f4010868e800319fc01784d10c5a220c48a8001003213c420984bb003e0a0430c81d10092003c0bd8103030a02e415e8485007a0e2a007c2810216245409f800f020201ec0c18ad68093186422c8b0b020604fa00fc10b025d0066000810b007204bc140802f0c5a1344000810b0092137c00f867f054601bc00c801b014a015c449888300f2031404c80b3030615dc297872700a5012600f867f005e134400c801b014a015c449862d0002220c03c80c50132042c05982c510ae0a0402482a315ae01bc0c1867900a7222c1fa805280df041c05b84170975014e140858f03061f3c3bf808480930064017867f09a2006c000801f0132029402b803909ea245405980490aea15dc2c088dd111622341fa85c280930064017862d0cfe006c000801f0132029402b8893096200e414084f5110601e40628477016617f4024872d16a619541bf80e701b6060c393888b07ea163c3bf85c306ee29e2024c92912fa2dc4424825b111500e60858ad6803f0004085867f005e13443168641110601e448a801701660064207813b003e0fd4150848b0a421af427a8295037a01fc1948ad6803f007c1648896803f0b2400d85f50712042c3db840f05ce17f4316888701da224c4458581058a215c140804910921d2c4be86e30e561c843bd861d05962b5c00f80db0eae0e0412780210b4619143238a05029e102401c40498502077457b8a8901c608d41e5401f840615a44a54001805e134400c801f0002103c2468191034e2ca2000c01f005e18b433f84d1110601e448a80170166006400d809901de029444387b300920844055889300de07740f0822d1186222c2c080010ade08ac112805301d50006230852f13da0afc39382a9000102ae2788413090e0aac25d852502f604fa037c0490cfe00bc268862d0c8203b4173888300f2005c059849d112602ac445811d008201ba055c7b3110e1604060406f8ade0fd408e805f0b86159411440498032006c33f802f09a218b432080830b06005c57b80ed0c4a1ecc44385f505ce220c03c85fd093a24245c882810092030c29480f11126100406084611116124429084df096221243a587550ea61d3c39586d7121e19541e980e7123215a429780ab0d6609fc086812300dd0436230840112ee1084064815103b218ca060c4010bea0dac23a85450eaa1d4c36b890f12ee0f4c21080c90182054412080fd845e08c431940f18502186437f40498b061ecc44385f507d20fd4445836b08ea) (q (ReplayFast.packedGroup 6 0x12c08880dd145e043414d863b009e014645180811255013e0a8894f02c205f400d817102d626fc4fb8500809700443f380cd10822bdc48485830096279c56c8151129e058400d80e11145012e56c800100222bdc5c88583129e1d2c3a9872b121e013c02580ed03be00044a78ad900960bdc076828102a22e4431f88a3093a014405a841302d2030a028c0110a5e000423885f5098e0b5c20d88870f66253c4498401002a14fc093829b019218cc16e81af025d012e140864113a60a5c4518015010212ac0258892809f2b6420d828102a2221c3d9894f02c20364028804f02fa006c320886f02d6137c17388a3011612740fc81690a72070c4498c65048e009457780c101ce222c090809f0375036e22d8467031503660a8894f02c2006c2548162819b253c56c88d4818704fc25d40b982c215bc2e140b582d62a9a055c151015502c60718a8902a228dc0698762815707fc06c40a18c02180c0d9409b82d6022a032c28100ca2ef45ee4099810e1902027c4eb009d014e0bd808a809307d40e5402d8c5e050448a401180020044024889705f600b4434805301320b0c41b8bab12e20a1c39d409980a60a1407240538092225c06b8baf0ff21c641658836805b012444b868105f62d043dd8985175e05740d381cd0c82258c0614011802224a43bd8053005a02e40248897001217fc04c868105f609c452e8971052e0d24496817f019a034c0a3857104ae01fc050861d0aea00fc2e140538132012444b868105f602140298869106e25c414b892d019a0b143fc40538092225c34082fb010a014a049c179004223844f94011802200b641b80530092225c04c868105f60ef40168b45114d004604c8049112e1a0400482fb04e229744b88297069205fc05d892d019a034c05887f9028e239c03f80a1098e14fc47782c510d2186404982b9007e004204cc049112e0bec1408287050a21a439d82c3058a20dc3dc87f8808b0114087408582ce05440784055850200b2024c115067602d404c81c7050205440038bf50092000405580db016a03ac19d81c704ae0a045fa809902ea05ac04580550e86016400284610c0210ec0a8894109be109c02082cd118a124c04283811886026c49680150535015602c800508021184300843b0efa18742ba80ff0e7603d4542821f072a028402087af098e0152024c2b70e1a0122079c15b122902164a787af010902d654b833b0582001c0e3886901ba038c08c819717c102160ad8084815702d419d80ab01cb021c14c40d982ea0ad205ac281016a014c41b40b5850a0a1c39d833b015607ac043829e8157035c0e340378ef21e343c1874502de00da053c66b08ce2c4a042c161003501de1f580a680eb05840be4073901e0cec00382c900ea009c06e89a900e6123c03b4073901e001c03a82f7067601cc003880f06760b2401380dd13520b8c21b8433091a0214071837a810b0b04336852310aa21944348c4d0eb501de31f843280eb25ec4a2814b17561c52039c4d3078101860f482ea80a305440ba817c809f05440af404b85022992010c17902ee022a00fc01f0491004e2b782030449004610d82170b85002617d8681003a05840aa894f00360024254864080131a0400e816102aa253c0be817702ce00240e480110026070c1e685610ade082a00ec2fb00c2012c31686810c8212ac0278351069205fc0a0801d0b16157c3548190803b1a04039801d00c2013c04280a506a20d240bf804b0c5a190401884bd070e0dfc12b8563071e00042e181bb07520eac03a814712c609744b780510042042426b80bb00ed02161a8834902fe158c04285c30756047403a40858b161594526808a809f012c340862d0c8200c400e80730ac609c413685b7009e00b42f785e505020a1410584d6805b0a5c4b886a5005a0392027c8e104da09c402586810c5a190425584bd003a01841c3837f00e6095c2b1838f00020ef44cc834b0312013c05d80a501b225bc02883cb03860a142f980778bf601dc161886480ef139c2338b3e80c301cc00e86810ac6000403085730ad202ac03a84ed092a26641a88271010901d61fc85c100e90186025862d00e600742b186810c8212ac25480b500c201dc07981050e0e040c15788e1069104160008681077a125427683f912c603c2079c01d0d02158c055820a80ef14e454e4061816a01cc00e820100c20b34045406184e21a040308076816b012c316801d0d0201cc2b1853b0b6a13b425685390c8212a400080b5077a125458583cb187a1eea05ac04b0c5a007434085630a76190425784ad0bde14e42c5823305ca16dc0a74075932e022a030c17f06a1012e009801100120074340856306c2070c1af835d00c215cc03a8a950b16012c10587c904e2028c045810508b206340c0834c80971a041de854b009630aa030c073003a158c000868117aa002c4ea83bd0a9612541d883b707f20182039c01d00021a045a280b5026e00440048013070a070c0398bd500161aa44bc407381e6061403941378d02007431b80b5968a000433585630c820de445385e70bd2177c30f8431039217d41e6845b090216745ea8415001604dc4ea85830a962b3200ec681003a0bec5a28681003a0bec00b8001114e166c0e480110012004c0e180b5122a1e1c14982cb159a15bc138854b0156053e52e81c10691) (ReplayFast.packedGroup 6 0x18743bc877b0f061b8c588897d00362c243a288b106ca0dcc04d80fd07d2064c05381b2806b0a44096403180be028c24480c3070e04745ba807d035900a617380030836203c3d98887098e11c433585fd002217d405d8c65052a016c445858f00be03fc113885703fa002c18785771126187406187790f0a063c37186c90292055a006c0290006007400880030cd600340148073006207743dd82c505b500c623d80d88053000c0398087001a0b14014828102160a64068897b15ad0036018800d0d02216c0fb89f4801b00c40d0868100ae0032018c00300e6009c04380d713a6284c48d402d94ba0d24016817f032201fc0a340218c0a01dc010800f85da000c312878d0dc600441ee84ff001e1acc125840b015a156c09986da8057000c00884c71622079416b8632804b165c0d840218b3e04ba00dc4c500950056449846701b1001e0038709145d000e0018016801b06840d180d705322a3414f828503da00940158121016601e42578144800f20c406a88628007001c0048002800f001c00180010022056417d8085001a0b2c16187e2801b056417d8085001a005400d82c51041006e0ac894f0aee17d417d808513ea1c641388349004205dc1078a4d058a25e442e8035014900562ff815905f602144a789f5097a1f7c3f4879b00461f8c5aa8c2b0e3217940a98571014a12bc14b87f50f1e077420080490fc900360ac894f05f627d40188acd04e229741a481a70041001e001815905f6024c1a481a50695001613c82ed08f217fc2bb80a90eb21c0400a40038002000c0028007001a05840aa894f02b6013c00d818d130602e41fe809d114601fc21384a901e60cd2006c00300220264002888b001a00042c08479000e17d43f38035022200f40ca8041093206a2020c15b129e020417b87e702a601043aa86a3003e0a0405a8983008a2a244a88101161625840b48142808b0a0405d8b2b132207ec4ca822301ce0112020c40d02a6056c4a7808105ee14bc2c085f513ce15040ee8365058a215c14080b515122644069899515da04fc5a78447114500d629789cb17cd00360038001000600144a7815b006a013c0aa8161003606344c180b907fa228c02c84a9001a03cc4904035800e000400180051116004400b815b0082044404080511126084406e89a901da0b9c05084790b0217d444387b300a61d2c4be87210ef622e41eb81ef006a215c0a88a8907c6254201ac72111721cac371852f0702022413c803505520a9422084430ba6102428582d315720db407e40538a5e17d4063854080a32bb41714041800e084400180a1000a222c04c80170002004420d8a130082215c0d9843b09260192020c0ed05ce221c00887b301521c043ac84790b0209e400ac36b098e14bc5e4813b0e961d543a9874f0ba6100c20286e30dae243c50b80c9008203f416c82d3002a0534098824d03c208fc04880b6808301ac1f583d4802b09040a682d8800b001c002805d00060014003894f0082044402981510502005402880b080a7001400f4041800e056c0018099000a1f9c000847b129e06542c7841b098e031400f8151050202ac00a8893092a010429f84ed11a21c8c1f4808b0e8614440b581b6802b001c1408151129e163c00180b5130604e4030895100f60ee2002c0070b1e000c02f800502aa058404f811d0f9a31940aa894f02b6067402780cd06690016001800700be253c060801502a201c40024015813200040038003018204440298a1301da0b9c10880a10022221c3d9801710ae033c06d8893080209e426385770a5e017c2c785f502760dbc02481dd03c2230c113826b041e0a1414d80bb002a1c7c39481ab00e90126297857702760dcc1b782790bea279c3a5875303561acc487862905ae012206dc15b129e017c2c781530186036c0bf81810305036e4c181ad00fe06d2067c003000e044404c800100a600440c780c31126100426385770a5e017c2c7813b06ca026c06781dd0b82230a067c18f13ce03643a587530a1a1cac4878aef002a2a0a061c05f091204ac0948c6501f6259a060c0dd091e1192038c281018210ec5fa80ab00821a2416680f512322a12024c0490c65014e02f845b08e2119c088889301ba25542068b7501b603dc46d896706b9000e00180530002004400b8071000d027e0aa8281084e115c055816b027901c64a7815b00e205542b78161009e1f3400d819d031a260c05c83fd00b2030c490407180e2033c29140538002004404c8053000d017600f828101560172029c6710336014c001c2c90006007a029c15b0b1e017c029811101ba04d424783ed16ea260c50a81ac80a7131c238805f02b6253c2c780531306027c0aa8161009e063400d409f88e217d42bb85ff0c3a1dec3c189c50e8a0d9428b83e90135014e02f815b129e163c11488c303ba03640aa81610406014c027811d013d03662fa830280a713ac0b0804f023a048c02940cd831205fc090409b877606e41da40998136253c0ad80990062044a04dc0070136021c50940c3809e05ac3d440c183f60a2c5e989668137001c04380d713a60b040b2405d82a2109c08b805d0135012e1b789c4800f012c0038824813f30b400d404b8072012a040cb45114501d636481068097001c025404f82aa01d2001c1510005012e4a780010fce24245c881510502))) (q (q (ReplayFast.packedGroup 5 0x84417d8719017e1ee44a28293070a001c1ae829f001610d424188a48013000c0398211000a047c006866b0bfa0044443802714260b9c07680c1111604b43bc87810dc61e3403b8009003e215c0c38569084e046c10f401f8d7e09e40c9841f09c6092c42240098022000c2fe866b025a1e0403b877b12fa1de43c686e30f66221c2fa852f012e002442b86050365002613c830f0326009420f4005800a007c00680090046042c20d82c50596015441040238006007c00e8005000600442fa800d058a00240ca866b098e031416785fd00b6042c00f8471083615dc30e877b0f0624a43a289c3024a144c1ff84df0046217424d803d02e62302011c3e90006163c00dc2710d02254c1a48261007d002617d801e800b007c00184710cd60044002802305f600242f2863901b1001600f800d000a0bec23880030cd600443408009077a09d400d8a5503ba036200dc471002217d426380030bfa19ac2bb861d0ef624a416b852f0ef21c8401d801b12fa21c405d842b15920dcc014882110aa077c017402988e200442fa84c7000617f433585770c3a1dec49482d70a5e1de4390803b00361b8c01482c3104500a617680fd0325001600882fb0f72035413886810012025438c896f14ba0d24439803306a60f2c3b78999000a166c12e88ec803f00a40858ad70006106c407800d0052065433584c7002217d406282cf1126042c2fe88870f6600d4445802b00620a9c00f89d301be266a018c0030836203c0ca866b098e00442fa80c5059e224c08585fd110e1ecc01a84710a5e15dc30e87790ef61e0c390897d00361d14289801f0f82266c023895107062824498402b8006106c40780110bfa19ac00688870f6600d4445858f0052065426385f5018a0b3c449810b05ce0bdc076802b070e007c10f8117031201bc0cc402b832a004400185fd0cd6106c40788870f6600d426384710bea14bc2bb861d0ef21e143bd87830dc62c44364892900361d1407789c3024a144c03480670bb6010c348864d025d00a6001841b101e00442fe866b001a131c23885f5004e00a450988250b06318c3bd892912fa006c16b80cb161a00ac4e9890880571ecc44380bb18ca2b240b640298006106c40780110bfa19ac00688870f6600d444584c708e217d417380ed0c4a00a40418af70b06318c3bc877b0dc62c44494897d00360b5c0658b0d06160d6c07e8037051e00ac0c984e707fe077c42b869b112500a617380030836203c00885fd0cd6221c3d9803511160844014858f00be010401888930016215c2b484268083000c312841b101e00442fe866b110e1ecc01a888b098e11c42fa852f0aee) (ReplayFast.packedGroup 4 0x14bc3bc872100761dec4be87850d921e343c0827102160bec34087190016004c4e9899b014a182430680e301a62ce40ee83010e3a0d4c5638047003201dc007401384e20bec340802c8017163c13882fb0d02006c52e834907f205fc0a34009800e042c002800300e60034088800910ae0a04071811904ca0bdc076800b0ad2045c101842717a62bb44c1888d0332004c342807f16560e8c031400b8f66221c0ca847b000619ac2fe80110bea14bc2bb861d0ef21e143c187810f1a1b243a28ac716f6002c010888a8017000c2fe80110bea19ac23d85770c3a1e0c3a2877b12fa14bc3d98111032a0e3c005889309ce0f4402680bd04fe04cc0748409015d002e08c82810c321204005829b086a07741b2884a80170a0413280e301a60a543b181390e1a06244ca4009858a001e00280070012007c0058014803f09143f94015800a0bec34080a5168a0ef44ea400b8006002c16187df172220c44198a3101ba1034241828505d22952004c007000a000c039800d0cd617f400885f502221ecc0138af7104a03742c180090586215c14089d30ad2023c07688930c4a139c23380190c3a0c0418983110ef21dec15b82b50e5625f407380f904122c34303808b00da0232004c01101ba000c33582c310ae0a040478014800f0014001811f0012)) (q (ReplayFast.packedGroup 1 0x17d42bb861d0ef625f40cf400d95662b42005c0090072001a004c007000a00340018009003a11ec001866b032a17f400885f50aee18743c1874516f6) (ReplayFast.packedGroup 0 0xb8001000a000c003800900160884006801d002211ec001866b0bfa))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h60 h90 h118 h120 h122 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2225677 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3961 u86 86),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z950,(R u57 Z2067 57),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u71 Z327 71),(R Z4059 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 (R u90 Z1265 90) 121),Z2251,(R u126 (R u120 Z3305 120) 126)⟩,⟨Z535,Z1553,Z2430,Z3653⟩,⟨(R u71 Z740 71),Z1773,(R u60 Z2661 60),Z3862⟩⟩,⟨⟨⟨Z61,Z3982,Z61,Z61⟩,Z1012,Z2138,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z369 71),Z4083,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1341,(R u37 Z2281 37),Z3338⟩,⟨(R Z593 u92 92),Z1586,Z2482,Z3708⟩,⟨Z787,Z1845,Z2821,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4002 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1101 u54 54),Z2194,(R u126 (R Z3207 u122 122) 126)⟩,⟨⟨Z447,Z4106,Z447,Z447⟩,(R u60 (R u28 Z1401 28) 60),Z2333,Z3443⟩,⟨(R Z647 u69 69),(R u28 Z1624 28),(R Z2562 u54 54),Z3759⟩,⟨Z808,(R u37 Z1879 37),(R u120 (R u118 Z2901 118) 120),Z3918⟩⟩,⟨⟨⟨Z188,Z4040,Z188,Z188⟩,(R u71 Z1175 71),(R u60 Z2226 60),Z3259⟩,⟨⟨(R u90 Z485 90),Z4131,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1495,Z2383,Z3586⟩,⟨Z695,(R u101 (R u65 Z1703 65) 101),Z2633,Z3801⟩,⟨Z871,(R u101 (R u71 Z1988 71) 101),(R u121 Z2936 121),(R Z3941 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3966,(R u65 Z23 65),(R u65 Z23 65)⟩,Z961,(R u57 Z2080 57),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z332 71),Z4066,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1274 121),Z2258,Z3318⟩,⟨Z545,Z1560,Z2435,Z3663⟩,⟨(R u71 Z748 71),Z1813,(R u120 Z2679 120),Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3986,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1021 u92 92),Z2142,(R u57 Z3124 57)⟩,⟨⟨(R u1 Z389 1),Z4087,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u28 Z1349 28),(R u101 Z2304 101),Z3382⟩,⟨(R Z597 u92 92),Z1591,Z2486,Z3715⟩,⟨Z794,Z1849,(R u120 Z2837 120),(R Z3902 u86 86)⟩⟩,⟨⟨⟨Z157,(R Z4006 u86 86),Z157,Z157⟩,(R u7 Z1139 7),Z2205,Z3225⟩,⟨⟨Z458,Z4113,Z458,Z458⟩,(R u60 (R u28 Z1413 28) 60),Z2344,Z3458⟩,⟨Z653,(R Z1654 u92 92),(R Z2567 u54 54),Z3764⟩,⟨(R u1 Z825 1),(R u101 Z1895 101),(R u57 Z2917 57),Z3922⟩⟩,⟨⟨⟨Z264,(R Z4044 u114 114),Z264,Z264⟩,Z1213,Z2230,Z3264⟩,⟨⟨Z497,Z4135,Z497,Z497⟩,Z1502,Z2392,Z3613⟩,⟨Z704,Z1724,Z2641,Z3823⟩,⟨(R u90 Z892 90),Z2011,(R u121 Z2940 121),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3970,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,(R u121 Z2100 121),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z340 7),Z4070,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u90 Z1319 90),Z2267,Z3324⟩,⟨Z573,Z1568,Z2457,Z3674⟩,⟨Z762,Z1819,(R (R Z2697 u114 114) u124 124),Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1032,(R Z2164 u122 122),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z415 65),(R Z4092 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1385,(R u101 Z2313 101),Z3388⟩,⟨Z602,Z1597,(R u57 Z2493 57),Z3721⟩,⟨Z799,Z1865,(R Z2858 u117 117),Z3908⟩⟩,⟨⟨⟨Z179,(R (R Z4011 u86 86) u114 114),Z179,Z179⟩,(R u7 Z1149 7),Z2218,Z3233⟩,⟨⟨(R u90 Z472 90),Z4117,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1468,(R u126 Z2358 126),Z3501⟩,⟨Z670,(R Z1658 u92 92),Z2601,Z3780⟩,⟨(R u65 Z845 65),(R u37 Z1907 37),(R u57 Z2923 57),(R Z3927 u114 114)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4051,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u120 Z1226 120),(R u60 Z2235 60),(R u60 Z3283 60)⟩,⟨⟨Z515,Z4142,Z515,Z515⟩,(R u90 Z1527 90),Z2409,Z3618⟩,⟨(R u7 Z714 7),Z1730,Z2645,Z3833⟩,⟨Z921,(R Z2034 u56 56),(R u121 Z2944 121),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3974 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,Z999,Z2112,(R u121 Z3041 121)⟩,⟨⟨(R u71 Z365 71),Z4074,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R u90 Z1337 90) u92 92) u122 122),(R Z2274 u124 124),Z3328⟩,⟨Z579,Z1582,Z2465,Z3696⟩,⟨Z773,Z1839,(R u37 Z2719 37),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3994,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1079,(R Z2169 u122 122),(R u126 (R u118 Z3193 118) 126)⟩,⟨⟨Z436,Z4102,Z436,Z436⟩,(R Z1391 u92 92),(R u101 Z2322 101),Z3424⟩,⟨Z626,Z1605,(R u121 Z2529 121),Z3746⟩,⟨Z803,Z1869,(R u120 Z2892 120),Z3913⟩⟩,⟨⟨⟨Z184,Z4036,Z184,Z184⟩,(R u71 Z1165 71),Z2222,Z3253⟩,⟨⟨(R u90 Z480 90),(R Z4121 u114 114),(R u90 Z480 90),(R u90 Z480 90)⟩,Z1472,(R u126 Z2371 126),Z3572⟩,⟨Z681,(R u37 (R u1 Z1677 1) 37),Z2618,Z3786⟩,⟨(R u65 Z856 65),(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57),Z3937⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4055,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1248 57),(R u60 Z2240 60),(R u120 Z3298 120)⟩,⟨⟨Z525,Z4152,Z525,Z525⟩,(R u90 Z1538 90),Z2415,Z3633⟩,⟨(R u7 Z725 7),Z1753,Z2650,Z3858⟩,⟨Z940,(R u120 Z2056 120),(R u57 Z2954 57),(R Z3954 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3963,(R u65 Z19 65),(R u65 Z19 65)⟩,Z952,(R u57 Z2070 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u71 Z328 71),Z4060,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 (R u90 Z1268 90) 121),Z2253,(R u126 Z3306 126)⟩,⟨Z538,Z1556,Z2432,Z3656⟩,⟨(R u71 Z742 71),Z1787,(R u60 Z2662 60),Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3983,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1017 u92 92),Z2139,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z370 71),Z4084,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u28 Z1344 28),(R u37 Z2284 37),Z3339⟩,⟨Z594,Z1588,Z2483,Z3710⟩,⟨Z788,Z1846,Z2824,Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4003 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1102 u54 54),Z2195,Z3211⟩,⟨⟨Z451,Z4107,Z451,Z451⟩,(R u60 (R u28 Z1403 28) 60),Z2336,Z3445⟩,⟨(R Z649 u69 69),Z1630,(R Z2563 u54 54),Z3760⟩,⟨Z811,(R u37 Z1880 37),(R u120 Z2910 120),Z3919⟩⟩,⟨⟨⟨Z189,Z4041,Z189,Z189⟩,Z1182,Z2227,Z3260⟩,⟨⟨(R u90 Z486 90),Z4132,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1496,Z2385,Z3589⟩,⟨Z699,(R u101 (R u65 Z1704 65) 101),Z2636,Z3805⟩,⟨Z877,(R u101 (R u71 Z1997 71) 101),(R u121 Z2937 121),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,Z964,Z2086,(R u57 Z3013 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4067,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1276 121),Z2260,Z3319⟩,⟨Z546,Z1562,Z2443,Z3665⟩,⟨(R u71 Z749 71),Z1814,(R u120 Z2680 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3987,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1022 u92 92),Z2143,(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R u1 Z395 1),Z4088,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1367,(R u101 Z2307 101),Z3384⟩,⟨(R Z598 u92 92),Z1592,Z2487,Z3716⟩,⟨Z795,Z1851,(R u120 Z2839 120),Z3905⟩⟩,⟨⟨⟨Z160,(R Z4007 u86 86),Z160,Z160⟩,(R u7 Z1145 7),Z2207,Z3226⟩,⟨⟨Z467,Z4114,Z467,Z467⟩,(R u60 (R u28 Z1414 28) 60),Z2347,Z3477⟩,⟨Z656,(R Z1655 u92 92),Z2594,Z3775⟩,⟨Z833,(R u101 Z1898 101),(R u57 Z2919 57),Z3923⟩⟩,⟨⟨⟨Z267,Z4045,Z267,Z267⟩,(R u120 Z1215 120),(R u60 Z2231 60),(R u60 Z3270 60)⟩,⟨⟨Z509,Z4139,Z509,Z509⟩,Z1503,Z2394,Z3614⟩,⟨Z705,Z1726,Z2642,Z3824⟩,⟨(R u90 Z904 90),Z2022,(R u121 Z2941 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3971,(R u65 Z33 65),(R u65 Z33 65)⟩,Z973,(R u121 Z2102 121),(R u121 Z3038 121)⟩,⟨⟨(R u7 Z341 7),Z4071,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u90 Z1322 90),(R Z2270 u124 124),Z3325⟩,⟨Z574,Z1569,Z2458,Z3675⟩,⟨Z768,Z1822,(R u37 Z2712 37),Z3883⟩⟩,⟨⟨⟨Z88,Z3991,Z88,Z88⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),(R Z2166 u122 122),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z418 65),Z4093,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1388 u92 92),(R u101 Z2316 101),Z3390⟩,⟨Z605,Z1598,(R u57 Z2497 57),Z3722⟩,⟨Z800,Z1866,(R u120 (R u118 Z2886 118) 120),Z3909⟩⟩,⟨⟨⟨Z181,(R Z4016 u86 86),Z181,Z181⟩,(R u71 Z1158 71),Z2219,Z3234⟩,⟨⟨(R u90 Z476 90),Z4118,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1469,(R u126 Z2361 126),Z3505⟩,⟨Z673,Z1659,Z2606,Z3782⟩,⟨(R u65 Z847 65),(R u37 Z1910 37),(R u57 Z2924 57),(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4052,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u120 Z1227 120),Z2236,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z520,Z4146,Z520,Z520⟩,(R u126 Z1530 126),Z2411,Z3619⟩,⟨(R u7 Z720 7),Z1732,Z2646,Z3835⟩,⟨Z926,(R Z2035 u56 56),(R (R u121 Z2945 121) u122 122),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3975,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1000,Z2117,(R Z3050 u124 124)⟩,⟨⟨(R u71 Z366 71),Z4078,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z2275 u124 124),Z3331⟩,⟨Z581,Z1583,Z2474,Z3701⟩,⟨Z774,Z1842,(R Z2722 u54 54),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3998,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1088,Z2170,(R u126 (R u118 Z3199 118) 126)⟩,⟨⟨Z440,Z4103,Z440,Z440⟩,(R Z1392 u92 92),Z2325,Z3427⟩,⟨Z629,Z1606,(R (R Z2537 u114 114) u117 117),Z3756⟩,⟨Z804,Z1870,(R u120 (R u118 Z2896 118) 120),Z3914⟩⟩,⟨⟨⟨Z185,Z4037,Z185,Z185⟩,(R u71 Z1169 71),Z2223,Z3255⟩,⟨⟨Z481,Z4122,Z481,Z481⟩,Z1473,(R u126 Z2374 126),Z3574⟩,⟨Z685,(R u37 (R u1 Z1678 1) 37),Z2620,Z3787⟩,⟨Z859,(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57),Z3938⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4056,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1251 57),(R u60 Z2242 60),(R u120 Z3299 120)⟩,⟨⟨Z526,(R Z4153 u114 114),Z526,Z526⟩,(R u126 (R u90 Z1539 90) 126),Z2418,Z3644⟩,⟨(R u71 Z733 71),(R (R Z1761 u102 102) u114 114),Z2651,Z3859⟩,⟨Z945,(R u120 Z2057 120),Z2999,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3964,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,(R u57 Z2074 57),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z330 71),Z4064,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 (R u90 Z1270 90) 121),Z2254,(R u120 Z3310 120)⟩,⟨Z540,Z1557,Z2433,Z3658⟩,⟨(R u71 Z745 71),Z1788,Z2663,Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3984,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1018 u92 92),Z2140,(R u57 Z3118 57)⟩,⟨⟨Z386,Z4085,Z386,Z386⟩,(R u28 Z1346 28),(R u37 Z2290 37),Z3341⟩,⟨(R Z595 u92 92),Z1589,Z2484,Z3712⟩,⟨Z790,Z1847,(R Z2829 u56 56),Z3900⟩⟩,⟨⟨⟨Z141,(R Z4004 u86 86),Z141,Z141⟩,Z1129,Z2198,Z3219⟩,⟨⟨Z453,(R Z4108 u114 114),Z453,Z453⟩,(R u60 (R u28 Z1404 28) 60),Z2340,Z3452⟩,⟨(R Z651 u69 69),Z1634,(R Z2564 u54 54),Z3762⟩,⟨(R u1 Z814 1),(R u37 Z1885 37),(R u57 Z2915 57),Z3920⟩⟩,⟨⟨⟨Z190,Z4042,Z190,Z190⟩,Z1184,Z2228,Z3261⟩,⟨⟨Z488,Z4133,Z488,Z488⟩,Z1498,Z2386,Z3591⟩,⟨Z701,Z1712,Z2639,Z3820⟩,⟨Z880,(R u101 (R u71 Z1999 71) 101),(R u121 Z2938 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3968,(R u65 Z26 65),(R u65 Z26 65)⟩,Z966,(R u121 Z2093 121),(R u57 Z3014 57)⟩,⟨⟨Z334,Z4068,Z334,Z334⟩,(R u121 Z1277 121),Z2262,Z3321⟩,⟨(R u28 Z554 28),Z1563,Z2445,Z3666⟩,⟨(R u71 Z751 71),Z1817,Z2683,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3988,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1025,Z2144,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨(R u1 Z396 1),Z4090,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1378,(R u101 Z2310 101),Z3385⟩,⟨Z599,Z1594,Z2488,Z3718⟩,⟨Z796,Z1853,(R u120 Z2841 120),Z3906⟩⟩,⟨⟨⟨Z162,(R Z4008 u86 86),Z162,Z162⟩,(R u7 Z1146 7),Z2213,Z3231⟩,⟨⟨(R u90 Z469 90),Z4115,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u28 (R Z1415 u26 26) 28),(R Z2353 u62 62),Z3483⟩,⟨Z657,Z1656,Z2597,Z3776⟩,⟨(R u65 Z840 65),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R u57 Z2920 57),Z3924⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z4049,(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,(R u120 Z1217 120),(R u60 Z2233 60),(R u60 Z3271 60)⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,Z1508,Z2401,Z3615⟩,⟨(R u7 Z710 7),Z1728,Z2643,Z3825⟩,⟨(R (R Z913 u86 86) u114 114),Z2026,(R u121 Z2942 121),Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3972,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u28 Z987 28),(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨⟨(R u7 Z343 7),Z4072,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u90 Z1331 90),(R Z2272 u124 124),Z3326⟩,⟨Z576,Z1580,Z2460,Z3689⟩,⟨Z771,Z1824,(R u37 Z2714 37),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3992,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1073 u69 69) u86 86) u117 117),(R Z2167 u122 122),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z422 65),Z4094,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1389 u92 92),(R u101 Z2317 101),Z3397⟩,⟨Z609,Z1600,(R u57 Z2499 57),Z3733⟩,⟨Z801,Z1867,(R u120 (R u118 Z2888 118) 120),Z3910⟩⟩,⟨⟨⟨Z182,Z4034,Z182,Z182⟩,(R u71 Z1161 71),Z2220,Z3235⟩,⟨⟨Z477,Z4119,Z477,Z477⟩,Z1470,(R u126 Z2365 126),Z3506⟩,⟨Z675,(R u37 (R u1 Z1666 1) 37),Z2615,Z3783⟩,⟨(R u65 Z851 65),(R Z1931 u54 54),(R u57 Z2925 57),Z3929⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4053,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u120 Z1228 120),(R u60 Z2237 60),(R u126 Z3293 126)⟩,⟨⟨Z522,(R Z4147 u114 114),Z522,Z522⟩,(R u90 Z1532 90),Z2412,Z3620⟩,⟨(R u7 Z722 7),Z1734,Z2647,Z3839⟩,⟨Z932,(R u120 Z2054 120),(R u60 (R u57 Z2948 57) 60),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3979,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1002,Z2126,(R u60 Z3073 60)⟩,⟨⟨(R u71 Z367 71),Z4079,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R u90 Z1339 90) u122 122),Z2276,Z3333⟩,⟨Z583,Z1584,Z2477,Z3703⟩,⟨Z778,Z1843,Z2806,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4000 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1098 u54 54),Z2191,(R u126 Z3200 126)⟩,⟨⟨Z441,Z4104,Z441,Z441⟩,Z1393,Z2329,Z3428⟩,⟨Z637,(R u28 Z1611 28),Z2544,Z3757⟩,⟨Z805,(R u37 Z1873 37),(R u120 (R u118 Z2897 118) 120),Z3915⟩⟩,⟨⟨⟨Z186,Z4038,Z186,Z186⟩,(R u71 Z1172 71),Z2224,Z3257⟩,⟨⟨(R u90 Z482 90),Z4123,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1475,(R Z2377 u102 102),Z3575⟩,⟨Z691,(R u101 (R u65 Z1692 65) 101),Z2630,Z3789⟩,⟨Z864,(R u37 (R u7 Z1973 7) 37),(R u57 Z2929 57),Z3939⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4057,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1253 57),(R u60 Z2243 60),Z3300⟩,⟨⟨Z529,(R Z4157 u114 114),Z529,Z529⟩,(R u126 Z1542 126),Z2420,Z3645⟩,⟨(R u71 Z736 71),(R (R Z1763 u102 102) u114 114),(R u60 Z2655 60),Z3860⟩,⟨Z947,(R Z2059 u102 102),(R u60 (R u57 Z3000 57) 60),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3965,(R u65 Z22 65),(R u65 Z22 65)⟩,Z958,(R u57 Z2076 57),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z331 71),Z4065,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 (R u90 Z1271 90) 121),Z2256,Z3317⟩,⟨Z541,Z1559,Z2434,Z3661⟩,⟨(R u71 Z746 71),Z1799,(R u60 Z2667 60),Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3985,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1020 u92 92),Z2141,(R u57 Z3123 57)⟩,⟨⟨Z387,Z4086,Z387,Z387⟩,(R u28 Z1347 28),Z2299,Z3357⟩,⟨(R Z596 u92 92),Z1590,Z2485,Z3713⟩,⟨Z791,Z1848,(R Z2830 u56 56),(R Z3901 u86 86)⟩⟩,⟨⟨⟨Z156,(R Z4005 u86 86),Z156,Z156⟩,(R u7 Z1135 7),Z2203,Z3220⟩,⟨⟨Z455,Z4109,Z455,Z455⟩,(R u60 (R u28 Z1412 28) 60),Z2342,Z3454⟩,⟨Z652,Z1642,Z2565,Z3763⟩,⟨(R u1 Z823 1),(R u37 (R Z1888 u5 5) 37),(R u57 Z2916 57),Z3921⟩⟩,⟨⟨⟨Z261,Z4043,Z261,Z261⟩,Z1196,(R u60 Z2229 60),Z3262⟩,⟨⟨Z493,(R Z4134 u114 114),Z493,Z493⟩,Z1500,Z2388,Z3596⟩,⟨Z702,Z1723,Z2640,Z3821⟩,⟨Z883,(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3969,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R u121 Z2096 121),(R u121 Z3036 121)⟩,⟨⟨(R u7 Z338 7),Z4069,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 Z1280 121),Z2264,Z3322⟩,⟨Z568,Z1566,Z2456,Z3670⟩,⟨Z758,Z1818,(R u120 Z2692 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3989,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1028,Z2156,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z410,(R Z4091 u114 114),Z410,Z410⟩,Z1384,(R u101 Z2311 101),Z3386⟩,⟨Z600,Z1595,(R u57 Z2490 57),Z3719⟩,⟨Z798,Z1854,Z2850,Z3907⟩⟩,⟨⟨⟨Z178,(R Z4009 u86 86),Z178,Z178⟩,(R u7 Z1148 7),Z2217,Z3232⟩,⟨⟨Z470,Z4116,Z470,Z470⟩,Z1447,(R Z2354 u62 62),Z3500⟩,⟨Z659,(R Z1657 u92 92),Z2600,Z3778⟩,⟨(R u65 Z843 65),(R u37 Z1906 37),(R u57 Z2921 57),Z3926⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z4050,(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,Z1225,Z2234,Z3274⟩,⟨⟨Z514,(R Z4141 u114 114),Z514,Z514⟩,Z1514,Z2408,Z3616⟩,⟨(R u7 Z713 7),Z1729,Z2644,Z3830⟩,⟨Z917,Z2029,(R u121 Z2943 121),Z3949⟩⟩⟩,⟨⟨⟨⟨Z35,Z3973,Z35,Z35⟩,Z997,(R u121 Z2109 121),(R u121 Z3040 121)⟩,⟨⟨Z360,(R Z4073 u114 114),Z360,Z360⟩,(R (R (R u90 Z1336 90) u92 92) u122 122),(R Z2273 u124 124),Z3327⟩,⟨Z577,Z1581,Z2461,Z3690⟩,⟨Z772,Z1830,(R u37 Z2716 37),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3993 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1077,(R Z2168 u122 122),(R u126 (R u118 Z3192 118) 126)⟩,⟨⟨(R u65 Z424 65),Z4101,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1390 u92 92),(R u101 Z2320 101),Z3403⟩,⟨(R Z621 u5 5),Z1603,(R u57 Z2503 57),Z3743⟩,⟨Z802,Z1868,(R u120 (R u118 Z2889 118) 120),Z3912⟩⟩,⟨⟨⟨Z183,Z4035,Z183,Z183⟩,(R u71 Z1163 71),Z2221,Z3236⟩,⟨⟨(R u90 Z478 90),(R Z4120 u114 114),(R u90 Z478 90),(R u90 Z478 90)⟩,Z1471,(R u126 Z2367 126),Z3534⟩,⟨Z678,(R u37 (R u1 Z1672 1) 37),Z2616,Z3784⟩,⟨(R u65 Z853 65),Z1958,(R u57 Z2926 57),Z3930⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4054,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1235,(R u60 Z2239 60),(R u126 Z3294 126)⟩,⟨⟨Z523,Z4148,Z523,Z523⟩,(R u126 (R u90 Z1533 90) 126),Z2414,Z3632⟩,⟨(R u7 Z723 7),Z1735,(R u60 Z2649 60),Z3854⟩,⟨Z938,Z2055,(R u60 (R u57 Z2949 57) 60),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3980 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1008,Z2135,Z3105⟩,⟨⟨(R u71 Z368 71),Z4080,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R u90 Z1340 90) u92 92) u122 122),(R u37 Z2278 37),Z3337⟩,⟨Z590,Z1585,Z2479,Z3707⟩,⟨Z785,Z1844,Z2817,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4001 u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1100 u54 54),Z2193,(R u126 (R u118 Z3204 118) 126)⟩,⟨⟨Z444,Z4105,Z444,Z444⟩,(R u28 Z1399 28),Z2330,Z3439⟩,⟨(R Z646 u69 69),(R u28 Z1619 28),Z2557,Z3758⟩,⟨Z806,(R u37 Z1876 37),(R u120 (R u118 Z2898 118) 120),Z3916⟩⟩,⟨⟨⟨Z187,Z4039,Z187,Z187⟩,(R u71 Z1174 71),Z2225,Z3258⟩,⟨⟨(R u90 Z483 90),Z4130,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1476,Z2382,Z3577⟩,⟨Z694,(R u101 (R u65 Z1698 65) 101),Z2632,Z3791⟩,⟨Z865,(R u37 (R u7 Z1974 7) 37),(R u121 Z2935 121),Z3940⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4058,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1254 57),Z2250,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨Z531,Z4161,Z531,Z531⟩,(R u126 (R u90 Z1545 90) 126),Z2427,Z3652⟩,⟨(R u71 Z739 71),Z1765,(R u60 Z2656 60),Z3861⟩,⟨Z948,Z2064,(R u60 (R u57 Z3001 57) 60),Z3960⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2225677 ok2225677)
