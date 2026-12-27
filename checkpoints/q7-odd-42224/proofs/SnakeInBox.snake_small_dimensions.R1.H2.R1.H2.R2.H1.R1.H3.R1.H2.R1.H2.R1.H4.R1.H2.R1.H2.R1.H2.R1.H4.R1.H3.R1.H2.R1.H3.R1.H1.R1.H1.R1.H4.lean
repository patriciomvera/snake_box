import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2462676 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 35738222026797) (lf 130307497681093) (lf 3162443)) (node (lf 1286293) (lf 126458200178887) (lf 68726792478765) (lf 327687)) (node (lf 14966841503) (lf 132505178579145) (lf 991317) (lf 117659287601196)) (node (lf 59927477723173) (lf 68725987057693) (lf 3326217) (lf 126458065109076))) (node (node (lf 40134926082057) (lf 12684992669) (lf 131407277777063) (lf 3277151)) (node (lf 32437673631771) (lf 8560262142083443769480) (lf 139104396091597) (lf 14227767320)) (node (lf 123705863954589) (lf 119311307415701) (lf 17114816731) (lf 131953878499386)) (node (lf 11879702699) (lf 121510330736797) (lf 3326231) (lf 131956697071716))) (node (node (lf 9961593105864873607174) (lf 17114325167) (lf 57731273269289) (lf 3441003)) (node (lf 85837127537679366701088780) (lf 6241787981) (lf 69826438291503) (lf 116558702215196)) (node (lf 1876133) (lf 9076798002144061472918) (lf 1153060608667254972) (lf 17046683712)) (node (lf 35737416605713) (lf 140202833862871) (lf 3408169) (lf 35737416605713))) (node (node (lf 82209907429036952849055752) (lf 11953940565911115702338) (lf 131957033582792) (lf 3473785)) (node (lf 1302559) (lf 909391) (lf 141303419314385) (lf 14227767336)) (node (lf 1400875) (lf 14832853147) (lf 141304224686305) (lf 14228774996)) (node (lf 12684927125) (lf 123710025212113) (lf 3375425) (lf 12684927125)))) (node (node (node (lf 1351821) (lf 68723570860061) (lf 1062977070778040516) (lf 3178833)) (node (lf 17044108140563) (lf 12101532526851584983048) (lf 59930162339885) (lf 15301640199)) (node (lf 35736342749209) (lf 14430150867) (lf 17114783975) (lf 131952938975276)) (node (lf 90673421238059478307602444) (lf 105181121517887267174711324) (lf 3162383) (lf 139652204838996))) (node (node (lf 24740957921293) (lf 1135011022429847708) (lf 8781695141208057757862) (lf 3408225)) (node (lf 10404369013426501148690) (lf 745551) (lf 130307497500845) (lf 16107044888)) (node (lf 123156108132496) (lf 990909030104334484) (lf 2072701) (lf 548928)) (node (lf 16040452267) (lf 1826911) (lf 3473689) (lf 131956831289446))) (node (node (lf 1433759) (lf 11806208975238779502624) (lf 66527500738633) (lf 3285391)) (node (lf 121506840682651) (lf 14027432133) (lf 140203907735783) (lf 126454307012636)) (node (lf 10847144907794593103878) (lf 123709622509769) (lf 210015244632126) (lf 13422420040)) (node (lf 62125695639569) (lf 140202699579551) (lf 3522857) (lf 62125695639569))) (node (node (lf 14027071633) (lf 14295834821) (lf 7449960491) (lf 3219847)) (node (lf 4228112411) (lf 1958095) (lf 8892402629997261095088) (lf 15435874344)) (node (lf 32438747488291) (lf 14698569883) (lf 3187075) (lf 15436734566)) (node (lf 1368215) (lf 9445746397716005191840) (lf 3506497) (lf 1368215)))) (node (node (node (lf 73735) (lf 68723570745373) (lf 1062977070777794724) (lf 3391829)) (node (lf 14429708439) (lf 119310502125765) (lf 139104396091627) (lf 327704)) (node (lf 53328528777241) (lf 1744981) (lf 2023655) (lf 12482773050)) (node (lf 8707709976289488437388) (lf 121510733455517) (lf 3293455) (lf 138552827412566))) (node (node (lf 10537279629) (lf 69823350956091) (lf 1908841) (lf 3514795)) (node (lf 102265185861787) (lf 1695949) (lf 1957999) (lf 10469310492)) (node (lf 2886000675) (lf 188022797295638) (lf 139105067180221) (lf 14227767360)) (node (lf 1450033) (lf 53332690001951) (lf 3244315) (lf 16107110512))) (node (node (lf 1187857) (lf 1441187619047604256) (lf 66528037642281) (lf 3457393)) (node (lf 121508719763613) (lf 13758931085) (lf 8855513644349823500462) (lf 139648446742556)) (node (lf 26940786647049) (lf 123159866687688) (lf 9445881521099734106302) (lf 123158724870216)) (node (lf 132503030833297) (lf 9371950412022486253726) (lf 3522861) (lf 132503030833297))) (node (node (lf 1812111379) (lf 15369674949) (lf 15906726059) (lf 3359103)) (node (lf 6375858207) (lf 62128917192781) (lf 2023651) (lf 17046683688)) (node (lf 102816082665643) (lf 53332555817045) (lf 3260675) (lf 1695864)) (node (lf 1414164371881812010) (lf 15772459235) (lf 3227973) (lf 1414164371881812010)))) (node (node (node (lf 1122313) (lf 16980091067) (lf 1612349146718330918) (lf 3490135)) (node (lf 1261021641035644936) (lf 8560262142083443769540) (lf 139104127639725) (lf 548888)) (node (lf 35736342700049) (lf 119311307530437) (lf 16980599019) (lf 117660227125306)) (node (lf 4228243495) (lf 123709890928797) (lf 3277077) (lf 15033368672))) (node (node (lf 112711552966797) (lf 11732696719070832476190) (lf 62129454243913) (lf 3359079)) (node (lf 15944730714125) (lf 1925339) (lf 62129856897071) (lf 10469531676)) (node (lf 55528357437477) (lf 9076798002144061571270) (lf 1153060609606910172) (lf 15435874368)) (node (lf 62126769446959) (lf 105784551419033653416149022) (lf 3522845) (lf 17046683768))) (node (node (lf 3288473609) (lf 1613893) (lf 128108608659657) (lf 3375481)) (node (lf 8117414157133615939732) (lf 1695823) (lf 13577312605488510795824) (lf 548904)) (node (lf 10920940892388331929636) (lf 6376087579) (lf 9408965512754617893054) (lf 13422755912)) (node (lf 131953275011216) (lf 1585320401457348640) (lf 3195197) (lf 131953275011216))) (node (node (lf 15944596496403) (lf 98531217785703672605851654) (lf 9224444023324234498218) (lf 3506559)) (node (lf 10671579287) (lf 62128917192721) (lf 1859795) (lf 109962706092076)) (node (lf 128654538801323) (lf 53332555767885) (lf 3449251) (lf 17047347326)) (node (lf 1126004373065261210) (lf 59930162274341) (lf 3424585) (lf 1126004373065261210))))) (node (node (node (node (lf 1220745) (lf 35738222026781) (lf 130307497681061) (lf 3195211)) (node (lf 14295474325) (lf 1646665) (lf 62129722662957) (lf 524295)) (node (lf 1318945) (lf 132506252353741) (lf 1024101) (lf 123156845821996)) (node (lf 90671650296583557193433100) (lf 51132995575837) (lf 3178765) (lf 131955623329876))) (node (node (lf 9740205152083120300038) (lf 16980091053) (lf 131407143297191) (lf 3318163)) (node (lf 32437539397651) (lf 8560262142083443753096) (lf 139104396091565) (lf 15033171992)) (node (lf 123705863938193) (lf 990910679573217476) (lf 17114816699) (lf 12483231802)) (node (lf 12819243183) (lf 139103053717661) (lf 3375385) (lf 15301804132))) (node (node (lf 1302673) (lf 17114325151) (lf 66528037642341) (lf 3539307)) (node (lf 85837127663781805736280084) (lf 7315529805) (lf 110621361574202983892762670) (lf 117658213859356)) (node (lf 1368103) (lf 9076798001593970114710) (lf 2089087) (lf 15301640259)) (node (lf 62126769446957) (lf 140202833862815) (lf 3424553) (lf 62126769446957))) (node (node (lf 10805715085) (lf 117111747322053) (lf 131957033566408) (lf 3506553)) (node (lf 2214846487) (lf 1712335) (lf 141303419314353) (lf 14362001448)) (node (lf 32438747504683) (lf 14967070931) (lf 141304291786976) (lf 15034081376)) (node (lf 12617810068) (lf 141302345490649) (lf 3408193) (lf 12617810068)))) (node (node (node (lf 1613973) (lf 35738221912093) (lf 1062977070778040484) (lf 3211601)) (node (lf 47830433718291) (lf 12101532530700077023240) (lf 68726792233005) (lf 983047)) (node (lf 53330676293663) (lf 14698586323) (lf 17114783959) (lf 11543707692)) (node (lf 130303739125925) (lf 123709890978005) (lf 3211535) (lf 125358687682646))) (node (node (lf 42334217805837) (lf 1564735) (lf 9076843046387410583718) (lf 3440993)) (node (lf 102815008792731) (lf 876623) (lf 139104127393965) (lf 983064)) (node (lf 123156108116112) (lf 990910679573102740) (lf 1711436585126035516) (lf 13422362688)) (node (lf 12819226791) (lf 53332690034775) (lf 3490073) (lf 15436021862))) (node (node (lf 1695903) (lf 1441187619047702576) (lf 66527500738601) (lf 3375473)) (node (lf 121506572230805) (lf 14832771277) (lf 140203907735727) (lf 131951865233436)) (node (lf 15503581351) (lf 123709622493385) (lf 210015244501054) (lf 13893173320)) (node (lf 62126769446929) (lf 8265145767599913156766) (lf 3162411) (lf 62126769446929))) (node (node (lf 14027202705) (lf 15369576645) (lf 1630363545496281130) (lf 3391869)) (node (lf 6375596059) (lf 1712209) (lf 9445818464107209818288) (lf 16107044904)) (node (lf 58827831861283) (lf 16846119067) (lf 3195139) (lf 16107044943)) (node (lf 135252682260630) (lf 9445746397716005126304) (lf 3522881) (lf 135252682260630)))) (node (node (node (lf 188423) (lf 11658900734477227884572) (lf 1892455) (lf 3539285)) (node (lf 14362591383) (lf 119311039013063) (lf 132507057873069) (lf 11543085080)) (node (lf 35736342732817) (lf 51132995510293) (lf 2023639) (lf 109963645616186)) (node (lf 4228259887) (lf 139103053766813) (lf 3326223) (lf 125359358771296))) (node (node (lf 11611021453) (lf 69823350956079) (lf 62129454243941) (lf 3539297)) (node (lf 119857371906203) (lf 1925325) (lf 62129856929895) (lf 94568469331996)) (node (lf 1306066984232058915) (lf 188022327394326) (lf 141304224653501) (lf 14362001472)) (node (lf 35737416622125) (lf 69825498701855) (lf 3277083) (lf 138554572243056))) (node (node (lf 1140957193) (lf 1441187618913386528) (lf 62129453998121) (lf 3482023)) (node (lf 121506572181645) (lf 15906611405) (lf 9372026984762365821102) (lf 11543085096)) (node (lf 57727112224777) (lf 123159866671304) (lf 9445881521099733975230) (lf 125357748158536)) (node (lf 97318457409680) (lf 1843297) (lf 3359023) (lf 97318457409680))) (node (node (lf 1812127763) (lf 1630279) (lf 16040943843) (lf 3383707)) (node (lf 10805829787) (lf 62128917192777) (lf 2023635) (lf 102266124582956)) (node (lf 129205167038635) (lf 68725987057755) (lf 3293443) (lf 16912449615)) (node (lf 1414164371881811994) (lf 15772475619) (lf 3342663) (lf 1414164371881811994)))) (node (node (node (lf 22541666230281) (lf 103916399599773) (lf 1612345848116068390) (lf 3539287)) (node (lf 1261025489527685128) (lf 7969930299079227113608) (lf 139104396091621) (lf 13422362648)) (node (lf 53328528744465) (lf 121510330785989) (lf 16980599003) (lf 123157785346106)) (node (lf 7449468967) (lf 139103322218701) (lf 3211543) (lf 138553498501216))) (node (node (lf 647185) (lf 12819325103) (lf 62129454243881) (lf 3424615)) (node (lf 51129237069845) (lf 128657491869900) (lf 69826572574767) (lf 109961632350236)) (node (lf 1417381) (lf 8191327264458147414166) (lf 1153060609606910140) (lf 16107044928)) (node (lf 35737416605737) (lf 105785658228184424664121374) (lf 3359011) (lf 139654889193596))) (node (node (lf 5435957257) (lf 55531042054213) (lf 132506789404873) (lf 3408249)) (node (lf 8117414157133615939724) (lf 663631) (lf 13577312605488242360368) (lf 13422362664)) (node (lf 10920940888539839889416) (lf 14967087323) (lf 141304359002353) (lf 138551887888456)) (node (lf 1548453) (lf 1585320401457250336) (lf 3277117) (lf 1548453))) (node (node (lf 46730922074131) (lf 127008023060679) (lf 1941613) (lf 3539327)) (node (lf 12819095707) (lf 101553310987325458780586000) (lf 137455464104146) (lf 11543371820)) (node (lf 128655344124075) (lf 53332555767837) (lf 3482023) (lf 117661971955796)) (node (lf 1126003273486385306) (lf 13134568226422339960868) (lf 3457353) (lf 1126003273486385306))))) (node (node (node (node (lf 1351817) (lf 68723839311931) (lf 130307766132933) (lf 3244363)) (node (lf 1745045) (lf 44535120437257) (lf 68727060930605) (lf 1695751)) (node (lf 18144022470681) (lf 132506252353737) (lf 1024085) (lf 125355869110316)) (node (lf 90673421238059478307651620) (lf 68725718556701) (lf 3195149) (lf 14228062292))) (node (node (lf 13422952585) (lf 16980091037) (lf 9076870068535266394310) (lf 3342687)) (node (lf 50031738724379) (lf 647245) (lf 139104127590605) (lf 15301640216)) (node (lf 88521290514576) (lf 990910679573217428) (lf 16846250171) (lf 138550948364346)) (node (lf 11745452199) (lf 139103053652125) (lf 3408153) (lf 138553766936676))) (node (node (lf 1433745) (lf 35738356260913) (lf 62129454227529) (lf 3309933)) (node (lf 85837127663781805736280076) (lf 5436448781) (lf 132507192090855) (lf 123155772080156)) (node (lf 56627600613411) (lf 123709622509781) (lf 69826438225983) (lf 983107)) (node (lf 35737416572945) (lf 140202699612375) (lf 3457321) (lf 35737416572945))) (node (node (lf 10805715081) (lf 125907840344261) (lf 1925227) (lf 3539321)) (node (lf 4228128799) (lf 1695943) (lf 9445818464107210014928) (lf 15033172008)) (node (lf 32438613270563) (lf 16846151899) (lf 141304157569248) (lf 15301640271)) (node (lf 1564839) (lf 9445746397716005191888) (lf 3440961) (lf 1564839)))) (node (node (node (lf 1613989) (lf 68723839311917) (lf 1044961022799544484) (lf 3244369)) (node (lf 47830836387863) (lf 12101532530700077006856) (lf 110016382146554406048989228) (lf 16912449543)) (node (lf 18143888220177) (lf 14698602707) (lf 2089207) (lf 138550008840236)) (node (lf 8707709976289488486564) (lf 139103322218715) (lf 3244303) (lf 131955757547606))) (node (node (lf 1207006483456327693) (lf 35738356244527) (lf 9076870068535266164902) (lf 3473761)) (node (lf 120409073885339) (lf 876635) (lf 8855504637150434525356) (lf 16912449560)) (node (lf 2617548835) (lf 1761367) (lf 141304224768237) (lf 647232)) (node (lf 16040452263) (lf 69825498701915) (lf 3522841) (lf 138553901154406))) (node (node (lf 1695919) (lf 1441187619047702560) (lf 57731139051561) (lf 3408241)) (node (lf 103914386186381) (lf 14832738501) (lf 140203773485287) (lf 10469965852)) (node (lf 15436464295) (lf 123159866687700) (lf 1720444884026638398) (lf 116561655005256)) (node (lf 91882494582086001678942224) (lf 9371954918371161129118) (lf 3309867) (lf 91882494582086001678942224))) (node (node (lf 7674638256168252833928) (lf 125908377247941) (lf 16040960235) (lf 3416479)) (node (lf 4228112407) (lf 53331750395977) (lf 9445818463007429755056) (lf 983080)) (node (lf 10994736874783114616866) (lf 9224371956933029675162) (lf 3227907) (lf 16107823216)) (node (lf 1531963) (lf 9445746396616225063072) (lf 3547567) (lf 1531963)))) (node (node (node (lf 319495) (lf 12685107373) (lf 61029808136231) (lf 3359063)) (node (lf 18143619768341) (lf 128107668906181) (lf 139104127639781) (lf 12482723864)) (node (lf 53328528777233) (lf 1531274456545656852) (lf 25233924200) (lf 13893058618)) (node (lf 7449485359) (lf 123709890928845) (lf 3490065) (lf 126458870415456))) (node (node (lf 95118293082253) (lf 69823350956063) (lf 66527500755045) (lf 3391845)) (node (lf 119859250970779) (lf 1794255) (lf 69826572574827) (lf 102265050841116)) (node (lf 1351717) (lf 1540282755446259734) (lf 141304224522429) (lf 15033172032)) (node (lf 35737416622121) (lf 69825364451415) (lf 3391773) (lf 139654083887216))) (node (node (lf 5435957261) (lf 565315) (lf 66527500509225) (lf 3539313)) (node (lf 6936696433977169445004) (lf 15906480269) (lf 1974385) (lf 12482723880)) (node (lf 57727649128457) (lf 1794139) (lf 9445881521099197104318) (lf 126457259802696)) (node (lf 131953275027628) (lf 53332690051153) (lf 3178801) (lf 131953275027628))) (node (node (lf 1234000593027235859) (lf 56630687899719) (lf 16040943787) (lf 3408255)) (node (lf 10805829783) (lf 53331750363153) (lf 2056419) (lf 11543248940)) (node (lf 129205167055019) (lf 53332555816989) (lf 3326211) (lf 16913129596)) (node (lf 105016045559979) (lf 128658297356515) (lf 3375433) (lf 105016045559979)))) (node (node (node (lf 40133852274697) (lf 139100906021037) (lf 13208364209916567142438) (lf 3195229)) (node (lf 1261025489527668744) (lf 8560226109437932765320) (lf 132507057823949) (lf 647192)) (node (lf 53330676293657) (lf 121510599237829) (lf 16980598971) (lf 125356808634426)) (node (lf 7449600047) (lf 139103322218653) (lf 3227927) (lf 139653010145376))) (node (node (lf 647199) (lf 12819325087) (lf 66527500755017) (lf 3506535)) (node (lf 51129237020685) (lf 1679437) (lf 69826438324327) (lf 10469629980)) (node (lf 15369347237) (lf 9076798002144061571222) (lf 1153060609606779068) (lf 983104)) (node (lf 26941055115281) (lf 105785658223678075989245982) (lf 3227943) (lf 26941055115281))) (node (node (lf 3288604689) (lf 55531042086981) (lf 132506789388489) (lf 3424633)) (node (lf 8117414155484147122316) (lf 647239) (lf 13577312604388730732592) (lf 647208)) (node (lf 10920940892388331929608) (lf 14832853203) (lf 141304359002337) (lf 139651399532616)) (node (lf 1548437) (lf 1585320401323032608) (lf 3277119) (lf 1548437))) (node (node (lf 46731190542357) (lf 117661570236615) (lf 62129722712165) (lf 196615)) (node (lf 14966579355) (lf 101553901283135817486237712) (lf 1024121) (lf 13892943916)) (node (lf 1417261) (lf 68725987057741) (lf 3547567) (lf 123159530176596)) (node (lf 1126004372998013082) (lf 130307766132963) (lf 3490121) (lf 1126004372998013082))))) (node (node (node (node (lf 1220749) (lf 33539064438813) (lf 130307497435301) (lf 3342667)) (node (lf 1237015) (lf 12101532530700077023300) (lf 62129722466349) (lf 14227767303)) (node (lf 35736342749213) (lf 8265082710607389065360) (lf 827477) (lf 126455380754476)) (node (lf 90673421238059478307651596) (lf 68725718491165) (lf 3244301) (lf 138552693194836))) (node (node (lf 1155085) (lf 139100905906333) (lf 9076870068535266394278) (lf 3375457)) (node (lf 10404368998033204142098) (lf 745549) (lf 139104127590573) (lf 15435874328)) (node (lf 123156108132508) (lf 972894631594852500) (lf 16846119099) (lf 139650460008506)) (node (lf 12819226795) (lf 8265136760400524181660) (lf 3424537) (lf 139653278580836))) (node (node (lf 1695889) (lf 35738356260897) (lf 62129454227497) (lf 3162479)) (node (lf 85837127663781805736230924) (lf 5167947789) (lf 140203907735787) (lf 125354795368476)) (node (lf 56628003282983) (lf 119311441764553) (lf 210015244632158) (lf 16912449603)) (node (lf 62126769446953) (lf 140202699612319) (lf 3506473) (lf 62126769446953))) (node (node (lf 11879587985) (lf 125908377215173) (lf 7449976939) (lf 3187075)) (node (lf 2080595991) (lf 1827023) (lf 9445818464107210014896) (lf 15301640232)) (node (lf 58827831877675) (lf 14967070875) (lf 3162371) (lf 15302516836)) (node (lf 1564823) (lf 8302034753247350751392) (lf 3473729) (lf 1564823)))) (node (node (node (lf 882795696851353736) (lf 68723839311901) (lf 1062975421309026468) (lf 3342673)) (node (lf 10256777031044682629126) (lf 114912455614661) (lf 132507057873125) (lf 10469212184)) (node (lf 35736342732825) (lf 119861130461395) (lf 16577781975) (lf 139649520484396)) (node (lf 8707709976289488486540) (lf 139103053766869) (lf 3260687) (lf 14362280022))) (node (node (lf 1207006484530069517) (lf 35738356244511) (lf 9076870067985174806694) (lf 3490145)) (node (lf 120409073901723) (lf 12175328519692063703106) (lf 9298240007368015970476) (lf 17046683672)) (node (lf 2885984291) (lf 188022797295686) (lf 141304224768221) (lf 1695808)) (node (lf 16040583343) (lf 69825498701911) (lf 3195163) (lf 139653412798566))) (node (node (lf 113261375897744) (lf 11806208975238779502624) (lf 66528037642313) (lf 3441009)) (node (lf 121506840682637) (lf 15906480325) (lf 140203773485231) (lf 138548935098396)) (node (lf 22542605918217) (lf 119311374647496) (lf 9445881521099734106334) (lf 117661166649416)) (node (lf 132503030849709) (lf 9371954918370892693662) (lf 3391789) (lf 132503030849709))) (node (node (lf 1543675923) (lf 15369609413) (lf 15906726115) (lf 3539325)) (node (lf 6375596055) (lf 62127843418185) (lf 2056439) (lf 16912449576)) (node (lf 10994736881380318601250) (lf 1810525) (lf 3252619) (lf 983119)) (node (lf 34638576050203) (lf 15504023779) (lf 3178821) (lf 34638576050203)))) (node (node (node (lf 581639) (lf 12685107357) (lf 1612349146718330950) (lf 3424599)) (node (lf 1261025489527685140) (lf 128107668906121) (lf 130307900350637) (lf 524312)) (node (lf 53330676293661) (lf 121510599237843) (lf 17114833147) (lf 116560715481146)) (node (lf 7449468971) (lf 139103322218709) (lf 3391763) (lf 131956428636256))) (node (node (lf 112710479126669) (lf 69823216705583) (lf 66528037642343) (lf 3457381)) (node (lf 1286173) (lf 1925327) (lf 69826572574823) (lf 10469507100)) (node (lf 24741763391523) (lf 119311441748119) (lf 139104127525053) (lf 15301640256)) (node (lf 62125695688745) (lf 69825364418591) (lf 3440925) (lf 16912449656))) (node (node (lf 2214731785) (lf 581699) (lf 132506789404901) (lf 3252619)) (node (lf 8117288054694580748428) (lf 8707854109071898083468) (lf 13577312605488510992432) (lf 524328)) (node (lf 10920688686960707141640) (lf 6376104027) (lf 9445881518900173848766) (lf 131954818023496)) (node (lf 131953275027600) (lf 1585320401457348688) (lf 3359035) (lf 131953275027600))) (node (node (lf 1220629) (lf 98530627489893313900199942) (lf 15772442795) (lf 3441023)) (node (lf 14966595743) (lf 62127843385361) (lf 2056403) (lf 11543273516)) (node (lf 102266259734699) (lf 51133398294557) (lf 3350935) (lf 17046683727)) (node (lf 1126004373065261226) (lf 1876069) (lf 3408201) (lf 1126004373065261226)))) (node (node (node (lf 40134926016521) (lf 139100906021021) (lf 131407277777123) (lf 3211615)) (node (lf 1269787) (lf 8560262138234951729288) (lf 132507057823917) (lf 1695768)) (node (lf 53330676293649) (lf 121510599237781) (lf 17114816747) (lf 126456320278586)) (node (lf 91277957943850287122169894) (lf 139103053717709) (lf 3277079) (lf 126459138850916))) (node (node (lf 647215) (lf 17114325179) (lf 66527500754985) (lf 3539303)) (node (lf 85835946946058649289785356) (lf 5436448837) (lf 69826438324271) (lf 13892812828)) (node (lf 15369347237) (lf 9076770979996205891734) (lf 1139548160517701820) (lf 16912449600)) (node (lf 62125695672361) (lf 140202833862875) (lf 3309863) (lf 62125695672361))) (node (node (lf 5436219409) (lf 11953868503918762827842) (lf 128108541542600) (lf 3449251)) (node (lf 8117414157133615890572) (lf 778319) (lf 132507192107241) (lf 1695784)) (node (lf 10920940892388331913224) (lf 16846135515) (lf 141304358904033) (lf 14227767375)) (node (lf 1351829) (lf 123710025212121) (lf 3350935) (lf 1351829))) (node (node (lf 1243039678521843730) (lf 126457663258823) (lf 62129722712109) (lf 10469212167)) (node (lf 14966579351) (lf 101553901350691461298487312) (lf 991333) (lf 116559775957036)) (node (lf 33538393350181) (lf 53332555702301) (lf 3178761) (lf 125358553464916)) (node (lf 1548349) (lf 128108474425541) (lf 3539273) (lf 1548349))))))
set_option maxRecDepth 524288 in
private def p2462676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x163a30bc4c910d6185a166c35f06c207e2150c01905410b2e16682cb05311f163e28455087a1ba23e2c6db087e1d522abc2410f8915562ab84ef0aa9237e17984dc91bb117420448db87de185a46cc08707520cf246bc51309f5235623a817891a70eac19745678cce159c00045f18cae17c232ec65d0cbe193a30bc509099210922bcc3d90af2185a303c32906560c241a842af8c0e0aba468c21503c5233e04d888304a523360bc81fc919711ec29f48c9829a07aa463c309068e0c92462c38f06d9230e1cc834b0655230627e87ba917f06ec41a48bd8c560f721a1c3a9068517562ea8040908b04441ee45a78cbe169a3f8c82f0a5a145c3bc851911561e243e3884509ee13d43f845ad89fe1ee22bec57d0b5922ee0e18834905f145c41787b88b17162c02048b9838622da417c5171072145c3bc851911561e243e3884509ee13d4252826d105e0ca40f0840e911309d420b483989fe1e9a0c7c03901ba05ec0c78889034a069c0f545c5907217122bdc57b0b8922de08b8835906a145245ac1650f8122ce0a0840e91631f440af45c38cbe170a457c13d03c522b6168840e9157145c454c5010f71229e22b840a914b01f444a48a382be09443e8c7d10b85228617983dc913f080c44f46058c0a0aba44fc10f049922762e286530b51226e08e80969133071c129489784b60c5244ac1111121224e12c83149123008404e488f85aa037a446c2010495222e01c8190911303e405a48878a2a025c33185ab8c6216aa442c26b0819220e3e885a69103114c179828a88570fbc287827b08b210aa43fc0f9016521ee1c7887a8c2b19cc30a45dd86c202ca11cc0410472163c32485dc90fb09b4191452f89fe1b1c0a084ff0d8e140436082710a021b0427f86c709fa1b3c35f887d081e13e42978085065121f643e86c909fe1b1c27e86cf09361b2c21b851490fb140436084ff0d8e13f436786bf07de09c40a08085081e125425282bb0f8e21ee185832890f30fbc1338459081921de138840c90eb146c2048265057521ce263849109c921c626283f3084921be185832290db123c1f8840890d713d42a8483b8a2e20ea434c2630645219e248860189420aea2b4c5690c020aba2b5c6690ad521960e582f909b9218e0fc83670ab1192e23684d3035e06a40fb412b8a8214f424884a10c95049e09380430255218617182e909d1016602c805704a1217e07e8367079921763c185610ef9214e055823d03f105c60b8885290b7099c204485989ea14fa42bc27b0685180e30182ae90ab08540fc4853847607da428c2010e49213e2ae884d8782142c2a9484b87460c241924849875e152a423c21f0a79211628c864b8a360aea31cc64b0c71210e1f78408908304f4253840a8b6b19b42da483f859e0b3429c483d8a2e14e241dc4c90aa120e62bd8660906f09ec287833e906b1f4c129442388461562419c267081916e62be85b88c6b19b431a4831894614ea2bcc5790c5520be29d85410a321f1a416c59b0b5f19a42d7482b8bc6173e33685ce9053129c29d47e18fc216d2413c55d0e691fce24a87f2904b19c41274823901a189a325c6730c95208625c84b3103f0104157858b0cd2180a40ec259064d0c6627c83190819206e1d1853c9033145c29d48178bd218be318862e83bb07743ad84fd0eb11936335864c902b20343254813838e09443fdc7ff0bc91fae25b824f0a9219c63f586708bd717ac3fd854a902309c4194480f86f6045c1ec480d8ce619c231dc63b0cbe19da23bc47707e9202e28e84fa83bb07743a984ff0eb1202632f865c8a5f1f1c1f883ff84e2103a0eec74b0eb21cac36d85010e9a14bc1ff850d0a221d743aa843f0a2a19742bc864f03ba11ec24d8757038e200625b84d683bb1a6c39587590a021d343a5852f07fe14343ae85130e9e1b6c2888755087e145432e85790c562024279853f1002077423083250ac20d42404c36f072e1d44403c11d0feb0ebc1ec452f89ea13dc28c851b0a5a14bc15d87f184da103c0ef832887ff1fd421887590a021d3436d872b0d361d2c3f8880709f20fc41ff87c70652077429f48078a021d3427d85150cba15e42f28141081e0c6c29f81ff0446089437c86bb100b06ec401c10f04a51fd63ac85010e9a1d2c3fa87f110021f1c1f88409063613ea400c7590db61cac34d853f03fe088c11281db0df21aec20581bb021e0fbc12987550bca10fc3ffc5790cba14523f8c5010e9a12543f8853308061ff604281e28ff715f433d47f589ea146428d87f48ff30e8c29f47f58a5a1fd415d47f78cbe185a3fac26d08111fce25282ba8fe31d2c27e875b094a0aec3f7c30b09f51fb623d853a8fd719cc2f047e986120ce22bfc04100461624333857e8fcf020c0f145938be615de02085770b251f961c083d88fc7127c09e840a82f705ec0c747e18cda178a3efc5e30cd719b433547dd89fe1d4a3edc30d016302c41b647d98ce618e23ebc5010eb11f5612687d38cba1f4632f85e48f9f030c05180a10f9b0004020856b0cd2162a3e5c0c7018600bc05185870adf00042b6c56f0ad918de32986368f9315f42f547c7871e0e7c15d47c58486013a308c66d0c211f0e03b81e28f830004157856d0cae18122eac5890cce1752090c1230242013a1bfc2f106fe0f723dfc37507560f623dec2670645) (ReplayFast.packedGroup 6 0x1aac3c280db0f6215842ad87990f7208c40cf870b037624bc2f085e30bca17a440685b50b4e18bc49083fd0d9a089404081e3080b002406f43fd8402047403e837b114a226c47d80c3018e0f7405080a300560bf404785a10c1d067e08e87230ee2088c251853f0a32146c15d819f0d9a080c03e837b113e178c2f485b50c2218bc063831507ba009c12c82eb05ad067e111853f0a321dc40cf40db8f0a036c1a7c5070f45075e024804303ad0d3625b8903102a135a0cfc51b0576053e01c88bc81b7071c35587230ede1a2c3c28745125a1c2c100892f0bc2178c2f285b50b4e036c09a813710ea0d3411286cd021e01f4448875908b21eac48587b90aba1e6447d837b013a1f3c0a78163045a12e40cf434d88621aac0e389050bca174c2e185a709aa1dc43c281e300ee24341a6853f09ea145c28d88ab081e0aec485825904ca1eac3ac80210512057404c82730286021c0f5842f035e134a1a6c4310bce16542f285a7038e1aac3b8847b0a5a12941fe840509ba13ec15d82eb061a0d8c1a784590f5609fc48587b90aba1e641a6811d0536006404e434f8d561e143ac834f06260f9c3cc490d8a32125429f48758f0a1aac06d8135038e24bc2f18611040221d429982250816104436683ef04b201f43d5890b0f721574486879890eb1e1435580db026e04d40e38201125e179c2ca85e50b4e1dc43b7868b0e8a078c03b88750f5610ec48587b91156157429f879908f6129424a88651136137426b82bb05e212e42598355055e15dc044857490eb078c1f7800b0819100e0b0818681b7071c1008905125e17942e188f90eb2100c22c87ab121621d445586cd044a036c29f49058a1a14443dc890b0f55100e2018533044a1b3443a87ab07de241243ac07d021e071c49785e50b86178c2da82010ede1a2c3a2843b1216057c0ac87b90036051c0a2855d1261100e0e3892f0bca170c47c87590ee2036c29f84f50a3221d206dc1c7125e17942e185a70bc6173c2da82010ee21dbc345874508f614b425284950312061415d816502c6059c06d84fb07de100c3d581e30876242c03b808102be1ee4366801b0aba043c498c79906f61f3a06dc355004e1dbc3458745061a0da43c780db0d9a043c03e88f10056025c157808d0aed24be100866d04a608c408e87b90aba1e62496c223027a129c0f1853f09ea24ae005840e925308c444f4927844a14f2492c143010e07aa2c3c5f10b0d245639782ba867f245419f4923846608d42b9456985fa15a4304489780fa0dec45285a50c22225a490c2311091247e23684d0923b047408786c49237071c08e831304a1246631783d8922f18542d1491581220f3419c491382821032488c26b0821243e0a08884862717a431785e50ba6169c189490d86f60c52485c2311213092c483c671120524160a0840a920712dc2a449018ba6193a47fc4a30a8122363b8888c91fb0eb41d9881e91f7006c08d809c91f30084229815e91ef02040f148f582ca04ca479c37b07b123c60de80290311231637e86010e1117fe0af85c90bfd22f604080de8b9b0bc440f416d800217340b6488d8a7a150428c851b09560aea189c11d0625220627c83388627008422982f311220a3418983dc8ce704d43e1466d83762232333c11106f6199c452466980422202333c2f30cbf169c45e4657837e1372329c4dd0b86193a328c1c309b9192632486b304021ad2324c20304161bca323c8830139190e01482f500c1190609c815e8c631e4c22586e48c4b13dc19246238aee189230ec4cd07e611e230cc5130166024407e833c8c07149c1b645fd86760cf428782788bbf0fc427d442d85a60b3c1944429847e148c0fb42e5885213c421642818a36231213fc2e5050109f6172827c84f30b9413f425785ba095a13bc2dd04ed095e12b827884ef095c13b45758bbe15d22d0c5df0b4116062ef85808083188c02040018c4600022b8c6490ae116f632b85bc8b3b195c2ce45fb8cd2180a2fcc6690c39176633485d88b0b19a42c245898cce16222f6c6670c8d172e33385ca8b9317b42e445d18bda17422e9c65f0bf101d6336807480c318c403045bb8c6218622cbc6310bf9165632986508b23194c2fd419f8ce6067a099c673026511ae320846a8b1b190c235419f8ba6067a099c5bb026501d62cb807480c3165403040418b2201022c4c589008115ce2c68040800315cc00045718ae200022bac57500011f3e10387ce9173082c45c464b85d2192a431c52710c515fe008857e918b0c2c46248738ab621ca0a4c01502910bf616d82fc89870b8426143bd85be0ef21dcc2df07710eee16f83ba84c30954130425f84aa097a011c011004509e600b827884ef005c13b42fb85b60bea17fc2db05fd023e009808e91db08fc476430785c60c1a268c2e909a10f3617383cc89a70ba426943d185ce0f421e5c2e707950f3e17383ce91ab06a446a45dd8196177242fc2e710bd23be287827b0849163e2c780408ad700042b5859a91db1434291855891d713c420748e9889611443d045d7875215622d8c4570849108e33985d683a3108c0f541cf83a2073c027456d814e00042b685b086bf0d7c1ad85528437086c473c52502e607da472c4c70aa1238e24f841091c3149423881f6868313342a8433b867613cc1a0486b8a1e09ec1a0458f8c92)) (q (ReplayFast.packedGroup 6 0xe94250853e937313141f988ee91b7115c46d405780b6015c1ed4961869625824dbc4bd103d187e33883888777187c1dd4901826a1032411c54b10460f62146c4dd12020a324dac2210fcd0ec60e2811f04a50eae1d883ab103d26ce04683309363099c20849af84d20caa25ac4bb096a207a4d6c24d1106026a4d5c1110fc9164e1b780770b2526a609a8980934f12dc44449a5823a22624d1c08306492686106824a933f0bcc1ed499d8b12160c01641b9846606e4128499b86120c8a4ccc3f309f5265e1c783248b9b0be42e64995902e09424c9c2f308a6136a4c8c48309ad263e28d838f0a79263611186f28c7b047412845bb882e18f42dd832e9317146429d4985835e13424a2c723130a2512445c6491115236601088d8931304740e3802105e6114c04e85a90b4e16542f2862b09b609442a283da922f0cc448b8096930b14044c24987861213ea4c2c0850e2d25164a287170a021c8a4c1c5e5049125164a28722913b1134010815f113a026a2c8c5910c5926060e388f8916322c4129494589fa13fc392871d128a08944b4494589fe1c7427e87250d6a1c444b482230de609c436a8141037621ec0ff8981065213e42068695086225124c0c7150a6e0e7c20783f10575101e19484070a7d25fe085824c860316542f341ab835606b42a842d786020b5a46cc5a7013916ae0d2817881d3030c06380e9005e16142c542778832105c0a382768b2716ac317809711b20f6213bc59304ed25f6191800b06491f36046808b0f9925ee133897908192396292855f047e1434472497989f20c9a4bbc4cf0aa125d62ca84dc92e70ebc2a348e3827a238a4b8c07d021e2242401c1c71005041605081050185208626e84d705f20bc4410496f87de1f8a01ac03501bd25b603b88ae81c7038c07783d892d7131c28f854e92d305040f146b98cfe1ae440f49678376259608e825292c706d4119824a92c313f404444bf897e15224afc1c50232094a449c893081d257609d81e292b70fbc22c840a92af1d943a18689103d0226044814f12ad1f4e3e9824a92b3070c36949578a021b8242bc50f10ad255608c8572927b24f404d4953800e06420a7c089029e25462808786929f057c096815c929b05240ae493d924a0572498c167005a061a497c07b0f8121963ba82ba900b04ec47b414f811224bc350814f100a112c22a843f08a21dfc3a687810f06252424d83ef0a32146c0cf85f8900b1a8443285150cca1f240ff8223044a1cc437f88050d81222e08788ba90cb150429e85190a3617e4252877b89fe1dfa0a7c717029e10c42258455087e11443bf874d0f021e0c42e849b07de067c2ad87310f1208c408e886503fe09342f0880d124215243bd84b111dd2196486853f0a3617e20a7c717029e07fc445878904462192445c55d0ab61cc43be893d0f050e2608e824c829f1c5c1c48789126214fc28c851b0bf2053c42e87310a2a08c408e86650f9224b449482510dfe1b040d8813b1115053e3c48717029e1bfc39886870f11053e29f85190a361cc438b8231029e1b0408783f8829f053c2fc493187121e2427f877f094e219637f87310d0f1fec49645f98ec20aea1c4c75f0ec21a1c28b855d0ab61cc43be8783038e24f408e89310a2a080410183f90cc6198437f822b045a18bc2ca853f0a1a11ec255849910ca137426b858b05e212c42fc855907520f641c483550575252e455853c9293126c29c49478376251608788348c0325043004943837a057a086c01b021a027249fc4a3095624fa4a0c49b094a24fe3b682ba8c031e843b38600927b11440e3893b823a20d249cc1bf038e1bd249bc01b0232027249ac203022e0932499c203116d24c6117810b07f124be2808088925b08c433649058042056a479c37107b1237600980110135209e4138740917b0b6c17084da914b0b0415f83149027088c11286b287f3114440941b7836e06640ce815907f2135a44dc2db05be0f6a43ac109045e093242cc1b5045a092a2b5c7410ab61cea298c4a70a7d141e2b5808e89a70b8416f8546846f08dc25d854888fb2164207408981121bb21fec6df05750d8e118854a862708c4481408981121eda149c1c7023a0c4c12941538b7a052206dc4b508fa135a044c7230ee21aac3c280db02a61ec409581ff0446089439e870b0d9a06ec087807d04a6178c2f285cf0b4e22443ac808909ea146428d853105760d3c132c26511b9022603e812b03fe1dc43b7868b0e8a14e423d849b092212843d182bb02720d540c4818511e200ac0b2816302ce0abc2ba85770112025a095c7710255054e06d87230ee21aac3c2815309ea146428d882f05760a4c0ff82250a621cf436681c70462242c087807d113e1eac2f285a711221d640cf834e85271e14355872301b6054c28c87710a360aec2a084a5069d054e29e8223044a1b341a7873d038e14f40ff810f04a617a431785e70b2a241403e853908f61dc425284950576054c3d5843b1216135c3dc84b10a9e0ea41df88f30f31054e39e81c704a617942d388910eb2179c2ca85e30b9e178440689050e1613543b883ef08b213ec18683630f1e027400c82930f72154c2a782410aae12c40ea84d709b2054c1758189004e01b2149c231124215243cc84b107d20fac149842481b7036c39e419f84ca116420440db8e46) (ReplayFast.packedGroup 6 0xe3c39749bf84ca27924dcc53d13ee0e3c4f249b58aba157c3d9496187360e344f249538992116c272415582aa094a40dc1c71035219629184fa90c311542288756905b156c4a4481b88a220d21e4c5570aa615441e484cb8996013a400c27906711fc60d5814c8fdb20bc40d47c78efa0e74360477981da026a2ebc22b0bad1dd60e189648ee31324213476d873e24523b4c31d08120fc415d46178c2e13240f282e48ecf13e418d840e8ec70c243974047808e1f1a15dc0470575155e0238556839f011c0e7404f808e013a090c04702411d86254876081ab035406f836101691d8613784108a4f011c16682ba84db0fbc13684fb0a4a149c4f246df8dbe1c2a3a5c21f13f1124e1c7839f13c90b2e4dc845b04f61fa4165835b13c90fce1f9852509251cbe1a387bc8e2b146428d89e48dfb0c3430146df911a0e6c1c689e5097714644ee436580e6029c416808e867f1eac3c789d70f0a1d6413d84bb0fd20cfc1b284fa8d3f147429f442b8f561e3c3ac842b0f451a163c286cd07461eda160c3d905820f6a2f9c7870d9e0e841c888648b330e8c1c7839f0d7d15c63db870b0f621474251853e897713e413d83470fd20cfc1ad86b887cf087429f42e9823a22ea0e5c11f0396094a16cc7ed09ad0ade2ba85f2856b02045024047808e1b7a158c275065d01fe0e3824a809b15c42cc807e808f1dc427e80468097114428a40478e5e1dd415a804d056e0ac4023822b0ece1de411889e70a3a0b640fb817904560adc15a82b10ece1de411889e705b214740fc804b100a02ca173c0b701650b6615b82b5056208c410c89e6808f1dc402381c708a20b640ff82e38ff6092a16cc7750ec61dc402381c7056a0adc17182e705620ba437e851d11da1de434f83f90206042408c810f0d7e0e741f382d90e2a1d8216cc771008e114428a86610b2a19942e4868505b20d2c29f874b08f6008426b815d129e12dc25d8149937e052238ac5010ee11bf638a87750ec61dc402381c708a20ad415b82e305ce0ac428a83f90cca040c3e485c9049619b410186fd0d7e0e741f389610e961a7c0a78981026a26d23b3c2e705d21da23b1c771008e114428a86650f921d8c0e382e705d21a7c31e822b0ece1da628b850d0ab11d9e3b88047038e11443b1869f023a20d40ff85150cca1f2431e822b09aa0ad415b82b10ef2158c11889e70a3a07e40fb851d009614f429d8a070bba062c468460188622002069c1351161011e3b884fd0eea18043b6804d008e0b8c17480d304461d9c0e984ea8ecf1dc43b684fd0eea15843b186010ee213fc3b3876d01a61fc4453876909fa1dd411186fd05620ad415b82250d7e07fc39786df037610fc45b47f18ee213fc4a940d38e5e1dc427f876709fa1dd428087610c021db415a804d008e0adc15880d30a7614fc2b083a30ec61afc36f87fd027a1bf40e981bb0416218421888b681a713d43b884ff0ece13f43ba86010eda013402382e305d21b7c06984e91082074a069c77109fe1d9c27e87750fe21cbc28e87150eda10c44e485610a2a19943e4892d01a61bf24e4c7710eda10c439784fd0eea14043b08601056a0adc17182b105d213ac2a081b1072e0e8c3b189330d7d254e0a0876681a71db43ba89c90ef21d8c4a980d30e2a08c450049c98a1a2722069c77504461d8c30082b5009a012c02382b70562254c38a820304621afc09d81e3136a1a7c094863d011206c4069817a92a7088c300876d0a3a14ec271813b12a62342503c04d056e05e40fb4a05827a2342440c881085d280e09d89b49403093408e869e93ff003419446018ee20ad415b84fd09fe18043ba49c98a2e156c4e449fd8dd623a43d849fb81da025a491c6e10efe112c3c2415382a6248a4fcc51d103527de29d82d30a7927d63dc87990abe1ec22e2c4510a2a171447c494b873a252a47ec3290c0e117447e49f3827a26d24f8c11b0036026a4f7c48f081d27b629380ad03f127ae248853a8b3f163c2cf808e8bd717ac1c449838b86260a320c44d0c81131605680dc892705cc24984c508f1269e292847103f9180e056860291fb13e4204488b905e0e3c29c41d982fa222a0eac1d5008a0762410c8bd1041222e05b888a836f111c0db44b585c212d22e6c2db0b990eae16f83aa8f9b004c3e646bd85be23f235cc4f912f9159e12a85668c871af435c433f8a260cfa08ac1150c8510ce21989a68c2f142430b48a787de229a0cfc3ef033d099624e8264918b24fc46249b988b626e24dec49b137924fe24c893e928312544a0461d8a3e18724f4c6fd0575279e38a82ba93cb1dc415d49e38ef20aea4f0c43b038e056240ec0771039277e133832693bb126429d49db9106025a4ecc5e504a1275e3c283090f1d1f1e138840f08fa0fc43e349d5892a14ea4e9c66b0a55274617a811f07b911ae259816708d5273e18784fa820315442a781010795082610486b68c7318e426b44c1846613042a448d591aa15624e6c51d043207e24e5c36f0a79272617482e70a9d1c8e10c872304621cf24e3c11d112103e607c8092938b0efc29085528d7f1afc15d45bb84ea0ebc2dd49c3868a0e5c4be47f38ee21fca433c77110cd22b616a88ac840f081c0f949c186ea0eb41ec45678ace17bc12f49bf8b7a15ca41dc55b0a1220ea4dec457108525be22b896e9377))) (q (q (ReplayFast.packedGroup 6 0xbb416288a5074e1d64309835d0afa16e404b80c1010e01cc05488570b661eac260858e84cb04741bd83dd05d6017c2a6880f0836094438584a309aa1a2c3a2876f04261bb40d88897151e1e8a03dc2850425014e544807b0ac614043b787450d161ec40c7870b0386047412885e10bc617942f4880d0b9e169c317841b05e209941b788470a82251423d8a830402014a132c11d0bd218bc178841b0bc220342a683dd05f203ea0c7c88d09762832029c189030a014c0b38165125e02720bdc51d0dfa288a03dc07b01c31404376407b9512047403d86270c6620343e482510a0206ec070854b07520ebc0bd40e19512047403d86330f920944280857d138e01dc5378a7080f72a2407085e10bca20342d385c30a02063c3ac807b06de29c4518890d09ea146c4df407b951203842f0880d0bca169c2e18501031e04741ec83a9075e01ec0dd817b82f629c203dc50114e22a2407085e50a0204741ec83af07ba15342f0880d0b4e170c0c787450bc6184420d889b151a13541fb8265042623ec00d89f100f6055c0a1842b028a141a132c8a500ee25a2109c2fd0c1618242fd84bf0b1105ee3ac845d0e1605ec3f183f11419063e08e82830042271c1a9809b00ee021c0f1854b05060ea41d7878f067609e409d8a2b0e161e8c0dd864081c32a2408e889b151a02dc294838904a206c40dd81b5038a1f5c1b78379059203841d9858f0bb6084c0f685010e8a1c2c35e84a3145e28fc232851b13ca02040c7417b9462243427a84f709de146c0bd845d04ca1f8c4f4417b86a61be43a7896f1001038644d84d50a520f6c17e860b0c1217642c4821301c207b40a78129008a018c28087450e160dc4251846502f50b2654487d706f20dbc54d8283004204741288529093628c4549854109ea14742a58a97029e138403482c88faf047412881c5036a226c54684d50a9a0f641ee858905d6182454e82fd057e2a6c0d8849b0fae117427484b10a9219d43088a9106292a76175802105da2a5c54dc50114e12a66280870a952f047412881c50362126c5498a8e952b14043c74a93823a19ec2be809d1523140403b8a6e951f2a342a484b109d2115c2808745149a1eaa546c5010d151bf61c986fc92c701f42d285a70b6a18442f280c7062a094c126896312be0b1c0dd80e8951708644e6853b0a7a27dc1b088e105752a2628086aa8b03129429f4023862a0f7404e805b114a0a1417e80230b02183a423c51d108d2a0e2a48a890a95175628e821f1505063624c8173031907362ea81cc85e30de417883dc95130ecc25a4a45874a2912542c3a5148312ac29f4a018c660f7234fc51d043e086c50080ad057612ac34f43ad875a2902516c14110f1282e2508a84932f0fc450546518616265a222c44509060bcc328454d876628b202fc11f04a2017c1ee42df85c20b7c2a64a3d843e28f2543c11704160932312c625145d2a1624882ba816707dc05981fa94d312dc53440fb896a1522059c0fb01652a0e29e89f70a760e4c24885f880ab0f7402a80c095030ebc4074a7f90ce158a53ec205041a251438588d1827623424cec053133929ee02d83dc94f30e3c2f94995838e26544cf484188b20fbc42043078376082c12542c988120b241834a7794620ade27b881084af0adc12b4a538f8a1eac2208758934306ec4d04a3d815a28f202ec05d14a529d625882e582860b92539c223115d29c61a7878494df06ec457870a94db00341934a6b8a021dea534c7d90831299e27f879e94cb087c29e853b11c22832531c3f108f11db61c7876c80af015c0ae4a6186d20c3a52fc2150e19297627f873694b70b043df881e94b313fc373429984ce117414c4a5794521e1252ac20b1475294e02f83da91e70bac1ee441b875a23ca096c12d083529463178662949f13f427f87a4949b152426084bd0d79292e28087988dab1b5410c8a38949313f43c34a478a0228a2522c3930575290e24f81cf0321286e28e8a1a9483152c12383d8946314fc29e849b0ac50cd61058a30802f004c00b8334947f13bc517440b893611742054a3d872603620d2c1eb03ee06940a64a3b8376094a4a8c4fd12a128e627e86ee946f13f439f4a35843a14c21b8c3d905820dc42fd41b7836e08e2519c23512fd28c60dd88b6945f14f429f84a30ac528b608583d8945726f424d800d114d20960ff8723044608643858945037620944904a298a0a1eda513c231126a19c63388920944b14440a5823b03d5288e433853e944314644cc484b800a003414e41498106212a00ac01502910a3e2ad828e80d7126c0354a1f892e103a50ec4550a290d0628f834091df09c409f840e916b059c45a44e5893a123c4f2406b87de115c4de88ef09ca139c41f806b060d256e3f9895a9437087429d4a1984d20c9a50bc4e500d6139a4a9c39513c90a3e46d849b137a09f41478952875711941d54a15902e094a4c9c1c71325284e11889448b0f161c12f4a11938a2792507c5170aba153a1b2c0e706c928361c983a513c9282e24a840e9413147c2ef4291864a0a441944a078ab614f22f9c39f0575110e22187a108921d5a221c44f08861d4a2ccc3110b3217ca500c21f03f127e607c81ea93370d14138899a92830e6c4a049e788aa112c3a949c9873e2506252883c8e5f099c1f78459137a216c3c689410612) (ReplayFast.packedGroup 6 0x8ec027805106ee1b341ce81210a7e00d401b87f3010228f201bc17d0a3a086429f851109aa0c4404080df01b200dc5308a2109590dde54487450d16071c087807d04a207342f085e30bca023440686110b4e25c43ac834f08b20ddc12c80fb06290d36523851d017e144418889cd14c213ec0fdc3ef14e102fe054802f038e291c29483110f5602fc4a28313121619ec10187c90d9a09441ce8103029d060e00581e2817f291c10c851d0f5610ec054802f038e02fc366839d0a7e11ec1a640358d9a1c2c1a98034817f2a240e3810f120e0942054c231128a02a452380bf0a020312089c93d05be16f41b040c5843214441a783ef0282202c0f1830d0fe624aa05fc50101521444523851d062208ac4e68a6109f60fbc1a740a9846225141158a470432273404f802f017e1404523851d1512071c3d584b708760314366810f022601f429f836f07360e3405489e511ce1c2a089c1c708f6129c26b870b0caa082c3e48802818b14741ce89ed03ae24344f240bf8a020d3a014c2190a3a044c01480bf00ee078c09a88f1030611ec0b0853f03f60dbc04f80c4817f147406380bf06de027c29f81fb08f6100a1bbc3ef122503ee1bb838301f50b2e1a382ca8c4700444ce446b88fe11aa309c89b14b505ee10f817a80bf046c02f45dd8a3a29920e8c50d03a10b2e28782ca879314341e441518ac205420c7c227031d17563a585d4843b089c542418d843a06322edc517140d176628688648b7315744a043418a120d022d9c45904f916a635584510d21167e28887aa8b0705cc059458188a205722bfc11304a515ee087807d012d13be492809a89d7083410284e1841e134e385894506a6281225fc1a501f2215225dc10f00fa0732084c46f07e9014e08480528857140c363441b920618ec21943b9894a27a21d6c5190a360aea1d2c4a105750e164b8888312510de62488371871a0aea1b0c10912a90b7e4a7894c85a7043c1c2896312e10b36010815c8233134c40a88bc803b046400e88ce857b071c484425b8462080c3f5421390ce27940bfc39b0a710546095839b071a2794433898a8197070c4c840c189e211e2056c43d08821bb203dc07b131a1c9203dc21914bd016e09d86d280a704642c5402f9496008e28086ed151200bc28282850046088c11285010e1603040ca4023804600bc544813503c601dc029837b0a020d4a029c07b023a2a340a8805b00a602741c4863d0b4616942d3817f038e2034308862b05be0eb418a83dd07b2140412a88a504261c2c3d88a4d04b61eac4b787a2805f08c44a280e10a86008c282822b046608d45448a8d026a0a1410c81e30a0200bc1bd8352805f04d410c81e300ee273404f851d023a00bc38581bb027202a43d186cd019628c2017c21903c6273404f851d062205f45178081059a0e9c00382bd05a627dc056819109aa138c3b080770ede0d4c3d18897005d0d4e04086cc82a301ec0a880530c79008e2a1831100450cee009859e827f04fc5214265804211540af402380460992164c6cf058b13f436642858a021eda132c9511451097647984ea83af0e942c041cd93b60942011c023149506e631183b88047008c5448225043206541118a99142603061bd807d023a03020cac5010d990306543805f00a717a4317811d00b6014a056c2cd0bba0e9c0eb82d3032101ee08e88fb038a169c4ec405f8bca17a42d3862f14f6027202dc3b31045014e1ee841b0bc2178c2f2880d0c22169c46e82df013a0c54452825500b5008e01182310456014c1b7837b0a022514366851d139a299429f80ad14fd014e0298a89004608c41158501128a1bb40dd851d139a027c08e807b01521b3453280ad0ac6219c29f80cb00bd02a610582530fc2030a03dc07700bf078c0a08a7080ab14740fb4053804608c4115805306de0dec28089450e161a7c3664053951204745468023046608d4118822b0a021dbc4a2870b11ce14744e68a2f013e0d8450683a70d9a0af44fb807d0ac613543768053005f00bc08685a50b4e16d43158054805f15dc2c4860f0b060bf40178a0080a701f43b7811d138e014c1228962805f16e401780c080a70a0c03e8021138e225c2d487a30af625bc529815e8047014c28086cd06f62a2403e868b0e8a1dbc08e802304162a1c2f085e30bca17a440685b50c22169c31780c7062a027420d854d07ba0b1c014805b850a2a0c109402380a61404366837b151201f43b7811d00461ec402d867b0cf21f242be862f04a206e404e854d00be22840e3857e80b7140401187b100a61b341bd8a8900fa1a2c3a2811d00f617942f485a70c5e027420d854d07ba0bc42a4805b096901ee08e825100b3071c376402380a61404366837b151201f4345876f023a135402c867b0cea19e43e4857d0c2218bc128809d062a15341ee805f114a0a1417e80230c1206d42c4405989aa014c28086cd06f62a2403e868b0e8a1dbc08e80590bc617942f486110b4e18bc18a809d083615341ee805b114a01ea02cc4d50a021c2c02986cd06f62a2403e868b0ede04741288929128a147451780a90c6618a42be8611013a0c5402c8259104615241d98195039a0084132875904ba1e8c22e88e284cb1a2c3a28a4d0f5625bc53840a98d9a24a408e837b00fa1a2c3b7841b101e2a042a683dd00be0ea43c78265057a)) (q (ReplayFast.packedGroup 6 0xb7a053c0530d561e3c2a1801d0a5214740538799004604741d78785017628c41b784930d0a0f6431987c901de094454381b10e1604f40c640ef8d5604741d783d90c661f2411588e70e16082c12980eb83761bb205dc2190039029e00e80530eb21aac10c81510f6200d43c2839706921c2c0e181410af2078c3668077021e082c12985e511b21bb2029c6ab00a61e6408e8351003a150c53883110eb21bb401087a30f1e14a441280a7128a08c451380990d9a1a1438580830c49029e37680530f320074355811d0f1e20943ac8a71075e029c3d883510f4611340108529017602f438585710946124c1f983af0f461d64376844d00421eac22f82750b760ddc25882eb09d2239c11e81ce817b06ec09c88a28177007428e86ed0d5604743c788250eb20ebc05387b1004208ac11a8233139a03e405d851103d602140a181e30ca204d4433815b0a7e171c1b789188177007428e86ed0d56047441283af06221d64010868b0e8a14a43d581a504ea16ec279840306ee12f431582f50c261b3434289a2814f1aac08e86ed0eb200744c4899f132a01dc319872303c617244d44053803a29c43ac86ab0dda1e8c1cb80a7128a08c405d856102a207fc0108061044a1c2c366810f00a502ee0538945046229c43d187590dda1134355802104fa1e3c3d88463038e106c3d580bb0cda127412840bb8bc2179440685c30a9229d40ae40a7803a14742a18a71072e1e8c3ac86ed089a09f43c7821902a214fc32587b108c611ec0e380a70f56167c212808509f202e64ff81e2814f10cc25b86388133080402940718c3e2482030c22311fd014e0dd89830c81007621386ed0226251452b8053003a1c2c04c832d0f6e081411887590d5600843b78745113e17842f185e50bd2108c406866b0b4e15240f981f101460284052819708d2043c4d6809d0676023c05d80b9038a01842cd852b058617ea00ec053065a1edc0898945040a08c43ac86ab0dda00843b7868b037624b42f08423101a01c42a581f303e20d641b280eb02c626b400e811d037101c63db8113128a1bb452b8053040a08c4077405394ae1edc08989450eb21aac3768021084e1dbc34587450f1e09f4029870b00e202664f986cc80e31c2c3558205046200843458745021e227c4d685e10bca022c211880d0b8615240f8819708d205b409781311302056c13887b10862238a029c205046206ec49685e10bc61794211880d0b9e19ac2d385c30a9615241db83b50962055c05e81f303e2058c13680530b5e029c0458071013109b64d6808b0ad9044e376811314ae07b435584270f6e1d6416982af0a26189c3cc826d07121c2c2f28a050b4e01dc4e3426d884e1edc0f682d3055e061c077c6ab021e1edc4d085e90c5e17942d385e30cd617844068309065a1d64010876f0e8a26b404e808700de152c1d480ef0bfa023c1a285a10f320e044e0826d0a550b4e10684e0855f1d6435581ed0042109c157870b09a6281408780770c8e0932157c7590d561e3c13e8021084e1edc3b7868b0e8a06ec4d085e10bc6179440685cf0cd6169c2e1854b0a920ed42588157017a061e0f486cc817b06ec08788cf013a022c2ba826d0a560e1c05e82af08d2061a136c48b09020aba0abc137129e055c21882e514a5044e37682d3084e08cc11a822b0eb21aac01087b70ede16cc38581bb022608343cc811d12ca233c2f085e50bd220342d385c30c5e271c03b806f07060cb42898309067624f44e88a5306de09b430343838eb21dbc34587450f1e09f41d7838312e6267c3d5859f09621ec41f785b08227109c2d9870b0f6e15140f486cd0226144c313c30913360d3c304c5250bbd16ce0428a0483d3085c0a087e6822706ec3ac86ab0f1e109c119822b00421dbc345810f119e094c04385e10bca18543ec85a70b8607a420983ef0a22044c0f584310286055c138890083d31d643d58a5304ea07a2169c7590d561e143db86ed084e1dbc345854505a61b342c8c081042e25a21f3c13907cd15fe366813b0fcd15e610b87e68a8b0834107870b06a62342213c4270f4512d6107835314f91276385810f14061b3217fc5890c120bfa213c5030f6d102624e840887070ebc13a844107060ddc2dd82ed05ea26da0f4c1e9065d100e01085a70ba6271c40e828887cf06ec458438391a60dcc2bc437787b61644145435786ae0cba1a7c38b12a50d3628e83e68693147451a43238ac2252211dc1c50afd07a62a2841682a708cc0a941cd89ee09c4191412187e2123c42d40fb93da0aea073c22312b903160738073067502fe087880312b2094a054c501006b00d437640378282256a01ac501015200bc54481c7148e14a418880bf0a2200d401b80c50d9a08941ce814f02060484128814b0bc2179440685a70b86152c2a483a9096203ec3ac88910ce623e207dc27b06922202062c0a9017e00d401b89450a2200bc544889f070a17843ac880d04f60d242a58549075212c4435833909f207a42174037928a14443a2868b005e071c523852906221e3c01b86cd073a053c081812104a2052c2f0880d0a9212c41a783ef085e16cc21340379512071c087889f040601f40e685e10bc61794046880d0b6a18442d3854b0a9204341da80fb096a0c5416380c6806b02fc52380c5148e086428e80bf015200bc3c7834d047a) (q (ReplayFast.packedGroup 6 0x14ec29e81f708e20dc207dc22b0a0a07340dc81e10f661c8437589cd013e1e5c08e87b101f61b2c03e8155043903ee10c81e901f61ec4375821b0e1206ec05e89fd106908761bd80c282ab16dc2da85a71012178c04e81550a2907a63d886eb043a075c38489fd117d07864a2850d0a0a06e41158a470ab608642a8853d13ee131c29341cf898e0aea0e6c1b9136a21343c8878d0e3208644fb853b06f2176a0dcc5170a461c920cbc0e513f5063e04981ea831b157c2a985510786132a0c3c9371106257a0abc4910d7d054e10688508293147410c853a8227146c1c6832281530004029877a80e313fc00040538a02000201ac4fd000100a627e86ac8047293c000c0a902260004011826700521c2c2538223027a265c249847c80531aac00081130152008c0148799023a0c442a18071006a082c37681bb04a617a4317805306de0e7c24987f50e2a1e3c4eb85130bbd014e3558001022602a401180290f32150c3b18a310f1e147402940718002044c05480230052099c0ff82250d9a06e424d845d0822216c0f083f1092623f2014c267072e0d2c0ab87bd06161fcc4594023822602a418885290002150c01486cd0d0a01c4011870b044e063c51785630a5a1c54131803905ad008e01486cd00e2054c3cc81130a5202a4188868500021aac2a18187128a0804011878f068e05220c3c0830a3a1d2c42980ef0ac6219c18586510c060d1c1e74153844a044a090c09f07520a02038c001015200a4366808304d2230a014c7a3030e044c05480290e160214073402980e21e64355810f022602a41888001041600a40cb86ed0376094c2f4862f02420dbc3fa815282430634090853e832f1e6408980a9062200043558219128a008c0a9c9d701b7021450c402984161354355810f022602a43b7874500020a0c1a3878f075e289c4a286ed037604e412985e10bc617a440685b50b9e18bc01483db13820b041ec82fd06de182c07785fb08f60614234854680e3044c05485430ac601c43858223111a0e7c249871513b901c63cc87b100b21dbc34587450d56082c24187750dda17842f185e50bce04e4223880d0b9e170c2ca88f1017606240ac80db09ae01c40cb813100561af40a9854a83731e643d885430ac6073408980590d56043c054831100020a0c10c81b9128a1e3c12d8513067d073608980a900020d1c3c781cd0e16088c4468a270926251424c8a1a839b02a400083470f1e0ebc08980590d56043c0be820b037202fc01185e9128a18bc28e89cb07b106e608987230432093c3388944831b219c185897c830f000408980a906960e5c0b6c085135d048627b88690e2903be28e82190a7d02a6000878501521ec4538845d0226126c077411394ae000421382670f6e13ac090879906221aac0c3811307121784406884913ae021419341138d56000452b8427030e1bb43db84eb02421e6411889450b661c2c0dd89650bc6179c335859502da1ec422e85910d9a0e04089852a830f295c21387b709d61aac090879900020d1c3c783af0bd6295c2138231128a16cc385818702421e6452b8001068e1e3c1d784270f6e13ac355811d07021f94314866b0a5611ec24287b108ba03ba0bdc2cb0f5504863db842709d6000452b81210dda05ec3d882bd145a1eaa0bdc15706960c1422e829910b605ec247834e82af0d2c27c83f1069e1ef2090c231128a1edc21384eb0002295c1a586ab02ae07a438586cd021e1bb40dd82530bc6179c335859502da1ec4182845d053205ec090834e82f71d8c516827e82db1214295836f0f7a13e40a08879106618043d54157846225140a8c08511a1044e23d80ef8282244205ec08112d102ee4b2882b0309029e133829f000a000c4bd4071896e032a029c023128900760e186ea800302ec02987990d560474000832d0eb21dbc00e85430dda01c405e80ef128a08c401a889f0406179405385a70e1625b44484035862214a43668685006903be184851d1462124c2898608817b000403883110eb21aac37680210176014c3cc811d003a150c3d1844d017a1c2c2bf85430d5600740008053017601c43cc811d0dda1d640108311089a02f438580ef128a24a42f285a7112201dc4ae40ef8a3a28bc1c784930746160a05ec52907ce02f4100820b045625143668685139a177442f817b0ac502ee355875900a61e6400e8001065a1dbc0ff82190e46088c11289450e161b3437680a7950e178421180bb0bca169c2f4811d004206ec4488115119e01e405340bb8142081a053c33b02c607c2038c053005e1e12029c01d00020cb403881510f6202a4029409980420262038c01d00020cb4029801d044a1b3410c89450eb21aac1c286ec80a71e144eb89c2804708c40384001814e251402985430f1e007429480010f32008c51387850d9a1a141128035810629da000c01d00a602ec0a887b1006a1e141cb80010e16129c09e853103c611f419081cc8003007405d81510f6200d43c280a7128a08c43ac86ab0402070c12585e50b86000436680830dda26a40f14001814e251410080008177007411286cd04461c2c0ff80018dda029c4a282310d56043c12685e1101a152425885e50b86169c00e80530eb21e3c13e868b0e8a00840dd897102ae26b404e8785011601dc1cb80010b7e02ec3d882b7064502ee481823708a6) (ReplayFast.packedGroup 6 0xc4406182490bc2178c2f284230b6a18442d3821d018e0c542bd8073058e29c4043849b047a14ec11f8223128a1c2c05288b503e1030e18887b1145203ac0298a291156030a075c49b14e1030e29d822301d61c2a058c5010186014c0a78a471156143405b8311022602c41cd838d13ca0c3c51040b1800a053c08780b1148e014c45580c309aa143429e883d02d2153c266815500b209242f285a7044612b437683ef12e21d6422c890e82d3291c0b5883c822714341e0854f099a258428683c10a9e1334427823f0486098c3ed89e481871d143b7868b029e02c4523807d021e0014089823f0aae2514028817506de0e6c1c689e508ca016412485e10bc6108c2da8611020a030c06383150146029416387c103e205a440f41758226090402980b1148e22ac26a850d107a05ac48f854e82d70c441df87f314e105561318a468227044c3c78053029e291c455850d00fa043c2a983a9122e021c0d5411380a6053c0588a4711561354286807d021e001418883c1109e153c12084d108da11cc29c836f00b209242f18a710282184444940b18a0202c2086c50d0aae0632058c7b11452044c0a780b700a622ac058850d0622084c0868a7082270c440898a70816305540b5850d0782213c4b5824304260e34058416b8a1a239411f8a1081630c341e080b082ab12840bf414f800a053c0aa891d0d9a1f5429741558a02086c523414f80a6291c2ae8233032904ce27f86c6821b0fc44e740fb838e114417140f1844a14ea065c2250a7d030e087807d01850016002808980a622a2002ca47000a022411580cb0a020cb402988ab03fe0c443668203128a273407c8a610a1a17640fd81a481db07fc36687990416157436f40cb8a02291c04480cb006f251410080368197014c115808903fe291c4558227000a0cb42868236818b156c095853b0726219a002c089148e0014280822b00a622ac0ff850d01d2156c28280c5048e1e643c7876f0d161b343d88203041601f41bd86ed128a1c2c33388e702e21d6406580030c6618a4316857d0b9218442ca857b062a021c0d28841032e06dc3d1400386f6143440783dd07520bac2ac84d104f6039c0058003053a0a6c20f842109f60cdc0f540cb821a0be432f40c98876111c3d588410f4500160448a47000a080428080378e1602040734005928a08ac04481ff00a6291c4558505018a091c1228a4b0a02214c11589ed03ee14340dc876f0d161ec437680ed00a200dc0028239033a066404081e301ce04d40a0870b02b21e8c2e1864f01950016115850d13da06e43d886ed006e01140fb89cd01e202040f180e702821c2c0ea87a302f20024002848311c214fc1b780c907b201b431682eb12e900de21d8453088e1eac3ac80370f4503b605b8129009e05d450682bb06a6223c29f40c591561574427823302aa1b0c1018718811303145238501011103a62a8853d06be27dc29d846d057502ee23a81a909a1022602988ab062203ec3b78059049e15743cc811d12ca178c2f285e90b9e169c31782f1011215ec04b88cf0d9a01dc11281e30dda02ec09a89f1128a08b4117862301d214fc23d81890e1614c453840e98d161d141b78a0d07560f62044c311045603ec02988ab049e15743cc811d00b225942f4862f05e217942d385e30b6a178434587450ede1434282808701da07ac0a186ed0176251411680890d9a01f41bd821d021a03a43e781ef026e04ca044c9450a1a021c0f585e70b2a1f241968799023a016434587450ede08940a78355072614fc044847b050a156425884d905f217343e6816b0b190a1605b8367078e04a4031835301b9053e37685e90c5e1e64286814f0ab206b414284cd02990a164f2826d83ae29c205dc11d03da02ea0a7c3a907960f6407b885306de053a127c0fb04560cb402988ab00b214342a9824f0f320f0c04981ab8a1a06ac0f5424f80a622ac2a8824f0d9a043c4b28817039906ae02988ab0356271413189e506820532131c3110b7229c2127c225124e14ec2368a0c846f0864055c1f7139a27b405580810796039c46a40fb80a622ac115823d010e1ec4029850d1156156c07d85530d9a0ea411b423d8a1a07ac3d8855b10761fc211bc10f00fa245a119c225129503160628a94844f15744a540fb844a06e2062ca4701f608ac1168501018906e62ad89bb0bb615441af81ce818b014c455884f037201643cc876f12ca04742f185e50b6a169c376821b0d9a01f41bd857b01860434062421b862229c411280bc83d3111c09c8158839b154c1d483d9101e0dbc49386cc8373014c455884f0a161e643b787450d161ec408e855b10760f242a987ab00a201141e288670a7620f4112822306de1b34385807d0dda2324043857b0b4616942da87cf030f04dc0a288f482c30f1437e40fb81f6251206ac12901a903ee07d81cd02c20474525416183d2086c28080bb8456273404f85050372014c02c86ed12ca0a4c2f187590b6a02ec366807d043902ee02c89650bce16542f285a7045608640fb8161030e01dc0f180e7026a050438580bb09061e8a0c3c22b043227b4376876f0d1614340c38197012e08e4043819d034a020401b80e70f461c2c22380ca84371e6440d86e483d314143cd811d0f6e078640d86ee839b14140dc822b02aa21342ae828482ab1e442ae821913ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1b20d5c42500d906a6264806c834f104c1fa419d87de01b20cbc41304fd0636209827882ff115c0364175882611820b5c13d07e2287a08dc11b07b905a650a88a082c30e3c00240b1801202c2095c55b107903a622e885a81b3121432b40a1814207ca036c06d02c21e02036c7ab14ce03a4286806d0f2a05fc1cb855d0a2e16e40138539092a036415d40e98f5e1ce407480530f0103a604286a70f561ce43d7806d0f2a05d43d6839702d2199432d87c90b9218d407486c9044a04ac0f18707026a050437481bb125a1e7c132871f08961d5407788c308f609641fd41698f5601b43ca851509fe10c43cf81410f8a0d2c4bd40e9821e24a438f821903c604ec3748a550e0d01b63d581690f5601b439c83d3005e1e04353811d14ce1ba43d58141010a078c53981ff044a1c1c40d86c903761ea445b849b086226c43e2406d8e721ebc0b5817f105e1ebc35380030f020064364811d0f56143437480e903fe088c40d87070f5206ec45b84310f8a112c3cf849b00da099c42d808512f103a629d853d13ee03a41c7822b05760fe424887a882ff05a43d5417589fa1eaa0b5c7390f5605843c086e902d60504533416b8f560064364811709fa1eb42ad87a9103607fc3fe416989fa1eb20b0c73900061a9a0aac90d04e221ec15d414f86620cbc0458256825708844ae410d87020432031c12b00c61464249414d8a3e25da097ca5d0e7904a62448189058e0fea093c4b9028e1072091c4410599043624282110a5504062f8860c81ef143c4c340f580a61a8206cc0d9130a2712076c4b3082d03ae08b820b04a503661df8a0e81ab18741a080d183ea069c0bb40cf8ad61fb2066c5090ee1032e28e853c8167149405940b5837e07a2039c00d03c5011628e851b016900de28b80ca803300640398019019a109a00cc2250fce00340418037044a1f9c02285170a7e033c286846f09f6101418480ab124e157400c8606819f033c15d4045806e145c05589270aba089429f8083085a0b3c16a83090c0e037c00cc0190089033e11287e70106003443d40ab844a1f9c04181d7121a02ac20340cd949e01ce01b80831022164401b808309f213dc184830b017a09c40a0832b01a2230c06680730aae00c406740d184e210341a880d1052e0aec456800e819b13e41388141081a00dc041832b017a0c2c27b85910a1a230c03980cf006222b408682bb019a1182067c0d7001e048c01240cd899a0d041f1855880e7031c0668043004a003a00ec1bb003900de1d1839907220e8401b807309f213dc184831b0576033c0ed8a4f01a31434207848f08da159408040cf87420e4403982bb063613e401b822107320e8c1b781ff0e7a1e6438587b703b61aac02c85030f6227bc3d14073874601cc21383a107221434067407387420e442868073019f282415d40738746293a01bc0bd0746044a00cc0831186090c11f8073025200dc19480c7003208940894037862e00da039c08311860cac1d180d1019e03542b2806500d20a8c14d845b04fd011602280831186143407980f700e600dc27b85590aa603640758565044a1f9c00480dc81d7132407640d987460e840e7856480e70c2c1c880c8808b036404188c3025201141e5830b06b60ca2022c0450a1a07ac0a6806900ca03ac27b807281b303d404940738106230c1938347006f00dc28680d900e6044e527842681db1434024824301ea2322039c517074601cc29f40378a1a03b406c87e7010600dc4ff40ed8a3e266206cc08301a20c94194826906a10326290836c818f0c2c05a40c581ca1de2061c38f07f902c61c884c481570c2c15d409d93ba26e2044c271081101f61a1899e80db27242a1849b004e222c3b4406393d626e202cc48500b21dd201bc3a107220aea013c5171059000e04485010005006606e806301b1001649f88c509221c22001c05300da22ac01381ff000a1bb401b86cd021e080c03e820b128a1c2c05880ed0f620dec0e3891b097609443ac80870bc617942f486110b4e18bc18a809d101e0f7412c801907520bac11f80030a1a03ac25f4003847e239c0b88002806f014c03688ab004e07fc11380c3006e143411f80aa8187009c0ff80c3128a0804402870a818701b40b08053004e07fc1138799023a1bb445580c50f6200140e382510bd218bc188826d0576030c1b783d9075210a423a88ec818703bc23884288163156c418406d8f6e12d4013c501004e014c3dc405f929e05740a387cc80b31f7c29540278a0201640a7807d021e02dc0028053062209342f185e50bd216d430880b10b4e18bc3d880c3024e1e64514857b013a203c1bf837b00be22ac04380190752031c45083dd062a009c3ac82eb04b20324075855700da07544208a7081d714340f5855903a2108414e40c98f620bac12685e30b6a031c01380190bca170c2f084230e8a1a2c3d586ed019208fc2ab894500da07540be87cb028a278409781f0819314340f58559035a0532061c55d145102c62ad8a2880e7042427d40598a02053c05b80b1024e01f4087800500a61e641bd8a291156143403984d5049a178c2f285e70bd216d42d385950c5e031c04e88a1101e0f740138059039a00643ac83a905d6155c2a7806d09621bb40ea822301920b62039c7b100a6053c0588a2911561e641bd87450ede1a2c03e810f000a) (ReplayFast.packedGroup 6 0xdea0d1c38b04de0e5c37f81a3092a17e418a853d0e620864496871683470e5c37f81490e2e24b4398404b8f0a0344025878281ab09bc24a80d50a7505363c28a49029a0e2c0ce826f034614f44fb85f906ba0a7a0d1c78501a21e0c3708451072e1bfc0df81ff044a1cc445b86c0829b0e2c15982b9071a1e1c13784950a7214ec112834081e30e4c49340d18f0a0e2c068849b1491034639883830f120e2c1cb86ff034610c43c286e1037613f43c3814d004e03c406886c1116e0b62068c78514920e5c37f87310716068c37081bb0f0a10c41d583830f1214340a6853b01e21b0445b83150bf20fc4263847901a215420d1c3ab07061e24286873103460e2c1cb86ff047a1e14263838d0f0e053401380f10d821b840dd843f116e06821d5c3830f12145c1d3c38d0f0d03c624d826f01e10e563e8812287071b8439883830e2e00041cb86ff01e61a1a1c1c38302920e543c3438387161cc424d80350f0d068e1c5838d04ae1e1a0d0c31505b217e20a6c20104160e0c38b40c183460684060814c873b0b6429c40a5828609cc0db40a3814602941af42e984020ba21cdc22f12fd0ce61728338872f0e5c3c24399844620621cbca4904460e5c29d826f0ef50e5e1c68787094e0e2a1cac0350e610e3627e878487171dec3c2438784de25221c2c26f015109ae28b82bd0a7a27dc13543838baa1b021bdc54f05e217e21bcc231040203ea168c219119509ae18a85f881e710fc49184550e9a11443c1843109fa1e1c24d826b046503761b38326819f050443b40b186160c3c3de406b8376082c41a40458f7214043c487b5044a0e8c041806b019e0b0c0f1811d016213dc28c851b0652278c16880dd01be03cc02240b193761fe4251849b09221c3c3d389e30376112c058883504021c9a14fc1d109f507560f4829e80d30754184806886ef10dc45c437184be17c4151436b8d7201b21b4c10f14a90a4e4e482c705260aea01dc56f0509005601d801486c300ec2b4405f8076017a1afc03b0f810bfe01d82fe86b300ec1b0433b80760cea1a8c03b0f9909de01d8276864300ec40f42dd807617ea16dc03b0aed0aae01d858e855300ec2c5404180760102152c03b0b110a8e01d8604850b00ec2b9426f82820eb427a84a504de103a113c7310d821a844a386fe82330da41b584fa80771dbc01d84fd0ee501a60fa8284807f0c84034831a807b0b641a8403b8dba1dbc01d803d0a2a19643ec82a2807b00ec21f876e80771a7436e835f0e921dbc16e82ab007600fc01e82a50552046411286430e5a043c11186fb03fe206c16d876b0272089c4ab42dd83b6046216dc2dd05b6115401081bb0bfe0a2a08cc1190edd0d3e0e385c4823304643bb851706b20dc44fb853b0a7a0e3c1a782ba86e30d7c3a481190eee156c3b5844f0e5a0dc445e864f1012287436e41198ede13fc15582a9054a00fc01e803b12ae0504155803b007e0a94154803d12ae1b741af8749044e1dac229872d02320dc60e386dc86cb19441928327058d086e0ce840b001a086a1afc35f0ebe14043b7435f8ede0aac15482a5007e00f401d84ff04da255a1acc5010ebd0d4e29e89f706a30c5415d434f892a13fc3b2434b858e14f2055c3a3015501661068058820f080c08341278876049a1a2c20d12cd0d0e16387c686830f4c1d3433f87a60d4219bc3d30ac50cc61e98564864f0f4c1e6432387a60f2a017c3eb005d0c861f4802e86370f94017431987da00ba18ac38d005d0c3e1c5802e861b0d140174305860a00ba181c3e1005d0bee1e1802e85e30efc01742e5878200ba171c303005d0b861ca802e85b30e6c01742d38abe00ba167c399005d0b361ce802e85970f7c01742c7872e00ba161c561005d0af62ae802e856f0d2c01742af894a067a151c2dd05c2105a080c2bf04be040417d402f8f3213f401740cd82fe0674066429d833a13ea14bc141063100be017879881cf04ac26f854e80d708943f6402f8e6a0abc042879b005e039c381402f8dca1e6c035879d005e1df414e871b040208c449685e5101228743a8851501f60a5c3cb429d80d61e74017877d0d4613fc3c986e50f36147410c8a31074629e4151849507e2179429d88090ac603a450e875080d70abc27f87930dca1a8c15b806b087e0a74286879b0a2e1e5c24d802714f205043b385de80d70adc351879b09fe1e4c372806b0f2e114414e406b8a2e156c03542278936089a15bc019055f1a8c001877c85471b1448e8a54853f06a42a7429d8d8a247414dc20b11750a661a381fa852f1b9421f863104ce086a10fc21f0ff1041e1178107049908f62a88a170aad01ae0d4806b04790a4e24a883c851f07440f540138026141a142c347067109fe1a380a68197086406540f7882611da05dc413017501b607b806c81ab035403640cd819a01b213dc413123d09e6438806c8213104c084426d945a01b2131c41314a5069620981a484af28ac036424f944a01b2123ca2100d901ae035806c848b1cbc036423d851e01b211cc61700d908de4b7806c8467210c0364227914e01b210ec83b00d9086e4de806c8427236c036419f833e01b2108c4130f8907ee41b806c8297052c03641f584f601b20f7c4cd00d907a6284806c83ab143c03641d18a2201b20e7c45900d9073622d806c8373104c26841b7885e)) (q (ReplayFast.packedGroup 6 0x12199ca1d0cba264a0e7c141039e22120a8c5db0ab627ac522406b806a1ab40148543066601ac352407182a20012014c001005201c4000826f01eb13fc352407181ea0b1c03886a5069e1aa4000833908f6125425384a5000a0aec0e1830b01621a6c227835d06cf067414f435d800212dc26b87ff0c9d0ce607a82c700e21a9419280ef03fe088c1128695000a1a3c118833886af0c2c14f434f85862522030c061000905ae0b58004866701c4357425d86de14d412e406b8d5e1a44035834f03fe0d5c24d8223044a0014199868e86af1abc00080f50d520cdc07d881b0462045c34a874b0d1d0d3e13781db00ba0cda035c69104de1abc00080f50cfa1a641b783a314f21a3c23283f1092a045c1a7853b066e03a434d8a1d08aa1964331806b101a18bc00289d107ba15344e0823705da1304190434f81ea0e8c3478a79092a07fc199833d8446001219cc00104de03d4199810105861aa407d8690866703d40008691037622dc21f845504661a6a193c49f00090c96163853e85f30e7c0954277896e1f644068547087612dc17982f9075e0ecc13b428784c20a1a191c2570eb505ee1a3817b0d710c7e00186a4863b09bc41441b5890a0364326852a82d304740e38168828f06d40a3839510b10c6e1d68100862f147410c834a85530c343f4411f8216047c154423d83d206a411e42f789fe1cdc2998535010a204416ec4f902820ffa0ebc51913a9053613781d70746053214ac65311f10a4628e826f0e390a3e17b84dc848f0e0442240fd86ce03f4191423384ce073c119423986120c3419240b1856e02c206ec0fd01b9079e15e89c883bf0674206840f02fe12ba0edc26f0a7903fe22a890481ef0c241a380fe815703e41474093882a264a02bc09301f2012446640058e160c9c385800504de0d5a002c00503ce1c12002ca990dfe001418584f902820b741ff40058dea2a6437f80050df21c2c02b870f015613c40e88513087a1c0413a86930a2a19643328663101a1f242cb862f06ba1bcc10c86d300420a2412c81e70e0a03dc1b78807058d03de02e8175122502ae3498a990dfe13ec37a870b000a015c38786f9048e10f428a86650f9203dc05586b312521bcc0a0826a81ef03dc38586f5000a1be421e85150cca1f2454c86ff0212069c15c81db07461acc49486f3043202ca0edc53f01de077c40940578e16143411c86930df21c2c21e805700321acc087805b067e1454331862f010a25f4328836f073e0f644f48a6d07520de202dc50d09f60b1c15e8101010a0424200832880af143437c8291031a1a4c02b830d0671015e042870b087a0cb400c86b3052a016c09a870b069e076c02b42958e161454332857d0f92043c0f186d303fe2254010823b116e093403c809b018a06d419d42918a1a091e3858239853a0d5a0efc9290de5001600281db03be079c4b4870483cf13fc3854161858e0adc4d740578a2e058438440058dea2a6437f83330da61c2c349831b016e043c0f382b7068e1c0402b826b0de61924513881b0e1e1c2411c830b062e001409542398a2e02142ad86d303ce091c0958027092213ec1948291034e0a5411c426b84321ff202bca990dfe1bd434983330da6079c1a387010e160adc18d810f05061bdc0e8850d087e1c3c28a83af06d619643328663028a1f642e4862f00ae106453487bf05820f6c25e8360848f1c2c1cf838f063e0c744f481e3132e09aa0f3c31b021e02dc385836d12fa0dbc163839f071e27a4123843f0a2a199433187c90c5e0f641d483790e1e1fd449487010de6144c30c833d03ce27321bcc5190a1a021427d81e308e614d42a7436d8e1613e4042826903c60cac29b840f04d505862ad85db02c214ea0d2c23f03490dae369870b087e1a4c37a810f0dee145432c8665101a1f242be836b098224a4379835104321f0c443431b8d66204c3f3430587520ebc16382b705860c1418d436b92be24dc0ff87c286bb0c4c49489210e121acc1a182c3124d0d5e27f870486671c2c193c4fd0e19091e0e8897d073e0e3c12389e881ff07d40fd87e901fe0c9a16ec49507710ac613a835706660ac416e808d07750d061c7886e85670c341b5411982320db2157c8130d9d09ae27f8a4f04461c120d1c35b0645068618883851155067e2ab855282ab09cc197414d810a05520a4c2190e21017624d853e80af0ebc02b83af00b9011e09e84a70446011a022c4d50de201143574101858e14e206ac20f041a081436086ff056a1c5a068c5950c6e0fec08084dc80971e1452480d5044a086436086a101a20e5c398878300961e1421b81d90dfd035606883970e621e140258783086e0e2c37f84fd0f0e09bc29e89f70a7612540d085f9117203c4360404b8f0a0e2c0a6804b149202dc1378343124d012e0a6878501a21e0c1cb86ff0d82012c3a6844f01aa1e24350838d0f0e05240ec873082930e2c10c8149092a09aa06ac78514921e14025874d029a1b8406a82d9034617944048a1c81ab0e2c137878501a21e0c1cb86ff0a7a1cc410c83790e2d012e370878501a21e0c1cb86ff07160534025847b090a067c3c3826f029214e429d8717062a07fc2fc873101aa1e2411880fa80971e14068878308a20e5c37f81bf029a0e2c1c6878704de0abc02586650cc21f242ca84d70962068c3c481e901aa) (q (ReplayFast.packedGroup 6 0x1bac06186db015e13fc21b826d0dcd02be0b881ed14720cf405786ea81871bac22780af83b21a4204fc2c3070e2962013ca3914b20cf404f804502e203843708195065a02bc218815704ce009c375843704d9009e013849b05f221b406140af822e07fc45b8515003a009c24d82f9071e02bc26383fc832b027c022851701c21b84371808502fa1b6c0ca844f08620844375855b093608f20cac33d013e01140b8811701c21b840ff88b70a2a00742ad8027093602bc26383c082fb0c241a389de813f05c407086e1144e08c427e86e3126a1bbc18485e10bca0cf4211880d10120d8c28a84ff0752081c373809f04de0a0428985df053a0aec0428211073e231a0b8c0dd044a28e20b7c0350089055e13e86db0892084422786e704261baa099c9f707f904c6176832081cf0b3c06e4047837e121409940458f7223043dc86f10d5e01143da845102621d040018789008e039c06e8155821e0a6a0a6c0770106224408780dc826316b43d341058602237a073c225029902d60df80eb0bce16542f285c30bc618d42e785b50416000c09c84470906111409483fb016a039c0c288f104be066c09884690bde159c1b885cb054a01e41ba810502dd04ce22988de81bb1b3409980dd032a021436040dd81ba1b3409e825d03c500161c185230a1a05c40fc81a5000a21fa06ec1950d82021436686b70a5e19943e480dd0d6205040f1868f03fe259a06ec2c90d6e03740ca86cd04de0d0c1a786cb086e070c0aa86d1096e14bc32c8661101a165418984d705a21ad20aac0dd04de065436080f903ce125435f830b04de016a07cc2bd0201037616480dd032a1b04409831e81bb065436086b7010a05f4366852f0cca172435881bb055e037436781e30d1e04d413286bb04da10aa06ec6b10376065436080850d9a14bc33287c903c604d406e822b04a203e434740dd832a1b0404286b1043a078c09a80dd00a903e60ca86c1010a1b3429786650b92099408e81610d750376358821d139a1b340ab86d10376065436080850a5e19942e486590c2a074434782650d7607340b080dd00d21b0c07c830503d60e5c0aa8278843b1ad41c28233045608c410e86d0855f05f435b81ff046608ac1648219043a1ad411886d082fb065436086b70d9605f415786b5058a1b3c10c808503c61b340a08132855f080415786b082fb1ac436581950d8201c40be42df83160d320bec6b70d9a1ad4157817d0d9e04cc0ca86c1033a0c741d542af838e1b34228852f0cca17243e481950d8219fc44c88590d1e0d642de82df00421aec136813284bb13f4157423383761b343e9852e82af147410c855b03aa176c29d89f706b6055a0d0c353067a14ec12e8233071606841e1c5010e7908ce1a9833d0a76146428d85f300c101163dc85010f721e2427e804484470d1c50c40458f7201143dd8047107101163dc88c10b5a1e9c3dc82230de20114280874109361b443c4820b037622dc21f845504661d7204bc08b00f2025a111c7b911820f0c3dc82c3105e088c41c434b867a0d2a1e1c8a90f110f062a1888b05f20aea1dfc6ad00061e1a1ddc44111110ee625282d910790ede18a8914876b04f418e840e840b08143bf43b3827a1b9a1d7c33d063f0214104c13b03c5081618f873682fb0814104403384d61ec2002c0330009015e0be805683bf05f40ef42b5856a00121d6ca4100090eae4778004808f011c002422782fa089a11bc2370009027604e8004817f05f405f4349869200121a6c34d00090e664578004872f05f42d5439591c600121c6c17d12710e160be86488707239c002417182e200120b9c17300090dee24c800486f3125c002418b831600121b6c17d0959074e0be81d282f305f40bc417782fa05da01cc03900090dae254800486bb12ac002419183220012114c17d04510d4e2518004863b129c0024215842a001209dc13b000908861108004860706740e742db8036250a149c4fd0f6506e60d781b884d714043c1425d863a0012111c49b0201076e23d84a71272135a0d8c2db0c1d054600c86aa827f01ac34b40e7837e264200cc69701921a4407386a90b52071c00c893300321a4407386a90b5201ac3578695043208fc2148151000a239c09f800504d629e40c580ee82a3032407386a9038e082c45b401980d61abc3478019027d03d6402800481cf01ac357855b01ce1a3c07a835d000903d6064806b0d5e156c0dd80eb0bca202450e869b0a0213fc35086a509360e1c53c83f101d1039e28b822502a1032607386ab005220bc357850d0192154c17881b1052603d2064c22b04ba1aa4111800501ce076c34b81c30d56086434a81ff005220bc357824b0bc2108c54486a1058e040427f81f30d4a027c252849505760bc418580c883b7039c35581db01e9088e0738029105e1abc1cc822309320d4a073c2bd01cd076e0ed81d70079097606080e78d5e00a6014869681830b0c28b80e704ba00f424884c710e6139c50b83030182013c121855484bb1aac1618517129203d20d8ca890d41039e16181b101ce124441e40e78a1a0b0c28b81b101ce0b0c0d882f10576128441e41b18d560b1c09fc5010d4102be0ff86650cc61f24317825303620972019c52303f2218c05781b9009e00cc09f435d89460e62169c2d305ca075219cc30901b70d1c06d413d827a) (ReplayFast.packedGroup 6 0x75628080cc839f00a451b41bd823e042c15d411594a21fd200fc01f037a04520e5c275051106e603f80ec836300d40c140bb806a064405d81f68323039401a804481db06540dc819081bb09d430a87d901da0ac205bc0b70451035e06b80dc8353088406e41a5859a0372018c03101b9067e1d180dc83370e8406e41998a860cda022c559008906562a780448323154c02241838aa201120c0c2fb008905f60f7804482f7133c0224173848201120b8c243008905662638044829f06a402241438ab6011209ec1e90089047e29080448217147c02240f98a16011207bc50d00890396291804481ab145c0224017802e053a05fc20b017d028610180a08183146406040cf87e203e2066c0050e61014e1b782cf00a614aa060c49514c502f626d84d705e612143ad40a1845e0282059c2bf05fd01fe178804480ef0c2446b404b873e0eb201ec2bd0089005621880cf007a0054355843109f206741f8808504c605f401f8267032e0ca41b784930f6e1cf408e8345041a178c2f4866b0c5e14ac1ee847b05d6212c208403d8f6201dc07b4015886208dc1ca826704c5001e0e1824b045a03ac0e5839b064211fc0594005802a0e2c0038045017a00f411f82b5042a001201ec7851492012c38b80bd0716001c022855b00fe07fc101803d01b901fe370878504d6071c00a843f018201fa05ec785002a1b8421f807f037602f4060c93b0d4102f61c581ff041602f406e4081886e22ea03fc007008a012c15e83a6807b02041cc4015871606740e78014806f085c06e4015800e011401b8015007a1e1a00ac74d006e1e14003804507160304066826b0dc21a843c2844f021619943e4838b01aa226403f80e50b92071c010895f0b02253c0cc8014821714543c240cd84260b4c13e40378dc21e141c5803704ae292201bc74d02161e1450e86610b2a198c31786650b921f2422a80c1000e01140f4826b05e6071c46f847b00960cc408f80eb090e03740668159006e06041b7824b0bae0f5a08fc04b06620e2c0ce813d076a0cf40c1410b8f0a001c02284b103520ccc13540cd8f0a287433085950cc6165c22a838b033a001c02281e907ee050c06681b704d609cc179833311be0a1c0cd84670bde17b426140f5844a0372060c785071609bc52440b384a6042c1d88859023e0c842c2893080ef10ec181403d857a012a01ac23f0089001e01a86e1000e049200cc019026a078c03b89c7126e030200cc26502be006c060400b8042224404d806f0675001e3c380f50e2e086405e878701ea1c5c02580010a86001c19b800b01ba082c00c8226801708641a482b5007a0c540b980b2800f03d438b87870432012c014849b0a8600640008141017a078c06e80070016045c28a84110cca138c3e48a55032103d600081ed00d61b843c387170462150c025801901ea1fec0b840f58e2e080c06e820103fe03d20b8c24b0712071c42e416f854e0ab4246403f81620adc133845d10da0aec04484f9007d055e1a38309039a01a40fa81fb0752021c1ed809b05d60a82095c2e5008904965358a7081bf037c06e40c183620bf200cc0c100321cf2090c17b00d903e61bc83aa81ef1d6422987b081e714a406140c1818210fc22a801906061caa060c01908961cda048c39301b9006602284310002115421f844b08a200640488753008a0004527803981821e840e88039010a09a443d4039805203041828a0b007209e428c8273065e186c3fb87c90cee248438e8071043e06ec07580dc8073282c01480c1057609a41cf82d701de1c744908a270cf603743e4892d007103c6185851b053d0246022800108a210fc22a819d0122073c3ab4091808a05bc000843f033a073c21f84550645019e014875a80a7083c06e4019808a006402980350f2101861c880dc80a70114000843f089600643c584510f1a115410d874e80330114000843f08a2112c22a805300c2006412b88608033000421f8451048a03cc001801880c3074402280c10ea61e841848029068e0a6403480f701220d94005834080a70114000844b00a613f43d24053808a000421f843100a601840fa827e80c30114000845509fa1d6a029c00100a603ca01fc2e110f900be1df873e805300fc1618045015e055c06482c300520c5428d853d01e20374065803f070e07fc02280f90e6e1c7411889290bc2108c40681f302420d8a014c029005e282c09582c70586150403381a1044a074c0248124805f00a401f8a0b058604ac163831b05c60c64017830d07a2012402181d300c100a6161803f008a282c095831b05c613b405782c7005210c42a081710342089401380dd03fe251c52e412b807e01140b8812b018105c6161803f008a0e1c16380af02af1404025412b807e03e602284ff015d0306054873680b710d421f86e6807f016c01f82d90255016e250803f80b6030428b82c305760bc418a803f01f1016e060805b05e20e9402d82cb025503e6286819e80b7016c07c812e80b7016c00180c880b70304161805b0782012a02dc5170586075406084a10576145c025830b00b503e6060851705860d3c1dc83b68183145c24880f90586012c0608003078503860dd838d0e75030e51b873c815f000439e40838106037204fc8f701b9009e37686d70daa0384370802714720b1c04f8a39067a07b40b880e10dc2)))) (q (q (ReplayFast.packedGroup 6 0x6fc0ce875b017a008433484b1014a057203ec969000101d6000819d01ca01b2033c3f700010136037804c8003000407780ae80c70724147406180ce1d5a024c1ff063d00e6043809500f900ce08280b680570c24111401b8702083c29540198336018415d40118a0a0332000c00109fe1bb400084ff01ae044c06a804900021cf4001811d019a004406887b1003200ac18488d70036042429c401b81aa0c2407b80d10f62018c10c89450036124c0ac81830456026406d8758805703dc06a8049018e008e07b80d5092602440ac81710305006606a873d023a000c066803301a2006c3d8806304322514105813903761a2c3a280190456026412487590bc6179406f81210b9e169c23d88670f1e06240c283550056059c0b280a880370cf404e401181ae1cf4024811d0226000422381c7019604e4241801b041603ac1f385e3002218d405a825507f5006e39e8483088e071c09c802309aa000c06680d501ea067c29f875901ee00e400d8201128a00d403a805b80b6273200dc483088e071c09c8023023a000c00d407581ea00d44708075139a0e5c05540cb81ae044c39e8003075e0332063c53910ce1244063409181aa124c0d18159032900ce07a80d501a2032c29d8091033e219c0194019827a006206fc14f039a05cc50b81d309cd035e0a8811281a3050c3d840c7834e1fba016c02109de03fa00dc9a51162178c00d85cf0c6a06241fd81290b0e00b202ac11d0f9215f402a40a38652031c06b407581ca00dc0fb407385c20c3c4f24051810607a2025c0370e49012602480ef0dd9012600084ff01be04bc03980c9021e04940008311025a082c068812d01921edc0818317128a035408080f70622000426a804b00a211b413d80ed009206b40d7812b031d0146345874503ce01443c7404b89aa03540808317128a0b1c345874506220004159878f00a211b41b6883f00ea012c3ac40758906082c0dd8139021e260404c889d0b8208b42e788f1030a05941a840518906111c10581bb027203dc0878173030608ac0b882490132013c2f180510b9e18d40c2812907f605940b181670ace028c1a8807900e904b63db80d5007a0d2a068c9f50906111c0dd813907ce094c00d802101a2179a08ac02109de048a082c4b10175040e01487b081fb13f406440fb82f605ca06fc00109fe037c21340c981921ab2077c4ff0001037e06a803d034a032e07a853c817703940d840738a06000202dc0fd01750006000873680970adc042832a80470bcc14a40018f46049403986a5021e008c025820b0dce28ec2f28809143a1d4c000878b002f021446340018d4a1b9c039810f0096082c51d85e5101228742f086150846000407b80230e861454527805b11d203540a781430306032c0ca822b0e3a0ea40f88165002d008e01182c7149d008e373807306de012c08b8a550bd218bc27e87a500020cd41ec80d501ee23a402d83a90286008a039c7a309fa1b9c02587a30376081435280df0f4a000406a80f5033e03dc0f1853f0a7a04d401e8143023a1e8447483f90b8a0ba411587530e3a07dc47089cd00720e5c4fc405590ea002a025c7a309fa081404280730f4a000405c87a1067a03543d186a5040a043c02581e30766206c1fc820304561c741c180550a4e0b7a039c7a500020cf406a80df00e614fc0cf820481bf020c10240738f4a0d741bd82bb067a0814039887a8173050c0d040a9812e0d7a047c111022a1452035c08f0ade09d40a2812d02b501a622e82670729008e0a78194803b070c08287748033053c0c1400d83fa010c173400988a21bba000c0230032003403480a9010603d40cf800100d603bc05c81e3061601c4505801d0886145433287c904a2040c00480de80d702a400080fb00d61f7207dc08301ea00a422185150cca1f24104801d049608040fa406b928a03ec035813e81f700042f28809031501ae054808301ea0e24100820880d3003400c802301520004034815713ce01ac19e85150cca1f242be80fb029a082207dc713126a080c01480fb0ead01ae00089e700d501a6034815794b20002034c00d003200044f3806900d71fec183406980e202a2006c019004602a404280690456055c03582190a3a07dc4e680a903c604ec006887b05ce01240bc88e10a76077400081610cca062e27f8a1d0dcd058608780010f92295452c4157846207d4000414d829a01aa034c231045602a400081f501ea020c0f1819f0a3a07dc077818b11c202e41cb84f30612015c0f54039833e020c46340198046000427f80a903f61b9c0fc8659101a000403586650afa198c31781610072016c260811d03321e842e487c90d1201a4054830512421fd41ed82c105220dbc29f8353037618f411a8018807304740cc87a1015207340ab80388333000426a83f9033208ac118829115161c720b0c0a9010a05820fdc3390f1507e6373800101521454218845100b60ce401cc0390f1501a6035800103fe086419e80f5004e043c0dd8a550bc21794406880909fe1c74034802911d220d2034c363075208c40548001109214543c5805b00d107d627f871c83e7020c0d482088033047441a81ff003107be038872483db00dc0f141e9856e039c4d74005800600120b9c0f702e6060a0f3c12b01f206520ecc12b01f20aa20d8c0f7036100fe01f80290225) (ReplayFast.packedGroup 6 0x1bba01ac0030f9215f42e4824904560452016c0030042005c13a843d0d1a00b428a81470cc60d642cb85f103960a2c15f80c6804f009c27e81510d59009e01a801709fa00e402180450dd600243778027028601a2022c3770005010e04f8002807301241d7803509fa00e43ad8003002e10f428a86650f92045c12688b7032617242be86590fb213f43a3868d0dde00844e3895f018a026c03c82850b3a01aa01cc3af006a005c27e811700021ecc02481e1002d00d601a84fd009e1ab200cc0030106024401580cb032e029c0848113003100d600181f30106005c08e804f09fa00b43ad80390f6610dc03e88ba805b000c00b8009087a145433287c90afa172402181ff02a6078c09a86ef01ee00d40164043802e28ec37740398106024406581090b3201144d74025828603aa00cc0190651005e39e81d5002e1cf40128a36806304ec04880b1056e04ac0428979015100960048827004a046401884d50e7a01dc06a80f700ea0aea00bc73d03aa000c34b873d006210dc28a86630c5e19942be8009008e044436b804301ee016c1848017031a1cac44a80210072026a02dc00301ee1cf421b85150cb619ac086873f02320444331862f06fe19942be84d50d061ca439987bf012e01743888149006a016a02ec00310121964235807e8087010c39e4047809e030a006c003001203b427a800c80631cf40ea80310e7a002402e8a368067011c0018009010a0eec01981e280bb1cec08c856b01d61db40ac80fb017605dc06040578506032c0488361014a04d416d40318e76002407980b90e7d002600180af027e017401880610012043c105808100061bac070843f10690026030803100ba04fc057873b0dae0344070873f00ae075400180af086e12dc03b812f0012193c0588809143a1caa03bc11902020bdc1924061800600c402e813f00c2001408783af00ee034437781c704b607ba03bc3af052602ba030c0af03aa02bc021c3af146d00c609f80af00620184002804f00ee034404786ef00a2010a03bc13f00ba02bc0308005009e0a4a030c0af01a21cfc0ea804f81ea013a02ec0af03aa000c26a813f015e0174014803f00ee084428a86650f9215f42e480d100c201b4010814d00f624b40dd872502be04d41b4808680f704fc0f98209125201ea043c08303d901de05781cf00bb000c05780d100ee021c04781190112025402e8027013f10fc19a40958006021c03b80d1027e023c044820b012a02bc08e836f073e0e3c15d809d08ca03a41088515066a22dc33286630d021b6436d81b303821f243178a33138204c41ee408f800602bc09f811d0dde10fc19a81bb010620d403ec1ff00f9021e09f80d100ee02bc09d81f300020ebc3ad86ef143a19943e4857d1252053403d81e280ef034409f80af0e7e046436b8089010e000c057843f02320dbc3b6808f013a01dc3994089823203d40cf805c810f017417b80ea80ff0a8c0c3856e80eb000c15c81b880db1bac01486ee80d304644c781250265019617a811a80af000c21b84b70222145432c86650cc215f42ca88dd04ee136a027c08300f9012e06d8492802f0c2400b802b01f20d1c2c9404582260ca2003c32909f20c2c09680cf017a0aea001c007008a1e1439e80030d55011600381d4806304ec0d4809e804b046405a839c801b047c0544007801a001a004c0b50011001e003874509fa1d1a003c007001b041400680b501aa03c415d400d8232048409e400981aa0aea003c007020a074439f802500da003404480450f661bbc3db875b00121ab450e81550cca198c33085c90b2e16540438030808b04ec06b40258e7e1edc03487b301121bbc012813f0087071c3ad80090b8a28740aa81350cca020c3e481e3125a012a012c13b0dde1d6c39f87b70d5a07cc50e810f0cca206c2be81ff029a078a006c105023e0d5a003c0d100da022404284fd0d161cf437686ab002a1ec43ac84b5038e008401280070062003408780d2804b0744082813b03e6040c007c38102d10036018810503a201fc04481e3016e039403a8035053e0484055800d02fa269c0c8818105cd003615d805705aa093c0078179001a0092018c037008e02ac08281d10106039c08584f7011208e413e804301fe00c4094817d036e052c0f2804f03020112021c0ab001e009403280430145042e0558328820701fc06bc0a901ae042c09080da815302ac15d80bd0151034627e80ae806f020c01b4069820a040c055804701a100060348000827b0d9c00040cf819e0002033c06702dd03060608000802b0054000413989ca0002097c1db000104b61d58000825705ac000412983be0002092c1d70001048616e8000823309bc000405d80ba0002058c0b10001044e14b8000821321b400040e981d20002082c19d0001040e0bf8000814f029c00040ff915a0002077c7f3000103ae1c3800081bf23ac00040db8bbe000206bc3790001035624a800081a3103400040cb88ba0002063c06704c102f61b58000816b129400040ab84e20002054c40f000102962088000813b0fc40004099864e000204ac49b000102461338000808f0504000400785e6011c0da865507020df41b987c90ba2001c4a28037806e01f2044c26d000101b6000813d033a05fc0a78089037a06ac036826d04f901fe08f807f061e0c2c08c40878002)) (q (ReplayFast.packedGroup 5 0x43c01a88cf116218fc32a808d011604dc0938063007500460018009004e002c3ac8007031a07643c7800d001e13540ba8021087200042428017038609d43a2820d01ce042c089832b04b20a2414685f50bee0bbc06e89d2801f02140018009004e002c3ac8007031a07643c78529001a03dc00b8001037627d43d8820d001e043c01a863f0065003e003802701ce003c09c81210215003e00380e70616042a006c0270dd9002e01380170002001c01f8051056e1ec405f84850bc619ac029816c800f001c006800b005d003600b8007000a0542005c011000f009c35580030002009c00b8745000e082c00587590dda02b40dd800d0f6e003c3d887750bca179c2e185d30b2a048c0498668801f0464013800902860094249809d01ee261c011400d8006008400b80010376082c08e8381068a233c45885e50bd204dc2d385c30c5e007c44a80e300be01bc009400b802e0004003820b004e024400587b10eea178c335810d0f6e021408c8027001221ec07780f70242012c194400b8006024400380270e8a005c08e800109aa032c08480850056065c3c786ed014e0054089832909261edc1a285e30bca17a433585c30c5e006c12387bf08f612042458056800f000c00b8001004e013c003800b0f6e1ec43ac84b5090a10e400e400b8006009c00b804f0f6e000400387b1090a070c04187450d1600ac3c786ed002a0d1402c85e10bce0dcc30a859501b220841ea89b2800f000c00b8027009e1edc25a87450d160474188800100321d6437680ad03760d1401085e51162233c2d38137009a271a000c001002e009c3558005010a002c0958073000d002e01386ab002e02ac00240018002002c196833f004e1d6437680170d5600140f983af0f6e12d400787b10132021405589790259002e0018017004e1aac00283af0f6e12d40f986ed00e225140008759028e0e04087800d0bc217942f484230b4e18bc0508065001500360018027002e1aac00283af0f6e1bb40008759096a01c44a2814703e6003c1c0868b001208ec083805505560104319866f0c4219144d5852b00ce0ef2000c027002e1aac00283af0f6e07cc1c086ed096a04ec000809106621ec409588030bc617a4335862f0a5626ac23d83a901be0032013c1d5005a009c07e402d800613f400b802d0062082c0878027006e01b421f88be806f000c21b81548063000c00b8027005a043c0048031075e13f43ad868d031a07643c886ef00e21c9410180031036008413a843d0a2a20d40a386650cc607143e4859710ea072c059828a805b005c01383110106039c0f98051006e013c11c815309fa1d6c3928791005a) (q (ReplayFast.packedGroup 1 0xa408080ef01ee01d2000c0270d560214001802700161d6400784390002121400b81c30012001c0c681d90f1e09d43a2868b041a003401080f70022) (ReplayFast.packedGroup 0 0x8007002e00140668505019100060038001004e00243db8119007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462676 : (runProg 6 (evenMask 217) (s2462676,get4 s2462676 0) p2462676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  intro h44 h58 h64 h66 h90 h91 h92
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2462676 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1502,Z2573,Z3661⟩,⟨(R u90 (R u66 Z483 66) 90),(R (R Z1817 u67 67) u97 97),Z2762,(R Z3899 u84 84)⟩,⟨(R u71 Z751 71),Z2049,(R u58 (R u57 Z2949 57) 58),Z4009⟩,⟨Z1094,Z2345,Z3359,Z4135⟩⟩,⟨⟨Z161,(R u90 Z1543 90),Z2627,Z3754⟩,⟨Z602,Z1869,Z2793,(R Z3951 u76 76)⟩,⟨Z788,Z2158,(R u121 Z3143 121),Z4061⟩,⟨(R u71 Z1158 71),Z2373,Z3430,Z4154⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u91 Z1597 91),Z2657,Z3805⟩,⟨Z674,(R u37 Z1907 37),Z2824,Z3971⟩,⟨(R u90 (R u66 Z910 66) 90),Z2221,(R Z3210 u122 122),(R Z4078 u96 96)⟩,⟨Z1196,Z2414,Z3509,Z1196⟩⟩,⟨⟨Z360,(R Z1737 u2 2),(R (R Z2698 u84 84) u124 124),Z3862⟩,⟨Z705,(R u37 (R u7 Z1974 7) 37),Z2902,(R Z3990 u84 84)⟩,⟨Z1023,(R u101 Z2311 101),Z3304,Z4115⟩,⟨(R u90 Z1331 90),Z2463,Z3614,(R u90 Z1331 90)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z1510,(R Z2588 u122 122),Z3689⟩,⟨Z494,(R Z1842 u44 44),Z2772,Z3927⟩,⟨Z764,(R u121 Z2093 121),(R u121 Z3036 121),Z4013⟩,⟨Z1102,Z2354,Z3382,Z4139⟩⟩,⟨⟨Z261,(R Z1550 u96 96),Z2643,Z3759⟩,⟨(R Z625 u5 5),(R u37 Z1879 37),Z2798,(R Z3956 u76 76)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z2168 u122 122),Z3158,(R Z4065 u96 96)⟩,⟨(R u71 Z1171 71),Z2382,Z3436,Z4158⟩⟩,⟨⟨(R u71 Z330 71),(R Z1627 u28 28),Z2661,Z3823⟩,⟨Z682,(R u101 Z1932 101),Z2837,Z3975⟩,⟨(R Z943 u27 27),Z2254,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4103⟩,⟨Z1201,Z2427,Z3515,Z1201⟩⟩,⟨⟨(R u71 Z369 71),(R u66 Z1753 66),(R u37 Z2716 37),Z3868⟩,⟨(R u7 Z719 7),(R u101 (R u71 Z2000 71) 101),Z2908,(R Z3994 u84 84)⟩,⟨Z1034,(R u101 Z2320 101),Z3318,Z4123⟩,⟨(R u92 (R u91 Z1375 91) 92),Z2484,Z3618,(R u92 (R u91 Z1375 91) 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1520,(R Z2593 u122 122),Z3708⟩,⟨(R u91 Z538 91),Z1846,Z2781,(R (R Z3940 u76 76) u84 84)⟩,⟨Z771,Z2117,(R u121 (R u91 Z3040 91) 121),(R Z4050 u96 96)⟩,⟨Z1128,Z2362,Z3388,Z4145⟩⟩,⟨⟨(R u66 Z284 66),Z1557,Z2647,Z3763⟩,⟨(R (R Z646 u69 69) u73 73),(R u101 Z1889 101),Z2806,(R Z3960 u84 84)⟩,⟨(R u1 Z823 1),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3193,(R Z4070 u96 96)⟩,⟨Z1182,Z2389,Z3445,(R Z4162 u124 124)⟩⟩,⟨⟨Z334,(R (R Z1631 u28 28) u64 64),Z2665,Z3829⟩,⟨Z694,(R u101 Z1938 101),Z2855,Z3979⟩,⟨Z982,(R (R Z2274 u76 76) u124 124),Z3259,Z4107⟩,⟨Z1224,Z2434,Z3534,Z1224⟩⟩,⟨⟨(R u1 Z392 1),(R u66 Z1758 66),(R u101 Z2736 101),Z3880⟩,⟨(R u7 Z725 7),Z2025,(R u121 Z2936 121),(R Z3998 u84 84)⟩,⟨Z1051,Z2330,Z3323,(R Z4127 u124 124)⟩,⟨(R (R Z1469 u25 25) u61 61),(R u121 Z2519 121),Z3635,(R (R Z1469 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨Z141,(R u90 Z1533 90),(R (R Z2616 u49 49) u59 59),Z3722⟩,⟨(R (R Z570 u28 28) u44 44),Z1865,Z2788,(R Z3946 u76 76)⟩,⟨Z775,Z2145,(R u121 Z3136 121),Z4057⟩,⟨(R u7 Z1146 7),Z2368,Z3417,(R Z4150 u124 124)⟩⟩,⟨⟨Z293,(R Z1579 u27 27),Z2653,Z3784⟩,⟨Z657,(R u101 Z1901 101),Z2813,Z3966⟩,⟨Z877,Z2217,(R Z3205 u122 122),(R Z4074 u96 96)⟩,⟨Z1191,Z2404,Z3458,(R Z4166 u124 124)⟩⟩,⟨⟨(R u7 Z340 7),Z1712,Z2676,Z3858⟩,⟨Z701,Z1958,(R Z2883 u64 64),(R Z3985 u84 84)⟩,⟨(R Z992 u28 28),(R u37 Z2291 37),Z3263,(R Z4111 u124 124)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z2458 u44 44) u64 64),Z3599,(R (R Z1234 u84 84) u96 96)⟩⟩,⟨⟨Z441,Z1788,Z2748,Z3885⟩,⟨(R u71 Z742 71),Z2031,(R u121 Z2942 121),Z4005⟩,⟨(R (R Z1072 u69 69) u81 81),Z2340,Z3333,Z4131⟩,⟨(R Z1496 u89 89),Z2560,Z3654,(R Z1496 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z1503,Z2574,Z3663⟩,⟨(R u90 Z485 90),Z1818,Z2766,(R Z3909 u96 96)⟩,⟨Z758,Z2051,(R u58 (R u57 Z2951 57) 58),Z4010⟩,⟨Z1097,Z2347,Z3372,Z4136⟩⟩,⟨⟨(R Z164 u2 2),(R u90 Z1544 90),Z2639,Z3756⟩,⟨Z605,Z1870,Z2794,(R Z3953 u76 76)⟩,⟨Z799,(R Z2164 u122 122),(R u121 Z3144 121),(R Z4062 u124 124)⟩,⟨(R u71 Z1163 71),Z2374,Z3432,(R Z4155 u124 124)⟩⟩,⟨⟨(R u71 Z320 71),(R u91 Z1598 91),Z2658,Z3809⟩,⟨Z675,(R u37 Z1908 37),Z2832,Z3972⟩,⟨Z917,Z2222,Z3211,Z4091⟩,⟨Z1197,Z2418,Z3510,Z1197⟩⟩,⟨⟨(R u71 Z362 71),Z1749,(R (R Z2699 u84 84) u124 124),Z3863⟩,⟨(R u7 Z710 7),(R u101 (R u71 Z1988 71) 101),Z2903,(R Z3991 u84 84)⟩,⟨Z1025,(R u101 Z2313 101),(R (R Z3315 u96 96) u124 124),Z4119⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2467,Z3615,(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1514,(R Z2589 u122 122),Z3690⟩,⟨Z497,(R Z1843 u44 44),Z2773,(R Z3933 u124 124)⟩,⟨Z768,(R u121 Z2096 121),(R u121 Z3037 121),(R Z4014 u124 124)⟩,⟨Z1109,Z2356,Z3384,Z4141⟩⟩,⟨⟨Z267,Z1553,Z2644,Z3760⟩,⟨Z628,(R u37 Z1880 37),Z2799,(R (R Z3957 u76 76) u124 124)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z2169 u122 122),(R (R Z3182 u61 61) u64 64),(R Z4067 u96 96)⟩,⟨(R u71 Z1172 71),Z2383,Z3437,(R Z4159 u124 124)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1628 u28 28) u64 64),Z2662,Z3826⟩,⟨Z685,(R u101 Z1933 101),Z2841,Z3976⟩,⟨(R u91 Z961 91),Z2260,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4104⟩,⟨Z1202,Z2430,Z3517,Z1202⟩⟩,⟨⟨(R u71 Z370 71),(R u66 Z1754 66),(R (R Z2722 u49 49) u61 61),Z3874⟩,⟨(R u7 Z720 7),Z2011,Z2909,(R Z3995 u84 84)⟩,⟨Z1041,(R u101 Z2322 101),Z3319,Z4124⟩,⟨(R u91 (R Z1393 u89 89) 91),Z2485,Z3619,(R u91 (R Z1393 u89 89) 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1525 u26 26),Z2594,Z3715⟩,⟨(R (R (R Z541 u67 67) u73 73) u76 76),Z1849,Z2783,(R Z3941 u76 76)⟩,⟨Z772,Z2135,(R u121 (R u91 Z3041 91) 121),Z4053⟩,⟨(R u7 Z1137 7),Z2365,Z3390,Z4147⟩⟩,⟨⟨(R u66 Z285 66),Z1562,Z2648,Z3764⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 Z1892 101),Z2807,Z3961⟩,⟨(R (R Z833 u25 25) u49 49),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3199,(R Z4071 u96 96)⟩,⟨Z1184,Z2392,Z3446,Z4163⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1632 u28 28) u64 64),Z2666,Z3830⟩,⟨Z696,(R u101 Z1939 101),Z2856,(R Z3980 u84 84)⟩,⟨Z986,(R (R Z2275 u76 76) u124 124),Z3260,Z4108⟩,⟨(R (R Z1229 u84 84) u96 96),Z2435,Z3536,(R (R Z1229 u84 84) u96 96)⟩⟩,⟨⟨(R u1 Z398 1),Z1765,(R u101 Z2738 101),Z3881⟩,⟨(R u71 Z733 71),Z2028,(R u121 Z2937 121),Z4001⟩,⟨Z1058,Z2332,Z3325,Z4128⟩,⟨(R (R Z1470 u25 25) u61 61),(R u121 Z2525 121),Z3651,(R (R Z1470 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨Z158,Z1534,(R (R Z2618 u49 49) u59 59),Z3724⟩,⟨(R (R Z571 u28 28) u44 44),Z1866,Z2790,(R Z3948 u76 76)⟩,⟨Z776,Z2148,(R u121 Z3137 121),Z4058⟩,⟨(R u7 Z1148 7),Z2369,Z3424,Z4151⟩⟩,⟨⟨(R u7 Z306 7),(R u91 Z1590 91),Z2654,Z3787⟩,⟨Z659,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2815,Z3968⟩,⟨(R u90 (R u66 Z907 66) 90),Z2218,(R Z3206 u122 122),(R Z4075 u96 96)⟩,⟨Z1193,Z2406,Z3477,Z4167⟩⟩,⟨⟨(R u7 Z341 7),Z1726,Z2679,Z3859⟩,⟨Z702,(R u37 (R u7 Z1962 7) 37),(R Z2884 u64 64),(R Z3987 u84 84)⟩,⟨(R Z994 u28 28),(R u101 Z2304 101),Z3292,Z4112⟩,⟨(R u92 (R u90 Z1325 90) 92),(R (R Z2460 u44 44) u64 64),Z3602,(R u92 (R u90 Z1325 90) 92)⟩⟩,⟨⟨Z444,Z1799,Z2753,Z3886⟩,⟨(R u71 Z745 71),Z2033,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4006⟩,⟨(R (R Z1075 u69 69) u81 81),Z2342,Z3335,Z4132⟩,⟨(R Z1498 u89 89),(R Z2564 u49 49),Z3656,(R Z1498 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z1504,Z2579,Z3665⟩,⟨(R u90 (R u66 Z486 66) 90),Z1831,Z2768,Z3918⟩,⟨Z759,Z2054,(R u58 (R u57 Z2952 57) 58),Z4011⟩,⟨Z1098,Z2348,Z3373,(R Z4137 u124 124)⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R u90 Z1545 90),Z2641,Z3757⟩,⟨Z609,(R u37 Z1873 37),Z2796,(R Z3954 u76 76)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z2166 u122 122),(R u121 Z3149 121),Z4063⟩,⟨(R u71 Z1167 71),Z2375,Z3433,Z4156⟩⟩,⟨⟨(R u71 Z321 71),Z1608,Z2659,Z3816⟩,⟨Z676,(R u37 Z1909 37),Z2833,Z3973⟩,⟨Z921,Z2250,Z3231,(R Z4097 u124 124)⟩,⟨Z1199,Z2420,Z3512,Z1199⟩⟩,⟨⟨(R u71 Z365 71),Z1750,Z2700,Z3864⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z1997 71) 101),Z2906,(R Z3992 u84 84)⟩,⟨Z1028,(R u101 Z2316 101),(R (R Z3316 u96 96) u124 124),Z4120⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2482,Z3616,(R u92 (R u91 Z1372 91) 92)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z1515,(R Z2591 u122 122),Z3691⟩,⟨Z500,(R Z1844 u44 44),Z2776,Z3935⟩,⟨Z769,(R u121 Z2102 121),(R u121 (R u91 Z3038 91) 121),Z4015⟩,⟨Z1124,Z2358,Z3385,Z4143⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z1555,Z2645,Z3761⟩,⟨Z635,(R u37 Z1885 37),Z2802,(R Z3958 u76 76)⟩,⟨(R u1 Z814 1),Z2170,Z3186,(R Z4068 u96 96)⟩,⟨(R u71 Z1174 71),Z2385,Z3439,Z4160⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1629 u28 28) u64 64),Z2663,Z3827⟩,⟨Z686,(R u101 Z1936 101),Z2843,(R Z3977 u124 124)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R Z2272 u76 76) u124 124),(R (R Z3236 u59 59) u64 64),Z4105⟩,⟨Z1205,Z2432,Z3524,Z1205⟩⟩,⟨⟨Z386,Z1755,(R u101 Z2729 101),Z3875⟩,⟨(R u7 Z722 7),Z2022,Z2911,(R (R Z3996 u84 84) u124 124)⟩,⟨(R Z1046 u5 5),Z2325,Z3321,Z4125⟩,⟨Z1447,Z2487,Z3620,Z1447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u90 Z1531 90),Z2613,Z3716⟩,⟨Z547,Z1858,Z2784,(R Z3944 u76 76)⟩,⟨Z773,(R (R Z2139 u41 41) u44 44),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4055⟩,⟨(R u7 Z1139 7),Z2366,Z3397,Z4148⟩⟩,⟨⟨Z287,Z1563,Z2649,Z3776⟩,⟨(R (R Z651 u69 69) u73 73),(R u101 Z1895 101),Z2808,Z3964⟩,⟨Z864,(R (R Z2195 u44 44) u59 59),Z3200,(R Z4072 u96 96)⟩,⟨Z1187,Z2394,Z3452,Z4164⟩⟩,⟨⟨(R u7 Z338 7),(R u37 (R u1 Z1666 1) 37),Z2667,Z3832⟩,⟨Z699,(R u101 Z1941 101),Z2859,(R Z3983 u84 84)⟩,⟨Z989,Z2276,Z3261,Z4109⟩,⟨(R (R Z1230 u84 84) u96 96),Z2437,Z3545,(R (R Z1230 u84 84) u96 96)⟩⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z1773,(R u101 Z2742 101),Z3882⟩,⟨(R u71 Z736 71),Z2029,(R u121 Z2939 121),(R Z4002 u96 96)⟩,⟨Z1064,Z2333,Z3327,Z4129⟩,⟨Z1475,(R (R Z2537 u81 81) u97 97),Z3652,Z1475⟩⟩⟩,⟨⟨⟨Z159,Z1535,(R Z2619 u59 59),Z3743⟩,⟨(R (R Z572 u28 28) u44 44),Z1867,Z2791,(R Z3949 u76 76)⟩,⟨Z777,Z2154,(R u121 Z3138 121),Z4059⟩,⟨(R u7 Z1149 7),Z2371,Z3425,Z4152⟩⟩,⟨⟨(R u7 Z315 7),(R u91 Z1591 91),Z2655,Z3791⟩,⟨Z670,Z1905,Z2817,Z3969⟩,⟨(R u90 Z908 90),Z2219,(R Z3207 u122 122),(R (R Z4076 u96 96) u124 124)⟩,⟨Z1194,Z2408,Z3501,Z1194⟩⟩,⟨⟨(R u7 Z342 7),Z1729,Z2685,Z3860⟩,⟨Z703,(R u37 (R u7 Z1971 7) 37),(R Z2885 u64 64),(R Z3988 u84 84)⟩,⟨(R Z995 u28 28),(R u101 Z2307 101),Z3293,Z4113⟩,⟨(R u92 (R u90 Z1326 90) 92),(R (R Z2461 u44 44) u64 64),Z3610,(R u92 (R u90 Z1326 90) 92)⟩⟩,⟨⟨Z453,(R (R Z1813 u67 67) u97 97),Z2754,(R Z3895 u76 76)⟩,⟨(R u71 Z746 71),Z2034,(R u58 (R u57 Z2947 57) 58),Z4007⟩,⟨Z1076,Z2343,Z3339,Z4133⟩,⟨(R Z1499 u89 89),Z2568,Z3658,(R Z1499 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z1508,Z2586,Z3670⟩,⟨Z493,(R Z1839 u44 44),Z2769,Z3921⟩,⟨Z761,Z2059,(R u58 (R u57 Z2954 57) 58),Z4012⟩,⟨Z1100,Z2349,Z3375,Z4138⟩⟩,⟨⟨Z247,Z1546,Z2642,Z3758⟩,⟨(R Z621 u5 5),(R u37 Z1875 37),Z2797,(R Z3955 u76 76)⟩,⟨(R (R Z807 u76 76) u96 96),(R Z2167 u122 122),(R u121 Z3150 121),Z4064⟩,⟨(R u71 Z1169 71),Z2377,Z3434,Z4157⟩⟩,⟨⟨(R u71 Z322 71),Z1609,Z2660,Z3818⟩,⟨Z678,(R u37 Z1912 37),Z2834,Z3974⟩,⟨Z924,Z2251,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4099⟩,⟨Z1200,Z2424,Z3514,Z1200⟩⟩,⟨⟨(R u71 Z368 71),Z1752,(R u37 Z2703 37),Z3866⟩,⟨(R u7 Z716 7),(R u101 (R u71 Z1999 71) 101),Z2907,(R Z3993 u84 84)⟩,⟨Z1032,(R u101 Z2317 101),Z3317,Z4121⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2483,Z3617,(R u92 (R u91 Z1373 91) 92)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),Z1516,(R Z2592 u122 122),Z3696⟩,⟨(R Z519 u27 27),Z1845,Z2780,(R Z3939 u76 76)⟩,⟨Z770,(R (R Z2112 u73 73) u97 97),(R u121 Z3039 121),Z4016⟩,⟨Z1126,Z2361,Z3386,(R Z4144 u124 124)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1556,Z2646,Z3762⟩,⟨Z641,(R u37 (R Z1888 u5 5) 37),Z2803,(R Z3959 u76 76)⟩,⟨(R u1 Z817 1),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3187,(R Z4069 u96 96)⟩,⟨(R u71 Z1175 71),Z2388,Z3443,Z4161⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z1630 u64 64),Z2664,Z3828⟩,⟨Z693,(R u101 Z1937 101),Z2847,Z3978⟩,⟨Z973,(R (R Z2273 u76 76) u124 124),Z3258,Z4106⟩,⟨Z1212,Z2433,Z3528,Z1212⟩⟩,⟨⟨(R u1 Z389 1),(R u66 Z1757 66),(R u101 Z2732 101),Z3879⟩,⟨(R u7 Z723 7),Z2023,(R u121 Z2935 121),(R Z3997 u84 84)⟩,⟨(R Z1049 u5 5),Z2329,Z3322,(R Z4126 u124 124)⟩,⟨Z1461,(R u121 Z2516 121),Z3632,Z1461⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u90 Z1532 90),(R (R Z2615 u49 49) u59 59),Z3719⟩,⟨(R (R Z569 u28 28) u44 44),Z1864,Z2786,(R (R Z3945 u76 76) u96 96)⟩,⟨Z774,Z2144,(R u121 Z3132 121),Z4056⟩,⟨(R u7 Z1145 7),Z2367,Z3403,Z4149⟩⟩,⟨⟨Z288,Z1568,Z2652,Z3780⟩,⟨Z652,(R u101 Z1896 101),Z2811,(R Z3965 u96 96)⟩,⟨Z865,Z2200,Z3204,(R Z4073 u96 96)⟩,⟨Z1189,Z2401,Z3454,(R Z4165 u124 124)⟩⟩,⟨⟨(R u7 Z339 7),(R u37 (R u1 Z1672 1) 37),Z2674,Z3854⟩,⟨Z700,Z1957,(R Z2881 u64 64),(R (R Z3984 u84 84) u96 96)⟩,⟨(R Z991 u28 28),(R u37 Z2278 37),Z3262,Z4110⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z2456 u44 44) u64 64),Z3589,(R (R Z1233 u84 84) u96 96)⟩⟩,⟨⟨Z440,Z1787,(R u101 Z2745 101),Z3883⟩,⟨(R u71 Z740 71),Z2030,(R u121 Z2940 121),Z4003⟩,⟨(R (R Z1070 u69 69) u81 81),Z2336,Z3328,Z4130⟩,⟨(R Z1495 u89 89),Z2541,Z3653,(R Z1495 u89 89)⟩⟩⟩,⟨⟨⟨Z160,Z1536,Z2621,Z3752⟩,⟨Z599,Z1868,Z2792,(R Z3950 u76 76)⟩,⟨Z778,Z2156,(R u121 Z3142 121),Z4060⟩,⟨Z1151,Z2372,Z3427,Z4153⟩⟩,⟨⟨(R u7 Z316 7),(R u91 Z1592 91),Z2656,Z3792⟩,⟨Z673,(R u37 Z1906 37),Z2821,Z3970⟩,⟨(R u66 Z909 66),Z2220,(R Z3209 u122 122),(R Z4077 u96 96)⟩,⟨Z1195,Z2411,Z3505,Z1195⟩⟩,⟨⟨(R u7 Z344 7),(R Z1734 u2 2),(R (R Z2697 u84 84) u124 124),Z3861⟩,⟨Z704,(R u37 (R u7 Z1973 7) 37),Z2886,(R Z3989 u84 84)⟩,⟨(R Z996 u28 28),(R u101 Z2310 101),Z3298,Z4114⟩,⟨(R u92 (R u90 Z1328 90) 92),Z2462,Z3613,(R u92 (R u90 Z1328 90) 92)⟩⟩,⟨⟨(R (R Z465 u2 2) u26 26),(R (R Z1814 u67 67) u97 97),Z2757,Z3897⟩,⟨(R u71 Z749 71),Z2035,(R u58 (R u57 Z2948 57) 58),Z4008⟩,⟨Z1087,Z2344,Z3351,Z4134⟩,⟨Z1500,Z2570,Z3660,Z1500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462676 ok2462676)
