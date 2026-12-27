import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2368967 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 94902964506261946789871642) (lf 139105067180221) (lf 9518817198302440767492)) (node (lf 1220629) (lf 125908377247941) (lf 3285391) (lf 1220629)) (node (lf 12819095703) (lf 1540282755446358038) (lf 15033794604) (lf 12819095703)) (node (lf 1417261) (lf 1108016365720846534) (lf 15034122324) (lf 1417261))) (node (node (lf 13221568645) (lf 106115557138605) (lf 3187075) (lf 13221568645)) (node (lf 99516339626117) (lf 972891882211803272) (lf 1695879) (lf 99516339626117)) (node (lf 123705863905425) (lf 1794139) (lf 15033876534) (lf 123705863905425)) (node (lf 106114751783081) (lf 139104127590573) (lf 2080996) (lf 106114751783081))) (node (node (lf 110511187435657) (lf 106115691372703) (lf 3490073) (lf 110511187435657)) (node (lf 118209782145171) (lf 778319) (lf 94568469331996) (lf 118209782145171)) (node (lf 125905692598437) (lf 139103322218701) (lf 14362869846) (lf 125905692598437)) (node (lf 12550824083) (lf 2023651) (lf 12550824083) (lf 12550824083))) (node (node (lf 1433759) (lf 869299194305052832) (lf 3195205) (lf 1433759)) (node (lf 1269787) (lf 14698569875) (lf 1376335) (lf 1269787)) (node (lf 6715398561535624495238) (lf 1013431976714764496) (lf 14362935382) (lf 6715398561535624495238)) (node (lf 1396149973036711958) (lf 17114783959) (lf 1396149973036711958) (lf 1396149973036711958)))) (node (node (node (lf 1597573) (lf 105016045559979) (lf 1139548161054703804) (lf 1597573)) (node (lf 46732801187861) (lf 1468216364241534982) (lf 3219847) (lf 46732801187861)) (node (lf 18144022470681) (lf 8191327264458147414166) (lf 17047060524) (lf 18144022470681)) (node (lf 3154468903) (lf 1108016365720617126) (lf 17047388244) (lf 3154468903))) (node (node (lf 73735) (lf 139100905971885) (lf 3514795) (lf 73735)) (node (lf 7822122132367603810436) (lf 12175328519692063703106) (lf 1867911) (lf 7822122132367603810436)) (node (lf 8264866511433774596240) (lf 16846119067) (lf 17047142454) (lf 8264866511433774596240)) (node (lf 1466419) (lf 140203773485287) (lf 1466419) (lf 1466419))) (node (node (lf 24740957921293) (lf 140200551866551) (lf 3457325) (lf 24740957921293)) (node (lf 7896026205551422750854) (lf 1958095) (lf 10469629980) (lf 7896026205551422750854)) (node (lf 125906229502117) (lf 139103053652125) (lf 2064576) (lf 125906229502117)) (node (lf 1387137825643986964) (lf 2056403) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 10805715081) (lf 581699) (lf 3244363) (lf 10805715081)) (node (lf 981871590655615122) (lf 1531270608053633044) (lf 1884328) (lf 981871590655615122)) (node (lf 828759099802173604) (lf 1013430876934635680) (lf 2064584) (lf 828759099802173604)) (node (lf 9076653869361651925158) (lf 16577650871) (lf 9076653869361651925158) (lf 9076653869361651925158)))) (node (node (node (lf 1597587) (lf 1548349) (lf 1139544861982818492) (lf 1597587)) (node (lf 99516339626131) (lf 8486466157489704943750) (lf 10470088732) (lf 99516339626131)) (node (lf 106113677910169) (lf 9076798001593970114710) (lf 13893009460) (lf 106113677910169)) (node (lf 12819243183) (lf 15906726115) (lf 16913186902) (lf 12819243183))) (node (node (lf 1237127) (lf 1564735) (lf 3162383) (lf 1237127)) (node (lf 17044108140563) (lf 1053962173398220994) (lf 2080903) (lf 17044108140563)) (node (lf 11476983971) (lf 51132995575837) (lf 15436562490) (lf 11476983971)) (node (lf 12282405043) (lf 1007699) (lf 12282405043) (lf 12282405043))) (node (node (lf 918828892453707908) (lf 140200551833759) (lf 3506485) (lf 918828892453707908)) (node (lf 88520954929301) (lf 1728595) (lf 15436316700) (lf 88520954929301)) (node (lf 1368103) (lf 140202833862875) (lf 1835203) (lf 1368103)) (node (lf 103915996881045) (lf 9224480056518695862450) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 7674638256168252833928) (lf 1859779) (lf 3490133) (lf 7674638256168252833928)) (node (lf 4228128799) (lf 9003002018649834406084) (lf 100067101294636) (lf 4228128799)) (node (lf 32438747504683) (lf 15772475619) (lf 1835087) (lf 32438747504683)) (node (lf 106115288719541) (lf 16980599019) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 2483101701) (lf 139101174472891) (lf 1148555360443678910) (lf 2483101701)) (node (lf 117108525703317) (lf 114912455598217) (lf 12214919222) (lf 117108525703317)) (node (lf 123705863938201) (lf 123709622509721) (lf 16912908340) (lf 123705863938201)) (node (lf 12819226791) (lf 9224444023324234498218) (lf 2064608) (lf 12819226791))) (node (node (lf 92918464454789) (lf 106115691405487) (lf 3326223) (lf 92918464454789)) (node (lf 118207768879251) (lf 15906480325) (lf 15436283928) (lf 118207768879251)) (node (lf 99517145063587) (lf 139103053766813) (lf 1638592) (lf 99517145063587)) (node (lf 12550856883) (lf 2007267) (lf 12550856883) (lf 12550856883))) (node (node (lf 9961593105864873607174) (lf 106115557171361) (lf 3506487) (lf 9961593105864873607174)) (node (lf 7969822190145161576596) (lf 14698586323) (lf 12080971828) (lf 7969822190145161576596)) (node (lf 100617059377319) (lf 140202699612319) (lf 1884355) (lf 100617059377319)) (node (lf 9002839869819446395028) (lf 16443547861) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 12013707411) (lf 125907840344261) (lf 3490135) (lf 12013707411)) (node (lf 12819112095) (lf 9003002017000365523092) (lf 11543371820) (lf 12819112095)) (node (lf 837765199746654370) (lf 1099008066820260036) (lf 2064463) (lf 837765199746654370)) (node (lf 101717107875993) (lf 17114816731) (lf 101717107875993) (lf 101717107875993))))) (node (node (node (node (lf 1106053) (lf 94905178124558541550665754) (lf 139104664395965) (lf 1106053)) (node (lf 29139004497941) (lf 125908377182341) (lf 3482023) (lf 29139004497941)) (node (lf 14966579351) (lf 1540278906820018198) (lf 15302230060) (lf 14966579351)) (node (lf 1351112876580225060) (lf 1108016365720846502) (lf 15302557780) (lf 1351112876580225060))) (node (node (lf 11074183301) (lf 139101174472885) (lf 3227907) (lf 11074183301)) (node (lf 117110136348821) (lf 647245) (lf 14362402902) (lf 117110136348821)) (node (lf 123708011454617) (lf 6376087635) (lf 15302311990) (lf 123708011454617)) (node (lf 106114751766697) (lf 139104127393965) (lf 2064614) (lf 106114751766697))) (node (node (lf 110512261177481) (lf 140200686117047) (lf 3522841) (lf 110512261177481)) (node (lf 6715326495144419672198) (lf 1712335) (lf 12886179868) (lf 6715326495144419672198)) (node (lf 99517145063557) (lf 139103322218653) (lf 1835200) (lf 99517145063557)) (node (lf 6863008549520194945170) (lf 2023635) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 927837191354318982) (lf 869299194036617376) (lf 3227975) (lf 927837191354318982)) (node (lf 32437539397651) (lf 8043744303020015894674) (lf 1695912) (lf 32437539397651)) (node (lf 8486322024707362447494) (lf 1013431976714764448) (lf 1835208) (lf 8486322024707362447494)) (node (lf 1396146124410372118) (lf 17114783927) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 1204359) (lf 9224227824150620029098) (lf 1139548161054572732) (lf 1204359)) (node (lf 46732801122309) (lf 127008023060679) (lf 3416479) (lf 46732801122309)) (node (lf 18143888220177) (lf 9076798002144061571222) (lf 12886376500) (lf 18143888220177)) (node (lf 4228243495) (lf 9076870067985174806694) (lf 15034138710) (lf 4228243495))) (node (node (lf 319495) (lf 139100905906333) (lf 3547567) (lf 319495)) (node (lf 7822230218758660702340) (lf 1794253) (lf 1884167) (lf 7822230218758660702340)) (node (lf 2617548835) (lf 9224371956933029675162) (lf 12482895930) (lf 2617548835)) (node (lf 3691421747) (lf 140203773485231) (lf 3691421747) (lf 3691421747))) (node (node (lf 24740957888517) (lf 140200551866543) (lf 3375413) (lf 24740957888517)) (node (lf 1253401) (lf 123709085556937) (lf 13892812828) (lf 1253401)) (node (lf 125906229436549) (lf 1826911) (lf 2080960) (lf 125906229436549)) (node (lf 1387141674136010772) (lf 1859795) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 11879456905) (lf 1614019) (lf 3342667) (lf 11879456905)) (node (lf 1286173) (lf 12544200348022960848916) (lf 2064552) (lf 1286173)) (node (lf 828755251310133384) (lf 15504023779) (lf 2080968) (lf 828755251310133384)) (node (lf 9076653869361651925142) (lf 8255266875) (lf 9076653869361651925142) (lf 9076653869361651925142)))) (node (node (node (lf 1597603) (lf 33539064504365) (lf 140204310257855) (lf 1597603)) (node (lf 117108525670547) (lf 119310502125765) (lf 1376391) (lf 117108525670547)) (node (lf 123705863954585) (lf 123709622509781) (lf 15033860148) (lf 123705863954585)) (node (lf 11745452199) (lf 16846266603) (lf 17047404630) (lf 11745452199))) (node (node (lf 1368199) (lf 34638576148527) (lf 3211535) (lf 1368199)) (node (lf 30238650343447) (lf 6241755205) (lf 10201194520) (lf 30238650343447)) (node (lf 12013854883) (lf 123709890978005) (lf 16912957498) (lf 12013854883)) (node (lf 12550840499) (lf 1007667) (lf 12550840499) (lf 12550840499))) (node (node (lf 647185) (lf 7084410014100092207262) (lf 3522869) (lf 647185)) (node (lf 88520954929289) (lf 5839167571) (lf 16912711708) (lf 88520954929289)) (node (lf 1324083581831888902) (lf 140202833862871) (lf 1867843) (lf 1324083581831888902)) (node (lf 6936804533563976614036) (lf 16980549861) (lf 6936804533563976614036) (lf 6936804533563976614036))) (node (node (lf 82814444134824463330082835) (lf 1613893) (lf 3539285) (lf 82814444134824463330082835)) (node (lf 4228112407) (lf 8117540287063797563540) (lf 12886310956) (lf 4228112407)) (node (lf 32438613270563) (lf 15504007331) (lf 1867855) (lf 32438613270563)) (node (lf 101717107974313) (lf 16980599003) (lf 101717107974313) (lf 101717107974313)))) (node (node (node (lf 4630585349) (lf 139100906021045) (lf 1148555360443547838) (lf 4630585349)) (node (lf 99516071190661) (lf 7969930299079227113608) (lf 1572999) (lf 99516071190661)) (node (lf 106113677893777) (lf 123709622493385) (lf 17047126068) (lf 106113677893777)) (node (lf 16040452263) (lf 139104127639781) (lf 2080992) (lf 16040452263))) (node (node (lf 92919001325701) (lf 106115691405471) (lf 3490067) (lf 92919001325701)) (node (lf 100615985504407) (lf 15906611405) (lf 16912678936) (lf 100615985504407)) (node (lf 125905424130211) (lf 123709890928845) (lf 1572943) (lf 125905424130211)) (node (lf 12282388643) (lf 2007251) (lf 12282388643) (lf 12282388643))) (node (node (lf 1302673) (lf 106115557105825) (lf 3522871) (lf 1302673)) (node (lf 7969822186296669536392) (lf 14295916691) (lf 1573032) (lf 7969822186296669536392)) (node (lf 127005338443943) (lf 140202699579551) (lf 2064579) (lf 127005338443943)) (node (lf 9002857885867424645268) (lf 16443547829) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 14161191059) (lf 125908377215173) (lf 3539287) (lf 14161191059)) (node (lf 14966595743) (lf 9003002018649834291348) (lf 13892943916) (lf 14966595743)) (node (lf 1053937981860438178) (lf 1099008066820260004) (lf 2064591) (lf 1053937981860438178)) (node (lf 106115288703145) (lf 17114816699) (lf 106115288703145) (lf 106115288703145))))) (node (node (node (node (lf 1204357) (lf 94905178124558541550600218) (lf 139104127525053) (lf 1204357)) (node (lf 46731190542357) (lf 7822338331541218279556) (lf 3252619) (lf 46731190542357)) (node (lf 14966841503) (lf 1540282755446259734) (lf 15436447788) (lf 14966841503)) (node (lf 1351112876580175884) (lf 1071983720075411622) (lf 15436775508) (lf 1351112876580175884))) (node (node (lf 13221666949) (lf 139101174472877) (lf 3252619) (lf 13221666949)) (node (lf 117110136283269) (lf 745551) (lf 1835143) (lf 117110136283269)) (node (lf 123708011454609) (lf 14967070875) (lf 15436529718) (lf 123708011454609)) (node (lf 97318390276241) (lf 1067481769849749676) (lf 2080998) (lf 97318390276241))) (node (node (lf 110512261243017) (lf 140200686117039) (lf 3178785) (lf 110512261243017)) (node (lf 7895918115861830975622) (lf 1695943) (lf 13087506460) (lf 7895918115861830975622)) (node (lf 125906229469349) (lf 139103053717709) (lf 1867968) (lf 125906229469349)) (node (lf 1482805) (lf 2023603) (lf 1482805) (lf 1482805))) (node (node (lf 1187857) (lf 869298094524989600) (lf 3162443) (lf 1187857)) (node (lf 120407060603027) (lf 1744981) (lf 1835176) (lf 120407060603027)) (node (lf 8486322024707295297670) (lf 1013431976714698912) (lf 1867976) (lf 8486322024707295297670)) (node (lf 105015642841255) (lf 16577781975) (lf 105015642841255) (lf 105015642841255)))) (node (node (node (lf 1335431) (lf 9224227824150620029082) (lf 1139548160517701820) (lf 1335431)) (node (lf 99516071190675) (lf 7896134315035445444742) (lf 3383707) (lf 99516071190675)) (node (lf 1297054836638056464) (lf 9076770979996205891734) (lf 13087703092) (lf 1297054836638056464)) (node (lf 11879702699) (lf 1925227) (lf 15302574166) (lf 11879702699))) (node (node (lf 581639) (lf 7084401006900703232156) (lf 3178761) (lf 581639)) (node (lf 7822230220957683957892) (lf 1794243) (lf 1884295) (lf 7822230220957683957892)) (node (lf 11208532131) (lf 1810525) (lf 15033909306) (lf 11208532131)) (node (lf 3959857203) (lf 140203773452463) (lf 3959857203) (lf 3959857203))) (node (node (lf 42334217805837) (lf 140200551866527) (lf 3391797) (lf 42334217805837)) (node (lf 1261025489527685140) (lf 123709085524113) (lf 15033663516) (lf 1261025489527685140)) (node (lf 6641602578041397330052) (lf 1576312102422429726) (lf 1597519) (lf 6641602578041397330052)) (node (lf 103915996995733) (lf 1859763) (lf 103915996995733) (lf 103915996995733))) (node (node (lf 14026940553) (lf 1630403) (lf 3375445) (lf 14026940553)) (node (lf 103914654638229) (lf 1531274456545656852) (lf 2080936) (lf 103914654638229)) (node (lf 828759099802173576) (lf 15772459235) (lf 14227767375) (lf 828759099802173576)) (node (lf 9076626847213796245654) (lf 8255135803) (lf 9076626847213796245654) (lf 9076626847213796245654)))) (node (node (node (lf 873787397950718084) (lf 33539064504349) (lf 140203773386943) (lf 873787397950718084)) (node (lf 117110136283283) (lf 110514274869385) (lf 11543830572) (lf 117110136283283)) (node (lf 123708011454623) (lf 119311441764553) (lf 15302295604) (lf 123708011454623)) (node (lf 12819226795) (lf 15906726059) (lf 1868000) (lf 12819226795))) (node (node (lf 1630343) (lf 34638576148511) (lf 3244303) (lf 1630343)) (node (lf 47832447000599) (lf 15906513101) (lf 15033630744) (lf 47832447000599)) (node (lf 8338730055520019054755) (lf 139103322218715) (lf 17047175226) (lf 8338730055520019054755)) (node (lf 12148170915) (lf 2023669) (lf 12148170915) (lf 12148170915))) (node (node (lf 647199) (lf 106115691421881) (lf 3359031) (lf 647199)) (node (lf 88520954912905) (lf 5704933395) (lf 17046929436) (lf 88520954912905)) (node (lf 96218610196643) (lf 140202833862815) (lf 1867971) (lf 96218610196643)) (node (lf 9002857885867424759972) (lf 16980549845) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 10134659219) (lf 1459208065340948484) (lf 3359063) (lf 10134659219)) (node (lf 10805829787) (lf 9003002018649834406036) (lf 13087637548) (lf 10805829787)) (node (lf 58827831877675) (lf 15772442787) (lf 1884239) (lf 58827831877675)) (node (lf 106115288719529) (lf 16980598971) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 10000343173) (lf 139100906021037) (lf 1148555359906676926) (lf 10000343173)) (node (lf 117108257235077) (lf 972888033719779464) (lf 1597575) (lf 117108257235077)) (node (lf 123708011454621) (lf 123709622493337) (lf 102266795671606) (lf 123708011454621)) (node (lf 16040583343) (lf 139104127639725) (lf 1884388) (lf 16040583343))) (node (node (lf 110512261111941) (lf 140200686117051) (lf 3375385) (lf 110512261111941)) (node (lf 118208171548823) (lf 15906480269) (lf 17046896664) (lf 118208171548823)) (node (lf 125906229436579) (lf 139103322218709) (lf 1695936) (lf 125906229436579)) (node (lf 12282388627) (lf 2007219) (lf 12282388627) (lf 12282388627))) (node (node (lf 1433745) (lf 869299194305118384) (lf 3359035) (lf 1433745)) (node (lf 7969822190145161576584) (lf 14698602707) (lf 1597608) (lf 7969822190145161576584)) (node (lf 127005875314855) (lf 123710025212065) (lf 2080963) (lf 127005875314855)) (node (lf 1499191) (lf 16443416757) (lf 1499191) (lf 1499191))) (node (node (lf 12013756563) (lf 117111478853765) (lf 3277151) (lf 12013756563)) (node (lf 12819095707) (lf 1761367) (lf 116559775957036) (lf 12819095707)) (node (lf 1053944579064430763) (lf 1099004218327990436) (lf 2080847) (lf 1053944579064430763)) (node (lf 101716973658265) (lf 16846250171) (lf 101716973658265) (lf 101716973658265))))) (node (node (node (node (lf 1335429) (lf 105016045559987) (lf 1139548161054703836) (lf 1335429)) (node (lf 46732801155093) (lf 1630279) (lf 3187075) (lf 46732801155093)) (node (lf 1318945) (lf 9076798002144061571270) (lf 16912842796) (lf 1318945)) (node (lf 6936768500368374268044) (lf 1108012517094375590) (lf 16913170516) (lf 6936768500368374268044))) (node (node (lf 13221798021) (lf 139101174472861) (lf 3350935) (lf 13221798021)) (node (lf 6641530511650192507012) (lf 876623) (lf 1867783) (lf 6641530511650192507012)) (node (lf 7084274890716363292816) (lf 14698569883) (lf 16912924726) (lf 7084274890716363292816)) (node (lf 106114751733905) (lf 1135037413930401964) (lf 2081020) (lf 106114751733905))) (node (node (lf 7379382255801213173892) (lf 140200686117023) (lf 3162407) (lf 7379382255801213173892)) (node (lf 7896026205551489900678) (lf 1827023) (lf 13423050780) (lf 7896026205551489900678)) (node (lf 125905424130181) (lf 139103053717661) (lf 1884352) (lf 125905424130181)) (node (lf 1387141674136125460) (lf 2056419) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 2214731785) (lf 565315) (lf 3195211) (lf 2214731785)) (node (lf 837756402579759250) (lf 1531274456545771540) (lf 1867944) (lf 837756402579759250)) (node (lf 6789194545579406164104) (lf 1013431976446263456) (lf 1884360) (lf 6789194545579406164104)) (node (lf 7010591510958326464662) (lf 16577781943) (lf 7010591510958326464662) (lf 7010591510958326464662)))) (node (node (node (lf 1335443) (lf 9224227823600260169882) (lf 9335178535360133824700) (lf 1335443)) (node (lf 117108257235091) (lf 8486430125394151096454) (lf 10201653272) (lf 117108257235091)) (node (lf 106113677910173) (lf 9076798002144061472918) (lf 12080242740) (lf 106113677910173)) (node (lf 11879702695) (lf 16040960235) (lf 15436791894) (lf 11879702695))) (node (node (lf 1122439) (lf 9298023808193998979228) (lf 3211529) (lf 1122439)) (node (lf 1237015) (lf 1925339) (lf 2064519) (lf 1237015)) (node (lf 11476967587) (lf 51133398294557) (lf 15302344762) (lf 11476967587)) (node (lf 3959873587) (lf 1076488969238724782) (lf 3959873587) (lf 3959873587))) (node (node (lf 95118293082253) (lf 140200551833775) (lf 3473717) (lf 95118293082253)) (node (lf 1261021641035644936) (lf 941365585509941392) (lf 15302098972) (lf 1261021641035644936)) (node (lf 8412526040113556504708) (lf 123710025195735) (lf 14362894422) (lf 8412526040113556504708)) (node (lf 103916265447573) (lf 1728691) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 11879587985) (lf 1728707) (lf 3391829) (lf 11879587985)) (node (lf 8117414157133615890572) (lf 117112149942421) (lf 98967589650476) (lf 8117414157133615890572)) (node (lf 828759099802157192) (lf 15369789603) (lf 14362001487) (lf 828759099802157192)) (node (lf 9076653869361651826838) (lf 17114833147) (lf 9076653869361651826838) (lf 9076653869361651826838)))) (node (node (node (lf 1089541) (lf 33538661785629) (lf 1148555360443678942) (lf 1089541)) (node (lf 86321931657349) (lf 119311039013061) (lf 12080701492) (lf 86321931657349)) (node (lf 106113677893785) (lf 123709622509769) (lf 15436513332) (lf 106113677893785)) (node (lf 16040452267) (lf 16040943787) (lf 1884384) (lf 16040452267))) (node (node (lf 1188959098322862084) (lf 106115691405495) (lf 3260687) (lf 1188959098322862084)) (node (lf 100615582834835) (lf 14832738501) (lf 15302066200) (lf 100615582834835)) (node (lf 1351717) (lf 139103053766869) (lf 1597632) (lf 1351717)) (node (lf 12148170899) (lf 2056437) (lf 12148170899) (lf 12148170899))) (node (node (lf 647215) (lf 106115691421857) (lf 3408183) (lf 647215)) (node (lf 6789122479188201341064) (lf 14430150867) (lf 11544100908) (lf 6789122479188201341064)) (node (lf 127004935774371) (lf 140202699612375) (lf 1884227) (lf 127004935774371)) (node (lf 9002857885867424759956) (lf 16980549813) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 10403094675) (lf 117111747322053) (lf 3408215) (lf 10403094675)) (node (lf 10805829783) (lf 9002984002601856041108) (lf 13423181868) (lf 10805829783)) (node (lf 129205167038635) (lf 130307497435301) (lf 1884367) (lf 129205167038635)) (node (lf 106115288719513) (lf 17114816747) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 11074084997) (lf 139100906021021) (lf 1148553160883421374) (lf 11074084997)) (node (lf 117110136316053) (lf 972891882211819656) (lf 1105999) (lf 117110136316053)) (node (lf 106113677861009) (lf 123709622395033) (lf 12886392886) (lf 106113677861009)) (node (lf 97318524526761) (lf 139104127590605) (lf 2064612) (lf 97318524526761))) (node (node (lf 92919001391241) (lf 106115691372719) (lf 3408153) (lf 92919001391241)) (node (lf 118209782161559) (lf 647239) (lf 11275567132) (lf 118209782161559)) (node (lf 95119098552453) (lf 123709890928797) (lf 14228652116) (lf 95119098552453)) (node (lf 12550824099) (lf 2056439) (lf 12550824099) (lf 12550824099))) (node (node (lf 1302663) (lf 869299194305118368) (lf 3178821) (lf 1302663)) (node (lf 7969822190145161560200) (lf 14430134419) (lf 1638568) (lf 7969822190145161560200)) (node (lf 127005875364007) (lf 123710025113761) (lf 1638479) (lf 127005875364007)) (node (lf 1396149973036711974) (lf 17114783975) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 14161240211) (lf 125907571875973) (lf 3514795) (lf 14161240211)) (node (lf 14966579355) (lf 1540282755446358086) (lf 117659287601196) (lf 14966579355)) (node (lf 1053944579064422562) (lf 9003074083391570215076) (lf 2080975) (lf 1053944579064422562)) (node (lf 106115288604825) (lf 16846119099) (lf 106115288604825) (lf 106115288604825))))))
set_option maxRecDepth 524288 in
private def p2368967 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10ca138c31706c508d61eb84be83e30ec41f583ed01c60aa20f0c23503c105d60d684dc82e706c40f881d482e306c40f881d6821b09bc13883d081c70b9c15982e8816310c4086407389c60024009801108c5000604381ad02e605c40ba84690552000421382d501c602c403944618a7a13d2080c39f0736144424540c583d207b40808075018910f623a843c84d3052c13f405980b21184134450d81fa041419542c580120b12245c0130022002424544f580260044004849089bb021c0e342c58022004c162430188860c04118834b083510d622c843506050e061ef83a9070113161d483710731128e1dc85f0893b06ac24e81c70b56115a250c30906160f94144449f87b216a224ec1ab03c10e260d581de870b0e141e08388802b129400a4495895e1432248c49b09e9122e24b84dc8913128c2624487895a122a242c491091111fe254848688f312c42424463892611fa162c49508f109d61f98274856312841584291893e118a136c03504d90a3e1628290851b0b141464289858a0a3a134c2bf04d20a22158c49d0561004e00982b080130024158401180220ac200ac551002914362ad801489eb14dc00a44dd8a1a0052262c54f0029122e2ac80148913131400a44878aaa0052242c55d002911fe26e801488f313d400a44638a9a0052156c2ad002909b6136801484df09bc00a426b84d60052138c271002911862428462888f1224230443b890e111a039c47f00e510d623f847880e710ec0394059886a01621aec2c706b9107e018841e80430024010442d87be17f2014c02908590af61a482bc84eb0b642e94153808a122a015c02b02a5099e1338274869b0b041a64037805200da144c02d0511130e1ec85e4859f0f54261428587ba16e2023c26b050900be017804685870b0c16740c580620312064c0310191030e01880c2818f00c406341638066058a1d7c2c9075d0586019816082cb00cc0b242e384de0b8a148c26d05210a36136828c851f09b41474197832e182a30dc2cd00c518661a98362891b0f94145838086030b4c05a8300886f10dc02c445d891a11720c8c06f0321185e1b781348c2b002c0188003005e02b406b4445808a037a218c0590862121c222461387521062308c2c705860d9a187c031005e1702184c30907860c3a240c3e505160c3a21bc481086d183e0ff82648ba30b4c173441f84be099408085d0847f090411f806286bb0d741aa826304a3069c2e8424f849e0944031441d859a0d9a1dfc41f077e1072306c04502d5132e1698302807b00f4265460b872e05ea304c04302d9181e1ef837307a1120e0fa84828c0b071c23882e688d707ec0e942a988d60aa2301c1ab03c5174e19b832a85f707b40f581990ba50bce17983bb05f517ee1ed85fa8c0306ac0e44443816a0782110c22103a910ae21584428bff05740f445fb828a07ec0ea40c1818207b2234c46905510c3605f830c8bf302fc0f545f584e60bb22f6c08705d1110613c8378857b089c08b840d057a03ba1dbc3ef0aba15fc2f683b7073e16821dbc3ef0b420fbc2ae857f0bda0edc13c856a876f0f1c1db8378857311fc220427f84fe0df2010c467028e05ac1bd837d057200841424439822610e22d8c0bf03d9076e1b585f483a7074c1de81da89870cdc26144d3810e072a23ac48d08e9133e0dc82370419132e0a3816a898f01bc03144c385b20be225fc22308150a4e14984c688cf0f640a3828306f90a4e26984cd097e0c5c26584c50922119c2fc829305220dc426783d307360de2233c4cd099613142d884d5099e0fbc26684cb098a12441e9840b08ce134426185fb082e106c1d6824704ae018c1668364897f133426584c5099e12fc26885fb0986134c26a83ef07a617f42d8840b08ce0d8c12b841a8bfb0f4c1f7836b07520e6c1c1841907320dec0ab815b047a05040bc45f989a20dc42fc83810bf70f7c26a45f987521352232c0bb00c510861b68378813b027417b441188421194154440d881a0edc20845f784f60de22fac28b07ca0e1a126c14503b1092e125824d00c508ee1a983e1083508e611c823a8be7087c20545f187960bd22f7c2cb06d117b61f883f305610d1e1ea8347044e102a2f5c245048e018a2f4c47105d1179e1d0837a8bcb09ec1b5837c8bc70d841b480fb024d0ade15c82b7080d17860ae816a8bbf0fbc20345dd85160f9418645db87b209ec1be45d9828215122ebc24307c6106211dc23b00c5120e0ac8483047e17561e281ee832306442e9c0f900c5120e11f81e68893120c22445d18342018a2e7c13903a917360da81d48b970b6417a45c985a60ba22e3c3e1061517160db808d03ad170e1e983a10811170618f812301b9122e0fe814502d5119e1f78351080e0e6c24540ff81fe03a222ac455091a10f2219c059055210cc24484668b7f0d1c20545bd87de10222ddc33d05e916e60db809503ad116e215845a8b6f0dac1c145b585ae0c2a245c39f0561114e2158452889b033c21fc44d091610fa238c42508a1023e04782db05e910e60908062885b016401b8431090e10b2213c059084e10e2214c115024a018a212c42908e1108e17083d08623123422a40018002109421142dd85ba0c422d9c1ab038d11be245846e8b630cd41a082b08b5f016c02e82528b5b0cf420345ab891611322d4c27b05e1) (ReplayFast.packedGroup 6 0x67618d819c86070c0c1828323069909c613885b28c270f4c2ca46118b3a0f6c28b443f887e163a2fac32d0be9183e2df839b038514760d581ad0a39173607c825288ef0d6420d443f8a2e0fb4292439786820e8c2ef410d856e0e7c23b410182021452079c2b100220432078c0f101e50c9604385ff04e302d421f40ff864a03fa0bdc39702f5009e013837a833b09ec1ec814506fa09c41e083c706de06721e4c57f05e209dc2e642e387920fc41f982e28c17020c24e42e385020bc203fc07f05c504360048013021910e61f384388bcb0f642f2403b87ce00ea1a3c3ef068d0bee1e982fa89eb0f4c27a443983ea10e206dc00301b517961f385e482cb051c0b240bb87ce02ea06bc3e301ad007e1e2801e80b30dac0a1402d805a0162010c3c500410bee19c82fa89eb089427a416787a6059a19bc33d066d0dfe1e9837e88ff0f7c23f438b87be0e2a2a6c2230a9904c60c98130883b0dac20e440f87a6103a2d8c3e90b6117fe0d584dc858b0e7c16245f3868617ca2fec14509d117e61f385fe881f0d24207443d899610f4067440f873e103a2f9c3f50be517de1d1840e888f111c13345f184f61682046c1b7011a07622e2c5c500290dfe1b6837e8bc30f642a2445587aa0b6422a442382761512095c36f0bb500ae095802a838307042114337866e17822f5c0890b65059e1d08166897f05741f384c7097d17561b6839885c70c9c171430d879e06ec186414387a60df209cc139028600522dec13902861242238c3390ba5059e1fa816686170f5411585bc80b30afc02c424f87ea10220e5c4710395067604a80a50219035e1a980bf06320c2c1e48309006a17a411d819d01ae093a010c3bd079a057401085d48bcf00941be41ed844a170a04ec3d9013900ee0fc815d00760ec40dd81ec850707e40ae81e6813b0a0c04e40bb82ba02ea23fc3f70c2510e60ae80bb02d9044608f811100c510761e981410bcd09e613c837c83230024008801308fd059e10e840881af10e420e403b807607e40ae81e703da007c232819101ad036e01d80d901b6064401181668bd30fbc20b438b87520dc41c5437f87360dfa00fc3cd02ba0e1c00f81ba8bcb0dac23385d507a117861a285d28bab05741d881bb837a06ea19dc33b063617ba2dfc3d3068216fa17bc22705ed174e0088009002600522e7c00902990a0614182810b9b0ac4008801304d5171e00880130012121a2dfc39f0bbd03ee1b783d081db0f541f7835305ae0c4c19e80fb0b8e15fc205836300ea03b405345bd876e16fa26ac59b068613522ddc36b02820df2163c07d065504b6096816084a30b1c12840f5858e03d205dc2c7017507be16381ee83870b1c0e1410f858e043a0f5c2c703d50026163800880230b1c0084013858e004a11fc2c7047d06461638190849f0b1c127424b858e092a2dcc2c70bd5107e163841e80630b1c0184439858e10e2214c2c7085108e6163823880c70b1c031457f85e2009417a402f86d6131c010802e8af7002c00180a68aef06c41f542c78af615fc1f782c70aed16b610b85b287db02d41f645a985b609ba098c13102c115761f485f8858f0f7c163454d83f60f5c2a640f381e603322adc583010e12da21fc43f019914de0d5844289f7102415d840a85f708ac1d083f3081d0bde1a183b70815083e1fe8395041d00f61e9803c81f70b5c27d408b858e03ea00dc08b0035011e30882f6807b001c023403180620bea010c03d00410b560d682d489f70f5429b430d87d20c32220c36b088103061f480c0898b0fdc262438186e20e02162c4fb05890a3e01a828e851300d414445518afe00242a84559873a102202dc05b007e032406e4555867a102a2a8c57f0026004423c453d82ba0f9c1d841a7834e14f2146c39b081101ae01a828c805f01ac017816a831f089c1a4840c8073069c01c816e82cb001c00e8465004a05bc1be818f06d605922a7c37302ae0e0a018c031006607b200fc169003e05b22a6c1b50b9d0b2611b825c858f0b24163841681f7018c2f5826301f6106a29ec04302dd14de18985ba8a230d441fc841a81b3036400e80dc837706ec136406b82d201ac0b540c1837a0302263c36b028e04ec136838683cf17540f340f581ea131a27ac3a10b7912261ed813d0b990b76156848904da00c41f082dc8387004c0e1407785c201dc19541ef8022002405341c38022002415881c3021902ee0ff81a7034208fc03180bb03dd138e1ef84e283d70f9c0f544e3875a091420c44bf83f21782245c3d50b5911de1b5811b87a60de2087c11b021e018a235c3d30815045e08b860e88d30f642fb444d816a06ac043844d09b9119600e802302d5011e1b7837d06f60e7c0234027804e0de217fc2d305fd118e05780dc88ab0cdc17a4027804e011a219c3f3066e102a218c1e308aa033a173c2d305ce0bfc2378476875f06741d743ed810e12721f5c2230bf50ec61b583868337051423541998332066c20c417b832605ea00dc01900360ec20bdc13102f50ec62f481c8818703dc06142f786c60da41aa861a85d30ccc1a8836285ab020c10a81c683d707dc11f81e903d6057c232427187b209ec1be83b907960bda110c2e1036e0f420f0c1af016607820a4c35304e102861ed814904410246266809101420052159c36b06f50aa62b98553094e)) (q (ReplayFast.packedGroup 6 0x12600680030016012400a833506820ac2024c4b101aa0fbc24d8235094a035c02f800b0816177c108821901ce047c118825504ae01241588117056a104c1b24049892e000c005800d01ae1214024835105ba09d40348615091d045e24d83ef0816177c10c8049046a12940ee8116823f0fbc24d8235094a012420585df0432077400083df0a22045e30784a881af0034001800b002a035c1a184ae81af12bc08b83b701ad045e257800d0006002c113849081db0e1c00040d7881603561e984a8819f076c000409f87060002036c30100c30f7c000404d8bba0002025c38b000101262498499006a12a4016c53d000100961f38000803b0f94000c5a30b3a018428b8025003a161404484d10102151c000859706860f4c067401d803a168a012c59d0b2e00042a38123004a163c18c85a307a603b42d283b7005a186411d825501ad00b62d180010b2e0c642a3812300c2145c25685a5076e0d4c04f823b06ce149411885b9093a01b42314025804a16142d183d90002165c18e854702460cf4171848b06c60e7c1cd85c706a21692012c2fd051e0b942b384e90b2e000418f8547024601840ff80450b820a7414f80df00ea009416680ad083e089c2d140018b46000400e85848003168c00084b90a8e018428b802d0b3a0f4c076811e805b00042cb84b90a8e018428b834309a20b5429882190b3a165c1e980d68003165c25c80610a2e021c22884250b3a0f4c2d285bf00020cb419a80d705da171c20282730841000625c8451057200042a380610a2e13a40fa8525010e165c2ce83d305ee134406a83b70b4a03b42b3844b08ea15d425580f1081614c412c81490b1e10fc2268325016a08cc033802c800313a42d18001003b00742cb40018b0a167425c854700c2145c0438597024e04dc0a085050b460f4c07684d30b4a0bdc1db8451089e16fc26884250892060c0c280490096013400085c706da0e6c20385f506f100062a3859700c2145c2ba855709560c8419a8001022d049e2b385a30b3a0edc2d283d301da12e42a380610a2e021c2cb84ad034e16e411d858f05a6049c19680d706ba181410c81050a39049e2cb84b90a8e0f4c17b84d10b4a16fc0308517010e03c42ef853107360b542e38451045e10941e085c904e6050a08fc175022f03c429840ed8b2e084406b80ec820b0f8c1f78243083503fe1128558819f0af411380cf081503e602281ff02dd03c610c83d3069903b603085170422102c1a6840d019e14c41d182130a0903a60ff808a81a3089c08b40618a8e03440fd84e880bb0174030812881af0d0419a80cf051a171a016c437005a11f418140d58166042406640d181a2088c2d140d18b3a17f42ce8489038a18440e981d5079a06dc2f38486819f0fcc1f885c681870f8420c40a5814a074a051c26504be0904128409f817e0c641a9830901ae0a2204cc34b005a0c1200ec01d0acd025605a8087035611b4239831108a610ac29b81e30392033c06680f10316006403380288073051c01c408b84ca097408f8238808f10a4023406f81a201d40614069816a182a00ec3b7003a01a419e83d506360bd41e182f304ee0f3c191848b071e09f413d82db094616741c0838304da055c273406986360cf400e85f105e50076034831b076e087400e833d07aa168424f83cb08d20e6c1cf83ae803b0cf41ea831b0916102c04f801d0132023c037822d01160ebc15b85ef05960354150408b87360254089812101d2022a04ac36906c60b3407f808b811612a4125408b871e10641e2820e80df0cf418d83d50916048c19d83af07360e3c03781ff09cd01be18d8123067a18641b1835507aa023c2eb80c906d20b3418780dd0b720a640a58418803b0cf41ea840b063602541a38195014600741d7806f048a095c2bd8046803b0d1c076833d07aa102c18d82b70bde0b2c0a582f104b6049416d80a700060074045829b09c60a3a051c3d5067a102c04a8347032a0c6c12c8255067601bc1d7409f867a0f541cb839d075d025618d833d07aa024c2a285bf04f60dfc1d7406f88fe1672034c21d067a0edc1ea809f0146029404a819d0916102c11a82290436073c0e881cd0556124418d833d07aa122c157813506160ebc1cd838f020a0bbc30383d107c601a4166806f02aa139a037c35f024e03e41df406986d2178c02e806900de05bc0b14105801a0c6c19e814b0332106420b8047020a0d7c174812686170adc2f782cb0bc60ba603482a0855f0f2c1ba83c885570cf41ea831b072a05f41d7805d0596178a0aac00d067a0f5418d8047067605541d78375072a04d20cec095014a11e427681b5096206742d0421d867a0c6c16c849f07aa15fc15782ab076e122c20583a50452087418585a106a20ba413a8077014e044c07343af8562004c004801104d609bc178432387aa115417a83c301e5093e1b584c3093e119c09d85a8845f08bc1d78510849b0864127422f86a217a20f7c1b103e609320cac27b067a0c6c245849f05e60e6c1cf82d903dd04be262847f025e053e104819502f1024e26d84230646008c248807b012617640a785390a860cf418d849e81270c8c2aa80930bb208ba2aac5e10a92150c1db855486470c8c26d45bd85560abc1d2434d87ea102a191c0950b79052e1e183b5067a0bc209ec14b027a09ba15dc2bb074d) (ReplayFast.packedGroup 6 0xedc113840908160ce40e9c39b058906660cc81d304c50666092826282df07d412081eb045e18220aac00d073104860eb832a81b70e7c1cd801081b305b40cf40bf84020ecc102403182aa07e409c8031061a00d42d8403182aa04e40b783e9017e07e406c80db02420794018416f82aa02fc0cc41558b1a09642b040bb808a049c06e401f817607e40b7803f003e055212dc00d071e027a12cc045007508ee16d821a845b0604116405387aa014a0fec11d0ac9012602480d70145058e051816302a202bc301408f8196030c0474147824e111208ac14704fd000e0fa800304760454117825c834f169c2d083db0a960edc1118409046a13ec1cd816d0aa105ce1eb8172811b0f6c0fe808c816f0f540618406807700ec05b81a680db0edc1cd806d081109460828406849f091c0ed822f024a099211dc1eb024a000a11bc1fb04ba097c08a822e831f04bc0c741f7822a049403141d587c2041c20d4041817e07dc09180dd03aa01040f5855c83970b640ac849e823706c401283d0816306b40e3844b062207842218325089a08cc03380b0812b0f4c08d837b04e604dc0e582ec808f011c04a41f1808e07c2058c0470161079e02384108053011c213400f808e00a2002c005001e0532060c02d006a03040354173844605ca053c0eb014d077e00985ce83af0c9c19483d083a7045403140bd825e011409180dd04c602f41174015823a049400a41a9825e0c1a046c1450119011e023857880af002c2344055820a1032023c55f008e14ea029c0c30815011e023850f04460f5c15382a50546015c02a805309c20aa42fd81450a9a002c0db827f0521069609381230319022e052808a800707d4001401586ce00520cfc365002906561b18014831f0d8400a418d86d20052090c1210029049609280148227044c00a4115822a00520bac34f002905b619a801482b30ccc00a4123824600520a5c313002904e618c8014825f0c5c00a4127863e005208ec2cd002904661aa8014821f0d4400a410786a60052082c341002903d6165801481d30cfc00a40d382320052068c3430029032e18e801481870cf400a40a9823a0052052c31b0029011e02384e081370f4c1cf814a808f15cc0e484f90abe005404d80a50a7600542be83b702b6049c2df8047066a004c0088009052102962af82c1057e0c7c18b831b096615bc2b6808705fe0b9c29d847b065a114c07881750a55028e00e80d501d9026e10982170af214ac26483d30be502460d2819f00c501e61fc80c280bb002c1e8401589ca150c2cc805d0a26088c0fd854d014600542cc805d0a260f5c04d85c4802b01e402e85130b32088c0fd854d002a028c04880eb07ae16542fd81b702ca02a2051c05d0a2607ec2cc822307ae075c0e981b70271005614280150272029203cc05d0a2616642bb859480bb166402e80a309ca01e42ca40c383b611dc031407985b20fcc1ea800b0ac6119c2ed827b02760b3c00a807907a201842cd40a380ba166427285430b360f541f78595021a049c2e9408b87aa0cdc1e4405d80ba150a036c12f02910176272808b0b02166406885210356166c02e8231047a01b42ff83ed0896162c18881df02a2158c067859480db14b4051859480bb06ac043857107de01b42d9821100ba162c04a85d1065a184c205405d810e06ac03685b304220fbc06583e10186106c1ad822f01a609841d5805d04761652036c3ef00da162c1f0841b032a16541ab83d3031d034e1088261021e133410b850109ea1652036c44b062211d403640d1811616042cc80d10b36090c07481f5010e09741318211020e137422882b9019a02bc06940e983ea08bc120859b020a040c069c03503cd03460fa81a9035a14b41fa8219046e082c26780030592063407a408b8b3212d4272808b045e166c1f7824700c206542ca841b07a60d640c7408b83fe160406880e9099a14b404581ad01a614842f5844b0622166c1f7815904c6056c088415983fe08c40ef815103b600fc0b640d383fe034c13182430b35034e0ff811109060564069816c81d30864074408b84220854045852c84970f4c1cd85de847f0f4c146423b87a6103c238840a847307d411b81b90399063e08685d28147084410982150a0213341d085c3031e0bec1f885d28007000c05140e9800603a2000c003000104f6001813c808f000c023408b8006022a05dc00301750446001811082df000c0b7403b800600ea117c00304a103d600180f4821f000c087415580060552114c00304d5087600182ac8437000c137420f800612820f5c003047d076e00185b880c7000c03141d5861a02fc0fb80d883a3086c1a64001849e0002097c12f000104360868000839f153c00041cd8bf200020e4c41d0001016602c8000834f12fc00040bb817600020cec5b7000100860108000803f007c0004199850600020cac47f000106162f28000830716ec000416f8872000201dc03b0001058e2408000805f00bc000415f876200020aec4c70001056e271800082af1234000415583d600020a5c4410001052615980008253130c0004127885a000208fc15f0001045e0ad800081af055c00040d58516000202fc3ad0001012e1d4800080930dcc000403582ba0002019c385000100361b8800080170dac0004003895e00340058003009200d4019804b08f1))) (q (q (ReplayFast.packedGroup 6 0xf6c0a2814102aa05242a4849503f606dc05081d9039a037c1c9806107a100ae2b484eb0b3e00ac0a980d7011900ae2b4859f09d614642a480450076149c09381ff01f2048c12c80bb00ea0204057802b02a2035c301849508ae025c2d585ac80571834232813b0929006e2cf800b0ad2028c2c884eb097600cc28c85490342087c293801b0b0e015c1ec827b0002060c0eb806104b5006e00582d3010e011c07185c900360a1c03080ec8037021c16980b50326132c060847b0036114c22d82670c02078c22f818b087600aa019c00b07b605140a0837d029215240fd816902d6061c14a8033039902361ed808d02aa125210fc1ad035614cc11c8526841f03dc00e802080c707040d3806282370f6c005811a841b00940c681d284170f5421941dd83d20774206420983d210320b8c2d70296007407b8171041d081e0cb854480bb01742a2420587aa0d32100c1590b9501fe1e8807f041907e60c081d280e3047403840eb81d608b2056c0eb01590146075805081cf03ac07341a383460a4a068c0d10525013e0278292812f025c14941ef843e0a4a0f4c227052507761a4829281cb03941494021882e00820e9c41b0041074620c802082330464010404b809600820e0c2470041069e122802080bf017c0104197847a00820c6c2430041061620a802083030924010406180c200820bbc3f9004105d61fb802082e70fec0104171862a16d20b7c3bb03a501b61db806c805f00c40174079877201e205ec1ff017902461db809080f7088c03d410d87a604320b3c3ff0381041e1fe810681f70f6c07d40df8776037a0aac00b04d101060938040823f0fc408f411182da0442047c3d5011d04e61ed81ee823f0e6c2ea4031806200b417e806a821f043c010411187e608d2083c17702a903de083802081e305bc01040ef8222008206ec0ef0525034e1ee82d907e6046a048c0b7073e0e6c04840c7823e027a000c4eb0b3e00042b440b981ae04d2037c0f700de081406340918186032c1ea83ae810b024404280dc812b136c11184ea809b034c149403f83b603fc0b38197081500862d085a7076e00842c480b707360e7c0268550804300fc25e85a70b42069c28d854b07a60edc010809501e207e420385350422089c1cd839f0bfe0a4c2a8844b0622002c2b5800f0b2604bc0ba8162812b00fc25e81a70a36021c2d385a10a960054196816d020a13542a8821707360db404a403f89da169c2d080b907360e7c2a8803f009b072c2b5403f81720e7c02683d3004207742a581ff0ad60114093825902ca01140d3854b007e07fc12c81f9044e02b201fc54b024607fc0c68075007e011416140b9809a0edc1e98406809b0f4c01081a70a360cb426a80c302da04142c4855101120e6c1b6804d0bd608440ad404d8b12114421285d10b2604e42b58379022a0dec139813b05d611e416880b9009904ae0168035001600940c28467025503a607482928043152c29484ed03ea1684010856a815302a41494167820a07a207dc1b501f503e60c380f8827b0f5c0e8407b80160edc0b98171023601ec09e40b1810e02c202ec54b0a92092c1f783d3080e0e7c230810f0a92152c1f783d300da01740308207083501b620584fb02b605b4230405d8a92059c2a583ef021a14e426d806100160174036811508c205b408782e1043a0d3420d80d70276082430b40ff87e203fa06fc3cb00f6179c10d401581be005207cc0f9002905e60c0817883db06042de4079830201e2036c18100d907a62fb80148123024400a41df8302077a002c1810009060e0c1801481ff03fc00a41d783020aea0a7c181029d05ee0c0817a82cf059c00a41c983920052050c0a10029013e027801480a30604028417782ee00520e6c181074d06be1ce8014834708ac00a4187834600520a6c181029905f60c0817c827f0e8c00a410987420052042c13f002901a61fa820a801f0b4c04281af042a09c4034844d02160424119801b001d037e1db81ec81bb061c00a407581ba01d406f41a183ea00820b7c24f046d00860b7802083130edc203414187b6051413c412b85ae0b6c11d806b02ba04aa05fc233062211741c48189017d03e60a080f880bb01841f7805c832f05b40c8419385a602d421a84428023004c004801104d9030605a80870879008601081cc805f030401a802e822307fc0eb8111048a068412e4179832e05e40c9809e83b7089400a41d784be0994123822e83ab0b5429740938a72015c1ec840507360e7c23082d9012604a429c409381260ddc17c41d387960b6c09e837a80670e3c019415b87e208fa00ac507002a084428183d3040101e61e3800d081213ec1d2401583d213c413584ef0356090427e84f30a12005427f82d30a0e0edc27b81d509820224302832d0a060f4c2ef81d300c2056c03c810f03ee04740cf41d589e6075c28340158a12141c1db84f709e604bc08381d5002a076a135c26b0a0d075e0eb850284d70f5c27982230a06080610083b708110966093812301bd090628484f70a06141c1f780b70396074a102c2d702960bd20e5c0a5039508060e9816d03f10006052800083af0f4c0eb41bf86de06fc1e841f9876e11aa0f5c3b700b907a60f484f709ae13cc0b7c03502dd07a627984d7004a00d428181f5004207a20f2c1f5039901761e9805c83af) (ReplayFast.packedGroup 6 0x11c10c834d015a05b4039401b807e005403083b7008e005c0058029013a07dc00d80490382018c1178043007a009c03381c302da043c20582550072087417082c7015d010e0518051008601c2024c061076e011c0e98007021e070a001c0490005006e1db8219032e006c130403d80ca00f2020c2170bd500fe1db804701a207a4205400380c2002c07b80d5000606a201bc0bb09b500a6030805f0051008e111804703f601d42a6807700aa06dc03c822900b100760278055013100661db8036802f000400b803f001601840658091003a043c011811300320132014c1170141008e01f82d902ce02c4042821c803b043c0ac8194802f005c000801d076e030426d401d802e00041db80c1003a016c26f8001002e06340038015005207141db80c10082023c00281df04160b3c0f48023014d00de02d806701e500a600b8001001600a401b805b00ce014a01bc017006e0002014c3b7018200fc014405388c2034c2854037876e030426c83b701560332014c07b09b1007602b84de802f018401f800b00020edc06180a500a602dc00b805b00ce01ac01b81c5012600740f481c3021e00a40e9827501fa02fa01bc0a509be0edc05b8061001601bc01b80970202035c0878029043a01f413a4037876e00fc005806f00aa026402c806701060b641108036814b030c01f80570152029404d8067075d02fe03e80e681630ffc0584037817e08a2017c02503e600ba001c0370005033608d80028123024400140c9823e000a018c03100050306095800280f701ec001406d80da000a05fc0fb000502f60848002817707240014015802a000a017c02f000502d60aa80028167036c00140b1837e000a057c1eb0005015e02b8002815b056c00140ab82de000a049c093000502a60e58002807700ec00140a3822a000a04dc09b000502860ce8002805b00b4001400b8016000a04ec10d000502660a48002812f057c001408f8252000a046c0cf0005016602c8002811704e400140398072000a013c0270005021e0a18002810b027400140838502000a040c15d000501e60b28002807b00f400140778336000a03ac3eb000501be233800280cf0e6c00140658276000a02dc39f000501560a28002809f0f6c001404787a6000a020c27b000500fe1ec8002806705dc033402b800600940d081f5005d00a600183d902ee043c0ac82d90241007e161819e803b0864102400d80c20034025809e803708bc08c81d2803305dc0ac82d9040201dc073832a800f01840ba8006802f052c07b817100de0652007c10f033d000e001859e800f012c0e840038a8a00640018401043207a40ed821109ce001c25b800f0b06005c29781ed006614542b2801b0b1a0b5c107838f0115006e0ea844b0622078423a8083035a02d4221827100c208c4119810b0132074a007c00300321004273800f002f148c0fa820d003a063408c805f045e0662007c00303d2001c25b80330a2a0864297856503aa112c188801903b607b400780870b1a06441c8802a800f0064001840509ce007c0ff8123000e160c065808f032a03dc08c805b045e018c131400789ce007c291812303fe00cc28a8003043214bc0d6801903b607b420081e90422154c1728089010e17ac020819108a20cbc198838d071e10940f3820f08be16342b285c9008a051c093826700ea005c05640038052001c019851509ce03bc0018523096e129c1db80530b0617fc22583110aca01e400d852f0056163400780b0805704bc07b816280370184023801b00be07da014c007006614542738213042e14bc054801b840e00ac00d8260800f00cc28a84e70006148c0d580ef096e00642a984a7035e04fc0c883f3041605b401f85830ab60ed41dd810f000e074c19585b30462065c03180e10896114424e852f00ca02fc22e8425016600a40f88202800f00cc28a810f03a60cac286819700c6069c2978125042a039402780dd0156001c0bf8084808f065c0e840198032011c1f880b68033015400c812309ce03bc00f81ff0806159409380450176065403a810301ee032200cc01901a2082200cc055076a0ee402383f1010210340ed84e70096073c00c4081896e020402a84030b0600cc28a804707e2139c0258003041e041c291858d001e14ba040c055076a0ee402383f109ce012c0e781d10732065c0bc40558b06011c1f880330a2a093407f8409080e14bc10981e9065a06b4044860505a6012c107858c8083160c01985150246071c22884250ba216342b280410a46139c05e8231093a07fc05780ba808f01542c183d5008e06441a2818880ab011c0c88081077a077402a82190a5e021c291818d03ca139a043c105006614542b280f5034a12dc007858d01ee063a040c04703220edc128404787e605b42068407076a011a033c10f0419011e08781d304ae018c0fe819e8067139c2a2859f03f6088c078402b82e601840e9401d831a00940e8401b823208ba00cc1d1029e0e62000c59f001613ac2b4802b0976006c0a880d7006a149c0198519000200642c8801d025e035401b80f7060d00de1dd82df022a086a000c0330a3200ac25d8083010e161c0748000803302d430184590572115c23785ab035615a42cf84310c02033409b801900ce176c01b8587085e0b4c2f680e3088d00ce275802b0036035c2b4859f0016)) (q (ReplayFast.packedGroup 4 0xc012800b0136001c007800909b600d401680a3001a0064008817d015e0b8410d8081026900261db8047004a005c00581b9030207bc03f806902ae05ec0464007876e011c05e81a3081100160018001008e00ac26f8001008e000c015800b01360054002818d000e00cc0098009003d00160238025037a0014057809905c202ca00fc14d0452021a00ec1b1009e009401a802f011607cc04680c4803700c4022803a80330ef405181ba801f0094005805f018d000e0008003001e009c00c8073076e011c0b6809508150066025800d02620322007c0010006003c1db8047001602ec02a801d00b2016c0338061005200640be801b004208a405a800902da043c0e985af0b9a007a010c3b7008e0884059401b80aa002c0da80b88033011c0d9813d02da0062007c2230046044401380ad00e5000e000800f09b6009c03083b7008e002c01480030092094c2d785cd0232008402581c302da14340cf819505c20b0c0518297043a019402c40038a72147c001801b0176005c29f850b0112010422884250a821744196805c8037011c06881ef0699003e000800f0036137a013c3b70139003e000801b00c2011c04d80270092018c0d38125023a00e40b0812d0266026400c816d001d00e60248061076e011c005800d013e070c0c280d8804f) (q (ReplayFast.packedGroup 1 0xc003804700f6136a003c01b0039001600285390002001400383b7008e000c012809b006e136c01a800d00da1184075810f03f1001e29c8001008e) (ReplayFast.packedGroup 0 0x50002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368967 : (runProg 5 (evenMask 217) (s2368967,get4 s2368967 0) p2368967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h56 h60 h64
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u54 := (R u64 (R u56 (R u52 Z2870 52) 56) 64)
  have u24 := (R u64 (R u56 (R u52 Z2877 52) 56) 64)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u64 (R u60 (R u52 Z3057 52) 60) 64)
  have u58 := (R u64 (R u60 (R u52 Z3063 52) 60) 64)
  have u44 := (R u64 (R u60 (R u52 Z3069 52) 60) 64)
  have u28 := (R u64 (R u60 (R u52 Z3070 52) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u56 Z3269 56) 60) 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u32 := (R u64 (R u60 (R u56 Z3282 56) 60) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2368967 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1468,Z3193,(R (R u1 Z18 1) u5 5)⟩,⟨Z440,Z1755,Z3823,Z440⟩,⟨(R u71 Z748 71),(R (R Z2193 u44 44) u59 59),(R Z4010 u48 48),(R u71 Z748 71)⟩,⟨Z1076,(R Z2641 u116 116),(R Z4133 u48 48),Z1076⟩⟩,⟨⟨(R u65 Z65 65),Z1537,Z3318,(R u65 Z65 65)⟩,⟨Z483,(R Z1870 u116 116),Z3920,Z483⟩,⟨Z802,Z2276,(R Z4043 u48 48),Z802⟩,⟨Z1213,Z2797,(R (R Z4157 u50 50) u63 63),Z1213⟩⟩,⟨⟨Z185,Z1585,Z3437,Z185⟩,⟨Z535,(R u37 (R u7 Z1973 7) 37),Z3961,Z535⟩,⟨Z903,Z2369,(R Z4071 u32 32),Z903⟩,⟨(R u121 Z1280 121),(R u121 Z2936 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1656 u128 128),Z3633,(R u71 Z330 71)⟩,⟨Z599,(R u121 Z2109 121),(R Z3988 u20 20),Z599⟩,⟨Z964,(R Z2482 u128 128),(R Z4106 u36 36),Z964⟩,⟨(R (R Z1364 u28 28) u59 59),(R u121 Z3037 121),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1475,(R Z3206 u128 128),(R u65 Z23 65)⟩,⟨Z459,(R (R Z1788 u36 36) u51 51),Z3868,Z459⟩,⟨Z759,Z2218,(R Z4016 u63 63),Z759⟩,⟨(R u7 Z1141 7),(R Z2645 u116 116),(R Z4139 u63 63),(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1544,Z3337,(R u7 (R u1 Z89 1) 7)⟩,⟨Z488,(R u37 (R Z1888 u5 5) 37),(R Z3928 u50 50),Z488⟩,⟨Z806,(R u101 Z2322 101),(R Z4049 u63 63),Z806⟩,⟨Z1235,Z2843,Z1235,Z1235⟩⟩,⟨⟨Z261,Z1592,Z3531,Z261⟩,⟨Z545,(R u101 (R u71 Z2000 71) 101),Z3969,Z545⟩,⟨Z908,Z2375,(R (R Z4077 u32 32) u62 62),Z908⟩,⟨(R (R Z1312 u28 28) u58 58),(R u121 Z2940 121),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z365 71),(R u37 (R u1 Z1672 1) 37),Z3665,(R u71 Z365 71)⟩,⟨(R Z647 u69 69),(R (R Z2141 u44 44) u58 58),(R (R Z3994 u20 20) u51 51),(R Z647 u69 69)⟩,⟨(R Z1018 u116 116),(R Z2487 u128 128),(R (R Z4112 u36 36) u62 62),(R Z1018 u116 116)⟩,⟨Z1389,(R u121 Z3041 121),Z1389,Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1500,(R Z3210 u128 128),(R u65 Z32 65)⟩,⟨Z472,Z1817,Z3898,Z472⟩,⟨Z790,Z2222,Z4024,Z790⟩,⟨(R u71 Z1163 71),(R u101 Z2732 101),(R Z4145 u62 62),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1553,Z3382,(R u71 (R u65 Z125 65) 71)⟩,⟨Z494,(R u101 (R Z1904 u69 69) 101),(R Z3938 u63 63),Z494⟩,⟨(R u65 Z849 65),Z2347,(R Z4060 u51 51),(R u65 Z849 65)⟩,⟨(R u121 Z1265 121),(R u57 Z2924 57),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R Z298 u69 69),Z1598,Z3569,(R Z298 u69 69)⟩,⟨Z573,Z2064,(R Z3975 u51 51),Z573⟩,⟨Z917,Z2411,(R Z4090 u48 48),Z917⟩,⟨Z1331,(R u121 Z2945 121),Z1331,Z1331⟩⟩,⟨⟨Z386,(R u101 (R u65 Z1704 65) 101),Z3713,Z386⟩,⟨(R u7 Z713 7),Z2164,Z4000,(R u7 Z713 7)⟩,⟨Z1025,(R u121 Z2525 121),(R Z4118 u48 48),Z1025⟩,⟨Z1421,(R u121 Z3136 121),Z1421,Z1421⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1530,(R Z3259 u128 128),(R u1 Z38 1)⟩,⟨Z479,Z1857,Z3906,Z479⟩,⟨Z797,Z2256,(R Z4032 u62 62),Z797⟩,⟨(R u71 Z1172 71),Z2748,(R (R Z4151 u48 48) u62 62),(R u71 Z1172 71)⟩⟩,⟨⟨Z179,Z1581,Z3390,Z179⟩,⟨Z523,(R u101 Z1937 101),(R Z3955 u51 51),Z523⟩,⟨Z892,Z2365,(R (R Z4067 u32 32) u36 36),Z892⟩,⟨(R u121 Z1274 121),(R u121 Z2932 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1644,Z3578,(R u7 (R Z317 u5 5) 7)⟩,⟨Z595,(R u121 Z2096 121),(R Z3981 u20 20),Z595⟩,⟨Z948,Z2424,(R Z4094 u51 51),Z948⟩,⟨Z1338,(R u121 Z2980 121),Z1338,Z1338⟩⟩,⟨⟨(R u65 Z421 65),Z1750,Z3722,(R u65 Z421 65)⟩,⟨(R u71 Z739 71),Z2168,Z4006,(R u71 Z739 71)⟩,⟨(R Z1070 u69 69),(R Z2588 u116 116),(R Z4128 u62 62),(R Z1070 u69 69)⟩,⟨Z1428,(R u121 Z3143 121),Z1428,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1470,Z3203,(R u65 Z19 65)⟩,⟨Z452,Z1758,Z3830,Z452⟩,⟨(R u71 Z749 71),(R (R Z2194 u44 44) u59 59),(R Z4011 u50 50),(R u71 Z749 71)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z2642 u116 116),(R Z4134 u50 50),(R (R Z1098 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z69 65),Z1539,Z3321,(R u65 Z69 65)⟩,⟨Z485,(R u37 Z1873 37),Z3924,Z485⟩,⟨Z803,(R u37 Z2287 37),(R Z4044 u50 50),Z803⟩,⟨Z1219,Z2799,(R (R Z4160 u51 51) u62 62),Z1219⟩⟩,⟨⟨Z186,Z1586,Z3439,Z186⟩,⟨Z540,(R u101 (R u71 Z1988 71) 101),(R Z3965 u32 32),Z540⟩,⟨Z904,Z2371,(R (R Z4072 u32 32) u48 48),Z904⟩,⟨Z1282,(R u121 Z2937 121),Z1282,Z1282⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1657 u128 128),Z3645,(R u71 (R Z333 u69 69) 71)⟩,⟨Z605,Z2112,(R Z3989 u20 20),Z605⟩,⟨Z968,(R Z2484 u128 128),(R (R Z4107 u36 36) u48 48),Z968⟩,⟨(R (R Z1365 u28 28) u59 59),(R u121 Z3038 121),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1495,(R Z3207 u128 128),(R u65 Z25 65)⟩,⟨Z460,Z1799,Z3875,Z460⟩,⟨Z769,Z2219,(R Z4019 u32 32),Z769⟩,⟨(R u7 Z1146 7),Z2646,(R Z4140 u48 48),(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1546,Z3339,(R u7 (R u1 Z100 1) 7)⟩,⟨Z490,(R u101 Z1891 101),(R Z3929 u51 51),Z490⟩,⟨(R u1 Z814 1),Z2325,Z4054,(R u1 Z814 1)⟩,⟨(R u57 Z1239 57),Z2847,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z264,Z1594,Z3563,Z264⟩,⟨Z546,Z2048,Z3970,Z546⟩,⟨Z910,Z2382,(R (R Z4078 u32 32) u63 63),Z910⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z2942 121),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 (R u65 Z1692 65) 101),Z3670,(R u71 Z366 71)⟩,⟨Z652,(R Z2142 u58 58),(R (R Z3997 u20 20) u62 62),Z652⟩,⟨(R Z1020 u116 116),(R u121 Z2516 121),(R (R Z4113 u36 36) u63 63),(R Z1020 u116 116)⟩,⟨Z1390,(R u57 Z3123 57),Z1390,Z1390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1505,Z3256,(R u65 Z33 65)⟩,⟨Z473,Z1846,(R Z3900 u20 20),Z473⟩,⟨Z791,Z2250,(R Z4027 u48 48),Z791⟩,⟨(R u71 Z1167 71),(R u101 Z2734 101),(R Z4146 u63 63),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1564,Z3384,(R u71 (R u65 Z126 65) 71)⟩,⟨Z499,(R u37 Z1910 37),Z3949,Z499⟩,⟨(R u65 Z851 65),Z2356,(R Z4063 u62 62),(R u65 Z851 65)⟩,⟨(R u121 Z1268 121),(R u57 Z2925 57),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u7 Z306 7),Z1600,Z3570,(R u7 Z306 7)⟩,⟨Z577,(R u57 Z2067 57),(R Z3978 u62 62),Z577⟩,⟨(R (R Z940 u20 20) u51 51),Z2414,(R Z4091 u50 50),(R (R Z940 u20 20) u51 51)⟩,⟨Z1335,(R u121 Z2977 121),Z1335,Z1335⟩⟩,⟨⟨Z410,Z1712,Z3715,Z410⟩,⟨(R u7 Z722 7),Z2165,(R Z4002 u32 32),(R u7 Z722 7)⟩,⟨Z1028,(R u121 Z2529 121),(R Z4120 u50 50),Z1028⟩,⟨Z1422,(R u121 Z3137 121),Z1422,Z1422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1533,(R Z3260 u128 128),(R u1 Z39 1)⟩,⟨Z480,Z1866,(R Z3910 u32 32),Z480⟩,⟨Z798,Z2260,(R Z4033 u63 63),Z798⟩,⟨(R u71 Z1174 71),Z2784,(R (R Z4152 u48 48) u63 63),(R u71 Z1174 71)⟩⟩,⟨⟨Z181,Z1582,Z3408,Z181⟩,⟨Z525,(R u101 Z1939 101),(R Z3958 u62 62),Z525⟩,⟨Z894,Z2366,(R Z4068 u32 32),Z894⟩,⟨(R u121 Z1276 121),(R u121 Z2933 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z320 71),Z1646,Z3579,(R u71 Z320 71)⟩,⟨Z596,(R u121 Z2100 121),(R (R Z3984 u20 20) u32 32),Z596⟩,⟨Z950,Z2427,(R Z4100 u62 62),Z950⟩,⟨Z1340,(R u121 Z2981 121),Z1340,Z1340⟩⟩,⟨⟨(R u65 Z422 65),Z1752,Z3724,(R u65 Z422 65)⟩,⟨(R u71 Z740 71),Z2169,Z4007,(R u71 Z740 71)⟩,⟨(R Z1072 u69 69),(R Z2589 u116 116),(R Z4129 u62 62),(R Z1072 u69 69)⟩,⟨Z1431,(R u121 Z3144 121),Z1431,Z1431⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1471,Z3204,(R u65 Z21 65)⟩,⟨Z453,Z1760,Z3854,Z453⟩,⟨(R u71 Z751 71),(R (R Z2195 u44 44) u59 59),(R Z4012 u51 51),(R u71 Z751 71)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z2643 u116 116),(R Z4135 u51 51),(R (R Z1102 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z70 65),Z1541,Z3322,(R u65 Z70 65)⟩,⟨Z486,(R u37 Z1879 37),(R Z3926 u48 48),Z486⟩,⟨Z804,(R u101 Z2317 101),(R Z4045 u51 51),Z804⟩,⟨Z1220,(R Z2802 u120 120),(R (R Z4161 u51 51) u63 63),Z1220⟩⟩,⟨⟨Z187,Z1588,Z3469,Z187⟩,⟨Z541,(R u101 (R u71 Z1997 71) 101),Z3967,Z541⟩,⟨Z905,Z2372,(R (R Z4073 u32 32) u50 50),Z905⟩,⟨Z1288,(R u121 Z2938 121),Z1288,Z1288⟩⟩,⟨⟨Z334,(R Z1658 u128 128),Z3661,Z334⟩,⟨Z632,Z2117,(R (R Z3992 u20 20) u48 48),Z632⟩,⟨Z969,(R Z2485 u128 128),(R (R Z4108 u36 36) u50 50),Z969⟩,⟨Z1378,(R u121 Z3039 121),Z1378,Z1378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1496,(R Z3208 u128 128),(R u65 Z26 65)⟩,⟨Z469,Z1813,Z3881,Z469⟩,⟨(R (R Z782 u32 32) u48 48),Z2220,Z4021,(R (R Z782 u32 32) u48 48)⟩,⟨(R u71 Z1158 71),Z2700,(R Z4141 u50 50),(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1547,Z3351,(R u7 (R u1 Z101 1) 7)⟩,⟨Z491,(R u101 Z1898 101),(R Z3930 u51 51),Z491⟩,⟨(R u65 Z840 65),Z2329,(R Z4058 u48 48),(R u65 Z840 65)⟩,⟨(R u57 Z1242 57),Z2850,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z267,Z1595,Z3564,Z267⟩,⟨(R (R Z569 u28 28) u44 44),Z2055,(R Z3973 u48 48),(R (R Z569 u28 28) u44 44)⟩,⟨Z911,(R (R Z2406 u48 48) u63 63),Z4083,Z911⟩,⟨Z1320,(R u121 Z2943 121),Z1320,Z1320⟩⟩,⟨⟨(R u71 Z367 71),(R u101 (R u65 Z1698 65) 101),Z3707,(R u71 Z367 71)⟩,⟨Z690,(R (R Z2143 u44 44) u58 58),(R (R Z3998 u20 20) u63 63),Z690⟩,⟨(R Z1021 u116 116),(R u121 Z2519 121),Z4114,(R Z1021 u116 116)⟩,⟨Z1391,(R u57 Z3124 57),Z1391,Z1391⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1506,Z3257,(R (R u65 Z34 65) u69 69)⟩,⟨Z476,Z1848,Z3902,Z476⟩,⟨Z794,Z2251,(R Z4028 u50 50),Z794⟩,⟨(R u71 Z1169 71),(R u101 Z2736 101),(R (R Z4147 u48 48) u50 50),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1565,Z3385,(R u71 (R u65 Z127 65) 71)⟩,⟨Z503,(R u101 Z1934 101),(R Z3953 u48 48),Z503⟩,⟨Z859,Z2358,(R Z4064 u63 63),Z859⟩,⟨(R u121 Z1270 121),(R u121 Z2930 121),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨(R u7 Z315 7),Z1633,Z3572,(R u7 Z315 7)⟩,⟨Z583,(R u57 Z2074 57),(R Z3979 u63 63),Z583⟩,⟨Z944,Z2418,(R Z4092 u50 50),Z944⟩,⟨Z1336,(R u121 Z2978 121),Z1336,Z1336⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1735 u36 36) u50 50),Z3716,(R u65 Z415 65)⟩,⟨(R u71 Z733 71),Z2166,Z4004,(R u71 Z733 71)⟩,⟨Z1032,(R u121 Z2532 121),(R Z4122 u51 51),Z1032⟩,⟨Z1425,(R u121 Z3138 121),Z1425,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1535,(R Z3261 u128 128),(R u65 Z63 65)⟩,⟨Z481,(R Z1868 u116 116),Z3914,Z481⟩,⟨Z800,Z2262,Z4034,Z800⟩,⟨(R u71 Z1175 71),Z2788,(R (R Z4153 u50 50) u51 51),(R u71 Z1175 71)⟩⟩,⟨⟨Z183,Z1583,Z3432,Z183⟩,⟨Z526,(R u101 Z1941 101),(R Z3959 u63 63),Z526⟩,⟨Z899,Z2367,(R Z4069 u32 32),Z899⟩,⟨(R u121 Z1277 121),(R u121 Z2934 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1654 u128 128),Z3589,(R u71 Z321 71)⟩,⟨Z597,(R u121 Z2102 121),(R Z3986 u20 20),Z597⟩,⟨Z952,Z2465,(R Z4102 u63 63),Z952⟩,⟨Z1341,(R u121 Z2982 121),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z430 65),Z1753,Z3754,(R u65 Z430 65)⟩,⟨(R u71 Z745 71),Z2170,Z4008,(R u71 Z745 71)⟩,⟨(R Z1073 u69 69),(R Z2591 u116 116),(R Z4130 u63 63),(R Z1073 u69 69)⟩,⟨Z1434,(R u121 Z3149 121),Z1434,Z1434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1474,(R Z3205 u128 128),(R u65 Z22 65)⟩,⟨Z456,Z1765,Z3866,Z456⟩,⟨Z758,Z2217,(R Z4015 u62 62),Z758⟩,⟨Z1123,(R Z2644 u116 116),(R Z4138 u62 62),Z1123⟩⟩,⟨⟨(R u65 Z71 65),Z1542,Z3328,(R u65 Z71 65)⟩,⟨Z487,(R u37 Z1880 37),(R Z3927 u50 50),Z487⟩,⟨Z805,(R u101 Z2320 101),(R Z4048 u62 62),Z805⟩,⟨Z1225,(R Z2803 u120 120),(R (R Z4167 u62 62) u63 63),Z1225⟩⟩,⟨⟨Z189,Z1589,Z3498,Z189⟩,⟨Z544,(R u101 (R u71 Z1999 71) 101),(R Z3968 u36 36),Z544⟩,⟨Z906,Z2374,(R (R Z4074 u32 32) u51 51),Z906⟩,⟨(R (R Z1311 u28 28) u58 58),(R u121 Z2939 121),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z339 7),(R u37 (R u1 Z1666 1) 37),Z3663,(R u7 Z339 7)⟩,⟨(R Z646 u69 69),(R (R Z2140 u44 44) u58 58),(R (R Z3993 u20 20) u50 50),(R Z646 u69 69)⟩,⟨Z1017,(R Z2486 u128 128),(R (R Z4109 u36 36) u51 51),Z1017⟩,⟨Z1388,(R u121 Z3040 121),Z1388,Z1388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1499,Z3209,(R u65 Z31 65)⟩,⟨Z470,Z1814,Z3896,Z470⟩,⟨Z787,Z2221,Z4023,Z787⟩,⟨(R u71 Z1161 71),(R u101 Z2729 101),(R Z4142 u51 51),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1552,Z3352,(R u71 (R u65 Z115 65) 71)⟩,⟨Z493,(R u101 Z1901 101),(R Z3936 u62 62),Z493⟩,⟨(R u65 Z843 65),Z2336,(R Z4059 u50 50),(R u65 Z843 65)⟩,⟨(R u57 Z1248 57),(R Z2855 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z287,Z1597,Z3568,Z287⟩,⟨(R (R Z570 u28 28) u44 44),(R Z2060 u120 120),(R Z3974 u50 50),(R (R Z570 u28 28) u44 44)⟩,⟨Z915,Z2409,Z4088,Z915⟩,⟨Z1326,(R u121 Z2944 121),Z1326,Z1326⟩⟩,⟨⟨(R u71 Z368 71),(R u101 (R u65 Z1703 65) 101),Z3708,(R u71 Z368 71)⟩,⟨Z704,Z2152,Z3999,Z704⟩,⟨(R Z1022 u116 116),(R u121 Z2523 121),Z4116,(R Z1022 u116 116)⟩,⟨Z1392,(R u121 Z3132 121),Z1392,Z1392⟩⟩⟩,⟨⟨⟨Z35,Z1517,(R Z3258 u128 128),Z35⟩,⟨Z477,Z1855,Z3904,Z477⟩,⟨Z796,Z2254,(R Z4029 u51 51),Z796⟩,⟨(R u71 Z1171 71),(R u101 Z2742 101),(R (R Z4148 u48 48) u51 51),(R u71 Z1171 71)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1580,Z3386,(R (R Z164 u20 20) u36 36)⟩,⟨Z522,(R u101 Z1936 101),(R Z3954 u50 50),Z522⟩,⟨Z864,Z2361,(R Z4066 u32 32),Z864⟩,⟨(R u121 Z1271 121),(R u121 Z2931 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u7 Z316 7),Z1635,Z3574,(R u7 Z316 7)⟩,⟨Z593,(R u121 Z2093 121),(R Z3980 u20 20),Z593⟩,⟨Z947,Z2420,(R Z4093 u51 51),Z947⟩,⟨Z1337,(R u121 Z2979 121),Z1337,Z1337⟩⟩,⟨⟨(R u65 Z418 65),Z1749,Z3718,(R u65 Z418 65)⟩,⟨(R u71 Z736 71),Z2167,(R Z4005 u36 36),(R u71 Z736 71)⟩,⟨Z1058,Z2586,(R Z4123 u51 51),Z1058⟩,⟨Z1426,(R u121 Z3142 121),Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1536,(R Z3262 u128 128),(R u65 Z64 65)⟩,⟨Z482,(R Z1869 u116 116),Z3919,Z482⟩,⟨Z801,Z2267,(R Z4035 u32 32),Z801⟩,⟨Z1209,Z2796,(R (R Z4156 u50 50) u62 62),Z1209⟩⟩,⟨⟨Z184,Z1584,Z3433,Z184⟩,⟨Z529,(R u37 (R u7 Z1971 7) 37),(R Z3960 u20 20),Z529⟩,⟨Z902,Z2368,(R Z4070 u32 32),Z902⟩,⟨(R u121 Z1279 121),(R u121 Z2935 121),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1655 u128 128),Z3632,(R u71 Z327 71)⟩,⟨Z598,(R u121 Z2106 121),(R (R Z3987 u20 20) u36 36),Z598⟩,⟨Z961,Z2470,(R Z4103 u36 36),Z961⟩,⟨(R (R Z1363 u28 28) u59 59),(R u121 Z3036 121),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z431 65),Z1754,Z3763,(R u65 Z431 65)⟩,⟨(R u71 Z746 71),(R (R Z2191 u44 44) u59 59),Z4009,(R u71 Z746 71)⟩,⟨(R Z1075 u69 69),Z2592,(R Z4131 u63 63),(R Z1075 u69 69)⟩,⟨Z1437,(R u121 Z3150 121),Z1437,Z1437⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2368967 ok2368967)
