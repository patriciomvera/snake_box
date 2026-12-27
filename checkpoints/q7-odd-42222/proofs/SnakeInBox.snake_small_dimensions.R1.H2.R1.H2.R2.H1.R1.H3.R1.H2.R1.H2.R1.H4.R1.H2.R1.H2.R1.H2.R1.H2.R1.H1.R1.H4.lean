import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s1832430 : Store4 := (node (node (node (node (node (lf 155653) (lf 16711622839) (lf 131407277777095) (lf 3375461)) (node (lf 14161207443) (lf 99135754527523827993837576) (lf 140203773485231) (lf 117661166649416)) (node (lf 4228112407) (lf 972894631594852500) (lf 113643749955258445950943288) (lf 4228112407)) (node (lf 7315169293) (lf 1843413) (lf 3375385) (lf 7315169293))) (node (node (lf 13221568645) (lf 4228309023) (lf 62129454243913) (lf 3441009)) (node (lf 30238247673875) (lf 876635) (lf 958563) (lf 126458870415456)) (node (lf 6509830169) (lf 9076798001593970114710) (lf 69826438225983) (lf 6509830169)) (node (lf 16040583343) (lf 140202833862875) (lf 3473719) (lf 16040583343))) (node (node (lf 106501) (lf 11806492702015035408416) (lf 1117024664621465828) (lf 3219847)) (node (lf 1253401) (lf 62128917192721) (lf 2023603) (lf 1253401)) (node (lf 11476967587) (lf 66526426865689) (lf 8658034801) (lf 11476967587)) (node (lf 1499315) (lf 15101321377) (lf 3227975) (lf 1499315))) (node (node (lf 5436219409) (lf 1026937276964839556) (lf 1957999) (lf 1638472)) (node (lf 7969822190145161576584) (lf 14698602707) (lf 7986798679) (lf 7969822190145161576584)) (node (lf 56628540203047) (lf 119311307448473) (lf 3547567) (lf 56628540203047)) (node (lf 93696104703966975552176150) (lf 107598678076773038304280612) (lf 3359063) (lf 93696104703966975552176150)))) (node (node (node (lf 1335429) (lf 1414197357364789274) (lf 131407143297191) (lf 3506533)) (node (lf 5704425491) (lf 128107132035271) (lf 1974385) (lf 139651399532616)) (node (lf 10805829787) (lf 103367511432038939215151126) (lf 113643749955257345633878072) (lf 10805829787)) (node (lf 4228243495) (lf 1826911) (lf 3391773) (lf 4228243495))) (node (node (lf 13745036271621) (lf 69823216672815) (lf 66527500738633) (lf 3539313)) (node (lf 47832447049751) (lf 15705260236) (lf 974947) (lf 131956697071716)) (node (lf 6509830169) (lf 66526426882133) (lf 115457138711704186097745982) (lf 6509830169)) (node (lf 401425) (lf 140202699612375) (lf 3391803) (lf 401425))) (node (node (lf 385041) (lf 55530505183301) (lf 1925227) (lf 3408255)) (node (lf 84628054252200188107210772) (lf 132506252353737) (lf 135255098540210) (lf 84628054252200188107210772)) (node (lf 15235080355) (lf 119311441764553) (lf 3195139) (lf 15235080355)) (node (lf 1515699) (lf 7181475939) (lf 3162443) (lf 1515699))) (node (node (lf 14026940553) (lf 179227241021511) (lf 69826572574767) (lf 1867876)) (node (lf 253979) (lf 1744981) (lf 16712130791) (lf 253979)) (node (lf 127005875298467) (lf 136904298930329) (lf 3227913) (lf 127005875298467)) (node (lf 105015642742935) (lf 127558718603460) (lf 3490135) (lf 105015642742935)))) (node (node (node (lf 872488965) (lf 516143) (lf 9076843046387410583718) (lf 3424615)) (node (lf 10268876947) (lf 119310502109321) (lf 111225898279994892218925104) (lf 131955623329876)) (node (lf 12819095703) (lf 122610110881991) (lf 1121531562716496056) (lf 12819095703)) (node (lf 11879702699) (lf 69825498701911) (lf 3211559) (lf 11879702699))) (node (node (lf 1188963496839159812) (lf 105015575691422) (lf 128108608659657) (lf 3375481)) (node (lf 100615582834835) (lf 1712333) (lf 1007699) (lf 136354877866086)) (node (lf 123156108132504) (lf 53332287348761) (lf 140204243271870) (lf 123156108132504)) (node (lf 16107577518) (lf 1843297) (lf 3408193) (lf 16107577518))) (node (node (lf 1433759) (lf 55531042021381) (lf 7449960491) (lf 3539327)) (node (lf 84122774184073) (lf 1728595) (lf 2023543) (lf 84122774184073)) (node (lf 6778298403) (lf 136904298930391) (lf 3326211) (lf 6778298403)) (node (lf 101167016476820) (lf 15504023779) (lf 3178833) (lf 101167016476820))) (node (node (lf 7674638256168252833928) (lf 15436677319) (lf 13503584177088541573166) (lf 2080894)) (node (lf 1279039888104259596) (lf 12544308436063486623764) (lf 17114783959) (lf 1279039888104259596)) (node (lf 385067) (lf 9150593986187708924056) (lf 3260687) (lf 385067)) (node (lf 9076626847213796245654) (lf 127558718357668) (lf 3342687) (lf 9076626847213796245654)))) (node (node (node (lf 4630618117) (lf 4228309023) (lf 62129454243941) (lf 3211631)) (node (lf 14295441557) (lf 8560226109437932765320) (lf 1085498367650955440) (lf 126458199326806)) (node (lf 2214846489) (lf 8191327264458147414166) (lf 1040507) (lf 2214846489)) (node (lf 12819226795) (lf 69825364418591) (lf 3457327) (lf 12819226795))) (node (node (lf 110511187435657) (lf 1441185969377509408) (lf 136905372803301) (lf 3473785)) (node (lf 118209782161559) (lf 53331750395977) (lf 679987) (lf 139654620758136)) (node (lf 6644080675) (lf 66526963769429) (lf 8658083961) (lf 6644080675)) (node (lf 3691405347) (lf 106390194929471083827036192) (lf 3522881) (lf 3691405347))) (node (node (lf 2214731785) (lf 125908377215173) (lf 7315742821) (lf 126454038577176)) (node (lf 6789122479188201341064) (lf 6107619411) (lf 8121147447) (lf 6789122479188201341064)) (node (lf 125355399856260) (lf 136903762043033) (lf 3457285) (lf 125355399856260)) (node (lf 30239992635415) (lf 15504007331) (lf 3424597) (lf 30239992635415))) (node (node (lf 5570207763) (lf 40136939708425) (lf 140203907735783) (lf 126456051843126)) (node (lf 1302559) (lf 14564368595) (lf 16577650871) (lf 1302559)) (node (lf 15704899755) (lf 15101288661) (lf 3211543) (lf 15704899755)) (node (lf 3825655833) (lf 108203214782563847118798918) (lf 3473761) (lf 3825655833))))) (node (node (node (node (lf 286725) (lf 136901614297241) (lf 131407277777063) (lf 3391845)) (node (lf 7748434236364146507923) (lf 114912455614661) (lf 1080995317913796782) (lf 123158724870216)) (node (lf 6375596055) (lf 1761367) (lf 113643749955258445950812216) (lf 6375596055)) (node (lf 3288719403) (lf 1843405) (lf 3408153) (lf 3288719403))) (node (node (lf 13221666949) (lf 8523341879) (lf 66527500755017) (lf 3457393)) (node (lf 30238650343447) (lf 181426532859980) (lf 958547) (lf 131956428636256)) (node (lf 270353) (lf 1777753) (lf 115457138711704186634747998) (lf 270353)) (node (lf 1450033) (lf 140202833862871) (lf 3506487) (lf 1450033))) (node (node (lf 630797) (lf 1441222253261226016) (lf 1080992019110461640) (lf 3416479)) (node (lf 31337759301653) (lf 12396716465226405969936) (lf 1859795) (lf 31337759301653)) (node (lf 12013838499) (lf 66526963769417) (lf 8658034785) (lf 12013838499)) (node (lf 1466531) (lf 1013431976446263456) (lf 3342663) (lf 1466531))) (node (node (lf 82209907429036952849055752) (lf 1630279) (lf 69826572574827) (lf 1736788)) (node (lf 7969822190145161560200) (lf 14430134419) (lf 7986798647) (lf 7969822190145161560200)) (node (lf 1324087980348203042) (lf 136903762026649) (lf 3383707) (lf 1324087980348203042)) (node (lf 105015777091751) (lf 107598678058756990325784612) (lf 3408215) (lf 105015777091751)))) (node (node (node (lf 1335443) (lf 1414197357364723738) (lf 9076870068535266394310) (lf 3539301)) (node (lf 1677893637) (lf 114912455614601) (lf 62129856946257) (lf 117661971955796)) (node (lf 12819112095) (lf 103367511405016791359471638) (lf 136905708339416) (lf 12819112095)) (node (lf 7449468967) (lf 53332690034775) (lf 3440925) (lf 7449468967))) (node (node (lf 40133315338245) (lf 69823216672799) (lf 66528037642313) (lf 3359091)) (node (lf 10256632915856673923090) (lf 5436448837) (lf 974931) (lf 136354743648356)) (node (lf 6509830161) (lf 48934106603545) (lf 115457138711701987074490430) (lf 6509830161)) (node (lf 925745) (lf 140202699579551) (lf 3522875) (lf 925745))) (node (node (lf 148437157003280) (lf 55531042054213) (lf 7449976939) (lf 3441023)) (node (lf 84628054252200188107210760) (lf 123709085524113) (lf 8121131109) (lf 84628054252200188107210760)) (node (lf 12013887651) (lf 136903762043093) (lf 3227907) (lf 12013887651)) (node (lf 1466533) (lf 6778806307) (lf 3195211) (lf 1466533))) (node (node (lf 11879587985) (lf 179227241136199) (lf 69826438324327) (lf 1884262)) (node (lf 221203) (lf 46734814781461) (lf 16712130775) (lf 221203)) (node (lf 127005875364007) (lf 136903761928345) (lf 3162383) (lf 127005875364007)) (node (lf 7010591510958326464662) (lf 127558718603428) (lf 3539287) (lf 7010591510958326464662)))) (node (node (node (lf 1409359877) (lf 516127) (lf 9076870068535266164902) (lf 3457383)) (node (lf 117108257235091) (lf 128107668906121) (lf 132507124957392) (lf 136353669906516)) (node (lf 14966579351) (lf 122610110881943) (lf 136904768684216) (lf 14966579351)) (node (lf 12819243183) (lf 53332690001951) (lf 3227943) (lf 12819243183))) (node (node (lf 1188989885118226436) (lf 139650795946142) (lf 136905372803303) (lf 3408249)) (node (lf 118207768879251) (lf 1679557) (lf 1007667) (lf 139653412798566)) (node (lf 123156108132496) (lf 66526426882121) (lf 140204243140798) (lf 123156108132496)) (node (lf 16107577488) (lf 12986944728738332016672) (lf 3440961) (lf 16107577488))) (node (node (lf 11678236816) (lf 11953940561512800755716) (lf 16040943843) (lf 1245208)) (node (lf 101715094462613) (lf 5839167571) (lf 8523817079) (lf 101715094462613)) (node (lf 6778298373) (lf 123709622509721) (lf 3350935) (lf 6778298373)) (node (lf 1499191) (lf 15772459235) (lf 3211601) (lf 1499191))) (node (node (lf 1204243) (lf 15436792007) (lf 132507192090855) (lf 109963377180726)) (node (lf 156132798840852) (lf 102762974708232082422267924) (lf 17114783927) (lf 156132798840852)) (node (lf 3154468899) (lf 6376087579) (lf 3293455) (lf 3154468899)) (node (lf 9076653869361651826838) (lf 1892455) (lf 3375457) (lf 9076653869361651826838)))) (node (node (node (lf 4630683653) (lf 8523341879) (lf 66527500755045) (lf 3285391)) (node (lf 14295408773) (lf 8560262138234951729288) (lf 132506722107568) (lf 131955757547606)) (node (lf 270367) (lf 9076798002144061571222) (lf 1007723) (lf 270367)) (node (lf 16040452267) (lf 12913153249393756520478) (lf 3359031) (lf 16040452267))) (node (node (lf 83572548509828) (lf 1441222253663944752) (lf 132506789388489) (lf 3506553)) (node (lf 118209782210711) (lf 62128917192781) (lf 111830139851395718072385586) (lf 118209782210711)) (node (lf 2886000675) (lf 53332287332377) (lf 8658083953) (lf 2886000675)) (node (lf 3691405331) (lf 12987084341976047943712) (lf 3547567) (lf 3691405331))) (node (node (lf 3288473609) (lf 117111478853765) (lf 62129722662989) (lf 131951596797976)) (node (lf 7969714099905612644488) (lf 5839151123) (lf 8523800679) (lf 7969714099905612644488)) (node (lf 1368103) (lf 136904298930389) (lf 3482023) (lf 1368103)) (node (lf 34638307581975) (lf 1053968771944571042) (lf 3473749) (lf 34638307581975))) (node (node (lf 1812127763) (lf 57729796874311) (lf 132507192058031) (lf 131953610063926)) (node (lf 2080595991) (lf 119311307530389) (lf 2039929) (lf 2080595991)) (node (lf 7315218469) (lf 1843419) (lf 3227927) (lf 7315218469)) (node (lf 8120639543) (lf 108203214782563847118798886) (lf 3490145) (lf 8120639543))))) (node (node (node (node (lf 141839281831940) (lf 16711622809) (lf 128108608413863) (lf 3424613)) (node (lf 1220629) (lf 110514274869385) (lf 1144046262788374702) (lf 131954818023496)) (node (lf 6375858207) (lf 48934106488855) (lf 113643491687329514818043960) (lf 6375858207)) (node (lf 4228259887) (lf 1745101) (lf 3424537) (lf 4228259887))) (node (node (lf 13221798021) (lf 8523341871) (lf 66528037642341) (lf 3482023)) (node (lf 47832447000599) (lf 1925325) (lf 958515) (lf 136354475212896)) (node (lf 6509830161) (lf 53332287348821) (lf 115457138711704186634747966) (lf 6509830161)) (node (lf 401455) (lf 123710025162911) (lf 3522871) (lf 401455))) (node (node (lf 13691363460) (lf 1613893) (lf 1117020816129425608) (lf 3359103)) (node (lf 48929945346069) (lf 12396716473473078755344) (lf 1859763) (lf 48929945346069)) (node (lf 15235063971) (lf 53332287234073) (lf 8657969249) (lf 15235063971)) (node (lf 1466515) (lf 1859683) (lf 3424585) (lf 1466515))) (node (node (lf 10805715081) (lf 56630687899719) (lf 69826572574823) (lf 1753174)) (node (lf 1269787) (lf 14698569875) (lf 7986667575) (lf 1269787)) (node (lf 1324114368627269666) (lf 136904298930377) (lf 3178761) (lf 1324114368627269666)) (node (lf 105015777091735) (lf 107598678076773038304034852) (lf 3424599) (lf 105015777091735)))) (node (node (node (lf 10872832132) (lf 1564735) (lf 9076870068535266394278) (lf 3359079)) (node (lf 5704458261) (lf 128107668906183) (lf 111225898279995991999184944) (lf 123159530176596)) (node (lf 14966595743) (lf 103367511432038939215052822) (lf 136905708339384) (lf 14966595743)) (node (lf 7449600047) (lf 69825498701915) (lf 3522845) (lf 7449600047))) (node (node (lf 40133852209157) (lf 140200551833775) (lf 132506789404901) (lf 3391859)) (node (lf 10256777031044749778962) (lf 5167947789) (lf 974899) (lf 139653278580836)) (node (lf 123705863954585) (lf 53332287348809) (lf 140203773386943) (lf 123705863954585)) (node (lf 7583703057) (lf 1008928926708973726) (lf 3350935) (lf 7583703057))) (node (node (lf 1302673) (lf 55530236715013) (lf 7449960547) (lf 3473791)) (node (lf 84628054252200188107194376) (lf 132505178546321) (lf 8121131093) (lf 84628054252200188107194376)) (node (lf 8338730055520019054755) (lf 119311441764505) (lf 3252619) (lf 8338730055520019054755)) (node (lf 1515685) (lf 7181492323) (lf 3244363) (lf 1515685))) (node (node (lf 14027071633) (lf 127008023060679) (lf 69826438324271) (lf 1966192)) (node (lf 745499) (lf 12544308436063486623812) (lf 16712130743) (lf 745499)) (node (lf 100067236438178) (lf 9150593986187843240136) (lf 3211535) (lf 100067236438178)) (node (lf 9076653869361651925158) (lf 1044961022799544484) (lf 3293535) (lf 9076653869361651925158)))) (node (node (node (lf 2483101701) (lf 1040447) (lf 9076870067985174806694) (lf 3506535)) (node (lf 14295408787) (lf 8560262142083443769540) (lf 132507124957360) (lf 139652204838996)) (node (lf 14966841503) (lf 122609976631495) (lf 8523833451) (lf 14966841503)) (node (lf 16040468655) (lf 69825498701855) (lf 3260711) (lf 16040468655))) (node (node (lf 84122371432581) (lf 4228325425) (lf 132506789404873) (lf 3424633)) (node (lf 100615985504407) (lf 1679501) (lf 811091) (lf 136355548954736)) (node (lf 123156108083344) (lf 48934106505241) (lf 140203706269886) (lf 123156108083344)) (node (lf 1466419) (lf 12987084341976450662432) (lf 3473729) (lf 1466419))) (node (node (lf 1187857) (lf 117111747322053) (lf 16040943787) (lf 100065759117336)) (node (lf 119307280507029) (lf 6107603027) (lf 8121147495) (lf 119307280507029)) (node (lf 15369281699) (lf 136903762043081) (lf 3416479) (lf 15369281699)) (node (lf 31339772796967) (lf 15369789603) (lf 3375445) (lf 31339772796967))) (node (node (lf 1812111379) (lf 1646665) (lf 140203907735787) (lf 117659958689846)) (node (lf 156132798840844) (lf 12544308434414017740820) (lf 16577781975) (lf 156132798840844)) (node (lf 11678343330) (lf 1827035) (lf 3326223) (lf 11678343330)) (node (lf 9076653868811560468630) (lf 61029942616103) (lf 3408225) (lf 9076653868811560468630)))) (node (node (node (lf 78582687194285503361908741) (lf 8523341871) (lf 57731273498697) (lf 3309935)) (node (lf 954846693886673028) (lf 8560262142083443769480) (lf 974965) (lf 136353804124246)) (node (lf 6509830175) (lf 9076770979996205891734) (lf 1007707) (lf 6509830175)) (node (lf 12819226791) (lf 12913288357382577635358) (lf 3408183) (lf 12819226791))) (node (node (lf 109960827576452) (lf 1441222253663944736) (lf 136904835899593) (lf 3539321)) (node (lf 819742003801809042) (lf 62128917192777) (lf 2023651) (lf 819742003801809042)) (node (lf 3422871587) (lf 66526426865737) (lf 8658083937) (lf 3422871587)) (node (lf 417827) (lf 15101321433) (lf 3178821) (lf 417827))) (node (node (lf 5435957257) (lf 954875284611965060) (lf 7584194661) (lf 139648178307096)) (node (lf 7969822190145161576596) (lf 14430150867) (lf 8523800663) (lf 7969822190145161576596)) (node (lf 56628003266595) (lf 123709622493337) (lf 3514795) (lf 56628003266595)) (node (lf 93696104730989123407855654) (lf 1876069) (lf 3490133) (lf 93696104730989123407855654))) (node (node (lf 5570256915) (lf 44535120437257) (lf 140203907735727) (lf 136351656640566)) (node (lf 4228112411) (lf 14564368581) (lf 70926621122617) (lf 4228112411)) (node (lf 3288637453) (lf 1794261) (lf 3277079) (lf 3288637453)) (node (lf 8120639513) (lf 108203214755541699262988326) (lf 3514795) (lf 8120639513))))) (node (node (node (node (lf 1204357) (lf 1414197357364789290) (lf 127008828350631) (lf 3457381)) (node (lf 1677893651) (lf 119311039013063) (lf 1144045712696983726) (lf 136352864600136)) (node (lf 86441664369572614550798358) (lf 103367511432038939215151174) (lf 113643749955258445145505848) (lf 86441664369572614550798358)) (node (lf 7449485359) (lf 123159933780172) (lf 3522841) (lf 7449485359))) (node (node (lf 1122313) (lf 8523341855) (lf 62129454227529) (lf 3506545)) (node (lf 47832446984211) (lf 1925339) (lf 1007735) (lf 126459138850916)) (node (lf 794657) (lf 48934106603593) (lf 115457138711704186634616894) (lf 794657)) (node (lf 7583703087) (lf 140202833862815) (lf 3359035) (lf 7583703087))) (node (node (lf 253969) (lf 46734412161093) (lf 1117024664621449416) (lf 3383707)) (node (lf 84626873552489231146975240) (lf 132506252353741) (lf 1728691) (lf 84626873552489231146975240)) (node (lf 11476983971) (lf 66526963769369) (lf 3187075) (lf 11476983971)) (node (lf 12282388643) (lf 6913040483) (lf 3490121) (lf 12282388643))) (node (node (lf 11879456905) (lf 179226167279687) (lf 62129856897071) (lf 1835104)) (node (lf 2080595987) (lf 981902380739747986) (lf 17114800375) (lf 2080595987)) (node (lf 100617059360931) (lf 123709622395033) (lf 3211529) (lf 100617059360931)) (node (lf 105015642841255) (lf 128108474425509) (lf 3473751) (lf 105015642841255)))) (node (node (node (lf 1089541) (lf 516151) (lf 8781695141208057757862) (lf 3408231)) (node (lf 5704425477) (lf 128106595147913) (lf 111225898279995991730552880) (lf 126458065109076)) (node (lf 12819095707) (lf 119311441748167) (lf 136905708208312) (lf 12819095707)) (node (lf 91277957943850287122169894) (lf 53332690034719) (lf 3490079) (lf 91277957943850287122169894))) (node (node (lf 40133852274697) (lf 140200551833759) (lf 136904835916005) (lf 3252619)) (node (lf 10256777044239291965458) (lf 14027432133) (lf 1007715) (lf 131956831289446)) (node (lf 123705863905425) (lf 66526963769431) (lf 140204243271902) (lf 123705863905425)) (node (lf 11879694480) (lf 1144037465621479582) (lf 3375425) (lf 11879694480))) (node (node (lf 1433745) (lf 55531042086981) (lf 8255299691) (lf 3506559)) (node (lf 88520954929301) (lf 132506252353681) (lf 7852564565) (lf 88520954929301)) (node (lf 1351717) (lf 123709622509769) (lf 3318163) (lf 1351717)) (node (lf 1351829) (lf 6913024035) (lf 3342667) (lf 1351829))) (node (node (lf 14027202705) (lf 14362935495) (lf 69826438291503) (lf 2031736)) (node (lf 1279039888104259596) (lf 12544182333624451366932) (lf 17114783975) (lf 1279039888104259596)) (node (lf 126455515504802) (lf 8265118743802991411352) (lf 3244303) (lf 126455515504802)) (node (lf 9076653869361651925142) (lf 125909249589412) (lf 3318163) (lf 9076653869361651925142)))) (node (node (node (lf 4630585349) (lf 4228309039) (lf 1908841) (lf 3539303)) (node (lf 10268876933) (lf 7969930299079227113608) (lf 132507124760752) (lf 123159664394326)) (node (lf 1318945) (lf 9076798002144061571270) (lf 8523833435) (lf 1318945)) (node (lf 11745452199) (lf 69825364451415) (lf 3309863) (lf 11745452199))) (node (node (lf 110511187370117) (lf 8657559585) (lf 136904835915977) (lf 3449251)) (node (lf 118208171548823) (lf 1712209) (lf 811059) (lf 139654083887216)) (node (lf 1335331) (lf 53332287332425) (lf 70927023808609) (lf 1335331)) (node (lf 450611) (lf 12987084341976450596896) (lf 3506497) (lf 450611))) (node (node (lf 1140957193) (lf 125907840344261) (lf 130857656139946) (lf 116558433779736)) (node (lf 88520954929289) (lf 5704933395) (lf 8121147479) (lf 88520954929289)) (node (lf 15369281669) (lf 119311441666201) (lf 3449251) (lf 15369281669)) (node (lf 31339772698647) (lf 15772475619) (lf 3391829) (lf 31339772698647))) (node (node (lf 3422724115) (lf 44535120453701) (lf 132507192090799) (lf 123157516910646)) (node (lf 156132798791692) (lf 12544308436063486509076) (lf 16577781943) (lf 156132798791692)) (node (lf 128654538793122) (lf 14967070931) (lf 3490065) (lf 128654538793122)) (node (lf 1515577) (lf 61029808365607) (lf 3440993) (lf 1515577)))) (node (node (node (lf 11074084997) (lf 8523341855) (lf 66528037642343) (lf 3408241)) (node (lf 1237015) (lf 8560262142083443753096) (lf 1007733) (lf 139652339056726)) (node (lf 270361) (lf 9076798002144061472918) (lf 2089087) (lf 270361)) (node (lf 16040452263) (lf 123710025195735) (lf 3424567) (lf 16040452263))) (node (node (lf 139277) (lf 1441222253663879200) (lf 136905372803273) (lf 3187075)) (node (lf 963857191877664914) (lf 53331750363153) (lf 2023635) (lf 963857191877664914)) (node (lf 11208532131) (lf 48933972287513) (lf 70926621089889) (lf 11208532131)) (node (lf 417811) (lf 15101321425) (lf 3227973) (lf 417811))) (node (node (lf 3288604689) (lf 1026932878649892996) (lf 7315693645) (lf 1490998)) (node (lf 7969822186296669536392) (lf 14295916691) (lf 8523800631) (lf 7969822186296669536392)) (node (lf 56628540137507) (lf 136903762026697) (lf 3522821) (lf 56628540137507)) (node (lf 93696104730989123407855638) (lf 107598678076773038304280644) (lf 3539285) (lf 93696104730989123407855638))) (node (node (lf 10134659219) (lf 99135754527527676485877828) (lf 140203773485287) (lf 139650191573046)) (node (lf 6375596059) (lf 14295802005) (lf 113643749955258445950943320) (lf 6375596059)) (node (lf 7315267621) (lf 15101239501) (lf 3293463) (lf 7315267621)) (node (lf 12416639129) (lf 108203214782563847118569510) (lf 3539297) (lf 12416639129))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83c35dc1ab0475 0x106c35746bd8d6a 0x107c35446bf884a 0x1a32353c6bf0d4e) (w 0xed2354c68b065e 0xaec1dd46bf8716 0xc2425c81de8577 0x1b0605483930432)) (q (w 0x119e0b0846707f5 0xbbe17784a305ed 0x1732361c37b0551 0x14151854b0c5e) (w 0x1b1e093823c8d8b 0xe0c15446c9841a 0x175a366c37b0d97 0x1b462d886cf8c86))) (q (q (w 0xdf4369c3850551 0x16e62b085b88dab 0x152a36bc6250c0d 0x15b22a5c0050a9a) (w 0x1402585490c82 0x10407580e90a9b 0x16ca36cc0f701e6 0x8f436dc6350c6e)) (q (w 0x1c00581588dbb 0x1b860d7849a8dbf 0x16bc371c6470b35 0x1b9e323860c8dcb) (w 0x143a374c2010a19 0x1bb610186eb86c6 0x1772377c6430b61 0x1b4417846f18aba)))) (q (q (q (w 0x1bd60d1849a8de7 0x15d237bc24505e5 0x170c2a9c04b0aa6 0x15ac31f85648aeb) (w 0x12ea2b2c04b0066 0x4bc02946f98c56 0x1bf632185828df7 0x16ba37fc2dd062d)) (q (w 0x18dc2f247018c8e 0x167a382c64b0e07 0x148a2cfc64b0c6e 0x55c00645238712) (w 0x70c006470782aa 0x18dc31a4709838a 0x1c360e081ee8e17 0x184630886370c95))) (q (q (w 0xed2387c6470c89 0x15842d24711824e 0x191638086448b4b 0x17d2380c2dd0639) (w 0x17f42fd47138c86 0xed438ac5b70bf7 0x13a4217850c8e2f 0x1c6e21c850a8e33)) (q (w 0x7b40f88111017d 0x15b432085ca8e3b 0x160238fc04b0546 0x143a2cdc59b0c8e) (w 0x17ca390c4eb0696 0x191411f47238e1e 0x13a4217850a8e4b 0x804276850e8e4f))))) (q (q (q (q (w 0x15f430d85948e53 0xc00080ab02c6 0xdac1ab869c8003 0x1656102866e8007) (w 0x1cae04c836101bd 0x16242aa85b10471 0x164009801101ee 0x40eb81db00b6)) (q (w 0x602380490052 0x1812023c58901ed 0xb7c04140498c6e 0x133419485028c0b) (w 0x133c25d472d8a82 0x150c280472f85a6 0x11a398c4cb0836 0x18ca023c5b10aaa))) (q (q (w 0x1bbc30147338d9e 0x1c4e38985d68ddf 0xce417b47358776 0x1cde278831a85ef) (w 0xca439cc2d305e5 0x1cf62ab85f68e77 0x150c39a473f8776 0x1d0626682f70672)) (q (w 0xf5400680910105 0x982262c4c3098a 0x1d0e14e829b055e 0x180a2a7c54f0afd) (w 0x15842c6457f8c86 0x1d1608580528b1b 0x176a0f9c4c103e5 0x18ea3a3c6070c4a)))) (q (q (q (w 0x13542ee84ff0aba 0xf1c20d83e28abb 0x176431b858a8bbb 0x13a427582728e93) (w 0x4402382428e97 0x11e02d80590026 0x117412186ef07c9 0x1bbe2658541084a)) (q (w 0xc723a6c6db0485 0x8e23a7c26d09ea 0x1ce434b4751841e 0xc8c1b383570d1a) (w 0x1d4e23c85308d1b 0x1d56279822f03dd 0x1654337836b0a25 0x1d6632185888eaf))) (q (q (w 0x19a4262870707d5 0x5543a1475b8dde 0x13e427b814d04e6 0x7ac0f88199097a) (w 0x1d6c0fd865f02ce 0x14c3848091001a 0xd9c06f80e1025a 0x1d5c33187410cce)) (q (w 0x11f4249475b8e56 0x9ca3aec5390ce2 0x59c0f884f909ee 0x1d7402381fb0cbe) (w 0x244096800d00a6 0xb2406f80e1053a 0x198c3a0866706ce 0x1d6c33687090e56)))))) (q (q (q (q (q (w 0xa4329875700ba 0x27c072802b0cc2 0x5402a805900b6 0x3c01380170026) (w 0x1d7e0fb80468eb7 0x194c3ab875b0a82 0x1d8601586610052 0x1b823adc75f0eb5)) (q (w 0x150c33382c90eba 0x1d5c3b0866d0eb6 0x194c015866100aa 0xf441f446e18052) (w 0x1d6e27386708eaf 0x1174248853b0a1e 0xf8c30185550c3e 0x19a433183c7099e))) (q (q (w 0x10f4395866d0cd6 0x16541b5843f086e 0x110230fc4170cde 0x12f427b814d02aa) (w 0x59c0f581f10332 0x244096800d00a6 0x7ec06f80e10cbe 0x11c27d870903ee)) (q (w 0x4c3a0866706ce 0x19b42a0805900aa 0xa432986e10c3e 0x17404f802b0cc2) (w 0x9c00b801500b6 0x5541f74047801e 0x1bbc33484c504b2 0x1c2404c8605001a)))) (q (q (q (w 0x11c331872b03ee 0x187c07280590cda 0x198401486530dc2 0x16c02e809f0056) (w 0x3c0138017002a 0x13161598260808f 0x199c34682c9052e 0x9c00786630e82)) (q (w 0x17402c8013002e 0xa4329802b0cc2 0x1a3613186690996 0x199416e84f10639) (w 0x141429c83050ce2 0xd8439581f70a02 0x176c1fe82630d1a 0x15542ad860d0c66))) (q (q (w 0x180430186070ac6 0x132c26a83c70bba 0x10ec21a86690cd6 0x5c013861f008e) (w 0x27c02e805b002a 0x194c01586610002 0x637084170052 0x1a8a023c4e70a15)) (q (w 0x140a182c5430a82 0x10fc285455b865e 0x180e1c885268ac7 0x140a078c74901e1) (w 0xce428146078a86 0x13c4299460d899a 0x1d34281468d8746 0x1bbe26c81fb0dc3))))) (q (q (q (q (w 0x3c626680f105ed 0xfaa17bc5cb0545 0x9641f445cb87aa 0x165430f85128e83) (w 0x5c013866f06d6 0x27c02e805b002a 0xa4329802b0cc2 0x187e0fd8750802b)) (q (w 0x197c0b384f903e1 0x176439d86650c3e 0x162c2aa85570b62 0x3402980ef0b12) (w 0x37c0708091025a 0x1334078866706ce 0x44013872b0cc6 0x16402a8013002e))) (q (q (w 0x1984000809f00b6 0x5401486530056 0x187a007c00f0e12 0x3bc2c485550b62) (w 0x16c00781ff0cbe 0x40148653002a 0x6008801300b2 0x3e26f822303bd)) (q (w 0x149a009c6370bb1 0x81a00ac4ad0966 0x129c29440178a32 0x17413f40298a56) (w 0xb4c184402b8502 0x112c22683de80b3 0x4c4026813480b7 0x1d3c261841081e3)))) (q (q (q (w 0xb04248413184da 0xf1c1f04135835a 0x1724151444b8996 0xb3402944ad8a8e) (w 0xe7c17083168a53 0x14ae23a8492873f 0x151e26985390a05 0x14222aac6470bc1)) (q (w 0x7c2283c507093a 0x4b437d45098172 0x16261e986cc8aaf 0x1acc33f80b90e9d) (w 0x14122e4c4d509b2 0x176626a833d0846 0x142a2f0c3690a1d 0x914177461f887a))) (q (q (w 0x1c2605c81ee8df7 0x1ce2395c24b05dd 0xcdc39547498496 0xf8622e83e08ea3) (w 0xf96125842707c9 0xc723aec36b0a21 0x191c315475f8172 0x1384179872f0baa)) (q (w 0xf7a315c3c705a6 0x1bf42eb472f878e 0x1bf608f823c8baf 0xeea2e6c5cd0545) (w 0x10b41f54761857a 0x141439982f08ec7 0x141a3b2c4d705a6 0x1d362a181270e9a))))))) (q (q (q (q (q (q (w 0x1d323b3c5b9047d 0x10dc28547698672 0x1db61e383f88ed7 0x161a2b6c56d0095) (w 0x18f406685618ac2 0x161631b85848b0f 0x77a3b7c26507f9 0x143a3b8c0a509ca)) (q (w 0x92c397477386a2 0x1dd60ad81f08e5f 0x28c050c0a10a99 0x1de625882f08eef) (w 0x1dee21f83650a25 0x6dc11c86e50ee1 0x1b12372c1f9041e 0xf7a1e6c3cd079e))) (q (q (w 0xc9c12582f30e8e 0x1cfc31a43cf85a6 0x1cfe29f82bd0a0e 0x7c40f7819d0e89) (w 0x1c36100870c8e8b 0x19fa151c5cf0545 0x19fa2e7c69f09ca 0xeba33fc6b309c6)) (q (w 0x1df618e831f05c2 0x17961da873d0bc9 0x1cf627783d90991 0x1dfe27784790815) (w 0x15a2399c73305d9 0x27c18545698c5e 0x18d431b86208f03 0x135c21284fe8c43)))) (q (q (q (w 0x16fe31785be8c6b 0xb6616c838b060d 0x1dfa0bbc45502ed 0x7c06c445587a2) (w 0x1e16169830a8f07 0xc2c3c3c5550c61 0x2e4070478989fe 0x8b411780528f17)) (q (w 0x1984211866a8f1b 0xc7c23085228f1f 0x13d413683d10816 0xacc15882948a47) (w 0x1e4e05880d88f23 0xc6a3cac2d305e1 0xbac1f140b38166 0x1ccc28142eb896a))) (q (q (w 0x1262399c2d30652 0x19d23cbc43508f2 0x1a5a3ccc4d709b2 0x15c23cdc3390652) (w 0x12fc18f45718c36 0x2dc1d283198632 0xc7e230848e816f 0xbb2247c47f0a61)) (q (w 0xe5c38f461b85d6 0x107c27f479d8732 0xac424b479f89aa 0x1e8e23a85308f43) (w 0x14ca3d2c0b90631 0x2ec0f747a786ea 0x1c3c31847a989f2 0x1be632386f88f57))))) (q (q (q (q (w 0x16aa2d3c6470b4d 0x122d5c2090b76 0x15c402545498a92 0x19cc215867a8ae3) (w 0x5de0cd81768c8f 0x1c320cdc79b0d51 0x132c2ee46a989da 0x3e0db800e8bbb)) (q (w 0x1762386c4cd0e75 0x106c22545d9899a 0x119e27184668897 0x1cb2398c4d50e61) (w 0x13d4098472d89ae 0x4d62a281348263 0xf9231ac4cb0c69 0x128c17543e5899e))) (q (q (w 0x172626985c885d7 0x1d9239dc42b0e7d 0x133c1e7473f8652 0x1b0627286c0879f) (w 0x148a315c4cf0c55 0x154400245238862 0x15462ac801c800b 0x12a00ec55f0039)) (q (w 0x15ac02545598ade 0x12e2b9804a8abf 0x41a031c57700c5 0x16640c741078b1e) (w 0x12ee31684ba831f 0x188a2b5c6250c25 0x18942a8456f8c4a 0x63e312818e8aa3)))) (q (q (q (w 0x17a22b9c5fd0b8d 0x17f403145778bfa 0x41e2fe810680c7 0x12ea2c7c6430b51) (w 0x18dc2e244bb8c86 0x762dd801c8b33 0x15222afc63f0abd 0x190417b45498c82)) (q (w 0x16a631785c085ef 0x164a2bdc62f0af5 0x17bc2f645938c5e 0x12e2f7804a8b77) (w 0x1722002c5ad0009 0xd0c39d45ad86ae 0x1716266873e8b83 0x103e20784bd0825))) (q (q (w 0x1be225ec3cb0df1 0xf4c26445c78792 0xc6c27a82708b93 0xf5c22b45e98632) (w 0x137c0ee45ed88fe 0xfc15f80628bdf 0x13a4219850a80c7 0x10bc1e883ea8bfb)) (q (w 0x188e0fc86528c27 0x9aa312c1ab0921 0xe24299426b8aea 0x10cc2864575841a) (w 0x18be274876a8c5b 0x142a31bc4370d01 0x190621b863f86aa 0x1c7a1f2c45d07c9)))))) (q (q (q (q (q (w 0x187a321c38d072a 0xf1c1fe461f86aa 0x15642d482688e77 0x136c232852484d3) (w 0x180e26e86028e7f 0x85411d86450e7d 0x67c24247658a32 0x1cfa242c40b0822)) (q (w 0x804288479b8a32 0x1ebe28c86028f5b 0xbc23d8c19d02dd 0x189a3d9c33b011a) (w 0xebc18b47b58bf6 0x15542c040bb8176 0x1ee603f80be8f6f 0x1eee0f681f10222))) (q (q (w 0x180e28c82150c05 0xf8a305c60b07c5 0x1ef612585db0dae 0x1efe16184ad0ba1) (w 0x1bf205dc0bb0639 0x137434e47c1842a 0x95c21883e88f87 0x1f16113852684af)) (q (w 0x14423e3c4170935 0x1f2e21e87c986aa 0x1e6a3e4c4370f91 0x85429347cd842a) (w 0x1f4619182ee8f9f 0x14923e9c4eb0ee5 0x146411287d588d2 0x146408187c4844b)))) (q (q (q (w 0x1f5e16a82f08f8b 0x16f40de84bd04a5 0x1615184ad000a 0xed2151c2ab05dd) (w 0x8a42b644ad871e 0x135c02c42298456 0x12f612283ee8457 0x149a2dec1290479)) (q (w 0x8840ef47d98712 0x1f6e36d85468443 0xc2a3eec43b04b9 0x21437b47df8aaa) (w 0x1f8637d83ee8def 0x1032236c46d0a49 0x1f8e27b83d902d2 0xbdc11487d50e3d))) (q (q (w 0x17341e5854a8453 0x173623a852e8797 0x8823eac4b507f9 0x12ea051c1b70146) (w 0x1dc20dfc1bf05ae 0x464079459f8b3e 0x113437c411981d2 0x1e561958794889b)) (q (w 0x1f9610081c103a1 0x1eb239cc32b0e71 0x13ac3e547ad89da 0x10f41b287ac8f97) (w 0x1ba627686e88fcf 0x1fa627583510a15 0x102c3f5c19f02d9 0xfe23f6c4e90822))))) (q (q (q (q (w 0x120429847ef88c2 0x6e40dd85488fe3 0x7040ff81f08373 0x16862b585a08377) (w 0x1eca3f9c2c9053d 0x14f42de47f58956 0x10cc21f82708b7b 0x67c29847f78a16)) (q (w 0xd2c37f47f9833a 0x47411e47fb89d6 0x17a23ffc2190ffb 0x14ba2f4c09f0712) (w 0x1ed424847ef8fde 0x8142f044918776 0x20062bb86148f6b 0x322401c4e70991))) (q (q (w 0x12423dbc3090f6e 0xaf419b8545024e 0x20162eb80c88923 0x1d1e1ef874705d9) (w 0x18fa2f1c6cf0bc5 0x1184297463f89d6 0x202636782f0900f 0x1dae274835f0ed5)) (q (w 0x902246c45d0919 0xe2410683b90e2a 0x972120c52f0a62 0x10fc31f480b804a) (w 0x124c0ca84868c7f 0xfa415784878936 0xf5c26442af8872 0x145e28b871e901b)))) (q (q (q (w 0x145a407c2d3060d 0x6d43ba45178a2a 0x1c4e38982ec836b 0x1dd6309880b07d1) (w 0x1df426381150f51 0xee23bec319063a 0x12bc1fc47a98e2a 0x1fc05e480b8e7e)) (q (w 0x1fe18e83170226 0xc32408c2bd0771 0x5a40fa48139002 0x140240ac1c709ee) (w 0x8143ae481783f6 0x136c232876c8ebb 0x18441ff476d8832 0x91c13f46118e7e))) (q (q (w 0x206e40485f49033 0x118e23484630e3d 0x1ef2234c35f0a21 0x10e428647bd878e) (w 0x158e1af8562903b 0x1fba376c4ed0dd9 0x15ac2ed47ef8712 0x1c7a410c3fd103f)) (q (w 0x1842411c3930716 0x10e4289461188ca 0x13a42178510904b 0x85c095871e904f) (w 0x20a611d82430ffe 0xeba415c4e70a19 0x1fec380811306ea 0xed2416c34b09d6)))))))) (q (q (q (q (q (q (q (w 0xc2a391c5270e46 0x6740b6482f8972 0x1d4c3bf841307b2 0x19c24d441388f2) (w 0xa5414e80210076 0x14ca01dc3650592 0xc6417180bd0222 0x104a18cc3a3062e)) (q (w 0xff23bfc4e70866 0x16942b581e1096e 0x169627185eb0bce 0x12d40f085a107f9) (w 0x9942d2830b0972 0x78627180a5066a 0x1f222d0c43706dd 0x19142de45a589d2))) (q (q (w 0x97415282ae8bcf 0x14bc08a853084bb 0x14ba157c47909de 0x10b422a45eb8746) (w 0x1e5c157852888ab 0x11cc1eb840c8a53 0x1d5e21687568f2f 0x15623a9c4ef0ea5)) (q (w 0xeec1da8061020a 0x150c2ad47c9830a 0x13e41a687008ab7 0xf241e548318172) (w 0xf2e25a83de8793 0x5b60b684f702dd 0x7aa3b2c53b0ec9 0xc9433241eb83e6)))) (q (q (q (w 0x9820f9c6630cce 0x5a40f842618042 0xe842994833838e 0xcec1958696906b) (w 0xf1c20c83fa906f 0x20ee1c887229073 0x126a40dc81b0769 0x854392483d859a)) (q (w 0x49c40d47258c06 0x87423785249037 0x1f54185421d89b6 0x1f56400830a88df) (w 0xf8c042814f03a1 0x92c00980490ea2 0x97a009c41d078e 0x1cba024c3010566))) (q (q (w 0xc44297425f899e 0x29440983f88e5f 0x1322409c4e304ca 0xa9c1c3483f85ce) (w 0x14bc0d08483054a 0x30c3c248418a66 0x185436785770e72 0x4440f640c38c1e)) (q (w 0x30c1fe461583e2 0x92c267841d078e 0xf1c3b740c384ca 0x4ac1dd4739883a) (w 0x107439d412b857e 0x1cd404687508e77 0xa943ba41218242 0x1e6a242c3d1090a))))) (q (q (q (q (w 0xa3418d476f8c96 0x964180428d8642 0x210e032803c8eeb 0x9760ab825d07d1) (w 0x27c013808501bd 0x1bc4185828105e6 0x180430485550ae6 0xf1c20e824b07c6)) (q (w 0xc9c13282d3099e 0xff440f82f28c13 0xb4c13283270496 0x1fca179c3c7099e) (w 0x13ac30f46f186ce 0x8ae194822a8c3f 0x1f32320c4eb0c81 0x14f430147cd8a76))) (q (q (w 0x95e1e882568c07 0x1d7a3b1c3d10ec5 0x13c42f5475f89f2 0x97e20e825e8bd7) (w 0x156a01dc43f0075 0x136440b455b89ae 0x1cce26687328fe7 0x2ea031c12500c5)) (q (w 0x13bc20940bb89f2 0x48619f8120824b 0x204a209c49f0ef1 0xcd40614779866a) (w 0x182627086088187 0x4a392c53d0e49 0x13c0d94013899e 0x1d2c3fb41b18362)))) (q (q (q (w 0x1cce26b87328367 0x1212061c4e10185 0x137c114448589d2 0x1d2e3ad850a8453) (w 0x2f23fbc4c307d1 0x1fc0898049000e 0x77a03fc2dd0dfe 0x10fc23440bd8b36)) (q (w 0x5340cc823288d3 0x2ba2cdc61503da 0x2ca057c5710afa 0xacc3ee40b385c6) (w 0x18721f7c3ef07d6 0x11d424b46158096 0x1f7616882f08c3b 0x9ba111c2230bdd))) (q (q (w 0x19aa2f7c35906d6 0x204e334866d0832 0x5a440a80d303d9 0xef429740d389ee) (w 0xd941a8826e902b 0x6940d4856c902f 0x13c418c481f85ee 0x211604f83208633)) (q (w 0x1b1a111c1b70445 0x13e43844847841e 0x212605881f08e13 0x212e0e081ff03a1) (w 0x206a426c09f0619 0x32427c2d30722 0x994183485185be 0x7ec107823a90a7)))))) (q (q (q (q (q (w 0xbb242ac5410356 0xdd405d4857848e 0x216621c87e88177 0x19a242dc4370cc1) (w 0xcfc341485d885e 0x17c41ce485f8676 0xb7403f831c90c3 0x218e270867480ff)) (q (w 0x1d4c23c81e3081d 0x19ec272869a90cb 0x19e4272869890cf 0x218e271886290d3) (w 0x1ea609487a90479 0x21ae33584e10cc9 0xbf41f483d30551 0x198420e866a85fb))) (q (q (w 0x218e431886890db 0x1032434c4e30cbd 0x1514121486f88f2 0x19da438c1ab0252) (w 0x1a7a439c6a109c6 0x8340f5487589c2 0x21d4359487782b6 0x1d862a287608d67)) (q (w 0x14a43ac7f902dd 0x21a4335487988fa 0x11e421a849290d3 0x17aa43ec2c910f7) (w 0xf5426445eb88f2 0x2206136831890ff 0x1322441c34f0785 0x1384358488585c6)))) (q (q (q (w 0x135c34c48878d3a 0x1052443c88709aa 0xaa2444c47f07ae 0x112438f488b88fe) (w 0x22061a78880911b 0x196632e84db0cb1 0x1acc26d84dd0d31 0x197426f86548d67)) (q (w 0x137c26e86748cbb 0x137c33c45cf8b9e 0xbb233fc67f09b6 0x12ac24e824b066e) (w 0x224601c8052911f 0x7bc0b580b500a5 0x4ca449c78d03da 0x5a42084895809e))) (q (q (w 0x9bc141887a912f 0x12523abc4550eae 0x1992037c49300de 0x1d2a43dc65f09ca) (w 0x69c11d474b8872 0xe40714217842e 0xc0401080489133 0x1adc26e869a8043)) (q (w 0x1d5605a87549137 0xc6140802b0061 0x32140c7c30d71 0x1ba204ac0950136) (w 0x1374345409b8866 0xf6444b468b8d2a 0x1b1c32286028d73 0x121244bc2150f87))))) (q (q (q (q (w 0x5a40064485885e 0x24404b80d50376 0x42c3c1489d89ee 0x5ac0b4823302b2) (w 0x1f9427b81bb0d52 0x1c1402c478383fe 0x199402cc3910f5e 0x14f410a8783013e)) (q (w 0x12141ac8323113a 0x198c1b585ef06c6 0x1c4c3b0470586c6 0xb4c09384cf0496) (w 0x1a2434a86ad0d6e 0xd6419187050d3e 0xdac2f78363090a 0x32344c09b0cce))) (q (q (w 0xf234ac091012e 0x13408580d9003e 0x1a26344866e8d3f 0xed42f9870f0c05) (w 0x4741da46ad8722 0x1b3c30d8750823b 0x20ca30dc24b0afe 0x203415446b789ee)) (q (w 0xbe61be838505f2 0x156210fc21f0ff9 0x8aa382c11b0246 0x1a7c0e84713813e) (w 0x7bc11986950f07 0xd5c05c81ff0382 0x6ec0b581ff0d6e 0x19923fec4f70172)))) (q (q (q (w 0x1ff4318870f0c06 0x227628c87229067 0x8343328391024e 0x70427b832303de) (w 0x13fa44fc54303fe 0xee433084a304f6 0x17ec1b0830d0612 0x16432786630aee)) (q (w 0xe443018127042a 0xc8c44f809f0cca 0x1a243fe88330a86 0xfaa02cc6670ce2) (w 0x4ac36c427b8876 0x133c3554309843a 0x17ec0428308861b 0x4dc3c1870f0b1a))) (q (q (w 0x8cc318863d0c76 0x67427f851902de 0x6ec0f7878f0cc2 0xc8c27c80b906ae) (w 0x19ac29e81ff0382 0x199209bc12700b2 0xc8c09381370d5a 0x13fa09bc4cd0a7a)) (q (w 0x15dc38583070946 0x994301864f0c96 0x19943c786610722 0x4dc331834d06c2) (w 0x164335853d0646 0x1c0c3258602826f 0xe441698265060e 0xd8c33286610cc6))))))) (q (q (q (q (q (q (w 0x4dc337835906d6 0x199c02c83230cd6 0x4de3d881ba80b3 0x190a02cc0590ce1) (w 0x14f4292821d08d6 0x19241e384ba8613 0x8ac3c385028d13 0x149c43b83fc8d5b)) (q (w 0x1b9c18384b1096a 0x25c0e844b18aaa 0x1e1e2fd863a8db3 0x58a258c70f0961) (w 0x8ca3d8c5490b22 0x11c23fec10b112a 0xe341da48338c32 0x225615b83ba90ef))) (q (q (w 0xa141d7810d01b5 0x9c418d830106ea 0x2e427c870105ba 0x374032874481b7) (w 0x13e405c810d81be 0x854093883a913f 0x228629e86650a32 0x70444f819b8336)) (q (w 0x228e0ff866f00b2 0xf1c20d882105e1 0xc6c1f682d10cd2 0x38408a828f050a) (w 0x59c09f87fd0466 0x7bc006815b0292 0x70404880970376 0x98c0428339099a)))) (q (q (q (w 0x2e427c877d04e2 0x66c33183f300b2 0x66e45181ff0cde 0xe4419781270e45) (w 0x36c3328519042a 0x66c29e83f300b2 0x36e337819b0132 0x199a0cdc6cf0fb9)) (q (w 0x13342a340db81b6 0x14f444b42858672 0x7fc44f88a087db 0x227c332832f0382) (w 0x1f7602c81c103fe 0x208605c86b70019 0x19940f984cd109d 0x25c04c88210cc6))) (q (q (w 0x21433581ff0122 0x36e29e80db0fba 0x1f7644f86b70d29 0x7fc0e088218172) (w 0x199c06d866e909f 0x225e166829c81b7 0x12c62aa884d0961 0x17da426c3250e21)) (q (w 0x16428748a18026 0x16606d84ed0406 0x36e27f84b10c61 0x12c61da878709fd) (w 0x36e211826501b5 0x37a3c3c1a70e3d 0x1d22451c0910162 0xc943494749899e))))) (q (q (q (q (w 0x16433848a5865e 0x229e0d586e080b3 0xc02454c28f04e1 0x1f7a455c049004a) (w 0xc3434947df813e 0x1a4e12585dc861b 0x184a456c1550019 0xf443f68411027e)) (q (w 0x22be0a783e28c27 0x1044205813f0fd5 0x13a421786128817 0x18b6274862c8c27) (w 0x1fae31e85b90d8d 0x14f433781fb050a 0xa16331865f0436 0xd6433283911139))) (q (q (w 0x197c10d8127050a 0x199c19180590a7a 0x18ec2fd83b4850b 0xe440fd81270a06) (w 0x22c424f87229163 0x19bc332821b0722 0xc8c02c81270cbe 0xa141b1853d069a)) (q (w 0x1741dd42858cce 0x1d0c012829a80bb 0x22c61c8884c8537 0xce40fd86dd0a05) (w 0x198c337821b099a 0x14f402c81270cbe 0x184e13786129167 0x22c245ac2050a1d)))) (q (q (q (w 0xcdc3b048a19142 0x22de2ea82ec9163 0x22e616982d70159 0x199433488a10cc1) (w 0x13042758439087e 0x17f445a85130cd6 0x2272450c2050a7a 0x41a44ec1270a7a)) (q (w 0xb040eb855301d2 0x99c2e186c708ce 0x15ac1db876d1072 0x193c32685b90bf6) (w 0x11941e380290ca2 0x1f2c20b866b0cd2 0x13ac33085110b4a 0x22740f98325066e))) (q (q (w 0x814093821b0a7a 0xa633188a10cda 0x6b4114826b1031 0x1494112823f08a2) (w 0x16e42cc80170e7e 0x17fc2fb85a70e1e 0xcdc15e88b10be6 0x14640db821b0a7a)) (q (w 0x1db4131831683e7 0x193425d856b05a2 0x1e6c26783c70c92 0x216c3e5866b0cd2) (w 0x6dc28c81f30cc2 0x19942758511082e 0xe241c683950722 0x14f4450866d0052)))))) (q (q (q (q (q (w 0x81433181270436 0x22cc14280590cbe 0x7ce36e85008053 0xc0429e82590f1e) (w 0x8a61f982dd0132 0x8a433487eb0e61 0x151a114c1270a7a 0x16cc330870b0686)) (q (w 0x70c00686c704b6 0x19ac27a880d038a 0xaa4180853d0452 0xb7404c837d070a) (w 0x108c36e85068453 0x2cc383425b8cc2 0x96c33584f50ec6 0x1704391866d0712))) (q (q (w 0x19a412c86610686 0xc04114849f0996 0x86c0fd8099024e 0xa1402c865f0cde) (w 0xa601482dd0a7a 0x1f0a059c0590cbd 0x19940fd82298a7a 0xa4059821b0cde)) (q (w 0x2ce27588b48053 0xa1405982290cc9 0x16432f821b0052 0x144c21f86608453) (w 0x6ac33683b5065a 0x17ec093823f024e 0x180c328864f0b72 0x7dc05986650722)))) (q (q (q (w 0x16432f821b0452 0xa6014853d050a 0xb7c02cc70703a1 0x17a429340b3898e) (w 0xa601486668453 0x189208ec3950239 0x966213845d057a 0x1194373870f1015)) (q (w 0xa6014867084b7 0xa163ff881f1051 0x1494293839508c5 0x6260c483fa8583) (w 0x8f218bc0290ca5 0x145423643258e2a 0x174c2e882f70abe 0xa8c13e82c10586))) (q (q (w 0xcec06682ef0826 0x16cc38786cf0b0a 0xeec43b85af0b62 0x1b3c209427d8676) (w 0xe5408e87230bea 0x174066411d8a7a 0x16cc2db85850bf6 0x14f408e827c80bb)) (q (w 0x16dc2fd81290676 0xb0202ec6c700ba 0x17ec07b82bb007e 0x16c42db870f0eb2) (w 0x14f40d5823f0b5e 0x47628c833b0252 0x4a419d853d00b9 0x9f610a805d811a))))) (q (q (q (q (w 0x9f415dc1fd0cdd 0x1ef43a842c1862e 0x105c3308669099e 0x143431f881d0cd6) (w 0x234332866d0136 0x197c08e84ed03ee 0xe341c8827d03f2 0x146410a808d0e46)) (q (w 0x14f419d81290582 0x16e43e042c1862e 0x16ec2cb42c38c7a 0xcb607681650736) (w 0x125a160c2c10ccd 0x147c160439b912a 0xc5e28f83168583 0x192c15f82b90611))) (q (q (w 0x198433480130242 0x18b431f881d0cd6 0x146429e86650cda 0x7e432f84ed0382) (w 0x47419d889d0722 0x22741c687e5010a 0xc5c19d81f90cbe 0x47610a82c1029e)) (q (w 0xa408e827d0ca5 0x9f418b411d8a3e 0x17208ec11d03ee 0x85408e83170576) (w 0xca4178405d8cce 0x20041ff411d85a6 0x9f619382650f0a 0x9f215cc41d05e5)))) (q (q (q (w 0x215a13ec4650842 0xafe169879d064e 0xb06169832710a5 0x174179c4ed0f69) (w 0xcf427f43098ca6 0xe361a987a4862f 0x8ca1dbc4230cdd 0x7bc1d2869502ce)) (q (w 0x2e43d2889f0376 0x19ba1ffc35309f2 0x6fc362441d8612 0x117c22c85190fae) (w 0x744042815302a2 0x92c2ee825f029e 0x1b3c19e84cd078e 0x1c1c25e41bf8afe))) (q (q (w 0x118e04280910e1a 0xbdc2b882470055 0x2ac23585790afa 0x14640398525043a) (w 0x162423181d10e0e 0x99418583970732 0x74c02e82d301b6 0x1b3c3878555067a)) (q (w 0x6fc334863b0ae6 0x133418b86310c66 0xffc33240ab8382 0x147c1db841d0156) (w 0x194c10a81f700ba 0x9d413883090382 0x6a411f40ab87e6 0x2241278004837f))))))))) (q (q (q (q (q (q (q (q (w 0xe5c08e82ed0036 0x1b3c292852708d6 0x13fc31886330e1e 0x106c26682d30652) (w 0xe3414583c2800b 0x155c11980e1074a 0x2e40f781bb033a 0x8761b381c109f2)) (q (w 0x87433285190009 0x7dc28f86610cd2 0x6fa002c05d0cde 0x93c17641bf8246) (w 0x1cfc3d5879e848f 0xe423b81ae8517 0x121c14e849b0926 0xe5e1b382c90876))) (q (q (w 0xe5c28c828b0cd9 0x87413986650652 0x13341f9851f0cc2 0xc24055866f000a) (w 0x194c10a81f700ba 0x1a7c0b58232800b 0x19bc27685e08157 0x5a42cd421d80ba)) (q (w 0x70404886950e0e 0x7ba145c3d109ee 0x1c1c05881bb0156 0x2ae27b828b03a2) (w 0xc2626682d305d9 0x19941cbc3531041 0xc5c31986cf0612 0x19ac334824b0852)))) (q (q (q (w 0x13340e081f700ba 0x8760fb821d067a 0x19aa184c1c1072d 0x9d40e0851f0156) (w 0x1442055c1f7043a 0x876337885b06d2 0x37407180b51121 0x1ac218bc3670aae)) (q (w 0x7042cd439785e6 0xe5c27b821c8733 0x87605581f700ba 0x5a41ec81cf0731) (w 0x147c04b8091001a 0x105c3c4439789ee 0xe6620a840d04c6 0x6ac1d2c7670c79))) (q (q (w 0x10d437843b78c6a 0x38c08b83b70cda 0xede1b38037004a 0xe641db81450019) (w 0x7c40d0809f0162 0xc5c0e8816b03da 0x13dc1698329072e 0x19a4330866b0cca)) (q (w 0x7dc02e821d099a 0x19aa0a2c0ab0382 0x7dc02e81450612 0x51610a8653000a) (w 0x7440b588490e0d 0xa2c27b81c1062e 0x147c0a286610cd6 0x1405581f700ba))))) (q (q (q (q (w 0x6d437c40058ca6 0x2ae37383c70e76 0x19520a2c1ab0919 0x75c32f41b58c46) (w 0x184432785770f0a 0x75e19382650e7e 0x75a10ec7b500b9 0x75432f41d78842)) (q (w 0x2140eac2b90c56 0x92c304814f03a2 0x75c33688250cd2 0xc9c02e836903ee) (w 0x75e28c821d0982 0x7dc0eb87d30cc9 0x5120ebc05d0cd6 0x15bc23286691026))) (q (q (w 0x19ac336873f0c9a 0x87421e8512843b 0x75c33081f70ef6 0x75e28c805d06d2) (w 0x87633781fb0cbd 0x1410a81b503ae 0x14640db862a83af 0x5ec1f1428b810a)) (q (w 0xf2c17a417b84be 0xda4274850e85eb 0x140eb81b503ee 0x16002821d00ba) (w 0x75e27687b50ca5 0x744042851903a9 0x92c1938609029e 0x1dec41286610cd2)))) (q (q (q (w 0x14ec335866d0cca 0x13040fb87d306d2 0x75602e87b509d2 0xa2e0a7828b03a1) (w 0x1740eb81d50369 0x1429c866f000a 0x15fc0bd8206800b 0x5ee12583c70b1e)) (q (w 0x7b404f815b04f9 0x6d60e084ed0d52 0x8340ad85190c21 0x1e14381876e83ab) (w 0x8340ea81f1013e 0x13b43358265036a 0x6d633084170382 0x8540d5811f047d))) (q (q (w 0x21743a485df0b72 0xc8c04686e9036a 0xd9433087d30cca 0x7e432f84ed0a1e) (w 0x6d6002805d03ee 0x56c2ea87df03e1 0x19a413280c30e92 0x7dc316881d0cd6)) (q (w 0x6d2061c2d309da 0x1984061866d0a76 0x1f4c0e0808d0cca 0x13b428783650646) (w 0x7dc00281f90cbe 0x7430540c380ba 0x760208153005a 0x140fe80c30cdd)))))) (q (q (q (q (q (w 0x6d640b84848187 0x756103813b02c9 0x75e1b482051049 0xee1b281b30075) (w 0xa5414e879104c1 0x9861648365087e 0xfaa0dac1b50e4d 0x1ba42c4861304ba)) (q (w 0x1f3212ec43910b2 0x199433582d30d12 0x81445a87d309d2 0x6dc28c8369099e) (w 0x19b402e82f30cbe 0x182213ec6530cd2 0x130433283270516 0xda410288b50fa6))) (q (q (w 0x198412582f30cbe 0x17f40d9866b04c2 0xda433482e904fa 0x1f420d9c05d0ca6) (w 0x92c04686fd0da2 0x14ec33483650cc2 0xcb2130c2150cda 0x1f3411285270276)) (q (w 0x88c3b880170412 0x1b8c2d3870f0146 0x197c0db86fd0b5e 0x30c1d882610e52) (w 0x1464336853b0366 0xae200bc05d042a 0x26c0f8866b02b6 0x197c27682010382)))) (q (q (q (w 0x1584064809f014a 0x47c04687d10bbe 0xd44332824b067e 0xec33086690186) (w 0x17400b81b30182 0x6940af80a084c3 0x28c111800f0352 0x5ec2d8859d0472)) (q (w 0x92c26780c3003a 0x23408f82150a32 0x19ac43683c7036e 0x98439485fd0cbe) (w 0x17400b803b0cc2 0x5e0d980c10cd2 0x19ac00ec1ab0ec9 0x5ee1b487270143))) (q (q (w 0x19b428f81b50141 0x1f340db859e8143 0x1f9c33586650cbe 0x2841b2862f0c3e) (w 0x19b40bd8653042a 0x5c061805d05d2 0x75c01d825c8143 0x147c17480170142)) (q (w 0xc9c3a4401780ba 0x15543c080aa8143 0x1d242ea80ab84ca 0x1f920bdc2d3099e) (w 0x2ac0428601115e 0x13b41e384cf02f6 0x18ba055c2d30496 0x20143a4417b86ca))))) (q (q (q (q (w 0x6ce19f811f011a 0x148a0dac4f90a11 0xd0428141d78172 0x98604f878484bb) (w 0x8f410b85a90e09 0x18f412d85b904ce 0x85e20f85010c62 0x96e08f808d0191)) (q (w 0x1ae2133c1b903bd 0x13bc444427d89ee 0xa56277848e8517 0x14c215cc4e70a1d) (w 0xd4c05b42f389ce 0x34e0e380d2816f 0x1ce20e3c1ff1145 0x1384160430989c2))) (q (q (w 0x476266811c8583 0x87a18bc4f71125 0x13e43be421f8a7a 0xe5e267861a865b) (w 0xe621dbc1110f05 0xcdc1cb439989ae 0xf2e00b866e872f 0x198433581d70cd1)) (q (w 0x107c21286650a32 0x14043968323067a 0x16cc387870b0a06 0x13340d5823b0b5e) (w 0x854061853b0796 0x116c17a41d78ca6 0x75c32f42f5849e 0x30c29d86bc87ff)))) (q (q (q (w 0x5c0eb867d0912 0x10404780f6883b 0x16442c985490e0a 0x1f3409d807b02ca) (w 0x3c1038209044a 0x169c38787590446 0x10742d785b10dc6 0x14ec33e81b70a32)) (q (w 0x75c10a80170186 0x14640ea82228277 0x14ec35d4165836e 0x2b20eac2150186) (w 0x165c2a7820900f6 0x3c11281650f8a 0xcf410b81b70a32 0x1c3c38585030e5a))) (q (q (w 0x16bc2d986e30b4e 0x4ec26683ff03aa 0x2b610a80c30a76 0x4ee34e875d0d01) (w 0x22c20b2c8a901c1 0x756093823f0e2a 0x1a5c0ea86370275 0x1ff40b2413b8d32)) (q (w 0x1c243d6832d109e 0x70409d80b906b2 0x8540d584d10bc2 0x134c26e84db0a76) (w 0x2b432981ff0a3e 0x1a940ea86868277 0xd4c00181ab041a 0xa04358884f0e12))))))) (q (q (q (q (q (q (w 0x147c0e081ff0276 0x134c26e84db0a76 0x137c32f8653015a 0x1dcc3324003815a) (w 0xaf439a87b2815b 0x16943308667067e 0x1994100811f0cd6 0x12ac26d84dd015a)) (q (w 0x13b400b8201093a 0x9c2056c0030a76 0x2b4337413b869e 0x59626f865e815b) (w 0x2f412d41d7802e 0x75c33740bd83f2 0xb0c28140ad815a 0xc10bc1fd0682))) (q (q (w 0x14ec05684d3099a 0x3ec03d80ae8007 0xd64219851080f7 0x19f433f85cf0cf6) (w 0xf8a056c4d10cba 0x3ee12f80af82fe 0x89604184bf0e89 0x1f72140c8b90df1)) (q (w 0x1a6c35780b906b2 0x22d2161c1c10cb6 0x134432c86b306b2 0x8141008654865b) (w 0xb0c316832c87ff 0xc28f83ff015a 0xf2c26f84dd09b6 0x55c0e840ad8cde)))) (q (q (q (w 0xd6c39442c3812e 0x2b43768662865b 0x198a1e5c66f0ca6 0x59401440ad815a) (w 0xf2c28f80ad0702 0x9400640ad8ca6 0x1a2c001889a82cb 0x1f4c35943cb8a3e)) (q (w 0x17f21ffc2010136 0xffc33f85cf06a2 0xd1419a869687ff 0xd2c275807e883b) (w 0x116e41787708843 0x1b8c28c8229001d 0x137c33d42298e1e 0x197a231c003002e))) (q (q (w 0x155422d41f983f2 0x1a0222dc0a50dc6 0x1074341841d0662 0xb7405d87fa8663) (w 0x157c2e882c48177 0x10761c08666858b 0x11b629e853b0d45 0xf2c23bc0170cc5)) (q (w 0xf2c1ff84768797 0x1acc23b43ff8a3e 0xdbc28f83cb0bfa 0x3a1e5c0c107fe) (w 0x1f0405285af0dc6 0xf2a1ffc6650cbe 0x14f441d43cb8702 0x199433384dd0252))))) (q (q (q (q (w 0xcc628c83cb0662 0x2b21e5c5e70c05 0x1a8a198c2150662 0x198a23bc69b07da) (w 0x1dcc1c0820103ae 0x26c32f41d789d6 0x19b426d84df0cd6 0x1c8200bc003002e)) (q (w 0x17ec3b0448583ee 0x19b424286fd0b6e 0x198433383450252 0x9c4100807e890b) (w 0xd2c24285fd0e42 0x13ac06080170cc6 0xcc40eb86670a7a 0x9c203fc0ad042a))) (q (q (w 0xd2c10080bb104e 0x137c11485ae8177 0x2ec0fc865f0dfa 0xb7410a80ad0a3e) (w 0xd2c38d838108da 0x13ac03f80170cc6 0x19143e6407f8662 0x2ee34b86990b7a)) (q (w 0x19ba0ebc2bd0f51 0x8541e5407f80fe 0xe5400a82088453 0x1a3a00ac51901d2) (w 0x18bc34881ab0eca 0xec39481f908c6 0x1fc1b280ad0182 0x5c331403b8702)))) (q (q (q (w 0xcc60d5866c802f 0x13b409484690e4a 0x7dc0fc86650cce 0x5c01d807f015a) (w 0x2ec11486a08253 0x10fc21b8477003a 0xec05687ad042a 0x4a403f801706be)) (q (w 0x199c29e83fe803b 0x74094803b015a 0x2ee01d8666803b 0x1fc00e83550e51) (w 0x11942b1867a8253 0xc6c04f800f0cf2 0x19fc29385250712 0x5c16e882d04da))) (q (q (w 0x16f42d786e30e1e 0x2ec29e812903f2 0x2b428f82150a32 0x741aa84eb0076) (w 0x1ee4354401780fe 0x7043dd8051033a 0x19ba00ec20109da 0x23440d4017802e)) (q (w 0x1d041e986d48077 0x5840af877680ff 0x1c22056c1dd03be 0x195a05dc1c103fe) (w 0x134c28f802900ba 0x5fc349405d802e 0xc336412984be 0x18f42dc823a82ff)))))) (q (q (q (q (q (w 0xd5612587328453 0xc4162808f0545 0x1c14135856904fe 0xcf42148129034a) (w 0xd5408d81230496 0x93c22f83de8063 0x8f2091c4af0a2e 0x1b3c2bf85730062)) (q (w 0x18f4319863b0b72 0x14e421485010452 0x133426980050006 0x48c3ec4031802e) (w 0x69408b811b0786 0x15fc11d823d037e 0x18f4319870f0b72 0x134c29c85010c62))) (q (q (w 0x124a091c017099a 0x2dc14e889108f6 0x2de164836704da 0x18f42dc86f50475) (w 0x2dc33283290a06 0x48c20b841b0cd6 0xc433083670592 0x134c00283b10a72)) (q (w 0x194c02e8017099a 0xa02018c17f042a 0x3c111852507ee 0x69408d87050af6) (w 0x1c3c2dc823b047a 0x14e4318863d0dc6 0x5c26684d3000a 0x19a2007c1b70a32)))) (q (q (q (w 0xccc27f40318062 0x198a05bc4cb0852 0x155c44c40318062 0x6540e681cf035e) (w 0x1624249849b07d6 0x19b41b382c90876 0x194c001803100ba 0xe3415f86648237)) (q (w 0x19ac224800f0cbe 0xb1c21682a904e2 0x68c02f8497092a 0x8f41c48461030e) (w 0x1b3c29385250476 0x18f4319870f0b72 0x146419e85030c62 0x14e41bd8661042a))) (q (q (w 0x134c002803100ba 0x46c3298017099a 0x85a001c0030cda 0x5c29c84d3099a) (w 0x3e26b86ac800b 0x1ca202ec4d90a05 0x17e35485330626 0xeb421f82a70905)) (q (w 0x1fe4089840306de 0x14cc29886e90e52 0x70410081ed0d52 0x14c41d388788237) (w 0x8043e941238a66 0x19ac05586688253 0x198404d881d10d6 0x105c100866d0cca))))) (q (q (q (q (w 0xd4418c40ab8dd2 0x9e402a826882ff 0xe241d3880f00a6 0x17e278805e830f) (w 0x21c20cac65f0cde 0x140a0d7c5ff0b72 0x1c2c26686670fea 0x73e2fa85f70d9e)) (q (w 0xe240e783b50ccd 0x65434684f10a66 0x199a0e7c20d041e 0x65434681cf0a86) (w 0x65608f820d041e 0x14cc08d83bd0e51 0x654332411b89e6 0x19dc02f86a4832b))) (q (q (w 0x1ca434e41cf8d1a 0xd0419d81cf0cea 0x83410781950646 0x524005883e832b) (w 0x85e052865e839f 0x8a6431875310cd 0x47c127c08d0f6d 0xb4c299826b8712)) (q (w 0x83418182290656 0x139c107867c8453 0x85e10b82290503 0x524264837705cd) (w 0xa760b782298016 0x1ad43a985330ff2 0x70427986a903ea 0x14cc443826a8547)))) (q (q (q (w 0xba406087530236 0x13cc19582d30606 0x9ac08d86b484d7 0x30410b82a3013e) (w 0x85e181820d05d2 0x1c02281b100e1 0x14c1e083bf05ce 0xa9422984810992)) (q (w 0xba406680270d96 0x1d6c244832b0606 0x141d3808d023e 0x10c076888c808b) (w 0x3dc07982a9007e 0x6c604687590706 0x1140e483bd0571 0x20d410881b10b06))) (q (q (w 0x1d6c2998101042e 0x19f410682f3023e 0x2132022c0a5000a 0x11433b8545035e) (w 0x19f43ad85330712 0x85c002820d014a 0x19dc41a81b0808b 0x160c24e86cf0f66)) (q (w 0x47c046825b0f6e 0xe241088213041e 0xcac169820d0a66 0x19ba022c281008a) (w 0x40606082e90236 0x116022820d0606 0x19b20d7c20f0cbd 0x67c0e7816f0ea6)))))))) (q (q (q (q (q (q (q (w 0x14c4181809f03ea 0x13cc0e0820d106a 0x3c11b824e833f 0xba42998389033e) (w 0x135c266832b05a6 0x1a8a007c20d09e6 0xcac16983050076 0xa740fa403b899a)) (q (w 0x27c127419f8382 0xec3a9847d033e 0x47c29985310712 0xc0c10682e9001e) (w 0x13cc26b832b05a6 0x150408f88a6801f 0x133426b81af001e 0x3e0ca832b008a))) (q (q (w 0xba4337805f0235 0x3c0fc81fd041a 0x1a34352400f8182 0xee1a0833b0d3a) (w 0x3cc07b805700f5 0x47c2b0858d04b6 0x143384045811a 0x1504453400f801e)) (q (w 0x158402280cc80bf 0x12ac3034045811a 0x234079407b8f66 0xb4437940f3823e) (w 0x176266805c832b 0x67e1a0833b0d49 0x19e42f588810c8d 0x6be283850309aa)))) (q (q (q (w 0x115c173800b02e9 0x4920d8c3d30992 0x17f421984790e5e 0x7600e816e8393) (w 0x2b20fac43f1055 0x103a016c02f005a 0x17f421984790e5e 0x13cc3c681228423)) (q (w 0xb241d188828247 0x10cc432882a842f 0xe242a281d6846f 0x93e085823083af) (w 0x1832135c4e508b5 0xa062a184d90dba 0x12e4190809f0179 0x2b214ec00f05a2))) (q (q (w 0xb406642a38082 0xe8c2e686cc854b 0x2f2162c4f1057f 0x29427282c7836e) (w 0xb141aac69d0656 0xb16007867d0d6a 0x3c11e86db04b9 0x4ec18d425d899a)) (q (w 0xa9209dc2d1053a 0x18c431e86e30ac2 0xa7626c83410bb2 0x9c419082e10551) (w 0x93c11882170222 0x6842e685eb0706 0x1a341d184f10a5e 0x18cc3538504842f))))) (q (q (q (q (w 0xa2414186cf0fee 0xc641e1873705e2 0x4ec14e8685069e 0x47c00780c10d5e) (w 0x13c42668341011a 0x85c33d84d90746 0xa9623f86cc8277 0x8c40db81110276)) (q (w 0x68410b867b049e 0x13c41d1868d0a5e 0xe84154413b858a 0x141436d8238842f) (w 0x14ac24b84170346 0xe36361834f88ea 0x1a6414e86810592 0x47c00780bd014a))) (q (q (w 0xe0c2668341011a 0x17b410b40bd836e 0xabc29782310332 0x85e3a984ef08f2) (w 0x2f63cc8383017a 0xb2433984230b89 0x3c36184cd069e 0xe0c1a0808d023e)) (q (w 0xa7410b8678853b 0x1e641c180bd0cea 0x85e05282c6817b 0x1e6405e867b0d36) (w 0x3c16283410276 0x640168564817b 0xbbc066816100ae 0x1b3c2c281dd01ee)))) (q (q (q (w 0x16c42d986e30eb2 0x3c0d582390b5e 0x1ac40db808d023e 0x14740d68786805b) (w 0x15fc25d823905ea 0x185c30785b90d9e 0x1aac20c83c707f2 0xa0c16887f7061a)) (q (w 0x1cdc34382630512 0xc8c19f83190786 0x3c17480c1005a 0x14bc230808d023e) (w 0x19f40db84f10746 0x11fc35884e30d62 0x3e408882a90892 0x93c118838306f6))) (q (q (w 0xe8c29781a10cfa 0xb605e868d09e2 0x16cc26c870b035d 0x13342a0823d04ba) (w 0x3c060802d0682 0x19f2016c0bd023e 0x97202bc00f06aa 0xb402b85410f32)) (q (w 0x9c2016c11f017a 0x81a02bc321051a 0x1162d380450306 0x1e5205ec4f3057d) (w 0x70436781b1061a 0x125c0d182390b62 0x48c23a804f059e 0x47c00782e90d96)))))) (q (q (q (q (q (w 0x2f434e84f3011a 0x4ee35a837b005a 0x3c31880450c79 0xbc425c8413023e) (w 0x48c167838c808b 0xd0408f800f110e 0x2f41c1813b099a 0x73c0ba4123805a)) (q (w 0x21f4137841503ce 0xe8415483d70bda 0x1d4c23c822d0a5e 0xba41c180bd0246) (w 0x2f6336802d09e6 0x70411c81950991 0x1f82091c4f30356 0x16c418687070d9e))) (q (q (w 0x132411c812305c6 0x120c22981c10356 0xe8c346852f045a 0x23408f800f05d2) (w 0xb405e848909e6 0x48c080802c8247 0x81c0b9871e8203 0x6425282ad0d8a)) (q (w 0x104c17780eb01da 0x46407980f70f2a 0x16c42d387590d9e 0x11240d582390b5e) (w 0x1541c1837b0552 0x48c34e81010f1a 0x2f4046811f001e 0x5740c74019805a)))) (q (q (q (w 0x10438f86c502e2 0x3dc07580ed0086 0x16d43ac811901e6 0x11240d582390b62) (w 0x15429784610906 0x1a74116878d0746 0x1ac400c832b0076 0x13cc046811f001e)) (q (w 0x6601680bd0912 0x13cc1d182a50a5d 0x1b140b981868077 0x12742528207055a) (w 0xbbc06680ed0022 0x3dc08c82f10826 0x1d64367858501e6 0x16cc03985a70aaa))) (q (q (w 0x8e417385af0b62 0x8b40e081ab101a 0x112423f82950a5e 0xb4c1c1837b0552) (w 0x3c174803b0d3a 0x2f4279808d023e 0x4600c83f3005a 0xe7c29783831115)) (q (w 0x1a1c34e826d0746 0x44191833f0656 0x4601684f30032 0x9742d884ab1011) (w 0xd042668541047a 0x47c00780bd0022 0xa1c24d4011811a 0x1cdc190805706e2))))) (q (q (q (q (w 0x9c2c385048033 0xad424d8071082e 0xeac1c380530562 0x14c429987a708fa) (w 0x175c12d402789e2 0xb634b80a5023a 0x23408f82e9004e 0xee26680c101e2)) (q (w 0x14b41ba87a1070d 0x126c20b85048087 0xe1c36782b10c66 0xba416882e105e2) (w 0x4441184071899a 0x14bc23e80710032 0x67c04680c109e2 0xb4174804310e6))) (q (q (w 0xc1443986770076 0x8e411e81a30a86 0x67c046811f001e 0x1ea00cc0110cde) (w 0x1c2c2d886cf099a 0x1bec1f8402d8b66 0x1c601686668077 0xe1c2e282b10f8d)) (q (w 0xba401387a70d2e 0x105c41e4027899a 0x13342ec85050d06 0x474022407389aa) (w 0x1e3403986330d9e 0x3c4046811f004e 0x13cc0e984cd0182 0x150c35084d50346)))) (q (q (q (w 0x47c0078239047a 0xb411e402780e2 0x47c00786a3060a 0x11e4021852e805b) (w 0x643a984ef0087 0x440cf802d05d2 0x3c08f82390346 0x10c3a940198cde)) (q (w 0x68c00c84f3004e 0x47c00782e90472 0x440cf866f005a 0x64038866e8033) (w 0x8f200cc011033e 0x19bc00c854100e2 0x47c0078011033e 0x3c10b40118576))) (q (q (w 0xf0a013c65f0033 0x9c40d08289049e 0x5fc3f4868d0a5e 0x1992016c3a306a2) (w 0x1d6c0168863004e 0x9e0608011000a 0x5fc3f484010a5d 0x139400c40438746)) (q (w 0x10c00cc6650cbe 0x143ad80c1004e 0x2743f240278022 0x5bc0058009027e) (w 0x70435481f1045a 0x1b7c3f240438402 0x8bc3dc80bf008b 0x30421c80430236))))))) (q (q (q (q (q (w 0x1ba4002875b05d2 0x1c600880270252 0x1f9404083e71005 0x10c039c7b9017e) (w 0x1c408d822f0886 0xd9409482e90182 0x1d6c0e086e90e52 0x1c601380050022)) (q (w 0x27c0f884031029 0x8040e086690366 0x4a433280050eb6 0x1ca403886e9085e) (w 0xd943308011004e 0x9e01380110e52 0xcac060802d0cc9 0x44002875b004e))) (q (q (w 0x4401383230e52 0xc8c19f804710b6 0x2112013c011004e 0x15841c3825b0752) (w 0xfac2ef82b30986 0x20740e6803b07e2 0x1d6c04682e90872 0xb6002863f10be)) (q (w 0x16e436b80fb0471 0x21b412585df0bb6 0x3c26783c70ea2 0x199c334808d023e) (w 0x9c01686610cd6 0xb6008863f04e2 0x9c00cc8370031 0x7d41b7403b805a)))) (q (q (q (w 0x1ee38b823c80e3 0x199c03d85450cd9 0x3c17488410712 0x14008875b023e) (w 0x199a01dc03b004e 0xee013803b0676 0x2062a283251161 0x72204ec0270ccd)) (q (w 0xec00280110eb6 0x3c040866c817b 0x1904040c661023e 0xec008809d017a) (w 0x210200cc0270032 0x30402187290626 0x14008875b05d2 0xb60168019004e))) (q (q (w 0x20ac18881e30a69 0x8dc2fe821108f2 0x204333403b8866 0xb401d82010b4a) (w 0x44002875b0032 0x1c4394402d804e 0x4417480c10402 0x1c6013802d0032)) (q (w 0xddc00583db1005 0x10f41d680bf054e 0x2104117804306de 0x30408d82b91056) (w 0x9c002875b05d2 0x8040e08071005a 0x1ba2038c0110032 0x1c4040c7290b42))))) (q (q (q (w 0x6400882e90182 0xf7a00cc027005a 0x1b5c07b83e30302 0x92c00985db0b16) (w 0x19a426783c70ea2 0x2074330866b082e 0x1d6c31f803b1056 0x4a433381c103ee)) (q (w 0x210418982b88027 0x7dc3ad82e90086 0x2340fc80130252 0x30400c8005023e) (w 0x217441540278022 0x169433082bd0242 0x4c3368545004e 0x47c00281290cce))) (q (q (w 0x640fc81f7011a 0x178c3c240138022 0x10c13280a1013e 0x19a433084a70cd6) (w 0x20740fa80ab0136 0x9e33282e90912 0x110c08d822f00e5 0x70439486e906ca)) (w 0x7dc332832b004e 0x1d6c0fc8043011a 0xb606082e9000a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(1,116556756066328),(2,8523522073),(7,5704769561),(8,140204376236057),(9,140202161643545),(10,115464000905005953584709663),(11,1040504),(12,140193437253657),(14,616563660694777932176900161685),(16,68916741670855888258367625),(19,347129391470795552520753283602766556209172),(20,139653010366582),(21,99135754527523827993837585),(22,631424684154330652340679811097),(24,125358553686040),(34,1121521663822954643),(35,140204444549336),(36,68916741670855888258367620),(37,222654191878160),(43,74357535124988017411506326),(44,1031425481684189330),(45,107598678090285486655184964),(46,113643749955241951195758647),(47,36574359997423613077028896),(49,15827743304542046003208),(55,132507124957329),(61,38689205319405180889268256),(63,127558718496969),(64,75264155675696698442047640),(74,14295515285),(77,136905372786871),(80,12544240881519320178708),(81,11437512781245968539673),(86,51509978416033109481407974467386343428),(87,881448370841818217936086138929),(89,1031441426817679508),(91,113643749955258444944171081),(93,118210252169369),(97,69826907906105),(105,8523251546599267180693),(109,2051917666227627554172016098750249209709649993),(131,129660762420795607546544150),(134,609131788111892360949530804372),(141,77078208442868198486237336),(142,1531290399598616596),(146,9408924972660920205494),(149,12987084341976047886353),(152,70126220906306276448059542),(154,13577312604388730871825),(155,74357424268861745652768918),(162,13577380161132323209317),(178,108312969625746),(182,135801364340898),(187,16040419490),(189,136904701649097),(196,886400735498763035597200678959),(205,15385534880772721909780),(218,7932928714643804045465),(220,216057726263300),(221,1107986124788408470),(223,175930450886673),(227,972878135094829192),(234,38689795628724689947836464),(235,552155413254748423082392092697),(240,257522661221276436268543426585),(245,855785096552431766),(249,316949224417054769037705674784),(252,12214280217),(270,16644489273),(271,1441221706256941087),(272,93696104703966975552118806),(273,1396185707231764518),(274,3732416506929425325266455986593936),(276,74357166118043449141026979),(277,12618117933655130808342),(288,42374132427704839664866531106911289376),(291,102762974766780527046967373),(299,127008962617545),(300,13577380161131719172169),(303,13134568225872584286281),(304,103368729025234195102474310),(307,973114566983039885194119266308),(308,3763460089245669244944),(309,1022565072027804383796517068825),(317,1085493419445919908),(318,1044962120432017571),(320,36573585094532889133375520),(322,792320314680017686342433964087),(325,1148547113099509926),(330,140203505017022),(333,574473094970082794893888233608),(337,51509978416033109481407974467386343437),(343,140203907670175),(348,140204444418232),(352,12618036868861838139465),(353,1031425481684230277),(364,103367511445551387431854150),(373,107598235323379625314517013),(375,1531272257522401300),(377,140204444598462),(379,216061149134924),(380,1108012516490518706),(382,8560320694377231589580),(388,13208332683068834390054),(395,77077544224957612397109392),(399,111229993524735998929010736),(406,136904298897591),(408,1966129),(459,126034354072509317433073700),(460,2743315646618617993720764721383715631895560214),(461,871582634218982377932177735712),(466,1697927432423997472),(475,60453338465727814426632340),(484,3726688208735562776580),(486,3800475185030400983044),(487,267426484283635823224025587732),(496,107598678099291036441133092),(498,13134590742770135670820),(502,69825498636344),(503,8892362092101714083972),(517,74357498236005667501949093),(521,1531291499177353236),(526,1744992),(528,616563056268896739142911049880),(549,13134626775416653520932),(550,1022575349041176433238810968114),(554,1148550411634647238),(563,108203030288100962167349295),(567,59489889687644719326815724927050891286),(584,34156139369260888713928752),(598,106390194929469434559201311),(600,2596448046424512667976128891912224),(605,126035018231867610875183154),(610,125358554259588),(643,13872528070709319761976),(660,9408924972109150945454),(676,216056316706820),(677,218255339962372),(678,1697253593662491852804),(680,128450877253388956818538501),(681,224853215133712),(682,3383639),(684,217706389553168),(685,13872496542762679328824),(686,103065649033629340355321944),(689,1121531563320451273),(690,2656538328690782707716),(694,215507366297616),(695,3481969),(697,3514697),(698,140204242100287),(703,3416421),(706,3449113),(710,3547421),(713,3252519),(714,12416393336),(723,3383611),(725,1950125713021878298),(726,76774722591347080636080247),(732,3547457),(735,3252549),(736,4464621025926817710112),(739,1022575349041176431039385059378),(740,1108014716319056050),(741,127558718095523),(742,1148553161084854494),(748,13872496535615048327224),(750,13134626772667739963428),(754,12655042948649678733344),(758,140203505017002),(759,136903761911961),(765,3514721),(766,136905372786904),(770,7859114700806403817619),(771,113643491687329514348281912),(778,201763470950416),(782,1148550411902910640),(783,136904567349449),(784,3088753),(785,10201014327),(790,136905372786872),(794,113643749955255696165109847),(801,38387305919409498479771664),(842,10872889493),(852,136901949841558),(859,1040432681274597526),(863,106390194929469434559651872),(864,846844682201284956691416670239),(866,3911115109376611991556),(867,1441222256012804152),(868,1441256892709740600),(871,3416405),(873,15705260245),(874,1917141),(875,3481957),(876,828760198978150533),(877,3088705),(879,15302172819),(880,316949224417054760241209933856),(881,3383607),(882,391843407372484633),(883,3383655),(884,16712007863),(885,1121531561441165465),(887,38690090862199910280069152),(891,102765963355508643472253010),(892,124826092412252981700476978),(895,9076798002144061595846),(896,9076770979996407218326),(899,15369281682),(900,7932955736791659724953),(901,3449209),(903,3383679),(904,1585337444088922200),(905,12618253056487828676693),(908,136904701681848),(910,609131183648982553635815882898),(911,3911115109377417396240),(912,136903627808952),(915,136904701681880),(916,16711876791),(917,12544240882069075992596),(918,13872496541112740782136),(920,13872496535616122265656),(921,4722911466259017662520),(925,108203214751036998446268454),(926,1148544912666804387),(929,574473094970082794893887996036),(931,2353026940507877405001654930653252),(933,1121528813736099966),(934,4464580493531178008624),(935,8523368657784919367830),(936,12544240887016878317588),(937,140203907670206),(938,9408668240540568117401),(939,1148550411634647254),(940,3416349),(941,16712130686),(942,1121531562716373145),(943,7969961829224420925593),(948,4464580493530976682032),(949,136904701550793),(954,8449581680390569533588),(956,2231322579063310946032723608133657),(959,9408961006405741494454),(960,103368729025234195102449734),(962,103367511405016791560798230),(965,65289927187904618030112904),(966,140200551833744),(967,126457259958377),(969,55617339931263982684496008),(971,9076883580983483097254),(975,113643749955257346237980760),(977,1148553161084854462),(978,8191327264457341984921),(981,3137913),(983,14093889002891899494462),(984,1992455546986249207812),(989,609131183648982553635815882901),(991,33853834064321745101848592),(996,980554901308950645503720562720),(999,14093889002893577470046),(1002,108505446138378965351972886),(1005,11843381719002447020088),(1009,1071984270166646947),(1010,136901479923860),(1014,75264192600716639382978722),(1015,7261734061880625362045396885168198),(1016,1148553160681832623),(1017,13872528070710125199415),(1020,140204242755751),(1023,11806492721256488951839),(1025,1148554809345458354),(1027,140204243140719),(1032,871548477452536443167740338208),(1037,316947712484917911669084667924),(1041,32040113316027771239383056),(1045,140204444549304),(1048,968391031162069145),(1049,14462814868921438257198),(1056,77078097879507244427231444),(1057,109961968427140),(1059,1441222256012754999),(1061,100616321048724),(1064,117112149655684),(1065,846786653983331405525146026057),(1066,175929981542455),(1069,136904835915848),(1070,136904835915876),(1072,15053110669932885622814),(1074,77077913376038258323431607),(1076,15436529783),(1078,126457259827301),(1079,77078097884011944036024486),(1080,1441214009675546649),(1082,1148553160346099874),(1085,14362787959),(1087,1108011416508842147),(1090,1108009767576944787),(1095,12544321954009999646793),(1096,905319193217540233),(1099,72846340893919642727358600),(1103,65289927187904619238072468),(1106,1117009262330716247),(1109,68916741670855888258506900),(1110,125905155539076),(1112,12987016787981436002336),(1114,136905708208281),(1115,15200639582677662056516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1832430,get4 s1832430 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1832430 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210411783750759 0x9c174802d0236 0x7e400986650656 0x234002875b03ee) (w 0xb600880c10032 0x3a407581710a99 0x12dc2578209040e 0xf941e7813902a6)) (q (w 0x176c2d386d708ba 0x105c42e80a10baa 0x19940bd86e90cc2 0xba408d878d00aa) (w 0x9c336802d0102 0x7e400986650656 0x443ad801903ee 0x1417480c1011a))) (q (q (w 0x160028671001e 0x141431986cf0e55 0xc6a007c4cd0852 0x75a008c2e10752) (w 0x4e179852f041a 0x76c0ec82a301ed 0x98c1da83fd018a 0x27c02b87010712)) (q (w 0x6627182dd082e 0xcc10c82670acd 0x31c07b80410aca 0xf1c2338135023e) (w 0x1b9c37184e30832 0x16142d887590b5e 0x151412c845d0b66 0x9e43885b50ade)))) (q (q (q (w 0xb61c2837d05f9 0x1d2c2fe82710841 0xce3ad85630696 0x90201dc20f04d5) (w 0x151415e8345063e 0x91425283de8083 0x22c1068301015a 0x118401382f3010a)) (q (w 0xf1c0a281350032 0x21a4335866908ba 0x104330885b0c3e 0x1d642bf856f0bf6) (w 0x16d42db86e30dce 0x151443885af0b62 0x105c0d583810cce 0xb7401980470cda))) (q (q (w 0x198c32f80c10696 0x47c28f875b000a 0xeb440387788033 0x57c2a680f90726) (w 0x7841e383b102c2 0xdf420b8669083a 0x198433280470e96 0x147c3ad866d0ac6)) (q (w 0xe4c08385a2804f 0x153410780a301d2 0x105c0f0816102be 0x32c01780870116) (w 0x99401d85810192 0x158c3308335014a 0x199c08f851f0eb6 0x14331866f06b6))))) (q (q (q (q (w 0x126415b83b28067 0x68c1c9877908c2 0x5840af82390a9a 0x21b41e381e1041e) (w 0x199c019802d0cd2 0x21c017802706b6 0x17cc06480cb0116 0x99401d85810b5e)) (q (w 0x9bc19a877f0cd6 0x198c33685630cc2 0x47c28f875b000a 0x1994052887b0cde) (w 0x6ac37240278cbe 0x47c00c8665004e 0x198a00cc66f0cbe 0x8043904027800a))) (q (q (w 0xbe33780270032 0x56400388750e39 0x80427980950fca 0xbec40140338382) (w 0x1c7409f81490fca 0x70410084f30016 0xf9c05988028077 0x1c7420180128083)) (q (w 0x56404d80070cda 0x2543f280410066 0xc8c1af86610076 0xcb437487290cce) (w 0x13cc06082010382 0x19bc0138019005e 0x6630a84708027 0x135c132842307f9)))) (q (q (q (w 0xa60978028804f 0x7b2017c43b112d 0x194a019c13f0286 0x13bc205404183fa) (w 0x105423c84468087 0x9ba023c4ef0822 0x13bc43740578696 0x1ce1b182b880e3)) (q (w 0x504040c19902e9 0x1722043c5ed052a 0x72c0ab815510a2 0x13b400e87ba8117) (w 0x1b1a00ec2010382 0x23600b85390fb6 0x53204dc1270485 0xb43a5409d82f2))) (q (q (w 0x1e040f8402d8872 0xaa2051c4c705a2 0x5541f740a584aa 0x89c00a40ab8012) (w 0x2c409b81ee802b 0x2b60ff81c10016 0x1e4a001c0050005 0x1b6c42a40b38122)) (q (w 0x81437540bd8e5a 0x3161ab878a817f 0x19aa063c7190cd5 0xfcc13840c98866) (w 0x3361f984408197 0x19aa074c3f304e5 0xf5c33540eb87a2 0x3c6203866a81db)))))) (q (q (q (q (q (w 0x19aa079c4790cd5 0x105433540f9881a 0x4061f9816e81f7 0x19aa083c4350cd5) (w 0x13dc33541118862 0x46e1f984448233 0x19aa08fc4f50cd5 0x10bc335412189de)) (q (w 0x4a61ec866a8247 0x19aa09ac4730cd5 0x9b4335413788fe 0x4ee0b4866a8273) (w 0x19aa0a0c4050cd5 0x5ac33541438812 0x536393866a828b 0x19aa0abc74f0cd5))) (q (q (w 0x1cf433541318262 0x5761f9878e82b3 0x19aa0b4c5ed0cd5 0x95c335416b8fc6) (w 0x5c63f6866a82df 0x19aa0b9c4550cd5 0x1d4c3354179855e 0x5fe3b5866a82f7)) (q (w 0x19aa0c1c7970cd5 0x14a43354125824a 0x34e069866a830f 0x19aa0c7c27d0cd5) (w 0x1d5c335419590ca 0x67e145866a8333 0x19aa0d6c2950cd5 0x1adc33541af862e)))) (q (q (q (w 0x6ce316866a8363 0x19aa0e4c2f90cd5 0x1c433541cb8732 0x21e043866a80e3) (w 0x72023c0470cd5 0x10c335401d87e6 0x2b61f980ac8087 0x11ba0e6c4d3002d)) (q (w 0x5c20e7c5550dce 0x17bc10180430b96 0x3ac0a680c70246 0x64c3c682308087) (w 0x14bc24a806f022a 0x4d422b406f8a62 0xe9427f40c781da 0x14ba091c5410356))) (q (q (w 0x704161414d81e6 0x13cc056417183fe 0x6ae07584c88327 0x4920e9c18d08e1) (w 0x1844114195832a 0x142a030c3bb076a 0x214a02bc17f00ae 0xd0c3cf417f8666)) (q (w 0x4d424941d78a7e 0x7661ad8666826b 0x199a0edc3690ccd 0xef433341e186ba) (w 0x79e1c1866683c7 0x199a0fac37f0ccd 0xe9c33341f98746 0x81e1df86668407))))) (q (q (q (q (w 0x199a104c3c10ccd 0xb2c33342118592 0x8661b38666842f 0x199a113c3530ccd) (w 0xdec333423186f2 0x4b60968666846f 0x199a097c12f0ccd 0xec41d642398786)) (q (w 0x93e1d883ae8483 0x4ca12ac3b106dd 0xec41b641338762 0x30e0e680c284af) (w 0x7520e6c54504b1 0xd8c01d41d58a8a 0x36e26d80da8077 0x1e9212cc1f90a5d))) (q (q (w 0x15043cf425b83f2 0x99e10b829684bb 0x6ea135c13f0201 0xc9c17841bb8162) (w 0x76c45a426d85a6 0x536090814c83b7 0x9c60e081190991 0x9ce27881f90a65)) (q (w 0x6ea13ec5cd0551 0x80c29941bb8232 0x15d44084203845e 0x8be2a28127047e) (w 0xa0e0a9824d07c5 0xccc29b839101b5 0xd0c09384b081b7 0xa1e1c481f90a86)))) (q (q (q (w 0xaa2144c1c10ea9 0xa3611b828b83ce 0x902046c2150119 0x20aa0bcc14d02f2) (w 0xa1a14ac439040a 0x146c25d42878846 0xa8e17b8832853b 0xbac152c1510d89)) (q (w 0xbbc16a82d7011e 0x133c367857f05da 0xf7c25a82ec855b 0xcf4214824b099e) (w 0x117c22c82a4855f 0xac60148052854b 0x62140c20f0501 0x40c0c5805b0916))) (q (q (w 0xfe412f802b04fe 0x15cc16087850612 0x18ec2aa86e70afe 0x92c26786310c66) (w 0x3e2015c265078e 0x714442405b81d6 0x97e1a184fe838b 0x11841fa811f00b5)) (q (w 0x8e202dc15b082e 0x14a10bc12f042e 0x902096c12f025a 0x1f54013424186ea) (w 0x18c427f84a10946 0x99421184d5039e 0x1eac3d740278666 0xcbc27f41cf89fe))))))) (q (q (q (q (q (q (w 0x229429f863484ff 0x89c12d42b389f6 0x75c31081cc84b7 0x24c30241d78996) (w 0xad609780e08127 0x48a15dc4d5050d 0x42411242bf884a 0x43c0f54109809a)) (q (w 0x14425f816d0106 0xfa4018416d8016 0x43c04184c30ce2 0xa4c1b0816d03de) (w 0x36406e803d0522 0x30400380910212 0xa2405a804d0382 0xa24338404d83fe))) (q (q (w 0x9ac08c408383fe 0xc2084c1eb03de 0x37401b8361115a 0x3040e883b701b2) (w 0x13405a81ff0382 0x198a026c10b0106 0x134060c0990006 0x3040e8404d8106)) (q (w 0x704041804d0212 0x13605a805103fe 0x432028c0170ce1 0xad2041c1ff0382) (w 0x7a40ce80531122 0x3841318260816b 0x14c448812f04ce 0xa5c10880cc8183)))) (q (q (q (w 0x41c13780fa8213 0x79a038c07101e6 0x21c154816f04ae 0x71416f82e50086) (w 0x2c4075808304e2 0x5c40aa800d0326 0x13cc0e081ff03a2 0x4a40cf809c8087)) (q (w 0x90420e82e6810f 0x5640a3819f062a 0x454040814b0016 0x6b409b81690a5e) (w 0x652005c2a70242 0x15e0d980c900ae 0x55c37f8113049d 0x86405a409d8272))) (q (q (w 0x32620d81f2816b 0xfe41fe818b02c5 0xb741a4809c81d7 0x30437b80e2813b) (w 0xb4c10c804f0072 0x31644880c48183 0x10a412f83970c65 0x4362a188468217)) (q (w 0x1132087c0050061 0x47c04e4115889e 0x37442180de813b 0x484079806e81bb) (w 0x10a412582ac80df 0xbda06fc45f08b2 0x11c400c8619071e 0x1cec1fc818b0c86))))) (q (q (q (q (w 0x1d4152411f878e 0x60407a80f706e6 0x47c13b83e302a6 0xf1c21484d50996) (w 0xeec1da845f08b2 0x18f42c681d7024e 0x18c437386330afe 0x13fc31d85fb0256)) (q (w 0xd0c26a84290996 0xf1c1ef80758a86 0x150c27f86330afe 0x135421483430996) (w 0x3de0c6818881eb 0x12c185810302fd 0x3ac3d8859705b6 0x135413283f90316))) (q (q (w 0x6e416d81148097 0x1b04142856d0a92 0x16e4371804b03f6 0x62c2aa82d90c7a) (w 0x18c4373826507f2 0x13541a1854309fe 0x150c0fd87fe8097 0x40e2a9886081d7)) (q (w 0x13fc31d85fb0959 0x10a41a184cb0a86 0x14841da412189aa 0x4ac15081210032) (w 0x132c27f863b0bf6 0xd0c2a184d50852 0x16e40eb823d0033 0x132c2a184ff0c7a)))) (q (q (q (w 0x48626a84290686 0x4f609e81b902c5 0x112a0a5c27707f1 0x13fc319857f00ea) (w 0x13541a184cb0a86 0x4ac2ac40758852 0x5440b185930426 0x1bbc31d85fb00ea)) (q (w 0x18f42dc823f01ee 0x13fc31886e7024e 0xf1c1a184cb0a86 0x40a03ac42909aa) (w 0xee403181050a42 0xfec13b82790032 0x3dc03a873b0612 0x18ec2fd81d7047e))) (q (q (w 0x3d41e386310dce 0x132c27f863d0b72 0x49c26a84290686 0x14841ce40638a86) (w 0xfec13b81210772 0x18ec2fd873b0612 0x17c411a812701ea 0x18c0d481a50aa6)) (q (w 0x150c27f86310dce 0x10a426a83430996 0x1f40774075878e 0x9dc1fc811500f2) (w 0x12c10d839d0772 0x5440be81630a96 0x163438f84590896 0x18ec2fd86330afe)))))) (q (q (q (q (q (w 0x4f42a985f10492 0x15b4093863d00ea 0x6940d485590b26 0x1b9c07a824d00c6) (w 0x132c2a184ff0c62 0xf1c21484d50686 0xeec00c814a8097 0x17ec31886e7078e)) (q (w 0x132c2a184ff0c76 0x6626a84290686 0x1dc03c811505ed 0x58c3d880ef0b22) (w 0x74a03ac15102fa 0x112c22c82f70c32 0x9dc39d83f900ea 0x3ac08280fd0772))) (q (q (w 0x8d400c804b043e 0x18c437381d7078e 0x17ec319857f0b1a 0x3d412682490c76) (w 0x132c27f863d0b72 0x49c26a84290686 0x6603181a50a86 0xbdc30c801508e1)) (q (w 0x1d407387b0802b 0x5422c844b02a2 0x1c3c37385a70e76 0x9342bf858d0c62) (w 0x6436381fb024e 0x18c0d2863d0b72 0x13fc31980f50492 0x150c26a84290686)))) (q (q (q (w 0x82a00ac4cb03ae 0x3fc151844f08a2 0x5413b83b9072a 0x17ec31885a703ae) (w 0x49c07a82490c76 0x13fc00c8063034a 0x10a41a184cb0a86 0x9dc1dd401589aa)) (q (w 0x1b9c1e3801507f2 0x3d431d85fb0c62 0x132c2a184ff024e 0x12b426a84290686) (w 0x150c27f863b0bf6 0x135421483430996 0x132c2584015824e 0x12e21484d50686))) (q (q (w 0xc241fd846b0739 0x1164225815102c6 0x164c2a985f10e3e 0xf1c21484d50ab2) (w 0xeec13b811e80eb 0x5402580750542 0x6a400c86c703f6 0x9240938063034a)) (q (w 0x16e42bf85fb01ea 0x18f4319863b0dce 0xd0c2a184ff0c62 0x1354265842903ae) (w 0x132c2148282802b 0x194c41886628033 0x764287404b8cca 0x5d40cb80f880c7))))) (q (q (q (q (w 0x68c0c3407582ee 0x1e63c681ec80ef 0x155437387ef0581 0x8e203ec4e104ca) (w 0x4c32940e7825a 0x3ae094800c8027 0xa92073c21101cd 0x4640d540ef8112)) (q (w 0x90c0d1839a81eb 0x18f431d85b90bf6 0xc4c089824081ef 0x3e639485330d52) (w 0x40400e80450e39 0x8040e082550076 0x14d4103861c803b 0x2ac0ba80810322))) (q (q (w 0x1161e9847508ae 0x22da040c4f104b1 0xb4c1e3824b00fa 0x3f6311865e8157) (w 0x22616b808905e1 0x8e17f80230989 0x1407fc41d0cc5 0x40627381db0ca6)) (q (w 0x40e21f84e70eb9 0x20ac0fb84fb0025 0x4a081c103087e 0xaa2082c4fb01fa) (w 0xdf40f283850f46 0x1c8416e834b063a 0x40c27380570196 0x3e4116801c8227)))) (q (q (q (w 0xb402b81130e52 0x40c08084e70a3e 0x194c0028663020a 0xb60af865e803b) (w 0x7427380bf0cc5 0x198426780aa80af 0xc8c02b81030cca 0x6cc27388b506b2)) (q (w 0x74102882b082e 0x14400e82950cd2 0x2a4110401d89f6 0x15e12285dc80a3) (w 0x13405d80b50369 0x14a054c1c103fe 0x1b3c31885550182 0x13cc10140ab8c66))) (q (q (w 0x7ac1c48712816b 0x2ac3c687f90a66 0x155427984cd0182 0x2d431986cf0c62) (w 0x7fc05940b58652 0x2fe28d85c68167 0x21fa060c42904bd 0x3cc33640f98386)) (q (w 0x1942079c41b084a 0xba408741018b56 0x8b403b823e8207 0x1ec2ff821d0b72) (w 0xe242a181270e22 0x19c40bd814d041a 0x198433783390206 0x43c037867080ef)))))))) (q (q (q (q (q (q (q (w 0x51c03a410585d2 0xaa407680c70306 0x414331838506fa 0x4e409240758232) (w 0x31e081867102f2 0x31c10881350515 0x31c03b8236818f 0x1992063c661003a)) (q (w 0x56c04f83230262 0x7740ef86070ab6 0x16bc2d986e30e16 0x83c26c85430d8e) (w 0x31c07f40ed836e 0x10a420d841707ba 0x1d2081c4250cda 0x19b420d841707ba))) (q (q (w 0x19b2081c103084a 0x4ec27f80710a82 0x3ac00683290156 0x26404b84d70cc6) (w 0x31407180b30cca 0x13c279804d0072 0x7040fb81af025e 0x2ae02084fb043a)) (q (w 0x344062c1b10019 0x11c11941058122 0x3409d81ed00b2 0x227c058826f01d6) (w 0x13c01a81050106 0x10402681c103ee 0x41627d821d0232 0x41401e801f0db1)))) (q (q (q (w 0x8740e0804103ee 0x1c1c043410589f6 0x3ec33881a1008e 0x34c09d826f0186) (w 0x3ac00680b90cc6 0x2cc0708099012e 0x4640e081f701c6 0x6841584087843a)) (q (w 0x16426b80fb008e 0x33c0f6866504de 0x340d8813b0172 0x4640e084fb01d6) (w 0x130c0d080fa819f 0x7440a288ab03da 0x19c4014803100a6 0x70444f826f0232))) (q (q (w 0xf8c125866281a7 0x130c0e8814f1156 0x44e3348661078a 0x19a40e6817b0cd9) (w 0x7a408ac1c100b2 0x15fc2b78113008e 0x150c06086330c72 0x10a406981af025e)) (q (w 0x9bc33484d70996 0x20c44f80590cca 0x21c0e380cf012e 0x7f40fb8661020a) (w 0x464020804d0382 0xa5a023c4fb043a 0x7440b2829f0282 0x6bc0368009000e))))) (q (q (q (q (w 0xdc071821d0382 0x7dc27d8097008e 0x48c33640098082 0x20e14f8417020e) (w 0x83404180250db1 0x1b4197800903da 0x45c08c81af025e 0x135c023803701c6)) (q (w 0x19a4265889f0cca 0x1c020809700b2 0x7dc27d821d0382 0xc4099841c8013) (w 0x2433880258052 0x164071866509ae 0x1c04b8037113e 0x1340e081fd03ee))) (q (q (w 0x11c27d821d0082 0x19c420e80308013 0x11c0fe81030156 0x71c02c86690996) (w 0x13ec10e81c10082 0xa4099408383ee 0xafc3364029809a 0x20c197802900e2)) (q (w 0x4ec0f6820d01d6 0x2e433284d70232 0x45c004800d0362 0x16433484cb01c6) (w 0x8740e08041038e 0x9a2014c1f709f6 0x16e43c2823f034e 0xe4c2ea85df0aaa)))) (q (q (q (w 0x85c093881b023a 0x19b42a081cb0a5a 0x19c40d7807100aa 0x133419482d30186) (w 0xa404280990cc6 0x7b4332820d09ae 0x6c409d809f0172 0x7dc0e380eb001a)) (q (w 0x87408c81c10082 0x24023827509f6 0x5ac14780fa8053 0x7b4075800d0342) (w 0xa444881450376 0x7dc08c80470012 0x874020804d0382 0xcbc0e7400989f6))) (q (q (w 0x14e4018841d0053 0x7f401c878d0ce2 0x135427d821d0082 0x106c265820d0cca) (w 0x155405140478cd2 0xc405b80210c62 0x122010c3330a72 0xac2aa86630146)) (q (w 0x198413286690c62 0x14b42a182388057 0x13fc12e866d0932 0xd403480670056) (w 0xccc010867100f2 0x7f4330811b04ca 0x7b40da866509aa 0x7dc0f880d701a2)))))) (q (q (q (q (q (w 0x10427d821d0382 0x24334841b0996 0x7b40688059008e 0x1040da800903e2) (w 0x7dc27d821d0382 0x18cc13f841c8043 0x132c20d85dd0afe 0x7441228669029e)) (q (w 0x198c04c830100b2 0x13cc33885390186 0x6d43328021097e 0x8740e0804103ee) (w 0x8600484d509f6 0x7e09f801f0019 0xdc44881670019 0x87442580408057))) (q (q (w 0x1b3c136403189f6 0x8e42a1825f0c66 0x30c33884f30452 0x21404c8663099a) (w 0xf403280690062 0x7c26a81c1001a 0x84015815d0cc2 0x10427d821d009a)) (q (w 0x7dc36c86650012 0x874010801f0382 0x19c200fc04109f6 0x12c26680c3050e) (w 0x7c06583030f4a 0x7f4010802b0cc2 0x13ec10e8041009a 0x1b7a00fc00909aa)))) (q (q (q (w 0x30c0e886630eea 0x2c433884bf01ba 0x1c0c980ad0122 0x92003c1c103ee) (w 0x135402681fd0a3e 0x1c02c801f01c6 0x13ec10e81c10082 0x15a010c00903ee)) (q (w 0x1b431982970afe 0x150c197813309fe 0x9620d84cb09aa 0x8c40fa87f10551) (w 0x38c096822d09e6 0x7dc0048007003e 0x19c427d821d0082 0x594084402b8042))) (q (q (w 0x8b401580330536 0x1340a78025025a 0x3a4332801f01c6 0x1c02c8669113e) (w 0x7dc0e080410012 0x874010867109e6 0x874020884b09f6 0x824299402589f6)) (q (w 0x198400a812d045a 0x8433884f3004a 0x7dc07180590cd2 0x24003801f0382) (w 0x8627d8041043a 0x13cc050807d0ba9 0x961e3841b0ce2 0x13cc029816700f1))))) (q (q (q (q (w 0xb3401182968057 0x943308743019a 0xac042801f07ba 0x25c00680c30ce2) (w 0x8740e0804d000e 0x8404c866303ee 0xc0c07484fb0082 0x18cc12e40238012)) (q (w 0x47401786cf0cda 0xc0c0748329099a 0x27c2a182b4804b 0x1554319878509fe) (w 0xca426685d50d9e 0x19840ae8265023a 0x13540118669004a 0x19c40158085003e))) (q (q (w 0x3404c86630186 0x240038021012e 0x8740e08041009a 0x206a011c1f709f6) (w 0x1e943af838905a2 0xbe18a84c8804b 0x1e7c20b849b0cd9 0xbc4367863309fe)) (q (w 0x94017831b05a2 0x1ac03685430672 0x2e40a480e1025a 0x13c0118665036a) (w 0x30c33884f30056 0x25c331800d099a 0x7c01080850132 0x7dc00484d5000e)))) (q (q (q (w 0x874020804d0382 0x3c4264400789f6 0x6d41ab830f0196 0x70402081f709f2) (w 0x2600384fb043a 0x18c427f80f30a5d 0x1e1402185550cd2 0x135c191809f01aa)) (q (w 0x50c297401f8cc6 0x7040fb801f03e2 0x150c08c8263000e 0x87433180c30ce2) (w 0xc1a00fc04109f6 0xb4c00f83890bca 0xd842a181270cc6 0x3a413784d70432))) (q (q (w 0x10413180090cca 0xa62004c0070646 0x91420b80d900da 0x8ac17684ff013e) (w 0x2142aa86cf0e16 0x206c2f985f50bee 0x49c16984d7076a 0x164334401f8072)) (q (w 0x1b433680b30566 0x91420b8299059a 0x47417684ff010a 0x17d42fb86cf0e16) (w 0xb4c17484d70382 0x59442540218072 0x742011c417031e 0x70401180430dbe))))))) (q (q (q (q (q (q (w 0x105c0c782990d2a 0x8e0e081af0072 0x744012c14f07c1 0x44433686690792) (w 0x9141558299020e 0x2241768085011e 0x18cc367857f023a 0xeec15b802309fe)) (q (w 0xe400f838b0042 0x70402081f7035e 0x1c19184fb043a 0x19c416984d70012) (w 0x212a00fc1270186 0x164334866d004a 0x11643df40218382 0x53c106844b037e))) (q (q (w 0x13cc0e081d10a66 0x8424482750ce2 0xe2402c83cd0cd2 0xeec042808f0556) (w 0x22417686bf076a 0x1b3c2bf85fb023a 0x18f4319863b0b72 0xc8c0e081f709fe)) (q (w 0x49c16984d7000e 0x19c4279801f015a 0x10427d821d0186 0x341ea827a8043) (w 0x19a433681710e0e 0x2b4010841b083e 0x1c0208257003e 0x19c427982e90cca)))) (q (q (q (w 0x7e27d821d0186 0x10ac33481730cd9 0x86330842902ba 0x8e04880d50189) (w 0xbb2012c1710086 0xbc2015c2d30496 0x940568059010a 0x18cc367802b0cd2)) (q (w 0x864330802109fe 0x70402081f7003e 0x135c00480070646 0x19c4279866505a6) (w 0x7e27d821d0186 0x79c0f1823704f9 0x15042a1866d0ce2 0x30c33884f3003e))) (q (q (w 0x7e00384fb043a 0x7840e080150391 0x854014402f89e6 0x135c214802f0ce2) (w 0x150c1b086610cca 0x198c020800703c2 0xa627d821d003e 0x10c33880db01e9)) (q (w 0x19a402c82df0382 0xd840f086610052 0x199400f86630132 0x8740e0804103ee) (w 0x66a00fc00709f6 0x1641908633010a 0x135405682bb09fe 0xc8c0e081f7004a))))) (q (q (q (q (w 0x89c2a180b909f2 0x30c33880210cc2 0x8740fe83030096 0x10400f835709f6) (w 0x8a014c009000e 0x21404b87510aba 0x53c42540238646 0x8fa017c5430216)) (q (w 0x176c2dc86d7015e 0x12ac44787470bbe 0x92c011802f0952 0x19c401080290cd2) (w 0x49c330820d0186 0xd5c384804b0a86 0x2400f8303044e 0x70402081fd03ee))) (q (q (w 0x1c19184fb043a 0x1f3c10a81008013 0x24c33880e50722 0x16402186650162) (w 0x19a404c81e1069a 0x133426584fd0cc6 0x2424e849f094a 0x8740e0804103ee)) (q (w 0x452003c00709f6 0x56c04f80b1004e 0x8f410681ed03de 0x18f431c85b90ade) (w 0x13cc0108507024e 0x150c33283ed0ce2 0x7841a6866104de 0xc8c003809906c2)))) (q (q (q (w 0x6f405f40098382 0x16fc2a5806104a6 0x6143e4808f0556 0x8f408e80890776) (w 0x1ccc2dc86cf0bf6 0x18f4319863b0dc2 0x156c09382750c62 0xc8c27d82570a86)) (q (w 0xb4c26b8303099a 0x8e042811c803f 0x19a401280ad00b2 0x141431986cf0056) (w 0x864330826f0042 0x1c18184d7003e 0x198c26681c10646 0x7e33884f30012))) (q (q (w 0xe2438585d90299 0x8f403d866d0b66 0x49c330820d0b82 0x89c1ab87090a86) (w 0xc8c003801f0cca 0x19c400486630382 0x2600486630006 0x15fc36780df055d)) (q (w 0xcc4248401f866e 0x74336842708ba 0x22d2012c01f0cde 0x143ad865306d6) (w 0x1da013c6630006 0xa627d86690836 0x17ec36385750769 0x141c31e863b0b72)))))) (q (q (q (q (q (w 0x13cc2a183390052 0x49c00382810cbe 0xcc421287688053 0x43c33880290cda) (w 0x198c334801f000e 0x9c0128660803f 0x198c334801f0cde 0x14c42b7831e803f)) (q (w 0x105c458820d0bf2 0x151409382bd03aa 0x194c0ed85950a1a 0x1419886710eb6) (w 0xba401380030cc2 0x96337801d0cda 0xaa2010c26f0041 0x19c40f38237008a))) (q (q (w 0x1982013c2e90006 0x141431986cf0056 0xba400186710042 0xca426b80070606) (w 0x8a40064029899a 0x5c429981ed0122 0x7040ff84f30086 0x215411d865f041a)) (q (w 0x9c33683310a82 0x18f42dc80290cd2 0x1c26680210a0a 0x135c18180050ca6) (w 0xc33880250652 0x7fc05a402985d2 0x17c05e81170cbe 0x19c400384cd0e5a)))) (q (q (q (w 0x1432982e90006 0x1e2015c32909ae 0x2d4096812f0ff2 0x135c0e081ff09e6) (w 0xc608380c6805f 0x197c0db86f9078e 0x40c2828631005e 0xac33680270cd2)) (q (w 0x1c266802904ea 0xca426b80050ca6 0xc33882d3004a 0x9d4018402985d2) (w 0x9440a985508063 0x1b1401f8001011e 0x58401682470e3e 0x77c0ee80a70062))) (q (q (w 0x1b3c32f820f00a2 0x18cc31c802f0dc6 0x19a408185050c62 0x1334015866d004e) (w 0x135c0028653000e 0x19c416980250652 0x146c25982e90006 0xf8a000c0290a3a)) (q (w 0xabc007801901de 0x18cc2bf86cf0496 0x133419484d70a0a 0x10c0428412801f) (w 0x9c33680bd0cbe 0x18cc367800f0cd2 0x433080210a0a 0x133401484af0a3a))))) (q (q (q (q (w 0xba40018671000e 0x135c18180050ca6 0xa72000c0250652 0x6641e6865f0372) (w 0x6c021856d00c2 0x6a40d283310556 0x1ccc08e80890726 0x1c4404d86bf0776)) (q (w 0xc0c0018671024e 0x150c169832909ae 0xba400f863d0b72 0x1b3c011863b0bf6) (w 0x1334003855b0c66 0x9400286530002 0x2a406581b08003 0x244363800d04b6))) (q (q (w 0x2e444f820d012e 0x7040ff80090176 0xa2a006c665000e 0x19b404f85cd0022) (w 0x21540ef822703f2 0x13640db820f021a 0x1b8c2dc800d0cbe 0x13c400386310c7a)) (q (w 0x4ec34a400d8cca 0x7fc00481b5113e 0x17426a865f0382 0x1c266800d0a06) (w 0x194c17480030ce2 0xa32004c665000a 0x150c040866d08ea 0x107c09b400f8a82)))) (q (q (q (w 0x39c15487f30cda 0x68411b81e70cbe 0x198429782730152 0xc8c19c833d03f2) (w 0x1334007800d0012 0x13c40028653004a 0xc33880010cca 0xe07f800185d2)) (q (w 0x1c00687310015 0xc041be80a50a86 0x194c04c87750cd2 0xcbc33282dd068e) (w 0xc1a186610646 0x322002c0010cc6 0x19c42d6809d042a 0x1dd433484cb000a))) (q (q (w 0x199404c82dd06fa 0xd0c19786530cc2 0xc2a18127068e 0x1c00086630646) (w 0x13e42e486d28007 0xdf4111865f0382 0x141c265866900b6 0x1c3c385808d0a4a)) (q (w 0xb742d785b30dc6 0x85428c86650d8e 0x433184d307da 0x162a18003000e) (w 0x2616e83490ee9 0xcc407b84750da9 0x198c005c74d0a0e 0xc003800d8002))))))))) (q (q (q (q (w 0x1433881270a86 0x574037866c801f 0x1984007842b082e 0x13c407c80950012) (w 0x4331866505ba 0x2a004c0050ce2 0x2e0938543000e 0x2c20b807f0041)) (q (w 0x433180090606 0x2600286710006 0x3b433680750cbd 0x1c20b841b084a) (w 0x1c00686690996 0x1b22005c1270a86 0xcc431e817b0b72 0x54214874d0a0e))) (q (q (w 0x24334800b0cc2 0x19c42a18003000e 0x4331841d000a 0x7dc10280128007) (w 0xc00b86710cde 0x16e42fd822e800b 0x1e33886290c4e 0x19a41be808b0da5)) (q (w 0x2540e88007039a 0xd7c01d81c10cc2 0x18c00980fd0646 0x1403982b90e42) (w 0x5c19886710eb6 0xc337801d0cda 0x10cc6 0x0)))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h84 h90 h118 h122 h125 h126 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u110 := (R (R u126 (R (R (R Z3205 u118 118) u122 122) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R Z3206 u118 118) u122 122) u125 125) 126) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3899 u20 20) u84 84)
  have u67 := (R (R Z3900 u20 20) u84 84)
  have u33 := (R (R Z3985 u20 20) u84 84)
  have u97 := (R (R Z3986 u20 20) u84 84)
  have u39 := (R (R Z3988 u20 20) u84 84)
  have u103 := (R (R Z3989 u20 20) u84 84)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u46 := (R u110 Z2329 110)
  have u14 := (R (R (R Z3960 u20 20) u78 78) u84 84)
  have u22 := (R (R (R Z3980 u20 20) u84 84) u86 86)
  have u29 := (R (R (R Z3983 u20 20) u84 84) u93 93)
  have u32 := (R (R (R Z3984 u20 20) u84 84) u96 96)
  have good : Claims4 f s1832430 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u90 Z1424 90),Z2626,Z3775⟩,⟨(R u65 Z428 65),Z1842,Z2847,Z4106⟩,⟨(R u7 Z722 7),(R Z2167 u122 122),Z3074,(R u7 Z722 7)⟩,⟨(R u22 Z1095 22),(R u126 (R u110 Z2367 110) 126),Z3432,(R u22 Z1095 22)⟩⟩,⟨⟨(R u65 Z65 65),(R u29 Z1565 29),Z2653,Z3828⟩,⟨Z496,(R u37 Z1885 37),(R u57 Z2916 57),Z4148⟩,⟨(R u14 Z771 14),Z2222,Z3231,(R u14 Z771 14)⟩,⟨(R u71 Z1175 71),Z2411,Z3577,(R u71 Z1175 71)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R u32 Z1631 32),(R Z2695 u84 84),Z3868⟩,⟨Z546,Z2031,(R u121 Z2938 121),Z546⟩,⟨(R u65 Z843 65),Z2239,(R u32 Z3282 32),(R u65 Z843 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u110 Z2465 110),Z3645,(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1763 u97 97),Z2806,(R (R Z3987 u20 20) u84 84)⟩,⟨Z597,(R u121 Z2102 121),(R u57 Z3013 57),Z597⟩,⟨Z935,Z2264,Z3339,Z935⟩,⟨Z1365,Z2563,Z3716,Z1365⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R u29 Z1470 29) u30 30),Z2639,Z3782⟩,⟨(R u14 Z447 14),Z1850,Z2859,Z4113⟩,⟨(R u71 Z733 71),Z2193,Z3078,(R u71 Z733 71)⟩,⟨(R u7 Z1146 7),Z2382,Z3452,(R u7 Z1146 7)⟩⟩,⟨⟨Z152,Z1571,Z2661,Z3832⟩,⟨Z512,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2920 57),Z4154⟩,⟨(R u32 Z777 32),Z2226,Z3235,(R u32 Z777 32)⟩,⟨(R u32 (R u22 Z1196 22) 32),Z2420,Z3591,(R u32 (R u22 Z1196 22) 32)⟩⟩,⟨⟨(R u7 Z305 7),Z1724,Z2700,Z3882⟩,⟨Z569,Z2054,(R (R (R u121 Z2945 121) u122 122) u125 125),Z569⟩,⟨(R u65 Z853 65),Z2251,Z3319,(R u65 Z853 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R u57 Z2493 57),Z3661,(R u94 (R u90 Z1315 90) 94)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2815,(R (R Z3993 u20 20) u84 84)⟩,⟨(R u29 (R u14 Z602 14) 29),Z2117,(R u121 Z3027 121),(R u29 (R u14 Z602 14) 29)⟩,⟨Z958,Z2268,Z3353,Z958⟩,⟨Z1384,(R (R Z2588 u118 118) u122 122),Z3722,Z1384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 (R u29 Z1555 29) 32),Z2644,Z3787⟩,⟨(R u90 Z469 90),Z1859,Z2885,Z4136⟩,⟨(R u71 Z748 71),Z2201,(R Z3102 u122 122),(R u71 Z748 71)⟩,⟨(R u71 Z1158 71),Z2388,Z3500,(R u71 Z1158 71)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z1600 u93 93) u96 96),Z2676,Z3858⟩,⟨Z522,(R u110 (R u101 Z1933 101) 110),(R u57 Z2924 57),Z4159⟩,⟨(R (R Z807 u78 78) u96 96),Z2230,(R (R Z3259 u125 125) u128 128),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z2435,Z3615,(R (R (R Z1230 u84 84) u86 86) u96 96)⟩⟩,⟨⟨(R u71 Z330 71),Z1732,(R u37 Z2716 37),Z3886⟩,⟨Z574,Z2064,Z2999,Z574⟩,⟨(R u22 Z871 22),Z2255,Z3327,(R u22 Z871 22)⟩,⟨(R (R u90 Z1338 90) u122 122),(R u121 Z2516 121),Z3689,(R (R u90 Z1338 90) u122 122)⟩⟩,⟨⟨Z386,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2830 u39 39),(R (R Z3998 u20 20) u84 84)⟩,⟨(R (R u14 Z674 14) u46 46),(R Z2140 u46 46),(R u121 Z3037 121),(R (R u14 Z674 14) u46 46)⟩,⟨(R u29 (R u22 Z1025 22) 29),Z2275,Z3386,(R u29 (R u22 Z1025 22) 29)⟩,⟨Z1391,(R (R Z2593 u118 118) u122 122),Z3757,Z1391⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u32 Z1559 32),Z2648,Z3820⟩,⟨(R u90 Z482 90),Z1867,(R Z2910 u128 128),Z4142⟩,⟨(R u14 Z759 14),Z2218,(R u57 (R u29 Z3118 29) 57),(R u14 Z759 14)⟩,⟨(R u71 Z1169 71),Z2401,Z3540,(R u71 Z1169 71)⟩⟩,⟨⟨Z185,(R u32 (R Z1627 u30 30) 32),Z2684,Z3862⟩,⟨Z529,Z2022,(R u57 Z2928 57),Z4166⟩,⟨(R u1 Z821 1),Z2235,(R u32 Z3271 32),(R u1 Z821 1)⟩,⟨(R u57 Z1250 57),Z2460,Z3619,(R u57 Z1250 57)⟩⟩,⟨⟨(R u7 Z339 7),Z1752,(R u22 Z2760 22),Z3955⟩,⟨Z593,(R u57 Z2076 57),(R u57 Z3003 57),Z593⟩,⟨(R (R Z913 u84 84) u86 86),Z2259,Z3334,(R (R Z913 u84 84) u86 86)⟩,⟨Z1355,(R u121 Z2529 121),Z3710,Z1355⟩⟩,⟨⟨(R u1 Z396 1),Z1822,Z2837,Z4045⟩,⟨Z705,(R u110 Z2144 110),(R u121 Z3041 121),Z705⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),(R u110 Z2356 110),Z3424,(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,⟨(R u32 Z1400 32),Z2615,Z3761,(R u32 Z1400 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1430,Z2627,Z3776⟩,⟨Z436,Z1845,(R Z2855 u103 103),Z4107⟩,⟨(R u7 Z723 7),Z2170,Z3075,(R u7 Z723 7)⟩,⟨(R u7 Z1132 7),(R u126 (R u110 Z2369 110) 126),Z3433,(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z70 65),(R u29 Z1566 29),Z2655,Z3829⟩,⟨Z499,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2917 57),Z4149⟩,⟨(R u32 (R u14 Z772 14) 32),Z2223,Z3232,(R u32 (R u14 Z772 14) 32)⟩,⟨Z1182,Z2414,Z3578,Z1182⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R u32 (R Z1632 u30 30) 32),(R Z2696 u84 84),Z3875⟩,⟨Z549,(R Z2034 u39 39),(R u121 Z2942 121),Z549⟩,⟨(R u65 Z845 65),Z2240,(R u32 Z3283 32),(R u65 Z845 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z2486 u128 128),Z3651,(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨Z360,Z1765,Z2808,(R (R Z3990 u20 20) u84 84)⟩,⟨Z598,(R u121 Z2106 121),(R u57 Z3014 57),Z598⟩,⟨(R (R Z938 u3 3) u20 20),Z2265,Z3341,(R (R Z938 u3 3) u20 20)⟩,⟨Z1372,Z2565,Z3718,Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u29 Z1471 29) u30 30),Z2641,Z3783⟩,⟨(R u14 Z451 14),Z1851,Z2862,Z4132⟩,⟨(R u71 Z739 71),Z2194,(R (R Z3099 u122 122) u128 128),(R u71 Z739 71)⟩,⟨(R u7 Z1148 7),Z2383,Z3454,(R u7 Z1148 7)⟩⟩,⟨⟨Z154,Z1572,Z2664,Z3833⟩,⟨(R Z514 u3 3),(R u37 Z1906 37),(R u57 Z2921 57),Z4155⟩,⟨(R u32 Z778 32),Z2227,Z3236,(R u32 Z778 32)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z2427,Z3596,(R u32 (R u22 Z1197 22) 32)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1726,(R u37 Z2703 37),Z3883⟩,⟨Z571,Z2055,(R u57 Z2948 57),Z571⟩,⟨(R u65 Z854 65),Z2252,Z3321,(R u65 Z854 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R u57 Z2497 57),Z3663,(R u94 (R u90 Z1319 90) 94)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2817,(R (R Z3994 u20 20) u84 84)⟩,⟨(R u29 (R u14 Z605 14) 29),Z2126,(R u121 Z3028 121),(R u29 (R u14 Z605 14) 29)⟩,⟨Z961,Z2269,Z3382,Z961⟩,⟨Z1388,(R (R Z2589 u118 118) u122 122),Z3724,Z1388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 (R u29 Z1556 29) 32),Z2645,Z3789⟩,⟨Z470,Z1864,(R (R Z2906 u118 118) u128 128),Z4137⟩,⟨(R u71 Z749 71),Z2203,(R (R Z3104 u122 122) u128 128),(R u71 Z749 71)⟩,⟨(R u71 Z1163 71),Z2389,Z3501,(R u71 Z1163 71)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z1603 u93 93) u96 96),Z2678,Z3859⟩,⟨Z523,(R u110 (R u101 Z1936 101) 110),(R u57 Z2925 57),Z4161⟩,⟨(R (R Z808 u78 78) u96 96),Z2231,(R (R Z3260 u125 125) u128 128),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z2457 u46 46),Z3616,(R (R (R Z1234 u84 84) u86 86) u96 96)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1735 u33 33),(R u101 Z2738 101),(R (R Z3940 u20 20) u84 84)⟩,⟨Z575,(R u57 Z2067 57),(R u57 Z3000 57),Z575⟩,⟨(R u22 Z883 22),Z2256,Z3328,(R u22 Z883 22)⟩,⟨Z1341,(R u121 Z2519 121),Z3690,Z1341⟩⟩,⟨⟨Z387,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2833,Z4038⟩,⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z2141,(R u121 Z3038 121),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u29 Z1034 29),(R u37 Z2291 37),Z3388,(R u29 Z1034 29)⟩,⟨Z1392,Z2594,Z3758,Z1392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1560 32),Z2649,Z3823⟩,⟨(R u90 Z486 90),Z1868,(R (R Z2911 u118 118) u128 128),Z4143⟩,⟨(R u32 (R u14 Z761 14) 32),Z2219,(R u57 (R u29 Z3123 29) 57),(R u32 (R u14 Z761 14) 32)⟩,⟨(R u71 Z1171 71),(R Z2404 u39 39),Z3572,(R u71 Z1171 71)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),(R u32 (R Z1628 u30 30) 32),Z2685,Z3863⟩,⟨Z538,Z2025,(R u57 Z2929 57),Z538⟩,⟨(R u1 Z823 1),Z2236,(R u32 Z3273 32),(R u1 Z823 1)⟩,⟨(R u57 Z1251 57),(R Z2461 u46 46),Z3620,(R u57 Z1251 57)⟩⟩,⟨⟨(R u7 Z340 7),Z1753,Z2765,Z3956⟩,⟨Z594,(R u57 Z2080 57),(R u57 Z3010 57),Z594⟩,⟨Z917,Z2261,Z3335,Z917⟩,⟨Z1358,(R Z2537 u97 97),Z3712,Z1358⟩⟩,⟨⟨(R u1 Z398 1),Z1824,Z2839,Z4046⟩,⟨(R u7 Z716 7),Z2147,Z3052,(R u7 Z716 7)⟩,⟨(R u22 Z1083 22),(R u126 (R u110 Z2358 110) 126),Z3425,(R u22 Z1083 22)⟩,⟨(R u32 Z1401 32),Z2616,Z3762,(R u32 Z1401 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u90 Z1436 90),Z2630,Z3778⟩,⟨Z440,Z1848,(R Z2856 u103 103),Z4110⟩,⟨(R u7 Z725 7),Z2179,Z3076,(R u7 Z725 7)⟩,⟨(R u7 Z1137 7),(R u126 (R u110 Z2372 110) 126),Z3434,(R u7 Z1137 7)⟩⟩,⟨⟨(R u65 Z71 65),(R u29 Z1568 29),Z2658,Z3830⟩,⟨Z503,(R u101 Z1892 101),(R u57 Z2918 57),Z4150⟩,⟨(R u14 Z773 14),Z2224,Z3233,(R u14 Z773 14)⟩,⟨(R u32 (R u22 Z1184 22) 32),Z2415,Z3579,(R u32 (R u22 Z1184 22) 32)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z1712,(R Z2697 u84 84),Z3880⟩,⟨Z550,(R Z2035 u39 39),(R u121 Z2943 121),Z550⟩,⟨(R u65 Z847 65),Z2241,(R u32 Z3284 32),(R u65 Z847 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2488,Z3654,(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨(R u71 Z365 71),Z1773,Z2811,(R (R Z3991 u20 20) u84 84)⟩,⟨Z599,(R u121 Z2109 121),(R u57 Z3015 57),Z599⟩,⟨(R (R Z940 u3 3) u20 20),Z2266,Z3351,(R (R Z940 u3 3) u20 20)⟩,⟨Z1373,Z2567,Z3719,Z1373⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1553,Z2642,Z3784⟩,⟨(R u14 Z453 14),Z1852,Z2881,Z4133⟩,⟨(R u71 Z740 71),Z2195,(R (R Z3100 u122 122) u128 128),(R u71 Z740 71)⟩,⟨(R u7 Z1149 7),Z2385,Z3458,(R u7 Z1149 7)⟩⟩,⟨⟨Z156,Z1597,Z2674,Z3835⟩,⟨(R Z515 u3 3),(R u37 Z1912 37),(R u57 Z2922 57),Z4157⟩,⟨Z791,Z2228,Z3257,Z791⟩,⟨(R u32 Z1202 32),(R Z2430 u103 103),Z3613,(R u32 Z1202 32)⟩⟩,⟨⟨(R u71 Z320 71),Z1728,(R u37 Z2712 37),Z3884⟩,⟨Z572,Z2056,(R u57 Z2949 57),Z572⟩,⟨Z859,Z2253,Z3322,Z859⟩,⟨(R u94 (R u90 Z1325 90) 94),(R u57 Z2499 57),Z3665,(R u94 (R u90 Z1325 90) 94)⟩⟩,⟨⟨(R u71 Z369 71),Z1799,Z2821,(R (R Z3995 u20 20) u84 84)⟩,⟨(R u29 (R u14 Z609 14) 29),(R Z2138 u46 46),(R u121 Z3029 121),(R u29 (R u14 Z609 14) 29)⟩,⟨(R (R Z964 u67 67) u84 84),Z2270,Z3384,(R (R Z964 u67 67) u84 84)⟩,⟨Z1389,(R Z2591 u122 122),Z3755,Z1389⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 (R u29 Z1557 29) 32),Z2646,Z3791⟩,⟨(R u90 Z476 90),Z1865,(R (R Z2907 u118 118) u128 128),Z4139⟩,⟨(R u71 Z751 71),Z2207,(R u57 Z3116 57),(R u71 Z751 71)⟩,⟨(R u71 Z1165 71),Z2392,Z3503,(R u71 Z1165 71)⟩⟩,⟨⟨Z178,(R u32 Z1611 32),Z2679,Z3860⟩,⟨Z525,(R u110 (R u101 Z1940 101) 110),(R u57 Z2926 57),Z4162⟩,⟨(R (R Z810 u78 78) u96 96),Z2232,(R (R Z3261 u125 125) u128 128),(R (R Z810 u78 78) u96 96)⟩,⟨Z1235,(R Z2458 u46 46),Z3617,Z1235⟩⟩,⟨⟨Z334,Z1749,(R u101 Z2742 101),Z3943⟩,⟨Z576,(R u57 Z2070 57),(R u57 Z3001 57),Z576⟩,⟨(R u90 Z899 90),Z2257,Z3331,(R u90 Z899 90)⟩,⟨Z1343,(R u121 Z2523 121),Z3707,Z1343⟩⟩,⟨⟨(R u1 Z392 1),Z1818,Z2834,Z4042⟩,⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z2142 u46 46),(R u121 Z3039 121),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u93 93),(R u110 (R u101 Z2304 101) 110),Z3390,(R (R (R Z1070 u69 69) u86 86) u93 93)⟩,⟨Z1393,Z2601,Z3759,Z1393⟩⟩⟩,⟨⟨⟨Z61,(R u32 Z1562 32),Z2650,Z3824⟩,⟨(R Z488 u78 78),Z1869,(R u57 Z2914 57),Z4144⟩,⟨(R u32 Z768 32),Z2220,(R u57 (R u29 Z3124 29) 57),(R u32 Z768 32)⟩,⟨(R u71 Z1172 71),(R Z2408 u39 39),Z3574,(R u71 Z1172 71)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u32 (R Z1629 u30 30) 32),Z2687,Z3864⟩,⟨(R Z540 u67 67),Z2028,(R u121 Z2936 121),(R Z540 u67 67)⟩,⟨(R u1 Z825 1),Z2237,(R u32 Z3274 32),(R u1 Z825 1)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R u110 Z2462 110),Z3632,(R u57 (R u29 Z1253 29) 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1760 u97 97),(R u22 Z2766 22),Z3959⟩,⟨Z595,(R u121 Z2093 121),(R u57 Z3011 57),Z595⟩,⟨Z930,Z2262,Z3337,Z930⟩,⟨Z1363,Z2541,Z3713,Z1363⟩⟩,⟨⟨(R u1 Z405 1),Z1831,Z2841,Z4047⟩,⟨(R u7 Z719 7),(R u110 Z2154 110),Z3065,(R u7 Z719 7)⟩,⟨(R u22 Z1088 22),(R u126 (R u110 Z2361 110) 126),Z3427,(R u22 Z1088 22)⟩,⟨(R u32 Z1413 32),Z2618,Z3763,(R u32 Z1413 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u29 Z1469 29) u30 30),Z2636,Z3780⟩,⟨(R u14 Z441 14),Z1849,(R Z2858 u103 103),Z4111⟩,⟨Z728,Z2191,Z3077,Z728⟩,⟨(R u7 Z1139 7),(R u110 (R Z2377 u78 78) 110),Z3439,(R u7 Z1139 7)⟩⟩,⟨⟨Z141,(R u29 Z1569 29),Z2659,Z3831⟩,⟨Z509,(R u101 Z1901 101),(R u57 Z2919 57),Z4153⟩,⟨(R u32 (R u14 Z774 14) 32),Z2225,Z3234,(R u32 (R u14 Z774 14) 32)⟩,⟨(R u32 Z1191 32),Z2418,Z3589,(R u32 Z1191 32)⟩⟩,⟨⟨(R u7 Z304 7),Z1723,(R Z2699 u84 84),Z3881⟩,⟨Z567,Z2051,(R u121 Z2944 121),Z567⟩,⟨(R u65 Z849 65),Z2242,Z3318,(R u65 Z849 65)⟩,⟨(R u121 Z1276 121),(R u57 Z2490 57),Z3658,(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2813,(R (R Z3992 u20 20) u84 84)⟩,⟨(R u14 Z600 14),(R Z2112 u97 97),(R u121 Z3026 121),(R u14 Z600 14)⟩,⟨Z954,Z2267,Z3352,Z954⟩,⟨Z1378,Z2571,Z3721,Z1378⟩⟩⟩,⟨⟨⟨Z35,(R u32 (R u29 Z1554 29) 32),Z2643,Z3786⟩,⟨(R u14 Z458 14),Z1854,Z2884,Z4135⟩,⟨(R u71 Z745 71),Z2198,(R (R Z3101 u122 122) u128 128),(R u71 Z745 71)⟩,⟨Z1151,Z2386,Z3465,Z1151⟩⟩,⟨⟨Z159,Z1598,Z2675,Z3854⟩,⟨(R Z519 u3 3),(R u101 Z1932 101),(R u57 Z2923 57),Z4158⟩,⟨Z802,Z2229,(R (R Z3258 u125 125) u128 128),Z802⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z2432 u103 103),Z3614,(R (R (R Z1229 u84 84) u86 86) u96 96)⟩⟩,⟨⟨(R u71 Z321 71),Z1729,(R u37 Z2714 37),Z3885⟩,⟨Z573,Z2057,(R u57 Z2954 57),Z573⟩,⟨Z864,Z2254,Z3326,Z864⟩,⟨(R u94 (R u90 Z1331 90) 94),(R u57 Z2503 57),Z3670,(R u94 (R u90 Z1331 90) 94)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2824,(R (R Z3996 u20 20) u84 84)⟩,⟨(R (R u14 Z673 14) u30 30),(R Z2139 u46 46),(R u121 Z3036 121),(R (R u14 Z673 14) u30 30)⟩,⟨(R (R Z966 u67 67) u84 84),Z2271,Z3385,(R (R Z966 u67 67) u84 84)⟩,⟨Z1390,(R (R Z2592 u118 118) u122 122),Z3756,Z1390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1558 32),Z2647,Z3792⟩,⟨(R u90 Z480 90),Z1866,(R (R Z2909 u118 118) u128 128),Z4140⟩,⟨Z758,Z2217,(R u57 Z3117 57),Z758⟩,⟨(R u71 Z1167 71),Z2394,Z3505,(R u71 Z1167 71)⟩⟩,⟨⟨Z182,(R u32 Z1616 32),Z2681,Z3861⟩,⟨Z526,Z2011,(R u57 Z2927 57),Z4164⟩,⟨Z811,Z2234,Z3270,Z811⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z2459 u46 46),Z3618,(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨(R u7 Z335 7),Z1750,(R (R Z2748 u118 118) u125 125),Z3951⟩,⟨Z577,(R u57 Z2074 57),(R u57 Z3002 57),Z577⟩,⟨(R u90 Z910 90),Z2258,Z3333,(R u90 Z910 90)⟩,⟨Z1349,(R u121 Z2525 121),Z3708,Z1349⟩⟩,⟨⟨(R u1 Z395 1),Z1819,Z2836,Z4043⟩,⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R Z2143 u46 46),(R u121 Z3040 121),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R (R Z1072 u69 69) u86 86),(R u101 Z2313 101),Z3397,(R (R Z1072 u69 69) u86 86)⟩,⟨Z1394,Z2607,Z3760,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1563 32),Z2652,Z3827⟩,⟨Z493,Z1870,(R u57 Z2915 57),Z4146⟩,⟨(R u32 (R u14 Z770 14) 32),Z2221,Z3211,(R u32 (R u14 Z770 14) 32)⟩,⟨(R u71 Z1174 71),Z2409,Z3575,(R u71 Z1174 71)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u32 (R Z1630 u30 30) 32),Z2690,Z3866⟩,⟨(R Z541 u67 67),Z2029,(R u121 Z2937 121),(R Z541 u67 67)⟩,⟨(R u65 Z840 65),Z2238,Z3281,(R u65 Z840 65)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R u110 Z2463 110),Z3635,(R u57 (R u29 Z1254 29) 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1761 u97 97),(R u22 Z2772 22),(R (R Z3982 u20 20) u84 84)⟩,⟨Z596,(R u121 Z2100 121),(R u57 Z3012 57),Z596⟩,⟨Z932,Z2263,Z3338,Z932⟩,⟨Z1364,Z2562,Z3715,Z1364⟩⟩,⟨⟨(R u65 Z415 65),Z1839,Z2843,Z4049⟩,⟨(R u7 Z720 7),(R u110 Z2161 110),Z3073,(R u7 Z720 7)⟩,⟨(R u22 Z1089 22),(R u110 Z2366 110),Z3428,(R u22 Z1089 22)⟩,⟨(R u90 Z1423 90),Z2619,Z3764,(R u90 Z1423 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
