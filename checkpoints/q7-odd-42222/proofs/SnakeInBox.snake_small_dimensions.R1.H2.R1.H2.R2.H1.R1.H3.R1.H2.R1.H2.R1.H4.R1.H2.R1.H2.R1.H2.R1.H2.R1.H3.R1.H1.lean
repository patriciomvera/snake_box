import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2457262 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 531476438915366982) (lf 125356540198966) (lf 9518817198302440767492)) (node (lf 118209782145171) (lf 9076870067985174806694) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282405043) (lf 2023603) (lf 12282405043) (lf 12282405043)) (node (lf 1728707) (lf 9335178535360133824700) (lf 1728707) (lf 1728707))) (node (node (lf 188423) (lf 14967087323) (lf 14228676692) (lf 188423)) (node (lf 10805829787) (lf 131957033582792) (lf 10805829787) (lf 10805829787)) (node (lf 101716973740197) (lf 16443547861) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912455614661) (lf 3342663) (lf 114912455614661) (lf 114912455614661))) (node (node (lf 1695889) (lf 1826911) (lf 139651399532616) (lf 1695889)) (node (lf 125906229436579) (lf 1957999) (lf 125906229436579) (lf 125906229436579)) (node (lf 105015642742935) (lf 16577781975) (lf 105015642742935) (lf 105015642742935)) (node (lf 1679437) (lf 16912539772) (lf 1679437) (lf 1679437))) (node (node (lf 5704458261) (lf 125909316706469) (lf 126458199326806) (lf 5704458261)) (node (lf 129205167022243) (lf 9445818464106941382832) (lf 129205167022243) (lf 129205167022243)) (node (lf 139100906021045) (lf 17114816731) (lf 139100906021045) (lf 139100906021045)) (node (lf 14698586323) (lf 13087703092) (lf 14698586323) (lf 14698586323)))) (node (node (node (lf 1204359) (lf 9076798002144061571270) (lf 139650191573046) (lf 1204359)) (node (lf 1677885448) (lf 7584161895) (lf 1677885448) (lf 1677885448)) (node (lf 12550856883) (lf 1859795) (lf 12550856883) (lf 12550856883)) (node (lf 112713432342661) (lf 141304358887615) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 1368199) (lf 16846151899) (lf 15435874371) (lf 1368199)) (node (lf 12819095703) (lf 9224444023324234498218) (lf 12819095703) (lf 12819095703)) (node (lf 103916265447589) (lf 1040503) (lf 103916265447589) (lf 103916265447589)) (node (lf 8560262142083443753096) (lf 12080701492) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 1695919) (lf 1004422578034032798) (lf 15435874383) (lf 1695919)) (node (lf 1368103) (lf 140203907735783) (lf 1368103) (lf 1368103)) (node (lf 9076626847213796245654) (lf 966772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15906480325) (lf 102264782405656) (lf 15906480325) (lf 15906480325))) (node (node (lf 99516071190661) (lf 8707908163813707907236) (lf 126459138850916) (lf 99516071190661)) (node (lf 11879702695) (lf 958515) (lf 11879702695) (lf 11879702695)) (node (lf 8523341883) (lf 68727664967788) (lf 8523341883) (lf 8523341883)) (node (lf 14698569875) (lf 117659824472116) (lf 14698569875) (lf 14698569875)))) (node (node (node (lf 1597603) (lf 9076798002144061472918) (lf 116560715481146) (lf 1597603)) (node (lf 7969822190145161576596) (lf 860261) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824083) (lf 2007157) (lf 12550824083) (lf 12550824083)) (node (lf 125908377247941) (lf 9445881521099197104318) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 110510650499205) (lf 1810525) (lf 17047249022) (lf 110510650499205)) (node (lf 11208532131) (lf 132507057873125) (lf 11208532131) (lf 11208532131)) (node (lf 9002839869819446395028) (lf 8523800679) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794253) (lf 13422878792) (lf 1794253) (lf 1794253))) (node (node (lf 14027202705) (lf 15504023779) (lf 17047347326) (lf 14027202705)) (node (lf 819750800901554310) (lf 140203773452463) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12416630936) (lf 8523849851) (lf 12416630936) (lf 12416630936)) (node (lf 1695943) (lf 117657945423896) (lf 1695943) (lf 1695943))) (node (node (lf 1237015) (lf 1892455) (lf 131956831289446) (lf 1237015)) (node (lf 16040452267) (lf 1007667) (lf 16040452267) (lf 16040452267)) (node (lf 140200551866527) (lf 141304224768237) (lf 140200551866527) (lf 140200551866527)) (node (lf 121510599237829) (lf 138550545711156) (lf 121510599237829) (lf 121510599237829)))) (node (node (node (lf 11074084997) (lf 119311441666201) (lf 131953878499386) (lf 11074084997)) (node (lf 3959644179) (lf 132506789404901) (lf 3959644179) (lf 3959644179)) (node (lf 63775231590436) (lf 958517) (lf 63775231590436) (lf 63775231590436)) (node (lf 98531217785703672605851654) (lf 17249059056) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 900799099506311300) (lf 139103053766869) (lf 125357748158536) (lf 900799099506311300)) (node (lf 8338730055520019054755) (lf 132507057823949) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 279253416822489110) (lf 7986667575) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 1794243) (lf 15301927012) (lf 1794243) (lf 1794243))) (node (node (lf 7748434236364146507923) (lf 15504007331) (lf 131955623329876) (lf 7748434236364146507923)) (node (lf 6979616776) (lf 141303419347177) (lf 6979616776) (lf 6979616776)) (node (lf 138001394393243) (lf 16980599019) (lf 138001394393243) (lf 138001394393243)) (node (lf 132505178546321) (lf 138548666662936) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 118207768879251) (lf 9076870068535266394278) (lf 139654083887216) (lf 118207768879251)) (node (lf 11879694480) (lf 2007219) (lf 11879694480) (lf 11879694480)) (node (lf 1144019321196232862) (lf 141304224522429) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9002984002601856041108) (lf 109963377180726) (lf 9002984002601856041108) (lf 9002984002601856041108))))) (node (node (node (node (lf 1106053) (lf 531476438915366934) (lf 126456051843126) (lf 1106053)) (node (lf 118209782210711) (lf 1908841) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550840499) (lf 2056419) (lf 12550840499) (lf 12550840499)) (node (lf 1859779) (lf 2089087) (lf 1859779) (lf 1859779))) (node (node (lf 581639) (lf 14832853203) (lf 14362894422) (lf 581639)) (node (lf 12819112095) (lf 16040960235) (lf 12819112095) (lf 12819112095)) (node (lf 101716973740181) (lf 16443547829) (lf 101716973740181) (lf 101716973740181)) (node (lf 8560262142083443769540) (lf 3244363) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 1302663) (lf 8523604055) (lf 14228774996) (lf 1302663)) (node (lf 125906229436549) (lf 69826572574823) (lf 125906229436549) (lf 125906229436549)) (node (lf 7010591510958326464662) (lf 16577781943) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14027432133) (lf 17046757502) (lf 14027432133) (lf 14027432133))) (node (node (lf 99516071190675) (lf 130307497435301) (lf 131955757547606) (lf 99516071190675)) (node (lf 102266259726498) (lf 974965) (lf 102266259726498) (lf 102266259726498)) (node (lf 16912982202) (lf 17114816699) (lf 16912982202) (lf 16912982202)) (node (lf 14295916691) (lf 109963242962996) (lf 14295916691) (lf 14295916691)))) (node (node (node (lf 1335431) (lf 8191327264458147414166) (lf 13087752250) (lf 1335431)) (node (lf 101715094462613) (lf 7047274569) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282388643) (lf 1859763) (lf 12282388643) (lf 12282388643)) (node (lf 125908377215173) (lf 9445881521099734106334) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 1630343) (lf 14967070875) (lf 15436636262) (lf 1630343)) (node (lf 14966579351) (lf 1941613) (lf 14966579351) (lf 14966579351)) (node (lf 101716973625493) (lf 974951) (lf 101716973625493) (lf 101716973625493)) (node (lf 12175328519692063703106) (lf 12214919222) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 927837191354318982) (lf 1144036915530023070) (lf 15436734566) (lf 927837191354318982)) (node (lf 6912663591) (lf 132507192058031) (lf 6912663591) (lf 6912663591)) (node (lf 9076653869361651826838) (lf 7919796328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906611405) (lf 13087473688) (lf 15906611405) (lf 15906611405))) (node (node (lf 117108257235077) (lf 9003056068993060733092) (lf 131956697071716) (lf 117108257235077)) (node (lf 12819243183) (lf 1007735) (lf 12819243183) (lf 12819243183)) (node (lf 8523341879) (lf 68727664967772) (lf 8523341879) (lf 8523341879)) (node (lf 522468140014780436) (lf 125356405981236) (lf 522468140014780436) (lf 522468140014780436)))) (node (node (node (lf 873787397950718084) (lf 9076798001593970114710) (lf 117660227125306) (lf 873787397950718084)) (node (lf 7969822186296669536392) (lf 7584161865) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 6863008549520194945170) (lf 1024117) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 125908377182341) (lf 9445881518900173848766) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 110511187370117) (lf 761941) (lf 13893173320) (lf 110511187370117)) (node (lf 11476967587) (lf 139104396091627) (lf 11476967587) (lf 11476967587)) (node (lf 9002857884217955877012) (lf 8523800663) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1925325) (lf 1695879) (lf 1925325) (lf 1925325))) (node (node (lf 10134659219) (lf 15772459235) (lf 117661971955796) (lf 10134659219)) (node (lf 1035923583015338118) (lf 9372026984762365821102) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1531963) (lf 8389615675) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 125354526933016) (lf 1827023) (lf 1827023))) (node (node (lf 47830433718291) (lf 61029942616103) (lf 138553901154406) (lf 47830433718291)) (node (lf 12819226791) (lf 2056437) (lf 12819226791) (lf 12819226791)) (node (lf 140200551833775) (lf 141304224768221) (lf 140200551833775) (lf 140200551833775)) (node (lf 9003002018649834406084) (lf 139650057355316) (lf 9003002018649834406084) (lf 9003002018649834406084)))) (node (node (node (lf 11074183301) (lf 119311307448473) (lf 138550948364346) (lf 11074183301)) (node (lf 6107389979) (lf 128108608659657) (lf 6107389979) (lf 6107389979)) (node (lf 63775231590420) (lf 16980549861) (lf 63775231590420) (lf 63775231590420)) (node (lf 127008023060679) (lf 3227907) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 1187975) (lf 139103053717709) (lf 126457259802696) (lf 1187975)) (node (lf 1351717) (lf 139104396091597) (lf 1351717) (lf 1351717)) (node (lf 531458844581576742) (lf 17114783975) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1925315) (lf 15435874311) (lf 1925315) (lf 1925315))) (node (node (lf 1220629) (lf 1876069) (lf 138552693194836) (lf 1220629)) (node (lf 1400875) (lf 9445818464107210014928) (lf 1400875) (lf 1400875)) (node (lf 9224227824150620029098) (lf 16980599003) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 941365585509941392) (lf 139648178307096) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 100615985504407) (lf 8781695141208057757862) (lf 139654889193596) (lf 100615985504407)) (node (lf 3691421747) (lf 2056439) (lf 3691421747) (lf 3691421747)) (node (lf 581699) (lf 9445872513900345131228) (lf 581699) (lf 581699)) (node (lf 9003002017000365523092) (lf 13893025846) (lf 9003002017000365523092) (lf 9003002017000365523092))))) (node (node (node (node (lf 1204357) (lf 531476438915268630) (lf 131953610063926) (lf 1204357)) (node (lf 6715326495144419672198) (lf 7047274597) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170915) (lf 2056403) (lf 12148170915) (lf 12148170915)) (node (lf 117111747322053) (lf 572024230805094462) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 1122439) (lf 16846135515) (lf 15301640259) (lf 1122439)) (node (lf 12819095707) (lf 15906726059) (lf 12819095707) (lf 12819095707)) (node (lf 103915996995749) (lf 16443416757) (lf 103915996995749) (lf 103915996995749)) (node (lf 8560262138234951729288) (lf 3252619) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 1433735) (lf 140202699612375) (lf 14362992726) (lf 1433735)) (node (lf 98967120789636) (lf 132507192090855) (lf 98967120789636) (lf 98967120789636)) (node (lf 9076653869361651925158) (lf 16577650871) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832771277) (lf 98966247473176) (lf 14832771277) (lf 14832771277))) (node (node (lf 117108257235091) (lf 9003074085041039229124) (lf 138552827412566) (lf 117108257235091)) (node (lf 128654538793122) (lf 1007733) (lf 128654538793122) (lf 128654538793122)) (node (lf 1564735) (lf 16846119099) (lf 1564735) (lf 1564735)) (node (lf 14698602707) (lf 13893009460) (lf 14698602707) (lf 14698602707)))) (node (node (node (lf 1335443) (lf 9076798002144061571222) (lf 109963645616186) (lf 1335443)) (node (lf 119307280507029) (lf 860263) (lf 119307280507029) (lf 119307280507029)) (node (lf 12282388627) (lf 1728691) (lf 12282388627) (lf 12282388627)) (node (lf 117111478853765) (lf 9445881521099734106302) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 1677795333) (lf 14698569883) (lf 16107724912) (lf 1677795333)) (node (lf 14966841503) (lf 8389533805) (lf 14966841503) (lf 14966841503)) (node (lf 9002857885867424759972) (lf 974935) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1695949) (lf 12483354682) (lf 1695949) (lf 1695949))) (node (node (lf 10805715081) (lf 770140) (lf 16107823216) (lf 10805715081)) (node (lf 127005875298467) (lf 140203907735727) (lf 127005875298467) (lf 127005875298467)) (node (lf 9076653868811560468630) (lf 966760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 647239) (lf 109961363914776) (lf 647239) (lf 647239))) (node (node (lf 117110136316053) (lf 9003074083391570215076) (lf 138553766936676) (lf 117110136316053)) (node (lf 11745452199) (lf 974931) (lf 11745452199) (lf 11745452199)) (node (lf 140200551866551) (lf 68727664902236) (lf 140200551866551) (lf 140200551866551)) (node (lf 119311307530389) (lf 126455917625396) (lf 119311307530389) (lf 119311307530389)))) (node (node (node (lf 1089541) (lf 119311441764553) (lf 125356808634426) (lf 1089541)) (node (lf 7969822190145161576584) (lf 925801) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1482805) (lf 958565) (lf 1482805) (lf 1482805)) (node (lf 7822338331541218279556) (lf 9408965512754617893054) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 110511187435657) (lf 1024093) (lf 116561655005256) (lf 110511187435657)) (node (lf 12013838499) (lf 139104127639781) (lf 12013838499) (lf 12013838499)) (node (lf 9002857885867424645268) (lf 8523800631) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1794255) (lf 14228185172) (lf 1794255) (lf 1794255))) (node (node (lf 10403094675) (lf 15369789603) (lf 125358553464916) (lf 10403094675)) (node (lf 7046750245) (lf 1974385) (lf 7046750245) (lf 7046750245)) (node (lf 549473243359494186) (lf 8523833403) (lf 549473243359494186) (lf 549473243359494186)) (node (lf 1958095) (lf 126454038577176) (lf 1958095) (lf 1958095))) (node (node (lf 47832447000599) (lf 131407143297191) (lf 139653412798566) (lf 47832447000599)) (node (lf 16040452263) (lf 2007267) (lf 16040452263) (lf 16040452263)) (node (lf 140200551833759) (lf 141304224653533) (lf 140200551833759) (lf 140200551833759)) (node (lf 8117540287063797563540) (lf 102266795671606) (lf 8117540287063797563540) (lf 8117540287063797563540)))) (node (node (node (lf 13221666949) (lf 119311374647496) (lf 139650460008506) (lf 13221666949)) (node (lf 120409073868947) (lf 132506789404873) (lf 120409073868947) (lf 120409073868947)) (node (lf 63775231475732) (lf 16980549845) (lf 63775231475732) (lf 63775231475732)) (node (lf 7896134315035445444742) (lf 3326211) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 1302673) (lf 121510666338508) (lf 131954818023496) (lf 1302673)) (node (lf 434213) (lf 139104127590605) (lf 434213) (lf 434213)) (node (lf 531458844581576726) (lf 17114783959) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1925339) (lf 15436144742) (lf 1925339) (lf 1925339))) (node (node (lf 1677893637) (lf 4280131071041755430948) (lf 139652204838996) (lf 1677893637)) (node (lf 3959775267) (lf 9445818464107210014896) (lf 3959775267) (lf 3959775267)) (node (lf 9224227824150620029082) (lf 16980598971) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728595) (lf 100067638165556) (lf 1728595) (lf 1728595))) (node (node (lf 118208171548823) (lf 9076843046387410583718) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 2023651) (lf 3959857203) (lf 3959857203)) (node (lf 1614019) (lf 9445872513900345131196) (lf 1614019) (lf 1614019)) (node (lf 9003002018649834291348) (lf 116560447045686) (lf 9003002018649834291348) (lf 9003002018649834291348))))) (node (node (node (node (lf 1597573) (lf 135804250415255) (lf 138550679928886) (lf 1597573)) (node (lf 1253401) (lf 7047274597) (lf 1253401) (lf 1253401)) (node (lf 12148170899) (lf 2056371) (lf 12148170899) (lf 12148170899)) (node (lf 125907840344261) (lf 572024230804963390) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 1237127) (lf 14967070931) (lf 15302418532) (lf 1237127)) (node (lf 14966579355) (lf 16040943787) (lf 14966579355) (lf 14966579355)) (node (lf 99517816152213) (lf 2023543) (lf 99517816152213) (lf 99517816152213)) (node (lf 8560262142083443769480) (lf 10201653272) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 1433759) (lf 140202699579551) (lf 15302516836) (lf 1433759)) (node (lf 125355399856260) (lf 140203907735787) (lf 125355399856260) (lf 125355399856260)) (node (lf 9076653869361651925142) (lf 7919796328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738501) (lf 100065759117336) (lf 14832738501) (lf 14832738501))) (node (node (lf 117110136283283) (lf 9003074085041039229092) (lf 139652339056726) (lf 117110136283283)) (node (lf 128655344124075) (lf 958547) (lf 128655344124075) (lf 128655344124075)) (node (lf 4228341815) (lf 2072701) (lf 4228341815) (lf 4228341815)) (node (lf 14430134419) (lf 116560312827956) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 1597587) (lf 9076770979996205891734) (lf 13893058618) (lf 1597587)) (node (lf 6789122479188201341064) (lf 7584161893) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824099) (lf 9224480056518695862450) (lf 12550824099) (lf 12550824099)) (node (lf 125907571875973) (lf 9445881521099733975230) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 4899151881) (lf 16846119067) (lf 16913031292) (lf 4899151881)) (node (lf 2886000675) (lf 8389501029) (lf 2886000675) (lf 2886000675)) (node (lf 9002857885867424759956) (lf 974903) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1679555) (lf 1597575) (lf 1679555) (lf 1679555))) (node (node (lf 14026940553) (lf 6913040483) (lf 16913129596) (lf 14026940553)) (node (lf 127005875364007) (lf 140203773485287) (lf 127005875364007) (lf 127005875364007)) (node (lf 101717107974297) (lf 950376) (lf 101717107974297) (lf 101717107974297)) (node (lf 1712335) (lf 116558433779736) (lf 1712335) (lf 1712335))) (node (node (lf 117110136283269) (lf 9003074085041038983332) (lf 139653278580836) (lf 117110136283269)) (node (lf 12819226795) (lf 974899) (lf 12819226795) (lf 12819226795)) (node (lf 140200551866543) (lf 68727262249052) (lf 140200551866543) (lf 140200551866543)) (node (lf 121510330785989) (lf 131953475846196) (lf 121510330785989) (lf 121510330785989)))) (node (node (node (lf 10000343173) (lf 119311441764505) (lf 126456320278586) (lf 10000343173)) (node (lf 1269787) (lf 860233) (lf 1269787) (lf 1269787)) (node (lf 29140413874196) (lf 958549) (lf 29140413874196) (lf 29140413874196)) (node (lf 1630279) (lf 141304359002353) (lf 1630279) (lf 1630279))) (node (node (lf 684626317392527492) (lf 8389369941) (lf 117661166649416) (lf 684626317392527492)) (node (lf 15235063971) (lf 139104396091621) (lf 15235063971) (lf 15235063971)) (node (lf 1499191) (lf 7986798647) (lf 1499191) (lf 1499191)) (node (lf 1925327) (lf 14362402902) (lf 1925327) (lf 1925327))) (node (node (lf 12013707411) (lf 15772475619) (lf 126458065109076) (lf 12013707411)) (node (lf 6979633188) (lf 141303419363565) (lf 6979633188) (lf 6979633188)) (node (lf 549473243359494170) (lf 17114833147) (lf 549473243359494170) (lf 549473243359494170)) (node (lf 114912724066449) (lf 131951596797976) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 100615582834835) (lf 9076870068535266394310) (lf 138554572243056) (lf 100615582834835)) (node (lf 16040583343) (lf 2007251) (lf 16040583343) (lf 16040583343)) (node (lf 860289795624386718) (lf 141304224653501) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9003002018649834406036) (lf 13087719478) (lf 9003002018649834406036) (lf 9003002018649834406036)))) (node (node (node (lf 13221798021) (lf 119311374549144) (lf 13423370312) (lf 13221798021)) (node (lf 119857371898002) (lf 132506789388489) (lf 119857371898002) (lf 119857371898002)) (node (lf 103916265447603) (lf 16980549813) (lf 103916265447603) (lf 103916265447603)) (node (lf 8486430125394151096454) (lf 3350935) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 1433745) (lf 138553297944780) (lf 138551887888456) (lf 1433745)) (node (lf 827429) (lf 1135037413930598604) (lf 827429) (lf 827429)) (node (lf 531458844581478422) (lf 17114783927) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 1053962173398220994) (lf 16107233392) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 3556974613) (lf 130307497681061) (lf 125358687682646) (lf 3556974613)) (node (lf 7181131819) (lf 8892402629997261095088) (lf 7181131819) (lf 7181131819)) (node (lf 9224218816401005428890) (lf 17114816747) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14430150867) (lf 102266661453876) (lf 14430150867) (lf 14430150867))) (node (node (lf 118209782161559) (lf 9076870068535266164902) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959873587) (lf 2023635) (lf 3959873587) (lf 3959873587)) (node (lf 1630403) (lf 9445872513900345000124) (lf 1630403) (lf 1630403)) (node (lf 1761367) (lf 117659958689846) (lf 1761367) (lf 1761367))))))
set_option maxRecDepth 65536 in
private def p2457262 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa16147828508e1 0xa14234828908d5 0xa260c581f2850b 0xe8a0ddc1bb0025) (w 0x40d5839b074a 0x8e411d81be8357 0x1400680c68737 0xcdc065813a8747)) (q (w 0xe960b3840c866f 0xdaa23ec0bd0231 0x74009447f846e 0x120e0ef82088903) (w 0x4040df81e1061d 0xc6421f83e3057a 0xc44219841f0626 0x6fc0c88264890b))) (q (q (w 0x414240448786e2 0xddc0968135020e 0x121a240c26b04ce 0x121e181835906b6) (w 0x4cc033806f0025 0x12141bb825504be 0xc441d8841f056a 0x97e18b84350202)) (q (w 0x121621d828d0699 0xe04094826704a2 0xc3a244c31105c6 0xe6c129826503de) (w 0x107c243825f0912 0x10d408083110866 0x97e18c83e3062e 0x122606080c30025)))) (q (q (q (w 0x122e14182e30699 0x4ac0fd425f84be 0xdcc0df819104da 0xc141ac835b06e2) (w 0x90c126412b8606 0x97c1a1848486e3 0x414009425f85c6 0x64c0094373820e)) (q (w 0x48c083810503f6 0x4cc03681508247 0x48c1bb825f0912 0xaf415a81bf03c2) (w 0xc641f183750866 0x121620f83b10622 0x19c0fd82630265 0xec40f08123090a))) (q (q (w 0xdd418c83e30622 0xaf415a81bf06ee 0x10d2091c433083e 0x48e0918485862e) (w 0x64c0f78373061d 0xdce1cd825304da 0x2e40c981e30025 0x10ec128826d061e)) (q (w 0x55406480cb01b6 0x4a420681670276 0xec420f8161023e 0xc4417482e505c6) (w 0x12240f1830e823f 0xe6c1b982530242 0xfe41d8811f0702 0x10d4095812304be))))) (q (q (q (q (w 0xc4418c83e3062e 0x110208fc41f0866 0xd0419d843706e2 0x32c14680d68243) (w 0x4cc05d81210876 0x8c41bc815100da 0xfe418c83e30622 0xc0418b843504be)) (q (w 0xa0c1a640d7823e 0x35c1c0812904ce 0x10d4095812305c6 0xc4418c83e3062e) (w 0x47c17e841f0866 0x47e18a843881af 0xd7418740d781ae 0x16404b81568243))) (q (q (w 0x4c40b08489081a 0xb941d8841f025e 0x1222091c31105d2 0xde40978135020e) (w 0x90c1c3412983ee 0xb9417184370257 0x77c10b8128826b 0xf8c18b843500da)) (q (w 0xec420f81350632 0x4a608f80d70622 0xb8c09ac2950699 0x11041cb825f887a) (w 0xe941fc41298252 0x51a1b9c1010206 0x11041fc833f00ee 0x1224206816902ce)))) (q (q (q (w 0x107c097813102c2 0xe6e1b981650762 0xc441cd806d0909 0x4a6094811f01ae) (w 0x4a6094831907c5 0x4b40ae80550911 0x10341ae8161025e 0xec420f816502d2)) (q (w 0x19c009405586e6 0xc2c12a81930262 0x48a1b9c48104de 0x98410f830f040e) (w 0x4bc1bc81fb03ee 0x1224083806703c6 0x1541d882b706e6 0x4a406b831907c6))) (q (q (w 0xc5c21a848b090e 0x107c2198311023e 0x4d421e405584be 0xb8c02a8441072e) (w 0x35e0ef820e80ab 0x15602a8313087d 0xcda08fc1bd047d 0xeb4009412382ce)) (q (w 0x78c02c41298816 0x81e0328012826b 0x87e1da84430095 0x4a11fc3170691) (w 0x18c097425f8842 0x19c09a4261820e 0xc541478346826b 0x95410381f886e7)))))) (q (q (q (q (q (w 0x4b2103c3210612 0x28c025412d820a 0x52e180814a8737 0xe96190818b04d5) (w 0x102e0cd8341041d 0xdea210c35706f5 0x51a0e4c1c9038e 0x992219c33f02ea)) (q (w 0xcbc1a3448184a2 0xd641ad81be890b 0x122618481f6890f 0x5be0b781710095) (w 0x45a0b8c32f0691 0x99a08bc11d05d2 0x62c132411d84aa 0x123614b834e8917))) (q (q (w 0xbc617782f1070d 0x123e053822b0495 0x66c205830904f9 0xda61a883688923) (w 0x3f618c80fd0231 0x124e03f819b041d 0x7e224ac329068d 0x94c132449780d6)) (q (w 0x7840f944998562 0xb1412b82768937 0x127e1948348893b 0x9440c5829b04d5) (w 0x128e0f081fa8943 0xa960e582a5037d 0x9f2251c2390945 0x9441a0819b0536)))) (q (q (q (w 0xd34171834e894b 0x129e03f8148869b 0xd3a254c18f04d5 0x1fc205434f8632) (w 0xcac19784750812 0x12b611981ea8957 0xa2e195828b0695 0x51a257c32b08e9)) (q (w 0x1fc10744b180fe 0x12d6141834c8967 0x99225bc32f0811 0x12d413344b9896a) (w 0x12f614c82668977 0x12e225fc2970699 0xd3225cc2bd030e 0x130e23784c18522))) (q (q (w 0x12e2262c2910695 0x1144243830305e6 0xd5c25f84410862 0xd2a179c3570986) (w 0xcb41a444878632 0x4f2261c4670973 0x7f203ac0750672 0x4ca0fac1f505ee)) (q (w 0x7f619281f9061a 0x5240a380f30735 0xe6e11a836a8673 0x83c10881e50495) (w 0xdf411182a4898f 0xc140c082f706fe 0xcec12c830e854b 0xcec16482768993))))) (q (q (q (q (w 0x133615380e48997 0x132a1d6c3ad0095 0xd441b544cf84a2 0x134e14f826489a3) (w 0x9a226ac295068d 0xb82134c26f05ea 0xe42137c1d5039e 0x12a170c39305f6)) (q (w 0xec20b9c17302ea 0xa3421d4175852e 0xc141c542fb852e 0x3ee07d847c860b) (w 0x7160e381c50345 0x8221c8c329095d 0x121a1c9c2230442 0xcbc1ff447d8522))) (q (q (w 0xca425b44af865a 0xd040cd8210896f 0x82c17f821089af 0x84620783ac8417) (w 0xeb61a28083028d 0x11aa26cc2550171 0x9da26dc291052a 0x123a26ec3410336)) (q (w 0x3c4266448f83a6 0x67e0bf819e81e3 0x9220cec17f0339 0x754169424983a6) (w 0x92e0e9824a85a7 0x34a068c02901a1 0x9c04240d38052 0x76e0e781da810b)))) (q (q (q (w 0xe201bc025006d 0x5f40ca4025804a 0x65618e84a28073 0x662250c3210941) (w 0xc5c14541998046 0x128e18983488517 0x1242266c32d047d 0xc4c26a44918682)) (q (w 0x134618984d089bf 0x12aa103c183040d 0xa4c1a644ab8652 0x138618c83488527) (w 0xe2415182d705a5 0xe7c1ce800085af 0x60e0c180128003 0x4a0bec17d0025))) (q (q (w 0x60400941af835e 0x5fe0bf80128303 0x4a0dcc1b90025 0x10c4009439d883e) (w 0x107e2138012873f 0x4a213c42b0025 0xf8400944238846 0xfde1fb801287c3)) (q (w 0x4a1e5c3cb0025 0x10b4009442b885e 0x3e00781be8027 0x6fa003c007037d) (w 0xebc0df40118022 0x7340bd8198837f 0x6660e8819e82f7 0xb5a0cec1d10339))))))) (q (q (q (q (q (q (w 0xac0bf40f781ee 0x67e1d981be82ff 0xe7a0dfc3b10739 0xee420f41cd8786) (w 0xe761de842685af 0x97a1cfc3b70845 0xea41f0425f876a 0xec61d583f6875f)) (q (w 0x10aa1d9c3a70795 0xefc00943b58782 0x48e07f81228027 0x97a1e5c2190955) (w 0x2740dc43e1801e 0x9ec17e827e87ef 0xbe418681fa84f7 0xd941fb815c84ff))) (q (q (w 0xe4406681cc85fb 0xc8414443f78652 0xc84129830e8513 0x108e17a8488883f) (w 0x109e19d82cf04ed 0x4a21f0c01107c1 0xeba215c011001e 0x10b6008800f000e)) (q (w 0x10aa217c00f05ad 0xb0c1c2442b800e 0xccc09542c38662 0xd540b482c28257) (w 0xa8c05882668587 0x9dc07a82d301a2 0xcc60cd8251094a 0x9dc13e80f505a5)))) (q (q (q (w 0xcce1aa812a85a7 0x12b2218c0f301a5 0x2fc12e406180c2 0x9761f2842c817f) (w 0xf961aa81690255 0x10b615e82b504b9 0xe021f0c00707c1 0x992244c359056a)) (q (w 0x134a255c1870536 0x5a41c34187830e 0x134e18b849e895b 0xfbc271c2950699) (w 0xd0414d833089cb 0x6040c1830e8663 0x8fc176806089cf 0x138c1eb44e9862e))) (q (q (w 0x13b619684e089d7 0x13be1f782b707d5 0xaec0088007085d 0x4a217c46b088e) (w 0x11340088007001e 0x13ce15b82bd09e3 0xadc1bd442f885e 0x110c1f044f58636)) (q (w 0x110e18a834687c3 0xed227bc2b70731 0x113c0088007001e 0x13ee08383b089f3) (w 0xd0c12c80cd04f1 0x118c252847089fb 0x66c26744ff887a 0x11fe189847e8a03))))) (q (q (q (q (w 0x12bc201850107f1 0xbdc13244af865e 0x7a4083830e8a03 0x104e25c841283d3) (w 0x140e04081e70815 0x7e207ac0f501a1 0x9ac17ac2f50612 0x5f2282c3210316)) (q (w 0x35a283c10b021a 0x522284c34500fe 0x222285c101029e 0xd32016c02d00ba) (w 0x98c1c0405d851a 0x62c240408983f6 0x10642068417056e 0x138c1418297051a))) (q (q (w 0xc340fb4263869a 0x106625a826a881b 0xc4c20d831104c5 0x1042131c315082a) (w 0x7da131c263062e 0x95c187450d8472 0x14460ef81f28a1f 0x131c18680ad0759)) (q (w 0x212105c20b041e 0x83c10480ab00a6 0xdfc16c838080a7 0xd0c066814c810b) (w 0x62c13443ad8216 0xabe1578414898f 0xcac289c28d068d 0x122e190848a8a2b)))) (q (q (q (w 0x133a284c19b0a11 0x3d426e44cf8532 0x9e228bc251094a 0x99228cc2c504ae) (w 0x1476128851b8636 0xcac11f451f8532 0xd1410b80d68a43 0x304096452380fe)) (q (w 0xc14109412d8646 0x7440e981d5067a 0x50e0a58142860b 0x5fa0a5c3510735) (w 0x5c04a45258216 0x9404a45278122 0x42c0668148812b 0x7540e9838a8a53))) (q (q (w 0x14b607780e48a57 0x7dc0f9806702f9 0x40c0b0815c8a5f 0xb941b6453186ba) (w 0xa40a4436d86de 0x2a40a2436f804e 0x20410941498292 0xac0ce453383ce)) (q (w 0xbf4296815e833b 0x4440068005037a 0x3c0e6409d813a 0x107217ec4510022) (w 0x7e2091c1610246 0x1c17e441d8316 0xac0cc42fd88a2 0x103e207842a8333)))))) (q (q (q (q (q (w 0x13ca213c257084d 0xc6c244442b856a 0x13ce15b851e8913 0x12da28fc3450a65) (w 0xae40c343f787ee 0x12ae12884aa830f 0x12ca25ec2510979 0xd9404e44b3868a)) (q (w 0x145e14d8516813b 0xce2249c2190925 0x12bc25b433986de 0x14b6192852e895f) (w 0x9ea044c31b0111 0x272297c0290056 0xd14249409d8012 0x12be19584ae8927))) (q (q (w 0xbcc18e823906f5 0x62c10d82f48a67 0xc2428045358916 0xc5412780be8a03) (w 0xae415884f8817f 0x14de1588266849f 0x9fa27dc10509f5 0x6cc08f45398326)) (q (w 0x17e02f8116823f 0x51208bc29108a9 0xd0c06683ad0116 0x4fc17781388117) (w 0x4fe14883ea8273 0x113a1d6c33f0a55 0x6dc1898315085e 0xba409d452b836a)))) (q (q (q (w 0x112a29dc16b06d2 0x14f60e884cf0a2a 0x113c29e836908a1 0xaac22681b50856) (w 0x125422841b58a56 0xafc07c826f072e 0x12402081b7035a 0x14ac22684470522)) (q (w 0x50414041ad836a 0xb841d683050606 0x114422583fb088a 0xca4195832f065a) (w 0x7440e981d5064e 0x6b414182d9068e 0x13420a0c44d0a56 0x58409741ad846a))) (q (q (w 0x6de1a284b0836b 0x106024804101f1 0x126080814f025d 0x113425a804105bd) (w 0x1060ea81cf0282 0x3e6080814f0261 0x30406181e30301 0x1062718040825f)) (q (w 0x7d2000c0010741 0xb8c08c41418316 0x854144411985de 0x746114830e839f) (w 0x74e0f9801d03ed 0x6a20eac01703e9 0xc6018818903ae 0xbf20c4c48f0419))))) (q (q (q (q (w 0x10402541a983c2 0x75e02082a48097 0x5ba114c0410671 0x1040b9416f8082) (w 0x46020801082e7 0x1a007c041001d 0x10410540078082 0x82e0ef81ce8083)) (q (w 0x8d617582e30735 0x9be18481ef04d9 0x3c0cf800709cd 0x99405b830b04a6) (w 0x9e205bc1f104d2 0x2c406841f18592 0x91c166804a81a3 0x9a60b9838f071a))) (q (q (w 0xa26013802b041d 0x11e2152c4bf0881 0xe5c27a42bf89c6 0xa5c14a843c859b) (w 0xd32170c34d05b3 0x66c26742ef89b6 0xd3217ec45308b2 0xa7416d4305822e)) (q (w 0xbf422b43398592 0x77c11c81ce85fb 0x13cc24584630856 0x73e0c582510536) (w 0xc8411d82bd0841 0x44003839c871f 0x440be439b801e 0x6440cf83a1801e)))) (q (q (q (w 0x1c06243ad8326 0xa5c148843887f7 0x3c008839e8843 0x3c0094445800e) (w 0x112e0868524888f 0x9aa226c1e7061d 0xaf4222444f875a 0x62c2458195056a)) (q (w 0x4240a6444584a2 0xcb4230445182da 0xad413644958656 0x134620f83ac8963) (w 0xce2292c0cd04f9 0xadc279819d0342 0x14416e41a1899e 0xb5a19cc2db00a3))) (q (q (w 0x14ae003800f0022 0x10ca29ec00f0765 0x64c24b443380f6 0xd3e14b834e892f) (w 0x125a29fc4c107a5 0x12fc21a44978642 0x6861cb81a08a83 0x10ac0c0818f0a01)) (q (w 0x12940f28029019a 0x140624985030536 0x6040258031000d 0xa406780cd048e) (w 0x129426b842703ca 0x66c24985030536 0x12fc1fc403180fe 0x150e210834c848f)))))))) (q (q (q (q (q (q (q (w 0x15161af83610021 0x10da05ec0bd0231 0x8642a14119897e 0x1c008853c8a8f) (w 0x864018453d8476 0x152626084688063 0x152e033806f09cd 0x143a292c2590a49)) (q (w 0x62402c454d86b2 0x62608681e70102 0x20402c848f0a3d 0x64012408183ce) (w 0x147e01e80a3011e 0x12f20dac31f0369 0x13cc15b8039003e 0x14a61a185288073))) (q (q (w 0xf8a01cc1c70071 0x1546270854f897e 0x154e270823f07cd 0xed22a8c5510436) (w 0x4c423680c10186 0x15561888313062a 0x124031806909cd 0x4041b7816106ba)) (q (w 0x4c21b7c31f029e 0x12fc0df451f8a3e 0x5e22abc06300d2 0x51c18f836f0a3e) (w 0x116a1b7c14f0202 0x1566251849f062e 0x85c03f855706de 0x33c0a785290432)))) (q (q (q (w 0xd0c2a8807f0a16 0x110418b848c86df 0x85c10c836f08ba 0x10dc10d845286df) (w 0xa5c17283170256 0x5942abc34d093e 0x53c0808343028e 0x98c0b485568ab7)) (q (w 0x2340248161093e 0x10fa046c31f0ab6 0x156425182970436 0xdbc2a8808d069a) (w 0x110410d845c811b 0xd3425c8297062e 0x2361b7808d08ce 0xd321b7c3150989))) (q (q (w 0xa7c133455185f6 0xa3422b4557856e 0x156e1a4834d062e 0x8601080230409) (w 0x2342ad821b0aa1 0x23627083f28047 0xc6c1c084f706fd 0x13de0d6845a840b)) (q (w 0x12b2218c4310a15 0x43404044ad86aa 0xc4c18c83f08103 0xc4c18a846c8aa3) (w 0xc3422584b28abb 0x157e190841c8967 0x15861ae831d061d 0x24c048804d0451))))) (q (q (q (q (w 0x158e1a2807f009b 0x159622983e50821 0x12e22b3c3170a25 0x11922b4c45b0626) (w 0x111422f456b835a 0x45c28084348adb 0xa5427785348a03 0xdbc2a88283027e)) (q (w 0x14241f484b9069a 0x134c1f384bf07c6 0x17401184e107da 0x10fc0f1841c8a13) (w 0x12e425185550aba 0x10762ac83250ad6 0x53c0da8563097e 0x155601181090a12))) (q (q (w 0xc641a382950a01 0xc6424f450187ce 0x15b22b8c3e70adf 0x118421b82830522) (w 0x15b625f84b9068e 0x117c222c29b0889 0x98c1f28461086e 0x134c2b2856d062a)) (q (w 0x53c2b1841d097e 0x155425f85090202 0x115a20ec05d0046 0x140626984bf0a02) (w 0x142618b831907cd 0x140602e80230a01 0x9541f6847d08d1 0x105a23ec56104b2)))) (q (q (q (w 0x22e0b281690116 0xd541ef82e50235 0x11f4045838705e2 0x12cc0bf820d0482) (w 0x1ac03280d703be 0x8c1a2807f0a02 0x19620e805b00ba 0x22e1f684ed08c1)) (q (w 0xa4414a81cf08bd 0x12fc25c8347086e 0x62c27984e481af 0xc6418a83e307d6) (w 0x12fc2b8808b01ae 0x196032805d09a6 0x19603285510691 0x134c12f812d0609))) (q (q (w 0x5fa045c14f02c2 0xd0c03f80410a52 0x22c26984570aca 0x1a40368559029e) (w 0x174011806500c6 0x7640d34041883a 0x22e12982a880cb 0x46e18b831508a9)) (q (w 0x1040ecc23f08b9 0x236020808c85e3 0x61c15881a903f1 0x11bc29a82510316) (w 0xa34148844108ea 0x11e41a68283052e 0x234036832509c6 0x8e17880410046)))))) (q (q (q (q (q (w 0x482020c0c30761 0x2c407a408d8206 0x5ea07ac27d04ee 0x40c0da40018002) (w 0x10606080408243 0x5ee01184d307f9 0x8641a483170a81 0x6d626984528353)) (q (w 0xb9409541a98352 0x5ac0d482f18692 0xbc421b41a982f6 0x86c123816b097e) (w 0x6a601181a9042e 0x94419880f50aad 0xe1e0cd83410536 0x30c1ce43df8636))) (q (q (w 0xf7c2a043fd8182 0xbc4229441d8ab6 0x110c22a447d82d6 0x134c23e841d022e) (w 0x13da0bdc17b0046 0x27a0bdc17b09a6 0xe1c200409f814a 0xd1c20183f90522)) (q (w 0x3ec18c8515097e 0xc640bd8023063a 0xe1e25f843e814b 0x11b220ec1150aa1) (w 0x10741a44443898a 0x12e41ff40a5814a 0x29407d841d8046 0x8e41d640a58632)))) (q (q (q (w 0xfb41ef83e288fb 0x304083817e898b 0xd0425e854d01ea 0x10ac21d82d904ae) (w 0x7e411c818b075a 0xa54262806d03ee 0x125c25f83470506 0x95e28a831d03be)) (q (w 0x1f424182390495 0xd04205819b03ee 0xa4409f846900da 0x145412b83470842) (w 0xc740ef80a50352 0x91a12bc02302f6 0x100403681f90316 0x139618e81df07ba))) (q (q (w 0x6ea19bc16b066d 0xa2420f8107020a 0x62c1ac843b0682 0x7dc0fc8239075a) (w 0x125c25f84c500da 0x150a144c31d03be 0x41c08282d7031a 0x8e411d852b0a9a)) (q (w 0x1b41a081f703f2 0xcdc14483eb08d2 0x95c174831509ca 0xc740ef80a50046) (w 0xe1a12bc17b0352 0x13e411082090336 0x7dc0fc811f038e 0x11cc03683250682))))) (q (q (q (q (w 0x77c28a814b07e2 0x7e40c58386823f 0x15442ae831300da 0x2940d4811f0622) (w 0x47e12b817b03be 0x58410282310499 0x10041f283f506ba 0xf74121841d062a)) (q (w 0x47c052802307fe 0x35e06b83ec8353 0x145406b806d0ad9 0x35e08f80a502f6) (w 0x71e0b5812b07d1 0x4ac23084450231 0x5ac0e3806d066e 0x117a08cc2e905ca))) (q (q (w 0xb9418a81190256 0x47c052817b01ae 0x101a052c1a902d6 0x52c23240d78946) (w 0x4ac23241198972 0x5ac08c82e50626 0x8c08f80a501ae 0x9640878560814b)) (q (w 0x56c04f815e81af 0xc740f0850c813f 0x47e12984b08233 0x4ae08380630261) (w 0x11ba0a5c0a503b1 0x110423a829107be 0x102425f8515090a 0xc6401184c30632)))) (q (q (q (w 0x1ac103415b814a 0x18c03481cc82f7 0x4be09781f88353 0x12120e3c18b03fa) (w 0x76623783150522 0x12fc220821b038e 0x71e18f806d0786 0x4be0c5812f0941)) (q (w 0x12fc220821b03b2 0x1b40e3812308ea 0x8c20483c30296 0x2940ad83f3063e) (w 0x8c251847a8047 0xe42794023814a 0xd140c4403989ea 0x476060811c814b))) (q (q (w 0x48e06080c30025 0x5120a5c345094d 0x40427d41458686 0x62615b824e82b7) (w 0x11420e3c3430a49 0xc6c08f41d9867e 0x476191811c823f 0x9ba0fbc0bd047d)) (q (w 0xc7c04641fd85ee 0x81618d8556811b 0x14ea103c0bd09c1 0xc942a5424f866a) (w 0x9a619f826884af 0x2fa097c321025d 0x2a428f40bf850e 0x1c00884e68153))))))) (q (q (q (q (q (q (w 0x16417f822884df 0x1a40618130850f 0x1bc03383b28513 0xcde00f817c866b) (w 0xa6425e8265038e 0x5ec28243df84a2 0x94c29b417b874a 0x1bc033801287eb)) (q (w 0x74e0e9852c883b 0x9921b2c365061d 0x4440bf441f8572 0x74a06bc0d70ac2) (w 0x1412228c30904b2 0x13c01b8019002e 0x5e0c581a50346 0x661ae81610701))) (q (q (w 0xde080814f036d 0xe0c011823f079d 0xc1d9404f8652 0x66c1f441a38012) (w 0xcbc25144a787da 0x1c2a284468963 0x5c2223c35f06c2 0x90412644c5862e)) (q (w 0x67c007826e89c3 0x139605e8348833f 0x7260e482bd0a39 0x102618b81710811) (w 0x10ac21782b308d5 0x13ee271847689f3 0x1406239831f07d9 0x2da166c3570599)))) (q (q (q (w 0xe0c15b82cd0a66 0x107a05bc38f06ae 0x8540cc42cd875a 0xe3e0f0819e8333) (w 0x1d607f816700e9 0x5fa20fc35f0a1d 0x141625080c10186 0xdac1b68353055d)) (q (w 0xa3c2658446855f 0x44295830302fe 0x107c007819f000e 0x3040c0428f8506) (w 0xcec07a43538186 0x8d611a84a2883f 0xdfa223c0bd0945 0xcec0f8437f86ba))) (q (q (w 0x132e18a849e83e3 0x512286c2390a79 0x4140e941458212 0x74e1a081df061e) (w 0xfa2156c2ad06d9 0xfaa1b6c0bd065a 0xe82287c319062a 0x2521d0c18d030a)) (q (w 0x1e410740958a4e 0x1cc000407983ce 0x1a000c2030402 0x11c2039c2b10572) (w 0x10c40a3420389c6 0x53c080800d00ee 0xac611a8472841f 0xae62718471072e))))) (q (q (q (q (w 0xbd2218c3970405 0x62c08e848b04ae 0xa4423482b7016e 0x11c41a6828305f6) (w 0xcfc08083bd09c6 0xf542748457063e 0x152212bc2f308ea 0x1b4098820f07fa)) (q (w 0x40418f814f067e 0x16c01a809285eb 0x7ac03f82690432 0xd2421d82ed092a) (w 0xef42718471091a 0x115c1198317029e 0xac4179825705ea 0xbea01ac4750572))) (q (q (w 0xd3415b8283098e 0x24e1fe84e308e2 0x115c049836f08d1 0x24e01a8329047e) (w 0x20604081990149 0xdc411880890745 0x105c0b0835d0266 0x78c040846107ca)) (q (w 0xc94080809300ce 0xe0c194823f08ae 0x128c2394081806a 0xd601a83290102) (w 0xdbc23482b70405 0x22608381348103 0x41413581930739 0x7041cd40938616)))) (q (q (q (w 0x1bc0d5811f032a 0x13641ce80150326 0x2241fe809301be 0x2bc04b80990136) (w 0x5540ab846901b6 0x32417283150506 0x4ec1a4834d00e2 0xeec2628457027a)) (q (w 0x59c07f84490852 0x12c42808473065e 0x45401a8403082e 0x22614f848a802b) (w 0x24e01a81710805 0x24a04bc23f08ad 0x10c401140938626 0xd4201832f02a2))) (q (q (w 0x24c23980150242 0x11a41b984708133 0x100c19782b50566 0x26e0498473006a) (w 0x19c04f80e10739 0x26c1be809900de 0x40c11c823b0736 0xd740b081150a02)) (q (w 0x26600a809308e6 0xd4201832f0101 0x11cc00a80990032 0x25c08a80930a02) (w 0x5601a8403065e 0x5600a820707d9 0xd60c5821b02f5 0x20618c80bd09a9)))))) (q (q (q (q (q (w 0x52049c2350781 0xeac04bc34300ba 0x7640d683c28133 0x8a04dc0270052) (w 0xa40ec83c30652 0x2fc00a4023804e 0x3dc15b852f0772 0x641bf80850556)) (q (w 0xdc2042c16106ba 0x138c1df80850462 0x87c18e82070752 0xf0401181a309d2) (w 0x10c01d83b70136 0x2c084814d008a 0x9c01481d90786 0x26e10383a8810b))) (q (q (w 0x6f4072815f02c2 0x77c109848f0496 0x8c0d184e9043e 0x10c01d802b06ba) (w 0x7640058109008a 0x8e04280270052 0xf02042c4e9009d 0xf0c04c8023035a)) (q (w 0xa4013821103b2 0xeac02280430076 0xea427683b68047 0xa4013850b0a46) (w 0xefa04cc3ab0056 0xa540ba8017016e 0xee404c834d0506 0x240e6802b0982)))) (q (q (q (w 0x24c18e800b0006 0x142c0fb83a88057 0xac12f84e9074e 0x241d58029004e) (w 0xefa015c00b0006 0x734015839709c6 0x2c00480030126 0x534080809a8007)) (q (w 0x9c001838302f2 0xeac02280430052 0xeac04b802302a6 0x13cc14680148007) (w 0x2414a83be8013 0xc541dc81750316 0xc5c10f83130782 0xd3401d80450086))) (q (q (w 0xe001832f0692 0x52004c2710541 0x94400a400b8532 0x9e16480148047) (w 0x52014c2710509 0x9f400a402b84ee 0x10e13c80148077 0x52022c27b0029)) (q (w 0x9c406940938502 0x26614e8014812f 0x5204dc29b0029 0xd0400a409f8686) (w 0x2be19d8014814b 0x5205bc2590029 0xb3c00a40bf858a 0x36e168801481a7))))) (q (q (q (q (w 0x5206fc2cb0029 0x33400a40e18336 0x39613a8014819b 0x52067c0cf0029) (w 0x129400a40f78816 0x4862488014823f 0x5209ac4a10029 0xcc400a413d8992)) (q (w 0x5462138014829b 0x520abc4fd0029 0x140c00a415f8956 0x5ee267801482eb) (w 0x520ccc4f30029 0x146400a419b897a 0x6ae28b80148347 0x520dec51d0029))) (q (q (w 0x137400a41c185a6 0x80e249801483b3 0x52108c4d70029 0x71c00a4213888a) (w 0x6860d08014838f 0xe4210fc4810029 0x73c00a425184e2 0xc60188014839f)) (q (w 0x5212bc54d0029 0x3d400a42598a52 0xe601c801481eb 0x52097c12f0029) (w 0x127400a426987be 0x9de228801484eb 0x5206bc0d70029 0x7c400a41c98392)))) (q (q (q (w 0x9e6282801483e3 0x520e9c1d30029 0x107c00a427b851e 0x560a2801484fb) (w 0x10aa0a2c271041d 0xed416b8265052a 0x60c1888313062a 0xc141817d0372)) (q (w 0x99610383ae841f 0xcf41d88075073d 0x83c1a64075867e 0xcbc138c349041f) (w 0x99403a826f02b6 0xd5c0d781b90376 0xdfa03ac0030252 0x83c24f412982c2))) (q (q (w 0x2341938270841f 0x6bc0dc81bb081e 0x23600181810306 0x734046815300e9) (w 0x13a412f831d04ca 0x23610a801680eb 0xa0c0ad827b073e 0xc9c197832b065a)) (q (w 0x6e40bf84a3069a 0xc940438181035e 0x13a412f8447075e 0x12340df41538006) (w 0xc4c24f81cd02a6 0xed4107807482a7 0x854104407582a6 0x12e001804a82a7))))))))) (q (q (q (q (q (q (q (q (w 0x5ca0adc00302dd 0xc0c0416f8006 0x60600181ba82e7 0x5f20c1c0030371) (w 0xc273417d8006 0x6e60018506835f 0x9a2097c003025d 0xc13b41bb8006)) (q (w 0x97e001826e8413 0xe82132c003066d 0xc0e942698006 0x9be001835283a7) (w 0x4a001c0030069 0xc3a01ac10f0222 0x5da138c1df014a 0x2b40ad80eb02de))) (q (q (w 0xe341c582dd0672 0xc3a0adc0af01d7 0x5be05b809f0216 0x3da0bbc18b0331) (w 0x9c1c54277842a 0x53c080828884f7 0xa1615b819a8503 0x252144c0e100f1)) (q (w 0x8c187409580f6 0x2c01181f0851f 0x3a607480d08533 0x2e2097c21b025d) (w 0x8c04440b9819a 0x29407080528537 0x294070803a80a7 0xc6c15e815e853b)))) (q (q (q (w 0xa8615a848a853f 0xa22158c3670aa1 0x6c416642898432 0xae608c824a8363) (w 0x122a0a9c0e102a5 0xc3a162c09b0046 0x742116c22d045e 0x441fd41d1844e)) (q (w 0x44003820e844f 0x81c1f1422f801e 0x146c271842e8593 0xd6c1d6830304b6) (w 0x8ba165c4b506b2 0xb36179835b06b2 0xc6c18182bd0975 0x134c1f042cd859a))) (q (q (w 0xbcc1ad8359057a 0x3406242cf8596 0x2c404b400d800a 0xb2c0428540812f) (w 0xbcc167831b02be 0xd641ad82f3045e 0x10d4017804e82bf 0xb0c22c818701b2)) (q (w 0x57c14680850822 0xb2c1ae83030636 0xbcc11782cd0176 0x74a017c35906b6) (w 0xa340ad40d98412 0x77c0a9415b8506 0x6540074153814a 0x9ea0afc18b0542))))) (q (q (q (q (w 0x27c18741d3815e 0x9441a542098202 0xfd42274251851a 0x13a422e427b8642) (w 0x5c23742c3835a 0xa44220821501c2 0xd3425f84670506 0x6b416184a3065a)) (q (w 0x5e189808704a2 0x8440f280ad0495 0x1fc19582190796 0x53c0db82a5096e) (w 0x12dc1f984670202 0x5c1ed80bd065a 0x5fa056c3130692 0xf404a41b78182))) (q (q (w 0xe0c00b804e812b 0x45c18d84f68423 0x47c25c8452854b 0x45418c80c50162) (w 0x8f2161c023040a 0xf9c0b08019013a 0x114c16081d8813b 0x5a41aa8333070a)) (q (w 0x474132809d0822 0x6f40c782c307ce 0x84422d82b7040a 0xa940c382830652) (w 0xa5c21a829508b2 0x27614681170046 0x13d201fc03f03b5 0x3841c94169805e)))) (q (q (q (w 0x4042194187814a 0x81604e834c837b 0x45c04e829908b9 0x69c0e181a48423) (w 0x69e0118042834b 0x11320e1c217092d 0xcbc17842a5820e 0xb2e15b83808587)) (q (w 0x13a161c16b0585 0x2940d342cd863a 0x32414182c104e6 0x9ce0f18172834f) (w 0xa1a160c01d0371 0x1172050c03d0142 0x13c143c467099a 0x24401282190436))) (q (q (w 0x1403180a1011e 0x1ec01e8101010e 0x13a002c14f037a 0x18e04380258436) (w 0x244047c06d009d 0xf4114808700c6 0x1ec080814f05fe 0x2a40f6804e80c7)) (q (w 0xbdc0438063012a 0xbfc0a3803d0452 0x18e03d8101029e 0x6a422e828b0199) (w 0x110404a80a903da 0xf4114814905ee 0x1ec08082ff028e 0xa1a04ac14f037a)))))) (q (q (q (q (q (w 0x1172050c2190436 0x5cc03680cd0ace 0x284293809107ee 0x5241148063012a) (w 0x1ec01e810105fe 0x16002814f037a 0x2a418f847f08f5 0x96423381a90406)) (q (w 0x8fc175832b065a 0x6f4002807b0202 0x94404f4005829e 0x40418b8005028e) (w 0x160a781bd00f6 0x50c0a38097013d 0x2a40508090807b 0xc94098803d0146))) (q (q (w 0x404002845d00da 0x53c0de807b008e 0x2a40128090800b 0x1ec0a78101010e) (w 0x812012c0a3000a 0x23c0124063810a 0x13a012c005010e 0x23c0984091864a)) (q (w 0x140488025007a 0x11c0a78101010e 0x404026400580f6 0xfdc2894025829e) (w 0x40403f814b04b2 0x4ac0e684c3029e 0x5e201ec317029e 0x164011820902b2)))) (q (q (q (w 0x52c0f3814501e6 0x12e42338345006e 0x6a40e6804900ee 0x53c080803d0182) (w 0xc8c1408317000a 0x1102002c4c108de 0xa5c146846f025e 0x11741a6806d0522)) (q (w 0x136a002c005007b 0x11e141828d03e2 0x12615e82b5001d 0x92a026c2390935) (w 0x38407b84830156 0x1ee18d828e80b3 0x33405b80990539 0x77c10a8058811f))) (q (q (w 0x246017807a80b3 0x24a04ac2f90819 0x29402c4097854e 0x62c04d821e8143) (w 0x8ac05382488147 0x63403781f8814f 0x46405040a9864a 0x1052050c1df00a6)) (q (w 0x1ea079c35d005e 0x8c0e0844b071e 0xbc18e809f0136 0x33404b84d881ef) (w 0x64c0c0819d0012 0x99c13683ad0316 0x77c0f181e104de 0x26080830905fe))))) (q (q (q (q (w 0x3aa028c05103b5 0x10a04bc0af004e 0x3ae07880e301da 0xd2201cc02f0071) (w 0xac40b840ed85ce 0x4c614c84fe81e3 0x119c237811f0881 0x38401380448287)) (q (w 0x4c421c845f09b6 0xe12098c2970506 0x5161a8816b034e 0x5fa0a4c4e907a5) (w 0x3e0088007001e 0x78c0f081cb04bd 0x462af8141061a 0xa4421080e108bd))) (q (q (w 0xe623e80388283 0x119427481cf0421 0xb2a0acc4ff086e 0xf8c1388239024a) (w 0x66402f8211075a 0x13a418d802f050a 0x29408f81a3087e 0xa0c01184ff02b2)) (q (w 0x28202fc297052a 0x11b42748117042a 0x4c402f842108be 0x5c0438291052a) (w 0xa5409880d5026e 0x17e06480cb0522 0xda40da82ab0111 0x8c27f8145086e)))) (q (q (q (w 0x4c40a18313065e 0x32c14b8291052a 0x19402540a18192 0x37c16b807d0066) (w 0x11403c8121016e 0x50410c80a5053a 0x136c21083d308be 0x5a2019c2910506)) (q (w 0xe60cc831b0072 0x81c1f182a5036d 0xbc1428199003e 0x47c01d843f0636) (w 0x6d201dc023014a 0xec21b8465039e 0x17c01984ff0142 0x32c06481310286))) (q (q (w 0xa5414882970506 0x62c26682108067 0x32c06480330332 0x12c161847a8097) (w 0x32414181f10066 0x44a025c0cb0046 0x2d4093805780ae 0x2bc13e807b01ae)) (q (w 0x78400d82c308f2 0xe940c5842b032a 0xbc01181370916 0x75c1c4853080bf) (w 0x39c09e822d02c2 0x63c009810509b2 0xfbc0f4812304d6 0x34c06d84f1040e))))))) (q (q (q (q (q (q (w 0x32423c80af0086 0xc6c01182950506 0xb0c065829f005e 0xcc14a804b08ee) (w 0x7c416184408027 0xa0c064801305b2 0x32c0118033052e 0xc4c25c80328027)) (q (w 0x3b410040138026 0x11b41cb81d30482 0xc0c02281970962 0x32c06481f1004e) (w 0xcc148832f0506 0x11ba022c01309b6 0xcc00980450586 0xe5c04b40138522))) (q (q (w 0xce1ab83ef09de 0xebc0e281d50349 0x71c0ba825d04d2 0x129c10a824502a2) (w 0xf7414b83e302a6 0xcac196832f06da 0xa0c24f83f30692 0xa540194045869a)) (q (w 0x154c1418045062a 0x12e14684a307e2 0x19615b828d0145 0xc44032829707c5) (w 0xfba032c50f0a12 0x127c1f88065052a 0x4fa032c3f3035a 0x13a41f183c50062)))) (q (q (q (w 0x1141ee83e7052e 0xb8c195832f06da 0x1161a680650096 0xa3414b80a30799) (w 0x13ac15b804f069a 0x8ba025c3db059a 0xf4a027c2b30576 0x12c29f40658522)) (q (w 0x12e0d683d90706 0xf6c195817b00c9 0xa5c1e640658652 0xf44195806501c2) (w 0xa541eb4065865a 0x12a2032c34d00ca 0x76203cc0c30136 0xc74026407d8132))) (q (q (w 0x14341298088812f 0xf3c1e982b702d2 0xf341a48317062a 0x12c1ed8397097e) (w 0xb5a044c06509d6 0x5f40fc40998152 0x2a610383ee8143 0x116205bc3230299)) (q (w 0x148422c40cb89d2 0xcb4018846281ab 0x13141a482d9080a 0x21423c8317069a) (w 0x116406a80cb07ae 0xe8c095403185de 0x35603a83b28197 0x116a06bc14908a9))))) (q (q (q (q (w 0x110206fc3d909d2 0xd3414682970146 0xc8c27482b708ba 0x81c1f984c108de) (w 0x3b400b847a81db 0xfe01f82de802f 0x4a203dc1e700f5 0x77c13b40ed863e)) (q (w 0x1bc03a83348227 0x9ba03ac06d00ce 0x5c15f411783c6 0x14204401787b6) (w 0x1600b803d002e 0x5e002808107e5 0x8fc15b829b08b9 0xa4414b846f0882))) (q (q (w 0xc6405e83470a2a 0x5c23c800507e6 0x157a002c0ad08f6 0xa00bc1df042a) (w 0xe036855f022e 0xf61ee80f107e1 0x104a056c08508a9 0x2f619484ad04c6)) (q (w 0x1be033806f073d 0x11da078c0cf0085 0xcc07b41178946 0xc640b7801b083a) (w 0xd240f08195080a 0x4d40e784f100be 0x8fc22c82a10316 0x45c18d802f053e)))) (q (q (q (w 0xa3414184db0046 0x10da019c2950522 0x41c1fc82710586 0x304139820f0412) (w 0xbc011818b07c6 0x5ac09d405f803e 0x21404e41178026 0x8c07a83a5010b)) (q (w 0xffc20080a501c2 0xa3414b828307f2 0x6ea08fc0050522 0x5cc17b81e500e6) (w 0x38404782890406 0x128c21f4073813e 0x4860028329052e 0x48407082030119))) (q (q (w 0xa34141808503be 0x8d4236408d800a 0x60a046c291011a 0x20c15c804d003a) (w 0x54c047805902ea 0xc740ef821504ee 0x14056843908d6 0x1cc018401d813e)) (q (w 0x73c04e84e90112 0x1ea026c28d052a 0x2c400f82650372 0xb6401d8199050a) (w 0x7418d802f009a 0xa5c141808d06ce 0xa3404f82950522 0x73c042401d800a)))))) (q (q (q (q (q (w 0x117c14a8297086e 0x141468291003a 0x76002801d0ad6 0x122c23282ab049d) (w 0x117c0da8023039e 0xa3414b8283086e 0x7e00982950522 0x3a406880e5007d)) (q (w 0xadc142819101ea 0x6b421f803b0332 0xc8401180a5000a 0x38407a81348077) (w 0xa5c14180850076 0x7408f801f014a 0xee002828d0046 0xec21e80b70151))) (q (q (w 0x7c14a828d052e 0xee002801d023e 0x77c13b80710271 0x7c01d80ad0872) (w 0x7408f801302d6 0x14148828d052e 0xa441618400803b 0x1200fc01d000a)) (q (w 0x21201dc01d0586 0xa3420381990316 0xa54202829707f2 0x1400f803b035a) (w 0xee0848364803f 0x106a01fc1ad0009 0xfc40f080fd0076 0x4d415b81890176)))) (q (q (q (w 0xc84011809f0146 0x21414682970592 0xee002801f007e 0x10fc0cc805f0509) (w 0x136190828d052e 0x82402cc22503f5 0x624060827300ea 0x28c0c5813500f2)) (q (w 0x8c01d8115009a 0xfc0428321051a 0x3da01dc005003e 0x11dc03c829f0542) (w 0xc8401d843d0152 0xa0c011803f010a 0x1414a828d052e 0xd6c104403b803e))) (q (q (w 0x105201fc32503c2 0x8bc11d801907ca 0x6602780ad064a 0x95c0cb81dd0401) (w 0xc94194801904ea 0x2f200cc0ad0486 0x634063813302c2 0xd6c0b78075032a)) (q (w 0x7fc121801903c2 0x2b4192846b013e 0x157424f40198202 0xd22026c0050032) (w 0xec21c804d0a1e 0xa54194801d003e 0xa0c14b828d0522 0x5d404c401d800a))))) (q (q (q (q (w 0x7e04781df042a 0xee27c818908ed 0x13612a80c10749 0x3ea027c05105b5) (w 0x5c2028c3eb0a1e 0x4c1a6405f8aba 0xcbc07f81670276 0x4a411084f88027)) (q (w 0xe5c18f838b02b6 0x136c0578051004e 0xd3400e828d052a 0x17c009841501e6) (w 0xe0c00e834c8027 0x6842b482fc80a3 0x1416a802700fa 0x1504182802300a2))) (q (q (w 0x144271803080a3 0x59c09d405180ba 0x1440fb804480bf 0x94c05f804280e3) (w 0x6cc0d840738016 0xad4045407b8642 0x20e18d828480fb 0xea042c3230501)) (q (w 0xd6403e403b84b6 0x22e12982a080fb 0x1e200ec0470039 0x86c00140478046) (w 0x5e00b82128007 0x72203cc32501b1 0x3fc02f408d8636 0x2617b800880bf)))) (q (q (q (w 0x2008c3210021 0xd8c00240018042 0x23e19f80048043 0x1204cc35f0009) (w 0x2bc002409d86c2 0x2be1cb80048147 0x1205bc16d0009 0x9c00240bb8712)) (q (w 0x2f61638004804f 0x12063c0db0009 0xe3400240d181a6 0x3661c5800481a7) (w 0x92a002c3950009 0xe0c1cc40db8706 0x39605580da81c3 0x14c055811901b5))) (q (q (w 0x14e0ef811302a6 0x2ae01080b70009 0x34a053c0a702b9 0x2fc02740db816e) (w 0xe415b800b011a 0x33c0714039805e 0x44c0728152809f 0x14e10a8052811b)) (q (w 0x27404c800f0055 0x82205fc0a30606 0x14aa072c3230046 0x36a04cc09d0132) (w 0x4c200409d811e 0x36e27480508027 0x3a6194855d0885 0x100400f801908bd)))))))) (q (q (q (q (q (q (q (w 0xa5414681170066 0x127c174834d0506 0x23200cc32900c6 0x132c00c401f830e) (w 0x15424f401981d2 0x642a14033897e 0x132c2b783ea8033 0x13941f540558032)) (q (w 0x43c1d7408d8a1e 0x81c02240e98222 0xa6014834c81e7 0x9fc0c685390a85) (w 0x13a4028807501ef 0x21c082810701aa 0xdac203407581e6 0x3ee1a482eb065e))) (q (q (w 0xc2c0c980c30831 0x354274805105f2 0x21c0798105020e 0xa8c27080d881fb) (w 0x8c4183830106ea 0x2f401480d081ff 0x3bc27080048053 0x3fc01482a901c6)) (q (w 0x8ec11c8019000e 0xc1c180830b06ce 0x41c06a82310206 0x1440798087020a) (w 0x1607e807509d2 0x3f4002855d01f5 0x3cc08080750462 0x6601380d8800b)))) (q (q (q (w 0x7bc0c981b909a1 0x90405780188053 0xbcc04784db051a 0x11b402a834d049a) (w 0x661188013046a 0x1d604780b7028d 0x150a02ac1ad00a9 0x741a640878436)) (q (w 0x7d421182650162 0x53c07c80cb010e 0x64192806d0026 0x55406e8000803b) (w 0x3640b284150482 0x9c05780d301da 0x157414684db05e6 0xb417282e705d2))) (q (q (w 0x109419684b9069a 0x154009808f0032 0x600e83d3097e 0x61404c805d00f1) (w 0x117c0ef821503e6 0xc9425f84390002 0x12e2000c0550032 0x158a00cc0010236)) (q (w 0x33416b80690a8e 0x117c0a580cb0a2a 0x40418f811b0032 0x4c00080d7029e) (w 0xdc25c845e8033 0x2b406b8013016e 0x8dc15780010236 0x14408d801908da))))) (q (q (q (q (w 0x52000c08d0002 0x8404e4013816e 0x62608000802b 0x144200cc20707b9) (w 0x7617c80950582 0x404d804d0355 0x101c1618465070e 0x6740f182788043)) (q (w 0x2fc0158271061e 0xc84005802700f6 0xb600080a30046 0xfc4002802109f6) (w 0x17c1e44005846a 0xb402181030192 0x137c1eb800b004e 0x12c1e380650146))) (q (q (w 0x5fa010c0010046 0x41c082819d0386 0xb4001802b061a 0x28c011800b004e) (w 0x1b409740038002 0xb64242402d8002 0xb400182470626 0x1401e8021035a)) (q (w 0xf6401683868007 0xe002800307e2 0xb1410d84990021 0x400583210316) (w 0x461908000800b 0x2010c18b0001 0xc8c00040378636 0x10e15e8000807b)))) (q (q (q (w 0x2025c0c10001 0xad400040558186 0x1a626084ee80bf 0x203cc42d0001) (w 0x12240004087895e 0x23e0cc8000811b 0x204ac12d0001 0x82c00040998312)) (q (w 0x5e00b8000813b 0x2056c1fd0001 0x10400040b1892e 0x2f608e80008083) (w 0x2060c2790001 0x6ec00040c384de 0x32e0cd80008193 0x2005c00b0001))) (q (q (w 0x26c00040d3826a 0x8e01180008137 0x2041c0830001 0x21400040d5853e) (w 0x22e0458000810b 0x206bc15f0001 0xbc00040d984f6 0x260048000805f)) (q (w 0x206ec2c50001 0x12400040918122 0x11e02380008093 0x2026c04d0001) (w 0x1cc00040ed82ee 0x1f603e800080e7 0x201dc03b0001 0x394000407b80f6)))))) (q (q (q (q (q (w 0xe601c800081cb 0x7a2000c0290001 0xed4139806700b2 0x37402680470132) (w 0x2c01180110042 0x8d427d809f070e 0x272001c003008a 0x81c001401f803e)) (q (w 0xfa2014c3670007 0xb82022c2c3040e 0x16606980030106 0x116022856f07b9) (w 0x1bc00b409980a6 0x10403380d6802f 0x26402580170586 0x8c04d80d500a6))) (q (q (w 0x99404782e0802f 0xfa2020c00d016a 0x1041388437069e 0xb0c01780110046) (w 0xc02c80170032 0x10dc08382708033 0x12fc0088023037e 0x154025802f0586)) (q (w 0x16400c8017048e 0xd402b40178006 0x24400d80b5024e 0x34c01d81e1032a) (w 0x6601080dd01da 0x6417080af0071 0x15a00cc0290146 0x24400d80b501d2)))) (q (q (q (w 0x8403c81e1032a 0x302014c0d301ba 0x9cc07a8091020e 0x34c0148047009a) (w 0xa600880230136 0xb8201ac29307c5 0x6416a80a30052 0x5c00cc003040e)) (q (w 0x240618082802f 0x2601780e503c6 0xa600b80dd0a9e 0x67a01dc4e300d1) (w 0x17c01d8101007e 0x4401180290086 0x5c001809f005e 0x17c0cf4017840e))) (q (q (w 0x3406440298086 0x334039400d8196 0x74406c800f018a 0x77c10680b10966) (w 0x5c008852300fe 0x2c011807b013e 0x6e00d80c4801f 0x3e00b8217001d)) (q (w 0x674069801b0009 0x55c01580bf001e 0x8c013800b00f6 0x89a002c0a3002e) (w 0x34c06a808b012e 0x5c010821b0136 0x81c2a7400f8006 0x6e00b8217003e))))) (q (q (q (q (w 0x1b415281050141 0x77c13880b10036 0x440118217014a 0x114001802f002e) (w 0xc01980388037 0x7e00d8017005a 0x86021805f045d 0x6c016801f05c1)) (q (w 0x1ac07b401b802e 0x234021819e803f 0x62016c02f0702 0x7c0c140198036) (w 0x8e40b78091021a 0xbc00b801103c2 0x74138401b813e 0x5c0088023042e))) (q (q (w 0xdec00680e0803b 0xa2006c02f0042 0x674006401f805e 0x6c0178011003a) (w 0x3600780030032 0x860df834f075d 0x404780810151 0xbc00d809f001a)) (q (w 0x2a401a80030032 0xbc0068001011e 0xc00c801b013e 0x121c2a74001801e) (w 0xc017801d06da 0x4002800f05b2 0x2c422540058032 0x148c10b81df04e2)))) (q (q (q (w 0x3600b80110046 0x540558379014d 0x2cc06780e3016e 0x2b406882a90126) (w 0x8c048801f033e 0x3400d809f0022 0x56001823b005e 0x344154804f0125)) (q (w 0x424010800700be 0x8ec00a810b021a 0x3c0008005033a 0x3400d809f0046) (w 0x6001802f0032 0x44080801f0011 0x4001801b013e 0xe03180018032))) (q (q (w 0xc2002c00100e1 0x12341418349010e 0x14418b834d09c6 0x88c11e40078002) (w 0xdc0f480488013 0x31c078400d805e 0x128a007c09f0046 0x402884e900ca)) (q (w 0x58a008c00101be 0xf403b826100ea 0xaa00ac14f0202 0xc200bc15702fe) (w 0x2c00b4019855a 0x6404f8023004e 0x1440428237002a 0x58a005c0030002))))))) (q (q (q (w 0xed406680950026 0x2c042814f002a 0x1c00280110006 0x406d80888007) (w 0x25413081828017 0x1f2008c037005a 0x7a40a3819f0176 0x2f407581af00ee)) (q (w 0xbc04f802306ee 0x11c06a809b0202 0x4e0b0814f006e 0x39c06180b9035d) (w 0x4c1bd805f001a 0x18c007801102c2 0x8c004800b029e 0x394080809f0002))) (q (q (w 0x35404d8007005e 0x140018037008e 0x9403b80c28013 0x184044400b81f2) (w 0x872006c051062e 0x3e400580c3054a 0x774004800d0046 0xdc002802f01ca)) (q (w 0x4003809f0006 0x2402d81ea8013 0xbc07281dd0466 0x140008051062e) (w 0x2e80070006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2457262 : (runProg 5 (evenMask 217) (s2457262,get4 s2457262 0) p2457262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h20 h22 h28 h32 h44 h48 h60
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u16 := (R u48 (R u32 (R u14 Z774 14) 32) 48)
  have u84 := (R u20 Z970 20)
  have u86 := (R u22 Z1076 22)
  have u24 := (R u32 (R u22 (R u20 Z1193 20) 22) 32)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u64 := (R u60 (R u48 (R u32 Z3283 32) 48) 60)
  have u5 := Z3893
  have u69 := Z3894
  have u160 := (R (R u32 (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) 32) u64 64)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u140 := (R Z3434 u209 209)
  have u148 := (R Z3510 u209 209)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2457262 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2191 u44 44) u171 171),Z4044,(R (R u1 Z18 1) u5 5)⟩,⟨Z535,Z2646,Z535,Z535⟩,⟨(R u121 Z1265 121),(R u121 Z2938 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3209,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u101 Z2304 101),Z4086,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z733 71),(R (R Z2698 u84 84) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1316,(R u121 Z2980 121),Z1316,Z1316⟩,⟨Z1845,Z3651,Z1845,Z1845⟩⟩,⟨⟨(R u71 Z322 71),Z2382,Z4113,(R u71 Z322 71)⟩,⟨Z899,Z2806,Z899,Z899⟩,⟨Z1384,(R u121 Z3039 121),Z1384,Z1384⟩,⟨Z1905,Z3936,Z1905,Z1905⟩⟩,⟨⟨(R u14 Z453 14),Z2577,Z4142,(R u14 Z453 14)⟩,⟨Z1067,Z2910,Z1067,Z1067⟩,⟨Z1533,(R u121 Z3143 121),Z1533,Z1533⟩,⟨(R u121 Z2096 121),Z4021,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2217,Z4049,(R u65 Z25 65)⟩,⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R u60 Z2652 60),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u121 Z1274 121),(R u121 Z2942 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1751,Z3246,Z1751,Z1751⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 Z2316 101),Z4093,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z748 71),Z2748,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1325,(R u60 (R u57 Z3000 57) 60),Z1325,Z1325⟩,⟨Z1870,Z3904,Z1870,Z1870⟩⟩,⟨⟨(R u71 Z332 71),(R Z2430 u112 112),Z4122,(R u71 Z332 71)⟩,⟨Z917,Z2837,Z917,Z917⟩,⟨Z1391,(R (R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64) u188 188),Z1391,Z1391⟩,⟨(R u101 Z1937 101),Z3944,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z480,Z2590,Z4153,Z480⟩,⟨(R u71 Z1161 71),(R u57 Z2918 57),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u32 Z1557 32),(R (R (R Z3180 u30 30) u64 64) u190 190),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 Z2109 121),Z4026,(R u121 Z2109 121),(R u121 Z2109 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2221,Z4056,(R u65 Z33 65)⟩,⟨Z595,(R u60 (R u20 Z2662 20) 60),Z595,Z595⟩,⟨(R u121 Z1280 121),Z2946,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1755,Z3261,Z1755,Z1755⟩⟩,⟨⟨Z180,Z2329,Z4102,Z180⟩,⟨(R u65 Z840 65),Z2780,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1338,(R u57 Z3010 57),Z1338,Z1338⟩,⟨(R u101 Z1891 101),Z3916,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z2516 121),Z4131,(R u71 Z370 71)⟩,⟨(R Z964 u84 84),Z2850,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R u57 Z3106 57),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3952,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨Z493,Z2594,Z4158,Z493⟩,⟨(R u71 Z1171 71),(R u57 Z2925 57),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1595,Z3186,Z1595,Z1595⟩,⟨Z2154,Z4032,Z2154,Z2154⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2258,Z4061,(R u65 Z64 65)⟩,⟨(R u14 Z605 14),Z2674,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u154 154),(R u60 (R u57 Z2950 57) 60),(R (R (R Z1310 u28 28) u30 30) u154 154),(R (R (R Z1310 u28 28) u30 30) u154 154)⟩,⟨Z1788,(R (R (R Z3315 u96 96) u112 112) u124 124),Z1788,Z1788⟩⟩,⟨⟨(R Z190 u84 84),Z2361,Z4108,(R Z190 u84 84)⟩,⟨Z859,Z2791,Z859,Z859⟩,⟨(R (R Z1362 u28 28) u155 155),(R u57 Z3015 57),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u101 Z1898 101),Z3928,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨Z436,(R u121 Z2529 121),Z4136,Z436⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u148 148),Z2896,(R (R (R (R u20 Z996 20) u24 24) u28 28) u148 148),(R (R (R (R u20 Z996 20) u24 24) u28 28) u148 148)⟩,⟨Z1483,(R u121 Z3136 121),Z1483,Z1483⟩,⟨Z2056,Z3958,Z2056,Z2056⟩⟩,⟨⟨Z523,Z2642,Z4164,Z523⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R u121 Z2934 121),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R Z1603 u96 96),Z3200,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2167,Z4038,Z2167,Z2167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2193 u44 44) u171 171),Z4045,(R u65 Z19 65)⟩,⟨Z538,Z2647,Z538,Z538⟩,⟨(R u121 Z1268 121),(R u121 Z2939 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3211,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 Z2307 101),Z4088,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z739 71),(R u101 Z2729 101),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1317,(R u121 Z2981 121),Z1317,Z1317⟩,⟨Z1865,Z3665,Z1865,Z1865⟩⟩,⟨⟨(R u71 Z327 71),(R u48 Z2388 48),Z4115,(R u71 Z327 71)⟩,⟨Z910,Z2811,Z910,Z910⟩,⟨Z1388,(R u121 Z3040 121),Z1388,Z1388⟩,⟨(R u101 Z1932 101),Z3938,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z469,Z2586,Z4143,Z469⟩,⟨(R (R Z1070 u69 69) u86 86),(R u57 Z2914 57),(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R u121 Z3144 121),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u121 Z2100 121),Z4022,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2218,Z4052,(R u65 Z26 65)⟩,⟨Z575,(R u60 Z2655 60),Z575,Z575⟩,⟨(R u121 Z1276 121),(R u121 Z2943 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1752,Z3258,Z1752,Z1752⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 Z2317 101),Z4094,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z749 71),Z2753,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1328,(R u60 (R u57 Z3001 57) 60),Z1328,Z1328⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3906,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z2432 u112 112),Z4123,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u20 Z926 20),Z2839,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1392,(R (R u60 (R (R Z3076 u28 28) u44 44) 60) u188 188),Z1392,Z1392⟩,⟨(R u101 Z1939 101),Z3947,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z481,Z2591,Z4154,Z481⟩,⟨(R u71 Z1163 71),(R u57 Z2919 57),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u32 Z1560 32),(R (R (R Z3181 u30 30) u64 64) u190 190),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2140 u44 44) u170 170),Z4028,(R (R Z2140 u44 44) u170 170),(R (R Z2140 u44 44) u170 170)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2222,Z4057,(R (R u65 Z34 65) u69 69)⟩,⟨Z596,(R u60 Z2664 60),Z596,Z596⟩,⟨Z1282,(R u60 (R u57 Z2947 57) 60),Z1282,Z1282⟩,⟨Z1758,Z3262,Z1758,Z1758⟩⟩,⟨⟨Z182,(R u48 (R u14 Z2342 14) 48),Z4104,Z182⟩,⟨(R u65 Z843 65),Z2781,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1339,(R u57 Z3011 57),Z1339,Z1339⟩,⟨(R u101 Z1892 101),Z3920,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u65 Z415 65),(R u121 Z2519 121),Z4132,(R u65 Z415 65)⟩,⟨(R Z966 u84 84),Z2856,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1447,(R u57 Z3112 57),Z1447,Z1447⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3954,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨Z497,Z2601,Z4160,Z497⟩,⟨(R u71 Z1172 71),(R u121 Z2931 121),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1597,Z3187,Z1597,Z1597⟩,⟨Z2164,Z4033,Z2164,Z2164⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2264,Z4063,(R u65 Z69 65)⟩,⟨(R u14 Z609 14),Z2676,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u154 154),(R u121 Z2977 121),(R (R (R Z1311 u28 28) u30 30) u154 154),(R (R (R Z1311 u28 28) u30 30) u154 154)⟩,⟨Z1799,Z3321,Z1799,Z1799⟩⟩,⟨⟨(R u71 Z319 71),Z2372,Z4109,(R u71 Z319 71)⟩,⟨Z864,Z2793,Z864,Z864⟩,⟨(R (R Z1363 u28 28) u155 155),(R u121 Z3036 121),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u101 Z1899 101),Z3929,(R u101 Z1899 101),(R u101 Z1899 101)⟩⟩,⟨⟨Z440,Z2541,Z4138,Z440⟩,⟨Z1023,Z2906,Z1023,Z1023⟩,⟨Z1495,(R u121 Z3137 121),Z1495,Z1495⟩,⟨(R Z2059 u112 112),Z3959,(R Z2059 u112 112),(R Z2059 u112 112)⟩⟩,⟨⟨Z525,Z2643,Z4167,Z525⟩,⟨(R u57 Z1239 57),(R u121 Z2935 121),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3205,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2168,Z4040,Z2168,Z2168⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2195 u44 44) u171 171),Z4046,(R u65 Z21 65)⟩,⟨Z540,(R u60 Z2649 60),Z540,Z540⟩,⟨(R u121 Z1270 121),(R u121 Z2940 121),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1749,(R (R Z3233 u64 64) u191 191),Z1749,Z1749⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u101 Z2310 101),Z4091,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z745 71),(R u101 Z2736 101),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1319,(R u121 Z2982 121),Z1319,Z1319⟩,⟨Z1868,Z3854,Z1868,Z1868⟩⟩,⟨⟨(R u71 Z328 71),Z2420,Z4117,(R u71 Z328 71)⟩,⟨(R (R Z911 u84 84) u86 86),Z2833,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1389,(R u121 Z3041 121),Z1389,Z1389⟩,⟨(R u101 Z1933 101),Z3942,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z470,Z2588,Z4145,Z470⟩,⟨(R (R Z1072 u69 69) u86 86),(R u57 Z2915 57),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨Z1553,(R u121 Z3150 121),Z1553,Z1553⟩,⟨(R u121 Z2102 121),Z4024,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2219,Z4053,(R u65 Z31 65)⟩,⟨Z576,(R u60 (R u20 Z2656 20) 60),Z576,Z576⟩,⟨(R u121 Z1277 121),(R u121 Z2944 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1753,Z3259,Z1753,Z1753⟩⟩,⟨⟨(R u20 Z155 20),(R u101 Z2320 101),Z4096,(R u20 Z155 20)⟩,⟨(R u71 Z751 71),(R u22 Z2768 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1336,(R u60 (R u57 Z3002 57) 60),Z1336,Z1336⟩,⟨(R u101 Z1889 101),Z3908,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64) u176 176),Z4125,(R u71 Z365 71)⟩,⟨Z958,Z2841,Z958,Z958⟩,⟨Z1393,(R (R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64) u188 188),Z1393,Z1393⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3948,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨Z482,Z2592,Z4156,Z482⟩,⟨(R u71 Z1167 71),(R u57 Z2921 57),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1592,(R (R (R Z3182 u30 30) u64 64) u190 190),Z1592,Z1592⟩,⟨Z2147,Z4029,Z2147,Z2147⟩⟩⟩,⟨⟨⟨Z35,Z2251,Z4059,Z35⟩,⟨Z597,(R u60 (R u20 Z2665 20) 60),Z597,Z597⟩,⟨Z1288,(R u60 (R u57 Z2948 57) 60),Z1288,Z1288⟩,⟨Z1760,Z3263,Z1760,Z1760⟩⟩,⟨⟨Z185,(R u48 (R u14 Z2345 14) 48),Z4105,Z185⟩,⟨(R u65 Z845 65),Z2784,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1340,(R u57 Z3012 57),Z1340,Z1340⟩,⟨(R u101 Z1895 101),Z3922,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u65 Z418 65),(R u121 Z2523 121),Z4134,(R u65 Z418 65)⟩,⟨(R u20 Z974 20),Z2859,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1469 u30 30) u157 157),(R u57 Z3118 57),(R (R Z1469 u30 30) u157 157),(R (R Z1469 u30 30) u157 157)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3955,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨Z503,Z2639,Z4161,Z503⟩,⟨(R u71 Z1174 71),(R u121 Z2932 121),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1598,Z3198,Z1598,Z1598⟩,⟨Z2165,Z4034,Z2165,Z2165⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2270 u112 112) u124 124),Z4064,(R u65 Z70 65)⟩,⟨Z644,Z2679,Z644,Z644⟩,⟨(R (R (R Z1314 u28 28) u30 30) u154 154),(R u121 Z2978 121),(R (R (R Z1314 u28 28) u30 30) u154 154),(R (R (R Z1314 u28 28) u30 30) u154 154)⟩,⟨Z1813,Z3327,Z1813,Z1813⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z2377 u78 78) u112 112),Z4110,(R u71 Z320 71)⟩,⟨(R u22 (R u20 Z875 20) 22),Z2796,(R u22 (R u20 Z875 20) 22),(R u22 (R u20 Z875 20) 22)⟩,⟨(R (R Z1364 u28 28) u155 155),(R u121 Z3037 121),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u101 Z1901 101),Z3930,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u14 Z451 14),(R Z2563 u178 178),Z4139,(R u14 Z451 14)⟩,⟨(R u22 Z1028 22),Z2907,(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨Z1496,(R u121 Z3138 121),Z1496,Z1496⟩,⟨Z2064,Z4017,Z2064,Z2064⟩⟩,⟨⟨Z526,Z2644,Z526,Z526⟩,⟨(R u57 Z1242 57),(R u121 Z2936 121),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3206,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2169,Z4041,Z2169,Z2169⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2206,Z4048,(R u65 Z23 65)⟩,⟨Z546,(R u20 Z2651 20),Z546,Z546⟩,⟨(R u121 Z1271 121),(R u121 Z2941 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1750,(R (R Z3234 u64 64) u191 191),Z1750,Z1750⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 Z2313 101),Z4092,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z746 71),(R u101 Z2742 101),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1322,Z2999,Z1322,Z1322⟩,⟨Z1869,Z3896,Z1869,Z1869⟩⟩,⟨⟨(R u71 Z330 71),Z2427,Z4121,(R u71 Z330 71)⟩,⟨(R (R Z913 u84 84) u86 86),Z2834,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1390,(R (R (R u60 (R Z3074 u28 28) 60) u64 64) u188 188),Z1390,Z1390⟩,⟨(R u101 Z1936 101),Z3943,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z476,Z2589,Z4146,Z476⟩,⟨(R (R Z1073 u69 69) u86 86),(R u57 Z2917 57),(R (R Z1073 u69 69) u86 86),(R (R Z1073 u69 69) u86 86)⟩,⟨(R u32 Z1554 32),Z3158,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 Z2106 121),Z4025,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2220,Z4055,(R u65 Z32 65)⟩,⟨Z593,(R u60 Z2658 60),Z593,Z593⟩,⟨(R u121 Z1279 121),(R u121 Z2945 121),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1754,Z3260,Z1754,Z1754⟩⟩,⟨⟨(R u20 Z161 20),(R u101 Z2322 101),Z4100,(R u20 Z161 20)⟩,⟨(R u1 Z823 1),(R u22 Z2771 22),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1337,(R u60 (R u57 Z3003 57) 60),Z1337,Z1337⟩,⟨(R u101 Z1890 101),Z3914,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨(R u71 Z367 71),(R u57 Z2490 57),Z4129,(R u71 Z367 71)⟩,⟨Z961,Z2843,Z961,Z961⟩,⟨Z1423,(R (R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64) u188 188),Z1423,Z1423⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3951,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨Z486,Z2593,Z4157,Z486⟩,⟨(R u71 Z1169 71),(R u57 Z2922 57),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1594,(R (R (R Z3184 u30 30) u64 64) u190 190),Z1594,Z1594⟩,⟨Z2148,Z4030,Z2148,Z2148⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2253,Z4060,(R u65 Z63 65)⟩,⟨Z599,(R u60 (R u20 Z2667 20) 60),Z599,Z599⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R u60 (R u57 Z2949 57) 60),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨Z1765,Z3292,Z1765,Z1765⟩⟩,⟨⟨(R Z188 u84 84),(R u14 Z2348 14),Z4106,(R Z188 u84 84)⟩,⟨(R u65 Z847 65),Z2790,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1341,(R u57 Z3014 57),Z1341,Z1341⟩,⟨(R u101 Z1896 101),Z3924,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨(R u65 Z421 65),(R u121 Z2525 121),Z4135,(R u65 Z421 65)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u148 148),Z2887,(R (R (R (R u20 Z992 20) u24 24) u28 28) u148 148),(R (R (R (R u20 Z992 20) u24 24) u28 28) u148 148)⟩,⟨(R (R Z1470 u30 30) u157 157),(R u121 Z3132 121),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩,⟨Z2050,Z3956,Z2050,Z2050⟩⟩,⟨⟨Z522,Z2641,Z4163,Z522⟩,⟨(R u71 Z1175 71),(R u121 Z2933 121),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1600 u96 96),Z3199,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2166,Z4037,Z2166,Z2166⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2274 u112 112) u124 124),Z4080,(R u65 Z71 65)⟩,⟨(R (R Z647 u69 69) u78 78),Z2685,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1315,(R u121 Z2979 121),Z1315,Z1315⟩,⟨Z1814,Z3613,Z1814,Z1814⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z2379 u78 78) u112 112),Z4112,(R u71 Z321 71)⟩,⟨(R u22 (R u20 Z877 20) 22),(R Z2804 u86 86),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R (R Z1366 u28 28) u155 155),(R u121 Z3038 121),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3932,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u14 Z452 14),Z2574,Z4141,(R u14 Z452 14)⟩,⟨(R u22 Z1032 22),Z2908,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1498,(R u121 Z3142 121),Z1498,Z1498⟩,⟨(R u121 Z2093 121),Z4018,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z529,Z2645,Z529,Z529⟩,⟨(R u57 Z1248 57),(R u121 Z2937 121),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3207,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2170,Z4042,Z2170,Z2170⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2457262 ok2457262)
