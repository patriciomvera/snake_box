import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s37204 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 88255274414894044026257412) (lf 6715398554930970476572) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 1130511269615927332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1107967979624333334) (lf 1908841) (lf 1908841))) (node (node (lf 1122313) (lf 878297595318222876) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 1008922871206674472) (lf 103915460010125) (lf 103915460010125)) (node (lf 1504253957554880526) (lf 1130537662458789992) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 7852679221) (lf 1071965570347876384) (lf 7852679221) (lf 7852679221))) (node (node (lf 12013723795) (lf 1008905279020490804) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 9371846808334429126708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704851481) (lf 936849886690082824) (lf 5704851481) (lf 5704851481)) (node (lf 2105599) (lf 1153022670817132582) (lf 2105599) (lf 2105599))) (node (node (lf 18143619768329) (lf 1143997876691861528) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466539) (lf 1130504670935449612) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 675618011578810382) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 9076861061328427384936) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3342711) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 7896026204447548293148) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035271) (lf 1130533259983028262) (lf 128107132035271) (lf 128107132035271)) (node (lf 893035) (lf 891802890870751264) (lf 893035) (lf 893035))) (node (node (lf 1138699) (lf 1144003926019784732) (lf 1138699) (lf 1138699)) (node (lf 97318524510375) (lf 7527091331768779194412) (lf 97318524510375) (lf 97318524510375)) (node (lf 16309215443) (lf 8781280757807751200776) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086115580952630) (lf 1108016358136594464) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 99516071190675) (lf 963880282359513160) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 7896125297933001785398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 140751448113160) (lf 2056413) (lf 2056413)) (node (lf 3383707) (lf 140749837828152) (lf 3383707) (lf 3383707))) (node (node (lf 84122774184073) (lf 8264925054926368129048) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 1130493676355878932) (lf 12684992669) (lf 12684992669)) (node (lf 1925315) (lf 8781478919489890746382) (lf 1925315) (lf 1925315)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 9371909845535072895004) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772262603) (lf 1130512370469748792) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 1098969576328445984) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 123151745310760) (lf 95118293049483) (lf 95118293049483)) (node (lf 1466419) (lf 8265105209906579554348) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 738665108095631368) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249001657) (lf 1071953479344177188) (lf 17249001657) (lf 17249001657))) (node (node (lf 7822122132367603810436) (lf 963886874261880899) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107986125593821334) (lf 8265096220299510841420) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761933) (lf 114358604791820) (lf 761933) (lf 761933)) (node (lf 3162391) (lf 1044949475108126776) (lf 3162391) (lf 3162391))) (node (node (lf 85837127663781805736280076) (lf 8265042148516679974936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 138000521674774) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 6789140490831622602772) (lf 6778560549) (lf 6778560549)) (lf 3359055))) (node (node (node (lf 1543626759) (lf 918841536568459288) (lf 1543626759) (lf 1543626759)) (node (lf 59926403964965) (lf 1008905279020367912) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323589) (lf 140754334285892) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317522370664) (lf 1062950674377408544) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 11745222791) (lf 1144008874291871788) (lf 11745222791) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 7896125293534955274286) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609976533143) (lf 8707601867903835865096) (lf 122609976533143) (lf 122609976533143)) (node (lf 208914994790460) (lf 1098992669294493732) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10268893319) (lf 6715317487938654404632) (lf 10268893319) (lf 10268893319)) (node (lf 12416622745) (lf 1130493675550572552) (lf 12416622745) (lf 12416622745)) (node (lf 15101321431) (lf 7231952416195958210572) (lf 15101321431) (lf 15101321431)) (node (lf 3211559) (lf 1153051260133146692) (lf 3211559) (lf 3211559))) (node (node (lf 53328528777241) (lf 900805692213231644) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111478853765) (lf 107756703186971) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 1153022669609173012) (lf 7047274535) (lf 7047274535)) (lf 3473755)))) (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (node (lf 810742502000967812) (lf 7895990175650529263644) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259987013) (lf 1130533259848810532) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 891809493309505558) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2751668233) (lf 900805692213452828) (lf 2751668233) (lf 2751668233)) (node (lf 8707709976289488486540) (lf 1144037459110920232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920488879004368910) (lf 1130537662727225452) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16443662549) (lf 129756331606048) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220629) (lf 900819985864613942) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 9371864822732938641460) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549285556453179416) (lf 1153022668803866632) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3187075) (lf 1071971071664439334) (lf 3187075) (lf 3187075))) (node (node (lf 3825410071) (lf 7379472332187444281368) (lf 3825410071) (lf 3825410071)) (node (lf 1548349) (lf 1130533258238197772) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 882783596853854222) (lf 942183) (lf 942183)) (node (lf 3424567) (lf 1153055660864077932) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 7822320292945868685340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455598217) (lf 140754334040102) (lf 114912455598217) (lf 114912455598217)) (node (lf 893005) (lf 1071946878649925664) (lf 893005) (lf 893005))) (node (node (lf 11476787339) (lf 107214463729704) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 7527172396562072010796) (lf 131403519221927) (lf 131403519221927)) (node (lf 7852433477) (lf 1152999579059339272) (lf 7852433477) (lf 7852433477)) (node (lf 17114783975) (lf 792724804888477732) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136283283) (lf 1144024264971190339) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 9371900852629469298742) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728715) (lf 9003074032256896827400) (lf 1728715) (lf 1728715)) (node (lf 3293449) (lf 127557308907624) (lf 3293449) (lf 3293449))) (node (node (lf 828746454143238280) (lf 7527082313574408159256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685090993) (lf 1130511268542185492) (lf 12685090993) (lf 12685090993)) (node (lf 1597603) (lf 1153051256509267982) (lf 1597603) (lf 1597603)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 878287699444989976) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 918828887084204072) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 1130534360702631992) (lf 1679437) (lf 1679437)) (node (lf 909359) (lf 107763951239200) (lf 909359) (lf 909359))) (node (node (lf 112710479093893) (lf 783720904101576748) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308936883) (lf 7527082325669036064814) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 891787497707929608) (lf 1761367) (lf 1761367)) (node (lf 16443580601) (lf 7231952429390097743908) (lf 16443580601) (lf 16443580601))) (node (node (lf 7822230220957885309060) (lf 1144030862041055299) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772715033) (lf 9371954907919625748556) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305037) (lf 140746883858444) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 8707908139066776682552) (lf 3375389) (lf 3375389))) (node (node (lf 103364630315148) (lf 8265060162915189489688) (lf 103364630315148) (lf 103364630315148)) (node (lf 1728707) (lf 138002669158422) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 792724803814735892) (lf 15638241445) (lf 15638241445)) (lf 3424597))) (node (node (node (lf 4764917767) (lf 963853888912908312) (lf 4764917767) (lf 4764917767)) (node (lf 11068532857727317475340) (lf 1008906378532012072) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323533) (lf 1130534361642156102) (lf 130306155323533) (lf 130306155323533)) (node (lf 1990771) (lf 140749836845088) (lf 1990771) (lf 1990771))) (node (node (lf 2214715401) (lf 1008901980485435427) (lf 2214715401) (lf 2214715401)) (node (lf 101716973740197) (lf 8265096203806836424750) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553951382) (lf 936839991085285384) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089087) (lf 1153049058962374692) (lf 2089087) (lf 2089087))) (node (node (lf 118207768879239) (lf 7895909108658213191704) (lf 118207768879239) (lf 118207768879239)) (node (lf 516157) (lf 1130511267736879112) (lf 516157) (lf 516157)) (node (lf 1827031) (lf 1153022669072302092) (lf 1827031) (lf 1827031)) (node (lf 3457321) (lf 1071971073811923014) (lf 3457321) (lf 3457321))) (node (node (lf 319523) (lf 1008892084880736284) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 13958905883) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798631) (lf 9003056024455457079316) (lf 7986798631) (lf 7986798631)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 7527082315773431414812) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 140754334023716) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 8781478923887937257494) (lf 7449976939) (lf 7449976939))) (node (node (lf 110511187370119) (lf 954852741669879836) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049810471) (lf 8264925065921484406828) (lf 61026049810471) (lf 61026049810471)) (node (lf 15034097868) (lf 1130538762373087342) (lf 15034097868) (lf 15034097868)) (node (lf 16443416757) (lf 17181573152) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801155093) (lf 963877534855512118) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930791) (lf 8265105214304626065460) (lf 34638441930791) (lf 34638441930791)) (node (lf 761931) (lf 1153029265873731592) (lf 761931) (lf 761931)) (node (lf 3285391) (lf 9003074048749571244070) (lf 3285391) (lf 3285391))) (node (node (lf 31337759285257) (lf 8264916047727113371672) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094009373) (lf 1130493675953225742) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 1062927584633028622) (lf 1990885) (lf 1990885)) (lf 3211577))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 7822338307344378200092) (lf 22542605918217) (lf 22542605918217)) (node (lf 936859236700815496) (lf 16846028976) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307900154029) (lf 96768163627040) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1946263563) (lf 109964249595944) (lf 1946263563) (lf 1946263563)) (node (lf 131403384938639) (lf 9371846803936382615596) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726246480931749908) (lf 8559955857719852957704) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781943) (lf 8707610890496253411364) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190661) (lf 954875284275494988) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 7822338331533634011208) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 1153052355618258952) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 1099005864239333480) (lf 3457297) (lf 3457297))) (node (node (lf 101165338640520) (lf 7379517368183718068248) (lf 101165338640520) (lf 101165338640520)) (node (lf 12617973936) (lf 1130533258775068692) (lf 12617973936) (lf 12617973936)) (node (lf 7852597349) (lf 882786895388737556) (lf 7852597349) (lf 7852597349)) (lf 3260743))) (node (node (node (lf 11074183301) (lf 878296495538143256) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 900815587817930792) (lf 11745468587) (lf 11745468587)) (node (lf 12249124496039062568972) (lf 891820483057057819) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140203773452463) (lf 129754184122400) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918820095354028164) (lf 954857689941966892) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1482805) (lf 9371756733043346669614) (lf 1482805) (lf 1482805)) (node (lf 5839052823) (lf 1071931485487104008) (lf 5839052823) (lf 5839052823)) (node (lf 140753999134904) (lf 9002839860469435924516) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 10256777027746147745798) (lf 1144031961552699459) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1405154423445192728) (lf 9371954913417183887446) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14832738461) (lf 8707601870102859120652) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 9076870042139403075640) (lf 3490077) (lf 3490077))) (node (node (lf 990895282651824268) (lf 9371900836136794882072) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97926681115943860034904130) (lf 1130537656955863062) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 828759098391986196) (lf 16443547845) (lf 16443547845)) (lf 3178841))) (node (node (node (lf 11208302727) (lf 1008889885857701912) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292621) (lf 963880277192015912) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 138004280246376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662547) (lf 1062957271447273504) (lf 16443662547) (lf 16443662547))) (node (node (lf 149535728975880) (lf 900827139937992756) (lf 149535728975880) (lf 149535728975880)) (node (lf 103916265447589) (lf 9371954891426951331886) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510272597) (lf 1153012773199069192) (lf 6510272597) (lf 6510272597)) (node (lf 1720444884026638398) (lf 828759099599945766) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12282159239) (lf 783709901133512728) (lf 12282159239) (lf 12282159239)) (node (lf 516139) (lf 1130533257969762312) (lf 516139) (lf 516139)) (node (lf 141302345490641) (lf 1098992667683880972) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440941) (lf 1153051260267364422) (lf 3440941) (lf 3440941))) (node (node (lf 1400995) (lf 6715389547731715719196) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 138004682096672) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1153052356423565332) (lf 15638257863) (lf 15638257863)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3342709) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 9371756723147742019612) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028745) (lf 1130511269750145062) (lf 7047028745) (lf 7047028745)) (node (lf 16040943819) (lf 747687700647411744) (lf 16040943819) (lf 16040943819))) (node (node (lf 109960357789828) (lf 963877533110681628) (lf 109960357789828) (lf 109960357789828)) (node (lf 11142328850567594852390) (lf 7822230229749414133804) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5704933395) (lf 140754334695542) (lf 5704933395) (lf 5704933395)) (node (lf 69826975162423) (lf 1099008059235991584) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 83418980732527781374738436) (lf 918844288233209928) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424633258023) (lf 7822320307239519846454) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765570287955020955674) (lf 1044949471886901256) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3416479) (lf 891813893100847160) (lf 3416479) (lf 3416479))) (node (node (lf 2214797321) (lf 7379481339386699038744) (lf 2214797321) (lf 2214797321)) (node (lf 1548461) (lf 1130531059349127182) (lf 1548461) (lf 1548461)) (node (lf 1990887) (lf 936838891976294414) (lf 1990887) (lf 1990887)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 7896161312436369653788) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249731208) (lf 138005085290612) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1067481769849749676) (lf 114360349671456) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3020136461) (lf 116561319460904) (lf 3020136461) (lf 3020136461)) (node (lf 1071953480082833550) (lf 9371864818334892130348) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121510330671253) (lf 1153002877594271752) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001717) (lf 891809494249029668) (lf 17249001717) (lf 17249001717))) (node (node (lf 117108525670533) (lf 1008918473160097859) (lf 117108525670533) (lf 117108525670533)) (node (lf 828762948696850582) (lf 8265105225299742343240) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510321693) (lf 666609712812425228) (lf 6510321693) (lf 6510321693)) (node (lf 3195157) (lf 140753864360052) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 8264961083723387158552) (lf 1286173) (lf 1286173)) (node (lf 17181376688) (lf 140754333892628) (lf 17181376688) (lf 17181376688)) (node (lf 7315693637) (lf 1098959680723746836) (lf 7315693637) (lf 7315693637)) (lf 3391821))) (node (node (node (lf 1006706695) (lf 900803493190197272) (lf 1006706695) (lf 1006706695)) (node (lf 15772016811) (lf 900818886352863272) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 1130533261996294212) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654017663150) (lf 17181311008) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1171471) (lf 1008900880973791267) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 8264961095818015064110) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 792723703497785352) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089211) (lf 936857585150640164) (lf 2089211) (lf 2089211))) (node (node (lf 10256777044238822162438) (lf 702645107438092312) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416639157) (lf 1130484879457419272) (lf 12416639157) (lf 12416639157)) (node (lf 8523620447) (lf 8781397853597086302220) (lf 8523620447) (lf 8523620447)) (node (lf 3260709) (lf 1044949475913433156) (lf 3260709) (lf 3260709))) (node (node (lf 1818774) (lf 774704900767809564) (lf 1818774) (lf 1818774)) (node (lf 97926681115943859833552900) (lf 137999849668640) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 936849887495389204) (lf 1892455) (lf 1892455)) (lf 3342681))) (node (node (node (lf 13355835527) (lf 89620666974236) (lf 13355835527) (lf 13355835527)) (node (lf 97318390243469) (lf 963882476215304232) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 138005219770486) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16309182643) (lf 140750642249760) (lf 16309182643) (lf 16309182643))) (node (node (lf 82814444134824463330082835) (lf 954870335466537012) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025301) (lf 8264961099116549947444) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510272537) (lf 1062946278210371592) (lf 6510272537) (lf 6510272537)) (node (lf 1153061709118619870) (lf 936849888703348774) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1253401) (lf 918817891967893528) (lf 1253401) (lf 1253401)) (node (lf 11584834534455200006170) (lf 140754333794312) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 140752589668572) (lf 9076861010750892507148) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408175) (lf 140753327751276) (lf 3408175) (lf 3408175))) (node (node (lf 55528894308389) (lf 7895981168451274506268) (lf 55528894308389) (lf 55528894308389)) (node (lf 118210990497927) (lf 17181925408) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 828744798566613014) (lf 16040911015) (lf 16040911015)) (lf 3228003))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 7379481341585722294300) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 1130512369127571492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274537) (lf 792723704437309462) (lf 7047274537) (lf 7047274537))) (node (node (lf 1677795335) (lf 810737553593761820) (lf 1677795335) (lf 1677795335)) (node (lf 130303739076749) (lf 1144030862041055272) (lf 130303739076749) (lf 130303739076749)) (node (lf 1504262753647902734) (lf 1130538761970434152) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7852564533) (lf 1107994367903711264) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161207443) (lf 1008913530995081268) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 7822338320538517733428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510157849) (lf 8560117987306438590472) (lf 6510157849) (lf 6510157849)) (node (lf 17249067233) (lf 936857585284857894) (lf 17249067233) (lf 17249067233))) (node (node (lf 2214797335) (lf 6420241640352802766872) (lf 2214797335) (lf 2214797335)) (node (lf 2056371) (lf 1130512367516958732) (lf 2056371) (lf 2056371)) (node (lf 942181) (lf 738668406630514702) (lf 942181) (lf 942181)) (node (lf 3424565) (lf 9076870070726705397868) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 8264961085922410414108) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 1130534359494672422) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742797) (lf 114360215437344) (lf 7315742797) (lf 7315742797))) (node (node (lf 1006739467) (lf 1144000075715338268) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 7822239236948668891180) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134419) (lf 6789041405042750504968) (lf 14430134419) (lf 14430134419)) (node (lf 17114783987) (lf 140753461166112) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108257235091) (lf 963880277192015939) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104703966975552176150) (lf 8265060179407863906358) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827027) (lf 8707908112678497615880) (lf 1827027) (lf 1827027)) (node (lf 3178761) (lf 140750643134532) (lf 3178761) (lf 3178761))) (node (node (lf 101715094462613) (lf 9371729699350954491928) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309039) (lf 1130494775867523092) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 1062963870799069198) (lf 1925283) (lf 1925283)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 10920724715757726105608) (lf 9371954881531346681884) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13758980235) (lf 138002669436984) (lf 13758980235) (lf 13758980235)) (node (lf 7449960495) (lf 1107976775717404704) (lf 7449960495) (lf 7449960495))) (node (node (lf 112710479093899) (lf 123158389325864) (lf 112710479093899) (lf 112710479093899)) (node (lf 3691421747) (lf 9371909854331165917228) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 747672307484590088) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577798329) (lf 1098975077108449316) (lf 16577798329) (lf 16577798329))) (node (node (lf 7822230220957885309074) (lf 963886881576763476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515577) (lf 9371900864724097204300) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 1062926485121400844) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 1062963873617641528) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663780156267462668) (lf 9371846792941266337816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 1130504671606538262) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 7231862348601457147924) (lf 15906709733) (lf 15906709733)) (lf 3408207))) (node (node (node (lf 2617368583) (lf 954852741401444376) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 1144013269854748712) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 138002669551686) (lf 114912724033677) (lf 114912724033677)) (node (lf 24696963180) (lf 1071957873766367264) (lf 24696963180) (lf 24696963180))) (node (node (lf 95667109314694) (lf 1144021519279570988) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025198314593337380) (lf 8265060175009817395246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 1153011673687425032) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914994659388) (lf 1107999868549251108) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 12282175639) (lf 7379400274593406222360) (lf 12282175639) (lf 12282175639)) (node (lf 1515701) (lf 1130494775062216712) (lf 1515701) (lf 1515701)) (node (lf 17114603743) (lf 936849886958518284) (lf 17114603743) (lf 17114603743)) (node (lf 3260711) (lf 9076897070334237114436) (lf 3260711) (lf 3260711))) (node (node (lf 6509830173) (lf 918820090991149084) (lf 6509830173) (lf 6509830173)) (node (lf 125908377247941) (lf 138001863180320) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 1062963871201722388) (lf 7449927751) (lf 7449927751)) (lf 3490139)))) (node (node (node (node (lf 548871) (lf 3375473) (lf 548871) (lf 548871)) (node (lf 1026919682631049378) (lf 8264925057125391384604) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 40136939708425) (lf 1130534359360454692) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 114361021677590) (lf 15638257865) (lf 15638257865))) (node (node (lf 4899151881) (lf 900827138327379996) (lf 4899151881) (lf 4899151881)) (node (lf 8707709974640019669132) (lf 6641611587432091074604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 1130538762238869612) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662517) (lf 130855843250208) (lf 16443662517) (lf 16443662517))) (node (node (lf 29139004465171) (lf 918841538581725238) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 7896161325630509187124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549291054145536024) (lf 7305793433487435923464) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3195139) (lf 8707908129171172032550) (lf 3195139) (lf 3195139))) (node (node (lf 18143619751945) (lf 7527046284777389129752) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094074925) (lf 1130537656284774412) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 891790796242812942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473719) (lf 1153056760375722092) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 7896107269240841109532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 138001058758712) (lf 128106595131529) (lf 128106595131529)) (node (lf 892973) (lf 1098968476816801824) (lf 892973) (lf 892973))) (node (node (lf 13624270987) (lf 100066497314856) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 7822320301741961707564) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704818709) (lf 666607513789169672) (lf 5704818709) (lf 5704818709)) (node (lf 17114783959) (lf 6789149506826970382372) (lf 17114783959) (lf 17114783959))) (node (node (lf 86321931657349) (lf 1144024269602144328) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957911) (lf 8265105215404137693238) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056403) (lf 9076861008551869251592) (lf 2056403) (lf 2056403)) (node (lf 3326217) (lf 129756332163180) (lf 3326217) (lf 3326217))) (node (node (lf 84122707067016) (lf 7896017195049270280216) (lf 84122707067016) (lf 84122707067016)) (node (lf 17248526521) (lf 1130512368053829652) (lf 17248526521) (lf 17248526521)) (node (lf 8929278100447367282850) (lf 675621310113693716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 89620398538776) (lf 10000375941) (lf 10000375941)) (node (lf 3154468875) (lf 954857684640038952) (lf 3154468875) (lf 3154468875)) (node (lf 59928551661581) (lf 1130537659237564472) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438324271) (lf 108863462883360) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552835717) (lf 810742501865848876) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 7822230230848925761582) (lf 12282388627) (lf 12282388627)) (node (lf 5839151175) (lf 114358336356360) (lf 5839151175) (lf 5839151175)) (node (lf 17248886969) (lf 936849888569131044) (lf 17248886969) (lf 17248886969))) (node (node (lf 1237015) (lf 1144030866671910996) (lf 1237015) (lf 1237015)) (node (lf 31339638497305) (lf 8265105231896812109908) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101304989) (lf 792723703766220812) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 1153049060304551992) (lf 3391773) (lf 3391773))) (node (node (lf 120956816359564) (lf 9371864807339775852568) (lf 120956816359564) (lf 120956816359564)) (node (lf 1613893) (lf 1130531059885998102) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 6789149498030877360148) (lf 16443613413) (lf 16443613413)) (lf 3408215))) (node (node (node (lf 4765048839) (lf 963877532842246168) (lf 4765048839) (lf 4765048839)) (node (lf 11068532865973856059404) (lf 1144014369366392872) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306960629957) (lf 1130537660177088582) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986913395) (lf 891820483057057824) (lf 7986913395) (lf 7986913395))) (node (node (lf 2214699017) (lf 1008901980485607470) (lf 2214699017) (lf 2214699017)) (node (lf 101716973740181) (lf 9371900848231422787630) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108003719927611542) (lf 8560036922513145774088) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1720444884563640414) (lf 9003074047650059616292) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 118209782161559) (lf 8264843990133075312664) (lf 118209782161559) (lf 118209782161559)) (node (lf 499755) (lf 1130512367248523272) (lf 499755) (lf 499755)) (node (lf 2089183) (lf 8707745985290935238668) (lf 2089183) (lf 2089183)) (node (lf 3244331) (lf 140751448621126) (lf 3244331) (lf 3244331))) (node (node (lf 352291) (lf 1144000075715117084) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 16846028832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 9003074038853966594068) (lf 6912794663) (lf 6912794663)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 7822230220953321111580) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 96768163627035) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 1153022669743390742) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187370117) (lf 954848888547205148) (lf 110511187370117) (lf 110511187370117)) (node (lf 34637770711055) (lf 9371729710346070769708) (lf 34637770711055) (lf 34637770711055)) (node (lf 15034097864) (lf 140754334629998) (lf 15034097864) (lf 15034097864)) (node (lf 1103514964915290292) (lf 1071984262045827104) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29139004465157) (lf 1008906378532118582) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772698647) (lf 9371909858729212428340) (lf 31339772698647) (lf 31339772698647)) (node (lf 761883) (lf 936857583271591944) (lf 761883) (lf 761883)) (node (lf 3318163) (lf 9076861025044543668262) (lf 3318163) (lf 3318163))) (node (node (lf 1677893641) (lf 9371720692151699734552) (lf 1677893641) (lf 1677893641)) (node (lf 499757) (lf 1130504671069667342) (lf 499757) (lf 499757)) (node (lf 1876163) (lf 1071934784021987342) (lf 1876163) (lf 1876163)) (lf 3277113))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 7896125283639350624284) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 138004279984232) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307497500845) (lf 828753594659684384) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3020005387) (lf 112163272884264) (lf 3020005387) (lf 3020005387)) (node (lf 792729753094504590) (lf 7822338316140471222316) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 134704470319301) (lf 8707529810309797806088) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577650871) (lf 1153012775078117412) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108257235077) (lf 963882476215304259) (lf 117108257235077) (lf 117108257235077)) (node (lf 100617327796375) (lf 7896161336625625464904) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 1153055654153191432) (lf 6510321749) (lf 6510321749)) (node (lf 3522833) (lf 140753059053672) (lf 3522833) (lf 3522833))) (node (node (lf 101165338624136) (lf 7527091320773662916632) (lf 101165338624136) (lf 101165338624136)) (node (lf 140750106329264) (lf 1130534358286712852) (lf 140750106329264) (lf 140750106329264)) (node (lf 7047258181) (lf 114359141662740) (lf 7047258181) (lf 7047258181)) (lf 3293511))) (node (node (node (lf 13221666949) (lf 783709902542848024) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 963865983540641832) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285601153036) (lf 1130512371275055172) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139654017663206) (lf 130853695766560) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 918828891447050372) (lf 954870334929666092) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638579237) (lf 7527091332868290822190) (lf 31339638579237) (lf 31339638579237)) (node (lf 7986667543) (lf 1107960283042938888) (lf 7986667543) (lf 7986667543)) (node (lf 135256306679992) (lf 1153022670682914852) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10256777044238889312274) (lf 1144031966183538774) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1405154423310975000) (lf 137998775836694) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1826911) (lf 6789149493632830849036) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 1153052358839484472) (lf 3522845) (lf 3522845))) (node (node (lf 14966513807) (lf 8265105198911463276568) (lf 14966513807) (lf 14966513807)) (node (lf 97926090784102505085681668) (lf 1130538756467507222) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 1062946279015677972) (lf 16443547813) (lf 16443547813)) (lf 3211609))) (node (node (node (lf 13355786375) (lf 1008913529116033048) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577771) (lf 1008916274136809512) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 138004548681836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662515) (lf 1071964470836232224) (lf 16443662515) (lf 16443662515))) (node (node (lf 149535728959496) (lf 918833290969448500) (lf 149535728959496) (lf 149535728959496)) (node (lf 103916265447573) (lf 7379517383576880857140) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167561) (lf 828759097586679816) (lf 5839167561) (lf 5839167561)) (node (lf 14093884494345342271550) (lf 1044931881714122790) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14429642887) (lf 810731499300388888) (lf 14429642887) (lf 14429642887)) (node (lf 516123) (lf 1130534357481406472) (lf 516123) (lf 516123)) (node (lf 141302345474257) (lf 140751448145932) (lf 141302345474257) (lf 141302345474257)) (node (lf 3457325) (lf 1062977069367787624) (lf 3457325) (lf 3457325))) (node (node (lf 1466531) (lf 7379472334386467536924) (lf 1466531) (lf 1466531)) (node (lf 5839069255) (lf 135247849324571) (lf 5839069255) (lf 5839069255)) (node (lf 15638257831) (lf 738672804677025814) (lf 15638257831) (lf 15638257831)) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 7379517370382741323804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 1130512369261789222) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 96768029392928) (lf 16040943787) (lf 16040943787))) (node (node (lf 900803497552822404) (lf 1008895937198424092) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11142328842320922066958) (lf 7896017206044386557996) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430150867) (lf 6789032397843495747592) (lf 14430150867) (lf 14430150867)) (node (lf 69826975031351) (lf 1108015258624950304) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 83418980840614172431630340) (lf 954873077803057187) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 7896107283534492270646) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 1062963870396416008) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 114361558761528) (lf 3449251) (lf 3449251))) (node (node (lf 3825475609) (lf 7527055291976643887128) (lf 3825475609) (lf 3825475609)) (node (lf 1548445) (lf 1130533258372415502) (lf 1548445) (lf 1548445)) (node (lf 1892547) (lf 8781397854696597929998) (lf 1892547) (lf 1892547)) (lf 3506491))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 8265096193911231774748) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 138005219508342) (lf 1663051) (lf 1663051)) (node (lf 130307833036972) (lf 1044926379994693664) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 5167620109) (lf 117660831105064) (lf 5167620109) (lf 5167620109)) (node (lf 1071952929991475342) (lf 7896161321232462676012) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470204565) (lf 6124994647185017716744) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896681) (lf 114361021792292) (lf 16577896681) (lf 16577896681))) (node (node (lf 117110136348821) (lf 1008918479804039244) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107986675685277862) (lf 9371909869724328706120) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6241820749) (lf 8559955859918876213260) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 140753998577782) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 9371765728147973521432) (lf 18143888187405) (lf 18143888187405)) (node (lf 565315) (lf 137998775877654) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1107966880112705556) (lf 7315693605) (lf 7315693605)) (lf 3457357))) (node (node (node (lf 1543577607) (lf 900827138058944536) (lf 1543577607) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 918833285130780712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 1130534361507938372) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017630382) (lf 882806686598234144) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 385039) (lf 1008900885470511148) (lf 385039) (lf 385039)) (node (lf 64325255864357) (lf 8265042160611307880494) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 6789140484234552836104) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 1044949473765949476) (lf 2056435) (lf 2056435))) (node (node (lf 10268893331) (lf 6346382606463792283672) (lf 10268893331) (lf 10268893331)) (node (lf 12416639129) (lf 1130485978969063432) (lf 12416639129) (lf 12416639129)) (node (lf 778327) (lf 114361021595660) (lf 778327) (lf 778327)) (node (lf 3309861) (lf 1062963874422947908) (lf 3309861) (lf 3309861))) (node (node (lf 1818766) (lf 783712100156768284) (lf 1818766) (lf 1818766)) (node (lf 117111747322053) (lf 16845766688) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 8560117993903508357140) (lf 7449944167) (lf 7449944167)) (lf 3359067))) (node (node (node (lf 11208417415) (lf 107212853018652) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577765) (lf 1008918473160097832) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449698319) (lf 17181925584) (lf 7449698319) (lf 7449698319)) (node (lf 9224480056519836713138) (lf 114362497417248) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 963869282075697204) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 7822320306140008218676) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839069209) (lf 1098975075229401096) (lf 5839069209) (lf 5839069209)) (node (lf 1153061709118554334) (lf 8560118003799113007142) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 13745439023113) (lf 954846689523728408) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548467) (lf 1130484879725854732) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942032) (lf 1153051256375050252) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440943) (lf 140753461969006) (lf 3440943) (lf 3440943))) (node (node (lf 88255274414894044227608610) (lf 8264916049926136627228) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035945575462789314) (lf 1130494776941264932) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 891795194289324054) (lf 16577781959) (lf 16577781959)) (lf 3260771))))) (node (node (node (node (node (lf 548869) (lf 3309929) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 7527055294175667142684) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 138002669273124) (lf 1646665) (lf 1646665)) (node (lf 7047258153) (lf 936838892513165334) (lf 7047258153) (lf 7047258153))) (node (node (lf 2751537159) (lf 878300893853155356) (lf 2751537159) (lf 2751537159)) (node (lf 6936768500368374268044) (lf 1008923970718318632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1504262754990112782) (lf 140754334580840) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 7852433461) (lf 140750776483872) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161436819) (lf 1144021519816441908) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 7896125296833490157620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549291054145634376) (lf 8707691939896383438856) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2105569) (lf 1044949473900167206) (lf 2105569) (lf 2105569))) (node (node (lf 31337759301641) (lf 6641602569237720039448) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056363) (lf 138002669076492) (lf 2056363) (lf 2056363)) (node (lf 827459) (lf 747675606019473422) (lf 827459) (lf 827459)) (node (lf 3359031) (lf 1153052362329145452) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 9371765730346996776988) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595147913) (lf 1130537658029604902) (lf 128106595147913) (lf 128106595147913)) (node (lf 59930564993069) (lf 1044925280483049504) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9597722763) (lf 1144021518205829148) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221931) (lf 7896026213243641315372) (lf 131403519221931) (lf 131403519221931)) (node (lf 8929188018558074372242) (lf 8707502788712033533960) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 1108019656671526944) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626131) (lf 963880284506996808) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 7896161326730020814902) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827019) (lf 9003056017858387312648) (lf 1827019) (lf 1827019)) (node (lf 3211529) (lf 114362498285638) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462601) (lf 6715425574329711493144) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341879) (lf 138000521658388) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 1098992667818098702) (lf 1990851) (lf 1990851)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 734172511369134104) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786378424328) (lf 810742494416699432) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15772246155) (lf 1130531062167699512) (lf 15772246155) (lf 15772246155)) (node (lf 1040495) (lf 140748628738080) (lf 1040495) (lf 1040495))) (node (node (lf 112711552835723) (lf 139648916504616) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282405043) (lf 9371954890327439704108) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 96766150311944) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248985321) (lf 1107982276363206692) (lf 17248985321) (lf 17248985321))) (node (node (lf 7822230218758660702340) (lf 1008922871206674499) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813353) (lf 8265105227498765598796) (lf 31339772813353) (lf 31339772813353)) (node (lf 761885) (lf 1071933684510359564) (lf 761885) (lf 761885)) (node (lf 3326231) (lf 1071971072872398904) (lf 3326231) (lf 3326231))) (node (node (lf 103914386137229) (lf 7822338305145354944536) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630403) (lf 1130511268676403222) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 936838892378947604) (lf 16443580645) (lf 16443580645)) (lf 3440975))) (node (node (node (lf 4764852231) (lf 954846689523949592) (lf 4764852231) (lf 4764852231)) (node (lf 11068316684945203691532) (lf 900819985864507432) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306960662733) (lf 1130531063107223622) (lf 130306960662733) (lf 130306960662733)) (node (lf 24696963176) (lf 1098979471933243424) (lf 24696963176) (lf 24696963176))) (node (node (lf 1006739465) (lf 918841538044854318) (lf 1006739465) (lf 1006739465)) (node (lf 93091568025198314593337364) (lf 9371864819434403758126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 792724803009429512) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 208914457788476) (lf 140751448342564) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 14429659287) (lf 7526974227183351070744) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 138000521560072) (lf 12416622745) (lf 12416622745)) (node (lf 1843423) (lf 8560117989505461846028) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 1044949476047650886) (lf 3309863) (lf 3309863))) (node (node (lf 6509830169) (lf 954848888546983964) (lf 6509830169) (lf 6509830169)) (node (lf 117111747289221) (lf 108856349032475) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 1098992668220751892) (lf 7449927719) (lf 7449927719)) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 9371729701549977747484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047028807) (lf 1130537657895387172) (lf 7047028807) (lf 7047028807)) (node (lf 15638241481) (lf 1107982275423682582) (lf 15638241481) (lf 15638241481))) (node (node (lf 4899282953) (lf 918820090991370268) (lf 4899282953) (lf 4899282953)) (node (lf 1433647) (lf 6715398563727063498796) (lf 1433647) (lf 1433647)) (node (lf 123159329734856) (lf 140754334613612) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443547861) (lf 134154378182688) (lf 16443547861) (lf 16443547861))) (node (node (lf 29139004497941) (lf 954863182198366262) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 8265096207105371308084) (lf 1499191) (lf 1499191)) (node (lf 1549291054011318296) (lf 936856483759947784) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3219847) (lf 1153049059096592422) (lf 3219847) (lf 3219847))) (node (node (lf 31338296188949) (lf 7822194189957278826520) (lf 31338296188949) (lf 31338296188949)) (node (lf 4094074909) (lf 140754333827084) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 114358739009550) (lf 1892581) (lf 1892581)) (lf 3506487))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 8265042150715703230492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035209) (lf 138001864065092) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 1107975676205760544) (lf 7315497005) (lf 7315497005))) (node (node (lf 909820592747806859) (lf 109962102112296) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 96218744414351) (lf 7896107278036934131756) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852433429) (lf 792714907404632072) (lf 7852433429) (lf 7852433429)) (node (lf 17114783927) (lf 936839992964333604) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516339658901) (lf 954875282128011340) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107859607) (lf 9371909859828724056118) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056395) (lf 1153051256106614792) (lf 2056395) (lf 2056395)) (node (lf 3375377) (lf 130855843790958) (lf 3375377) (lf 3375377))) (node (node (lf 101165338640532) (lf 8264952076524132401176) (lf 101165338640532) (lf 101165338640532)) (node (lf 17248526513) (lf 138002669142036) (lf 17248526513) (lf 17248526513)) (node (lf 1876069) (lf 96766955618324) (lf 1876069) (lf 1876069)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 774708756306296856) (lf 11074117765) (lf 11074117765)) (node (lf 7181033515) (lf 963864884028997672) (lf 7181033515) (lf 7181033515)) (node (lf 12249124504285601153092) (lf 1130538758749208632) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8523735087) (lf 13960085536) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552966797) (lf 900827139401121836) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308953267) (lf 7896017207143898185774) (lf 16308953267) (lf 16308953267)) (node (lf 6376054855) (lf 1044909887320227848) (lf 6376054855) (lf 6376054855)) (node (lf 140753999134952) (lf 8560118002699601379364) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 47830433718291) (lf 1008923970718318659) (lf 47830433718291) (lf 47830433718291)) (node (lf 1405154423445291032) (lf 9371909876321398472788) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14832804045) (lf 6789140486433576091660) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 9076861034940148318264) (lf 3440925) (lf 3440925))) (node (node (lf 120958896808084) (lf 7896161310237346398232) (lf 120958896808084) (lf 120958896808084)) (node (lf 46734412161093) (lf 1130533258909286422) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 8781397857995132813332) (lf 15906676933) (lf 15906676933)) (lf 3424599))) (node (node (node (lf 9597689991) (lf 1008889885857439768) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856010252) (lf 918844280247222312) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886822541) (lf 1130538759688732742) (lf 130305886822541) (lf 130305886822541)) (node (lf 13651122103080490516530) (lf 114362363183136) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 149534520999944) (lf 1008913530592428078) (lf 149534520999944) (lf 149534520999944)) (node (lf 99517816152213) (lf 8265105211006091182126) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553853078) (lf 8707610875103090622472) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1720444884563640382) (lf 9076861023945032040484) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12282159251) (lf 9371648634557661675544) (lf 12282159251) (lf 12282159251)) (node (lf 499739) (lf 138002669043720) (lf 499739) (lf 499739)) (node (lf 1843297) (lf 8707754992490189996044) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 8781713137456840015942) (lf 3375405) (lf 3375405))) (node (node (lf 1351843) (lf 6420241642551826022428) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 138004279394336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 9076861015148939018260) (lf 16040927463) (lf 16040927463)) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3195253) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 7896017197248293535772) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899512329) (lf 138000521805862) (lf 4899512329) (lf 4899512329)) (node (lf 15906726091) (lf 9076861016248450646038) (lf 15906726091) (lf 15906726091))) (node (node (lf 83572078723204) (lf 954870333855924252) (lf 83572078723204) (lf 83572078723204)) (node (lf 61026049777679) (lf 7379508371979579588652) (lf 61026049777679) (lf 61026049777679)) (node (lf 123159329734856) (lf 1130538762775740532) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023543) (lf 1108013059601661984) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 1008913531129298998) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 9371954894725486215220) (lf 65424767508519) (lf 65424767508519)) (node (lf 778315) (lf 8560181037701221892104) (lf 778315) (lf 778315)) (node (lf 3326211) (lf 1153051258119880742) (lf 3326211) (lf 3326211))) (node (node (lf 3825410069) (lf 6641611576436974796824) (lf 3825410069) (lf 3825410069)) (node (lf 499741) (lf 1130512367651176462) (lf 499741) (lf 499741)) (node (lf 1876131) (lf 1107963581577822222) (lf 1876131) (lf 1876131)) (lf 3309881))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 8265060165114212745244) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044945627757707400) (lf 138004548419692) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307833233612) (lf 882796790993436704) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 42334217674763) (lf 116553870016547) (lf 42334217674763) (lf 42334217674763)) (node (lf 1071953480082866342) (lf 7896125292435443646508) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 117112149942421) (lf 8781316786604770230280) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310192311) (lf 828759099465728036) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117110136316053) (lf 963882483530252364) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418967) (lf 8265096218100487585864) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321741) (lf 8707502790911056789516) (lf 6510321741) (lf 6510321741)) (node (lf 3522835) (lf 1108015262517346412) (lf 3522835) (lf 3522835))) (node (node (lf 237595) (lf 7822239225953552613400) (lf 237595) (lf 237595)) (node (lf 17181409464) (lf 1130537656821645332) (lf 17181409464) (lf 17181409464)) (node (lf 7047258149) (lf 1062930883167911956) (lf 7047258149) (lf 7047258149)) (lf 3342663))) (node (node (node (lf 13221798021) (lf 878297595049787416) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 1008901980485435432) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 138002669535300) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1144045712696983726) (lf 134152230699040) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828892453707914) (lf 963864884029186092) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864371) (lf 7822239238048180518958) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003847) (lf 140746615422984) (lf 65426781003847) (lf 65426781003847)) (node (lf 140753999036600) (lf 936856485638996004) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 84023517546404981246148614) (lf 1144037459110920259) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 1130480481410842632) (lf 12416639157) (lf 12416639157)) (node (lf 6510338135) (lf 8560036924712169029644) (lf 6510338135) (lf 6510338135)) (node (lf 3178789) (lf 1153055657374416952) (lf 3178789) (lf 3178789))) (node (node (lf 1228942) (lf 9371909843336049639448) (lf 1228942) (lf 1228942)) (node (lf 97926681079912863791333380) (lf 140754333909014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 140749300727828) (lf 15369543845) (lf 15369543845)) (lf 3277145))) (node (node (node (lf 10134610055) (lf 1143997876692082712) (lf 10134610055) (lf 10134610055)) (node (lf 95119232770189) (lf 1144024264971190312) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 138004682899566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880275) (lf 1098986069003108384) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 918841538447507508) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 7822239241346715402292) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167513) (lf 114361021562888) (lf 5839167513) (lf 5839167513)) (node (lf 141304358887647) (lf 1062946280223637542) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14429905047) (lf 819738698689347608) (lf 14429905047) (lf 14429905047)) (node (lf 417835) (lf 1130537656016338952) (lf 417835) (lf 417835)) (node (lf 1153045214564942032) (lf 8707908114877520871436) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506477) (lf 1099008065410072684) (lf 3506477) (lf 3506477))) (node (node (lf 1351717) (lf 7527046286976412385308) (lf 1351717) (lf 1351717)) (node (lf 5839052807) (lf 138005219033120) (lf 5839052807) (lf 5839052807)) (node (lf 16577847527) (lf 747680004065984534) (lf 16577847527) (lf 16577847527)) (lf 3162467)))) (node (node (node (node (lf 1335431) (lf 3277175) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 7527091322972686172188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147973) (lf 138002669289510) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 828752495148040224) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 109961364447366) (lf 1008892084880957468) (lf 109961364447366) (lf 109961364447366)) (node (lf 11142328850567594852366) (lf 8264952087519248678956) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309199059) (lf 8559919828922833928200) (lf 16309199059) (lf 16309199059)) (node (lf 13798732086116386258998) (lf 140753326932000) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 83418980840616371656237060) (lf 954873077803057219) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93694038668630720082395158) (lf 8265042165009354391606) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810643) (lf 1071971069651173384) (lf 1810643) (lf 1810643)) (node (lf 3482023) (lf 1044936280431722552) (lf 3482023) (lf 3482023))) (node (node (lf 3825410057) (lf 7822203197156533583896) (lf 3825410057) (lf 3825410057)) (node (lf 12685058221) (lf 140754333843470) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 114361021612046) (lf 1892515) (lf 1892515)) (lf 3522875))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 9371900838335818137628) (lf 57728185999397) (lf 57728185999397)) (node (lf 630859) (lf 17181925552) (lf 630859) (lf 630859)) (node (lf 1067481769849749676) (lf 1062940778772611104) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5167751181) (lf 123151745089571) (lf 5167751181) (lf 5167751181)) (node (lf 11879702701) (lf 8265096202707324796972) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364932) (lf 7305586267904576503816) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896633) (lf 1044931881579905060) (lf 16577896633) (lf 16577896633))) (node (node (lf 117110136283269) (lf 1144026463994478659) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986675685277846) (lf 9371954905720602493000) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 761941) (lf 8707529812508821061644) (lf 761941) (lf 761941)) (node (lf 3293461) (lf 1153029269094957112) (lf 3293461) (lf 3293461))) (node (node (lf 85835946946058649289785356) (lf 7822320290746845429784) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 581699) (lf 1130493676490096662) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 140747420729364) (lf 7852564549) (lf 7852564549)) (lf 3490125))) (node (node (node (lf 2617319431) (lf 918823944382414872) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 954862082686615592) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 1130537660042870852) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983726) (lf 114361557778464) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3154239499) (lf 1008900880973979692) (lf 3154239499) (lf 3154239499)) (node (lf 64325255864341) (lf 9371846805035894243374) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 936838891573641224) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056427) (lf 1062963872275464228) (lf 2056427) (lf 2056427))) (node (node (lf 100615582834835) (lf 6420169582758764707864) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515703) (lf 74768938393608) (lf 1515703) (lf 1515703)) (node (lf 8523604055) (lf 1062946278478807052) (lf 8523604055) (lf 8523604055)) (node (lf 3326245) (lf 140751448604740) (lf 3326245) (lf 3326245))) (node (node (lf 14899396750) (lf 810733698323644444) (lf 14899396750) (lf 14899396750)) (node (lf 125907840344261) (lf 101158828113947) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 8707691946493453205524) (lf 7986815079) (lf 7986815079)) (lf 3391835))) (node (node (node (lf 13355901063) (lf 774708756574732316) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511117) (lf 1144026463994478632) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449665551) (lf 1130533264412213352) (lf 7449665551) (lf 7449665551)) (node (lf 2007157) (lf 1044943972181000224) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 963877534721294388) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460773) (lf 7896107282434980642868) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510256201) (lf 140749300629512) (lf 6510256201) (lf 6510256201)) (node (lf 1148555360443678942) (lf 8707691956389057855526) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 31337759301653) (lf 963853888912687128) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 1130494775330652172) (lf 1548459) (lf 1548459)) (node (lf 140752589668560) (lf 1153052355886694412) (lf 140752589668560) (lf 140752589668560)) (node (lf 3457327) (lf 140753864622196) (lf 3457327) (lf 3457327))) (node (node (lf 88255274378863047984037892) (lf 9371720694350722990108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 963880284776317062) (lf 138000521789476) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 114359275880470) (lf 16577781927) (lf 16577781927)) (lf 3342691))))) (node (node (node (node (node (lf 155655) (lf 3342697) (lf 155655) (lf 155655)) (node (lf 125905692565637) (lf 7822203199355556839452) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528773) (lf 1130531060825522212) (lf 4899528773) (lf 4899528773)) (node (lf 7047028777) (lf 828759098526203926) (lf 7047028777) (lf 7047028777))) (node (node (lf 4899020807) (lf 878301993364799516) (lf 4899020807) (lf 4899020807)) (node (lf 8707709976289488486564) (lf 1144031961552699432) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1504262754990080014) (lf 1130534364192292972) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 13724904574675183108148) (lf 127557308317728) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 945853788350218387) (lf 900819991971561526) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002839869819446395028) (lf 8265060178308352278580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549291054145634328) (lf 8781478916191355863048) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3162371) (lf 1062963872409681958) (lf 3162371) (lf 3162371))) (node (node (lf 1677910025) (lf 6715389545532692463640) (lf 1677910025) (lf 1677910025)) (node (lf 137451571396778) (lf 1130531059214909452) (lf 137451571396778) (lf 137451571396778)) (node (lf 827427) (lf 96766552965134) (lf 827427) (lf 827427)) (node (lf 3408183) (lf 9076897092324469669996) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652258) (lf 7527172387765978988572) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107132035269) (lf 1130538757541249062) (lf 128107132035269) (lf 128107132035269)) (node (lf 893029) (lf 1062939679260966944) (lf 893029) (lf 893029))) (node (node (lf 13624254603) (lf 94568939094056) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 8264961094718503436332) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 8781289765007005958152) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 140753998102560) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670547) (lf 1008916280780783688) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730988573316399126) (lf 8265096208204882935862) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056415) (lf 1153049057083326472) (lf 2056415) (lf 2056415)) (node (lf 3260681) (lf 1107994371796418630) (lf 3260681) (lf 3260681))) (node (node (lf 101715094446217) (lf 7379508360984463310872) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341871) (lf 1130504671472320532) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 9076861011850404134926) (lf 1990819) (lf 1990819)) (lf 3260741))) (node (node (node (lf 11074084997) (lf 702645109250031640) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 900814488306286632) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 1130533261190987832) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523735087) (lf 101166881374240) (lf 8523735087) (lf 8523735087))) (node (node (lf 95118293049477) (lf 139651063988264) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 6715425586424339398702) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 828737101985218568) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248985273) (lf 140749300858916) (lf 17248985273) (lf 17248985273))) (node (node (lf 7822230220957683957892) (lf 1008922877850550356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772813337) (lf 9371909871923351961676) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305045) (lf 1107962482066194444) (lf 15101305045) (lf 15101305045)) (node (lf 3408153) (lf 140751448506424) (lf 3408153) (lf 3408153))) (node (node (lf 121506572181645) (lf 7896125281440327368728) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663171) (lf 1130512368188047382) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 9002749779680795328532) (lf 15638241477) (lf 15638241477)) (lf 3457359))) (node (node (node (lf 2617434119) (lf 954870333587488792) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856059428) (lf 963870381587218472) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 121510062301325) (lf 1130533262130511942) (lf 121510062301325) (lf 121510062301325)) (node (lf 24696946792) (lf 1107986671322202144) (lf 24696946792) (lf 24696946792))) (node (node (lf 2214715405) (lf 954870335063883822) (lf 2214715405) (lf 2214715405)) (node (lf 93091568025198314593222676) (lf 7896161322331974303790) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 999917328870719638) (lf 6789149491433807593480) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1711431637323710524) (lf 8707908128071660404772) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 100615582834823) (lf 7822122132363240767512) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515673) (lf 1130504670667014152) (lf 1515673) (lf 1515673)) (node (lf 17114587351) (lf 8707691942095406694412) (lf 17114587351) (lf 17114587351)) (node (lf 3326247) (lf 1062963874557165638) (lf 3326247) (lf 3326247))) (node (node (lf 303139) (lf 963856087935942684) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 138001997414432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798663) (lf 140751448211476) (lf 7986798663) (lf 7986798663)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 1026919682161262724) (lf 7379508363183486566428) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4899528713) (lf 1130538757407031332) (lf 4899528713) (lf 4899528713)) (node (lf 128108541542600) (lf 140749300744214) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 79791760605869319544422404) (lf 918841536836894748) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 25841409253391) (lf 7895990184446622285868) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027423944) (lf 1130537662861443182) (lf 14027423944) (lf 14027423944)) (node (lf 16443547829) (lf 135253889826848) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190542357) (lf 954870335600754742) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 9371900851529957670964) (lf 31339772796967) (lf 31339772796967)) (node (lf 778333) (lf 8560172030501967134728) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 8781713119864653971494) (lf 3260675) (lf 3260675))) (node (node (lf 2214797333) (lf 7895981166252251250712) (lf 2214797333) (lf 2214797333)) (node (lf 499765) (lf 1130485979371716622) (lf 499765) (lf 499765)) (node (lf 1925349) (lf 1044913185855111182) (lf 1925349) (lf 1925349)) (lf 3178809))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 9371846795140289593372) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044949476249747652) (lf 138001998282822) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315497005) (lf 140748494503968) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 109955995164712) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 8265042159511796252716) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 6789068426640514777096) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 8560036937906308562980) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525703317) (lf 954875276826345539) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669479) (lf 9371954895824997842998) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126021967398977738) (lf 9076870015751124008968) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3408145) (lf 1062977067220303976) (lf 3408145) (lf 3408145))) (node (node (lf 828746454143238280) (lf 9371756720948718764056) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17248493745) (lf 1130531059751780372) (lf 17248493745) (lf 17248493745)) (node (lf 7315726437) (lf 828743699054985236) (lf 7315726437) (lf 7315726437)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 774702703288090648) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1008900880973791272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249052438445024641036) (lf 140754334187576) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 140203773485231) (lf 127555160834080) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 774704907278172292) (lf 918841537910636588) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 8264952088618760306734) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7986667591) (lf 1062924286098145288) (lf 7986667591) (lf 7986667591)) (node (lf 1153056760913526968) (lf 8707691955289546227748) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 47832447000599) (lf 1008923977362178134) (lf 47832447000599) (lf 47832447000599)) (node (lf 11511025036863824265240) (lf 9371954912317672259668) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832803997) (lf 936838891842076684) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 1153051259327840312) (lf 3473693) (lf 3473693))) (node (node (lf 120958896808076) (lf 8265096191712208519192) (lf 120958896808076) (lf 120958896808076)) (node (lf 55531042086981) (lf 1130534358420930582) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 9002758786880050085908) (lf 15906676901) (lf 15906676901)) (lf 3490135))) (node (node (node (lf 10134560903) (lf 1008895936929988632) (lf 10134560903) (lf 10134560903)) (node (lf 97318390292645) (lf 954873077803057192) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 140754334302278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577896691) (lf 1044942872669356064) (lf 16577896691) (lf 16577896691))) (node (node (lf 149535728975884) (lf 900818892459933748) (lf 149535728975884) (lf 149535728975884)) (node (lf 134702322573477) (lf 9371909855430677545006) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 8781397851398063046664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563509310) (lf 1153051257985663012) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14429642899) (lf 774702701744554008) (lf 14429642899) (lf 14429642899)) (node (lf 516147) (lf 1130531058946473992) (lf 516147) (lf 516147)) (node (lf 1585320401457348640) (lf 1062963870664851468) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391789) (lf 9076861042636729712710) (lf 3391789) (lf 3391789))) (node (node (lf 1368227) (lf 6641602571436743295004) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 138004547862560) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 1153051256911921172) (lf 16577798375) (lf 16577798375)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3309941) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 8264952078723155656732) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 1130504672680280102) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 1153051257046138902) (lf 15906726059) (lf 15906726059))) (node (node (lf 900803497552822404) (lf 963856087936163868) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11142112669538808283150) (lf 7527082324569524437036) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5839167571) (lf 140754334679156) (lf 5839167571) (lf 5839167571)) (node (lf 69826975260727) (lf 140753058463776) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 83417800140907063963435012) (lf 1144021519950659638) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424767508503) (lf 7527172402059630149686) (lf 65424767508503) (lf 65424767508503)) (node (lf 778267) (lf 1153030365385375752) (lf 778267) (lf 778267)) (node (lf 3350935) (lf 9076870032243798425638) (lf 3350935) (lf 3350935))) (node (node (lf 31338296188937) (lf 6715398552731947221016) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548469) (lf 138002669092878) (lf 1548469) (lf 1548469)) (node (lf 1925351) (lf 792723703900438542) (lf 1925351) (lf 1925351)) (lf 3359035))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 9371864809538799108124) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044949476249747592) (lf 138004682637422) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307833233580) (lf 891803990382395424) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1946263557) (lf 116553870237736) (lf 1946263557) (lf 1946263557)) (node (lf 1071953480082866318) (lf 8265060173910305767468) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 134705007206597) (lf 9002677715489687502856) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372058511608756486326) (lf 882802294994272292) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99516339626117) (lf 1008918477656555596) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 9371900862525073948744) (lf 135801968320663) (lf 135801968320663)) (node (lf 794717) (lf 8781289767206029213708) (lf 794717) (lf 794717)) (node (lf 3178773) (lf 140753327489132) (lf 3178773) (lf 3178773))) (node (node (lf 221203) (lf 7896026202248525037592) (lf 221203) (lf 221203)) (node (lf 17181409456) (lf 1130538756333289492) (lf 17181409456) (lf 17181409456)) (node (lf 7852630117) (lf 1071938082556870676) (lf 7852630117) (lf 7852630117)) (lf 3375437))) (node (node (node (lf 1105927) (lf 810737553325326360) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 819754091852234792) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601103884) (lf 1130531062973005892) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 131407344877742) (lf 135251742343200) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828892453707908) (lf 963877534184423468) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 33538930286629) (lf 7896026214343152943150) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426780905495) (lf 6125057697579801018376) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753864818872) (lf 1153029267752779812) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 10256777044238889312262) (lf 1144037463741677664) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107974297) (lf 1130481580922486792) (lf 101717107974297) (lf 101717107974297)) (node (lf 794719) (lf 8707610877302113878028) (lf 794719) (lf 794719)) (node (lf 3195173) (lf 8560181070686570725444) (lf 3195173) (lf 3195173))) (node (node (lf 14899396750) (lf 9371954879332323426328) (lf 14899396750) (lf 14899396750)) (node (lf 97926681115941660810297348) (lf 137999715434528) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 7231952420594004721684) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293529))) (node (node (node (lf 11208351879) (lf 1144021517937393688) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511141) (lf 954875276826345512) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 138005085552756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 1107993268392067104) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 954862087988478004) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 7896026217641687826484) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510272585) (lf 1044931879700856840) (lf 6510272585) (lf 6510272585)) (node (lf 140204310388959) (lf 140749300875302) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7896026202252887867526) (lf 900803493189976088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417819) (lf 1130538755527983112) (lf 417819) (lf 417819)) (node (lf 123709958095056) (lf 9003074034455920082956) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359023) (lf 1108015264664830060) (lf 3359023) (lf 3359023))) (node (node (lf 29140078370853) (lf 7822194192156302082076) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 17180131355) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 96767089836054) (lf 16040911047) (lf 16040911047)) (lf 3195235)))) (node (node (node (node (lf 1597575) (lf 3309943) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 7822239228152575868956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 1130531060959739942) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 882795691481792544) (lf 1941613) (lf 1941613))) (node (node (lf 109961364447364) (lf 1008913529384468508) (lf 109961364447364) (lf 109961364447364)) (node (lf 11142328850567594819598) (lf 9371756731943835041836) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14295916691) (lf 8707493781512778776584) (lf 14295916691) (lf 14295916691)) (node (lf 13798700558169410289718) (lf 1099009158747635744) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 86321931657363) (lf 954873085252239432) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855654) (lf 7822338321638029361206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810635) (lf 1098992667415445512) (lf 1810635) (lf 1810635)) (node (lf 3514795) (lf 1098979475960266808) (lf 3514795) (lf 3514795))) (node (node (lf 84626873552489231146975240) (lf 7895990173451506008088) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685058205) (lf 1130485979774369812) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 936849887092736014) (lf 1990891) (lf 1990891)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 8265105201110486532124) (lf 57727112224777) (lf 57727112224777)) (node (lf 614411) (lf 1130511270958104632) (lf 614411) (lf 614411)) (node (lf 130307430383788) (lf 1071947978161569824) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 42334217805837) (lf 123156241842216) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879694508) (lf 9371900847131911159852) (lf 11879694508) (lf 11879694508)) (node (lf 990909030104334484) (lf 1153003977105915912) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249001705) (lf 1062946280089419812) (lf 17249001705) (lf 17249001705))) (node (node (lf 6641530511650192507012) (lf 1144026468625399884) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107986675685179542) (lf 7896161338824648720460) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241820701) (lf 96766418747404) (lf 6241820701) (lf 6241820701)) (node (lf 3326229) (lf 1153030368606601272) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736280084) (lf 7896107267041817853976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 1130494776001740822) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 792723704303091732) (lf 7852564517) (lf 7852564517)) (lf 3539277))) (node (node (node (lf 4764803079) (lf 918817891968114712) (lf 4764803079) (lf 4764803079)) (node (lf 24741897609229) (lf 963869282075574312) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 1130538759554515012) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976937) (lf 1044936275599491104) (lf 7449976937) (lf 7449976937))) (node (node (lf 11745222795) (lf 1008913530458210348) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 7822338317239982850094) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 8560027915313891016712) (lf 135804653068487) (lf 135804653068487)) (node (lf 208914994790492) (lf 1071971071530221604) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 118207768879251) (lf 6641530511643681980440) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 137997836353544) (lf 12416639129) (lf 12416639129)) (node (lf 1040479) (lf 140749300662284) (lf 1040479) (lf 1040479)) (node (lf 3162407) (lf 9076861041537218084932) (lf 3162407) (lf 3162407))) (node (node (lf 2214830105) (lf 819740897712603164) (lf 2214830105) (lf 2214830105)) (node (lf 112713432342661) (lf 138001057775648) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 8781478922788425629716) (lf 7047274567) (lf 7047274567)) (lf 3440987))) (node (node (node (lf 13356032135) (lf 878296495806578716) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 963886874261880872) (lf 130304007577741) (lf 130304007577741)) (node (lf 1504262754990112838) (lf 1130534363923857512) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 7852679253) (lf 1062958370958917664) (lf 7852679253) (lf 7852679253))) (node (node (lf 14161191059) (lf 1008905283517022260) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 8265042163909842763828) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510256153) (lf 7305739390291907379208) (lf 6510256153) (lf 6510256153)) (node (lf 17249067233) (lf 8781478932684030279718) (lf 17249067233) (lf 17249067233))) (node (node (lf 1677910037) (lf 1008889885857480728) (lf 1677910037) (lf 1677910037)) (node (lf 2056381) (lf 138000521592844) (lf 2056381) (lf 2056381)) (node (lf 140752589652176) (lf 666610812324053006) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375413) (lf 140753998839926) (lf 3375413) (lf 3375413))) (node (node (lf 88255274414891845003001860) (lf 6641611578635998052380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035937878814244998) (lf 1130504672546062372) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 1071939182068498454) (lf 15503777959) (lf 15503777959)) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p37204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9a004c05b00ba017c02c8083010a03ac0048d8b1bf6392c71b8057054e07bc5f38d830bfa17e474086fd044936262da81fc8dfb074c0b186fd12e219344c04d8380ae36060f78228801303ac02d805d00ae0f140048df50bfe100c2b481d8810f07bc6c14009878a03ac02e805900ae00240438e4d1c7236142ff8d89203d021e00480eb010a020c043805d00b2015c6c08d85203638fc2fb903b207e106c71a4d859b1e36141558e3e9b1f0aa41538d929b03361c7188e5305624022004c0eb00ba016402b80091c9a363471c8d7f854e1cf60f785ff0451002607580850106021c02e805900ae1cf40048d811afe40226c0d0531c7535fe0f785ff054e363c2108d7f2111002639e83c51b0203ac0428083010e017402b8009203640ec71a841b07fa05d40b289b0a037015c804d01f0bfe0f146c4c1750805002639e80eb010a020c043805d00b2002481c4d83865a08aa004c2a70bfe015c004903e9aff41f4115400983de106c6c48009203641246c1844b1afe3644028827b0b9e083239ec3c501d60214041808700ba017c02b8e310bfe414c201903f1c9e132420d85db1c92002482590091c36129c2548dad1caa03ec02882ff028a41cc0b590288e271c4c39e5093896612dc297509183de17cc114508f894e0fb2846c69f0b061822825c00b0002412a845c6910da542261e284210be21002843c2c5067542160298144a107014c25d8144a10341643c847d5904a1ffa388c7110faa1422833c0070002419c1a7507f81f605da83ec16b12ed41ee36c86fca0f3200c82ac8090f253606075805b00ba016402b830d20f241546c08df51bee0a9c80f5079861a03ac02e805f00b2015c6c58e4b1c6e41d6153906383de089282ac0eb010a020c043805d00b2015c1e290751c7236147188bd920c6038c0e98011015640ec71a841b207e0ff42c684dd07d6117c297503b80ae414c71d83c5207638fc2fb840309c641542ee8e42a0c741d402e80eb00ae38e402c8d8520a638ec71880850106021c1558e3f207340ec81c841b20c6197c71e503b80ae414c71d85db078a4154201858d0b2e17ec721903b0892112c0048e3d1c3241de13d8638a0ab015c8298e3b0b66132427190551c8541d6186805703de4052839c5ff078a03ac0428083010e016402b8d870562414c2018e531c9e132427185b30bb6395c82ad03b0892415430450718ada1242837c3c303da0154015506d88c21242835c49b0a5d41a617782fd070d419e08d87390f21419620e905088d7173423583eea0c71184247505fa0be1822801c0070002400a39cc8270e7141863898816a0bf4164400505d8baa01541f5505b8fce1ea2804c4ab000e000480450038236400c2845059904e1d5a82bc4c90a114156401871109221f542b6850aa0a71084828c5f1207d413e25589bc8ebb03f41c340098bb616cc00480012036182405e880703fa1c5e38b875c8e7f1c5c39f504989564122826c2a1070d412600580010b66176c824504b8b6641263048ffd07ad402628490090fa6209c05d87390231411e284900507ad411640487d4a08714bc1bf81d0a0830f141fe503f878a0ffa81ec5f70bfe0ad281bc3c5206d3ed62ac8645090e1bc43e3cfb50f8d40ee2ee9000a073362472482a71c6940de2ff83fea06b17f4115503383de08b2818c48b0aed40be1d08f8ca05b04e4093802aa057048c099802aa053392c80f8e309f1b153c7c650278a9a12fa812c3c50805408e3e7856ea0430f142ff8402a03f07bc2ff822ca03b126c262501b8bb640023e0c8390f8140663d3873b90121cea801d0030e71405e41387a4a02b17fc11550138e961faa38ec71d0f8d1dbe416876e8f9f3e8c3f5471b8e361f323c6c7cf0fe21e32808c551201f0e6c0e7500d8f521f9c3ad500b87323f4a804c00b00020f4c803c509200b1e94801c8270fa53e562a88f949f2f162c7cb87a2a003002c00085b307aa3ffe3048ffd8f4a209c4004ffb811233627fccfed1fef184c31b4837906e198a7fac783104620ba7f9c5f50ca53fc612882b49fdf16642cf86529fdb16342c786529fd71c7c4194fe9815e187c7e94fe78c8a1bac7f2c665106f20dc41c880a9fc719147ef4fe1827a0f942634fdf9f8a18ac4188663101f1c744074fc587223f127eecfa110511bae2af86450dd53f6e1cc83b09fb30d847cd4fd78192073a7eac1f103e60e1a7e9c25105113f4606c81da9f9f110c297474b905a1d2a3c0c82d0f013f361e383c90a5d3e967d286669f97042433e84c09f9301f41ff4fc78c5609aa7e2c5451f3b18ac372482b858a1c86128839d070d1c660da8545037d143e1c9862b0cc6202c40687210e321f0441586e50a1e3e727e1c39f025a07327e0c1cf03960e7c0a24fbf8a8a1b8a7dec13503653eee0b181d89f7317441f647f58eaa196e412875e8cb319642cb865a8e131c243fa858a9f6f3ec43784fb5902220fa0b3c16703613ece14e8fb1907e1df6408877c9f5f0a74405877790721dda7d6c0fb00553eae06582889f53126c2604fa78cc61b947d2c80d1f4720b44154fa1907220da7cfc837107e1c8438e88290f8e1b947cec51109093e6e1cb83b09f330e741434f97904a1fd27cac0cd0ea30e840e7471f8e3e1d427c9c1b5017207047c8c0ef0e9620b43974f8f8aae15ba7c6c12f0399) (ReplayFast.packedGroup 6 0x428e02e8059238e3ab282bd1591db2472c8c5808f0e521f9c3b290571dc6430c8518eaca18707a486150a3a2b23b648c591cb011e1ca43f387950be207bc115830d06a1415e395879f0fb21c9441387a523961aec770905722aa428a8acd1591d7546e66cc80e51a9d45668cf8ead239a459c2f5819d00be301405291c1011e00b40018035006246e476a8dc51c0a0f0c07d9158a33b0c54189919d1dc5473e3d284ab104e1f4c2864f978c223e5a8e6cd4f01d6388a8e5c5f1078a00d48ca51c981ca3aec8e3cd99238b0a9c84851c386560e1a8e0c1e90e521f9c3b2821b237f0a340715171a2e21eca8decebb21220a9c8b351bb88da0faa8dcc19d0bd601742689142a36f0a8c13980a904b5117622e852ea36b017c8c351b3883a183a8d8c4c9080546be3cf88208fef209c3fb858aa35b1f9c40f506183de08aa3d4d0610f5142a63598402a147171c76a50578be2415c20e8ed5077600d48545057878a10048519056a3573b843628ee4a147129c85151a983d20174861c5e92185469e3098638a34b0cbc11551a3877600d41eb51a18c26195a83fc1a320fd467e8c09090a33b138c702519b9d9646663658ee4a14712a42568ed5214637128cbc259070d465676a841d07fd42d685a87a48d4307140a3469d8d42162434e5193806a45528c0d181054e464676f847d1b31463e0f485eb043946362f98086a317065c711518986be25f28c2d1851dc5461e1de85e7099e0fda8c2c6bf1dc9460615490909e07388c781918119ba01cc2068ed8a30303a42088d9900f23b62781c05723023374039807100da3ab47818d991d76461411b8ecb075e3b928c2d0fb104a460e3ff8608a303388c76e80e91b323aec03a865f1dbe3b9415586f503b145fe2b581d8a2fb0c6c3608ee2a1f707a487d517b900a18228bcd039226145de2f08313226242cc8b5517584fa09c41c3517385f205128b8c7e70ec945be13f80d3089211b476a803507a945b600780190b5e3b742d9827f1daa11b4069516b8b5e18228b4c07522cf36640748e22a2cb17d435b859f0cb9458e84d87fea2c311f476f515f8332388a8aece2322b700c46e280fb006a3b541e19145005a30140748ebb1b3202948acc02b03e607c41c3915784fa07148845155877616f4854c4a907ad13b61e2841f215113ae275852309d9454e03f9036a2a3126c274514f8cde17442d5514d89560f5a8a0d13f228205527dcc3c31f71452e02d81550006023a8a4c1811c45451e18d9130a28b00cc0178d4ea2870ef41fb81512283449c3d849bf830e13444df513f8bce135c1fb513da232017c89dc8052273023c89bc7e70e5144d62fd8073080144ce02190eea08f079c823513183d244b2897c28d0cb142de0f48235043642dc047512d8bc2019c10e512b878a0fea0bec1e901ee05f4189821d02aa44a63b1912790121d0a185c07907fd0c1e185837b060d405603f9014a24b010c04a801901a5448e0ce81931b5d448689091231c4a08ec72f5123847e090470e5121999a331c11e8cc09bf307b402682089b5737e46d781891b5537e60ca817f1bf1447e07d813e8c7f00840618fc08c7718fc2c7863aa23b150405e90090c5e09ac88dc8310ee720443b951198bbe182288bcee50d723b8288ac6b91dc9444e2ea8210a223098c54c44b5896a14ba887c6450a1d443629b9102a21719247ef5109814a033a883c56503b5441605e8d6ea20718ac7d351018a7a18ac87fc6451f4d43f62e6846d0c7d43ee3af80db043543e63dc882d0f853ede7db829ca1ef1e7c4034f038bbe178478141fd83ce00e413181fca1eb03ec0a250f382760c12878c0a501c543be05280d2a1db076c07d80a5005543ae7ea83870cee0b3a874c527070d439e7958f2d0cbe3ca2868c51b21a1435609390d4a1cb17f411650e38e0a15f2870c6471c95437e0718253014a0a2a86ec38f1c9515fe1e185470a920fba2bec57f0a3615f2421c8430f3b0de43d0879ca1b715a427250d98642435e41e878990461e2286ac54f0399434e1e185d520de049c1f750d181c6076a867c5650aed433605280d0a197127433d50c98f5e20564138814a18f0bac09f50c583e2094c01550c3862a0872860c28d0cad42fe00e85aaa17b0ef403583f6a1770b141c350b983de17e42d550b78cb61c8a37ac6f50cb11d5e3ab90b5904e1c92859c65b0ffd42c63d688250e4542be12882b2a15b312c16c8bb4a15720bc3e4c8230f9142a602483eca14f16ac36d86750a5d42964f081e314e5428e02983eca143079c8068200a13f14dc36f509d87760f5284dc8250f59426670d8e4f046638c284bc31514c942560f381fca11301bc04b507d81d6356a839c38f0dc1412636d9048a097063c25589cea09319c4297504785b216d401e81fea07716cc2098608a0730d3c3af88250f1d40a607d814081af15ac37d40d581aa004406b501b8db21a8c38086f8a0130e4c31786e48293158c0a4445784a20af415b445188a2144422b4e4b8a8218a47d341498db21c0c37d41438286004c0a4409f83da011c2e982f7041d027604f800f013938de037809c8e1b014c1f4470b801a1c34385445b814e116c0694d8380fa360a6fac56f0de2363e7d087e89b170af47ed400b801600048234d83878a138c2fd84028dfb171c1f340858b92183a041c509208a)) (q (ReplayFast.packedGroup 6 0x1af40438ee11d5a16c42f08edb80ba182476d91f48807064c01883fb227a16c48f1400599ba0fec702805b23123ab40028ee309a60c6c8fd40059c0a33740c3892500b646247569205011e4514016800507f617848ad8801104e1e9478183fb1c0a45bc2fd91891d5a178466e805b030e44ec76a83c3080545be1fd860122dd48161fd85e10e561ca43cf87e7100e1d9430491470b623b8c8f1c6bd1dc1462666e8187124a0fec300918922df3b6421b84d114e145761de91e2924b33741fd8ecb033a2494902807d22de3ab42f0805d240e4574771520799ba01740ce90c3062a47fa8aed15b100a1f9c394915ca27700d489d903aa0cf3014253906705ba424c77050fd84fe43f2902ccdd1d9606741fd8e0500b645bc75683130b0a47fe3af88250f1e0d428a5c4d3229547868a28ebb19ba388c0748d9923230a9c878516f924a12e603f9020896b12e425a515b87f64784304492599ba3b2c0ce83fb0c023b6421b805f23fe38144928ee322de3ab48c8908f811e388c8ad80e900ea3662492c05f07f6177c0ce9187099e1ecc3d689250fce209440287230fa2182481d808f0a1216b476a802d211d45be76c916f1d7547fe66e8ed9033a13448ff514b862e0614846879f229542362ee908ca40712bc1ebc3bb07ad48060f4821c8b0b07a42f08584a36f185c8db51ff87f6177c1de8cdd00be0fdc3d688250e46023c0019142a3fb0cb403d916da2da08928c8c1e907f6177c39587290f3e1f9c403876504360a348b58edd0c923b7c2fa91a0a2df45b4872c07b03de0cdc872516d854e0aa48c84f039d7633741fd801922da45bc78151fb8bc207a410e87670f3e42364038821211947de1fd841903de40548d2830d23ee38143cf818722971cac3a2914aa3f3201c30485b123e147de410880707f60c341978ee30bba4232841d03b0c123b542d88ee105f2420a8d2c1ef234946260f79015065e3b8c2699188a3eb00c48f9c193011d47c677086c71dc945768ae808ea3c713441fb51e18b62445a3efc05d23c207bc75647cd8a321f3441187dea3c3017402d8ead1c0a46961969014a2c301e481250f78b6244627e4c5fd2349185630a852e9db743dc3954581a16a023a1fdd1610b02101476d85f1078a3f241fd8edb0d923b843618ee30cd647842f491610b02101403384d306361a7c410879f0e8a47bc6e291e319ba01cc8c051e39db645842f88581080a10548f151ef81ee05fc0aa5181834e46028f6c405207d3f267e48e04a3d70f1403e84e30801478676d91610be20f142c0840523c23ab28f4c06702f9479e2a684c0a3cb17c426dc3c509b50fee8b08edb0be2160420283c507f6136e03983fe87f747947568ecb22c20f142c084051db6337402e823523ce003c03e8e0506260fec77185e909a610548d7817d1daa3b846e285c707db12ec1f643fba3ce00740078cdd1db645842f883c50b02101460284151daa171c1f683eb0a9a0fec26d84df0d4a14bc22085aa87f745841e28edb0b0210141fd51af846a01742f491aea3cf45842c0840520a23b6a8f2cedb22c217c41e28581080a478603f83fea3bf17b430751619db2477c8f08cdd00da366476d91611db216042028edb080e478e76a85c70c1d478676c840f0b01477e76c8581080a103c2038cdd1daa47760248098a2c317b48b051c18b7a12bc3435199846a0c5481c90c28f2f20e43cb83788b0316048cc807319ba01e48b343fb8be20fea8cccedb0b0246648e051db832612b428451d98c36195a8e0ced9077a015c76591d900de01c47028ead062617ac0c491c0a3b33b2c76c805719ba476475691d322d238128e9c4d123a5476666e91d780ee459a8eac59f0cad474e1de91d2a283135c18b9140a3a708d42f5919523a30c4c8c75181808a025a2c0c58119ba3b6c8c091cd878a17c421283fea39707bc80a51afa18619ac34f91af0ecd46ae359833ea30b068404d51819db646648c044c7808a0252261c4c30a3a131a8c0d1811db145660359158a3033b2c8c08ead230a17ac03584cf062a46ac8c3518183de17cc11491811d7546ae3d987e7103e1a7c33591aaa39303dc25581550a12471e3a2879f0fb1470626883f70f6220243a18156a37b1acc27551bb9b8a46b60c78e22a33f060c7114119807603dc25581bb02311bde37b81daa3370f0c1f65195a2e20fda8c5c54f0395428e1cd81c8a0af0ce41bd83b08b0f00fc25580f707ae05543d18583904a1d022c0cedb20ae160c1e285f10b02462c76586c91dc216f48ca45818b0617c482b85ad0b021b2477085bd23663b522c0cecb1c46160c8e585f1078a415c2c3858101d2366475d90a3238a3ab411a808f0e521f9c3b290c3043a3b8c8ce86bb08023b8420e85bd1da943ee2c385810b0b0c4c10e4583a2be466476c8ecb0b06353c8a2919a8b073b2c76c805f20ae160c7028e2301d2456c6cc8ebb238a43ea2c1c5ad0b0a1604268858307ee3b8c3d686bb104a3b843e885b70b7a142476e8ed5094e0f0c027846d07dd466e8e48ebb21f73ab411a90faa27f0f0c02791ba8b0716142c1858109ae44fc18b87b3235a1a7a179c2a3070d0bae17982eb070d43ee82b858121f6467c7565159a30e45c486150fb80be023c391882521f636648e080a52399415e8cc90571d9608d48de8eaca0af3aec85190572335) (q (ReplayFast.packedGroup 6 0x423e03987d58bee40fa0bec17d237643f47028005008a01bc847475f8bbe1d7c3ea9118a1fb467c0be479b8fe21e6a847c17d1dcb05e404a46b585a20512116c071045911ae3cf876684570a34374864d0cb23b7a0bec17d07f63b642ef83bd000a103423581a703423b2c70284d107ee1ecc3f3876504563ab42c2c2370b0908ae002807103de0fec76c85df077a10340be846b0342381426883f70f6220243a18ee50bfa1ad41154ee5800a0fec76c840d02fa11ac0d08e0509a2177c1de83f70f6220243a181a71d963b8c18b815688d7423c1fd8ed9081a177c1de846b21fa381426883f70f6220243a1815722fa3b9287ec00502fa0114770c06f01293b7628e84e488d7423c1fd8ed9081a177c1de8ecb046e11ac70284d1232a1612235cecb1db20fec206908f046e00140be80450bbe01bc07d8ebb0ebe20943ff903b21ee45ac76a8ee11dba0f0c87e84bb08d61eb67e090288ebf07a41de875f0f5a08741fb830d216713240bb508f9d5a001403884c702f91d06194838687ab00ec05e83d482fb3b640be8dc50e823b8c602c6c11dc91d063a083fa8f2705dc01080e28e83103426791870f5a20943e88509095a47c2236c56720f505f676c817d1d5a0fec7658237081a37142368ee121ee0b7437bc8030cd320243c9835288db0fec206823722b24454771417d9db20fec765840d1b8a177c1de800503de01c40be8e0501ee13443a083f71dc61ec42fe908e82fb001403881ef1db205f41fd840d1b8a177c60287df1d763b8c26791870f661eb43f38825103e1f4428484a7095a12ac7728ee11daa17441e1804907de1bdc186833302ba1a7c015866908da0afc1d69035a18a0e1a236c443078607bc11182a905420a9c2d580ad08da187237bc0051d7601c40f7916d1db105f67658dc507f6177c81a8ead046e1bdc70284d102f91bde1fd840d1d9640d4756823722b23b8c37b88250ffe43dc88b46f7800a01bc0f483fb0bbe0ef43af87ad043a086c1fb830d051a13240bb80210dee038c6cc46f781b211f476f86f722c942362fa86130b5540d61fd840d1b8a177c1de800503de01c481a8ee30bfa423470284d107ee1ec4847c8090e8647bc186822aa11b371481a8ee3000a01c43ef5083807e40ec7fe8402a06b0fec20684cf230e1eb441287d10a1212ac76a800500923f2603880949beb15646fa4f03846e430c66ed0b30c1126fe04a89258022038a3efc1ef066e40d23a0c3bd2281138e38587ae800b0fec66e800504823b2c271805f0fbe3b62271c3fb19ba001411c8ead03de09047658ebb09c6469403f85ff202a38141168229061a3b8c1548edf09a6061c31fc1570c7e1d12394d1c702a918fe3cf864510421a72271c3fb1db2337400282391d5a07bc1208ecb1d76138c8fe8e0489c733748a483fb1db2177c1de8cdd0822138c26483f70f5e209c3d2863f19ba0fec0028ed90bbe0ef420884e309920fdc3d888090e8608e47568ebb22ce13240f782a7044a1ad618681568c7f0fec66e800504723ab400780771e0646e2271c3fb19ba3b6400282391d5a07bc1208ecb1d7647f41fd8cdd000a08e475691d71c0a0fec66e8ed90822001411c8ead03de09047658ebb0c0210dc4df835f044a0a9c0ea445d83de08ac114832920990fb62a8863e845b07bc7e4400599ba0fec20c8cdd09c63ab402e83fb09c63ab42f083ed078a001466e89251b8a08b470284dd09c21ad476a845d100a1f9c394915f211d1ad61fd915f227508b666e822d09c63ab41fd85e11d76061c89d8ed50e8218248b585b11dba3b8487e91450d6a023a3a0ccdd000a061c26487ff100a20943f387410e52023c0018150924b3374002822d099247d4395879f0fb2476c8f846b58e521f9c3b291470d7a3b8a271c3ed045a001426491f719b9100e1dd85b322990fb600284c919ba0fec3008ed9086e0ef42ef805f07ee1ecc3d687e7104a201439190f723ea3b846e29119207616b476a83c300a60fb2116c0051d763374765840309c6015c02e805b00b23ab47028d9903de17fc15381750459138e7658403078a33740ce83fb000a249435a84dd09c6138477185dd22763b5422e88050fce1ca4847445d80a60fec602860922d616b42d88edd1dc212ec1f7846b08b91ad6765840307f6001466e8e0522963b8c35a83f900fe3ab48ce86b314c91ad600283fb1d96100c66e8e0522963b8c84185fb1d7642348ad85db0bc23b7c75682a9045a1ad432c508d87f63374702819d0ffe201441287e70ebe1ca42c2808f23c23ab2841cecb03de3ab48ce86b311552496765840319ba0fec00284c91b8a47d439587290f3e1f9c3b2892509c63b8c861908d1d5a0c348e54925800a132466e8ecb033a37148fa8723104a1d0470280f702a1100e66e819d07f6001426486011db210dc1de85df00be0fdc89d87b30f5a3b543f38825100a1c8c304916b011e16b476e913f2289001666e83fb124a00142018ee30bba45a40d180fb231201f48d2907f1d5a0c340f4805d043a1d9c3cf8807210546261fd84031dc6180476c843722df133c538516988063b8c002892519ba37148b48ed9234a3ab402e8cdd08063b8c6e283fb0bba24948fa872b0f3e47e28b4c05f230e42c48fa4403800a249466e8331080637148b4907e880724940028cdd07f6100c76c85fb00fa) (ReplayFast.packedGroup 6 0x1a4425e516d8bda46828b4c4ab02fe14228b3c28d057d457e146915b84ba0afa8a7d0450f6138868c384cf1c410cae19581768b0b019c2c2514da39e1e828a5c547097d452635c8ec6a28b15ac0ed51438b6618228a0d00507a144fe3ff9118a27b16cc10e513ba02e200481d5135861a05da898c129020d44b62d88608a25316f41eb511d89a63b1288bc0490b8e0faa88ac39b039938863d890450a1537ce6f98e20a2270b1c08350fb80e2026287bc2cb020d434e36484c09f273e4c75a50cb8a9a12fc2948470a18f01c478150b787d60fa42e884c09be713446f94fb989763ee2841c07320813b860398ee0a0cf17cc307505d8ad60772823c443015940de601852e801b449c006501f8b86183a337c6d70cde1b5280ac5ed0c1e1bfc7f64fe190763e8c7e24fd78e0a0ee27e3c6ff0af93efe18686b69f273af411b8ea89e070aa4771c5f91b0110062ff84009dc317c4200458782fe161a76cc06922853b5602e90b69d97104489e4ebb87223e4a1eac3bb07a93ab62f08f029b1301748cc4119831e046241cc06b23a520b611b9176904b0e4c88e482380aa434a40ec3931f8d08ae1e1822a903701dc04c481380860252408c06d0129202620690f68ffb0c548d747fb80ce43ea3fcc3c3229d1fc603591d08fdf03f486347e783ce36223f2c54d1fc106fe0da81be8fc715447eb41fb83ce07ea100c1e7040107fe0f381fe838306d40e041c3836a070a0dec1b503790f461dd83d087a70eec1e943d987760f6210fc1e9043d08660f4821887ef0ef41fb421b83d2086a3d0c413222903e63d080f88ea71e843a947338f421cca39ac7f10e691ef63f887ee8f3f1fc43de47158f3e1c52395c79f0e551f5e3f387d68f671f9c3d947bb90221eea3b4c8110ed11cc640887308f07208c3c1470f905a1c3a1bcc82d06f11ee641687b88ed720e43b5478590721e123f0c8091039093e40d824e8e0f2094383466d902619b22c5c7fd0b151f763fd858a8fb71fe42c545198fca14623ccc7e10a311dae3ed85188e6b1f8c28c470f8fba14621bcc79906f1093e3b5824e81f31cd407c400d8e1e0032383c70700191c5638a800c9c47167c31b4e0580d6463a6e2c40f23690c2e1e2830a9b3307b488945bb8db6432a0fec5bb03f9353e11e90468e1b0f0c38646fd87861bf2043c07b010d30162f980848cf71b6c33d425b83e2096a37cc6d90df11bee36c86fa844f07bc1134447878e111a108c1ed0421083e0f6820e841707b4105420d83da08321f4c3c307d10fbe1e183ee8c3b1b7430e4401878a1002167c1f3059d12961e484a4841307b410447df872a3efa1f5c3c307d50f9e1e183e68ecf01ec3ef47458bf647aa3a1c07b231918fe0f891b689db01dc8e240d78db2035a270c07f203d0ff61e1905c87f7129c286422b88c60faa114c381067505f6015859b0451001627083fd000a08ac037817d07f6180404a8049085d13860be80051c6e08aa112c49b09c905f61fe8ed902fa01ac756822b000a01946cc806f0e8607bc0b1822487ff056c01543fd845600141fe817900de46b43a243fd8ece0014115806f206e1d9c1fe8d4f1d950ff61158767000a01bc1fd8ead0bc208dc6028e051d5a1d9c1e28005045601bc1fe919d07f608dc31f822b000a06846e28767078a01bc1fe815f07fe16342ce84e1009213b41f5802b0886419a702cead0ece0f14002822b00de0ff48ce83fb046e360c77191ff2185353e002822b034a01bc1fd809b230201240218dc51daa353c2558e23082606ec4de918b12c5301604b8049008a3b546e288278826420a31fced5082618fa410c1a51c6d1d9e00287670456201e03780450f4b068404a4767800a1d9c75685ff07f6107c76a8405078a08ac0378dc5095644543d288270fa6445a3b3c005083e3b542028767000a0114115863f1dc108762f081e919ba08723b3c40507f6001420f8ed50bc2371484182371d960d743b347d981f645ca3b3c63f07f60014115806f095644543d288270fa602542848013216518fe1fd85e1045600140d081a51b8a3b2c11b9082845700141158e050c7e01843b38d988d3b01c40f782a7045118fe34e8005045601c40be863f0bfe47b234ece050d3a01846cc822b000a1d9e0f7807100d23b642ff874304511a76702919f1c0a0014115822d1dc6134c0f7817d202a0c34038869d0ece101420f8ed523921d162638dc48e870a9c75d469d845600140f7817d202a0c3403885ff045a3b8c70284d307f6069c6e288071daa107c81f422b9c0a467c6028e051d5a019c1fd85e103d21f6477184d302ae1d0c3a288090f3e1d8c410821f04561a72602ce051d5a0c6c77187d9980a1f62854c07320491e6e28c83790f361f8a76fc06703d247bc894912c8807104c201476782fa1d9c002807307f6460404d8dc500923b54403c3bb0b66104c2c347d99c0a3ab4033817d07f63b2c31f823706261014898876310121d0c0c481570ecf0f1476f80048c7f38140be83c5000a0fec76581890c7e3ab40f485e1046e0c4c89687670f3e1f64403903b0c123b542d6841f09da129c2848edf8992134c89a8ee28c7f3aec0f7817d0bfe0014039822905523b7c80a830d1c0a3b2c0c490a91dc6134c31f50a983de05f42ff800500e640541e290a8a22f46c42845115807e100a87ec021019d)))) (q (q (ReplayFast.packedGroup 6 0x183c7b78eed0b5a17148e58f87061a0b6c0ff9081a1020d3a90ec00d1a56017402c8f1309da369a90dc5e5043548660068d2b03323a6a90bc00d1a5600cc3b29137011e101442192171edd210e0068d2b1086102c0278f5ea42f003469585f1061647e46d35215801a34ac909c1971d35484619f831314c935fe1d78f8a85033e0c0068d2b19160a040078d7f1f0248446bc804d1dda08c411d8f131e6a3d342f983a908b948460068d2b241f03ac74d520988420c2a901c00d032634aa6bfc00f002200346958239047e3c4c79a8eed009a35e46bf8f6f08fa369c15380e29aff00346958d7f24110ca69018f8685033e0c14083291af148362f8860ea4170bd40c98deca40b0034695818502f63d3417a8deca3fb09dc22e858d041e47f41064329801a34ac1948f6f240a48260728da684ef09dc1788208a40f10741f55205801a34ac6bf8f811e6a13b478982351e9a40663658f8a9aff01e40068d2b04723c4c6bf8f34865300346958c8b08fa369c9028f810472090411f8f131e9a3cd47768077054e418c6c083290b1a083c10682f1203148160068d2b19163cd42768f13046208d47768f4d0b92083c10691ff84ee47f613791fb85d20e1a8fcc0e91d35210e0068d2b080a102c4214281801a34ac1408eed04623c4c79a823f1f0213b411d8f4d0e8607528fbc00d1a5606060c08e9a8503003469591f91e9a0a04789823923ed47e60068d2b048247de79a8f8123e309e48e3428199160a0479a51ed88fa369a140c28104f208346fc858d0b1e0ba422e904d003247ae12d838685030bc414051e3807e0b640ff51e180ce0c4c90051dd8ba6083a8dcc041081246e40ff47378e6e20028edc58d0419475e03781a50135474e023807108cd471e2e4820ca37341644009118a36f01042e091b505b21eac38b81fe801b003479a51b589560f5a8cfc6910985417e16c8d4f21020d4a140c2810411210e7bb8f5f0b8e08aa389c5c1212a40341eb44678be617240aad0611b02083c415820c816b175410740a390861bb2006c4671e26431c7c180b51b4e00348cf4061809210a404c40378baa0832006c4671e2601c40068d79008646d2006c4671e26472c18680710e2637b405a8da7014600dc7bb84230802026404e84c90092011c0bc816b1ebe3bb470a83bb03ce018407b800d02a9119e82f8f81236e119a8d8c2790419119e233806f016a46e46d34467a0be3e0470a84670e2637b40bf80f7236217ac76cc4d11db1417e8d887131bda178482f823704663d34776809f008e3e1c25691c71ede472470a91d182fe473e8ae84d10e231c443d844e381ee028c01b84e2a39301bc0d28094a38f01cc8dac09908463dda271c3bd09c6457282fc5e1236202d46d387131bda417c7768047104e3d7c2ea820d04f246d282fc5e100c600f42da905f0fce097430487ff0cb6459c10d505f8bc2417a8e2c047041146ee6a785b520bd46c620291b11f0210342098f6f1ebe01cc8ee51b1880a02d46d391b11ebe101c7b780732373026402191b59af2039c74d51b1880a02d46d385c7237e477c0398f83233f11f47b74713808a1c4c70a87a580de1e9239bd05903fd1c4e0a580b503a91c1e03984250131119e7b7811980e6473205ac06d237201b438384050e6e3d348cf8f13016a02540d381a51d3637b470a91b10f5e1c4c3d3873b023235e42338f81084a3dbc2f5915c8e271cdc7a6806d016a02540d38ded0f421c4c7c051b18e6e3d3403680b5012a069470a81a71bda3a6c3838405202e1ce48da81191af102d68cf8f130e0e02d40238eed046646dc7c0519f8e6e3d34383840500da13b434e82a71f0217fc83185b31ede0c341968e15137e01a41dd81a71bda13442c34737816a01b464587371dda011c3898f81046e3c4c34e82a70b1a418c106820f058a44fe13b901984de0e1a389d1b70e0f02d40368099005a011c02280431dda37b46bc85c10e0e1c4c7a68737847a08bc7c084ed1e251c4e4108e151d3612ac08c901907ad1c1e03684131f02101c7bb90531edd0476224848e816b01b48dd8ded233e3e042768f13237e3d7c01f84ab227e004402380431dda35e42e091c5013a05e405a8f4d05b207fc3ac873b2362047205ac5c1095600fc1dd81e91042385474d80f700ce046439b87130e761c1c3ad87a7212a02d41ec51c580da101421283d7235e3dba89fc06d0132101489f51bf809210ac04c519fa33e46ec6f6806d104e46e67af8049237202628ddc06d008a0264202913f1ebe46e62148f76a27f01b489f8f81013246de2168f76a36b00fc25583d307ae11242e0913304f23bb28cfc5d90bc21a74789513f9eee44fc7b7806d0846026289fc8110bbe44fc84d915d233e38528d8c1bb1d3546be8c787a288cf119c7bb51ad825a0e7c2a881cc88cf0294021806d235e02548d68eed04f237e406980cf025a0e7c23381cca35b01b411991aca35f01b40218099014a01b4202842308523dbc7af913f231e46b68c88f12a27f16cc89f519f8342209c6f6519d8556038a35ac04107ae07fc25386b4a333069c04a51958bc208e410d447980ba08e48fa447388e6147c23c51358cb6463c70280212269463e2f5806b0cb646fc10d4ee385623b8a8aec06922b946361ad83b0a3130b1418045bb859a16ea8bec2590b5545de25d83eea2e7) (ReplayFast.packedGroup 6 0x34ac64582751f02172417e8ded006203d4081827d05d20bdc1788f87022e083439c83291ebe0f0c81a4739801a34ac018805d20321eac39591f2822f003469580312032369c0088055022e3d7a13ec0f5001a34ac17e8ded006209d47c085c9030200b46d38ee31e264064107801100aa3d7c3648f87022f46bc194410381ea003469582fd1bda00c413a8f810b9200b42f68da71dc63c4c2f581ed00ba40646458013041e0ba417b82f1020638540bd827c820700a4081867b0b56186c1c340f5801a34ac17e8ded006209d47c085c9005a369c7718f1300ba40646458f4d240a064404787250e723b6400980f50202083c10682d1073a045a76cc02d1b4e3b8c78985eb001a34ac02e82fd1bda00c480c8f4d0322023c391909b07ee132432d8e05061a48140c081b302ed0ca6257912885fb09d47c085c9005a17b40c0800d1a56369c7718f1300ba40640289223041e3d3490282ed05f603ec17e8723242a47dc04742fd805a369c7718f130bd60034695805d2032322c32d821b051a47641c34275801a34ac80c8ed904ea0bf46f6805123f20bd47c3820f0b6248aa17ec2751db200b46d38ee31e2617ac0068d2b00ba4064018808f0e4a1c8c32d821b051a0bf417b8f870b623b2a17ec00d1a5600c480b83290302369c492820e84eb3b640168da71dc63c4c2f58181001a34ac02e9019191648149058ded0062023c3929137202e1ce44028329225a3e1c90985b31ebe0154107820d05a20bbc17e9069001a34ac0188c8b20de03d408bce9b070e045c13a81bb1af1484e80c800d1a563b64902920b1bda00c47655069802202a4834820ea417060480c8da7001a34ac8fc80fb1f0e16c476591f7806a00bc7af8d79014a41ba76cc00d1a563b649098f4c9db30034695920b02f247dc70a8ed9240637b276cc181001a34ac0168da71dc63c4c02e901900a203ec10785ad0ebd06060068d2b1b4e01d470a81811db148ae2ea8f5f006a3b2a81cc71d0f313b660168da71dc63c4c03c8f6f0bd6003469580751c2a40e47c084112456000c76c522b801a34ac20885eb00ba406413ec27d011d48160168da71dc63c4c70a800d1a5620e47a65039805a369c7718f1300f23dbc03a8e15001e40642e4820f05a248149158f4d0fe20c4c81c522b801e17246d380751c2a083c9028da700ea01e480c8365245540666d3802d1dc640647894ee380ee3b8a80cc00d1a5608d411c8f4d20323e0291dd137100a48e62f08608a25f44bc10d52378bc240ea91ac7970eda09aa860d0c1043547562cc91d4a4671e5c41486e0a463174c10551b38b8e46ca140c5d505011d5e3ab81fea45f014491146b58b821ad2916c56903b548ae7b78e1509d613444be46738ce60b3a350c04b0d4105562ea805502a948666c0882b20c10ca62d685d50ba60ca47af51f980a2174c17f820ea3db175402a83eea2f7186c12d4da7a3f2369a8abc035011d40862ed86089f170a9c15f4f8381f60bd40a2402d801a34ac016920e90470bdc107428180aa466a13ec723029b426c8ae40b3877a079c02d802f10021ffc4029059213644dc3f383f7011e0534059870a805b09f47c0800d1a56106479a800d1a5600b402c8da700ba3c4c02b9190805b486413e8f81005a3bb42da88231f06176c140800d1a56160e0478151a26e45ea016c281001a34ac8ab8ded005a369c02c91f51f163cd2016d1571bda01340f68823005a3dbc1e2827d1f020a040068d2b014a01e401580f52406408404787230cb6160c8f684c902de054470a5021801a34ac02d805d1c2a3c4c0b79020a2af00b47b791f922ae369a8f6c079001a34ac0719025051a17fc8f65157809a0f140f68079014a00ac07e8c8b01c63cd48ab82f2a3f300348fc8d2a9f17013489b88052455208e0168f6f001a34ac01a8f5f00663bb42ea8f77083608aa016c823005a013c026804b1ebe3bb46f68281001a34ac02f8f8b226e47ca7c5c27d1f023e2c79a85b305021d6c8f183af1e9947b68ca8f1290473e0c41191eca4573e0c13e8f810bb60a0413c820d0b5a1822411cf8304fa3e042ed800d1a56029474d8f77245648b4019803500623bb47af8ded08c64334411807522ba3852916ce9b245602940068d2b00be3e0c13e8f810bb60a040cc915d011e3854391807501c6463c78982a71e6948ae7bb800d1a56017c14087b50f661cac402922b0332023a915c27d1f020a040068d2b006600d40188eed1ebe37b42ea846307de12ec4048f8684fb09f479a52298b8e109c115522780aa119a7dcc0531f7108ae027822aa44b1eec3cc52078b8e481a911c5c924430bd4107521f80fe419290bc2db242d414603e9050a43b170484e52098be2482290bc5bf03fd47c600691f11a5509f60068d2b04fa483e9078d78a3e345540ce8f870d923d326bfcf8b0d8a3e1a30ec4270c1d1106220861c90870b1419e427d801a34ac13e802d006647c4776427da43248741408f83001a34ac90f8f130bca09f4391808f080a210c7b785f10616183c6d385c9052a3bb490b821a84fb3e0c2f28d7f1e9a4874140865b23c2086c70a828d052a0afc6d3827904fa01d486f521f9afe3d347bb9219243a0a047c1800d1a5617cc2768da7243e023c393905508fa3dbc21091cb180a183c1868eed0b8a0d3c16d8f86a43f17cc2028843180a)) (q (ReplayFast.packedGroup 6 0x46ce2f891b28feb1fd484a532b80860262994c545072a1b9239ec07f0e794c9e35584e49073103c41c4c8b830e134464553098b9a01242149308a64b17cc80f532382d64c86359833ca63f01140d6531d83220b644d352e980a24ba298dc4c926294c6625488b8a28744dc4029142a62f014c88f531580be0fda17fc2ff028d4c4e30990b8a6230f0c1e28434a61f1734984530d8bba1822985c20305094c2623083eaa607017c11d9302a60f133c4a15305846a4c0e0ce808ea603165c31e52ff862a295a97ec4cf19154bee0fe875b226e0022388c4cf0e22461a0aac5ff00fe055297cc2f704154bde2e685cb09794bd62b486b302ea13a2979c6dd0c3214ba978c54f01560294297837f039d4bbe29c9034a33f04f48cf52ed82de05cc01552eb893612fa974c2ff25854b9e1e183c708dd4b9629a8452a5c7022407952e18492036c96b52df8ad205d40ec5025887210c42f89024a5bb14e40f192cca5b7058c0ea52d98ad205940ec52d7874e19347db52d582e20752969c55725a314e40f192cd259f404c2b747f38e661fca136c0c903a109a6136836b04d14b361c880b903814b2e2498472a59304b41834ff599c23b9c11c8eb085cf3fd417352c78c021b4a962c5cb0c6e167c34952c38ba608422b3c6ab0ace1be28c5c12f23154a661cf9298a58304bc25f416982d206c295fc64d05393c7e78f92311d694af638192a29f6719347d986f2a57717f411348258492209295cc68505c94ade939857d256b152424752b3808a0262958c7051ebd4abe1cd92ad86ce1c141da52ab86ce49e2954c7050af14a9e28e84e8a54b152c93952a3872e4a861b083b4a53f01dc831529d8ac615e294dc6411c953e7e3228f9ea53304b40e452978c5247ca94ac5cf04194a4e1a28da0a42704249094f4d87223d343428753106a49d2948c5410dc948d61249234a51f19dc016528d872e0ed2945c7970eda099a944c363076949c61c582c3068a07dc170927104d93cde3158ec71e6e4a1e2e7820aa50b0e6c8c152838a8e3d7a940c6950dd549fe7e2927d90523e8493dc3a5248949e61cd83b4a4ef092413552758c5e150437352738ac61bfc2bc50098a824022938c7830ee1114e21e8452a4df19142af91f2a4db3e84922526b84420ce2922c55f24893f5e1b38fd6a4d30e3c34286e2a3e347cc331851523e22032933c2c5060949962e6919aa4c70b0c92b478d8f1a0c82930c64523e5497e31486e0a4bb3bb4226525b8642496686b86eea4af1a1480c5255826a1302929c629089949461619019871e4064371524f8bf2089a926c8290f821212925c5630aed492624f8106a48f08c477952458c8a1bc2921cfa30dc549061b383b0a47f173c107523d873248ae1b383b4a4470e6415e83b6a42b126c27352138cfa0c12907c215063d482e21e8484a40b01dc01552038c8e47ca76cc5911db147de1b383b8a3eb123c2be4f9f9f3e1bc23c5c29f0efa1e2a8f9c8370de147c63dc8452a3b30d741d851af8aca3eea8c1c35d076944a62fd912aa16b10f480a50698c9a1bc281ac10d037d40667fa82e4a02b1bc43e38484a01b126c25e5007815e070a7d6c703076d3e1e09d81cc8e6b1cd44204f818a9644527bbc69b0ddd3dbe38287469ebf15842bc4f139e26113a7a6c38b0a7602fc79ac11503851d1e2a38578833f1d1c0cf4f138f761d3a776c79f10653b8641887bb08a51d1e3a587469db3167c31a4e9b86aa3e6a70ac051041137b62e4820a9b4f152c8074d7f841608242c6800f1b0135e603e90409a570d6c1da4c8b80ba103c2f5808f21620fda3bcc4ab0a1a411401f87a723691d560ca84ab007e401c1eb47398b921606023820c8807109477042fda42e0b6c840427d8082485c8069154830301d47d640ff81fe00aa041c5eb043500b607e82ce80130024047400d805a369c00682ab1e6900366d3808300f2003469580e3014a483a059c3790ef20a72041cf6f1eee020c7c0827d005a369c7718f130bd6060480c82fd2305020e0168da7016606040068d2b01063bb40198ee31e26017480c84271ebe0bf439187a323e2023a17ec02d1b4e3b8c78985eb03020034695805d2032196c84d821b22ba3a6c1468e1501d601d48788d7884fb020c77685b51f0216fc6bf40b381663e047bb802d0bda183c7f68493202a09d62b186f8816740640c08da701063bb42da827500ea38547bb848f223211240418eed0b6a00b46d38ee31e2617ac0c0800d1a5600cc80c88010166405c6bc909d08c63d7a13ac0831dda16d40068d2b006640646d3802d04ea1d5484a825d1e6a0aac15f4275801a34ac0168da71dc63c4c02e90190cb6463c8ca80a9051a020c0168da71dc63c4c80c918f1e6a029415f8399051506066d3802d001a34ac20280f5081e3dba07ac0790fa9020e016800d1a56060404184050faa3dbc2088f810bda0212041c0831bda47e47c3800d1a5600b46d38ee31e26017407a8f6f03021f5413a8f810b62178402890190c12200480b91931ebe175410782f50da509d60289019001a34ac20e92231ebe3d34081c035033a16048aa4083830203d47b7802d0bee369c81284c9001a34ac7718f1300ba406401881031ebe480c04784ab0105045e01891f5216a100a081c18101ea3dbc01687d508363dda07ac181005a369c7718f13001a) (q (ReplayFast.packedGroup 6 0x191ca13c62923e6392c331855306d6202c0ed8777284d518632c8e62a8bf2a240ce945d8c8e1964668545b85da0e1aa2cc2c7070d0a3e044944881470e8c18a828f0145515e8d090dea8ab514ca15806f058e02540bb80110ad24e7aa29c1d5137f01b44df542b873a01bca158094a88f0e9ca2354519e0233c411d8eb2a88f1934a23544fa85a3ec4834544d847a3862a15c2032855512e37792131075512610a834919cd511e376883f0efa50b2a22c2c50d5a0ceaa21c06f02ed0c8e3c48322a883010c142478b8f16483aa1fc2b7056617e4a1ec07120c14a7e831929f00f60752a1dc01901a150e62028608a86f0114183543589523cf2a19cae3042a2c8aa18ccfd272a3bdaa16c64d285950be359817506794e262a79388a5774aec270906300f613aaa16c0db053d507e162820510561b6ca0f42978f0a1ddc0ed81d901b2052c14b8375063950ae0228300a8530b1c07d8300a84f036414e54258c8e196472954238aba4b82a10c6470cb23a8a148c2910dd9507e162882b0dba4dbaa0ec691026a0c1aa0dc5f50d6d4dae1ce936b06015066248862d1d11194632882b50bfa4e2aa0bc0b904d106f60848135037e06f429f80b9157950565748215164d190e1268643053941a62af9068a82701b403a81aaa8234dc4511540fa39613aaa06c51d0a5211daa05c1f3278150269488a7aa80f3fac9a753d58dba4f52102c39d040a1a3c181429986320a621ffc16107fd50160368098a807124c72653bb819a4eea9f8d3f1154d50060ad9248863f1514372429186ea0a4418f53ff9f461b929fec2c70e414fd62a2839527ea06fa9e8c0e127a14fee1018131060d4fe68048eed270909b609b826ca7ef085471953f59fd61f7a9f9c0d920b94fc69668a22a7df19ac3d453ed83b602949cf53eb8ad63eea9f4c0a9273d4f9e092813700554ef605d93bca1e70e7c87953e5a77228ea9c2c5410c5e4e129f1d06105754f8697681d8a7bf110c9cf53dd8a9a3f329edc07b03b94f6630f8662a7af01ec6c053d584aa0e1a8bec38106fa45f29e9c38106fa0c0a9e8c0df00554f3e04a8434a79b19f434893cc8cf70b2433d53cd8dc21b8c315853d15791ea63d48328a79700c40c882411d954f26181830500a208329e3c68f0dad4f163158ab6a78719f434886e30fbe14f451d46ab8a82151451a446d8d5611b29e0c2c700554efe1c98545259a3fac37253bd8f76114a9ddc55103a14ee609a9372a76f049401553b585d613029d5c2b527560ada9d9c25705754ea60e693a9039d45f67ea917d070d4ec602691c6a75f013488453ad81b62b629d5c07720c14ea602580d2a74f073c0e6804b21dd4e9610a8e30a7470b241c3538d873a4e329d0ca7b269627a29cfc1d903b601d4071539d8ad64d5c0ec81db0d5601d43c9539b804205da9ccc5511d2211a40e753978c523a72854c439215210ba9cac07120c54e4e3148e88a7234d5c99680d6a71f1244748538da3f60a1a9c5c56b20f53e7629e8f9ca71304ec0e853878ca216aa9afc54f26bd4e1605e8452a6d318bc9b4538384aa11029c0c7df26ff042433e84c2a6fb1ab49ab537ba6e2290a8d8c04d23613e1e1cf8f86a6f318a47d292918c524a429bbc13509854b362a292cca6eb0f742eb537387b6130a9b8cfc50a8a3fac966536f8b561a9c111833aa6db18ac74e536b87020a2a353c6a70d6216aa9b4c0bd04d54d9e1cf81cca67f0e9c901432588120c9208dc03d02354c162169066a2e317ac8b8504f882a413a981c05d26094bee2079302a5df00e497d41178826045a8dcc5c123714536209914ca27b104c89e43ed80220fb2970c3a720d148de2df933ea36b078497750358abe4b82389c38d2069002601780088c3b08dc91b4479883211e2195c5c70c39093e0208712807f00fc8da41b782020caa07cc1b701f107ae0f5824e9eef0e947bb534f872a4d3a8c8c07723214876020921c810701ac04152f98ba64be2934c53d24d1464e20a9192865300fc1945275872649d27c3c54f1f0d4d961cd8f8ca2ef17448bb403780aa00da88bc42b222d100603f84009b3301546cc508d8df6423437c53638a6a15ba9b0c5650af149862ac9260a6bf07340e780a520594d7609c81d0a4270e542a2874b1f4606fc90987dea6b714f40878395037d3dde2ae8f76a697150c9a553598d22130228bc52103a10c667d086f10dda145c18c87969b1f363c37753578ad61be29aac43d0a7614629a9c51b0a4649563489254a6a3058c19c5205856a0adc0529204a69f15140e0534d80a612d4932534b817607021b7c04710450c9601a85b31d96177c2d99119006a20043ff901721360f5c27a931486470c941b7832286db0db43cc5349806616d4765411b895a0b7c08d519580ba465235ad01720b21ad28bbc05322ed4d1e21591e4a68b01042e083d6a27b08dc89e534380de03ec0d08176a2e345748b891e0a68317dc329533f85be07fa99ec00f207d4cee12e87e6a6730c4c10e50c18bd601ac32d90c0a61f01042e09094a17f007c85f51e3884e4c3a89cd1e3032244e43ad504f8326413a8f1c5c123c54cde2d9909ca66b106c9985333a0461b92998c46107f90a0e0268282a65f014441151c180aa208a3d4c7a923810a0e2e7828304194cb62fa8656904709ec94a44bb8ba6208a17fc4bb05fd) (ReplayFast.packedGroup 6 0x465c935828f11be236ca578ac526de19149e4830506063fb4028809519a106f61cb83b50e020a3c0de86970d322cbc4eb937b151218ac39983491cba2d24730846920211a660de869707260e5c9db91010d323e1c3159411289602241a48cc72957519407093e4a89752ac5405411a9562c9a9f2c06f03a91a6614794110d320e9430f926ea203534c7c383932202273a34cc1bd0d2e0a3ca0894d529a60d243158e608d2f4edc1cb83b1051e26445538a4f295e2b141a48cc70c8a2f7c73182ab054a076c0ea83870ad21a5a0dec28f25b206f434c93cd825a4f0e7e191ad2532476e28d81db226606ca34cc28f28224dec9f28f771f424f0a0ded2d9072e0ed41478aa7149e2b1456083a51eee1a6c2ae86451fce20ec8f986070e963e8c3148aaf156e46b44fd944b072a06f4a7182c90d324f3418386b70126476aa74d4c9008e0c02a73d04d0c562fbaa72c07b0575538e1478395037a4f3418381b30e721b4a9f2ca3f26e22b029e1d3c327c906f614783950379538646d93711135512e4fd8ac10d36512aa6fc59b0bea4ece9d9802aa8eb058c9a882a728ea4132a6ec23719e1536ea6694a0a9b3237c9768ac0a9af18ac9c2c3a524dd4b8e12b80c3208d1cce05e93850f7e1ccc97154d5a6e227a2a69d37112d54dee9bd8ac4a7cb1d2440592cd13d228b431586678c0e199a9e1c3930e9220a496693c3201218ac51a93e50dc9534624d94cf87b6409a935c17124d553362e58636a99707c40f782b48dc3446c37054c9860252a410654c78c6e11daa62c5cf0c6d1bce34d86f2a6df0b14347868b26dd465e36e9196a9870ab419c54c1893652fe2a694bd87b612f2a5dc5970c6d4f9629e93e4a97305c40b6802aa96f52cc03d82b2a7471b6c9d154b58096013418354b3856e0acc2fc9060a0d7153483554b1801e038aa48d491134145ee054917aa95f26440448a4ea95b26e40448a68a92b514c0378812a76f0d8ca4a4d9d99ea36740728d5a84db15441cf826c999b085466643ed9f0e0e7c2a891ad0fc60fb49db9366a95714f487f4937926e24ec015549fa012446ca4f54a98602174c18254a78e6603caa52c39f026e0c1c02681c8a94701f40bb54a18606173c9e44fb38abe3ecaa4fc0bd0c5e09a2a4ec0450281526e2e78ff685330e9c3bb829885230e8c7d0878505221e5aa4cc70126f949b69368748a92f1c049515495851e0e5c15f83b0a92718b46b75491811229529b4c0db0c92143a93ac39324ea446c9b4548f87460e9c59748418e3e2102a46c8291f42508aa08d411154d522e11e8ef299d7459419e4ce7948602e45624cd799ce335c11e8ceaa91314ac29084bea90f02e4a42c74f0ee609a23eec7dd198e38cc11c8e5ea9071cc4079547b81b603ba8f8c3a70c8e47c2a1dc813008650ea923d47b1d7a491c67b547ba8f608e411f8ea8a02b157c80a5481846638caa3fc4911c9951f667e8ef704623b1aa3dccd904663392a20c3ef23da013c1424203873a080ca2054798bf219520b9c56902e60772056c525018202b2a3bc395269519ee1ca871889431284352868b0cf551d629381dca8e7391418a8e68a8e31914751546fa8be1f7a147c3631b160a3aa36c2c5067151ae10a8ce4851f0d8c147546983b201d40ed5467873a04dc06381c8a8cb025440980450391517e414945d9f423ddaa2ac107288b148c0ec542b9c62361c14a8e52a81343c40ea53ad96ca30ac1208c329c3330ac60a823516c9028e18780a2851f0a3c1ce83b08a2f0e748ff827905ea145a666c3a3289d0a3e1b1828e9987313c642823d18210a3e1478cc3199a0b1470c833d03aa45962fe80771b013866162839d02c605c4a159091224209bc1c38b5f17be09045f64ccd94aa0b1496f8a85199a2a242b581d903b60cdc771938a999b0e741d394630aba29ec9708f951076484c4f44cc3a53e0a3a660c06d21e12306460823b046a3862460ccc3045e33023eec7dd046e08d466647dd9c76090466146998d7e448417681b2851f0a3c1ce83b5073a0b149ea833b288a081435886b90caa0c0c0f6826f0d4e0e1c4ab88ed0c8e2fc2147c28f25b24a8c34c88c116561c0456c8b2f0c8e1574970883f0e6219649d687dd1cc608d407848c191824b6457692a30e022bc47bb883f101e459432c86451cc5459657886590c8a199411b8e3e9183085495187010fbb19643248e3e8d330a3c95192d914d21a648b28a5507464b6454292a302f20e74168870106a62a2482a869b1eee1574a31883b107a29ec3a58fa30f1246b44f483950a8a512c3ef871927861b94160810927f6188431381ad0746230445e814b02c20c9c04c821727721f7433f8a808d330a3c95192d90d3245963808a8514d2295454486470d3638f673191651ccd1a665348a5507464b6454292a302f20b44380835315121e543238f7728c644dc41d883f14f61d2c40791ad13d24d3ca2e800908321992147c28f1342295456c8089069251546634697858e510a0cfc395033e1c62147c39d28aa0ed4a04828f137202246618b5f198e08bc660826f070e06541768caa851f08541478cc31c6621b4438808d048208ec71d8e190e021afc13d89d71c8638f434c86970d36142c3108627208a1f72a04c39d076a5154a2f897ea7430e540dc93a11fd65022a2fc7011512191ca2f9460a8c7))))) (q (q (q (ReplayFast.packedGroup 6 0x191480887e32a2e34c406194d905560752a3ac62b270a0b4453494ad03ee34b49438ce2a1ff51d44064f37a8a618ac87f8f3728c20d54a484f37a1fe5214a29862b05a23cdc1d4918329234e14a1850ffa90a514c1c9862b076a0e5ca3081f72a760d2c4b5854521fd52164bf81df13d151864d681df142d514e4c881df13f550ce50581df134150c651181df1371505603681b0a7c315a49f053f7808606a29ddc63b278a493e2488d1a8e9b0e849dd471583ee521214fd24f0e2a2a240de8b1507320a7ca9683b51f2a488c5a4838f0c524de474e827b1c5e0d9c11f9526853f1c549278399076a0d0c52181bd162a2a241b3835d13ae2cbc3a6829ea49f493c0de8715162a2a24a9e8ac4a49f1c545448ac5037a2c540fb8ce72a711c569278715073248ac91181bd14c226b40448acf0c8e4fdc57c82152862391466a90c71d454d76a8882cea5d7153c1d080c726b9493e38a839924561c5491192eb0e2a0e64a938f9523065244a85924f28c629ea975c71524461c541cc83b506ba055c9278cd5272a52547228d4928c202ec975524fa92252b432382151d46493c72252eb813a4e54a298e4500de4724a19801307be011471e8177282a1534975552799aa51940379452a9ff0e940a954619416085451153f78732460a9ccc10d28c14a161a293f6a46748c49438df91b32385434c47158e2a06f4a7f839b153a18aca9393991d391c5691987149e6f07dc79b5233a4660e6c942953d154e0d147348367295e396466a94ab057d54f60de81f72a7202bc8089526aa773d3c9438ed2a467293c3159285270a29a212fc38b04be0b6c16992328e2b54ec0ab953d27e20d1438a83671cd11c564fd815727e20e9438a553d82ae0d741da8e591cd20dec15f834b2a6a2642a9dc15703ee06f4717928726d954e66a48df91c5d54de2488004aa6b4d4415392daaa6703240e5553182c606b2853c5fb214d4f7e29293deaa5f09241c58378aa5b0e6c1db552b8c9a482a373c38f0dcd0b9608482e4aa533e8c94855278c763a749e2c629278953e605582908e333874a7c87188523153423b829108e954962e78634a9ab008400d80e285230f6c2494157a9aa055c14854ef868e0c82148ca5529de29a41d181bd14c229a414889e90a8a53541cc856b03b2052c161870126ae1a541da834306ce0c844bf87870e961c4aa77d499052153b61c6810d29da1c4a7edc39529dd1d360a5814f03b215a45a8431f8cf2128c1674291852253540abc399057a27a42a281bd14c20e34128924112fe0434389874d0ea61e0c41a831f0c3e0a1c0fa8fdb14d20b0c0ab552385860b8aa90c14b03a9547e25f84c10d1a0faaa8ec4931d2153d62ce85a30ca6532aa78c02100260342379c6850a7a044480c4157868e0b820a9c55d0de5001e0ab800702a545ee38c87df021245eaa30c11114754e861c792909c7b53d47f592688f2f15a48a8429195122954a6a83992a3a29a41488797248225fa3cbc1bd14c20b0c4f48545074e0e340da94d5021a1c4c1a387490f2e091ca784291837a2984a8e8a6913d22a2452a94d507324e841488a8914aa191c5348a6113d20ebca3092d9150a508c34d883b21b238f2a30ca8914aa191c530897f068e5182148c291245625fa148c2c30a8a0e340da810d0e260d1c80c87492a2e495c33e8291150a2a0434a85690936153436684bd236613927edc35d1fb65352a8ec35d1512295432389e9037a298496f8a85284620ec86c9460aa3719143248af0aa33163432a5517829e044aa78c38d0a8a53c438c551587320edaa89c40f0bd63b52a88cfef0575543e06b82ab228954362f885aaa1fb0dec19e46a1809643f4350550ba91e2b641d28af0a9fb1ab4936c7010df145ee33e8fa8a1b30e54a7e42af855e45ea82bc16320ad1c5693692cc82270e9434d90d91eed042e08581130e295356a6a8a4e99d74b6c0b18ceb26a1542614285cf2a054ef69de8830aa0f17241075505854208a2a42c62b2909540e023820e853f0224086819e85370a7c1b8829aaa031acc0b591ab0e7a13aaa7fc1bd142e4dc454e54fd8e963e8c38c82dd0fbd53ee3468689270d4b362a292cca9f30b7c3ef54f78d1a1b5aa7ac38d0a7e04540df52578a8a045492b4fe9872a15143a58fa31fd14b3638992cd132153ce022813ea9e31d343a98783106a0b8437281f50c3e0a1aa77d4771fd64a427f4d34f1fd21b9233ac6750bde1adaa43c101059d521605c948525994fc60de8af914462a9c9f8862b03ee521a05ac055016953b63a6878305c153ae03680e2a9cf0af41d954e38026006c04a54e18d1a16aaa40c023002a034272fd4811cbd536e35394d387920f0c25e54a5809a012c18053878c9e4e1aa3ac76f04d551b60078140a89740a4a6453b7860a014418153b38032003c069537b804a005c0675101808643ea179d14505e60eda399c08b01e106f61b181bc8d33153423b852909891a5e322895685e70aac06b428f8aba0e94322862b23e506f69db8397076206f4162828f0db20bcc8a2428f851e4edc1cb83b1037a0b148cb94db28ea49ac1da86970d32539ca36833b02da1ae435893c9294a194c2c9859527a24eca34cc397276e0ec40de82c528ea1a5c147919729b649aca7094d529a602243159371199e227c04a936f008a0c1234bd3b7058a) (ReplayFast.packedGroup 6 0x3d8416d804104fa101c90b8f710eb21d1482a8e1703120d4aa97ca6d14f6140c27b897925b229e252dd52f2a4e54e4951953314b629dc3428f890c562924a9dc399255954cea9392a32a6629743148f4f1dde0b6c7c4553994da29bc96c9539235e1adaa9cd2bd254a0ed452c89e107323d34523552faa5e29b43148f611e9e3bbc13e8f88aa5f549ca97953312f618a474e819b1e9d54ce1e686291ec154be4bc850114ed54ae2a3900caa4f151c25e85230af15486008800f0126379a30ad2f70c6a1b7430a55178586545aa88c56b228a07640ad93d0aa1719147c78663101e1fb2a77c38d037d538603b9090a9970824105800f0b1a418282bc35b20ad4b062a792c0a69308fc9a452fb80664beaa00c12328011aae29b86aaa0d30e9c8345237807a48da8dac38d23691d7e035875ea26b01d489a5205a996481218cc3a50631138e03284e28b0f0eec2c353338a6e4ccaa6cc39f27ce502c184519f8d66139207fc69129a6467c8b980ff09855326a64850309fe29baa64c97b09fa25daa58cfb9060152be0b591bca83b0d94a0e417d83de05f2a56c5d107dd52563f5856ea923006400780cea90b17fc2d554639326140c55854618ece1392a2bd45314de13c4538545389fa13dc53f544f8a52147c2604d8f9b1e15baa19c44b1a8150c6a5a90cca713004c1638129299144c61cf93889c63127c8984cc5998a393c11c8e30a7e30a0413c8472a7831d1436953bb8b9e18f29d2c5c50b920c0a9cec1e503c625629cdc053060d49661d29259064d4c0651e84ff12d91f3e3e786e2996f32dc72652cd86ca06ca95cc39f28160c1418181ed27cd47ee2a8846ea2630b1c8984efb8b1a4c0272fce5f1c393bce09a813d01293b363a281d89553112c5544eaf9b1a35040728cca9d5701cc681c047013133de17891fa99bf019c99c4cdb8342076266bccdf19ee336c119823f19ad33de66f8241046e335a66dccdb04723aaa66fccdf19ee08bc11d8cd699ef3bec1188d0299bf3b34757823519bd339667b8ef11de609046724cf7a57233dc11b8cf2a57308e411a8f1c82cb0594273523d9faa4f041c3520f8746483a89cccf30326374283ec019273540ce00d800f028d3cde34494e082af055c0ee4de7a05606ca673cce72a59376e9708dcb9fba4a42172c67d05c937066fc8e150391361e01a91389ac7153c0e74d3f8b9e084228bc07b20650a5e6cc82110b9e11ba0abc297070d02ce05981572a590cd62a784be85e74df42b38176852f0cd41794157852e4d5c06b85f50ad602cc1cd83b5228a51a4a878ce702ae145ca2b4ce7a6ae0e6c1da856b03b20cc4a34914501ae1b641798387055e45d40e4856720fd32de83e8cf48f17358c0758d008cef0b646f340b38cee02cc14b8399076a488c3c54c138d0a045465b478b86860d741b3836328c250c4a19948505860e8c10a935701ae451434a864101b21e2a33bc6771cb11e7e69f8cc501ca361a3c3c01129611dfe0d281d88ef7538ca214775808e02523b8c22f00091c566e58ddb0466370233bc29701660af49be867706ce4e7233bd475016519d621a849285e70404171c677059d0a7ea8791f681670a5c05983670772055ea8782be81670a5c9ab80d70ad64514a3481d902ae521477180b305e6543c1cb83b90662159c36181770026082404a92468167514c14b856b03b2052c8a280d928660afc05983b7072e5182059c39301ae19049ab869504924df4a1882c3074602cc14e81b50ef625ac3c494ee82af0a5c2b581d928d2451406b9357037a055c771829f2a1e0ee419885670d8605dc84c801304110a7e14b914501ae055c77181bd0ad607649ab8695057e0ee41a18331053e4fc49d28ace853f055c9f882c3053e0e8c10a920f18261e1c3a5952f259a27ea14fc15714161c545484297853e4aac79b829f05c6488c1cd89d72a5a0ed4544808915120d0c7ca8b490c522bc41cd835d06c62cbca858b15042a0e3c1618675039e072428d854f02120a5c5a7877f257119d613f9495249d0b8e14f92ab1e6e2b14315829f0736275c1da82e329562a2404493bb2022154405781cd02120d741b18b2f24e22c52171c29f057e54b214fcf37053e290c0ef89d7247a3cdc14f8a4303be275c9518b1525b215141ca8ac519ce18aca27836707720ed41bd8a892a6a07dc5978269058649c41a287710eea042408a87830f3e2d3c17184530cfa2d2436886d70cea479aa27c367057e0ee286bc55f01b654aa0a9c3a50d36054c86b920e9e6b0e3429f8f349be304546f854118b961a4a85ac551025654ca7a9c3a50abe191485a4f37a9223cdc911835d295a3e54a858f5328220d8c5675411a8c60d8c5834f539f2a0e3c7a99411289e2b8c3228e4aa95b542c14f8367286250cca42944f842a513aa48cf3728eb0e641da4fb19f620a6aa08ca5521c229ea7a9cad921c22c8a79bcf3706ce0ed41cd94111e6e4a8c96c8f5315f22c4454e9475142d3d4e1dc83b50736504479b92d9057e52445278aa715820d1416186451ea6044c1559520a92318ac9c28fe3144551d6a2f8fc4a8233cdc1ad8d2b07720deca9a82be9e6f0a7c79b839b076a51d41ae941106c62a72a08c62b270a0e4c3158af91f0e5042a3ac29f1e6e0e6c1da835d073654b415f94ab076a0d0ca3a88db132252bc55393bb0586)) (q (ReplayFast.packedGroup 6 0x4d66290852b26b1563eac78d032ab256465b7840f18c9563eaac8d03083210345b55557aaae2dac2048b689a07340c03685272b1301bc0ee4b8f979e11f45c74d03880a340a92ad2550501556620295891d5655627aac52d0a4247047aa8474ab131064ac3958918ae149c1e281ed0a421b7429685d5214e320ca428c1f080a0a041fe80b52b22563c640559185a247e417b8baf188a064c6c4558f85a214ac33e91e705ea31140458d88ab1b3164ac5d4c518595566ac48b69080a2db4aa285f716e600dc2ea958716de0e141bf93350456556414455898826561c20a8b6f080a3aaaac3c1ed0b925432ac2c0e917d9560e36e86d90cbe194c61b55818ca6321a959cc8118ae320c5d7866b2565521636e86db078a5212abfc6d90ca555f664186b9190955ee36d86d90bfa0cdc35b4f8380a23e0a311c62307a155e62048328a34716cc20b91a2aaef3ff491c55758d823212837c47d173201d407d906f02ee02940bc8b87005e1924a895573832e2fb2ab8cb770d7e2de2a86c6dd0db60f14a8650ef809a09e4877556f8b5e3b2aab6c0750ebd0bfe02a82feaad755645b955699922559e32f800ca26b104402e86d90ffe201432d909b226e086c1fb828d09921964624847d172601d489a90f102f200245c0512f8bb21b64a628c470cbe31248b587ff0cb644ba56ec64515b9559632f94c5188d558eaad95618cbe3122aafc44b2139557602e8eaca98b1b74a62555b8dba1b649a055598dba197c5b894c584f653128abc41722ad555e208841718a55556630840b16f1554eaa98b69081e314aaa9c407082a2daaaa8c40d1881553e35784e4aa9b10342098c52aa97149c0ec5549988201ac60b5547983a01ac631465d8bea1972aa2c6dd0db607b41e185d50b55550e2ef85e1183555066239309188554fe6328c5708162dbaa9ec5b30b623172a9cc281091647b2a99c0711a0554be83e939eaa4f18a499954758b66102488c546d895216f43435451899e179c34f543585da00b2959c2dd0f514a8e3238df4a3eb0e4c3159332a2e30e647f450a18aca076240ac0350b720f5a1ecc5c107b11fee11791708b13473c26885890a121a1c40a87d28f2301bc02291848f1f0c4c1a7878f0f22196c3fd47918f221e3c40a865b2141137e26f91289f131afc7634007a24e001a7bac4051ad313f46b44cb9833a065465c4ce3a8a208d41178ce2865708bc77b424f849e1afc36185ef06563d1a7aac279006d093e36186bf049e3c8279fc18709a21422127c6bf0d86093c7a34f3d84f24ec23e6c7cd09b135a62f7860e849f13f42f7860f0d7e1b0c79e86bb1eaa47d468491930f4e41143d1909b1eea3e242108f3f049e42f42848f01030e1d9c709424f9a12017c8c987a30cb6134470987671e0217ac1278ed31ad24a346f64d699a1209e46b480eb1cd1093e118824f22be086a8fac6bf0d8613f42f78f47228310b430750bd8bd642f27bac6c30d7e3cf42f784051ee94286343858923c1376616f8dd89c6738747198231198d080602082009da33b442548ec8a0671fac7c7500d8a9249ca7c4d4351ea93dd620384151ee93df62a684769eeb342426d8f3e9ec3151c25e4ce9845e33a27aec44b04c62a5a76bc39b1ac5147e294851f0979363e1da83b907320afa699c52b22e934b6291857499e33dd42548f5a99c340cc9594a5b94b63384682822f19d9296e52d823b046a3ac252dcecf04623bf23a7c74f033a0664730474f9a0a066c66744fd8e9e170c2e4860d0d861afc52d86bf0d8618342f786bb0b5a16442e485c30b8e1d3c69686010b1e33c4a3a84fc955b450428444fd8c563d84059853709fa4b64556855509e22aac9b292cb13e602bc1ca81e3259e0702688c5591b1d13f631580b3089213dc27e8d111a664b6455d4d3389864d9409992cb2922026268bc54d097933c6224809d19e2345c688c62b011a34446718d091a66010425482db07b1345e04e862b1a2e2622678c09d0c56112434a900d19e23b5c2498f5c9daf11247c48d171fce270a678c2bd013a33c420a8ed704763cf2696c5c70b9218342d686c30d761afc7be8d2c9a2f02246888ce31a1234cc02084a907a20d2c8504cf19a22338c6848407045e345c39e8cf09efb18ac31491f5092a3d760028f5d1efa3d3c02084a907b342841ec4f4f800a3df416d8f469a5b1afc36185c90c1a170c3a78a5ba8da3c5435f86c30b92170c3a7860d2546296c6964f159e9e3bbc1178f14a8db4a8c04e8d2ca8a7066c74452a39dde08ec7a74e1788021acc8e54a5b8ece4c7c87d474f8b8e170c2e4860d0b221b0c35d85ef0d7e296c3a794751ec2385a7b8c01b28d93d862a4952725463d7c2bc8f610a4a4aac23b94910d424cac0d94e179c2e18ac5238f7112dd40361cc83b29f130e640a483b3057a195a7b8c179013a3dc40ce84151e793dc66888d09080e062468b8745197d3d8693991830d6d1d3e30086bf0bde1aec36185910c1a17242e185c714b602cc3a784ff094e13f44bb92d928ad1d3e70b862b01663d841cc83b30a6e0af496580af019a3dc42a684c3097a0424291849b0e9e13dc2aa89e1214a15bc1ca901303851d3e4f38a53072a070c3a7880f0cca190432386fb150d3dc6537945325b253227b0ca47149613dc2a6900d1499296e52d952f0c52385e7c48f4f1dde) (q (ReplayFast.packedGroup 6 0x2e941b3904e8b1314ac29084bd01fe05641f884350bbe2df45e783bd1a06162461c8c350952246c5b285b3232630f431087a30d821c243358c3a8b1314ac29084bd01fe0fc40ac84351a061b642c48c8916e212a411c8b3718425604555c645190d16262958521097a03fc0ac83f1086a2df45e78ee5155616245ba4aab9a0614b429084a90c5618a4555959516613b96ac0956b0cbe560464986c12ae12f3e9d68b67298a08e498c8c170cbe56046244b7d8bbe03fc1f88159086a340c29685210686090411b93ad16d22d8cabc94c516fa174c8fc91b129122d6423b8b550956112c5984b7d96d20d0c5ba84a92b562d6c3b386d282b303fc681804702b247e404f91dd05a21d545e78b7d174e08dc5d18ba5298a431c5e9cbb10cbe2eca5e7cd0301fe011c0ac91f9013e47741688755187e563411b8c19185a431c32f8c5a96fb340c07f804702b247e42e9809f23ba0b443aa94890f4212ac3d1909b16fa2f3c35c8c4e979f0fc436e86db0a4e1b6429584e5189a133c8c38943169a552485c864518912df668180ff008e05648fc85d3013e477416887550bbe1e843d1909b22ba12ac106852d0a4206541a6914d0ada2df461d94c504f211dc2484b7d846e56bc35c8c288eab315c5d78c45095655f41a6c195099e400c3884159808e03fc68186db06fe148436c83830a5612f40ac8c57190216f43f08c4516fa2f2c5e08305175e4acc107803f032a1d5416e858d0f4e132435b9055061a0d325e0c06f03421dd25becc4509520dfcad585eb0bc6307c63f90c707611f862de8d032b422ebc01f87a7208a2f4c5e584d122d105662958521097a011c68185df2a7a056462e8b7d22ba2f448e481590fc12df668187af202e00fc5da95a10fc3312c11b8c25187253148638c890cbe323a0acc1590fc22df45e086c11a06177c8ae87af202e14ac29084bd2b4255625e0cd030bbe14ac1f885270296139c36d86d907060ce435b85f5178208dc624956518552f0660b8c19177f12a4ad54b7d8fc205642958521097a011c1bf838317822f3c5df806f1dca305c60a809517b2068418281cd1746082416e8279142606ec5be4ee580de011c296837f0a420e0c11b8c3f18565314623809517be06841828ba7039a082413c84771702112c0dd8a30977f2efc11b8bc2979f1b7436c8bd32b5a197c7f98bce97a7011c8e44bc1895212b45e28c19175208dc0d08f83187d1f860ac953d0a56148425e8d030fc22f0425484ad18be2f145d4959b034a3e0a5e0c1590fc2011c07f86d317a62f048e48bc49783133c6818bc10fa61f4480b909b22aa00048c34bc197823b925e9d1c917a53b960238d031dca14225e0c06f17822e3e1d786cc8fc354f42ef8d0309a245743d787b1202e41143f08b8f09520f44282844920e12e3e62f8c190cd60c6ca2841598bbe340c0388159171e45743d887e12b6212a42568c5f175219aca28830d062e50f461f858d244156c60238d031dca473a5c7d53d02b201c40238d03171e47245e98bc509523b94005c4cf00161c425c7c15901fe1b4a0acc5df1a0617f43b3815922ba2f04863869d171d05662fe943d061a08b468187af0f62405c89395af00d256c4ac6915500060562ad8c5df0cbe56c42548c5b218e30b2ad8d1cf2b56060c5ef55af8ece56b45e0865f218e2f3a0acc4d102b156b65e094c5179956ae0c491ceab530c342649342ab4f17f411a8c1eab4b196c36e86db0db222c453a85ab0bfa17d460c8c5b0c9a020aad1ca6f0d0a2962ad0c04705ea069cacfd4e30289567619d8235212d566e60c8c3f2b3301ac756559584f211daac0c6dd0db251e61549478aaf356545b85559992e3184abc8bb8a44301449105319988e09045b84c0598fa5314619490b848200d40cb8eca8b1308e461240ff980a242c2c4852707e214ac34a84e50b921b7436d852103da182c2d590bf004a005ca8380ff185a133c4a184ab09522e948fc8c388b13242c60295590b92340c36e86db0a4207b430585ab217e009400b950701fe30b4168808118761aec36185890ece30e470c93188b13560461c8bc1033a16f42548588ab03312c5e185bd0952061c2c451a9846a46a2ab8cd0318b6321c64880350b7237143d7901722aa00fc64791f91765242eac994c5180a55642e4860107e21b7436d85270a420e0c29581ed0c1616ac85f8025002e541c07f95710c8a560431488b301122184332836510163e840b2893529fe508c485953511c9560636e86d92b0155c636c893f129618a462c84ab09522ec48fc8c88980b5564acc95710b92477c0408d03070a1b6460282b514a238643658c3c94a329d43238a50ab3317248ef8c372ae3564c2475559aae25564acad4c516c95566ab8955916e155c6023842d013a026402b81791a0635a424784932b2615b47108c3aaab32da42dc95592ae22dd45b485c907e2340c36e86db0a4e148429581ed0d2a12f427284a9099e2ccc4a1958f8c1616aaaaccb691a0647e45ac86c90d762d9c5bb84cf0ea94d6636e86349a07563caca95450bde17cc05a82d1080a0a0468195590a4e0e0c2959359245e04d419d84e52b2e56642078b76ab33103c5af8b6716c6133c0cd8315136d565e5b58c6d17ce306c62081991b11565668195592aa5564e2968521298a3cf423b446f8a5a1484238828308dd) (ReplayFast.packedGroup 6 0x1ea480b880122d51ea61e286dd0db607b461b85f7232616ac2e98c388eab053432f803a8def0a348ca46238db6246a266c0470a4e0ca6a029589013100ee07f803b18ce5314617403bab0e301436e86d9268200eca628c59190e176c0ac8b71006a0ca462c8d0308de32248fc8827176111be89d9154865353140ac8b71263208e461085ff010e552a01dc1ed00760ca4a4285cf18690ca660a82392af205662118eaa807730b401d85b31a06408461b403b9a06200480b8c3505062dfc01d9337089213320a6c6dd08de29bc07f8c632b0e31c459b8159188603fc631958718e2053462a85b31a061b7436c85f70eaa1954618827905522e1460e95770b11056607f8c632b0e31c40ac8c1d00fe197c63a8f031861056607f8c6302b231dc62a83292b0e31c436c865f0ded0ca6ac38c710bc207a42d983bb078a340c36e852d0db6149c29081ed214e48842d58c79175a17dc33583291f2e31d20acc0ff18c6561c63883c50dba1b6c0f685d30b5617dc59b414d98aa03fc631958718e211bc0a68b850c4631cc225815918ee2d4c3158a488eab090411b8c3116da431c60e46238dba4eea0accc55089619f4290852b097a12a45be414d98aa340c0268df9041a0b442e98c77029a0bd45d687a90cd631e43608c7a829b03fc631958718e2013410685d3050631cc237815918ee3154290852b097a12a453b862f149503fe07f846f0fc2188c0a68b85009a083461886d921de2e5c23e86f79fda31d20acc04d041a37e41bf8383188652a41208b6d18621bdc3aa414d81fe11bc0a68159116a31c459887e10c4631cc36e86d91716385417a8c43046e3074618865f28f231d25c5c44b18ee14842958bad098a12bc5bec62b15651f863f08c308c4703fc45a8c7118e6188c59bc65f18e9188e07f8623166e2e12311c0ff116a31c40a683f10dba0e141bf86d9015e0a24a3c8c1d04722db43118b9701ce2faa598c6dd0db230c43f08c730cbe31d4a3c8c1d047208dc5984b538ba6083497c8047188609045b64b3196da027c62148b581fe11bc2e493590b92056407f83f11a061b7436d81ed18e622d42d585ef0be631e4aa38b31170a4ec459bc27918612cc62dc85890f46426c8c348b581fe31cc45a8c7502b2172423786d9166e46c45c2844b0c8a24fa45ac6dd0bda55fa3f0c6dd0b9e41da311c04700da10bc04c415981fe31520a6c0ff18aa05642e48b31029a042407f846f1a0607b431194890db61a4c35d86c905a231e462184ab0699188e08486dd0db6148429584c518ee1f8431488b482b32cc40a6810901fe11bc290852b02b2174c2628c77095e188a0acc0ff18e22cc42dc80ff1a062cdc8d88b8502b2162259bc0ff18612cc607f846f0dba29bea928c7282b3405c4009474829b1484295814d23f212f40ac4a4799120a0c5c5475584f244920acc14d00a203fc23783f11a0605643aa8b85148e10cc536844b18e6208c6184a47a3f231dc68186dd0db607b42e48a4718e6112c45a87e0948f17249ac48b59166563a3aac0ff050631cc3aa8c308fc312a4537475581fe11bc1f88d03236209e42e4843314da18bc5234159829a014407f846f186205645c282790412449437bc12d01a9056607f846f099a31cc22581588c4718a453b45898076557a266c6dd2a49132e293879103b106be036958882b303fc23788b31a0629b41f886dd0db607b421785c92b1d05365d680ff9a061b6c0ac81af0bbe03fc2e991f929121a4c17b814d0b66209c5d384cb176e1ae45dc44cb87e21b7436d85270db214ac34a84cf2b32139445d8a87174642e43228bb2829b03fc2e986db23f2522434982f71a0605645d48c3f032a0b440d785df2b16316437b916a81ff06bc2ef815901fe0fc468186db0a421b6429581ed097a54f40a68c5d0c121ffc401909b20aa45745e284cb095a2ea45e0843516d2568c6e2931505a20bd462f84c909ea30fcad2834f0b1a3efa265cc5d0a56148425e8d0306fe0e0c5378435008e2f045d491c90b1230fa0a6c52b0a4212f40d785df02b203fc1f88d03064a05342658a6f086a011cad084cd10121ffc413909b22ba47245cf44cd8bbe188a265c4a909562dd4ad08bb4829b06bc0ac83250bbe340c26584a909562dd45da8bc120762f440a687fe899706bca9e852b0a4212f42ef815901fe0fc4681837f070629bc45a8435008e132c5e08305041e29742e784cd0c47209c5da44cd8bbe0ef4404868110021ffc4138709202e188c5d844cb8db22a0c2ef83f10a4e14ac2738a7f099e134426684cb17a22d4c8968801202e0f442a0843d0e1e20ec37541af82b203fc1f88d030a4e14842958c57035e12f464084a914de10d43f087551782139c5e584d114fd1d566228c8106fe0e0c5d78589860a0b7452e41af81fe340c36d85d323f2522434982d105ee1d520acc0ff07e2340c36d8159086a162462b8b6f00be2cc42e991f929122ebc349904f032612ac17b81af0e22311464182350ece307a598c0ff0b12315c0ac8b6f006a340c64084a923261e8c3d387ab213641143958dc51e7e320c5e58767183e4c0caba8c448b1305642c48b69047230646169581298a316c32f8c588b132df407f81590db62f3c2c4891b8ba647e417b94890d25162607f815907e210d45be8bcf0a4214ac25e85890c3e173ca6292212af2)))) (q (q (ReplayFast.packedGroup 6 0x43c4b9475580e246020d2c1a528851d361c9862b0a6e1b92334c39b26bd188e15e91708c2b16e42c446118c2237ec2698e828c2313442678e00896f12dc6d884a91b7112de25684ab1ce912ce743840d1cf51236727823d1c8d0f5e794823d1e350d3623085cb07ce12dc25986150ae2123217bc6132a3218d20a6c04107ad00ee01d814d05ee129c48d42f7829a0bdc621803b2a8a176405a82d11a06149c1c1852b0c2231c4ac385ef0be6318c63c84e50676551cad58711069a2f240ce8bad26862db2308c14d05ee310c01d95451a0618448fc8bad032a188c63a85f70bf217d463195470e2231e2311c14d1862053401d91c10cbe31ca308c14d0076551405a82d11a0631dc2d8861111690bde0a6803b016a1754290852b05ee4884260891a8c2317dc2fc85f518c6551c3aa8c78829b00ec334814d083618420a6c03b016a0534230869123d918465378a470c46184401d80b5029a0bdc8fc867d2a8a176401b85d50786340c36e83850db60dfc29386d9070614ac34891ed0e9a118c144954f1662090411b8b63217255aa598c2d116622d4c5ab8a8513ce14dc27f81e3166d2d5e27a84f1036625fa5a9ca8709e22a2259bc5590ade1fac1a98fa320aa1b7c401916a96632a044f2853703c6484c8194669829a00ec33480b494df00ec05a85210a5629ba523c03b016a14842958a4714df10a492a809c948f00ec523828123da109c2318b6f170e29460758bec948f00ec05a86910299188e01d80b5029a0bdc8fc95451a062e9c5238b670c46064c62295870bde17cc21387a5189a552414084a70e21291e01d80b5029a0bdcaa285d900aa340c214809d1d5602641408179188201bc25391cf1785188e01d80b5029a0bdc3118c41083619a634882808c4705348fc803b016a0bdc5d38b670062064c2ea83c31a061b7436d805f0c4631346e287110f6a129c39591ed08f2023c2308c17263242e4ab0462380be053401d80b505ee551468185fd182e08e48978c2a8c2300ec05a814d0d2254e20a6c03b016a0d8c01d9545016a0b44681814d050247b4214842708c618446228b6f170e06740178795183e08d498186690e4d184601d814d0502109c21495450c22188cabc47958bfa1b4a311c6d30bea2cda308cd03007655140a68281084e47b423086110482176405a82d1033a0d4c3ca9055226e200c004912d22d6291a308cc470c221b4a0a6c03b2a8a176405a82d11a06129c0a68429084e106c3118b67188a312c62085b100be1d5462685fd182e08e440487ff213644d4358d15d1785188e01d814d07b6106c213842906fe02d41c18305025204d487984a72a8a176468186230bea17f452886b116ea2dac5b98b630b6256ac11b847d16b655b45ab46b184821b640ce89791302256435886af072a25d44be8dcb1eed294601d95450bfa17d41bf80b507060c142ec8d0316de319463f8c1f2b562f2c35886af20dd188e01d814d084e188a0a6c03b016a0dfc1c18305026a55146819331013a05345378a51211602746818b31007655142fa803726620e141bf85d5045655ac1444b378cbe2dca598c241033a25da528c37f07060c1409a809d14de311c84586118bea55820a6c03b016a0dfc1c18305026a00dc99883850baa08ac144809d094e55142ec82d11a06561c2f685ef0be605345b38c41188e31246268c17077a18446e281e90f5e312c2db866b0fed05361c185ef0be60cec36c8b37029a2cc415e8a50966f149c29584e516c62ddc5b58315099e2c6a598c5f30bde1e9411a805f184e06743884a6f86fe0e0c1828135188a2dbc0ce89772b4e422a48dd1ed1eaa30c245acc750cbe31cc8e08c309167197c646482d98ce133c00647e198d2133c64847a9985e133c61d47558cd6461c86486868c47422c05a44cd908241a20a6c5ed0bde17cc6488c49184606746c440ff8cbe31a201dc0ff029a188c01d84cd18ca05645b744cdab0e2dac21684cc8077188c0a680ff0eaa319401d86cb18dd00ee07f87a90c1603fc62085c900761b7436d81ed0b561f8461785c901fe314cac991b11166112c5c147e18b9203fc11a8c2f183613b48d88b9501ca2e0a3d4cd03010a1e9662083830bde17cc636959d18351d5631195870eaa1e943d48c45046a307cac3873d054e56145cc47a98eaa561c31187a88f4b1d54311958718ae053401d87a50f530ebc64247a5806a16e4ac38d03188a1e9460f805d2606040c3928c81202e174c8fc8589007e46c469d47a5ab0e311468181ed0e7a521415385d31732320402c81028eab561c619862381fe1d543118c532ab6316a311c755029a188c3d4803b01fe340c5b58c6918de30bc02395811836550c3d283af18811e963f0882d104e2f1c3d28baa8fc308dc3f047a982b2556c5b946238eaa053407f87a90c4631a23f0cc2f2b02306a311c035007616bc07f8d030dba1b6461795811836550c11c805d0c4631047568c6d0bea1954146819d1da9188e07f8d030c4611bc63547a98eaa1ea4aad8c93075e30da3d4c3c50eaa053401d85af1a061b7436d85210a5607b43d4955b18921f842d585d3097a09046818c49006a07b436d86dd078a16bc3f085ab0ba6323c254846f0bc218ac6118a4b057a1cf23f0c5ff0bf6308caae8c908f531d540a6803b0f521764ac147a98c0202049d6803b1a06) (q (ReplayFast.packedGroup 6 0x2dcc5f88be316ae301667c80eb1ab92fc607380e9193d2f8e65280eb1a692d5e00f802516ad2dce00f80251a86333c0728d911ca22d5ea8780e28e23216c247842d0966238c36c89370ae22d5c314871096af005c01280d116ae451400f802501c6543c6af4b57803e009407580e71952038ca878cfc8e231c4444748e38a962d5a2b9c2bd201512ce25985a10b262fc431a90e30b36194c42d893711c6005c012854b0ae62dcc3228f850c5224642168d3101a203ac6be4b738a96180449f8be31149238e2b285a10b262fc431a90e30b36194c42d83c7079200942978b73127e18a49cf93f9186a0af44714b738076180449b859b0b260f141e1864518d2316c6438c0b0c5248748a087a31fce2dcc84d8dc497e3438c2cd885b0b26122c3074bef927e40244714be3872a4de25e7c8e71115216e42d85930b4a1c142b28579076a151c1cb8bc18d261b5a467c6290c56233a5cdcb9b18ce11f4643485ba1c6216c1d78bcf126e005c88385650af2152c2a48bc1219a222c48c8629017635ea5e7c367078a007c00b83c3279d216e1e2801f002e0f0c42d8435178f0d9c04a48b18ac2139a42dc36706c624dc42d88b10b36164c00f8017041e1c141ae90612132077ca96888a978316842c984650c692ece2b28b998a9615e25cbc6b901ad2e5628d81cc926f005c00f8405013210142cd8593078a0f0c49b860f17152df6014801707860f245be81449717103c20c84151ead2e16203840d1a1d2df625e854f027d0f6602083d8966318a449d4a6f83c6239a49bc5930b3610141e28937080e104c3078d14926b18a449a493787860f142cd84051a1610345378d0e88d3104c68a427f88d209fc06948f5878a0f248cf486b8b42164c59885510c6a12cc47a85510a9e146c2c985a50d261ae41688b9f07920f1427283c3126e13fc278893510d618a40968b539ce212ac6da4937878a24c43148b531cfd23d62a8854f0a62146c2598029003e005c1e1802516fa18a449b8931096e13fc5c281c710c21fac94c8fa324d223d25bec4b3078a0f0c7388e7f1d3212a44a3893116a61a545be85550ab22e525bed3632a4e1fa41b48fa10dde1c044a54b53878a0f24272930700192cc659888e70966227c28d84910a9a22541e283c909fe13c4424816511312cc647384b3113e14c428d83c5078610c47c787ed0e62076c06c808101e112ce47385a10b2612cc59885490a9618d49c9888e966312cc867492b8d8a534a259cb310966239c445854b16ae24ac2d0859b16a615c4329947096a72cc425988e71116152c5ab892b0b42166c5a94b3191ce16842cd848b1662223c2a58b57171624fc5a9c6530c8a2fc2598c48b0b42164c31a86291d3a2fbc2b844b3966212cc1e28be708122d4c5f644b396fa15c41e28b53096515c61e383c90ae215cc2974b7d96620f142038e8491cf2df41e183c51cd6239c5a9840d1cdd2df6473840711ce0f145a984131cf92d4e2028b378b3629be2c9860e91f32e6433d48e791ce23e438889471c7a2e7a388c711166e29bc5a988f91fb624c247ccb7d172e239c47c4b9787860f248138b7f1791239e2a288e71f1d2e561e283c912864c9c4a548e797662e5438883c30fd21fac3f687770e963e8c5cb8731101e19ec9a787df26520424057867d0c3e1a649b888b911ce036c324829b01e208e433248e791a6188c4734bb38e222ecc3f5874b1f464d3c2259328976715147c74b958a8a2e545c2c56f0aa62e125cac71107861fac5cb8b9512612e161e283c90ade15542ac8935264e24fa47cc029003e005c0128fdb126d1c4659883950a8a00a400f80170786009438888f9172a1fac7c78937087a4d2c05d8f1291f31c445e38b311782251a388cbc7166229bc2a283c90e221f7c419871f0f7a19ec08494cf1f1e251a388c3c31cf22cc45e3867d1792251c5c285451f1e1fac3a5867b078a0f0c1e48711032a13e44a18e5b0d821392388cb31178e19f45e4894714de2e145d985451f1e1fac3a5867b02124dc446981b90b36007c1e188670e2222e447c8365073a484c1c1921906ca4b3472d8e35085a08dc7374bc98a9a534a388c2d10b36164c1e2801f002e0f0c1078bc906be1b048308e6b1cee38d4035871097930b44014801707862f245f182db18022f3c6e14be38052005c1e18dd7187e2f3e9ee814697930b7416f8ec8978f2cc42a28e3d173e155c2b787eb0e963e8c33d84ad0fbd2e162a2851b0aa62e142b787eb0e963e8c33d87df095a0f1c1e185530a8a146c5c2856f0fd63e8c994861f0e964d3c0578477172a2f065e08930970b2cc41e183c9173e38f44a38b8529a52f061ca85452a4e4a44314851524b92cc65d98b31078615c42b98be31f992ece1e18e6c96a7122c5a94ba5872e0eda5a9c54916a52e7e0de8902972b1d2c7d193810cf529be5ca89270a8a29bc8194b999fd64ca25cbc74b1f4619ec25787de972b2e542a4891916fa247c2d08593078618d43148b371ce12e562d0859b24e624ac329864517e22e2e2b28fcc96fb0f0c1e4854716fa2e1625f8b7f8cfa04249fa4b7d87860f247b04b578db2158c7e64b53878e0f0c97384710c3e02bca039328966f12a425593f496630f0c73c4a6f9f461d2c1e187df0cf619f408484ad0986247a523c6130c2e0ada48dc111021a279245aca5d13ba) (ReplayFast.packedGroup 6 0xec1bf85270a420e0c0b283c507860f24a69833711761b2c35f830309ca2f2459bc03b183520b65ce8c6f08fa324a1d9cb37085a0dfc29385210b42164c31b83b309da20b45e783370d920ed25e7c59300760dfc2908383096605941e183af0d8a1afca6993c911762f3c60dcc01095230325e7c3c9078a149c2728bc989e2255a45dc62b11a520b601d8527078a0f246048c8d16e2308435f823109ca20b445d43b386fe0ecc36583b087670dfc2938521066e1b241d948518c56214248bc5a10b2618f44678c7290d70e1448b4337866e21aa5cfc03b05092df677882331e392d5e0f18880909329bc4244b538b26005c4768251050e4e341074b3186b6362a4abc8bb11fa07dc46b4905920a49a44a5494f874a37d24a3c399248124ee2d085930c6d24c61e383c31ef9249e1cc8fac923f39b4a198e88922f00ec143491586d24a42481d5572a7d23b601d838506fe0af414348e58b42166c41b865291bf0af485748c38b42164c1e1937b0c6e11ca44fc39b076120de014801f106e15ac38086ec90e718a447248378e020d9c1dc950f1b1d1d3e38092aa8ddb0bcc0ec46df8a36131234bc53903c63aea32ad01323690f362a88fcc82cb059405941f9a35a034c94c41658dbe227c0b29365128e16842c980170b4a1c040fc893b235a3e54481869311be084431b86850c56230c77541f98dbe227c0b29365128e16842c983c3089218a431a81f9080a0f3424a8f5a83f318a44ab816506ce249c0fc8d8b11da1954323883683f3112446f839303f119564ab816502f216842cd83c5003e23b432a8d81074e191c7878f6d0dda01ac710416581661a5c3a789030dbe227c1cd81650b42164c1e18b7d098607344a385510d0a18d45988dea8e9f1a5c36f889f0736164c00f85a50d8a1a4c49b854f124e073c40993108d2f1b7c44f8f87128e14f448a87010e9e3e5446f83930c561a5c7d3474f86c61b7c44f839b10e616842c9801f0c6a2cc4a32874e922b1b7c44f839b251123d60b1884291e31a449bb4335825e0cd2461c1f71185231e2488e8890cf124474546df8a8a219c47686df12060e340b283c7078602cc38088e712ae077c32388731c964b6449d894f284620ec3a58fa303861b9493480af0c3e3df44a348678dbe230c481886706ba362c46f88b983ee22a67e2862b10621dcca0b48678b26005c36f820f1186245436f8903068a0b0c0dc81650052005c1e1854524ae40644a3867d10ce0d9c09f84c290cf164c2d08d8b11be18dc0fb862b1d9d1b7e46183971152251c29f836310ce239c36f870112ae4b644a788b911da362c46f86971fbd22e61ca8165078e0f0c32383a72846392c41d883f12761d2c7d1877d03861b9405780e70c3e4afc14d8477048e085429090bb12291b7e433839705a21b7a433c2d110ce21ca454c2d111522e7c0ef887306c23ef2454c01f07861a4477984c28ef346c466b416582ca21cc08488a9113e1de40888335128d1de6454889f12063e1c3bc48a982ca21cc086886783be2e7a3bcc16510e6251c088818f173d0cd61e183c906690c161cb830488a34a4431488310f76114236fd2a1120507e61e283c326f21804248842e82cb24dc46181790212164c00b83c3079200940798165097e130c96090270a361a4444f8fbb1206083c0dd8915068a0d9c0688d611a9a07e43bc4165878a0f240b2894f0212164c2d289470a7a0d9c0d68163122a219c33e8693292e255c7bb883b1f461f7c36f889f235a2cc2433c10906ce06b40b18915078a0f240b2894f0b3616941e180b30e02255c35b869b095612b47b141658ad20592182c2c506aa0c122dec2c506aa0ce2284c36325190cde7e683c318c200ec60880410b7a0f14637859b003e0f2449b84b3097a455425487a30f4e251c84d9045066e219c27c8943217a23d48308c28866f24dc48f83c518de0f0c630803b0db2166c2d281790016142445c8c990992134463d86b717aa0d7c19b86d7189e10b4671486b878e0f2464b852e81e703cc16884b30b36164c00f80170b4a0f0c1e48367041e21ac46188e7113e4b044a386930d0a3994715822f03ee395472088df057a3602435c0f306ce21ac38092ab076a0e642c9801705a2083c4738e2f10f607dc43f486b8a6e03cc1c7886b110e1564473856f0fd63e8c93486e3112a19f45e49291111d221e47388a490d7164c07982d106ce0f142d283c307924b04349886b118e252c34284f11cca254c1a294af122d21ae07983670b26005c168820f07920f0c960838f0ab2221c342886b117238740fb952711a63e54498488781e614dc1c78885a0461b8a435c593002e0b44107838f02f224dc1e283c305b61a0c3428e1f11720d14a93890f155a058c6f940f3926e03cc5e7893701e623c49b2812d235a247c49b89190b42164c1e186350c522d4a079cb570aae14dc2b787e91f42239c44283670b36164c00f801725b20ed4380886b01e602040d981b102c64184443812d041e22a45b9c8c11c6503ce96c87ed0e621fa47d080f101e6036405792db201e221e44388a51eee2262442c39b072e22125abc4b3173d238e45d84f11171216e07191448e231c4465080e91a6d1c4607580e7194d15c66688d4501ca364a259c4b31f8e12cc80684b30b42164c31a8711002e238c01280d110b6123c21686d90ae2))) (q (ReplayFast.packedGroup 6 0x313c01d8c11035e2de411d80330b8a171c64b8c61242e1d6c82d919289af002c32e81ef0dba1b6c42a8c850be6135c2d54855807630440d78b79189e21469a4819717f119761868c4f007630440d78b7904760e0c614833b06721d144284317989e00ec60881af16f208ec1c18317061a1974614833900fa21466378e0510aa1d9232ec52700ee4f6a26bcc4f007630440d78b7904760dfc1c185c50b8e4e9464b955505b6296218bcc4f007630440d78b790476149c295865d00fe01ec6378bd5030a214464c84ef062e135c533485180fe31bc5bc803b18221b7436d85fd217e13f49a48c848cbb002c02b801d189e1b7429685270a4230a44288c990cba31bc03e90a717aa13f436b85d10626321489e8c608cbb214464c8c29189e00ec60881af16f208ec36e86d90bd621843b2808323c20a345ea8075173a0a5432e8c9290c3313c01d8c11035e2de442ad13725f521466148057189e00ec60881af16f208ec86187650f66214403e885518dd2146627803b182206bc5bc823b1852015c86187650f6621544288c6e90ab37145bc48518a4e01e40ee4849801607bc36e86db081a101c6428c610be6171c2d548378bea1b6c36c86b709920fdc2068f7519091f563ea93091166324a0d7c527035e20dc627803b18220dfc2908383265602645c6804517720c040e882d913ba06ec5fc483798f6313c01d8c11070a14b41bf852107061684661822f17720c0461482d9220201c49928b8d00c2323414584771eba3182396c3830d2a0cec84b45a1807630442d08c4f047608bc5bc8c290b4b011487d45a1801600ec60886dd0db6149c290852b0b422de411f8231190a30a40f787430be62f542d586c90b8e325c63084bd1ad212a420a8c9909d2134c59945a1834e02722cdcc61191a00ec60883850a5a0dfc2908b8d051611dc1318aa88b270e041be8300896713f430743c983ee09a21e3c91b11690f161e283c7150213e453f43c789fe13d454243c592f625fc278897c8787002c2e79312866b2afc27f899284e33e84834417d89ae32620b2c557005314dc2b740258476361a00fc3950385005e28d939e801720dc00b84b30b42164c00f800b0c6a2124463400b80163e54443401f803e002c7ca801700160e64472859b004a0af412891d92755007e3228017096623944334017802e002c2598165066a07947ca883710ee12cc0b2855910c2002c1cc85a10b2618d4314933f0e5a215200bc00b0966059447283c5003e0f0c1e4801725b205f42048837119a00a40f18b57114a2264a1183a70c8e20fc8f9880f10f6187c3148665111e180430384f11116225421a8931204e0684a04402991ca002c0be8409004b12cc0b28537110e16a41e34017906e002c1b388e502fa10241cc801f004a4904868800b1f2a16842c986350966059496c88e502fa10249b283990b360f14014801f002e16947e181cd201e083ca04827102c6068435b88e3059e296c1c389350fc221243238872909318a449f472f857a0a12396c2bd16a6362a377c355210d19d62ac92e08b530e9c951417d801623942cd817d057a094459893aa82fb00a400f8017004a05f2204c2bd1fe10f367218ea1052a36521e3ca6f110103ce2ac856e8017002c07984b302ca0cd4473887f066f155c8fa433583ca2122132c3692489002e00f80f30016005c19a826500520e6c2a881cd028a0d8c7cd80950b2608341da85a10c6e0cdc1e684b302ca166c2b483c720c2238c52d88bb09fe21421e3d0bb2a0a1ae49e94335801603cc1328337079a15441cd85a10052007c00b802504b6038c0e681450ad2075485d8176801712cc248800a84cb09942a7892b003e03cc00b8095001612cc1e283c30ce9099600f80f3002e0254005854f073612cc1e283c3076a124c21a86c929a507e67c98b7d045e522a079c00b096616842cd8593003e0f1c1e180f31b02418496d8fbb054e146c204937b123103ce07992d9106e002c25981650b5216842c983c7078607e41ad92db26a23eec0b1893701b20dec162851b0d2a34ac35c893b0922536c0d88477010202bc0768537119a1cb43978fa10ede3e8c48286ef06e20da437288bb09e2235c4ab826483f3002c25985a10b2607e419a937b0c6e24c424841f98966059429b883725b2238c1b380f303c607e427888d3121e0e4c41d8fa311761b920fcc0170b2608342d283c31222250c44c81f90d2623f44ab83451da124164828bef03c646b4452490f9296250c7bb890e90f7078c43d493786b6058c19f4639854e18e248cd4c7092107e600b802503f1233e1b092c8919b15642aa89529187156499f482d9f461d32005c00b0b42164c1e383c3118618dc8fd4639a1fa4632204c39b2319002e005859b0b26183c2d085930c7220b400583c507863d9c7ad8f73081224644668017004a034c882482d801624dc466862d1231002e1e183c5085e16842c98639080a0f141e184310e720014467882d1ece3d6c36586c50d7e17047a18cf1001a514c005491784c63caa416c5a10b2618e44678f78866f0cdc29085a10b2618dc9738916866f12cc2d085930c6e0cdc1bf85270a42007c1e383c3105a11dc9bd8493262207640e681a128c920b6259849087670e9c32680db20290cde47283b30b42164c1e28637173623941d983c5066e1b1441643378966) (q (ReplayFast.packedGroup 6 0x8ec29391b704fa2ebc64080fb0b9631f497782b4865f01ec0f7803b180e2dbc0198c450476319402f9591065e05e404787250e46416484d921719021ae48c38c82865f3114ac88b6f065e00ec6038c4506fe0e0c1a08fb90606320416d9573134d0d0601d8c07188a0dfc1c18301263a2eba197c00b16de319402f803b180e08ec2938c571206361c5d780fb14a20ad65c3804b005602940ed424f813a06bc638803b06fe0e0c15a955b00e631fc197824f060204c404c432f8076301c622852705b2336c5d7424f97da0dfc29086d90a56552c0d08baf039a093c62b84bf0956191458742b598ca2fb401d8c07188a0dfc29083830a56552c0d08301175e073416c824f18ae12fc20384ab15f5093e5d7803b180e0e141bf804926120c2463e8463170e0a2c0dd826313dd06be0d7824f02fa0ebc61941e780be103c71041af868205f419781af182a079c2cd8b6483cf1b042f185a1047e30ec20c930d0ffe426c6e29153185d06be2f181e70b421b642f08233035e2d9436386c1187230ec3358419115e29d430488010ffe1fdc32d82b5232a192c61b41af8bc608cc2f085a10bce18243ff81af056b426c36e955b185e430485e85f50f5106be2f38213070a1b6461b82b5035d179e2068413185e30b4aad9309186e197c61a45e380760ebc5fe45a18d8e135a2cdc5271042076226bc03b0b6a16c4606441188322db21a0cc31065f0ebc0be431780e2206c15389248613148429590b6849f1b2c0be422d8c92191457741af8c922b720bec03b182206bc1848c6f062e321419785a117720d0463085c1080e00fc3d1909b02fa30a42cd90bc82fb06bc1848c6f062e321419785a1177200ec608834118c21704203803f0f46426c1278b79095614ac29084bf0e86135c1168bd502fa2cca127c3431b8a093c64c434180160c246378317190a0cbc0d785c70d8632642f385a1177200ec60886dd0db6149c29584e5099e0d0420889210f6216ac89385f3185208c40358b790092475c5ea831b23dd0d0618b8c850b8e0cbc2d0830918de06bc290852b081e2de402490d323350cbe18b8c85061231bc0d785270a560cbc361859b09ca0d04207840716f21b3c630434197aa32641c1884918520d0418d8a66865f0c5c642830918de06bc197859b8d86133c64c432f862e32141848c6f035e29c41978c930bc610443da846b09ae30a4035821b09df1b643268a7489af149c295874309cd104685e83f7185201a43a18bd4865f002c5388317190a0c2463781af0076304436e86db0a4e14ac2f688ad0d9216ac64b85ad0b8e318419787af217a30a43a184fd09dd0cbe020901720b2053434281fe862f0c2463785270db214ac206831719260cbc64c84e5099e191459d432f835e00ec608832f046608fc614822d16f10cbe18b8c93061231bc0d7840d0bbe00ec60885b50d7a182464b88010ffe416484d923722ba11f45dc8bd5173a068c07d833100ea1d7c0bb8c29099208b498a8b78862f0c24637840d0bbe06bc01d8c110db61b6418b8c290bf21044197822d0d7a1adc5bc8c97099208fc98a91631011104600586db0dba0c246378317185242e42fc81ef081a1804293852b1932139426786cd1e6e17445998c6109562ee42d08a70862f103401d8c110b6a08cc035831719324c348b19186862f01ac01d8c11046610342ef85b5247208743ff830d213620da184c03b1822135c1848c8504660c5a184c4d70b422ee42088c99035e00ec608837f0a420e0c29585f10d92325c18482df0b36318426284af11ee54342e18c8d040319ac2df946d10321c5c31582008b37002c5dc803b1822325c16f838306fe0c2436e86db0a4214ac2e385ab098212b447b44d78822326429383830a56135c630859b17aa13a4269840118520d0418d8b1b08261054642840316f1166e26b84111932166c8288c848b3700ec6088c610b8201040d786db0bba104c23788272076325c5dc880105f203ec0d190170d6a053402584a72822166a26bc411035e135c2ff85f1190a17bc32e84190d9e2de232ec41109ae17fc2f885ef185221443ea8b788bdf32646428c2917aa134c18d8edf0cba1b3226bc411193200ec60885270a56135c64285b50bde4c343ff865b10aa2f542749147080230a242ac41109ae17bc0d787d516f221440438c2890a300ec6088c99190a16d49868033100a44dc02e808f03322fe23eac1af0d9f01248eb45ef89ae321420c8b7918f601cc3ea44d78dba1b6c2e390bf207d10462938ecc862f454c61441af8076304462781af16f208ec2f78c850b6a0c5c2088c6f0e8a2f5420c805b2672385c6144411807621446084317807630442f78c850b6a135c18b8c4f035e2de411d8c990bba1b3c8a98c6f08224d2488c8179030a06443ff8bd51772426c07d90b326291b3e2f78c990d9e3214627803b182206bc5bc823b185246a43968761082e41646308d4f0cbb3ee45dc45ef8bde1b4400585ef193206bc5bc8c4f033a00ec608823b00661b7436d85c50cba16aca8685f318de4bf4614465d8bde32640d78b79189e067426b803b182207bc61483151b12241c16c841517723ee463045ef8016313c01d8c110dba1b6c1bf83830bde13f435d8f750b56325c18182db11dd135e42a865d09ae31bc200838326421d1436a48558cba07bc26b8c6f290a) (ReplayFast.packedGroup 6 0x172c3168c66867716d436d8b6b16ea46e488c82d11002405c82c814d243a4c3c25386930b9618bc5b84319847a09f42da831918d60cec19ec801261a1ae4636433ba36e0cec5d54319847a46dc13e85b5237244641688801202e0534253833b22020c6219dc5270612076218cc6db176a2dec34985890b962ec2184c0fb0342011435a424f807614b429385210a56300481b85b300762ffc2938bfd17ae07640ed890b054e2d8471b8fbb272908ae8a98038840300e405f8201017e00e420c840d22a62dac631930918ce03fcac08c2e8403454caa64039817e06bc0be803b070a0dfc1c180670072080420883090632093c20c8b6116ea104c5b485d11f720d34115830116b22dc45aa828b05b2098c522431988322d9a184c41916c5093e01d838306fe19f4181806708322d8416d840d0b362dac3a2833916b60c4c52b4201840202fc0d7803906120c6401d806706762d7c5ec8bd7033a4d2439685b517ce2fd43a2824e867729cc0cd897725b2515c09790a48633019c01d8bff16ce305c5ef85b5006606642f0805d0b050c26382817c840305f438281af017e019c01d803907060dfc1808a5905ba19f4290838f14e614dc0d981cd0dc625dc4f088330e3e46d2033c03b00ce08045ff4067807608f411b8bfa807302fc0d7817d0072019c100954b0f220c2460b8ba3032a417a184d54b0f220dfc03382010bc20cec5d38319007a012418485d12112466c0bc8f8d067a5544ab19540867b129c2da86dd0a5a149c91c81db1002200c82c90450fce143412e856d299a4424148433b8706552c3c8803b06fe0c0435c8067040216d419d833d176e0d3c024908906a210345d68bab2612556c5e94351ab322eac96c9082869f178436d85210a562ea425f8413227a400434985cb0c522ec219ec3150d722eda19dc5e10b6a353c0ca82d9104e1d6482c905510020d3c91c8315081a1ae46368c7918be4c24aad956886332e9c4138c3e80cf00ec5fd85e117fe08dc29685270a4214ac0338bbd0f222e840ca882718021ae4607831506321d8c7029201206e018c5c880f51816197c604930900090c6611b905506a1019e2f0823700760c4c033913d18023ee45d091e90d72134c6074039817e06bc01d852d0a4e148429584d700722ffc5fd823706320b743c88bbd0626019c89e93391802103400290372ab64c24605865f18110c6601d8bff17f608dc18c8bbd03120c4c8bc4319807630341c1837f0606180429685270a4214ac3c884c1174212b457d840d0da61d1481b4039835e02fc300954b0f220b7418c86d30e8a00e461284ad17450c66290852b07061e4426082dd00760dfc181860115f64f0419d4039817e17840d7954b0402135c01d838306fe0c0c36c833b24722c0440087ff20b2196c0ff81fb00720e4c31580010436087493b82490c8e0c643b6433b80760e0c1bf8303070a1484295954d081a01246318c6b21124c240d08c6709820c245d58463095a2e0c1459110849f2f6466f8bba840308f41198c16817f06bc0be824f04021b1405f84cb05b90cbe63582db188102fe127817d04021b14290852b017e171c024919b0996130205fc383049e05f419782010d7e06bc36280bf067600ec1bf83030dba148436c852b097a13bc5878af5074a0cf430f85c30c6e1c14586855924060af4565433d8a56148425e803b07060dfc181852d0b420cf2277c383067600ec1bf8303166e178c2548c4b184a13bc64a45e387060cec61f8c1909de317a2d0c6290c562c0c54c8477013a4cac0668ce100de06b219ec52b0a4212f401d838306fe0c0c6238c591912302461084a9045e297205fc03b07060dfc18183850a5a149c290852b0be64404a1e93250c1e0a2c19e85c70f2212f423b82dd20860d0462c8b89017e12a464440bf9532284c05f8b02868318ac3148a968403093c0be81af00760dfc1c1834116ce2d846b486c516ee0c0c5ba82db0b3617cc992860f16e2171c1008b688b372ddc01d8b6116ce0e0c5b1833b09df08bc97f4341849e0cbc0be81af1ad200ec1a08bff000a303c2778415081e30048d98c0289df00ec29685270a4214ac0ed84ed24122fec81b823522b10d063628d6900660d042e391b323be183c2f9859b09de08ec1188c168b37166c2078c408b37103c63582db2b2d13be1c185f3067614ac29384e50db229d43d28a7114ca1a6c3f08c4d184e13bc0ce951286830d04293823b0462305c27681da868314ac3628521097a00ec1c1837f060635a429383410b36317464a841503b613b43968c248b3700cc1c182db242e568c52e875b2aa6416c0ce919309e625cc62f8a5f0ffa4c8c8e58c18868314ac29084bd1896568c61f841516cd0cbe0d782fd86fe0ec216ec03b05fa2ffc60682dd17410bf685682db05be2e9a15ac03b181e0b645db424f801600ec60381af188a05f436e86db0db20e0c1278b6f047600cc15a8c1f00ba0cbcac882fd19060cec18a90c3115629ac3b09059242e32041a085ab0bee191463f43418076301c01985ad0b9642543158c7c85fb307c01d8c070066311411d87451796061418986b905fa3202197c1af188a05f412782b5183e00ec6038b6f04761cb436c8fe714e90ad629381d903de2dbc03d832f0e8a521415a841506810ad662282b50683315c2e886d2856b002c0ce803b180e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b46198bfd046630521d5c02706fe0d8c1d840278d9a18ac0f881f3004e0e5c1c34027908a07c40f9838707560e6c00a802723ee116c09f87450e5a36f2422c3b107120e5c1cd884511960ee443e81ed0e0a1c0446d88e103c615642a287192929211631586cc8fc318ac453472d8fc21cb444147e19092009c00a813f03da21143f081e1106e21e2424c87d11b607844264845917e21bc44d81f7021a36fa3f0c84b03ee1cde0f68ec68e5b23fc0f088568d9b1b342d185950c6e3942366cfd50736005401180cf072e07bc0f6845b0e6e30146ae8ebf1dea3cac366872d1e5e08cc1e1472d885a4b2c24a46cd803a018231ec1f103e6169e1cc8386894b0b0c089445b8fc216542d3857b0d26129400a8027028a116c42b886310961a140f781ed0c7a152488a8845182604546e382311b9d18f62d1859503de07b431a885d0c523c4477582311a51129600a801d0129116e3f0845b0af6005401381450e0a005400e8023012a1594252939f0af253d42908fd5075215fe0c78199033632ba2bdc5651edd116e01387e1002a1cb41cd813f08b61c142d185950b4e15943668f6f0af215242bf863d1092215c4228863022a15ea424c4b711ee2244086857a8e5b07c40f986ed0a420e1a376c70526c1116e382845b0e0a0e640f881f30dda152487485788ddb168c2ca81f103da520431a828a8af736d46dc86850e5a18bc46844a58dfe1bb222dc5650a963d7c3f08015004e169c3a3857b028a3f0425281cd06fe0e8422d852e8ddb007401385650dd920de2d185950c6e07b444187f910fa07dc77747e18e0a1f8240dc59d0b2a07bc0f68e2f1c8a08cc1188e97228233523f0c36726c215f42ce85950b4e146c3f086cd0366450436b47fd8e0a2eca38cc74b1f46436438c47f98c5621f23facbf117c51f8600a80270a8e152c0a347d58dfe159a3d4c5470ae91e9624585748f2b05ac8d544e789ca139c34a814b24b51db6245857c8eb30b646a7819521011d16465884d021a21f239bc5a30b2a18da396c8f30d0a24b21e1c8a7017221e2166c251056e0e841c382cb059a0f0c06080c700551c5e2f891608df302f405d89fc8c47188c3f546dd81e21fcc2b746cf970a342a366cf6f0d251b1e2ad83f3090d07ee0fd92688d6b076ca3483008d63008400d84d68d5b42842e59106878709441598fd307860a12353c5630e061be2334c74b1f4645ea32ec4c1262e12f2325c74b1f4619ec7e586e28bdf152c94e45ed865a4e522f3c033046201743fa92008bc7024c048802a8ba316cc02e82392476455a2e5c0a50096002a2d6c6ad04e916ae03c90408b43184c2fb817c8b3741248498692844b158411241818bf20aa43a082268017002c0c04589801619a22c1c00b2a2114b600593e089df002ca9044d780164ae2265c00b29b1119e005940a8823002c6f343ff801648f21f6c00b27cd0e0e0058f3686a3002ca5c434f80160ffa1a6c00b26dd0cf600593868677002ca7d432f80160fb2192c00b27a10c66005917c862f002ca0f430180164d7a16ec00b24090ad600586a684e3002c846424f80164bb2115c00b20550806005902c83fb002c86241af801642e20bec00b0b5500ae005802a829b178402e85b5047600cc0a6920102fa023c1a38737247105f62da8150829b17842da823b19b903fe81f8597088d02fe0288466807301241f44001801600040a6803903de02fc30081af0dba1b6c0be86d30bfa385c2d581fd0b9a080407f8c490cbe311a100c6d91fd905f600581ef0dba1b6c2e89485217205f40fec03b188208f4601417d807603fc5ff8c49047e30ac5b3831708fa2e4a07fc03b047a09046058bfd16c20c5c23e8b90800300e48a9800080cb00cc02d808e8003002c0a68201007207bc05f81af00761b7429686db0a4e14842958001206e177c07f817d03fa17f42d587f90b5a0b7488c80530ffe426c8ae83f7177a019487280fb27a22e420fec52b0a5a00ec2938521206e03fc2728a7082fb00e4000852b0a5a00ec2938521206e03fc0d780bf029a0804300837f070605f434a84e515fa52c4369417d8072000401d81af029a08040f786dd06fe0e0c60785fd0ff20c0c52c40ff8076132426784d1181e55ec5de4001835e0534100803b06fe0e0c0008fb90602296400581af0072080436d86dd03de053400085d10b563ee429585270bfa139407f916f02f907ee138882882fb310416c8baa81ff0ad46264001801602fc0d78039029a07bc30086dd0db600042e687950b5500060d780bf0b6a00e4100860101fe311c6338c890bbe446416d88010ffe416484d86d303fe45740008bcd07ee1324abd40ff801606bc05f85b50072053410081ef0a4e03fc19782dd0bbe446402988010ffe201482c909b226e07f48ae817d17022f0c03d90ec82fb0b6c97d8bd116ea01ec8c240ff80760e0c1bf81af060602fc2da8039040218ac0fd8a9520b221ac4009581223203fa0a6c201007202fc0d7817d0456093c2da814d187e314c11e85df223220043ff880520b2426c89b8d4f22ba4bec5d48bc50f222da20a6c527029a310418c823f18562d9c038809d03b63eec83a43198bbe16d41929119104e2d9c40087ff174e0c2484d86b0829b16d411e827d06320cec1928c6b067a01042da86db202e41640a6921d261e07fc25382d10d26) (ReplayFast.packedGroup 6 0xa0217fc065116a3a520d5c03100ca3a540198e2d245e399c0d58e831072390c05f807710e6395a0d5c03100ca3a540198e2d245e02040a581b11cce06742e38053083a419490f92071f72466c00d8e431d4a129c11a878f05a236647ca813e8067019474a803323663a0a019c0651d2a00cc11881aa8067019474a80330357390c46588b51b2900ce01880651d2a06ac01985c700a62fd46458e011d1e48a421384591a8e466c25a80e503a636520d5c03100ca3a542e3805307d605362138e8e828316fc01992fb05b608ec3ab4065806201cc202814d1c8606ac74185df028245dc75280651c5a08fc9a48809033a061c3ff8e671c02426c03d832d263641fa032c031028201cc0a68e4303563a0c2ef84050baa019491091ed00f6399c25395ab1c0105067478073080a00c423184611a8e00340a08e2d047e4bbc0bc818705fe38020a0c45f08c601cc1ee83db029a390c040803100a60194910801b00f606c47e08140829b053472b83fb875e3a9a17fc0fb00a60f6c231845f0f59053611c8073080a399c0a68e571c5a0bfc1fd8d4704f23664747846323da3e1c06a42ff8bc201cc20280310e4644dc32d88050b0a44b47008ea501f645dc9748f9505fd0fee01784052605019672b803100a60194120823f1cce218c716406580ca3c0c750406583563a0c2ef8073080a00c402983fb1cce218c71683fd1c02061c8ae90b100c90ff60f7803100a603ec1969063064a11f46ca43fb806206749a48e2d0baa46c49978d47001a00bcab741ab8bb601ca0aac5cb1a8d01ce03983430c0200c47dc86d280e7399c72b80311f7218045c7405583022242018ce5707f63a546dd807319a610640188e8307fa399c27181ab1c5a015425d81551d4a390c2d882391db506ae1fd8e951cae00c474184e300e6334c20c8dbb0b6a08fc0d58edb1c8506ae1fd8e9500e6334c11f80311d060ff47338dbb032610648d281ab12ee176e20d8e8e89c717842ed8e431d4201fc78143fd80623a0c1fd8e9500e6334c20c8e571b7609041fe8e2d029a46ec3ac8e430bb60c3475082a909c10ff61fd8e9500e6334c12080311d0610646dd81551c86178423c9137100a45ac00693351d1d00c66dd807319a6064c1fd8e95083200c472b85df07fa399c12091bb1d9638b42d791c100190ff61fd8e950bbe36ec0398cd3032610640188e5707fa38b402a84bb1d4a16c42568ecb23a208e47008e4300f6218a1fec193269101ce1fe8e2d00e63a0c1fd8e950bbe138c2da8e571b76234473388d30f66201430482331c86431c750865f1d1e4c2400648d387f63a542ef804922ba472470048d1847a46ea039c049083e01cc04c48cda2a6390a271c3fb1d2a10347418e8f2612220c17a800c87fb0fec74a83fd081a3a0c0ac8e8e87fb138c7418159083e0ff2271c4e31d1d0ff672b836f0092175410791b105020ff42a684750d22513a271c3fb1d2a177c2ea8e572362351c0248dbb08525014a9980991b2a390c03781e909c6380245dd1531d0522b66ca93471d06171c21588ac87f70fec6ca85c71d1e109c8ef91b31d4211f474148b59d1e171c21388ada3be224623e8ea090e7365479e80e51a8d0fee6dd83fb001e01b403c807719a63a0c7218031116a38b472b91c72a0e22b42078873216242f21fdc8bb1c5a419474188911c8601546dd88cd19a600c40c9840f1cae471ca8388730e4e4114747842709260a042b683fa90e74c0c4398e66919b01542159404917736ec45d8e43119713b472b48bb91763a0c9048e8e917722cc669803d1d1e48a46a38193081e08c402e808f25de1c8c006918f0022478a45ac8b319a608c4019807500f238046458e82916701b48df43098bd601ac18487610f5e4804ad490bc8bdb431c17ac65f1d4105fe2028e7711663a0c04f8e43218e3a840bf8e67047a38b41b7956682ff431c75085df02fe01146dd87a10f46426c8ae847d1c02365415385ec82ff3f248e48179034e38048e784ab1b75027e2ef8233046e38b4733804706de027c8e4800d1d4a3804254915d239e1ebc0bf90171b76185417a8d4704f24712459c4231d1d22be2ef9475104e1ffc6dd909b100e457470048ad80ea01e430848ab89fa53da081c41502052296009800f02ed228608481c287af0f5c002489b922e356a350c1c50d410d361ac834c82ab00ec0aa40bf807602fa44cc40f170922561a39516912300ec913479586be1e52447c39929cd1ac600986b0911700ec8e945ad8dfe16b22e4c5c92a0521ae1bf886a910f18c49c148838846423a440c03b181121fe01d8c0a90fb00ec5fe42958076304212fc26304bd028e14a80a28bfb17f4a6f487b8abe3e7a43bc27b27e121ce01d91fe90df0e9ca16431786b20c5a433c3a71f65218e01d91fc870b00ec67b4319870a0c622b3c7010acd07cea0e803711e107c60f881f30db20e1a430c14b09491cde0f787371dee08cc799463d8c7a009a42ec0db0d2d215e47092d3114121561c6934a90a30d7ca80484d8c8e41a410a8fb090930ebc722458b8d061a042c54575a54e15d2422c023273d1d16a398ea68de71b2c72c46cd85861bca1d5c2951d810cae1c9952685fb07bc0f68ec706563c82013c02706fe0edc17e83670756116c01386cb0d9a2f6c45f81e510950bf617e80268e5b109427246cd83de)) (q (ReplayFast.packedGroup 6 0x3a942d980652346129c0a8805519a601040128e95006239dc02c81171b7603948ab8d4702f206740c3804b1cce1f6470040658082009474a80311cee16cc7ff4063972a076202ac0251d2a00c473b804100663a3c21188af1d05010602a800d0082018c66940418082390c0128e9517ea090411f8e571cce019471640638066009474a803102fe395a020c0251d2a08e41198cd3008238b202ace57006600c40128e9500aa390c11c817f19a501560128e9500aa38b411f85ed19a501560128e9500aa3c0c17a4055804a3a545fa8019001e01dc038807f1b2a334c74182411cce09dc031826f00a9018e13b8209041a0ba42c6858f209a089c12d8740806700cc6698063004a3a5472b824107f6399a032c5cf04f6208c1058011001e0bc4174845d209a165c12d874120c5018e0318e8f004a3a540188e770066334c01a8801202e047499b4063806239dc0128e950b6644643048e83004a3a542f088cc807f017402d8e43234a3802019c033007e3a0c0128e95006222bc73b40338066390c0128e9500c638b411e8e670eaa36ec01f8e830bbe00c473b87a10f46426c8ae88211c01018e01995331c8500fe4668033806638b40128e95007e395c0188e771d56027c741403f806638b401f800d00830dbc72b403f806638b402380311cee395c7478159013a501474180991b2a00fc80b86151a8e09e49d99491235a082201fc76101b6020a019c0251d2a08cc0198801007d00ce0198e83006239dc02080251d2a08cc80b9059266e1f9c224825d00ca1ffc32d8073001a3bec747821311060c2c6ca8063029901ce0128e95046600c473b804120b21f9c80b862d266d01960128e95007f00c473b85b3247100ce72b80311cee01040128e95046602045f98e8f006642f401f876101060a3415f80bf267500fe2ad80410b66405c82c9337268a1f9c21e853b092e0f54a5385188067010411987af0f6a416423587e722be020a012c03f19a602146dd8025034e00cc04e4025810a36ec0398e2d00ca00fc66980251c8600c473b8e67045e02842128e830ff60c2470040a180e638b40128e431cce08bc0428dbb00ca00fc669879124223802042c0251c8601cc7168065006239dc0c28e67045e46da039c03f19a604640428dbb245e01cc40384ea810b00fc66981191d0601940188e770956009472185eb23a238040378047013200ce01f803319a501ce73380251c8600fc66981191d0617ac39c85c9073a01940188e7717ea47e475284a92b5638049a182292175019601f8cd3006239dc202840723ca3a0a01fc073004a390c0188e77006a019401f8765226e4c0a032c0651c5a00c473b840508163a0c2f88084807f009472180311cee00d401f80a10f5500fe01f8e8301ba380403e90531d1d03760328e2d004a390c11a805d006239dc18991e1043217941468ea122da003430a8d471e7a395a01fc0251c8600c473b8035007e1ed4050c72b260500fe0128e43046a38141878083051a1fc40328e2d217a00fc006916d0c923a8201fc05d006239dc01a81e90b72205484e803f0e4a4c0a01fc55b1c0207b40188e7707762fcc1e7803f1b7603e4028870b014203740058d9480cb0094721823500ba00c473b803517e6170403281030e4a1c8c80b90590cb6426c90e9345261e07fc90b853b05a60b5c747815524123a0c0418e05217a092418884970ab610f43cd41559d4a171412e80311cee487422493452136196c0128e430b8207a41dd8bf31b2a05348d3800d0c2a09843128d472766414c74185eb010642f43848293092e1e7433640f9893203e49aa414d9c863a841e6921a8207009472180311cee019401a9302817f1d6c82d811d2439019601884151ced00960188e7700ca36ec05f8cd3029a38b472b84ed1b2a01640818e67082a0092081c14d1c5a040c05f8cd300ca36ec3a181ab0d9238043d38ea501ee1cec08d414d9cae02fc66984ed10e5040e05f8cd300ca36ec0c8817b1cce1d0c70040bf80ca36ec2f9888b287a38b405f8d471d1e00c473b842d203e00342258263085a00c473b809d22820d7c2e28e671d4a0b6425783d8817f00c473b888b1c5a170403890910be650f418680651b76010c05f84ed1dc60ab416e870721f60254741840502ba38040348102817f365403880bf239a3a0a081c6110b0d02fe72b847d218e3a82032c0651d1d01ce0c28e6680cb01942f980311cee09f4669807308423a0c308805f0e864f5c733814d02060aa2039c27d19a600c473b806509921004741840b0be6407c00681ef0c221d0c03d93d71cce02fc039814d033a38b46ca92ef02a909f603284c9085a100c3c88610835700c473b86c923263a92032c065030b1b2c7534065919636540d5806519a6399c2f980730e7a4f5c1138e831c02061413e823b010a38b213ec0311cee102c538885112ed01ce03988ba835701946698e67080a06ac741807f0e7a02fc0a68e2d006239dc13e82a99d4a1b1475341ab8be606aca70909125aa089a0d5c8cb00e636520a6cbf5047638b402891c72a0e0bb4390407388fa3a841548e5680cb1694019c42d1d1d00c60198e950062334c45988ac806700c4669807308523a3a018c0651d2a06ac70080311d0601f483240318062019474a80331c5a014c0d58e0103da2fd417f8d95001602ac0e984b5029a) (q (ReplayFast.packedGroup 6 0x126c0938139245a4bc401e801d07f20bd2228c24900c90c3e2b4922d03b20364187885f0aa2404400a9114861f114429b83bb077e0c3a228c7c107f5112e24d92f4884b00540ec4411a7da4042188c7010621102e2b482268807128c0b78125222510061de83bf08fd0ff632690690f8e12221fdc3bd077e155c24043ed82fe07521c1c3bb077e0e0a1ecc17f06790f560978f8d216a462c1bd80c3280205fc00e83c3a82607521b7c14d03a90d3e2b58226864b15741d2869b029e0c941a382c30f19089e1cd8226869b06149a1433d81ee4452188c50919cd0bfe1a78311069a1c1417f89510bde225a188c34d0e0a0c4425382ff067a0d3c49189510ac60f0c2bc92bd255a152447d839912663d3446a434f869a1c1419e834f256e24a21a7c4f306210d36188834d069e06d429f84f30aba0ad43e58311067a42840a5832509ea24248d78858869f0d343fe8311067a13cc444434d85fe0d3c18883bd077e06d429f855f056a1f0c1a6432f87820efc2ae876a862315ec197894906de224c3818563036a0bfc4a085790a9224bc2ad831086df0cbc38281b90bde0dba197c32f0e0a15943fe874711250d3e3fe8896865f159417f87051ede4d844a085490aba24bc2a183bb07820efc0da80bb065d0c26497936510bd0bfe1ea856105fe152c2bb833d091d0bfe1ea82ff0ace24f418488a285ff15841ea82ff07b20dcc1a743d98c8a157c1de83bf056a1f0c7e8848887ab15842a492a8879f00ac00e83e5097d0f3689590410b1a003c1f543c38786140427d894087872194279886887530b14a17434fa48a1f1c1a74383a01218bc41887bb08a90cf619e90e286df1ff44514351856a1f0c1a7c55f077a0efc1a6c64508fd0cf6245834d07820ef41df833d127a1ff42af8645111a11fc0da854520710cf61dd83bd077e441c19e80d90a8602ec22787b70f7e1f043a984810ab6157c4a892d928ee077c43a433d8ffa0cf432288a2869b0524320870309160ef41df834d0ffa441c44680d9036a151424187c30e960ad42ad893325b24a0c42f892f03be4d6a1a6c1490c820cf61dd83bd077e441c06c85410c52120c87c844c8677191480a432fa44a113a192c3c1077a1a6c26c43178a921e92184c39507760c22188c3bb07820efc2a0876b061f1edc929430981761142180c54920610bfe2a2854111190bf633e94c085eb15a490a42f1872e42ea174cf4b1a4e08d478642df969e290c71e8b1485bb29e43168a4c85af03cc166d01310a90ad61df83c10e1d0aa61ca9332852b16c49e540f38a6a03ca149cd2f1ea208d478b427d837a2bfa13bc01d027e05140608d6284e30144a83426f8fae207a131cfe524890986130826312c604544de4263821a04445144261941e269c0878afa84bb0b7c9f74015802a172a12dc0150bc5093e00a85a0845700543564229802a0b32113c0150d69002e00a800a843300542c4420b802a160a100c0150a5907fe00a84ee83e3005426541ef802a10420f6c01507d906ae00a8382830b00541a8417f802a0d3a0bec0150bf905ee00a834c82b3005419e4155802a0cea0a8c015065d053600a8324823b005418b411b802a0c0208bc0150569016600a8270807b0054127402b802a08aa013c0150401008e00a817c803b00ac00ac1ed003a00540f7802300b200f4013811b012a045a08dc02700b2008c0f78015003a18f404a8e18804f009c0118946804f008c01341178d96491a07bc51b03b100f6011805903de005400e81ed05fa51f48cc803c81371b24761403d80b2008c0f78015003a07b46ea8ec70e6e0bf4a3e803d0d921b0c79c8f3b05be12b42df866b0d0e206440b873f20b6045c04d91d702f2383c07b811a822f101421591551e4501961d38fb680b3008c31e8bdb00b222fc0118027073218f41d880650a4e07640f281e3109621e40d191148207149c0ed40f99fea03e478582311a4503e611f823319d9037629b8fa6817f338c7808ed304623422050ce970466391204fc22f1e1902167a58f0104663b4a041c55923e901ce1d38537254501962908fd480b31c14284845a80ab122c8714023803a008c02a83ad00ca216c1cc839b0b2a168c31b80150046033c00e80e3220e02cc29b885700b218ac3fc88c903c616a2032c05507320e6c1cb83ad0752543c2d1859d0ca6165431b80150046033c0f781ed00e63c5441b862b11c219147bd881b03c60192039c8a7078618ac6bd406588b602ca02ccda91af6039c74e40559faa149c42285950b460af431b81ef03e23f54293805500b2019431588e103b60aac322804080cb2204610822f188d016629382bd118a229c0ed862b05562aaa02ac5950b460af431b83af00aa1f84646405583de005400e8c29052a08c45e38b78808321fc624822f184500fe3798cc48067472ca30403186660e1a012c41d1f7100260128e95006239dc2098055001200c401284350065002672b80251d2a138c0188e770082009474a85b319ba009474a8041006239dc02a8cd3006a11bc75280591b2a01e403280731a8e00240bc819d030e064c7338e011b7600fc17c91a501f6390c8ca9201051a0c34071907f0022074c26e814525e2447a039ce5700aa334c0128e95232243c437b8e4280cb00c473b8041004a450c74a4059804a3a5402080311cee0154669803508de) (ReplayFast.packedGroup 6 0xb7415e8f9528fd0b7607880a7073652ac0f28537048a15641de808905ba15bc80887ed015e520a1ded1f514990b76248863b19963a2404482dc848b0cdc56140a7848a0af41cc81e5077a07947f487eb014d0ef60c182bd04a20e6429b8a41142a15643228f8f071e549c999894f0fd228cc30f8a211f423f4c476835d0dd6031406583870d2a061416583bd067d091612281e513f22b0c7ed8559014e13fc55a82a90fd62aec30f874b1f4646d49a7867b0fbe2a6c05781090cfa0d8c18380370d310fee80887e321aa030c0c2836e84874b4c55d40f181e2090a1e1c43b015e0a42078c31101e2267c188896903c652644db870101ae19044be821502ca036c3f48777053503c60f2870101ae15ac93686a92932406c36c834f01e24dc47ed83c287c329e452f8e3d05860d1c53f94ed03560f8c0fa85d687874cb48d0861b0c320f0c1cc8157a7aa055ca6a82ce81e3079432080f114110f0e0f28ab502ca1fac3a5934f26b602bc1488aba81e3059406d87e90fda1ddc398880f053603c4332823913cd0d3e3808508848714dc121899f13aa0e9c2ac85a90c8e4cfc0f1834f0c5625a44e38f95131d090e12183c307c23e541fd8b13168e0e3c1168e4a87f707942ac8073159a2b841fcc38f2a4d0f860f2853707c229045898655014d0f862ac856f0fd61d2c2d48a09236a2b321e1c1e50a6e0f0619b83c2848b07948fa855926e22902121c1e50a6e090c7c383c107863e5412285a915c218a4a8543c183ca47d42ac824589fe2d32121c363072e079429b83c107c2029c3f487eb0fda3e843a58fa324261da49a7867b26520b1405781090c3e4dac0fa824315de294c56b8089129e0d2432f8244848719d45438b2d06920854044824287c3079429b937107872b0c2d48a8e8783079429b8a090b5229021dfc363278d0ef6110801c87771c049114383858a484a1bdc0af28f50dde5528af716422c94342927486db0b14a9a4351a5b6058c7dd81ad036214941488133280a0244878434f8ab24a5a197c2c519d50c9e0fb83451da50c9632684508643441c0ec815b02990c3e31790091dda4b92184c3a524c10bfe382922284cb0ccc0e3c101038d07363f48fa104ca549a0e3c07b02ed060e15e80c986c63e6a013c027019214e40da855703060dda0e2c6912981060e01381e3019104e61908237064d04be35786a50045046e1cc91d88193009c2a282ff0192255401381b506a20bfc064855f12a9032617f8567129a1c0406b93570c821a540138545036a0f041de83bf0ab61e64064871d02964fcc24440c9804e15140da83c1077a0efc3e64027804e0bfc44e80c902362514851900f0a36076c0ec80fb025e21c427a894d0ace2554084853d05fe009c44e8309120204dc1a7412f85fe009c44e80c92146403c28d81d901f6076c3a7812b069e2552064c2ff004e046c4a2889d019204240e3853d024e253427a88711f860c2448041278ad2109491640c985fe009c08d8945113a14f409789390aa2032406181cd26ce0dec4808309022221c40bf9455024d04be01382ff015e046c4a2812f11ba0bfc013889d0182031c10083d9129a13d4438412f8a7a0e0a08dc2ff004e22742a7811b2229049e85a80c3007e05fc1e1411b804e0bfc44e83bd025e21c4187811b024e45144aa411b838a005408d807900da04e40c18187199104e66fd81991979049e17f8027113a0c3c0e2813b120204bc4388139024e0cbc4a6832512260d3c96a803f04ee24e49fc88dc869f157c17f83bd077e03640a683fd11d50cbe0e2922d002a046c03c82f4861f0bfc0138ed711390ad638080b283bb15a401e81dc804f14dc2ab8027065e10043e187c50e3a1c6c41f82b51146155c187802707820ef496c856b22fe225c0a584d90d2a49b215ac6f106e60ad2197c0270c821914451870101ad0c3e013884709f2225c2b480a70fd21f047e883fa814f07940b2403f8186032400e4027804e00fc053830f09fe13e44a4856712810c3e43a88650ace13c443440a79f0e029c43a870119cd029e28184f9069e24a40538950807f009c01f430987760f043429269215612c201fd36525b21d3c4a884f11291009e01f830f004e13c427c85590a6e0db41844027a0220c3c27c84f709e23e542a8853707760ef41df80c901860f844328859109e0e6c88a822707b60e4c86a80270a46345c1d9867d10a61b8c1b7882900fa314419743e1818603242a8817f26ca247488a8367023e096c0d8430f861e0f8449983f903ca21a49b291ad128249a447d43f98a6e0eec1e0882f0f92404406480c303ca21a49b291ad07b2250447d81090d0a12c21f0c5590a6e0db631483bb07820efc22687bb10620db4372430f8ab214dc1e083bf07c20c3c80883bb17c2118c5f443e18ab214dc1dd83c1077a0efc49980f30fd21fac3b587b917ca2f841f08be9089e21a420d80af26ca1c3485143e187762f841de8be50a06248c20d8be886ef0f041df830f8ed61fa40b2403fa5b20c3c20581e509fe4b7c48683a50ad2140c48e85590a6e0eec1e083bd077e07640a581650fd21dac01f8be517c2067420f8b5c807f0eec1e083bd077e1e143b5837717ca2fdc5ee8be1063a107c1d78213007e22da053c5691f0e126c2a783f91f52073425f81cb0d1a0dfc1f0859b03b2029c01e43f98ad2)))) (q (q (ReplayFast.packedGroup 6 0x41a22d2d2df25b248b42b380d903c607949ce896112ba25b410a85a38ab24b843238fb08b43006c007814481fb0114acf4021804203f48f544a389461ffa2cec1c70565166e063801c8b2b1a8c0ac458b8a6a16a22c1cfef059d13be0f19477202603ca26ec25107421334031836f029a05fc056c0ad03b5018e0ad811f00c5136610a829a86470c8c41e41c1871a070222ec5911c4510963688d690dad0ad630f940c800f001c12182b48533191c124829910510ff610a9446856b001c15a8705084a0d9c0dc83b507320354277863b09ba35ea15ac00704861ff422e42438a921bb2116c3950a8a18a49de9290800f1094003822d048628fc15a8b510c8a0d9c7ef8d8b1581090e1168007084a1d3c5a883671b160ff4560422d800e090c21281e30b1608b426c8a408a0304cc0d644d98a8627e41bbc645077908b621280070a964d942c5854309b2160c116850106e20e941bb458b8486078c00384250ad6150c2c589f9077a190438086fa8b171d3c212458986de148c08f90f68b070e6c2c4450189ba49ba26ccac327f22d1a116c36725323f0c09691da800f090c003822c87833f141a8d11b103908b657682b516a20e9c1168a3f072a10941b386471c962a145a28ccd16563eec197855316224b84937883b0c3e3e8c9348351169508b62128aed045a2b043a7903516a108b657684251f2a2d141e08b11071e1d3c8708b50800f10940f1822d000e27e40f18a090c56230c2808a40800f10941cc8a0902f20d9c1da870113ce290432383a70cea20fc3be880f0cca181c32c80db10de3ed426c8215217a08dc0b187b1000e3842116c22d0b0516267dd84f325b5161e01f901089db13b41674583884a15de1cd82bf2481138e31488c2845b10947ca83c126ca1d3c1168ae1167e2d1c582867507b33f74934422d845a0f6416e90dd15990f6657780db08b50f062669299025a03041ec424384860f02122c2bd1fb1090e2128243037a2c442a18ac126e218ac51f936507362d2c3428a851b8207dc71592c51c4d090e212854309c6152c29b83671f1e1fac3a58fa30aee0e5496e934f0cf64ca43ef80af0212187c33e8245153638f438c82431b321a62122c5371f1e1fa47d09497060a091493d8aa48aef155c8fa89f88a97154480890b5222a030c08f817f06dd150e1cc853f857a4902265cfe929290f061e084ca8a7702d423b4519848253721e0c42507821462296c61f052114660de8b1115da0d9c2808b510c8e19647319069206a20ec56090d91f2a28fa26cca09144208544f343c18a6e1094224817906ce140432c822d1f1e3a2c3f584930e963e8c20283c109b219ec3ef9329021212b42db81ad03662ab40b080611ce50f0629b8f950781136626c8a408a030d9c3808d8e89e7146c9d344ef89de02f405d89f889df2ad405c8a3289db16642cf86572715132e26584e38c76231c26ec6290c562ad2265c42506ce0e641da87010922132a26cca3f0b522822265c6590995133609580c72145132e1168e8a897703648874027804e162a085c027021512c601387da8957009c3fb44a3804e1c220c2c2530309126606d846b8c92116a212c0a7084a11ac24c85490e0a441c94e80d924462754887898e893310944e3846b014e18a425189690176126422689d48933128c4b487050ac61424911849889471c141cd8da71f0249e49119183015e04241b1897d131e26dc93889aa89333dbc4d5898f1e9a2732235c425014e11ac3fe87050a9225a42b28509253a3dbc4d58659045a27340a18df088d7267c4e3910701b2116c22f864102922752212c42508d512261cc82512386362a235c46b014e077c2b287050a121d1c0a18dbd021a043c58544818a7a1a14373446b814e117405385490aca441c85080d908d62904322850f13f20bfc1cc855f00ea28249cf93ed267e02ac054907d0c3e11be86f847700760bc405a446ba20e428403a80d902921c0c35386410a1e27e41cc9515076a4674198907c88bb28cc88380d908ba29041b4c6450abe10f4905833b0f860da4a94445f8c8e116a22ed10701b20524381864108b6282491193f913f1116e3148e4b0cc60dac1b48fae88ab1524245924a88a73e449a7444f87263e72226c6290a82114c3db87bb1f4220c448a9244885f10bc2fd90a8884b1ff4053441f8a8a1c4a205d01302c903c69fe882b02ed029e05382b501e110060ef9370877f0b0c90740f1814e274c5a880f1077e28fc1cd8a85295602241fe8ac1057a3e542488cf487fb0e6c31593f9221e49bc5a280d9074a1f8c0ea92e3030a2caa1dfc545072a077c9b881bd15822c441cc8251057a1c4c3a988350dca187c4768287070e07d416094ed06962a12078c0a715da0e9c0788647206a2b047ca942716890b7686b87c720d103c64e98a3f0a8a077c0de8b11099a1c4a053c0f1014e0efc16e831112d10b762ab82dc877f0c441df43e18fd605921dfc1e50ad61b6429b94990e0249b480d80d70d52193c0ac84fd077e0e6412882bd03060e1c16794e307fa279c2ab8a671fb60aa430f83e087fb022467e43bf8ad649b480d870101ae056427e8557077e079429b91f50ade27e432a8a9a814f03c405389d50ab20b744b48645077a263c7ca8183138e43744d543bd8726443216ec53703c64dc42b78623131d029e07880a703ca) (q (ReplayFast.packedGroup 6 0x25b2288c1e312b50736412899281e703cc2bf85110399162e3898a968aff15b424885670afd144607985110a6e19144a7858a8a2315641d3864d0de220fc38e85a90a2248b406c84848b174b7c56941cd8ace2b92079c0f3017a14d42e840f38b1600f42b38a930ab20734079458b8b16209419ac567007a3f6c2b489fd044e0cd22bfc6590c923a2a28bc6450c92268a235c51708d50b5e0f182d688af15fc22b42fb85f6176a327c1e31fb518f601e80068c6701b4409452b9b16094415e83990a55139e1d284e68c5f0e5438c4625872a19a21e3c179078d186629c85351409174619590090c5e14547704137873e04dc0e44417882e17422fcc645129d080e02380450b26080a043c0870bdf0ebc7264309828636f2171c23f1d8d088e17183088047094411180230e8108a616d8dd884430af446f8221045112ce15e8251073212ca2d1c22111bd14ae1c2828489c325647ed8978820f0e0408381fc897f38e43b88e5c824b012402284be807b00f49118124896715cc2f78286876f05bc27440238db6008c4354125807a0e6409283b689430014118c4a11a0208c477c44a1847633a223ac6af0965119672f8465046e5132232ce25045e38ea04fc04929590216042809f046e08f475942e985d211d468482391e0110260028409047a08bc78244099e8208cc77c42ed81b6219a127ccb90c4a342204fc09f1dd1049601e8399024a0ed20b7d05109c90496127922d06c64b6401e812505da10242b481d902de15b43c3813f29a24e3a204c56903b248b42048787239110261b192d9024a0d7429b8569245a00f41cc82ed273e094c18f84090d8613949048e9084bb39b46d9800504ba3a32204c36302860d7495d856710923a5c66a8dbd0472064c270424f807a0bb430c40ab8c0e3ca201ec03d245a037c0558d8b0ad20af40c182510ace0e641ae86c1063e13940ec82010066032c20485730a563fbc12740ab807a0bb415e856d28fd00f691692d90f0e2044916803d07320bb425083b10f0e53542b4839906ba0d8c10093ed0b4a02ac65b8bdb063e119414444a1a45a1e1c092803d0ada12448668cb6807b48b401e806d0f0e4b6404a40879d0e397411b8e38807b0ebc9168087024a159c17686590f0e15a496c92df03b214dc95d85a3110e00f422b84e10fba2dcc30685d70942083a01ed11f007a40a22d1c56d0922397424a8ccb033a18f222bd1231956065466340f5a27206740ca8cac811b146c2928476810f023415e81830732021c1d891d90d8209442b4831f01ea1392043c45711be17e46c5835d0d82021ca07408da5b2023224ace5d199608d471c408d8ada124c04685a3013a32dc06580c50401023631980d90ace0bb424a808c8c63483427544958ada12542d1809d024a159c176835d0d964aec7438cc51996106431845a38c660364000856705da15b41d7808d092602741768e5d1996168c24d854d0f0e15a47e782008b4721dca64823b0009023604e856d092a332c72e819d0c7a023411a89990b46270a31ec53709c313844b84633a5b20bb42b694030ada0ebc249809d05da3abc13c8d8d1cba332c002819d0476036c4b8463193c229b42778a748c4b064c6f045838cde2f0213bc5db051506be1cc845711be09dc7f78fed232e06ba13bc2512966115c00d8582824b3e542b6849104ee519c09281fb81820802092c18307524aec85181250732073c28d836305da3974a33818303b2169440385db16e6332c0ce81fa8a570a242e78284863f14ac18f8386815b094c05645f3807644fa28bc73d0be64f5c8de44e18b522602235c4e10d7e17cc28b84ea84ef0e642b492d903b251a42df816f214609dc028846b04a21cba0fdd2d90ace07ec4c046238832104c686461ba02651da30cc56d2a39185624d84e500fa454201ec5690d22126ca6091e70a9a345c3f28001096a06ac01e45fda9822dfca68403d888600f4097c7970d5e04ba2fdc61f055117be02690cc805700ac260446588ca14ba2e0c5c1018a0072140c28124ca0a2a2f6c4310b8e0fba2f2c5572415025e04b8cca8b330b3c2cc90608bc752bc8a9879487530d641d440238c6618c401145c18b82007229dd23f0a75146605a843488eb14641744471892611c49a684748bb700eca2d45bf818216fa2ebc60b0c1a008a2eace13030e342207fc0ff0a5d172e1c786e283574bcc443412f893606ac09783e31a2d17060fe90468b7f031c01e40f5a2a603d47f8459b8182166a2dcc38f24851696a3481fc863b15a40ed81d902de05320afc2150639047e0af811f03590c260fe838682d3007412d816885db15a496f85a507423e54176825103b6076406f803d018e519c0e4875100a2148414583871db200b2176c1e50b4a0bb4184446ba5b215a40ec816f245a51a41d080e327da004413b90a2861348b406c92d91f2a159c4d1846b13950bb60f285a503f715642b481d902de51a491692d907424b7c0fd946703fa4fb480790a30a420e1c17690df0c3e4cfc184899683f74b647ca81fb1352138c4ca41fba45a036496c8f9525be0e3c0fd899713360e94314887a83f715a411392d91f2a07ec27189c48b6f0d1c36645a5a5be15a42d2825125b2076c0ec80df07320af401e85670306078c0f2896112da257c1d28645071e392c93789650c3e3eaa2d8c64d1f62) (ReplayFast.packedGroup 6 0x40d44ad4795800e230c323867509c6187c41f8965101e19944ac860709e2258c4b386910a9a0f6c28f917308ee148c9f6478f872e15b44b68f870ec21e3a3c8c7710d6a0e5c357803d0c364da44fe478f814e1e3630d80f28ee30794039461b8aa2445409381ce816f02dc35a853903c601cc7c7861b13951da6291939e816f078c29c8f8f0fda203c3f58fa30e961fa43e0877700e6036c42e85570ed2264c1ce839507064d3c37286270c9226ec05b86dd0536121c33282151d951da60f185391f1e1fb439887eb1f461d2c03980db10ba1aa40f18539072a13fc229867b0dca1b8c3998abf015e042430f867d15620f6c34c47658d2206123b0c4f909e227423adcf77132d1d6619b89828eaf1d5c27c84ff15cd1d5e4ce84f1133d127e12990468253127c09491e68eab07344fe475180e626ba383c04322111b864fe8f7713e108161ce8365058a23d410293d5022d075e096929926ce031c060851b02fe075ca7581a88d4f26e44eb869b13a50f3e2a683ce89d337e435342e7a4d21a1408a82e685a746842c68ff684cf1dcc383425f849218ac13382d304be48d216ac03309d1099e94582d50dc2099a3a0ceef075e3b3a39fcd051cc2062c6ee473d8e7a1cfc11e822f1e151cfe77382371d611cf67a48ecf04663bf2311c73d0c4608dc1208cec8c473c2c11a8d2289c3188c2704193999e064c6da473d9e92341411c8efc8e7734642068d128e6f014c1f54735914a447a397c00f027d1cae165812324911c9653082c314d11c3e11c8d068e1b2bc4597821515111c0e420927a8dcf126c32e46a79b324a1c23b45db83ee29a22a0c4970e6a53fa298c17f036112ce0d982f3824204c400e40a18142176c88380d905e64b7c3fe853112ca26cc2b389cb074a0e54887887b1316187c259870f133514c688380d905e61ff429887050c52117c39b85408a631ff435392830faa3d7c284896d13a214c44d780bb0c521b9a353c703045a25b2179c57b05e6001c4e286a70aba1ff44b287050a1226a4934882910663e8438f92e11e6a266c05c922313151a9e17989c513961a9c38192a512ca0d3c4d481430d0a0454386950f24460ee431d898b0d7a18ac6f54541845a2572179c57b0e0a001c179855d0ffa14242a086290e361cbc6ed8399244625748c183b50e4a26544cb8343022a498a179c7050ffa14242a0862905e627444b6873b135d0bce2b2946921421ff438282f329e21c34911863b0e551cee05d86e78d0a1b9c7f58f348e6f488c397c63b01aa1cae0c08d7a8e4b1c244ce4721872a0e4c4ad471b871e0e544af4719a8be4022387c5b1042a25e221ec43d0ab64932386c56522fe16b43ea952e8e0f20c47e245db93921c1c1cc80b30c5212644d082bd03061c048ec89ad035e275c2ed89b88e170e9443d47098a8218a422f80e723e11c1e4c893f913911b3e2b380068c970e54325461386fa095c9d441fb83f644aa2e1d2df132d13867ac84151a3107ee2d581fa85ef02ec4ac427b97161b3a0fdc5f722a60ae2050c0a1139218a40fd8991201220c43b981bd017a26b41e4897e83f702844e482f7037a26b41c7827b13ae07ec15e90e1134107ee0de89ad274220a47d083990a8247644dc8f7713a6138406381fa89c30e640e48ed70212273c34292510686227a17bc0a113923f6c4b5427b8e0202cc050c0a10c7609ec382936d131509ee050863b0e0a4e5a0c0c0bd0176256a050c70501420e64911899b076a428488381812842272a0c0c97902921a9c77183311c8a08544d940a18ffa0bfc31480a10e0e060432387051d3a0bdc75141819fb62572050c7031d3a2fe41cc8149124e184c1da827b04e618d40c08e2f0b86028427047079fb625b237dc62b13e91bde315874d0de7446c1e441118de628440888a308de704340878b028de3191433146ed81722a8236dc2fb0d9b095c00e438386b20e0a0afc2c302bd06161ce8359058a499c9db830327aa081417d811703091ad607986af89f2001a356c56b27d24512354c4f90c790d561aa91888d4b3e8c9d0415f8746057a351c25721751a360fe90ba8b170e741288b9f0e4106160c2884289ab17cc181415f8692057a23fc7eb0e964d3a236c39b23b10dce06c86dc866b10f432286eb248a11fc26a83730e1d03ce19a80f3007a262c2b481db01b20ef4887864108da272a079c1e5066a03cc2b389cb0ab200f48fa898a81e7159c01e833501e60cdc55c40f381e600f42b483350ada162c1cd81db09220364a558ccb0112443c524458b8ab214dc2b787eb0e961fa47d0803d23ea162c1d4927b1541162e2c589f48d0f262c9688964866b0cd42b481db01b24fe496f803d130e10f42b38993074a0cea337c2c103ea53b219ac1e506690ab617882ad0b790cd601e856d0c7650642b4853503b60cd406c8f8f0fd21f0432285e48bb70e3c2ed466d83ee54da334c0bd13e1195680489f08bb70e9406c887a81e7159c07941cd8c920ef2079c0f3039a19542ed81e5133519560e680f303ca272a2edc1cd01e600f40f290351315078610a89e2839b03cc0e681e103ca268a0f0c1cd01e64b7c91680d903c23d4c4cb41e1a45a036496f856903c2176c11385590c8a482c38e883f24f613fc56a45db9ea628020e6c5db245a036422f803d0399176e0f280f28ba3078c4af457f83c6))) (q (ReplayFast.packedGroup 6 0xaf41b182d100420e5c03786c500fa52aca718739293a0c1a03ec06f0d7e1b1406483970ada01f4003808703aa1c5c3084087914a41f48e383dd00f62dcc1e2407d85a20084136831d245a0364153807d07be16745b9805108ae12dc4b38697131901f62b68493010e1254242406f85a20084064839700fa52aca71806f03aa0dbc06c82a7008e01142328dab080501be3bd806f245a1dd406c82a708ca167203ec2d10042032403e81d501b2038415381510b41071e7fc82ba80fb03241cb82d1004216a42d288a520fa0b241ee80e100fa071a1eec15109990b262b684931d0e3974665824128ad071e0e383dd0869071e1688021072e4f241c082c9038e0aeca0d86d28b5315b434785a5114a083489083c48b4b0b44010826d245a036415385a18fba167624284028a671dd4a1b44ed930e3ddc4c944e3877a25ba26cc4f109ee26f2194c4f10652259a242c4ff09090ea636694b2857312e41d482b8897f1ad439086b50a6e15bc3f58fa325220cdc4c54087875e0af42018087097e1ce424a44cd88ce512a201c40312b112361c0859c83bb110c0ee4485866e292a201c69712dd0ea61598fef1fda17dc18c43a1948e53321c1c257208d09b6201826d029a4b8c0ee43698b22163435b413ba26204ec13c830686a3185c31b4295802a06c2053c24906a21d32016c5390a66281a010c0a700420a5496c8acd0aaa0e0c1cc802d13fe14e40f1836700c62b442b787e90fd63e843a58f770cf62b1c0849530805b0084053829507063e5401680ad15922b4406c836887070084053829515160e0c96989fe870715dc0534295852a4b6400394970f1e08141c185370aaa078c2b787e90fd63e843a583a11eee51dc56943a18c9e2b921c1c1d70f1e0814a4b8a05140228343149384869b13c40034295852a078c3c78135040a14e4a4b92d9000e15542b787e91f4213c45758f7715a90a5696c8007235a04d412ac4f1140d0696506837713d9029e01080a7132a07940d28ad10ab247d43548a8a834b0084053899503ca0c444ff815726e22a2a053c021069e029c07986b51336193c4ae8f870ead029e1cb80a7134614dc2ac81a512ba078c9b8856f13061fa43f5863d1f420e0c3ad41a5872e1e340d28006814f095435481e50ada13e405383a9010614e414a8f8e8107283404189ec852b1fa43f58fa10e964b74549927b151909561b18f9504a906967c380b789e22672010c1a5004202dc14a839905a74fac8bf815b0ad651a48a286d90d5a1e1c1c3822309d9018e380922a805b15ac36c84cd0742018c7dd946927da169411181c9070e4e2c8ea802c852b0b4c01081a5016e00f41b380070aaa0d3450c853903c615bc3f5874b1f4619ec3ef856f0fda203c3f487c10cb2036c32484870dba398c14a8664869b069401e8021016e001c2aa836705a615b499f861f069a121429b85a903c6138c5084485a7be0a4406580c502fe11160a281b0869b14dc2d484f103c6284a169c021034a02dc01e856d1f2a40bc00380ad01b21964248836705a6126458442d38c8e19d47a2883f0efa203c14d8665046e13c452e423b83c615ba056c4cd015a0fb20d2c34d004202dc24292d9000e15ac2b6870124da035c2fa93ed273e195c169844504760a440d2423b89e208ea242c34d0e9e0082235c679059d0d3601092d9016e001c2aa8577069a078c4f7903514310d36117853925a216a454f4255857e227a0d2c1a513de209450841a583c63524038c0bb01722a5a010c0b7004201c40abc3990ad653f480d870124da15ac36c939104aa055a038c0b700420c442e880710ada13e40d2422fa3ea27ba0d2c567014d03d687a85a12811008605b802101ea18f42e884f90ea103d67ca80f480e326149b8895e804302dc07a80210ba201c41ae82bf0ee208bc0d2929f198908be2e887510ada1b2428184ff09f21364117823b9426217454c4021816e03d41cd878d202215443f18021018644540fc807106ba4a7c15f952d0d96491c24241f9869a051666081d481eb1ad44d484e3135d00866cc803b073640442a887e327da445410892c30a46163c01084bd028901c605b82bf113e1744038877101ea35fc2468e1a81eb07e48e28ce480e302dc15f889f0ba2196403886c50ea208ec07a89bf285508ee23586ae81eb17443a887950ada03d428184f902861364117d4c1014d01c605b8ded057e49e43b88ec71e4208bc11d8ef719fa01c484845d183ca17420d2c9bf29c6075491681a48f2b1ad44d489af09de257a3b8c9dd10ba291226cc77116010ba605f8ded05d112164b9877114c50f0e296932886e719fc25542b5a69e4ca405782b486534dc44c640b7869e02da0f0c3c3090902de05b81e106524b6400385550a72078c3c7820506e615540f185390ade1fa43bb84f109b10dce1b293531f7a076c040837289b32ca454180db0c921362194c1e300e507860eb81e125b2001c24c8a37026a13c451e41e183ae1e3c10283290cea20fc3be82dd10de078450e4329a5b2081400381350cea20fc3be8794826b0d8409a869126a63ef49b987e506511e56278886f143e08544f2478f857e3f620ebc3611f8646b4096929903ae476a05bc0b70f1d1e4630f88c28f1f0e5c3c8878f0f2a1e347c380070f2e0b7427889c48f2f3e1c7ca903509e226323cac795007a) (q (ReplayFast.packedGroup 6 0xc162b681bf06ce0bcc163830d00de06c40ad817f029a095c1c181db0a460bdc96180f1055a0c141d68326860b535c4f542f780de345c6cc8463000a0bdc16d8d9f1a0203a472e42f79d1a347c0748da485e70044007813307ca07fc0f784930086432a04cd4cf013103c60ad817f029a19cc07842c780de2864a6b89ee82a70d140a941bf837e0c440df857702f606fc2a592d9000e01bc16382f3025615b417b83051eee0c76352883a860b4fe455142f78a962acc1cd8a771b8219b2179ca9927f22c0a163cabf27f22d0a095cfbb02c60d7c163851b02564fdc0e542e383f214c2163cfbb02c6162215cc3d91eed06fe0df8555038f4b6400341bf838e06fc0bd82c700420ae44fb83670e0214e473490d929290b1e0df829f8e020a7a15cc1c723e90a168fa89f6837f4b640df41f3a9aa1e1c0a381ac837f07cc0bd81c704f614e403792d31f1e2aec54c87e90fd60e347d0874b1eee06fc551810902c60d6c0d6427ba5a62afa0f9d2d902f628f44fb8a3903e6071c0b287e91f423ddc50f816325b64a04101c35b0c720cfa0f9d035140d077683483351409071e29b81e3038e05ec4fb870101ae19040e241c782f628f44fb81818c8a07120bdd2d90699054650384f11411047637089f881a746943a18434810f0c8c7bb406f869e01bc168811d00420e5c043878d000e3e1c06981e502a1034e1b18397058a465c0bd86b101a505463b084f1131a535c4da408780de079408e806f03e207cc168802106c615642b68181010e1a440a881c6810f047403781f103e60b44010808703b90606288856d01aa18ec34384910302524a0f9c06f245a03640f2910f0a2107c60f2857e823b01bc168836100424b647ec836d069e07cc0ee812d1f8646b4851851b03b644cc08e41dd800e077400385550e9a20a47d084f125a228f47bb8a1e83bb13c40f189f6838b0e4c881413d83c61b8209dc0f3069901be168806f004104d62eb86d2823b037c07084b281e3076c12b90e880df013c1b08fd906da013ca4b804f06c24f3402792d9000e15542b6806f0a6e124406a856f1a821fac7d1811d01e204a432a8a1c825302ec376411d8df21d3455c406f809e4b6429b806f01e2013c09a92d9000e13c419b8aa280df013c29b92d9000e15542b787eb1f4607747d1874b009e01bc1cb83610ada4ca4909867b269e1f7c30f82c7021202bc33e8307006e11cc24981b304b6037c82340f1800e01f634d83a51a2101be7ec8361072e0e0412b82a303aa058417994e90365013e2b682d1004201bc34881c5023a04a407986b5027a04ec07082a70922013c31e8beb1d2203c43608dfd09a60022027c07d009e44c4358859a809f013c24a8d4105ee25e209dc1c505a20084037825102761a440ed85230a36149c9da413b85a2008403781c5025204f4348813b038a0b44010812901e604742b681d5092222943bd907d01a23aba09ec0f3023a0e7412886910406037c070827b070a0a1402792eb03e1013e866813d114a013c0ec85230dbd09ee07080df04f64bac26b427b873a0944a18930b0571080e08e820282530b4401081c5057a0b4401081c500de1a4408e827b04a20ab4094814c85730e74128820301be03840a683ff1c6200eca14427b8a9a0f9409e901d098a2294a22425984f62e2c44c8468838b071407980070aaa12fc7c3806e838b01bc7c3806f05a200841cb8363271205440a6914505a20084037856d06c605440e28691038f0e5c9c4814d01a6076c1b7852520fa05dc067807b052252841c081c683bb1d344fe41c58d2215a40e28129000205340ee906a82a31a443f240d3872e0b14935830506064edc36d406f85a200840c1806f01a615b424886b501e6155c29b80070c7615bc3f48fa1097e0c445f58e8905e213b412c8f770c5226ca069c2d10042034c151825704a20df403780f3000e05440ed851b27510546168802104a20542157c48d070d096635a832b1395080e12882ac81a70d8c03786b501e6034c26c800681a701bc35a80f305a200842b680d301be0384248855704062044233825909ae43342c586870302356a12cd4ad2049080e03786b505a2008406985570ada124407082590c661dd41018533000a19f429b863b0ade226c3f5898b1f4618a484f425980de15b4168802101a6124407080f304b20abc81242b1a07a4582157d1ed2735096603780f305a2008406985570ada1244070868f0d1614dc2b787e90f82096415882af0d8a2e92158c491073a510481242af8d6a18ec87380d90c820ac42f28ce512f109661288259055e18ec2eb90e681a7034c15c93e501290ae603782d10042080c02380450b26155ca1f82e32311034e03780f305a200842b682b90922034c15b82b3097217b4320856d09221ad421991ed07de0f5c2e68f9909c5034e128825701a6367215cc06f0ada124415c94b51b390ae603786b501e615b416880210aae124429b80070ade1fa47d082b9023a0b140bd919705c70e7c25f42b98d16003c45294b320ba0e041be825104b20ae427694a50742175c219889b23da0012164d19702f501be0378508855b52dc0ea426d9e660b8c67e415189f20ca2037c2d1004201bc162835924d60544043c359058a0e5c8cb817b060a4edc181902900760ab40ea406f869e01ba03ec533012901be16880210192) (ReplayFast.packedGroup 6 0x1cc05b413d868a2182039c073027909e696c82f2827b008409e84ff071e09e427c863d000e09ec14f82fd881646d214fc53701ae098c0b287eb0fda036c7d187310e661b8c17e8a2e84f7035c13d8a3c84f304f40acc263059a1aba07ac5510736404488a87e301e904f606b813d04f225b40ac863d25a6264a0acc55504f2035c0ac813d12da008471e89d1071e14dc2b787eb0e963e8c33d86e3021219f49b984f7138509e60ac8021071e4f7c13c80590c7a155429b856d0ade4ccc3f6861f0e620dec148427982b24f7c02c8399004218f42788555071e14dc09e82d101ae28f45418367248215bc99987eb0c3e18bc13c80b508ee146c7dd8b2904234a7c9424159804204f408e802105a203cc00384f102b215541c7853706ce08442b787eb0e963e8c317867b064e1b8a108c0d701e6001c2aa83f9146d056606b80f3000e155429b8b43042228f208ec15901ae03cc4b689cb068204720acc0d70a7214d451b413d8a6e04f480880af1f1e1fcca3d413d827a056401080d7052f03cc4e5834107f104f606b8297027a274427882f313a90a5e01080d701e6001c2aa84f107f22d0a136d4d503a90826131802113360b5c4ae41e18522187c06e41cd852e0294a7c41c38aaa13c48fa898c82b340bc02c415786fa411a09ecf9500b103ce079803d00b1035e0ab83bb0ad6016403781cd02ae15b438085670622406c06b80070ba214dc0ac8555045e15bc0f0937109fe1fac13182a915321d2c30f813d0385078602c806f066e26120e6c157077601640e6914522fe15ac16881570e02159c188937d24da543c1dc88a50d8620449ce820904d907360e685670d5d07360ab87012446055c2b3829f0aae0c4429b856f0fd63e8c3a5870101ae15ac80d8159000e15b40e6872109e21b8c37291f5131a19f430f895b03870f8c9a780af0385073607980070aaa0b44343871b2a4d055e36784f9039a00841688156839b0c440f08059039a078c4ae41cd83c201640e6851083c30c441a6802100b201bc38d833712b638f44c680590c9e262c2b6855702ca036c32480dd0fd2114c30f87c103c10d3602c8758868315542ac89d483a337e470a81d08387147c14841298252070a197c345077d072e6fc8e15039501e68208d7900f20752195c51b039d0ca61fc89648303260c0c089a2864f02d49bf4289aa120a22191c64702a70b0c0a940878d36021a182c35706d90b9e1c682e685ef14f493142f387361e32166c39b0c350b1e29b80a0856b00845674105820a11aa14bc0c5093d0a56168802084c705e435a41af857a06ba12dc357065d08ee3228262845319245064211a59e51da0b4c56f0fd61d2c7d182b50c95059e12d81670039030e85a9011018605a20e1c669143906fe70a91c50365069614a81b282fb18ac52d415d871607dc1a29522813305743954059813245142b5817d0f0e00848bf8059037e4b649f5806f0ada12449b280d506ce1c049368e911ae622ac7a380eb0422348400293430ced05f614f809882ab0aac15190eb271504f609e81552715049650792dd1529016604c81bf0ada1b642b5946922fe056c092849d0a520d9c380926d053e22ac02c93ed052104f60aa8b96824b15342978443079d026604c81c6823b0b342b740f18e6203b204cc1bf26ca02642b684910aaa01bc29b83670c7603c40f1856f1cba3a243f590d9068103c604c81bf024a0d9c09e80f102c63eec96d85230a36036408e910f13ea117c4f6413d824a0b1c7bb883b1f4620b49d089f4824b27f49fc8a36823b06c40928122813306fc1ea811d013214e40df854d0ada3e3c3f5847f1f46192c05793290a5214b208ec1e301330d9c0df80990a9a15b417980f102c63eec96d81b10246148c292910900da0a4497b86370b2e0afc6c0905681e328941bb89f08133026429c855501e219f43ef88330f7a08ea078c0f100424f7c2b681bf06ce0bcc186806f023a07540ec81b129aa4424291852700da0f3c1488d170152117469f9309059e0e1c7a783ad06090476078802127be15b40df836705e6026429c817f02fa49041bf811d26e6042409e81e329dd04761c685390a9a01bc2b68493052e001409e811d03a6029423882291bca3a340dd8d7082fb03c415f411d83b6148c8f38d1702120f8c0e180af023904f629c85550e96525418687490ea63e8441a8fc5027903c62b681bf06ce0bcc04c830d099201bc091816102b605fc0a682570706076c05785230a4e069434480f102fa0ea42b681bf06ce0bcc0918161061a0eb436a82f70c1641840f1874482fb05f435b41a586ce06fc04c8539061a155403791e71a2e04241ed81a524820e240e187490e961d4c7d087eb106a15bc3a6813c834b10941d681a4860b13242b693df03b2075429191091a2e0a441ed84610b56382c2688f2485ef13242b684931af23dac2678f7e834b0e1c2cc935c813306fc2b682c7013206941b393df0eaa0bcc7bb883b1f460c140ed85230646075433e817f23ce068417b43238a6e172a182c56d22121e4414842f78a9a15b40ed8523097a0bdc1f1811d85220d448234099837e0c34264856d06ce0bcc09180990ada06fc1b382f30246056c0a681db0a4605fc1c182c7061a132418282f7023a14dc33e85b91075048e1b78123035902660b0815b268605340ed85230131))))) (q (q (q (ReplayFast.packedGroup 6 0x1c27880730132029c0e0874d0dee20a4a2e8974814f1bdc4bd409987361f8c7ca898d12de070486a8987027a0dba039c0d713261bdc4c040678132019c037898500e626a2033c56d0922060c09d8066813315b42488279000e0e6ca5582d1071e13c40338dc1000a02642a78ed7044e184c9d493a72766149c0ea838720fa06dc199823105764a6c4bc4099938a2634039c0bd061d019e13c839b2956035c1288d8b24460af48ec86cb035e03841588219086e25ec05589bc80b3013c01481e500420e3c13c82950a6e035c02c8f952022154407a8411015e148c0338181000e14dc834883b1f461b8c33e84f7097a0f6c81a898880cf035c4d180a71325016613c800700420e3c278805900ce266c4ce8ed7015e1132033c279000e155401480671dae02bc834883f0e621df440787090c8e199406d886f12f208e407640679bb6271202cc0d7134612644e5404f80b2150c027802100e605ec1c78059007a001c29b809900ce276c5038a0106ce3ddc16183451076044c7d1814b0dc64a440ea81d9035a06c433e8a050a46146c09994bd2809019e0398099004205ec02c803d000e03740148059253e14dc01e800700421554039838f05a20e642b687090c8e4b8446184f7107620fc30f8fa3101e1b8c332867d0c020d9c92086d300ce054c4f190a527be15341ed93731a2e11dc9478d3280cf28744ef8a1b27be15341ed937300ce11dc947917481bb27941918a1e813300841c78059007a15b40b1835b1f76149404c906902a219140d88e4b01ba05142968a0481330d6c02c8ceb07023eec28d852325b653543c3816300420e3c16883990a6e20ec7d186e30dca19f430f81ad0362051c0a284bd016a0a2a039c02101ae28344f5836700e64a7c5128215068a19643248efe80e7035c02c803d000e00842788a3d06ce28341c7856d02c63eec0d88525028a126432481e1146d013e02c803d000e035c8178f9500e60084278804f01322b7c53b8b4306462c7a04cc059007a001c18e809900523ddc3848ad48133035c24c8aea809f01cc016c16306b63eec28d8445201d00ae0ea81d901be0384291851b005500a6016806f009e0914014407d91da0262016c165024605642778559026a14dc016811d00fa4dc42b782a9130a2a5c3f5861f0e963e8c33d934f0fbe0424057867d0d320f6c281812482cb048c0e881598246156409a811d00fa08bc354895e824704d408e807d01ae28644d793710d522a7a016c11d005205642ac8537024600b48fa81c31531048e0ac8559023a01f45098123045d00b608e84ff09e200b431e92d11309056608e807d01ae2c3c50c9371153e048e278863c823b04d408e81650246056400381690a9a18941f0416982b218f471e82fd25a626320acc4f709f215640e8815902d24dc44c441698a9a14e40b441d18a7215640e180288247059408e8559026a0e3c091863d000e01f40e884ff03ba07fc28191f513e507fe29b94c10cfa22120eec07d0509074603e91f512b5048e27c85370ab201f48fa895b0ade1fa40918fa11eee25820b2c11d026a059416b8263058e156403e802903861a1a0b2c2630ab201f4194411d826a01f406b811d02ca38f40e8863d000e09ec2fe92d328c5074629c80d70aaa13e427b8761138615340b44165823a01f406b930112da13e42818537071e001c51794c10cfa1f3c0b2416987b605a20e1c2bd0732132a079c35f01e5056627c84f125a2263208ec07d04c6047209ac059073214fc014412386ba362c014402387320af40118d8a81e7058c2808122813309441cc8573070e032c06282cb029a168c00e407d82b201f2041d4d105ca530203ec07d01e602642ac80830a6e47d42fc898680fb03cc04c8083009e18f409a89a50a6e01f209ac63d0132020c7ca8559058e15bc3f48fa11eee0fe44d940f381e600a409a81c187360fea09ac13504f2001a09ac083026903ce1ae839b038607042a78083058e02642ac856f0fd61fa43e08fa101e6001c014804f0ada089c2488613274e52ac0ea8527066a39740e88031118225e20e1c029057a11b20e0c08301e6001c09ac35d038600a415e889e8133035c04180991f2a0cdc4c9409981ae020c0278297135d020e014807389ba0162014c02100520bf403980990a6e00841c781650fd63e8c371867d0fd23e8401484ff140e035c50682630ada196404186450dd649ec31e803d110e1a5450085bb06ba04d42498a0307e601e47b440b78cfa197204cc159005301cc014802d133e09e44ae853901ae268c322894f0b8500b631e805880530a7c2aa80730042035c2b686590052268c4ae80b70c8a14e41c68209129e15bc4cb835d0fd61d2c7d190d90dc653bc7a2867d02124dcc2494029853e1554010856d05e600b41b3802927be026429c856f0fd61d2c7d181c1015e0f0a04cc36700b2035c32c8073004215b43228537071e4ccc745894f0c3e124c50081cd03fe02640b3402980e61554010856d0c3212440148e5d0fd21fac7d087c121b20772016c29f05e6035c32c855500e6008401683670ade09543f5864521b2398a179c55500e6008406b856d141a0bcc29c856f0fd61d2c0e08855015e2b949ef85fb05210a7e03980d70ada196414f86451d1612447ca834c853f01cc06b89a326ca0a7a179c07301ae0a7e2788aea816f) (ReplayFast.packedGroup 6 0xd920c8c01503aa076428d900f014a0cf4025839b029a040415191d882db00540ea81d90a36403c052833d00960e6c9d38137029a094408041378ffa07641cd81d50a364e9c80794d501990056003802d073605c4a328171002a076c28d900f02da166c2c3863b026d06360048d2f032e3d4209bc16d02e2161c3fe801503b6146c807859b070a05c40b685870ffa001c01680a1249e06644634015800e00b40b681710b0e02843fe80152146166c899835d070a18ec028c73f00a2333c0c68cb280a306440cb8db4802b0d741cd83b1055e00540e7852102e2086406c8007005a05b42c380a10ffa0c441df8489098e07e409b90f500a20f1431f803116e6066c3c543c5873600541df81370ffa05b40b8858701b2073c2908489062207e4003802d098e0abc10c80a1078a1e2c1a582b9056a117c14f4137839e14840b8816d026e1a321e2c0a1011206f48428cc7123e0d2c15c43bf8ffa001c0b681710b0e0abc1df863b070a00b4050819b1e850efe31d83851d110abe0b8816d0b0e1ff424840f78392073c83f80f684433f9c142400b83b6002c0ec40178182005c88a41f9838e082422f81ae82030e6c0fc81db03b2040400583870a4244520fcc39b0a36149c3ae9114819b033401480c1018e0804003802d01420e6c2cd94690a36149c2b5911509220efc0fc83c5075e0f3c12880e104420abc1b743cf8cb20e7c79643c59b1619641cf8f4483f308041a181971b1619641cf81f91a390efe0668491078a0d0c6c583be878b033424880290bde39721dfc659073e3a2a1dec61f1f4d0eee314817a81bb037409e437f885a123a0d0c42b0092466a030c04500c23a4ca02842d1d1501860308e810342108c74541a1808a5012030c3bb1cc601b402280d900c208dc4038095280a38fc6c28dff02f210148b2806906fe0022030c5df1d16018471485b5081a0682030c3bb1cc601b40228807280a47e40308dff080a3a7c5df8e728343068430443bb808a069c40841a18b6a01b402285df0ffe426c8ae8dff034203ec7e4875f1c7d0ea60ca837a8043008435343a180424e621cfc0212a350e7601087248717008438640a18042028216fc02105bd09f6010827c83cf00840f3438580424f120dec02103790e0e010948e86ff0084710437b804245321bbc02120950db601088d886cb00844c8435980422a421abc02113410d4601088e8869b008428343418042142a19bc0210a090cd6010850c8667008456c43298042288a193c02115f10c960108b228647008458e432180422cba18ec02116810c3e01089ce8603008459342fd80422ba2179c021169d0bb60108ac085cb008459c42d7804228fa163c02115390ae60108b06855b00844d642a980422c3214fc02116290a5e010886c852b00844e9428b804226e2142c02113ad09ee010896a84f300844e0427580422a9a131c021156d09560108abc84a7008445e4249804225fa118c021150908be0108a608413008452a41ff8042293a0f8c02114d1079601089fa83c7008452141e1804228b20eec0211469075e0108a1683a3008451d41c780422a220e1c0211501070601089e8835f008453d4181804229ca0bdc02115c505a60108a0a82cb0084576415980422d220abc02115e1054e0108ac482a3008459e413d80422bfa09dc02115b504d60108aae82671584180412b8c1a04ac37f93570d86363a096c12d13b202f44f1412d817202ec524412b8dfe09d42ca8148824b094c1f6406f804201bc56c4123804227a41168a7a823b0084553869b158103d60108ac11522508c56240dd804228b471e8b3481af1b0c762403f804200fa059c021162a49a45a7403f953a49a455e401d8aa200fc00e8157039d00f60e3802d807a0d94096802d09ba4f0a01ed2af007902ae2b28320813314f40e2403d807a00b401084dd0a962a749fc8b06807b00f41cd9365013237041b3874f113e02b405985512022445405781090156035c315927081af008459392690c561bca055c021071e29a454080ab151102ce010863b278a02cc0fb949f0e820d1459140b3804229a4544871914f502b6010838f154e2af456280ab8d0a14f405340998a8600b201ec12b005b1ff401e802d03ae0ad2016c021007a00b49b2874f03ae2be45868b15013214f47bb8a9d10760e4c31593fe814f517c371409980423e5416e8b06807b1ff4010803d26ca2ba43a78af1005a0ae456c406f80420264597406784920bb201ec38f0e9e4d94016806f014e15747bb883b1f4649a40338f9501b600f2053c021014e4da456240a780423e540568b492a36036422d406f80422cbc0378b2681330b74591408f880a023a027c021009d01bea469268807b008401e8b4e80cf00845a78ddb1681016611e9378809f176c553403d80420c9455e40298166008601481e3009e01640108029007a17440c1806e807b00f40f28028807b008401480d703e219141de8511007a001c01480d703e209446c582bd06860d744b082ad074a0b0c06c811309a23ed2010c02903ca00a406b896d0ab2008414a871b12ba14dc2b6870925c240d446189651076144430f8fa3007a49a4371800712ce19f427b854d12c60f6c0e6876909790166027806700b101ce03d88de80cf00a40f280d700ce3e540378073130a0ddc4d7407380ce40440578f9504f2)) (q (ReplayFast.packedGroup 6 0x11cc249808d03b60a8c15382ab018e4e8c17d83870882011c17786990bae03ac0668d55193a08d46b240cd854e033412082391aa5033601d80c7008e033464d40eb854e00ec06380470c460a8c1c382ef05f60aac0de80eb01ea033432f8d0681eb32c46878d25037612bc0e840cd8076031c02382a70c0208dc311803b054e0aac06380470cbe33ba063c2a328b20532033c3850246035424880671ade3d0c2c0873901ce16347b98da30d3a08dc783407b872e4cbc14181c9057a4a5400785cf0c3e00ec0fa949b00f603641cb83b5037a031c0f28545072a077c1b28fa70c8a018c0a940c78132443c38081e2813302e41338268810f4e140f8407b88ba005c18c82bb05e24182021c02906a208241d783ad22b60d640058169036a01ec02192d904b6059419980870cfa156c3808157073e0e947bb869b1fce47cc1ca85451076181430186070776188409d93b905fa19fc2a084b1087e07ac1bc82c109a9021e380946f02ad012e2a280a680870ebc1d6915b06b2002c15a804b008605a41c6807b0a8a1c040ab81ad010e0bf40bf8099073e0ef40e6408782d215141c6868525b2058c0b280a70665010e03d81690412021c0498049008604ec303838d26f205ec060861f259503067d29328810f4b640b281a90296058c19983450586044c031815680970ebc005807b22b60d641d68087008a012c1698787073e19643888570810f002c0b482b5071a0ebc03d915b06b20eb41698099010e051c07d826c81330e7c725817a810f4f7c96c816902ae0e7c0438fa3013220fc40786630c3e0734171829081334b640b28f770666058c0d881450785021e1cf815725b2059441d880d1eee198c199861f02c61114148407b82d208241ab81df011206f415a810d069601ce6d78cc700cb538ca7940519a7a06546b3404f8a924d8200bc58d297500569df83288017002c2b387fd002e0e6c005856903b216fc0e785210392005496c82cd0142089ca34922d25be0c8417985b7053e013ca3281c7011214ac94f944902ad005e00582cd245a15a4a3492d90ffa005c14683850c764fb43c3809500cd007602883af1ba639440c58cf8802f007400587fd059a48b40328201002e4b6405083850c7612447448de30316346a00ec00b0ffa0b3491680650402005c09383850c76019a00ac00b0ad251a496c839b28ca002c96c82cd01421ff400a801d01de0e1431d8051024e019e2488d1b1d1203ac6b7406581be05ec9fc8358803b0e6c00582cd245a00549d3851d0039013e0f680a905d50076a96889f00164b6416680a10ad2076411392df0ffa0e6c1c2863b06c61b2c6e0803301f208bc0f885b703850056005856903b20b343fe85bf002a124465b4015802a002c91680d9059a4b7c3fe82bd06663d4c0bd4017808a010c8514015851a1ba4005922d01b20b3496f87fd00de16c410a806480171ff4003802d002a0074005801720fa4e7c2b5804f06ae0a14010806706c9013e039801d000e00543fe807b009e0cca03dc0730016005400387fd206a09d444a84f5058e3e1c03d407781b60822039c7fd003a001c0168015002e41f49cf856b00160efc0a940178016007400a8007005a1ff40ea81d922fe146c80790f1028a01dc04c80730642053c00b40738ffa001c016801d001645fc04c801500e6021a04cc357050a40d41b24087866640d413a407380e6001c00587fd112a13d403d8f87206a0b1a03dd03504a901ce003917f003a1ff40ab804f912a0ad47c384f505f9005e1c581c7011232ea005c015000e00b41cd800b114a031c19581d88017001c0168f95003a0054027907d0ffa0e6c00b80fb001603341954017802e428a027c137003b00541cd801d1b16094404380c7018204041b7859b029a01ca00ec01d002a001c016839b114a1f8c0ea84f303b10076027839b01ea03dc003802d295600543fe816d03b6075428d907d201e44549d480fb003a528c03d8139054a05f404c86450642071c1a48089194611f467f4099802a1ff404c8321038e0d240448d068133403c00a80070ffa02640bb86eb1fce20fc300880f19ae198c0c6c62b03fd05de34d81f102ee09fc2504099802a001c3fe820d03960da47c3818d023a1a6c04c830082fb0a14010824904421914149860106d21de209cc04f02da07540ed851b222a03ec003802d002a41f41cd93a9003a01ec0a5852701ea03dca5587fd070e0aec16086411fde3fb416794351f0e3fdc0bb817d022653fc34d83a5032220f47f382490f1204e20c8c4f50692070a0bec15302fa071a0bbc1f102fa09d20b6c0df054604040a640f7802a001c016914522fe01d406f82a3114a04040bb40f58ffa03be1d78028809f0054003802d0736227c04394ab009d021e0e780f70a3651a2027c89f06c654b444f8343002a001c01687fd06221b2c6fc804f05160a141478364809f013c0a9829f038e02240fb8cd8809f013c193822f029e021c1099246809f22540f8804f1ff501960d782dd041100563fe8007005a00548bf81d501b207642a9816d1f2a06441cf82190a36403c05280e300ee16f4057833d02120c3415782c702a60d6407a83a700ca16c441d883f267e08ec1b583750f021cc42d785e101de03b40cb85e705c10efe9b48156855f00540ea819122fe1ff41cf80d90a1d08661ab828508a2) (q (ReplayFast.packedGroup 6 0x19cc2c8859f041e437c30f814703b24d0c31a86d3299e1804330880b101a3e847d194230165051e049851b03a606b40a384bd07b641b488b8408820f0e641d8877f2392069c29181d521e2041c14440c5873214fc02c8029018a0c84199864d01b60e9c2d88947075e196411d82370e1d031694f8059028a0e641a280c5042a0d9c1cf813680b3018c01b802907320b4c8bf91450ad6016496c82bd04a2362c36582b10efe1464923414580521c0401b832725b2001c1cc829f0d360ff4062c0092481018e031835b1662058c96d8787280a06c2031d2d9000e0e641b380632482362c2498009253e19641cf8f451e1208dc1c586471fca508a01bc03706c20584a0a81d4806f091412d8fd90012036c96c8007007a06f47ec8009018a508c1229063018e078c1c58545072a19641cf8d9b0f0e53548788fa703fa356430f81bb006e3732062cfd90012036c01e834f048a20fc3be82051fb20e7c004829b018a049c0e040c590763e8c41f877d0e3a081412290631fb2051496c834f073200241c1802906c21ae49fd839f053a091c9d186b70bb20a6c1c5845b0c86196400393290fbe187c0a481f1064a010411d83ff046e07340628301006e12b46ef41498c4e07a41cf821503f21b1c11d818122d64ee44008373038505161a7824502760e7c01e834f00120e0c122836105360e2c0a283290fbe19f4963823a828b4b64003803d048a0d8416881790d36085410b81c10fbe19647a886c704760d4c83c912c8277036c0044139872e0d5209bc6591dfd049e194821502d102f604a80bd04c5048e005802a823f002c0eb40738696022403941038702530a080cf1909a2381a07ac0f5014103ee81e903e81f318b437d40f78e8e050a07ac14308ad03be31582c681d718ac3148a4881cf4fd40e040bd817a02e40ee40cf9dba15e2061ce3d04f602c62db83288133043c1544095817602f4015408d8652077c14540878076077c12440858c560a64372407b9eee191c7f2406787b610d202cc7671dc641ea026c73b0832103c7b2404788ca063c0cd8714808719143248ae4806f0e5c13b40318dfe1d1a015c1e50aca00544ad802b1ede1c144fb857909ea16dc28e89f925ea27c200ad2d913f207948d7802b002a1b8441d8fa324d215ec4fb402b93de079400ec7050a11005600a81e5220e03640a486410faa0d3c2bd845513f227bc4fb89f5071e1a1421e925e802b079487192b524e5004e00982a7220d004e15e90e30e0a4d842a481bf05d20dfc04240098086011c00e800b057a03bc01483ad002a00241b2809503ca15141638275068a0b0c92b8255058e09d4161838f25b2001c01581530db2082c8a2801302a900ae05381130cfa052c015401d80860af4023801500120d941b68029075a03bc00e8031235a07940da83950a8a4b64182800704ea00dc31386210e02054ca0e83a5011a029c93d823b04aa02c433e867f1076180c18184b1058207ac1bc4037860a09d4014807b270a054a018c02904c600dc018822d03c9005600480ef003a0af403381bd07260054156862b26e2075c9b2802d009a001c418880f0cce09f408f80c30c760ae404380591cc10056004806701de00740fb8e1d068a002c04c862b012a005204cd37104f5021e1c2863b1c4d019e0338099001600a43158087064e4e14066c701053d021e31583930052021c07380b906521c0438581e2810f18ac1c983c90ede1dcc40688310cce41cc3728fc5010e078433e86ab06520f6c261810924e1026600580670012026413d88b90559031e3808028813303bc04ad2db02c654d4165814d263e06c2046c5451eee029c41d867d0e9622841834067801203bc00e800b00cd01ee105856b228a04c415583070d7241ea033c0290e02019c315941d00521c0401b8393010e20c43b9807b06420ca405c826b06e249ba043c3930dca3f1429e81d080f74b64003855b270a078c17981b50a8a4ca405c8fdf0182125c41488310ed61cc43b9847b01da08fc1344067850a09ec3158037265249f41454031a35a3f0c467802d070a18ec28e851b0d8a1ae400382d50e79002601482bd0e0200240ef800b03ca078c88786450abe18ac1c980e723e6198c1b890fe801305e400e80ef0052022403394e3013a06f41d6803100124b7c916856905460a9c18f84650d7e1cb2018c36f008a36aa004c179013a1014014877b02e2201c04a80490062119435f86c5085a09740044031854e0a84081803080cf05e41d68b5f16e60a9c82681d5245a0992026c44f0551011e02182bd03fe011c12484010075011e0218029008e1c040e34047857a07fc31580ef003a011c1178037010d011e15e81ff0c56021c31592df046200b40e09329017220cc079871f1e6a070a01dc00b038100de1cb82c505920c0a00ec0ef057a00dc01483ad1b820074918818d238a38546f681f50c560e140f282c7246609541738685182604541208de8803b00a415e8037250e0eb470a91c5003a011c94391c51c2a37b401d81ff06ca188c0d494cb054200c2023cdc1238a37b494381f5008e188c04c81c0808f4a1c6e091c51c2a37e401d82a729960a843fa803126e206a413d4037837a01ec1cb82bd006e07d40058067009a011c0e088a903fd013601d9491009a46c49d780cf0b1a163c8a282570d46194c9f140478076) (ReplayFast.packedGroup 6 0x10b475e84291d6e16cc0a887a1094e12a46df80fd9d860be407e4049827a3ae409a8ebd1d8e01243658eb4809304f475c81351d7a04c475b85c71d8e1afc762800500924c1475485eb00d60c54092821f280a477c1d58d96824b04f475c81351d7a04c475b8ec70d7e3b142678125094e1d8c822834d02ff066c70d413d89b600144418ec10be23af409e8eb72612197c75f417b8332386a0b2c165027105c63618ebc82cb00140b88eb7084e05ec2688e0302ca017c04081791d7a177c0bf8eb504821d9c75481810ffe201432d91370436023c01780db1a9606946cb418190124524761417f82f613447018165034636fc75e80810ece3aa49238479226e2014404817d8d7a3b0a0bdc16502e23adc02f808102f205ec213817682f73b1c1f886bf009905de75e85df02aa05ce8a7814082cb05e40b2417182f205941f88081079610d40bc86bb1d8605be2549193200a05120b6c3311c05059e35f802882cb079c762407581c601d4850411b8256005475e811b1d6d058681a81e282bb00f408f415ba0d20bf20abc5472a3d0556202834082a310141e8414d880a0f4a0a4c4052139051e2028336828b101419a4141880a0fda00ac415002904f62098014827713ec00a4139881e005209ac40d002904c620380148257106400a41258b8e0682090c39304bd046e2e38736822b006c397410f890e14542414109a2a2126c0b740bf86be418202ac4d1099e383200bce0909a63c9a009c2510b4d003600688070026005c21a804d091645da00bc7051b061b541b38363001615ec0a140138e0a1b5c1b3835d06c602fa006c12b100e0154006810921c6108495786bb0e0a3f5c3618767100e058c2848d8f04564b64138888f002e043c00980ea821f296c0968d77193e35b46a881411acd042636180550e0a002c284857b01e90036006836706ba0d8c36480bf8016050c39a85470dcd003602a88070e0a1b448fc8109111e49e406a8509220e15ec2be83b90c763e2c904814302f2003405f80ea801b296c006812d193e079c6b641098e0a363a067c561019d041e32282288117022c00a40718d8e0052031c07100c5039e2708439002903761f98014819b21ac143866f070d00f608380dd019a077c0de803d074e039a01ec3990079041e06681df037a0c9c1d280e7818e0a7a066c1df037a05e406682b5018e0a7c0de8fdb0572191c0dc924501b649bc22990151076187c057843b0e960a44018867a819b077c0de828d001203741cc80291fd220ec92280cc81bb077c0de9371058d031681e80fb03f60c2c0b940b5821a043c54c404d886e013400a40a584b2005201ec00923b100ee01d80b503e200f411781bd010e00dc0ff8391014900f601d838d007902d6005834303ea02d411782d905b6031404380e6818b00dc9f592db03fe12ec0e340b5837a04e41628087024204c4675814d25b502960f8803d045e06f404380919fb2012e8b38008807b00ec16d834704921c0496c81c70096001a00ac00b002a029401e80b5014a1c14048804f0141024601e800b012102d60ef8278807b02d401e40998d660b1436a86ef274a419a01ec03d0e0a0294005857b01320c2205ac01d007902ce1ae86b3076e1b5201ec0a504f2002c00a81bd005209f408680dd0cf64dc43a481350e023e840a8803d02360024225942305c900f693d803c814b02cc87180a5256a4d82059c029014b1c14005801525b2029401e80b305ca3f144148fa11eee1c040a840b3806e04d2052c5e30e0a00dc09a835b00160054172870102a23f14315882910623e843b9942300123e6c09e80b90792060200bc01708ba1ada04cc1091f020982048c1df002901de28e8d2c80df15842ba4063812a284202cc095146202e45594041853e0bcc08a81e2806300c413d82ad022a0c3a018c3a10132075a00ac1e1006207840208a2b002a28bc0318963235e00f47bb883b1f4649a402c406383c201040318a2a802b07840208a2b002a258c031c4f500b101060f092df007a4b644b1804100b315ec514404183c216dc018c01d141d00560f08015201a289a00ac563006228a4020882f0f0616b401e92bd255a283c1cc8685002a05744f040418c52120495e8a0e807b0c8c1218323007a002c50d81df136254ec0058a1b162e18a405d863b01aa123c6b7403d807a002c50d403d864600742bd8af31c7a2c6201bc0290e020e6429f803d008208240e38037045e07041c68059073a0e9c0da92d9000e07c47bb883b06f209340e382090c8e07c47bb883f0e3a1df441d8fa3074e094c03b829b0d8e49bc11d82170b5e182440087df0d0212aa02cc041038e08241d392d9000e15741868077073e16c4937823b20d216bc41f871d0d8e121c1fa821c808300f401b802907324b64031804106b6463459893eb1f764b6c00480d929aa1e1c1cf8167003201641098d81053616343bb820f10164f6486f4059a5b61e1ca6a8167014a00640b181b10a4a146c291833f00b2437c35c814680b3172405a853b092210ba020c063006e00a41cc8059018a02440498543253e041c1d7839f0cb2010403783870be6049413990de80df018c062809300b2150c01b803d0122041c32c839f00520ebc004929f028a4b641cc80b303aa056c2e0813b252601ba059c105073e196402080930122001ca6a8223059e)))) (q (q (ReplayFast.packedGroup 6 0x17c74d805b00420d9402e883f101e18ac378405fa6d2002202ec021055a0d741b280a120d2002412481f7000648cc1878685000637b48e292311e3e33ec1208f308043015c14282950042032400480db00b9008614a8057050a002c13d854501420ab41c780270c8a00841ae805f077a01f202fc2850c8a00a4156855b01420d5c32c9069074e036c99f88870b6208ec41d883f0c3e084c3008fa30e3a0ce419f926900e20b2c35c8117061e4dcc09f820726e9008602b8295050a0ab41c7800b04f6151414b80a10516008493d80a7107620f433e86830d0a1a047d18789061e4ca4310806b06ae017c197944700f6085c251943880d73e8c994861f0a9a0e6415e88ed00263f4c08280cb07621fbc260405f8c9a036ca7f87c700e10176005827b22160d94a118647107620fc7d1877d0fbe0a6c33e805e804f001c02e870500ba002c13d8701050a19140138fdf06c9009e02e80270e020a140a58183055a0e6414680091b1647641a184a50515009e1ab802700d34da41b2402786ae192406d800b04f60a5c2ad80a1072a15147d3861f0c42015c142942325ae0e9c1d985b1047620ec41f824b087617843a58fa30e3a1f7c087867d07ea017c1569269004e0c3c08590070521017e0c2828b042a092202ec05d01421db4014405d8142037402e804f809e00a202ec7051af2124c02d87010c8a3da432c828d00123c9202dc02f00af031c80680a0805f0a140508549256200bc02b805b050a0bfc017405b850a002c4b6932910621dcc398910701b2264c05c80ed04d2030411f898080af0a142b294692142187c31589931b1623b40db8012805f0a14050800b12da0e542a2856528d2441c2a489a3005e4f7c28b93ed01c64da47d380a91326187c1cc846e805f00bc142856528d242843c99106805f0a142b280a127be152409980010a5e41ac005896d072a1514a3491070a2e4fb40718787015207147d389930c3e0e64140940c805b07749fc8122804b0d1c1a581f0802b15848cf4005805a001a001c04519b200bc701818700b6001475a80151d7a04ac001830d06263aa48e58eb909a205da001c04519b2001475a80151d7a0904095802f1c06016c0c38003011e1c8c393865b208a16140aa8ea90992134425c8eb88007011466c80151d7a04ac0178e0300b6061c00180351d6e00942688124804b1ca40aa4015808a33640178e03030e3e2476281e71d7201a40228cd9005e380c0c38f891d8a079c75c801523663ada002c04519b200140958ebd002a3adc02b91b31d7100160178e03008a336402b8eb9030e01740228cd9000a36fc02b8eb9005e380c0c38ebd06f603f475b400580ae3ae40228cd9005e380c0c380251d7a04ac002841b1d6e00d42d984171d5201fc2ff805f223a05543e990170292112405f80a080bf009475e804519b200bc701818700ae3ae4095800508363adc0b7817c804b015c75c804519b200bc701818710fa017c00a811b000a3adc2e3802500a61164761921f23363aa425384b509be3b1488e866b0bd20c6c1a6826f0d3d017e02b8eb9008a33640178e03030e017620e8eb702de026a02bc04519b200bc701805b030e04e426881e702aa3b143e8909b0282177c0b8402f808a3364017819d00ae3ad2017c04519b201ac75c816500ba3adc00a8431005e3af40f380a11d8a122c0b34057808a33640358eb900be017475b8015005e3af43a18ea90bd6035c0a087b101a6015a06bc06b1d7200bc75e84cf01ad01ae0228cd900ba3adc00a802f1d7a01a6210800480bb00bc75e804519b201740178ebd084e001202ec13920a23ae2017c04519b21804017924704821d9c0698eb51d8a46940f38eb8805f01ac0348131100a00bc02e413180d604c40228cd9025601a4a1c85af1d7e118400241318bc2177475487671d8900be0228cd9005e352c231800480bb1f5c89b804519b204ac02e8ea901a6055404784c90972017c75c40d3808a05ec66c405d808a3364095805d02f6023a035c0690892011466c812b1d6e04c406980350b6640ec7fe814880d3011466c812b0c0201ac75b84350262034c4138dbf00d23aa40bd841680d3011466c80691d6a06748e580a102d612e2034c04500d23362069c04519b204ac30092470482034c75a41318c02011466c812b086a17746c18ec480d7011466c812b00d6049675c80fd88360012034c1a300d101ae0228cd902ca01a60bd80a080af41140aa4049828a40140a64045800a0124216842308523af475c8eb700ae3ad41d48dbf008a13444038e02808b01242168ebd00ae3ad42148eb708463ae42ef806b0c3a3aa41d48dbf008a3f2440381791c060554034817280d7012402b8eb5100641140bf815480af015c6df804908463ae407e81250092108c75c836700ae01ac6df412589921344092405780920d9c02b848b0262028207ec04906ce015c24580a101fa36fc098c18f1c3503f602484231d7204c41b3806b885a3af42ef84291d6e01147e48ea900d605043d89045028e129c25480fc824b4d0c701405786ce12442248049085a3af42118eb90bbe04943d1909b00ae04c40a0806900d6380c1968ea88263133c268816d1d89015e02484231d72015c26484d10ef6380a02bc049085a3af42118eb90bbe10a475b80070282015c2638dbf29a20ddc70d41258092) (q (ReplayFast.packedGroup 6 0x2e00185270a424aa2004c5d5033a062465f4005886a0292001c005002e015c00b8005005e002c00482d10006016c24d80a10a9a0a2c2b4828524f620ec7d1801b06ca06ac001805b093602842a6827b0fbe02dc097401b802e0014001828b24f6002c7f0827a800b001401b804b00521c041b3800b005a008c01b800905a20ec41be8025010200d401d81530a8a3f140188021106619041cf871f00360adc00f80df03de010201ac08108920d9c01b800905a2005c06c80e91c9a1e7c24984631c9206cc01a8049094e1a8201dc0250102443c005802d004600dc00482d104ea0e9493d8645047620ec41f860125b23e8c38e8007007e043c03883f100cd0096005802d004600dc00492d9000e009401d910f023a09d405686eb074a4e1441f833b0c3e1cc421d8291015e03b201dc023006e054c7e2802101e220c2012d2d9000e0d9c1d8837d001600b401b800901b2076c0ea8553029600940a98fdf0c820adc1cf4025804a3f8c13a402581b20e340da82c302261a6c7bb92591076084c0518fa305663f141ac4023806e0e1431d81b9017a03540258d5c8013009403d803b002e01a400b803b014200bc01280231f2a000c02b922d011a0a1406480d9010e2134004403b806e0244012c017055a00dc16380ef001600b48858fc50172000c96c82b5001220a441883c1064e001c7d0880f048e3ddc331829f0c8219449d54023837a005c1568037058e4dc408f4017804600940de800b00a600ec063806b005a001c9fa841f1fb619f43a487c1037a05e40298dad0286000c39a81d903aa37dc29180d9029e005c1908645297e01c201dc0290e02002401281bd001601ac0168023000e107c3a48fa10f0a508c0018321029e057c0e34023804600960ef800b0059008e0de80230ad2000c2b38179001600b4029805b093600ec01e832127ea3f6c33e8159297e009201ec49b24f641a4375833300121a549fa8fdb04a2139430a867d002e52fc07d403b837a002c0ae802d10761d2c20f40238006159c005802d007a077c9b8815304ea1c0c20f4021815e02e4808802c802f0c94001d499000500169f5800386ba005c0058003000a112c011803700421d94003815d00a6107c3a48fa100760024a118073038d00ee00b800b0046112c01b80210eca0574029835d007601140e3403b8046005c2258007000a002c0018fdb006e00843b2815d083e1d247d0854500a623e430f803b06ba1574970805304120116044834b19e601946e8403b8732002c0018251057a01f4066834b035d008e01180050076011400b800b000606f47ed82630896001c146800906ba009c02993f50cfa0b1c0ff813b01120d2c9b9806519e501160059371000500ee0058003000a4dc41ac8153002e112c176855d0016000c2a2800525c206f441d82c70e961c4c01380238052001400b816306be03cc96d8fbb036206b437a839f00c2394a002c0170896008c0b1835f01e64b6c7dd81b101b214940368005281200b401b839f072a1514725850f1f4e14b413140318a1e054a011c0170896002c01681df004d005e00580030046077c96f8027006e005c74d8305057d005e011800b0006077c96f802725b60d6c01b816327d600a400381f3051a080c08180090d2a0ac40d88017037e011403f803b047a3f9a011c00b000606f4011803700624dc412a4031a6e238f416340238016000ca4c835d010a05d48d5802300ba002c0019499010a05d41ae91ab0106008e0de80311fb64dc433d831d04aa1d240118fa100a902160de949900160b7c0188003004e001c0428fdb26e223e433d831d04aa187c3a4807d1f42508c17e40858016000c041c1bd1c7a057202ac15b05e5005e08086c100aa005a03fc153038e07dc14f401b8036003c07094e506dd014e029802c8033163403f8019207d00ce2b091cb006622c203fc58f07c6111a015c0f90055017e05a802a80a7043401e402d80521c0402f816900a6078c016805f02d2191c01483af00060ca401b827b03824a7c0938349026d00b6063802d0686078c001832900be05a41d183b101920e241cc81d7005604842898084805b032402f8169005a000c19481c1253e049c778836704f60224a3594e329e6063c6e4405f80be0a3403dc009019100b601681bd00bf00a438080030652078c02f94d70055017e0018329074a075c1c7828d00120b0c01b825104f6016c1a3889505ae15a424d855f248a139c41d80c50f023e8c041929103b900b60b481bd03ae000c1948029005a0ebc10881c0805b05a4063942503c5000e02f81c11d36075c03d827b006e3eec015851b0a4a07dc00184e9005901ee0e0805f1d36075c1a5808902f20d7467994e329e637440c78e4680bf5264004828d057e00dc01492df05ae0ebc0f19423107e1df40f18647074e070413d8089051a196406d823b10de08dc6d089bf1a0d014e0b0802a804b016c03581df004a022c086819f0a9a053c0038fa9097a045402994c10926022c04b405b80b6017c03f807b03be074203fc1df03ad01ee0ef80b080bf00c4145830f055a0bdc1a2824880b7017c13d805b061d017e02f806b807a075a02fc0c303a20c04154841f0e923e84014870124f60b7a02ec1bd00b738f41564027805e009c850402f80b60a2c0108365004e002c13d927f22fe00ba02dc02106ca) (ReplayFast.packedGroup 5 0x460148005003e01040038363001a050c000805d01420d7401b803b00164e7c4df80a9002204441e380890c52006c76c863b290e169a008c029000a001c01b89bf27da00042b3801f00820d8c006814300ba028400a81990cb236dc69c80110085005632c8cb51956077c083400d8052001c000801f009600348a882f50d7a106c01e400d8052126c00f804b0056001c1b1800100820014006865d00ca1af402f40078052007c01a8006801336f400b8dee800f00a400f806f002a01040028007001a0022003c01508ae001c00289bf006d001e00c801f0dae005422b801d0ba600a400f888f00321b5c037805d002a001c020809f003a1634a1e804700d9007600f80190a12160a00cc06f002a006422b842d005d0066014801f00de003400a8005008200267b884c700110056014801f000a01c2003c029003e001400386b300d21b4401980150142017401880b3021219c434940158052007c00386b300d200cc0208005002a00c404e860f0be200fc0a1824e802b001c00f86b300d20064006801d00ae005408c824e803b007c00386b300d2108402d401989d6014c2108066802302ec04480e513b6117c00c40078052009c00f8041000a00dc0278049003a0ed400380f500aa0e64383802109ea0162000c06b000200e4028804c800301e400f8045005a01ac008848f000101ae365806a80e30044050401b803632ca013c005004d01461b3809c808b4b6404e4031872e0d8c04c4005805e00c40028039012601441cc8045057d014600f922a8073013c247400586ce007c01c805125b2001201cc367007101461b38051009f007c027406d81aa18ec075812d1ad635d46b383a91a79017e20d90da80a300bc247837f007306cc00681b0804318ec0288017001e34e200cc9eb017629f2000c0e700020132008c0210045001636a86d7225201b4002400f8c56017a000c039079a000424d802d005614bc00c83eb0e6e003c00840398dfa0f9c01c83e90b1a4cf4026406f803e01ae035802e80db3ee40d9406b809e123a034c01f0da9019e23a80330c6100460158067002203fa032c49b00c900ce2e284fd0da1000e019800280cf055c0014065a296000a00ac0150005018603a8002801b0034001405d862e000a02dc0cf0005015e03b800280ab03dc001405380de000a025c7a9000501262bd8002803b007400140458156000a020cb99000500fe1128002807b54ac001403ba142000a01bd107000500d63a3800280633f5c001402fa1c6000a016c561000500ae2a380028053159400140258afa000a011c579000500862a48002803f1c14001401b831e064a00bc1df0055))) (q (ReplayFast.packedGroup 2 0x402e80a10022000c911863b0011003e31d8d39002e34f2001c0290022001400f8041000e0d8c006800100ba02841ae8111078e0064a1d80250046488c216851d0c7602548e2800f000635d46ab82331aa100660068011002b00a4002800706c6007c020800100ba02841e380890286488c31d800f0035) (q (ReplayFast.packedGroup 1 0xd8c02e80a1000600dc01d804928d2002c02a907d114a1dec0db806101a20054009800f00c6016417b8128800700a4002801f0082001c1b1800d0286) (ReplayFast.packedGroup 0 0xa4002801f0082001c1a1800106ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37204 : (runProg 6 (evenMask 217) (s37204,get4 s37204 0) p37204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h39 h44 h56 h62 h64 h72 h79 h80 h84 h96 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u93 (R u79 Z1582 79) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s37204 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z908,Z5103,Z908,Z908⟩,⟨Z1815,Z6364,Z1815,Z1815⟩,⟨Z2628,(R Z7305 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z141,Z4136,Z141,Z141⟩,⟨Z1138,(R Z5398 u84 84),Z1138,Z1138⟩,⟨(R (R u39 Z1999 39) u40 40),Z6664,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u62 Z2953 62),(R Z7457 u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4451,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,Z5616,Z1354,Z1354⟩,⟨(R u44 Z2257 44),(R Z6831 u40 40),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 (R u96 Z3297 96) 124),(R Z7587 u64 64),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨Z570,(R Z4951 u84 84),Z570,Z570⟩,⟨(R u93 Z1493 93),Z6060,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R Z7053 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3564,Z7835,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3857,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,Z5132,Z979,Z979⟩,⟨Z1850,Z6432,Z1850,Z1850⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7402 u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z194,Z4186,Z194,Z194⟩,⟨Z1175,Z5445,Z1175,Z1175⟩,⟨(R u109 Z2121 109),Z6727,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3024 u60 60),(R Z7484 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z488,Z4566,Z488,Z488⟩,⟨Z1383,Z5674,Z1383,Z1383⟩,⟨(R u109 Z2316 109),(R (R Z6862 u40 40) u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3341,(R (R Z7642 u24 24) u64 64),Z3341,Z3341⟩⟩,⟨⟨Z593,Z4974,Z593,Z593⟩,⟨(R u93 Z1534 93),Z6180,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2516 113),Z7124,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1009,Z5182,Z1009,Z1009⟩,⟨(R u109 Z1905 109),Z6500,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R Z7420 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z281,(R Z4295 u84 84),Z281,Z281⟩,⟨Z1254,Z5494,Z1254,Z1254⟩,⟨(R Z2185 u108 108),(R Z6779 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3085 124),(R Z7508 u24 24),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z507,Z4651,Z507,Z507⟩,⟨(R Z1412 u95 95),Z5797,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6938 u40 40) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3422,(R Z7706 u40 40),Z3422,Z3422⟩⟩,⟨⟨Z695,Z5016,Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6248 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z7204,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4088,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1102,(R Z5347 u84 84),Z1102,Z1102⟩,⟨Z1962,(R Z6568 u64 64),Z1962,Z1962⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7439 u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u79 Z343 79),Z4366,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1328,Z5553,Z1328,Z1328⟩,⟨Z2233,Z6801,Z2233,Z2233⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7543 u40 40),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u79 Z543 79),Z4909,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u96 Z1451 96),Z5976,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2409 109),Z6982,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3500,(R Z7762 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z790,(R Z5078 u84 84),Z790,Z790⟩,⟨Z1753,(R Z6309 u80 80),Z1753,Z1753⟩,⟨(R u49 Z2579 49),(R Z7247 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z930 u84 84),Z5109,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1821,Z6384,Z1821,Z1821⟩,⟨(R Z2652 u60 60),(R Z7334 u24 24),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u8 Z158 8),Z4151,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1145,(R Z5411 u84 84),Z1145,Z1145⟩,⟨(R u39 Z2003 39),Z6680,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z2975 124),(R (R Z7463 u40 40) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z459,Z4475,Z459,Z459⟩,⟨Z1358,Z5624,Z1358,Z1358⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z6838 u64 64),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3318,(R Z7608 u40 40),Z3318,Z3318⟩⟩,⟨⟨(R u44 Z575 44),Z4956,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1500,Z6084,Z1500,Z1500⟩,⟨(R u49 Z2496 49),(R Z7072 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3575,(R Z7847 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z985 u84 84),Z5150,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1857,(R Z6448 u64 64),Z1857,Z1857⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7407 u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4264 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z5464,Z1181,Z1181⟩,⟨(R u44 Z2150 44),(R Z6747 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3030 124),(R Z7489 u24 24),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z495,Z4587,Z495,Z495⟩,⟨Z1388,Z5692,Z1388,Z1388⟩,⟨(R u109 Z2322 109),Z6875,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3357,(R (R Z7661 u24 24) u40 40),Z3357,Z3357⟩⟩,⟨⟨(R Z612 u80 80),Z4982,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u96 Z1643 96),Z6196,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2520 113),(R Z7166 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4052,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),(R Z5318 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z6520,Z1924,Z1924⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7424 u24 24) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z291,Z4314,Z291,Z291⟩,⟨(R u93 Z1287 93),Z5512,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,(R Z6784 u80 80),Z2189,Z2189⟩,⟨(R u124 Z3093 124),Z7512,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z511,Z4671,Z511,Z511⟩,⟨Z1421,Z5810,Z1421,Z1421⟩,⟨(R u109 Z2357 109),(R (R Z6945 u64 64) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3451,Z7718,Z3451,Z3451⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5024,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6264 u40 40),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7215 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1118 u24 24),(R Z5358 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1966,Z6588,Z1966,Z1966⟩,⟨Z2893,(R (R Z7443 u64 64) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u8 Z358 8),Z4401,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1335,Z5567,Z1335,Z1335⟩,⟨(R Z2238 u108 108),(R Z6810 u40 40),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3211,(R Z7556 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z547,Z4915,Z547,Z547⟩,⟨(R u29 Z1468 29),Z5992,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6991 u64 64),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3512,(R Z7772 u40 40),Z3512,Z3512⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5083 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1760,(R (R Z6317 u40 40) u80 80),Z1760,Z1760⟩,⟨(R u49 Z2590 49),Z7280,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,Z5118,Z934,Z934⟩,⟨Z1828,(R Z6400 u64 64),Z1828,Z1828⟩,⟨(R u49 Z2682 49),Z7349,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z176,Z4162,Z176,Z176⟩,⟨Z1161,Z5426,Z1161,Z1161⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6696,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2988 124),(R (R (R Z7467 u40 40) u64 64) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z475,Z4492,Z475,Z475⟩,⟨Z1365,Z5638,Z1365,Z1365⟩,⟨(R u45 Z2299 45),(R Z6847 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3324,Z7624,Z3324,Z3324⟩⟩,⟨⟨Z579,Z4961,Z579,Z579⟩,⟨(R u29 Z1508 29),Z6116,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),(R Z7077 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z992,Z5158,Z992,Z992⟩,⟨(R Z1866 u108 108),(R (R Z6464 u24 24) u40 40),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2770,(R (R Z7411 u24 24) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z249 8),(R Z4276 u84 84),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1193,Z5472,Z1193,Z1193⟩,⟨Z2161,Z6758,Z2161,Z2161⟩,⟨(R u124 Z3034 124),Z7496,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z499,Z4596,Z499,Z499⟩,⟨Z1396,Z5754,Z1396,Z1396⟩,⟨Z2329,(R Z6880 u64 64),Z2329,Z2329⟩,⟨Z3395,(R Z7675 u24 24),Z3395,Z3395⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4992,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z6216,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R u49 Z2524 49),(R Z7192 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4064,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),(R Z5330 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1947 u40 40),Z6533,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2831,(R (R Z7429 u24 24) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R Z295 u72 72),Z4342,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1307,Z5520,Z1307,Z1307⟩,⟨(R u44 Z2198 44),(R Z6789 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7519,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z534 u15 15),Z4691,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R (R Z1438 u32 32) u60 60),Z5856,(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u109 Z2364 109),Z6954,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3456,Z7728,Z3456,Z3456⟩⟩,⟨⟨(R Z722 u77 77),Z5041,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1733,Z6284,Z1733,Z1733⟩,⟨(R u113 Z2556 113),(R Z7227 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4103,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1124,(R Z5376 u84 84),Z1124,Z1124⟩,⟨Z1972,(R Z6608 u40 40),Z1972,Z1972⟩,⟨(R u113 Z2927 113),(R Z7448 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),Z4432,(R (R (R u8 Z378 8) u24 24) u40 40),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨Z1344,Z5580,Z1344,Z1344⟩,⟨(R u44 Z2243 44),(R Z6817 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7567 u24 24),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4938 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1474 29),Z6012,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2469,(R Z7013 u40 40),Z2469,Z2469⟩,⟨Z3530,(R Z7790 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5090,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R Z6336 u80 80),Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R Z7289 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z957,Z5126,Z957,Z957⟩,⟨(R u44 Z1838 44),Z6412,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2719 113),(R Z7398 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4168,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1170 u24 24),Z5436,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z2090 45),(R Z6712 u64 64),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3017,(R Z7480 u80 80),Z3017,Z3017⟩⟩,⟨⟨Z481,Z4556,Z481,Z481⟩,⟨Z1375,Z5665,Z1375,Z1375⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6857 u40 40),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3331,(R Z7634 u24 24),Z3331,Z3331⟩⟩,⟨⟨(R u44 Z583 44),Z4969,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6148,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2512 113),(R Z7087 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,Z5172,Z999,Z999⟩,⟨(R Z1870 u108 108),(R Z6484 u24 24),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2783 u120 120),(R (R Z7415 u40 40) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4288 u84 84),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1199 u95 95),Z5480,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2180,(R Z6763 u64 64),Z2180,Z2180⟩,⟨(R u124 Z3079 124),(R Z7503 u24 24),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z503,Z4603,Z503,Z503⟩,⟨(R Z1407 u95 95),Z5774,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u45 Z2333 45),(R Z6902 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3413,(R (R Z7686 u24 24) u64 64),Z3413,Z3413⟩⟩,⟨⟨Z671,Z4997,Z671,Z671⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),(R Z6232 u64 64),(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨(R u49 Z2528 49),(R Z7199 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4083,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),(R Z5342 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,Z6552,Z1951,Z1951⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R (R Z7433 u24 24) u64 64) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z300,Z4349,Z300,Z300⟩,⟨Z1321,Z5527,Z1321,Z1321⟩,⟨Z2215,(R Z6794 u24 24),Z2215,Z2215⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7531 u40 40),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z538 u15 15),(R Z4905 u84 84),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u124 Z1443 124),Z5964,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2385 45),Z6967,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3493,(R Z7742 u40 40),Z3493,Z3493⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),(R Z5073 u84 84),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95)⟩,⟨Z1737,(R Z6300 u80 80),Z1737,Z1737⟩,⟨Z2575,(R Z7240 u40 40),Z2575,Z2575⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4126 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1133,(R Z5384 u84 84),Z1133,Z1133⟩,⟨Z1976,(R Z6624 u40 40),Z1976,Z1976⟩,⟨(R u113 Z2939 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z429,Z4444,Z429,Z429⟩,⟨Z1349,Z5593,Z1349,Z1349⟩,⟨(R u44 Z2249 44),(R Z6824 u24 24),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3260 u95 95),(R Z7580 u40 40),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z565,(R Z4943 u84 84),Z565,Z565⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6028 u64 64),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7029,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3538,(R (R Z7811 u40 40) u64 64),Z3538,Z3538⟩⟩,⟨⟨Z898,Z5096,Z898,Z898⟩,⟨Z1800,(R (R Z6348 u64 64) u80 80),Z1800,Z1800⟩,⟨(R u113 Z2614 113),(R Z7296 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5105,Z926,Z926⟩,⟨(R Z1817 u103 103),Z6368,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2635 56),(R Z7308 u24 24),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R u8 Z146 8),Z4138,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1140,(R Z5402 u84 84),Z1140,Z1140⟩,⟨(R (R u39 Z2000 39) u40 40),Z6668,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u62 Z2964 62),(R Z7459 u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4452,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z5618,Z1355,Z1355⟩,⟨(R u44 Z2260 44),Z6833,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u96 Z3300 96),(R Z7597 u40 40),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u44 Z572 44),Z4952,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1495 93),Z6068,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2492 49),(R Z7068 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3566,Z7844,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,Z5133,Z980,Z980⟩,⟨Z1851,Z6436,Z1851,Z1851⟩,⟨(R u62 Z2742 62),(R (R Z7403 u40 40) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u1 Z195 1),Z4187,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1177,Z5447,Z1177,Z1177⟩,⟨(R u109 Z2122 109),Z6737,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3026 124),(R (R Z7485 u64 64) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z489,Z4567,Z489,Z489⟩,⟨Z1384,Z5675,Z1384,Z1384⟩,⟨(R u109 Z2318 109),Z6869,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3351,(R (R Z7651 u24 24) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z594,Z4978,Z594,Z594⟩,⟨(R u29 Z1564 29),Z6184,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),(R Z7147 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1010 u24 24),Z5186,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u109 Z1906 109),(R Z6504 u40 40),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2791 56),(R Z7421 u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z282,(R Z4296 u84 84),Z282,Z282⟩,⟨(R u29 Z1255 29),Z5498,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2186 u108 108),(R Z6780 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3087 124),(R Z7509 u24 24),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z508,Z4652,Z508,Z508⟩,⟨Z1413,Z5801,Z1413,Z1413⟩,⟨(R u45 Z2338 45),(R Z6941 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3427,(R Z7707 u40 40),Z3427,Z3427⟩⟩,⟨⟨Z696,Z5020,Z696,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6252,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z7205,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4094,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,(R Z5351 u84 84),Z1114,Z1114⟩,⟨Z1963,(R Z6572 u40 40),Z1963,Z1963⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z7440 u80 80),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4368,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1329,Z5554,Z1329,Z1329⟩,⟨Z2235,(R Z6805 u64 64),Z2235,Z2235⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7544 u40 40),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u79 Z544 79),Z4911,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u124 (R u96 Z1452 96) 124),Z5980,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨(R u109 Z2411 109),(R Z6984 u40 40),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3503,Z7766,Z3503,Z3503⟩⟩,⟨⟨(R u8 Z792 8),(R Z5079 u84 84),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1755,(R Z6312 u80 80),Z1755,Z1755⟩,⟨(R u49 Z2587 49),(R Z7267 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3826,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z931 u84 84),Z5110,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1822,Z6388,Z1822,Z1822⟩,⟨(R u124 Z2662 124),(R (R Z7335 u24 24) u40 40),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z159 8),Z4152,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1146,Z5418,Z1146,Z1146⟩,⟨Z2067,Z6684,Z2067,Z2067⟩,⟨(R u124 Z2976 124),(R (R Z7464 u40 40) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z465,Z4480,Z465,Z465⟩,⟨Z1359,Z5632,Z1359,Z1359⟩,⟨(R (R u44 Z2267 44) u60 60),Z6839,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3319,Z7618,Z3319,Z3319⟩⟩,⟨⟨Z576,Z4957,Z576,Z576⟩,⟨(R u29 Z1505 29),Z6092,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R Z7073 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3577,(R Z7848 u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z986 u84 84),Z5151,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1860,(R Z6452 u24 24),Z1860,Z1860⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7408 u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4266 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1184,Z5466,Z1184,Z1184⟩,⟨(R u44 Z2151 44),(R Z6749 u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3031 124),Z7490,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z496,Z4588,Z496,Z496⟩,⟨Z1389,Z5693,Z1389,Z1389⟩,⟨(R u109 Z2323 109),Z6876,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3359,(R (R Z7662 u24 24) u40 40),Z3359,Z3359⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4985,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u96 Z1645 96),Z6200,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2521 113),(R Z7173 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4058 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1056 29),(R Z5320 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1943,Z6524,Z1943,Z1943⟩,⟨Z2802,(R (R Z7425 u24 24) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z292,Z4318,Z292,Z292⟩,⟨(R u93 Z1292 93),Z5514,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2191 44),(R (R Z6785 u40 40) u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3096 124),(R Z7514 u40 40),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z512,Z4672,Z512,Z512⟩,⟨Z1427,Z5838,Z1427,Z1427⟩,⟨(R u109 Z2359 109),(R Z6947 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3452,(R Z7722 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5028,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1712,Z6272,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z7216,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4100,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1119 u24 24),(R Z5362 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1967,Z6592,Z1967,Z1967⟩,⟨(R u49 Z2895 49),(R Z7444 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u8 Z364 8),Z4403,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1336,Z5571,Z1336,Z1336⟩,⟨(R Z2239 u108 108),Z6812,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7558,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z548,Z4916,Z548,Z548⟩,⟨(R u29 Z1470 29),Z5996,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6996,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3521,(R (R Z7775 u40 40) u64 64),Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5087 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1761,(R (R Z6320 u40 40) u80 80),Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z7284,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z5120,Z936,Z936⟩,⟨(R u44 Z1832 44),(R Z6401 u24 24),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2708 113),(R Z7352 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z182,Z4163,Z182,Z182⟩,⟨Z1165,Z5430,Z1165,Z1165⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6700 u64 64),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2997 u126 126),(R Z7475 u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z476,Z4495,Z476,Z476⟩,⟨Z1368,Z5642,Z1368,Z1368⟩,⟨(R u45 Z2301 45),(R Z6848 u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3326,Z7625,Z3326,Z3326⟩⟩,⟨⟨(R u44 Z580 44),Z4965,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6128,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2509 113),(R Z7078 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z993,Z5159,Z993,Z993⟩,⟨Z1867,(R Z6472 u24 24),Z1867,Z1867⟩,⟨Z2779,(R Z7412 u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z250 8),(R Z4280 u84 84),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R Z1195 u95 95),Z5474,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2170,Z6759,Z2170,Z2170⟩,⟨(R u124 Z3035 124),(R Z7500 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z500,Z4599,Z500,Z500⟩,⟨Z1400,Z5768,Z1400,Z1400⟩,⟨(R u45 Z2330 45),(R Z6882 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3399,(R (R Z7677 u24 24) u64 64),Z3399,Z3399⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4993,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u96 (R Z1654 u95 95) 96),Z6220,(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨(R u49 Z2525 49),(R (R Z7194 u40 40) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4067,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),(R Z5334 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1948 u40 40),Z6536,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7430 u24 24) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4344,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1309,Z5523,Z1309,Z1309⟩,⟨(R u44 Z2199 44),(R Z6791 u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7521 u64 64),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z535 u15 15),Z4692,(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R (R Z1439 u32 32) u60 60),Z5890,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨Z2382,Z6960,Z2382,Z2382⟩,⟨Z3458,(R Z7729 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z768 79),Z5042,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1734,Z6288,Z1734,Z1734⟩,⟨(R u113 Z2557 113),(R Z7233 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1125,(R Z5377 u84 84),Z1125,Z1125⟩,⟨Z1973,(R Z6612 u40 40),Z1973,Z1973⟩,⟨(R u113 Z2928 113),(R Z7449 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u24 24) u40 40),Z4434,(R (R (R u8 Z379 8) u24 24) u40 40),(R (R (R u8 Z379 8) u24 24) u40 40)⟩,⟨Z1345,Z5588,Z1345,Z1345⟩,⟨(R u44 Z2244 44),(R Z6818 u24 24),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3237 u61 61),(R Z7572 u24 24),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4939 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1475 29),Z6016,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2475,(R (R Z7015 u40 40) u64 64),Z2475,Z2475⟩,⟨Z3531,(R Z7803 u40 40),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5092,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1770 39),(R Z6341 u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2605 113),(R Z7293 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z959,Z5128,Z959,Z959⟩,⟨Z1845,Z6416,Z1845,Z1845⟩,⟨(R u113 Z2720 113),(R (R Z7399 u24 24) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4170,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1171 u24 24),Z5437,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2110 109),Z6720,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3018,(R Z7481 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z483,Z4561,Z483,Z483⟩,⟨Z1380,Z5666,Z1380,Z1380⟩,⟨(R u109 Z2313 109),(R Z6858 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,(R (R Z7635 u24 24) u40 40),Z3333,Z3333⟩⟩,⟨⟨(R u44 Z584 44),Z4970,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z6152,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u113 Z2513 113),Z7103,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1003,Z5173,Z1003,Z1003⟩,⟨Z1871,(R Z6488 u24 24),Z1871,Z1871⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7417 u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4292 u84 84),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1200 u95 95),Z5488,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2182,Z6766,Z2182,Z2182⟩,⟨(R u124 Z3080 124),(R (R Z7504 u24 24) u40 40),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z504,Z4604,Z504,Z504⟩,⟨(R Z1408 u95 95),Z5778,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u45 Z2334 45),Z6911,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3417,(R (R Z7687 u24 24) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z682,Z5001,Z682,Z682⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6236 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R Z7200 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4084,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1091,(R Z5343 u84 84),Z1091,Z1091⟩,⟨Z1954,Z6556,Z1954,Z1954⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7434 u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4350,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1322,Z5546,Z1322,Z1322⟩,⟨Z2229,Z6795,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7540 u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u79 Z539 79),Z4906,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 Z1445 96),Z5968,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6974 u24 24) u40 40),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3495,(R Z7743 u40 40),Z3495,Z3495⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),(R Z5074 u84 84),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95)⟩,⟨Z1749,(R (R Z6304 u24 24) u80 80),Z1749,Z1749⟩,⟨(R u49 Z2576 49),Z7242,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4128 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1134,(R Z5385 u84 84),Z1134,Z1134⟩,⟨(R u39 Z1993 39),(R (R Z6628 u40 40) u64 64),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2942,(R (R Z7453 u40 40) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z434 65),Z4447,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,Z5610,Z1350,Z1350⟩,⟨(R u44 Z2251 44),(R Z6826 u24 24),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R Z3261 u95 95),Z7582,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z567,(R Z4945 u84 84),Z567,Z567⟩,⟨(R u93 Z1485 93),Z6036,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2485 u80 80),(R Z7030 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3539,(R (R Z7814 u40 40) u64 64),Z3539,Z3539⟩⟩,⟨⟨Z905,Z5097,Z905,Z905⟩,⟨(R Z1812 u103 103),Z6352,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),(R Z7298 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3799,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z927,Z5106,Z927,Z927⟩,⟨Z1818,(R Z6372 u40 40),Z1818,Z1818⟩,⟨(R u56 Z2641 56),(R Z7312 u40 40),(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨(R u8 Z147 8),Z4140,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1142,(R Z5403 u84 84),Z1142,Z1142⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z6672 u64 64),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u62 Z2965 62),(R (R Z7460 u64 64) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u65 Z452 65),Z4468,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,Z5619,Z1356,Z1356⟩,⟨(R (R u44 Z2263 44) u60 60),Z6834,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 (R u96 Z3309 96) 124),(R Z7606 u40 40),(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩,⟨⟨Z573,Z4953,Z573,Z573⟩,⟨(R u93 Z1497 93),(R Z6072 u40 40),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2493 49),(R Z7069 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3572,(R Z7845 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z983 u84 84),Z5137,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1854,Z6440,Z1854,Z1854⟩,⟨Z2744,(R Z7405 u80 80),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z221 65),Z4188,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1178,Z5448,Z1178,Z1178⟩,⟨Z2133,Z6743,Z2133,Z2133⟩,⟨(R u124 Z3028 124),(R Z7486 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z491,Z4568,Z491,Z491⟩,⟨Z1385,Z5687,Z1385,Z1385⟩,⟨(R u109 Z2319 109),Z6871,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3352,(R (R Z7652 u24 24) u40 40),Z3352,Z3352⟩⟩,⟨⟨Z599,Z4979,Z599,Z599⟩,⟨(R u29 Z1566 29),(R Z6188 u24 24),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),(R Z7149 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4050,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1015 u24 24),(R Z5314 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u109 Z1917 109),Z6512,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7422 u64 64) u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z283,(R Z4310 u84 84),Z283,Z283⟩,⟨(R u93 Z1281 93),Z5502,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R (R Z6781 u24 24) u80 80),Z2187,Z2187⟩,⟨(R u124 Z3089 124),(R Z7510 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z509,Z4655,Z509,Z509⟩,⟨Z1415,Z5802,Z1415,Z1415⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6942 u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3430,(R Z7708 u40 40),Z3430,Z3430⟩⟩,⟨⟨Z714,Z5022,Z714,Z714⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6256,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7207 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4095,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1116 u24 24),(R Z5353 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1964,Z6580,Z1964,Z1964⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z7441 u80 80),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u8 Z354 8),Z4388,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1330,Z5558,Z1330,Z1330⟩,⟨(R Z2236 u108 108),(R Z6806 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7545 u40 40) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u79 Z545 79),Z4912,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u124 Z1455 124),(R Z5984 u24 24),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6986,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3505,(R Z7770 u40 40),Z3505,Z3505⟩⟩,⟨⟨(R u8 Z795 8),(R Z5081 u84 84),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1756,(R Z6313 u80 80),Z1756,Z1756⟩,⟨(R u49 Z2588 49),(R Z7269 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z932 u84 84),Z5114,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u44 Z1826 44),Z6392,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 Z2668 124),(R Z7341 u24 24),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u8 Z160 8),Z4155,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1148,Z5419,Z1148,Z1148⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6688 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2986 124),(R (R Z7465 u40 40) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z471,Z4487,Z471,Z471⟩,⟨Z1360,Z5633,Z1360,Z1360⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6840 u40 40),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3320,(R Z7622 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z577,Z4959,Z577,Z577⟩,⟨(R u29 Z1506 29),(R Z6100 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R (R Z7074 u40 40) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3578⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z988,Z5152,Z988,Z988⟩,⟨Z1863,(R Z6456 u24 24),Z1863,Z1863⟩,⟨(R u56 Z2750 56),(R Z7409 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4274 u84 84),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1186,Z5467,Z1186,Z1186⟩,⟨(R u44 Z2152 44),(R Z6752 u24 24),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3032 124),(R Z7493 u40 40),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z497,Z4594,Z497,Z497⟩,⟨Z1394,Z5697,Z1394,Z1394⟩,⟨(R u109 Z2325 109),(R Z6877 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3392,(R (R Z7663 u24 24) u40 40),Z3392,Z3392⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4986,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u96 Z1647 96),(R Z6204 u40 40),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2522,(R (R Z7190 u24 24) u80 80),Z2522,Z2522⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1057 29),(R Z5321 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1945 u40 40),Z6528,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u39 Z2807 39),(R (R (R Z7426 u24 24) u40 40) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z293,Z4332,Z293,Z293⟩,⟨(R u93 Z1293 93),Z5515,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2194 44),(R Z6787 u80 80),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7516,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z516,Z4675,Z516,Z516⟩,⟨(R (R Z1436 u32 32) u60 60),Z5842,(R (R Z1436 u32 32) u60 60),(R (R Z1436 u32 32) u60 60)⟩,⟨(R u109 Z2360 109),Z6948,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3454,Z7725,Z3454,Z3454⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5036,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1723,Z6276,Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z7223,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4101,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1121 u24 24),(R Z5373 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1969,Z6596,Z1969,Z1969⟩,⟨(R Z2916 u61 61),(R (R Z7445 u40 40) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z4404,(R (R (R u8 Z376 8) u24 24) u40 40),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨Z1341,Z5572,Z1341,Z1341⟩,⟨(R Z2240 u108 108),Z6813,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7559,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z550 79),Z4920,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1471 29),(R Z6000 u40 40),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2435,Z7004,Z2435,Z2435⟩,⟨Z3527,Z7787,Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5088,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1762,(R Z6328 u80 80),Z1762,Z1762⟩,⟨(R u113 Z2602 113),Z7285,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3843,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z5121,Z941,Z941⟩,⟨(R u44 Z1833 44),(R Z6404 u24 24),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2713 113),Z7390,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4164,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1167,Z5433,Z1167,Z1167⟩,⟨(R (R Z2082 u72 72) u120 120),Z6704,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2999,(R Z7477 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z478,Z4496,Z478,Z478⟩,⟨Z1369,Z5646,Z1369,Z1369⟩,⟨(R u45 Z2303 45),Z6850,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3327,(R Z7626 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u44 Z581 44),Z4966,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6136,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2510 113),(R Z7080 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,Z5160,Z997,Z997⟩,⟨(R Z1868 u108 108),(R Z6476 u24 24),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7413 u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z257,(R Z4285 u84 84),Z257,Z257⟩,⟨(R Z1196 u95 95),Z5475,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2171,Z6760,Z2171,Z2171⟩,⟨Z3044,(R Z7501 u24 24),Z3044,Z3044⟩⟩,⟨⟨Z501,Z4600,Z501,Z501⟩,⟨Z1402,Z5769,Z1402,Z1402⟩,⟨(R u45 Z2331 45),Z6896,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3410,(R Z7680 u24 24),Z3410,Z3410⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4995,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z6224,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u49 Z2526 49),(R Z7197 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),(R Z5335 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1949,(R Z6540 u40 40),Z1949,Z1949⟩,⟨(R Z2835 u120 120),(R (R Z7431 u24 24) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z297 u72 72),Z4347,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1311,Z5525,Z1311,Z1311⟩,⟨Z2203,(R (R Z6792 u64 64) u80 80),Z2203,Z2203⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7523 u40 40),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z536,Z4707,Z536,Z536⟩,⟨(R u96 Z1440 96),Z5956,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2383 45),Z6965,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3488,(R Z7731 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),Z5046,(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95)⟩,⟨Z1735,(R Z6292 u64 64),Z1735,Z1735⟩,⟨(R u113 Z2558 113),(R (R Z7237 u24 24) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4119,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1127,(R Z5381 u84 84),Z1127,Z1127⟩,⟨Z1974,(R Z6616 u40 40),Z1974,Z1974⟩,⟨(R u113 Z2933 113),(R Z7450 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z406,Z4436,Z406,Z406⟩,⟨Z1347,Z5591,Z1347,Z1347⟩,⟨(R u44 Z2246 44),(R (R Z6821 u24 24) u40 40),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3245,(R Z7573 u24 24),Z3245,Z3245⟩⟩,⟨⟨(R u79 Z557 79),(R Z4940 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1477 29),Z6020,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2482 u108 108),Z7022,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3533,(R Z7809 u40 40),Z3533,Z3533⟩⟩,⟨⟨Z883,Z5093,Z883,Z883⟩,⟨(R u39 Z1783 39),(R Z6344 u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2612 113),(R Z7294 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3855,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,Z5129,Z960,Z960⟩,⟨Z1847,(R Z6420 u40 40),Z1847,Z1847⟩,⟨Z2731,(R Z7400 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4171,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1172 u24 24),Z5438,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2115 109),Z6725,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3022 u60 60),(R (R Z7482 u64 64) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z485,Z4563,Z485,Z485⟩,⟨Z1381,Z5667,Z1381,Z1381⟩,⟨(R u109 Z2314 109),(R Z6859 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3335,(R Z7637 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R u44 Z585 44),Z4972,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1531 93),(R Z6168 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),(R (R Z7110 u24 24) u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,Z5177,Z1004,Z1004⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6492 u24 24) u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2785 u126 126),(R Z7418 u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4293 u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u96 Z1229 96),Z5489,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2183 u108 108),Z6770,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3082 124),(R Z7506 u24 24),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z505,Z4619,Z505,Z505⟩,⟨(R Z1409 u95 95),Z5782,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6912,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3418,(R Z7696 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z692,Z5014,Z692,Z692⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6240,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z7201 u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4086,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R Z5345 u84 84),Z1095,Z1095⟩,⟨Z1956,Z6560,Z1956,Z1956⟩,⟨(R Z2839 u103 103),(R (R Z7436 u40 40) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u39 Z316 39),Z4351,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1323,Z5550,Z1323,Z1323⟩,⟨Z2230,(R Z6798 u40 40),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7541 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z541,Z4907,Z541,Z541⟩,⟨(R u124 (R u96 Z1446 96) 124),(R Z5969 u80 80),(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨(R u45 Z2394 45),(R Z6977 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3496,(R (R Z7747 u40 40) u64 64),Z3496,Z3496⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u95 95),(R Z5075 u84 84),(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,⟨Z1750,(R Z6305 u80 80),Z1750,Z1750⟩,⟨(R u49 Z2577 49),Z7243,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4130,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1135,(R Z5389 u84 84),Z1135,Z1135⟩,⟨(R u39 Z1996 39),Z6656,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2946,(R Z7455 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),Z4448,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1351,Z5611,Z1351,Z1351⟩,⟨(R u44 Z2253 44),(R (R Z6828 u24 24) u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3263 u95 95),Z7583,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z568,(R Z4946 u84 84),Z568,Z568⟩,⟨(R u93 Z1486 93),Z6052,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7033 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3540,(R (R Z7816 u40 40) u64 64),Z3540,Z3540⟩⟩,⟨⟨Z906,Z5101,Z906,Z906⟩,⟨(R Z1813 u103 103),(R Z6356 u24 24),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z7299 u40 40) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3800,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z928,Z5108,Z928,Z928⟩,⟨(R u44 Z1820 44),Z6380,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2647 56),(R Z7332 u24 24),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u8 Z148 8),Z4144,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1143,(R Z5407 u84 84),Z1143,Z1143⟩,⟨(R (R u39 Z2002 39) u40 40),Z6676,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R Z2970 u60 60),(R (R Z7462 u40 40) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z455 u77 77),Z4474,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1357,Z5620,Z1357,Z1357⟩,⟨(R (R u44 Z2265 44) u60 60),Z6835,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3317,(R Z7607 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u44 Z574 44),Z4954,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),Z6080,(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,⟨(R u49 Z2494 49),(R (R Z7070 u24 24) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3574,Z7846,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z984 u84 84),Z5148,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1856,Z6444,Z1856,Z1856⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7406 u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4254 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1180,Z5449,Z1180,Z1180⟩,⟨Z2136,Z6744,Z2136,Z2136⟩,⟨(R u124 Z3029 124),(R (R Z7488 u64 64) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z492,Z4572,Z492,Z492⟩,⟨Z1386,Z5688,Z1386,Z1386⟩,⟨(R u109 Z2320 109),(R Z6873 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3355,(R Z7658 u24 24),Z3355,Z3355⟩⟩,⟨⟨Z605,Z4981,Z605,Z605⟩,⟨(R u29 Z1568 29),Z6192,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z7165,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4051,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,(R Z5317 u84 84),Z1042,Z1042⟩,⟨(R Z1920 u103 103),Z6516,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2796 56),(R (R Z7423 u24 24) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z290,(R Z4312 u84 84),Z290,Z290⟩,⟨(R u93 Z1286 93),Z5509,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2188 u108 108),(R Z6782 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3091 124),(R (R Z7511 u24 24) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z510,Z4656,Z510,Z510⟩,⟨Z1416,Z5806,Z1416,Z1416⟩,⟨(R u109 Z2356 109),(R Z6944 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3433,(R (R Z7711 u40 40) u64 64),Z3433,Z3433⟩⟩,⟨⟨Z715,Z5023,Z715,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6260,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z7212,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4096,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1117 u24 24),(R Z5357 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1965,Z6584,Z1965,Z1965⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z7442 u80 80),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u8 Z355 8),Z4396,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1333,Z5566,Z1333,Z1333⟩,⟨(R Z2237 u108 108),Z6807,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7552,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z546,Z4914,Z546,Z546⟩,⟨(R u124 (R u96 Z1458 96) 124),Z5988,(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R u109 Z2420 109),Z6987,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3506,(R Z7771 u40 40),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5082 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1759,(R Z6316 u80 80),Z1759,Z1759⟩,⟨(R u49 Z2589 49),(R (R Z7271 u40 40) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z933 u84 84),Z5117,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u44 Z1827 44),Z6396,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7342 u24 24) u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z165,Z4156,Z165,Z165⟩,⟨Z1160,Z5425,Z1160,Z1160⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6692,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2987 124),(R (R Z7466 u40 40) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z472,Z4488,Z472,Z472⟩,⟨Z1362,Z5637,Z1362,Z1362⟩,⟨(R u45 Z2297 45),Z6842,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3323,Z7623,Z3323,Z3323⟩⟩,⟨⟨(R u44 Z578 44),Z4960,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6108,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2507 113),(R Z7076 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z991,Z5156,Z991,Z991⟩,⟨(R Z1865 u108 108),(R Z6460 u24 24),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 Z2754 62),(R (R Z7410 u64 64) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z247,(R Z4275 u84 84),Z247,Z247⟩,⟨Z1190,Z5468,Z1190,Z1190⟩,⟨Z2156,Z6753,Z2156,Z2156⟩,⟨(R u124 Z3033 124),Z7495,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z498,Z4595,Z498,Z498⟩,⟨Z1395,Z5701,Z1395,Z1395⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6879,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3393,(R Z7673 u24 24),Z3393,Z3393⟩⟩,⟨⟨(R Z615 u108 108),Z4990,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u96 Z1650 96),Z6212,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u49 Z2523 49),(R Z7191 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4063,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1065,(R Z5322 u84 84),Z1065,Z1065⟩,⟨(R Z1946 u40 40),(R Z6532 u64 64),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2828,(R (R Z7428 u24 24) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R Z294 u72 72),Z4336,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1304,Z5516,Z1304,Z1304⟩,⟨(R u44 Z2197 44),(R Z6788 u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3100 124),Z7517,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z522,Z4676,Z522,Z522⟩,⟨(R Z1437 u60 60),Z5846,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2362 109),(R Z6951 u40 40),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3455,(R Z7726 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5037,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1729,Z6280,Z1729,Z1729⟩,⟨(R u113 Z2555 113),Z7224,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4102,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1122,(R Z5375 u84 84),Z1122,Z1122⟩,⟨Z1971,(R Z6600 u64 64),Z1971,Z1971⟩,⟨(R u113 Z2921 113),(R Z7447 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z4430,(R (R (R u8 Z377 8) u24 24) u40 40),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨Z1342,Z5576,Z1342,Z1342⟩,⟨Z2241,Z6814,Z2241,Z2241⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7560 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4937 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1473 29),Z6008,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z7011 u40 40),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3528,Z7789,Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5089,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1763,(R Z6332 u80 80),Z1763,Z1763⟩,⟨(R u113 Z2603 113),(R Z7286 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3848,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,Z5122,Z954,Z954⟩,⟨Z1834,Z6408,Z1834,Z1834⟩,⟨(R u113 Z2714 113),(R Z7391 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4167,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1169 u24 24),Z5434,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2084 45),(R Z6708 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3012,(R (R Z7478 u64 64) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z480,Z4512,Z480,Z480⟩,⟨Z1370,Z5663,Z1370,Z1370⟩,⟨(R u45 Z2305 45),(R Z6855 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3328,Z7628,Z3328,Z3328⟩⟩,⟨⟨Z582,Z4967,Z582,Z582⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z6140 u40 40),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2511 113),(R Z7083 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z998,Z5164,Z998,Z998⟩,⟨(R Z1869 u108 108),(R Z6480 u24 24),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7414 u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z258 8),(R Z4287 u84 84),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1198 u95 95),Z5476,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2179,Z6761,Z2179,Z2179⟩,⟨Z3051,(R Z7502 u24 24),Z3051,Z3051⟩⟩,⟨⟨Z502,Z4602,Z502,Z502⟩,⟨Z1406,Z5773,Z1406,Z1406⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6897,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3412,(R (R Z7681 u24 24) u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4996,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),Z6228,(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,⟨(R u49 Z2527 49),(R Z7198 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3671⟩⟩,⟨⟨⟨Z88,Z4070,Z88,Z88⟩,⟨(R u93 Z1082 93),(R Z5340 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1950 u40 40),Z6548,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7432 u24 24) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z299 u72 72),Z4348,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1318,Z5526,Z1318,Z1318⟩,⟨Z2209,Z6793,Z2209,Z2209⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7530 u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R Z537 u15 15),Z4708,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1442,Z5960,Z1442,Z1442⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6966,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3489,Z7735,Z3489,Z3489⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z5050,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1736,(R Z6296 u80 80),Z1736,Z1736⟩,⟨Z2574,Z7238,Z2574,Z2574⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1132,(R Z5383 u84 84),Z1132,Z1132⟩,⟨Z1975,(R Z6620 u40 40),Z1975,Z1975⟩,⟨(R u113 Z2934 113),(R Z7451 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4442,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,Z5592,Z1348,Z1348⟩,⟨(R u44 Z2247 44),(R Z6823 u24 24),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3254,(R (R Z7577 u24 24) u64 64),Z3254,Z3254⟩⟩,⟨⟨Z562,(R Z4942 u84 84),Z562,Z562⟩,⟨(R u29 Z1478 29),Z6024,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7028,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3536,(R Z7810 u40 40),Z3536,Z3536⟩⟩,⟨⟨Z894,Z5095,Z894,Z894⟩,⟨Z1789,(R (R Z6345 u64 64) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R (R Z7295 u24 24) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3856,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z5131,Z962,Z962⟩,⟨Z1848,Z6428,Z1848,Z1848⟩,⟨Z2734,(R Z7401 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4172,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R Z1173 u24 24),Z5442,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2116 109),Z6726,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3023 u60 60),(R Z7483 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z486,Z4564,Z486,Z486⟩,⟨Z1382,Z5673,Z1382,Z1382⟩,⟨(R u109 Z2315 109),(R Z6860 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3337,(R Z7640 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z586,Z4973,Z586,Z586⟩,⟨(R u93 Z1532 93),Z6172,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2515 113),(R Z7120 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,Z5178,Z1005,Z1005⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6496,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7419 u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z267,(R Z4294 u84 84),Z267,Z267⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5493,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R Z2184 u108 108),(R Z6778 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3083 124),(R Z7507 u24 24),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z506,Z4620,Z506,Z506⟩,⟨(R Z1411 u95 95),Z5796,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u45 Z2336 45),(R (R Z6934 u24 24) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3420,(R Z7704 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z694,Z5015,Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6244,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R Z7203 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4087,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1101,(R Z5346 u84 84),Z1101,Z1101⟩,⟨Z1961,Z6564,Z1961,Z1961⟩,⟨(R u56 Z2841 56),(R Z7438 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u79 Z340 79),Z4352,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1327,Z5552,Z1327,Z1327⟩,⟨Z2232,Z6800,Z2232,Z2232⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7542 u40 40),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z542,Z4908,Z542,Z542⟩,⟨(R u124 Z1449 124),(R Z5972 u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6981 u24 24) u64 64),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3498,Z7761,Z3498,Z3498⟩⟩,⟨⟨(R u8 Z788 8),(R Z5076 u84 84),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1751,(R Z6308 u80 80),Z1751,Z1751⟩,⟨(R u49 Z2578 49),Z7244,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4132,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,(R Z5397 u84 84),Z1137,Z1137⟩,⟨(R (R u39 Z1998 39) u40 40),Z6660,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u62 Z2952 62),(R Z7456 u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4450,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z5612,Z1353,Z1353⟩,⟨(R u44 Z2255 44),Z6830,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z3296 124),Z7584,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4947 u84 84),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1488 93),(R Z6056 u24 24),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7038 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3563,(R (R Z7817 u40 40) u64 64),Z3563,Z3563⟩⟩,⟨⟨Z907,Z5102,Z907,Z907⟩,⟨(R Z1814 u103 103),Z6360,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),(R Z7303 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37204 ok37204)
