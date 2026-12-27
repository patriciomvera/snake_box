import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s33939 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 9076680879959936892964) (lf 57349)) (node (lf 10847144912193109418018) (lf 116557896908816) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115943860034904130) (lf 9298077842039919706156) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 138003205685336) (lf 1925349) (lf 1925349))) (node (node (lf 13356032135) (lf 3449251) (lf 1044953868054364248) (lf 13356032135)) (node (lf 61026184060967) (lf 10603839518) (lf 61026184060967) (lf 61026184060967)) (node (lf 972888033719779464) (lf 7822338331533634011208) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449960523) (lf 6051171644292049518604) (lf 7449960523) (lf 7449960523))) (node (node (lf 81604190059559036492267526) (lf 14227767363) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 6936804533563976614036) (lf 116561655005256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400518164) (lf 137998239137806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805928259798) (lf 9076770939857856561166) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615985488019) (lf 900819985864613942) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466523) (lf 9298167906335885885470) (lf 1466523) (lf 1466523)) (node (lf 761939) (lf 1130511269615927332) (lf 761939) (lf 761939)) (node (lf 3195149) (lf 13288128560) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3293523) (lf 882796793678037030) (lf 1204363)) (node (lf 92919941079177) (lf 819747500822282256) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 918829986730311726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 76974940848136) (lf 7852597349) (lf 7852597349))) (node (node (lf 756683911430455428) (lf 3539327) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131404458745999) (lf 16912810108) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793800333) (lf 9298122900026426048596) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 9002749775282748817420) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 900827138461597726) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 123159664394326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775721031) (lf 891797948303196180) (lf 52232775721031) (lf 52232775721031)) (node (lf 1693418338862825560) (lf 828743702544842772) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 4093812749) (lf 1135012667535679552) (lf 4093812749) (lf 4093812749)) (node (lf 1024061) (lf 819754099502661684) (lf 1024061) (lf 1024061)) (node (lf 9224371956932425629850) (lf 91269867864102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440925) (lf 108864805060676) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 140753058463792) (lf 4630814725)) (node (lf 3154485291) (lf 783705505234534416) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 900818886755680308) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 17180983304) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 963877532305375248) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 112161863598126) (lf 3557187603) (lf 3557187603)) (node (lf 5302231113) (lf 1130512367248523272) (lf 5302231113) (lf 5302231113)) (node (lf 16577880275) (lf 6051207674188580175886) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731932296) (lf 116561320149076) (lf 9731932296) (lf 9731932296)) (node (lf 9076653869361651925142) (lf 9297933719155262193694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 137998776500246) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986864191) (lf 7305649325995941199894) (lf 7986864191) (lf 7986864191))) (node (node (lf 999903581552459918) (lf 1008918479804039244) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516143) (lf 963882481718313036) (lf 516143) (lf 516143)) (node (lf 16980353237) (lf 138004682096688) (lf 16980353237) (lf 16980353237)) (node (lf 3260711) (lf 14496399448) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 972885278900027460) (lf 4764803079)) (node (lf 59926403915789) (lf 7527172381168909221904) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047159881) (lf 1008906378532208694) (lf 7047159881) (lf 7047159881)) (node (lf 16040911047) (lf 8560181037701221892104) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 12214362166) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 109963377180726) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 85221546786828) (lf 5839167571) (lf 5839167571)) (node (lf 134705544077493) (lf 7231862345302922264590) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3556941829) (lf 819750800632234030) (lf 3556941829) (lf 3556941829)) (node (lf 105565532881064) (lf 7896071241543333707806) (lf 105565532881064) (lf 105565532881064)) (node (lf 5973401685) (lf 16846094424) (lf 5973401685) (lf 5973401685)) (node (lf 3260675) (lf 127554355527716) (lf 3260675) (lf 3260675))) (node (node (lf 10773348927598900822020) (lf 1135023665269669972) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197728441) (lf 9297969755648862617644) (lf 141300197728441) (lf 141300197728441)) (node (lf 1843297) (lf 107762542280772) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 17181868148) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3211591) (lf 9002902910864219226148) (lf 155655)) (node (lf 100617059377319) (lf 756691608480759824) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747322053) (lf 1135001672419491884) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 127553751580776) (lf 1925351) (lf 1925351))) (node (node (lf 9740205138888510980100) (lf 3391869) (lf 9076897081329353392216) (lf 9740205138888510980100)) (node (lf 61026049810447) (lf 138549069316126) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663051) (lf 963880277192065096) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 91268860657676) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96216999387275) (lf 15033720928) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857884217955877012) (lf 13690847308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 1130531059349127182) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805122822326) (lf 1153049057485979662) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118208171532423) (lf 963877534855512118) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056347) (lf 864785697729937452) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 1130531060825522212) (lf 1810643) (lf 1810643)) (node (lf 3244303) (lf 15972810800) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3424597) (lf 9076770953051996094502) (lf 1597587)) (node (lf 128104447402121) (lf 954855489643642896) (lf 128104447402121) (lf 128104447402121)) (node (lf 98530627489893313900199942) (lf 1135002771931119662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693637) (lf 6789041405042750504968) (lf 7315693637) (lf 7315693637))) (node (node (lf 900812294115631238) (lf 13087408144) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1071961176664260750) (lf 105564659515436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120960038027404) (lf 1130480481410842632) (lf 120960038027404) (lf 120960038027404)) (node (lf 131407344877742) (lf 1098955282677366796) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1140973577) (lf 963857187447791646) (lf 1140973577) (lf 1140973577)) (node (lf 101717107957927) (lf 864783498035593246) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 1130534358286712852) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072827) (lf 1044916484659019796) (lf 2072827) (lf 2072827))) (node (node (lf 156136825651212) (lf 109962102161480) (lf 156136825651212) (lf 156136825651212)) (node (lf 12685058221) (lf 900819992307105846) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 1130538757541249062) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 130855037943876) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 7305793459875714990136) (lf 13221568645)) (node (lf 11745452171) (lf 810727102998806544) (lf 11745452171) (lf 11745452171)) (node (lf 5973286983) (lf 7896125296833490157620) (lf 5973286983) (lf 5973286983)) (node (lf 7047274535) (lf 747672312182259720) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167521805) (lf 10603749406) (lf 5167521805) (lf 5167521805)) (node (lf 12282405043) (lf 123156980039726) (lf 12282405043) (lf 12282405043)) (node (lf 5302198289) (lf 1130531058946473992) (lf 5302198289) (lf 5302198289)) (node (lf 8389566579) (lf 90169483231246) (lf 8389566579) (lf 8389566579))) (node (node (lf 5570207763) (lf 138551552704636) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 7822203200455068467230) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 11007123492) (lf 118211661586583) (lf 118211661586583)) (node (lf 210014103650366) (lf 7969822184643240591382) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 319523) (lf 116559171977294) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 1008922876038611028) (lf 12953575583) (lf 12953575583)) (node (lf 6510338127) (lf 1130512370469748792) (lf 6510338127) (lf 6510338127)) (node (lf 3457325) (lf 17181638744) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617434119) (lf 3309933) (lf 1153049061109858372) (lf 2617434119)) (node (lf 103915460010125) (lf 954842291477528592) (lf 103915460010125) (lf 103915460010125)) (node (lf 99135754527523827993837576) (lf 9298167919530025418806) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15503777959) (lf 972852293551194120) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401546) (lf 13087801408) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93091568025198314593337364) (lf 117659958689846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 1130511268005314572) (lf 14295916691) (lf 14295916691)) (node (lf 1103514964915290292) (lf 9002749776382260445198) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283283) (lf 954858784151855150) (lf 117110136283283) (lf 117110136283283)) (node (lf 417835) (lf 7896107270340352737310) (lf 417835) (lf 417835)) (node (lf 6510288981) (lf 2056300) (lf 6510288981) (lf 6510288981)) (node (lf 3416479) (lf 135250937036836) (lf 3416479) (lf 3416479))) (node (node (lf 125905692598437) (lf 1135024762163740739) (lf 125905692598437) (lf 125905692598437)) (node (lf 140750441922744) (lf 8264961094718503436332) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942040) (lf 1130538759554515012) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473723) (lf 882795691481890852) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 9003056033251550101540) (lf 1138821)) (node (lf 100617059360903) (lf 6715326490739862650896) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111478853765) (lf 819750794927980590) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 1130538761970434152) (lf 1990891) (lf 1990891))) (node (node (lf 1188989885118226436) (lf 3506557) (lf 1153055660595642472) (lf 1188989885118226436)) (node (lf 91277957943850287122169894) (lf 12215189558) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772246155) (lf 963882476215320652) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 127552744914956) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938911371) (lf 16912769148) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772796951) (lf 138552156323916) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510330671253) (lf 10403086356) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913337) (lf 118757188632596) (lf 7986913337) (lf 7986913337))) (node (node (lf 963857191810515078) (lf 918839882200670272) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575917) (lf 963864889532268588) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 1130537657895387172) (lf 1827027) (lf 1827027)) (node (lf 3195157) (lf 107764488110136) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 140749836845104) (lf 1409359877)) (node (lf 128105521160329) (lf 6641602564839673528336) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023060679) (lf 819754093462863924) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 9127198728) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033287691) (lf 783715955024183312) (lf 5033287691) (lf 5033287691)) (node (lf 26941189365777) (lf 116559775957036) (lf 26941189365777) (lf 26941189365777)) (node (lf 5302214671) (lf 10402988040) (lf 5302214671) (lf 5302214671)) (node (lf 2097390) (lf 891789699281633292) (lf 2097390) (lf 2097390))) (node (node (lf 3288473613) (lf 95668787241006) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 1008898686111711262) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 1130493676490096662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711436585662906428) (lf 108861718052886) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1288081174635470870) (lf 963880277192015939) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362592311) (lf 1008911880922333248) (lf 4362592311) (lf 4362592311)) (node (lf 761941) (lf 138001863180336) (lf 761941) (lf 761941)) (node (lf 3195173) (lf 118760544075846) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 9076689898154307928120) (lf 11074183301)) (node (lf 26941055131661) (lf 7379517363785671557136) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166964745) (lf 7379562420672666271798) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 8560117987306438590472) (lf 7986798663) (lf 7986798663))) (node (node (lf 5167751181) (lf 1597608) (lf 5167751181) (lf 5167751181)) (node (lf 16308953267) (lf 109963242962996) (lf 16308953267) (lf 16308953267)) (node (lf 6510190609) (lf 1130537656016338952) (lf 6510190609) (lf 6510190609)) (node (lf 7852433461) (lf 108861181181966) (lf 7852433461) (lf 7852433461))) (node (node (lf 10134659219) (lf 900814494413422636) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 7822230222052832739358) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571270) (lf 1269808) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224555201) (lf 1044917584170647574) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1368227) (lf 117653516173379) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 7379481350381815316524) (lf 1581121) (lf 1581121)) (node (lf 778327) (lf 1130534360702631992) (lf 778327) (lf 778327)) (node (lf 3178801) (lf 17181769832) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134560903) (lf 3244399) (lf 9076770970644182138950) (lf 10134560903)) (node (lf 103365704237196) (lf 11275583518) (lf 103365704237196) (lf 103365704237196)) (node (lf 128107668906183) (lf 954868679756595264) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257865) (lf 1153049057083326472) (lf 15638257865) (lf 15638257865))) (node (node (lf 25840603766799) (lf 13690830883) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573477) (lf 112163071557696) (lf 134702322573477) (lf 134702322573477)) (node (lf 8929188018558074372242) (lf 85221547278348) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 974963) (lf 972855590743572494) (lf 974963) (lf 974963))) (node (node (lf 116560313360530) (lf 864790095440904244) (lf 116560313360530) (lf 116560313360530)) (node (lf 1548459) (lf 8265060166213724373022) (lf 1548459) (lf 1548459)) (node (lf 119311441764553) (lf 16846340214) (lf 119311441764553) (lf 119311441764553)) (node (lf 3547567) (lf 118758396592166) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499013) (lf 94567664025616) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 9298023798844391161900) (lf 614467) (lf 614467)) (node (lf 140752589668568) (lf 138001997725766) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375425) (lf 7231952429390097743908) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 140748628820006) (lf 1138823)) (node (lf 8486285992611741450374) (lf 7822131135164449013776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172896167502018) (lf 8265006131814288850990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 1130537662861443182) (lf 1990819) (lf 1990819))) (node (node (lf 92918464454789) (lf 3408255) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971431) (lf 1376334) (lf 131403384971431) (lf 131403384971431)) (node (lf 5167947789) (lf 963886874261880910) (lf 5167947789) (lf 5167947789)) (node (lf 13429788191944442740780) (lf 17181016076) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 783705509597364358) (lf 810737553727979550) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424767508503) (lf 16912449614) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406036) (lf 137998641790996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852597337) (lf 17181081620) (lf 7852597337) (lf 7852597337))) (node (node (lf 7896026205551422750854) (lf 963875879145463872) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499765) (lf 900815594260594734) (lf 499765) (lf 499765)) (node (lf 1728715) (lf 1130511269750145062) (lf 1728715) (lf 1728715)) (node (lf 3211543) (lf 12348915768) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 140750776483888) (lf 2483134469)) (node (lf 8560118005452542083208) (lf 9297933711458680799248) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035937878814244998) (lf 7896071253637961613364) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 118756383326216) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 918841536031588368) (lf 13624254603) (lf 13624254603)) (node (lf 1369129474381430800) (lf 98967723868206) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449731087) (lf 137997836484616) (lf 7449731087) (lf 7449731087)) (node (lf 7986896979) (lf 9003056020057410568204) (lf 7986896979) (lf 7986896979))) (node (node (lf 79724123619464) (lf 109964250382408) (lf 79724123619464) (lf 79724123619464)) (node (lf 100617327796375) (lf 7527046288075924013086) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 1130511268676403222) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606975676) (lf 17181098006) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 122606218043535) (lf 112163272900684) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309039) (lf 963880282695057480) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 127553751547952) (lf 15101305045) (lf 15101305045)) (node (lf 3326245) (lf 134153707094086) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3178857) (lf 7969885260326791331908) (lf 1105927)) (node (lf 26941055082509) (lf 7527136352371890192400) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899512329) (lf 7896107283534492270646) (lf 4899512329) (lf 4899512329)) (node (lf 16577798375) (lf 882780301003620360) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 12080021539) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638579221) (lf 117659824472116) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513262256589733904) (lf 10403020812) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 134706483601589) (lf 135249460641806) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7748434236364146507923) (lf 954857684640227372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288703145) (lf 819741998834958366) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061472918) (lf 13154607172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3187075) (lf 101166076067876) (lf 3187075) (lf 3187075))) (node (node (lf 29140078338053) (lf 138546787237955) (lf 29140078338053) (lf 29140078338053)) (node (lf 1441187619047702576) (lf 7379508371979579588652) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 778271) (lf 140754334187576) (lf 778271) (lf 778271)) (node (lf 3391797) (lf 134156391448686) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 140750776795206) (lf 11208351879)) (node (lf 26941189349415) (lf 100066161770526) (lf 26941189349415) (lf 26941189349415)) (node (lf 119310502109321) (lf 8265096213702441074752) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241449) (lf 1153052355618258952) (lf 15638241449) (lf 15638241449))) (node (node (lf 43432789794827) (lf 639043) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702591025317) (lf 123158187999296) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610133) (lf 10403037198) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 7969885230639977381902) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 954862087988478004) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 1134993975838097438) (lf 1564843) (lf 1564843)) (node (lf 119311374647496) (lf 90170355744804) (lf 119311374647496) (lf 119311374647496)) (node (lf 3260681) (lf 135251071254566) (lf 3260681) (lf 3260681))) (node (node (lf 8412526037914533249156) (lf 105562780467216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 9298059827641410191404) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 1130538759688732742) (lf 876647) (lf 876647)) (node (lf 3522881) (lf 7305793448880598712356) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 7969885242734605287460) (lf 90117)) (node (lf 10847144907794593103878) (lf 117657408552976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 954857684640317484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 1130534362850115672) (lf 1990885) (lf 1990885))) (node (node (lf 7305658333200028598407) (lf 3187075) (lf 9076843038133824847960) (lf 7305658333200028598407)) (node (lf 61026184060943) (lf 116558836432926) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044945627757707400) (lf 8265060189303468556360) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 81373255860236) (lf 16040943819) (lf 16040943819))) (node (node (lf 81605370723237347941498886) (lf 14362001475) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002857885867424759972) (lf 117661166649416) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530437) (lf 1130504671069667342) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805928259766) (lf 1153040261392826382) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118208171532435) (lf 900827140072210486) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056371) (lf 783720904437121068) (lf 2056371) (lf 2056371)) (node (lf 778323) (lf 891802896575283236) (lf 778323) (lf 778323)) (node (lf 3244301) (lf 14496235568) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3342675) (lf 1153029267886997542) (lf 1335435)) (node (lf 128104447402149) (lf 864783497096069136) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 954858784151945262) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 630578721870413832) (lf 7047258181) (lf 7047258181))) (node (node (lf 900799099506311300) (lf 98966985793588) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 855780147877691534) (lf 95669054717996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120960038027460) (lf 9298167936022699835476) (lf 120960038027460) (lf 120960038027460)) (node (lf 13503516619794991923246) (lf 747674507178983436) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 26939175854093) (lf 918821190502998046) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 138552827412566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 1130512368053829652) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862694456) (lf 882786898073387028) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 6241296397) (lf 918844286085726280) (lf 6241296397) (lf 6241296397)) (node (lf 12953559221) (lf 864790095776448564) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 137999850242086) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 118760409858116) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 140753461166128) (lf 9463472261)) (node (lf 11745468587) (lf 9297942718657935556624) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 7822320306140008218676) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449944167) (lf 738665112927502344) (lf 7449944167) (lf 7449944167))) (node (node (lf 3020005387) (lf 1134996725959720976) (lf 3020005387) (lf 3020005387)) (node (lf 7717953587) (lf 11677581358) (lf 7717953587) (lf 7717953587)) (node (lf 6510207053) (lf 972862740790706184) (lf 6510207053) (lf 6510207053)) (node (lf 16577880243) (lf 7305586271203111387150) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 117659019796566) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 6715398556030482104350) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 1130534358420930582) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640652382) (lf 8781388851895389683734) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 8191210140077751713934) (lf 1135019264605519939) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516127) (lf 1135019267558703180) (lf 516127) (lf 516127)) (node (lf 16980353229) (lf 138005084799024) (lf 16980353229) (lf 16980353229)) (node (lf 3309863) (lf 130856380121176) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543626759) (lf 3178861) (lf 8781623064364780814404) (lf 1543626759)) (node (lf 90671650296583557193433100) (lf 900799095546380304) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973286921) (lf 8265096208204882935862) (lf 5973286921) (lf 5973286921)) (node (lf 16040911015) (lf 891787500258377736) (lf 16040911015) (lf 16040911015))) (node (node (lf 774698310208405636) (lf 12885426211) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864341) (lf 112162400469046) (lf 64325255864341) (lf 64325255864341)) (node (lf 102158438002440724053245970) (lf 137998104920076) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135041812513980628) (lf 7305649321597894688782) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5704425477) (lf 864786796906020910) (lf 5704425477) (lf 5704425477)) (node (lf 516157) (lf 8265006123018195828766) (lf 516157) (lf 516157)) (node (lf 53332287348809) (lf 15570526312) (lf 53332287348809) (lf 53332287348809)) (node (lf 3318163) (lf 11006738468) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414894044026257412) (lf 1135023662652096579) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115624304824) (lf 7379517379178834346028) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401457348696) (lf 138001863508036) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506487) (lf 17181884534) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 9076689887159191650340) (lf 155659)) (node (lf 96218610196615) (lf 6346391609265000529936) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907840344261) (lf 8265105209906579554348) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 138004279427176) (lf 1990887) (lf 1990887))) (node (node (lf 9740205138888510980100) (lf 3416479) (lf 1153056759033544792) (lf 9740205138888510980100)) (node (lf 34637770711055) (lf 11544100908) (lf 34637770711055) (lf 34637770711055)) (node (lf 99740291179273090748661770) (lf 1135017065582280776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930564993069) (lf 9395634188) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 87420906365063) (lf 15033172035) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424645268) (lf 116561923440716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 85221681496078) (lf 119311307415701) (lf 119311307415701)) (node (lf 1112522164304265398) (lf 90169885884436) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782210711) (lf 1008906383028650038) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150015983770) (lf 900814494748966956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 90170356236324) (lf 1810635) (lf 1810635)) (node (lf 3326223) (lf 16375513136) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 1044926380263669798) (lf 7158066364012550996100)) (node (lf 101716168319113) (lf 1008898685172187152) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217785703672605851654) (lf 8265096203806836424750) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 7969633025762309292040) (lf 7315693605) (lf 7315693605))) (node (node (lf 900812294115631236) (lf 92369916657680) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1071961176664227982) (lf 109962706092076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990904631520952460) (lf 1130481580922486792) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17248936169) (lf 1107962482066325516) (lf 17248936169) (lf 17248936169))) (node (node (lf 3288473615) (lf 1008913529518686238) (lf 3288473615) (lf 3288473615)) (node (lf 101717107957911) (lf 900812295054622750) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426781003799) (lf 1130537656821645332) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056435) (lf 1153049057888632852) (lf 2056435) (lf 2056435))) (node (node (lf 1279072875734794252) (lf 109964249645128) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 16980091061) (lf 100066833055798) (lf 16980091061) (lf 16980091061)) (node (lf 794717) (lf 101165472088112) (lf 794717) (lf 794717)) (node (lf 3408159) (lf 134153572876356) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 8560172056890246201400) (lf 10000375941)) (node (lf 15772016811) (lf 7822230214356251344912) (lf 15772016811) (lf 15772016811)) (node (lf 7047028807) (lf 954862082686828596) (lf 7047028807) (lf 7047028807)) (node (lf 7986864231) (lf 1153012773199069192) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217707533) (lf 13087522846) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148170899) (lf 138550143057966) (lf 12148170899) (lf 12148170899)) (node (lf 6510206993) (lf 85221278842888) (lf 6510206993) (lf 6510206993)) (node (lf 68727329415253) (lf 9529851918) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3422740499) (lf 783720904101576748) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558581) (lf 8264925058224903012382) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 16845668388) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720439936224313406) (lf 9076626829067826954262) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 352291) (lf 116553870327875) (lf 352291) (lf 352291)) (node (lf 12819292335) (lf 1008923975550238806) (lf 12819292335) (lf 12819292335)) (node (lf 794719) (lf 1130522266074546232) (lf 794719) (lf 794719)) (node (lf 3359023) (lf 15570141288) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764917767) (lf 3342701) (lf 1153056757691367492) (lf 4764917767)) (node (lf 846771849111306380) (lf 963849490866487312) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502125765) (lf 900825483825446976) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266164902) (lf 8781623031379431981064) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891447050372) (lf 13422362659) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740197) (lf 123157516910646) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 891797947766325260) (lf 16309215443) (lf 16309215443)) (node (lf 9298262528114529304756) (lf 9076536752677232869390) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136283269) (lf 1008901984982138926) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371881738282) (lf 9298059819944828796958) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 5973385289) (lf 16846274670) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 17181212708) (lf 3449251) (lf 3449251))) (node (node (lf 99517145063557) (lf 1135030262339436640) (lf 99517145063557) (lf 99517145063557)) (node (lf 140750441906360) (lf 7379562415175108132908) (lf 140750441906360) (lf 140750441906360)) (node (lf 123709958095064) (lf 1130522267014070342) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506491) (lf 891802890870849572) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 1153049058962374692) (lf 1204357)) (node (lf 127005875364007) (lf 7084261372214724771856) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571875973) (lf 7896026214343152943150) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 140753058881640) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454791) (lf 3539325) (lf 1153056760107286632) (lf 92918464454791)) (node (lf 91277957943850287122169870) (lf 12886278208) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053954476615417994) (lf 1135019264605536332) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13429788191944845590604) (lf 9396125708) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 96217938911367) (lf 16912449603) (lf 96217938911367) (lf 96217938911367)) (node (lf 34638441930791) (lf 14227767374) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704470204565) (lf 16845537300) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986815065) (lf 130851816718356) (lf 7986815065) (lf 7986815065))) (node (node (lf 963870386419851410) (lf 105564055650368) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 532541) (lf 1008900885806055468) (lf 532541) (lf 532541)) (node (lf 1827019) (lf 1130538757407031332) (lf 1827019) (lf 1827019)) (node (lf 3277077) (lf 108863999754296) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3473751) (lf 972885277557686320) (lf 2483101701)) (node (lf 828755251310133384) (lf 7379472327789397770256) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127008023044231) (lf 7379562419573154644020) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443580645) (lf 101164197019656) (lf 16443580645) (lf 16443580645))) (node (node (lf 9814001136676590682123) (lf 810737552788455440) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 35737416622097) (lf 117659287601196) (lf 35737416622097) (lf 35737416622097)) (node (lf 7449731143) (lf 1130493675550572552) (lf 7449731143) (lf 7449731143)) (node (lf 17181819112) (lf 9002902897670079692812) (lf 17181819112) (lf 17181819112))) (node (node (lf 3288473609) (lf 98967322124340) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 6420241643651337650206) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 1130494776001740822) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1711436585126035516) (lf 118757322850326) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1288081174635470862) (lf 963880284506996808) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362592303) (lf 918844286421270600) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 108862053597232) (lf 8389369933) (lf 8389369933)) (node (lf 3227941) (lf 127556637229126) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3228003) (lf 1153030368606601272) (lf 13221666949)) (node (lf 59926672416811) (lf 819734302253563920) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259986953) (lf 864791189248278582) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 7305793433487435923464) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017446539126980612) (lf 11543085091) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308920467) (lf 112162266251316) (lf 16308920467) (lf 16308920467)) (node (lf 6510157841) (lf 1130538755527983112) (lf 6510157841) (lf 6510157841)) (node (lf 68727329169461) (lf 118756785979406) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 918828892922937388) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719541) (lf 8264952079822667284510) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191327264458147414166) (lf 2056240) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248821441) (lf 1153056754604359702) (lf 17248821441) (lf 17248821441))) (node (node (lf 1400995) (lf 117660831105102) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 783720898397323308) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6376054815) (lf 1098979474550980664) (lf 6376054815) (lf 6376054815)) (node (lf 3211569) (lf 16375513196) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 1153040265150922822) (lf 11208302727)) (node (lf 846771849111306380) (lf 94568603549726) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502125705) (lf 963875879145553984) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257833) (lf 1071931485487726600) (lf 15638257833) (lf 15638257833))) (node (node (lf 43432789811215) (lf 13690830915) (lf 43432789811215) (lf 43432789811215)) (node (lf 103916265447589) (lf 12885540928) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 137998105411596) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 140747018207246) (lf 974951) (lf 974951))) (node (node (lf 954862087049461892) (lf 900818892459933748) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 954849988058923038) (lf 1548443) (lf 1548443)) (node (lf 123709622509769) (lf 2097307) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178761) (lf 127554489745446) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 95667175669776) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 7527172396562072010796) (lf 680003) (lf 680003)) (node (lf 140752589652184) (lf 1130534361642156102) (lf 140752589652184) (lf 140752589652184)) (node (lf 3408193) (lf 7305739405685070168100) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 7969822193439333613606) (lf 1204359)) (node (lf 8486322021408760414342) (lf 9297870661063897497616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 900815588220796974) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 1130538762373087342) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499205) (lf 3441023) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384971407) (lf 14228455508) (lf 131403384971407) (lf 131403384971407)) (node (lf 7315496973) (lf 1135023662652096590) (lf 7315496973) (lf 7315496973)) (node (lf 1957999) (lf 738667307924226060) (lf 1957999) (lf 1957999))) (node (node (lf 783713206245908618) (lf 864780749256523806) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 30239992635415) (lf 117661971955796) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 828747553519894548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852597305) (lf 738671705970737172) (lf 7852597305) (lf 7852597305))) (node (node (lf 1302683) (lf 1008911880586788928) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 95668786544686) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 1130512369261789222) (lf 2056403) (lf 2056403)) (node (lf 3277079) (lf 130854232637496) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 1071975465952673840) (lf 4630618117)) (node (lf 1044936279962468488) (lf 6641611572038928285712) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8486466154191170060422) (lf 8265006135112823734324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 127552476479496) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 954842291477438480) (lf 11476787339) (lf 11476787339)) (node (lf 1369129474381414416) (lf 100067235512366) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 61028197556239) (lf 1130504670667014152) (lf 61028197556239) (lf 61028197556239)) (node (lf 7986896947) (lf 1153049057351761932) (lf 7986896947) (lf 7986896947))) (node (node (lf 79724123619464) (lf 112163273637964) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968320663) (lf 774706002561171486) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415315) (lf 1130512368188047382) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445872513900345000124) (lf 6125057705276382412822) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 855771350710796430) (lf 954875276826345539) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309023) (lf 1008916278968844360) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 138004279394352) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 135253218738246) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 9076689904751377694788) (lf 1006706695)) (node (lf 59926672416805) (lf 864770298527350800) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745221) (lf 7896125297933001785398) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 8781532959386884407304) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 12080930868) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864371) (lf 123157382692916) (lf 64325255864371) (lf 64325255864371)) (node (lf 1513262256589701136) (lf 16845471756) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 139104664461525) (lf 17181032462) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220629) (lf 1008900885470511148) (lf 1220629) (lf 1220629)) (node (lf 105565532897460) (lf 8264961087021922041886) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798001593970114710) (lf 16845930564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 107763145932836) (lf 3195139) (lf 3195139))) (node (node (lf 10773132750418740527108) (lf 138551552344142) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1441187619047669808) (lf 7527082324569524437036) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101321431) (lf 1130512371275055172) (lf 15101321431) (lf 15101321431)) (node (lf 3424565) (lf 135255903092846) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 1153052359779008582) (lf 13355835527)) (node (lf 26941189349391) (lf 105563719991326) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595131529) (lf 9298113881832055013440) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638012073) (lf 1153055654153191432) (lf 15638012073) (lf 15638012073))) (node (node (lf 25840603750407) (lf 1597518) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702591025301) (lf 138551351017536) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 16845488142) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798679) (lf 9076689875064563744782) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238650327059) (lf 963869287243235380) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564827) (lf 7896161313535881281566) (lf 1564827) (lf 1564827)) (node (lf 123159866687688) (lf 137999715532836) (lf 123159866687688) (lf 123159866687688)) (node (lf 3293449) (lf 17181229094) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113556504708) (lf 109960827043856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 7822338316140471222316) (lf 1728707) (lf 1728707)) (node (lf 843843) (lf 140754334302278) (lf 843843) (lf 843843)) (node (lf 3547567) (lf 7969876235535350530084) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 8560181053094384680996) (lf 286725)) (node (lf 10847144912192639614982) (lf 123154966773776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 963864884029276204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1130537661385048152) (lf 1876163) (lf 1876163))) (node (node (lf 1122313) (lf 3219847) (lf 1153049062452035672) (lf 1122313)) (node (lf 25841409253391) (lf 117658348077086) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044953874296258696) (lf 9298077857433082495048) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943787) (lf 675616913140924428) (lf 16040943787) (lf 16040943787))) (node (node (lf 81605370723245044590043142) (lf 14362894422) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 9002857885867424759956) (lf 123158724870216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 1130512367651176462) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805928128694) (lf 1044913186124136462) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118209782145171) (lf 100066497511478) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400987) (lf 810742502201393196) (lf 1400987) (lf 1400987)) (node (lf 1558297154291384394) (lf 1130512369127571492) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3162383) (lf 15570108464) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3375445) (lf 1153030367398641702) (lf 1597579)) (node (lf 101716168335497) (lf 900812294115098640) (lf 101716168335497) (lf 101716168335497)) (node (lf 47834058006599) (lf 963865983540903982) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 1152998479547695112) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454313395251101828) (lf 10939924496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176664260774) (lf 98967589650476) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 990904631520952460) (lf 9298167937122211463254) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943791) (lf 828739301008605196) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973581) (lf 86866653634590) (lf 1140973581) (lf 1140973581)) (node (lf 93696104703966975552176150) (lf 138553498501216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106488855) (lf 1130531059751780372) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338057388088) (lf 1153029266679037972) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 156134677839884) (lf 918844280247222339) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953559213) (lf 900818892795478068) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 1130534359494672422) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 127556503011396) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 140753863868464) (lf 10000343173)) (node (lf 11611234443) (lf 7084360451406527102992) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 9298059832039456702516) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 1153011673687425032) (lf 7986815079) (lf 7986815079))) (node (node (lf 5167489035) (lf 1135014318145765392) (lf 5167489035) (lf 5167489035)) (node (lf 7717969971) (lf 116559910174766) (lf 7717969971) (lf 7717969971)) (node (lf 5302231057) (lf 1130522262853320712) (lf 5302231057) (lf 5302231057)) (node (lf 9224480056519836713138) (lf 7969669057857863204878) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 123156577935456) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 7084333437505344225310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 1130537656955863062) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014640652350) (lf 9076536757075279380502) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1335331) (lf 1135019269370642508) (lf 1335331) (lf 1335331)) (node (lf 12953575607) (lf 117659019165774) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 138005219033136) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 134154915053656) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3195245) (lf 1153040265016705092) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 7822320286348798918672) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028745) (lf 8265105215404137693238) (lf 7047028745) (lf 7047028745)) (node (lf 16577781959) (lf 1153030365385375752) (lf 16577781959) (lf 16577781959))) (node (node (lf 918813498284261508) (lf 12886237248) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987297813) (lf 12214452278) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 1130504670935449612) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513980596) (lf 8560027918612425900046) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5704687637) (lf 900815593925050414) (lf 5704687637) (lf 5704687637)) (node (lf 516147) (lf 7527172388865490616350) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 16846225512) (lf 6510288983) (lf 6510288983)) (node (lf 3326211) (lf 130852890460196) (lf 3326211) (lf 3326211))) (node (node (lf 99517413531813) (lf 1008923977362178134) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620231151800) (lf 7527091331768779194412) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490649) (lf 1130534361507938372) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359035) (lf 7305658340891777351716) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 1153030367264423972) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 6420178585559972954128) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342661) (lf 9298122878036193493036) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 1130534363923857512) (lf 1892547) (lf 1892547))) (node (node (lf 1188989884648439812) (lf 3441021) (lf 1099005860212736104) (lf 1188989884648439812)) (node (lf 61026049777679) (lf 11678318638) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 9298122893429356281928) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429613) (lf 101164465455116) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96216999387271) (lf 15033983072) (lf 96216999387271) (lf 96216999387271)) (node (lf 1499191) (lf 117661435084876) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 137998239629326) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913385) (lf 101165002326036) (lf 7986913385) (lf 7986913385))) (node (node (lf 118209782145159) (lf 1135007172595253302) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548349) (lf 918828893258481708) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 137999716024356) (lf 2056413) (lf 2056413)) (node (lf 3457297) (lf 16509747248) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3359063) (lf 1153049059096592422) (lf 1089541)) (node (lf 128105521160357) (lf 1134999474738790416) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 9298167915131978907694) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 639585921125171208) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 774708755769425936) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 112161729380396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960037978252) (lf 1130484879457419272) (lf 120960037978252) (lf 120960037978252)) (node (lf 17181819112) (lf 140746883989516) (lf 17181819112) (lf 17181819112))) (node (node (lf 26939175837705) (lf 1134993975838007326) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802102669491) (lf 92369580572702) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 1130538756333289492) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 1098959680724369428) (lf 2056427) (lf 2056427))) (node (node (lf 1302559) (lf 954873077803057219) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 963870387090407478) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 138001057775664) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 135253084520516) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 7969885253729721565240) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 9297969740255699828752) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4899528713) (lf 8265096207105371308084) (lf 4899528713) (lf 4899528713)) (node (lf 7449927751) (lf 972852292208689160) (lf 7449927751) (lf 7449927751))) (node (node (lf 5167489029) (lf 1376291) (lf 5167489029) (lf 5167489029)) (node (lf 16308936883) (lf 100067638165556) (lf 16308936883) (lf 16308936883)) (node (lf 6510190665) (lf 137997836976136) (lf 6510190665) (lf 6510190665)) (node (lf 8389566549) (lf 101164599672846) (lf 8389566549) (lf 8389566549))) (node (node (lf 5570224147) (lf 810742501865848876) (lf 5570224147) (lf 5570224147)) (node (lf 3825655861) (lf 7379508364282998194206) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 11141341222) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249050849) (lf 882787997585014806) (lf 17249050849) (lf 17249050849))) (node (node (lf 417827) (lf 116561319460942) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 1135030262674980960) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 1130531062167699512) (lf 6510338079) (lf 6510338079)) (node (lf 3457327) (lf 134155988795496) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3162479) (lf 8560262136579375169606) (lf 4765048839)) (node (lf 103365704237220) (lf 1134986279256702992) (lf 103365704237220) (lf 103365704237220)) (node (lf 128106595147973) (lf 918839882334961728) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1153040260990173192) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401540) (lf 13422362691) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973740181) (lf 138550679928886) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 1044920335097200652) (lf 14430134419) (lf 14430134419)) (node (lf 1135041811574325428) (lf 7969741115451901263886) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 98966046916740) (lf 1135002774548742190) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564861) (lf 918821190637289502) (lf 1564861) (lf 1564861)) (node (lf 6510288969) (lf 16846323828) (lf 6510288969) (lf 6510288969)) (node (lf 3482023) (lf 11140464678) (lf 3482023) (lf 3482023))) (node (node (lf 125906229469349) (lf 86871082516496) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 864785691690139692) (lf 565315) (lf 565315)) (node (lf 1153045214564942040) (lf 1130531063107223622) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522875) (lf 1098968476816900132) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1153055656032239652) (lf 1335429)) (node (lf 6715398561535624495238) (lf 7379409277394614468624) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125908377247941) (lf 8264961095818015064110) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 138004682096748) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499207) (lf 3359103) (lf 110510650499207) (lf 110510650499207)) (node (lf 91277957943849737030778894) (lf 13423149128) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679437) (lf 7896161338824648720460) (lf 1679437) (lf 1679437)) (node (lf 13429720636300764741676) (lf 134149814779916) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6420178585566483398790) (lf 16913031292) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772698647) (lf 14362001486) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 1130493676355878932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986815033) (lf 134150351650836) (lf 7986815033) (lf 7986815033))) (node (node (lf 963870385950048390) (lf 105558351306816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389140541) (lf 819750800967778350) (lf 8389140541) (lf 8389140541)) (node (lf 2056415) (lf 137999849750566) (lf 2056415) (lf 2056415)) (node (lf 3293461) (lf 118759604551736) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 108858899480624) (lf 4630585349)) (node (lf 1044936279962468516) (lf 7527046280379342618640) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1035945575462789314) (lf 864790089736650804) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241477) (lf 107761266884616) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 878300893047848976) (lf 9597722763) (lf 9597722763)) (node (lf 35737416605713) (lf 123156845821996) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302181903) (lf 1130494775062216712) (lf 5302181903) (lf 5302181903)) (node (lf 2097384) (lf 1153030365653811212) (lf 2097384) (lf 2097384))) (node (node (lf 10035244958226898321416) (lf 100066833752118) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 135802102669479) (lf 7084324430306089467934) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215052822) (lf 137998776008726) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020088509751603462204) (lf 134150485868566) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10551960982613777367054) (lf 1135017065582231619) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592287) (lf 109962437705800) (lf 4362592287) (lf 4362592287)) (node (lf 761933) (lf 138001997414448) (lf 761933) (lf 761933)) (node (lf 3260709) (lf 13288439878) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221798021) (lf 3309923) (lf 9076770962947600744504) (lf 13221798021)) (node (lf 24741897609229) (lf 9297978747454954586128) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973286981) (lf 8265006136212335362102) (lf 5973286981) (lf 5973286981)) (node (lf 6912794663) (lf 7969876220142187741192) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743115) (lf 11544059948) (lf 95117487743115) (lf 95117487743115)) (node (lf 1482805) (lf 12080234548) (lf 1482805) (lf 1482805)) (node (lf 1513262256589733960) (lf 698136016963354636) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 139104664576213) (lf 9530343438) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 918841537910636588) (lf 12013723795) (lf 12013723795)) (node (lf 101717107974313) (lf 9297969747952281223198) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061571222) (lf 12349300792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304157438144) (lf 91270471270436) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1466531) (lf 123156241842254) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 8264925065921484406828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778319) (lf 1130537659237564472) (lf 778319) (lf 778319)) (node (lf 3244337) (lf 16509747308) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3309935) (lf 1044943972449714246) (lf 13355786375)) (node (lf 103365704188044) (lf 95668115193886) (lf 103365704188044) (lf 103365704188044)) (node (lf 128106595147913) (lf 1008911876090347584) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 1098953083654602760) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43433863553039) (lf 13691805772) (lf 43433863553039) (lf 43433863553039)) (node (lf 103916265447573) (lf 116561118134336) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610181) (lf 1130537656284774412) (lf 64327403610181) (lf 64327403610181)) (node (lf 974935) (lf 882783599538503694) (lf 974935) (lf 974935))) (node (node (lf 954862087049461892) (lf 918833290969448500) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056381) (lf 963857187447881758) (lf 2056381) (lf 2056381)) (node (lf 123709622493385) (lf 2097403) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211529) (lf 11140956198) (lf 3211529) (lf 3211529))) (node (node (lf 6641602578041397330052) (lf 98965710602256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 900814488709169196) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 1098987171132375110) (lf 843877) (lf 843877)) (node (lf 3440961) (lf 8560118002699601379364) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 9076626837863919976486) (lf 1335431)) (node (lf 8486322024707295297670) (lf 774711504548495376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 7822320302841473335342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1130538762775740532) (lf 1876069) (lf 1876069))) (node (node (lf 110512261111941) (lf 3473791) (lf 110512261111941) (lf 110512261111941)) (node (lf 131404458746023) (lf 14362673238) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 1135024762163740750) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960495) (lf 6789140486433576091660) (lf 7449960495) (lf 7449960495))) (node (node (lf 783713206245908614) (lf 864777994370547742) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424633258007) (lf 123159530176596) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 1130504671472320532) (lf 1761367) (lf 1761367)) (node (lf 7852466233) (lf 7305649324896429572116) (lf 7852466233) (lf 7852466233))) (node (node (lf 1269907) (lf 1008911876090257472) (lf 1269907) (lf 1269907)) (node (lf 499757) (lf 963865989043896366) (lf 499757) (lf 499757)) (node (lf 2056395) (lf 1130522264866586662) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 135252279214136) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 1108004263508508720) (lf 2483200005)) (node (lf 1044936279962452104) (lf 6715398548333900709904) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1035945575395639430) (lf 9298023803242437673012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 9127690248) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 954870333050617872) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 105564793733166) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 1130511267736879112) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577896691) (lf 1098955282677858316) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731948684) (lf 11275624526) (lf 9731948684) (lf 9731948684)) (node (lf 7010591510958326464662) (lf 7895981169550786134046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 1130522263792844822) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606779068) (lf 738672805482364950) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 999886538786652302) (lf 954875284275494988) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516151) (lf 1135017068535447624) (lf 516151) (lf 516151)) (node (lf 16980386013) (lf 10402758704) (lf 16980386013) (lf 16980386013)) (node (lf 3211559) (lf 17181491270) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3228009) (lf 1153030369411907652) (lf 1543577607)) (node (lf 59926672416781) (lf 7822284257551779889168) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166948361) (lf 9298077847537477845046) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 1153029265873731592) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787525) (lf 12214255651) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412517) (lf 138550545711156) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513262256455483408) (lf 738675560435449868) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 139104664461493) (lf 6125057700878335901710) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3556941843) (lf 1135001675037114412) (lf 3556941843) (lf 3556941843)) (node (lf 101717040857256) (lf 864777995108745246) (lf 101717040857256) (lf 101717040857256)) (node (lf 1777753) (lf 13288824902) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 108862657576996) (lf 3219847) (lf 3219847))) (node (node (lf 10773348927599370608674) (lf 963886874261880899) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1441187618913452080) (lf 810742496161595436) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15101321375) (lf 1130522266879852612) (lf 15101321375) (lf 15101321375)) (node (lf 3359031) (lf 17181818990) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 1153055658313941062) (lf 11208417415)) (node (lf 61026184060971) (lf 109961766567966) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107668906121) (lf 9298167925027583557696) (lf 128107668906121) (lf 128107668906121)) (node (lf 1049465172316979368) (lf 1153056753664835592) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 43432789794823) (lf 14227767331) (lf 43432789794823) (lf 43432789794823)) (node (lf 134702859460757) (lf 112163608428616) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400632900) (lf 1130493675953225742) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 1153030365788028942) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447049751) (lf 1008905283517022260) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056383) (lf 8265096195010743402526) (lf 2056383) (lf 2056383)) (node (lf 123159866671304) (lf 828752501791981604) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326217) (lf 12348489776) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 112159850332176) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 7896125292435443646508) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1044953871208480856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178821) (lf 8560172045895129923620) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 891802893421166628) (lf 90119)) (node (lf 88859811120685952352403462) (lf 138548129792016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 1008900880974069804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 1130538760896692312) (lf 1876131) (lf 1876131))) (node (node (lf 1188959098322862084) (lf 3375485) (lf 1153052360986968152) (lf 1188959098322862084)) (node (lf 61026049810471) (lf 123155906297886) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296242312) (lf 954873077803106376) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1126030764498567338) (lf 90169349013516) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 87420906365067) (lf 15033172003) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002839869819446395028) (lf 138551887888456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 1130522263255973902) (lf 117112149942421) (lf 117112149942421)) (node (lf 1112522164304265398) (lf 8781695092272004923406) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488007) (lf 963870386754863158) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056363) (lf 819749701456150572) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 1130522264732368932) (lf 1827037) (lf 1827037)) (node (lf 3211535) (lf 884784) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3391829) (lf 8781623047872106397734) (lf 1335443)) (node (lf 128105521160359) (lf 92368641048592) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821735768226848834) (lf 1008901980485697582) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852630117) (lf 78074452492296) (lf 7852630117) (lf 7852630117))) (node (node (lf 900812293645844612) (lf 9664225296) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071952929991475342) (lf 100067101294636) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713499443340) (lf 698134917183275016) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040911023) (lf 891789696731316236) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175854089) (lf 954849988058832926) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 783718704742776862) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254295) (lf 137998642282516) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693417238545760312) (lf 1153030366190682132) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 156136825651220) (lf 918844288233209928) (lf 156136825651220) (lf 156136825651220)) (node (lf 16980123837) (lf 918833291304992820) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 1130537658029604902) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 13154222148) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 140753998102576) (lf 11074084997)) (node (lf 15772000427) (lf 7379508356586416799760) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 918833285265195060) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 7969741112153366380552) (lf 7047274567) (lf 7047274567))) (node (node (lf 3020038157) (lf 10940039198) (lf 3020038157) (lf 3020038157)) (node (lf 92487031301390908245950482) (lf 117659421818926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510207049) (lf 1044920334828765192) (lf 6510207049) (lf 6510207049)) (node (lf 2007157) (lf 9076473702282449567758) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 138549740724348) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 783713201815928862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 1130538756467507222) (lf 135804116164807) (lf 135804116164807)) (node (lf 210014640521278) (lf 7305739397988488773654) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 303139) (lf 116553870327843) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 138549740404814) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 1130511270958104632) (lf 6510338135) (lf 6510338135)) (node (lf 3375405) (lf 135254426697816) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 1044942872938086468) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 7822338300747308433424) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 9298122883533751631926) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 8560262102494514708488) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046280383705464964) (lf 12885450816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337380) (lf 116560447045686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 882790748511567884) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513849524) (lf 8781388847497343172622) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10182981059645083369476) (lf 900827139535339566) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516139) (lf 900806792127774750) (lf 516139) (lf 516139)) (node (lf 5973401673) (lf 1269868) (lf 5973401673) (lf 5973401673)) (node (lf 3350935) (lf 134151425392676) (lf 3350935) (lf 3350935))) (node (node (lf 95119098552453) (lf 1135024764781297750) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441922748) (lf 7896026213243641315372) (lf 140750441922748) (lf 140750441922748)) (node (lf 141302345474265) (lf 1130537660042870852) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391803) (lf 828752495148138532) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1044925280752042020) (lf 1106053)) (node (lf 100616656707719) (lf 6641539514444890226704) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377215173) (lf 9298167914032467279916) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 1130537662458789992) (lf 1892515) (lf 1892515))) (node (node (lf 1188989885118226438) (lf 3473789) (lf 1153052362060709992) (lf 1188989885118226438)) (node (lf 91276186993368266130636814) (lf 12080971828) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 954875276826361932) (lf 13758980235) (lf 13758980235)) (node (lf 59930162339885) (lf 108861046964236) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 96217938927759) (lf 16912449571) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772796967) (lf 123158993305676) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206597) (lf 1130538755930636302) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913369) (lf 107762072190996) (lf 7986913369) (lf 7986913369))) (node (node (lf 819742003734659206) (lf 900825483422752832) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575925) (lf 94569274916908) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 1130534359360454692) (lf 1810587) (lf 1810587)) (node (lf 3490067) (lf 2097200) (lf 3490067) (lf 3490067)))) (node (node (node (lf 872488965) (lf 3408215) (lf 101162317971504) (lf 872488965)) (node (lf 128104447385737) (lf 6420241635954756255760) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217821735768159698950) (lf 7379517383576880857140) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 675614718144200712) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 878296495001272336) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622125) (lf 11543363628) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 1130485978969063432) (lf 5302214727) (lf 5302214727)) (node (lf 1949928) (lf 828739304498331660) (lf 1949928) (lf 1949928))) (node (node (lf 1140957193) (lf 94569275613228) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 963862689837924382) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 16845553686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072701) (lf 90170020102166) (lf 2072701) (lf 2072701))) (node (node (lf 1288063580368977934) (lf 963880282359513160) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1564735) (lf 1008906383364194358) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 107762541953072) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 17181474884) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 8560181064089500958776) (lf 13221601413)) (node (lf 1417261) (lf 7084369458605781860368) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 9298167918430513791028) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927719) (lf 7231952413996934955016) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217674757) (lf 1376419) (lf 42334217674757) (lf 42334217674757)) (node (lf 12282388627) (lf 105565196386356) (lf 12282388627) (lf 12282388627)) (node (lf 5167980561) (lf 1130534357481406472) (lf 5167980561) (lf 5167980561)) (node (lf 8389566517) (lf 107761669537806) (lf 8389566517) (lf 8389566517))) (node (node (lf 10109185075051545919507) (lf 819749701120606252) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 4362543159) (lf 810734799580200990) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 16845684774) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050817) (lf 1153030366324899862) (lf 17249050817) (lf 17249050817))) (node (node (lf 1351843) (lf 117658683621454) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 7084333445201925619756) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 138001058201656) (lf 6376054863) (lf 6376054863)) (node (lf 3506479) (lf 135255500439656) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3211631) (lf 8781623065464292442182) (lf 9597689991)) (node (lf 95119165653132) (lf 9298113855443775946768) (lf 95119165653132) (lf 95119165653132)) (node (lf 110514274869385) (lf 8265060184905422045248) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621353597059760200) (lf 1044909887589253128) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 109964048269376) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309182611) (lf 1130531059214909452) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 1153012773601722382) (lf 2023543) (lf 2023543))) (node (node (lf 116558232961156) (lf 819754099167117364) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548467) (lf 7822338308443889827870) (lf 1548467) (lf 1548467)) (node (lf 123709622509781) (lf 16510050422) (lf 123709622509781) (lf 123709622509781)) (node (lf 3514795) (lf 107763280150566) (lf 3514795) (lf 3514795))) (node (node (lf 125905424130181) (lf 11275468816) (lf 125905424130181) (lf 125905424130181)) (node (lf 581699) (lf 8265006130714777223212) (lf 581699) (lf 581699)) (node (lf 140752589668572) (lf 108862053908550) (lf 140752589668572) (lf 140752589668572)) (node (lf 3350935) (lf 1107975676205858852) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 972868784883105830) (lf 1597573)) (node (lf 8486322024707362447522) (lf 711647911196475408) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111747289221) (lf 864786791201767470) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 138005084799084) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111943) (lf 3383707) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218744414351) (lf 13691584588) (lf 96218744414351) (lf 96218744414351)) (node (lf 7315497029) (lf 8265096220299510841420) (lf 7315497029) (lf 7315497029)) (node (lf 13429788191944845393964) (lf 135249326424076) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 711647915559436422) (lf 92369916772382) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424767508519) (lf 15033172046) (lf 65424767508519) (lf 65424767508519)) (node (lf 8117540287063797563540) (lf 1130494775867523092) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986683961) (lf 135249863294996) (lf 7986683961) (lf 7986683961))) (node (node (lf 963870386419851398) (lf 954868679756505152) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074925) (lf 864786797241565230) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 1130504672680280102) (lf 1826971) (lf 1826971)) (node (lf 3162391) (lf 127555697705016) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1098987168514752560) (lf 1409392645)) (node (lf 1044928033423917192) (lf 7822194185559232315408) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 963880284776317062) (lf 7822284277342989189172) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241445) (lf 108860778528776) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476770955) (lf 864780748316999696) (lf 11476770955) (lf 11476770955)) (node (lf 1369121227842879504) (lf 138550008840236) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989263) (lf 85221278351368) (lf 6375989263) (lf 6375989263)) (node (lf 7986913395) (lf 1044912086612508684) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724190736521) (lf 105564391891008) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669463) (lf 7379472335485979164702) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 1130504671606538262) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153060609606975708) (lf 135249997512726) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 105014031999119) (lf 1135017070347386952) (lf 105014031999119) (lf 105014031999119)) (node (lf 532543) (lf 954873083440300104) (lf 532543) (lf 532543)) (node (lf 1024093) (lf 138003205521456) (lf 1024093) (lf 1024093)) (node (lf 3309861) (lf 130855172161606) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 1153056756886061112) (lf 7231862348606289805445)) (node (lf 59926403964941) (lf 7379562399781945344016) (lf 59926403964941) (lf 59926403964941)) (node (lf 7047028805) (lf 900819986267308086) (lf 7047028805) (lf 7047028805)) (node (lf 16040927463) (lf 8560172030501967134728) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787531) (lf 11678277678) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638579237) (lf 116560312827956) (lf 31339638579237) (lf 31339638579237)) (node (lf 1513252360850833424) (lf 1130484879725854732) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 139104664576181) (lf 130851414065166) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 94568939372588) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719529) (lf 7379517371482252951582) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076770979996205891734) (lf 16845832248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 11006246948) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 123158389325902) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 7084360466799689891884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6375989279) (lf 1130538758749208632) (lf 6375989279) (lf 6375989279)) (node (lf 3309875) (lf 2097260) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10134610055) (lf 3342703) (lf 1153049061244076102) (lf 10134610055)) (node (lf 1433647) (lf 98966650126366) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 1135012667535769664) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 140746616045576) (lf 15638241481) (lf 15638241481))) (node (node (lf 25840603750411) (lf 639011) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973625493) (lf 117660629778496) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 1130485979371716622) (lf 48933972254741) (lf 48933972254741)) (node (lf 974903) (lf 1153029266276384782) (lf 974903) (lf 974903))) (node (node (lf 116560313360516) (lf 98966985883700) (lf 116560313360516) (lf 116560313360516)) (node (lf 1564851) (lf 1008893184392675358) (lf 1564851) (lf 1564851)) (node (lf 123159866687700) (lf 1130494776941264932) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227913) (lf 130853024677926) (lf 3227913) (lf 3227913))) (node (node (lf 8412490009117514285188) (lf 100065222246416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 7896107278036934131756) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 1130537660177088582) (lf 876645) (lf 876645)) (node (lf 3506497) (lf 828752498637864996) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3293521) (lf 7969876236634862157862) (lf 1597575)) (node (lf 101716168335525) (lf 783718703803252752) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670170696942895236) (lf 9298059828740921819182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 140754334679156) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261177481) (lf 3506559) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403384938639) (lf 15033761888) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 1135030259721961550) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 7305649320498383061004) (lf 7449927727) (lf 7449927727))) (node (node (lf 783713206178758790) (lf 900806791725080606) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633159703) (lf 138552693194836) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 1130511268542185492) (lf 48934106587207) (lf 48934106587207)) (node (lf 7047159865) (lf 738671709997269012) (lf 7047159865) (lf 7047159865))) (node (node (lf 1269899) (lf 1135012670153392192) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 1008901985317683246) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 1130531060959739942) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 17181376568) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 1099005860212703280) (lf 4630683653)) (node (lf 1400875) (lf 7379481334988652527632) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 7527172400960118521908) (lf 1646665) (lf 1646665)) (node (lf 1099005867796758692) (lf 135249057988616) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 7453250302387237781643) (lf 963849490866397200) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 109962840309806) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 891797947497889800) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662515) (lf 6051198666989325418510) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731948680) (lf 116559508168788) (lf 9731948680) (lf 9731948680)) (node (lf 9076653869361651925158) (lf 8264916051025648255006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881991) (lf 1130531059885998102) (lf 122610110881991) (lf 122610110881991)) (node (lf 1139548161054572732) (lf 7231862349700968775702) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 999903581552459926) (lf 1008918477656555596) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228243487) (lf 954875282463555660) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 16845209648) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 127557845188696) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 8560262135479863541828) (lf 2617319431)) (node (lf 59927477723173) (lf 9298023783451228373008) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259970569) (lf 963870381587415094) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 7969885227341442498568) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552868493) (lf 12215148598) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 105565330604086) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 1130493675819008012) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 6789140487533087719438) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5704425491) (lf 810743601377476654) (lf 5704425491) (lf 5704425491)) (node (lf 105565532897448) (lf 7822284265248361283614) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332287348821) (lf 16845946950) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 118758262374436) (lf 3227907) (lf 3227907))) (node (node (lf 10773348923200854310916) (lf 1008922877850550356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197744825) (lf 7896017206044386557996) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967038111) (lf 1130531062973005892) (lf 14967038111) (lf 14967038111)) (node (lf 3408183) (lf 135256305746036) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 1153056757825585222) (lf 13355901063)) (node (lf 26941189316623) (lf 112160789856286) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044953874296258756) (lf 918844280381472840) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449976939) (lf 78074720927756) (lf 7449976939) (lf 7449976939))) (node (node (lf 43433863667727) (lf 14228414548) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322458773) (lf 13422411848) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 1130494775464869902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805189939383) (lf 8781623034677966864398) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10256777044238822162438) (lf 1135006073083625524) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466539) (lf 9298113863140357341214) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 1130504672546062372) (lf 778333) (lf 778333)) (node (lf 3457291) (lf 13153894448) (lf 3457291) (lf 3457291))) (node (node (lf 10846928735012479320070) (lf 9664315408) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734412161093) (lf 8265060173910305767468) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1130531064315183192) (lf 1892581) (lf 1892581)) (node (lf 3195205) (lf 9002893903664964468772) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p33939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487631c85092311213e1fa884ea4370c7c90052198ca214b4216521790be4856046877b90861dea909c071014d0d16332807508750d0e1a1837706894846021813723ad483e319867ca2e7071c8b9520183924802906c7bf0f1321ec3c4520b8a8610ea904c013001e063a903c00f032148160e48203240714f404652018c9201a4102443587ee10d28ffc1c9028a0c54102817f0f8247f6439879aa3f708c423e80a8861701ec21c430786160dbc18351f98b960f0c8fbc74723eb42ac0d851f38b7247c62ed85eaa22f020488b4be18a8210d20cbc395071e0e445f04193832e006c0c951ef9fc23dac1728f18a3db073c02681f4a3d70ed42e69164a3d305440b646ed8b7215d42f546e78dda180c37351e78b7a1d342f740cb8b66032c8b3869104ca223c3e4c8790f9131ee36786d118f5479631e81faa3c7141c2d051e1816a038a8efc6bd0c721b92198c6a90d5d0cb6198832d071547761e5833ca3b705440c848618fde21828ecc6bd21fd475e05a80e68e131ca43aa47058e0a182c38450d5833643542d0421d8cce08728eac3c7226117ce1fa85b90b7610822f8c5f30b0e17c28e9c8a10fdb0dac3fd87ec86470c8c44d87e191021f828e8c26d04ea091407251cf8e061c0419d8552a39b17742f551cb816a03928e4c4e70d89471e05a8116a38b074c122802aa38701848ce51c1a14a05b28dfc317040946f61e383e2a3771954215c3ef085546e61f7806d085946de164838aa36b0744331861aa367081429ec11d0ee513c60ab853d09e146c609e80a8a35f08943318073043146b6115826aa35746ac52686cd149546ae36786d114dd46a62819188a34f022c3d8c7b1234b22143ba47d590f61f528d1c66f0406468608e8858903f210c40f47d191061f428cfd181103146761f7842b2337022c403c80711061dca44ac895112e20928ccc01b0042045a8cbc465089633028cac2430545464e6ea82df1a5546460b2918f8d9a34aa8c6c4fd23172234414c881105146261fa8479230f012420f46c18c361cac36085a0a30b0d3c5765183838e44440f1488987660f523b4c8890ed2211c2f1487f911a1c8c3b5c76b10fd100e1f68402884f0fbc21351819106201a8bfc3171751077e0e381dea2fb01c4051517b940627dc0be89eca2f3156c2bc517787da188c22b8402a2eb1e0c3d9517385be189401e81e0a2e304c40958e7ea2df1b7c39d40ed82a205ba074c0e9002203b28b2d1650bc545b62df8409094945ae1df80ff0365455e1d991568db71b6c36a861aa2d31bd43a15167873e1a44399516587b21cf6424884b0fed06fe0cd81be87d7178c27c81a682ef170c39e417182e2004c0bb43e9839e011c31d82f9045607e2055c3eb06da0fa2054c0ab001e02a28b1c05308351d763ba875b801a1d743ad46838d06124a21ec07f087945863a4915fa152211221ec3f70a9e199421e515d8c6a10623cac1d10666089c10d47638c4a077a287c7630f291416282850f0b411c1e33286bd066e1c1a80ec5bf0951406e80d87132039456e38f871520514566164833ea2af0e541ec515582a206528a9c3f5039e0154015515189ca16828a7c46d22894536121826a8f2322143c8486d910621b28a5c63d00aa1072401c8431005452644287b0a28f1af438351458cb6450a0a9c15307151ee62a087068ecf1d9c3dc40bf833e02fa21bc3f7086d450e1fb8438a283198433482a4a27b0fdc89e513383ce00aa3d4d1330f5144fe34d82a8a27b19a421c513b8cce086a89cc1d1043944de0aa818ea26b05440c75133912e2112898c243055144be2df8516a25b1994895c3f7087944a61fb86690879449e0e8866904394496272851a8f0721ec3c15123874e0f9a3c9c8730f25219e43d8866a2431af4371511f8b7a44761d5911b8e521cf288cc8850ffd445e334821a902f1e7c423476d8eda205a88ad0b5108d20b64168897110d20d64258834a2271dac41851119006210c3db510f874a43aa3edc7db11021e82886c7ff110a216a885c19b033e045a884c6cf07361cc2883c243054907a612181e904d944162ff8702a2070f7444851018352030487550ff8cbe1c0a87ec3c316ad43ee3a390f9a152221a87bc89921eb42d486f50f3874a0f8a86fc39921bd43c61a382ad86fe0ab2877c1d303aa0e2a876d0e907ad43ae1218270a1d342743a450e7891e1682872c729075a1cfa871c70f0e1a3efa870c077022d437e2db86cf0e61437686483d6a1b71fcc3cfc88b0f3d43661ad8f7ca1af07941d4826a97f30e541c88bf88383044c0e050d582ae06fa3ecc7f311161f62869c3f907f61682868c1a70e62056c3638518a19f0b24866c24307520e2a865c5b7034d432685a87f2a18f0d4456850c594c603fc50a50c3857e0c8a860c5b70e61213e31c841e8ff31ebc08ec8830f75046e08d801902391dc63b887f88eb31d6442785fc8f9b21e43e650bf8bb21d223e5c8970f9542f60a8802aa177038413850b98336070285bc4e50a3142d64458888a16706cc858c7f1215f225c3d450ad836642ae44f87ad90961eb2854c8971129429e0608270a14b0d64851c3a307c542861d4826ca13f0f6484ec895112e1fc284dc3b307260abc1ec80c70fee1dbe0d483dd8ede1e921edc3dd06c60f6a84cc5ab0726069a84bc5cd076a06c284ac48d0945) (ReplayFast.packedGroup 6 0x12d42598ee6a2b7040c9068202902320443e28202a007198c10c4ffba2b6400c2208ffaa2b711542248ff8a03710ac405881d09b617842bd48978f260032445c6690875221632d843a87d716ac1f548838cce473a43dc06f22850416032810490f3017c90248578c92468a42ac61f0cdd214e3269296909701b493e40cb873e032a424d15b2035210e02f923a90830fd4910483f80da496a41ec3ef243120ee03692848ec7071c3b148398e5245ba41bc5d122d107760e381dc83c7071c0f141db838e076a0f0c1c703c110061f68400880f0fb420342078392081a0ffc1c903fd10b61f7842c840707241014201839208020e0c3cf038110a61f78428885f0fbc21747fb88b6487a3d3c7fb0f4d1f9e42587e6829f212c0a747ef909621223b2c7ef0ec91df63f7877c8f1f210c3c7448b9086122a407c843101d02ce43c80b28f1b21e43c647d791161f5a3b0c88b0ec11fa644b87e88fbb225c3ee481d90f620723c0c8850f011d5e44187568bfb215c2fe482390aa17f2410c8530bf916164208584902b20ec2c247eb907a16123f4c8370b091f9e41f85848faf20e42c244e39046138a3c7c82109c5122e40a848a86d71fac1b5477f8fd20daa3b0c7e706d50b1e3eb82c6829f1e3c0a740b38efe02ca006c76100191d7e3af800c8eaf1d5c00647658eca003296cc65500da12d421552d78cc210d2944c067251147ce2b791f2a48b01b4922434587ee0d12185c3f7061547960e791e4a3931cac8e444f187f613c28ddc06d23751a0e1fc868282ef1ca40bb516b8bae45aa8b1c3f522c543ce1e390f2a2bb0fd48ae4159833a0562362c72b0d8909360e9824c8433074410c421783a2085a249c3f9092507ee0e781fa83f3073c0fc41f7839e07da10ac1d10429106e1fa841a88430fd421046878e5a1a1a39dc7290e751ce639487388e6f1ca439b443b87ee10ea0fac1cf03e906f60cd81bc8387066c0e141bb833606ea39fc7290e7d4b561d090c0883b0fd420e441987ea106289dc07d227521de33288768f2b01f43ca51278102449a8a5c3f5229543962e190e4a5a70dfc1bc833ea5a30d741d1835ea59f1bdc5105117820e00aa13ac225222d09be137837104e94b362379142a59701d489542998b0a0dac14c883ea43f00fc90f52c98042038a963c661228546be23983f70a820d12867c5dd0af51e961e590ce853b1e941b5829990961faa10dc22500e607448d7866305320a7410d42f587c20bd2962c2d502e54936039822524991f163f787c4a587123c254421b84364b06194838aa57f197c91490fea57b197c38051a383920a048d152bba34219ba95cc04908f2484a95bc0a10022046289dc1d1067644ea95ad2270cdd4ace19a835ea49b07449264be18cca2f82413c88b104d4ac616a8166a43f0fb4311921ea55f436c1e952a987de4aa28f1c0812251144628891e2880b0fb4202420583920812933c1c90c92499a956c3ab0715087603e81d10676087288bc1d1222d4aae018808ca5531494216522583924892440c50b0af120c62c28831110220ea88bc333222d4a9e324923aa54b01ec89552a38c46190c3375243866e490a3ddc8830f764802926c66724994a8635e929f8cce1c0294ec05301d94a6e204857690c31df4430866ea53321843be520b8ffe02322a5c53d010d151e2a58546a3ff01fc905487787ee01fc2a7843a90a317f4437888510a121c603491fe8f17196c21cc3f700ea10e2082c27f0caa07241f784bd252e21c443b887b0fde202c3df878b085e081c0be8104a52f12f494ac67f0d45219644288648f0b220c3c2529390f621c23e8c7d1056d4a4613b82b6a51f008408f5275839249d2946c045014d48fe35187c50fde21da3f2c6350fc921ce12482a28fcb142c91f479b912e1f941b547798f3621cc3bc528b8392049c13f808f0a7a07fa91dc1c9247549f6292927ca513193425e842aa4fb0fbc93e528787560c0293ec65524fa4a1618a9244a5070114051528187ee196c23a8438a4ff074488b526580da499220fc3f5083d49f6917842ca4f7040c3c4880aa4f30dfc15152778c36092c35282a8a4eb080c15c87d18fa21eea939c67d24e3180c380526f878a0cf41b783e2a4db1974114926b88f64942934c03f09ee0514202817f0ffa1e5e4418796a4cf0c5410242f585ea0d82176c2f505da0e2a932d237245e02460e48090a4c719fc34a526185f605c292fc14502fd482e32d83f708e2482a195c32b0715497613b8118a4b70fbc18f9219248a48be917880ea4b3128424f85a08a8f151c2d05257910a21442fe525583a2086a929c65b08da494631a867ca49f203c351884310e946fe0e4805f0123194c8df408f811e0004048524d866a086a925c3ed006a101291fc3f5247d46963cf87aa8fff46943ff52498392194c18f8204a48f1af4380523f80a648fa922c1c90caa08123cac65d0f29490e2a28704a483195c354523f88ee107a8d9c1c9062a46cc047523d8a1603b291dc27f040548e613b811ea46f0fbc3288523085948d628e8704a467003c00f86390a12107a918d119101148be42187c2a45b164c251522b8cbe1c2c914c6110d51489e8c08858a44b0a04101518787da18b427a84048ab30fdc23791868aaf155c2c88558a27b020489e522389ca1552910c6bd0c72186a90fc4f70809)) (q (ReplayFast.packedGroup 6 0x1954036811d24ba080a0a4c647089610ac4059181103a21640a44f2f853e198c89c4f0b82a2445c8ed4853853e400a406c06b255104060808ec88f770f141f241a1807612640d0477f8f921dfa3c2c5e30fae211a0d0c4d71036206488c918103411c1e0339289050649ea17ac24b0c3504063838073020210fc79f8423096a019c7ac8225249a35246a58f690ca210ac405880d252647f43dd847d0cba1e5410c92550f0a3cbc13b830d24be3dac78582f504363d944298f628f7712d4033843f249a3da4328842b101244647b087bb0e1a3d7c7b384791eb6188c8d092db0bc215dc279850d080a00fc7854f5d8dea2c527accf3f096a108c383807303a204047ac8f5d08fa08a432e8f5f0432495438e871707963d9c7b486330d7a44ec93b878513a53d767ac8f610e2a1c6c7b492a11ecd3d1628984209e7f3cfc7ae47bb8f763d8279fc70700e644a23ddcf450e2649347b447079d923d54080843f0e0e3ba47ab47079eaa040438384751eb905ce28a81728e0f04043838f5f08e63d72383c101087e15747a28f3f08fe01d47b086490e261c6438387bb254e047442c92e11eb53f9624b91769e8b3d8438f8f589e7f04042378f5c9e7b16f439b4f1b80d2499a775c66122553ba603291ce8f7719247f48fef1fda4b84332914710b20c343dd4ee78aca280a3fdcff5254d1c1e32480650e261c6438386230cde216c42c9119023a1fec95382051e364b9c79e47079e7e40043838ffe9dbf16ec2514105861a0652080cec902020414039888b1dbe3d72772c16902b13b8e01d92849dc31af495e4edf896a2bfa76ec62d080904160828ec89d8344342004ebf840a48bc216475f8a16107a082c683020204120a4c4d70cde12548054105a4fa487a080c10502023b74039888b02924b7c02483458452029a080c101020a3b047f28069068a17ec77181490caa18d47a184950ebe02a409090cf0af649ac77585e10cae14b4773842f233e13623afc101020a3b047f283450bf605243f28ebf243a3ba4771865504623b7c18382e310e2109456a4345a5be3b9496e8345243a3bac3868ee8820b04143af80730452029c02191b08ebf0414039888b243112c63af8102820b4814054812109621a0c7f281010af617849068ee11eaa02a40908f1d1eae49ac32b8f63020a3d927a1c0491e7718d420e4ee180ce12d47708f3b009218d49358655083a433c32b84951e8a3d0c26c828d103204748c082070dfa10ba906c6831eb94816341920d096146860958f56a1e3164c2f750cf8cb219f280dc3c90375402e30e841ca00b0c5496c47858f0a3d727fec65924e53fee612817d18213fe632c92469fe729241a88a5a9fe30b3c0ac4fe58d0648127a0c4fb19013c767ae84411eb53b867a084411e7d1d7e3c4875e9d3716fc740c5170b321292515c5930bd5289e40e88008f0f17740de475b815e1d6a3c2cf5f0a4a3cba3abc513109d1a0e03a84368bf701d444244b7944e131c51544b1a4b601d490c4299891e02fa145c3cb21e10a161bf834682031e1c02181012361068e24c84028343100c2fa842a820301c43c38013032a0c340c881ad02022214021822903461a0c7718e9f1fd63f9409581a0834704041148787013201c40098195061a068c442804500860a1496c8e9b1db90a167718e9f024a17ea0d1c071020222143c3804900263fec0c88195079a433c85c41a1815e019413f901a82933b8c2208ee082031e1c0218049005a004c0388ffd1fe246840c8819501524bac080913b06663a0425a900520161c547f94101824206b40228043009200b476484b5096212dc8028e9f1ff23c747f280af07da4a140e480650ffa1d5c3c28149028e04040d181a1050a0a2c14c52eb80e21e1c009819503220f3402480431fe242e42c38593094a31fc7ad84991d0d49f625a8f5c9fe301c47f84ffd8f0e010c024802d00e23fc48d0927d1d033b947718e811dc2191c7fe9284a4fb468403887870092010c7f8809924fa12d474dca630256049474d527d9d3e04944fd51a180e210da7fed10d25c13fd68d092e09fe310dc7fe900508ae3fe23c3c0710f0e3fc405382311eb13fc603880a700e21e1c21b927d1fe23fd41128edf096a3fca7fac4371fea1a0e25a8ec8817302e424f8682a5d34b84311803f10b644642024ff5a00a3b8c7f28feb0c924a9c08e88590cde187c8034ff180e210dc051812125d2089476f8ff51fe6019c323842b1016460440e885909ae19bc97084950c3a10747f852e9886e487a973c30d22a94b962b28b02a5c7191c21552a780ca4a9a970c6230cdd4b7e772844b1dc54b7677284571dc14b6e323842b09b7467c26d478780e210dc3c3920d24254b668dd9297a45e4912906c2291d923d747ab8f5500ce09fc32a82030f7e4a4c7b188531eca1aac7b5501b820248340ff478780e210dc93e87872036028a942c49922ed406e0908ec91eba12d480d527d80e2496e21b92189ffb112c2208ffca4430bf428a521f9d923d747aa8f5700ce195413f8811902246ea80dcec91ec23d74033864720351e1e7af871f1ec117ee7f58ee31fca3c7474f81c904fe019401b80af02061e1c3c487bf03fe080c18685fb032a050c3ad52199ec2112c7ae52059ebe11247ae51cfa5b2195413f8810a3471d4c055516f879a45a62ee90b89dcf) (q (ReplayFast.packedGroup 6 0x125c6734ced8c0a0fdc1fa8ced04ba126c4aa4ced99ce33ac66e862903ee08841118ca719da00d422f80610c8e485c337543784b6337241cc5c1075620e2996c66901024cb2a1ac0d1035107be33d8237039e00ac0f7861aa867083433547f58fc21fd2a18c183031200aaa17c5c309ca15c420494170a2a425436d542d8b9616ac3eb542b8aae156c272857ca8530fd41fc84a2a84f1b5c36e861aa84b172c9e3915f0bc5508e1e685df031606faa10c60b0bfe1ba2a0fc4870902196c89548338b5650423b6c76d106550761e681870375506e35582a4a83316aca0888170bc5505e338843108fd50562cc85930aa9504e0d987a98f52178aa08c39d018e06a2a07c56d0ace2c82a06c209054d502e060940981de04f2a03c20906c14fa629e8204a7570f0c9f442ab86e20db410593aa854f0aac1bc82a6a787174c9e154058dde0cfa617c351069e30ba969c3cb04124b4c15254038c6e07eaa00c6f50a614ffe41790b526f14ff63508292a7f742743a342178cce085a9fcc5a922114fde2768158a7eb0e9c88d53f3874e1d441f353eb8bb20f0c37e93eaa7e301e410a53dba7b6223285fc3c3217d4e6e0ad939aa3a71bdc15f91d30e8d4fbe199807d22694fb636786f510ff21fc96a53eb82fa1d2c9f4d0ab036944fe077913ea7cf0a4c3e7c7ad0f9d4d9e2dc9366a7cb082415253e38e9e02aa9f0c56909fd4f7e34885b30e69459e2d991668a6313842b08530a7bb176c2f753db905213fa9ecc21123b94f5e1db93a58ba24e929eac6c725a94f4e37a93d1876e1d1a9e7c89326f14f3641a8530a7970d5c1f153c9a1524f1e2e582dc8e471bdc391489589c2158437a84ff112a1d1a9e2c5d321524f0e1e193a4a1f7174c1e186f521f64de29d4c3ad27514f062dd85eaa77f036c06a802aa77b164c254420f841e0cf29ddc88721524ee62ec82dca76f432439953b58a324ece2cc84a8a763037c0a053a98b7a4ea29d7c63908394eb62748158a7570434151482b8f4e20aa9d4c74d22354e9e3a685f0a74b1bd43a353a3910e44229d0c1e506054e7e1d29370a73b13942a9539b8d8e0c1262cc6f50dee31629ccca2b09514e5e1d08732a72b01e401553938d9a1b3c621539180de047a9c7c0df04e14e362d79108a6e71bf415f9372a7170e9c9b85369879e4da29c4c3c3215a1d1a9c3c66508694e163508748a70722649c0d0b522114dfe1bf826ca6fb03040d5537b8b5e1b3439853798d9a4b529bbd0f90e611f9e3f3889ea6eb20a427e5373a3a61d2a9b8c3c707cd4dbe37e8746a6db42a416e536b8baa0b761de86f70e8d099e16e8266a6cf176c9b35369821e45a29b3c56f0bd94d9608782a8906b20d444f53638cca10e29b0c3c506a6428a0fac05103e94d7e0bc86ef06814d7610482a2a6b701fc21b535980be114432a9357811a201c21653558c624b129a9c9ff13e603fc4f653518c6e4d3e02381f6a69b11d405345fb88ea17ea9a5c05b024e021a9a4d2a90f62023a980c041260244448c350bd80ee42f29a3c133011d4d1632a8202a55b1ba437182c925594d0e962812d234d4d0605a80eaa67f1dec0474f2f80f23cba947c077251e066299ec5df037d4cee097808ea6731894337533780f64b1a99ac2f702e14cce01a920b230d3b7627d8edc9d7f14741868ebe90a701e44295231a46246ea98ac63d26294cc631782e5010e1ec40f0530b80a24c2a3fdc6310ff54cbe2ef90b8a65b18f402a900aa65701f41999254a653006c0b6532780a218ec17f81f8a64b013c20d475f88d61d7a991c54d22554c8631292c4a63f18f402a8420a63b191c22980330c4a2182342c68504994c6e01a808c8c23184430086e8a633189432191cf25894c5e2a1846b11154c5602a841e90c3218404547b58f6a0782989c49508054c462859162a56b190c25992b4a61f015488b475780a61d5a88bc223222d48963279224a61b20743bb530b845a18dc984c2f703f14c1e040914ea6030b84980530580fe4512981c63108054c0631781e0834718c40d14687891a1a1a97fc2c906814bf632d830a8f6b1ed40b347938f261f0297dc63508ee19f297cc31517514bde327805f02520a3404592f58a7a080a979c65d0cf94bc603e9116a5df19a410c519d8c9a018401784b3025e4672976c05b23364a22134c2f304d14bae03980a6a5cf112c33752df80ca1fe491d52b5a56a10aa96ec403221a19ba79fc06f026e02d479f52db80de4b6609b80a2a58b00e412c81dea55300fc950c2df03c14a160348315040949f62a18682a4ef18ec0fc527385920f2c1a052678b0e155292dc3a921d5493606f84a6a43f08bc0238073222d483631b81f6a40b0f1c85251cfa292216c33751b18cd24b328d0c4b525b5467e2c885eaa2530104318912905be20143b381e0a2ef01b432a9224a25313dc202445b88b644a2134c26903e9451e26189fea25318c40ef91110809445e32e86372017495410c81f90f4a07da801c63d03f1400615789f09fff0e941f18ff586f209c27f7c63d03ed3fa603880a09ecb45241a681e09ec301d494047b58f261ed27adc34906860c545d64f5980821894337885b2232452420181df092a093c90847fb808210140f084f3258912b632487fa894f129c2c584ac820b047479f924500420412408c65500da0a0425988109e7f) (ReplayFast.packedGroup 6 0x518e3248854a7c316949f0445b8082116a95ac44b25694b9e32392e6a5e3088c97844ad88ae12b2945c05f251546ce02f91b28c5f18bca314cb7844a32da255c03109554e262ec9388a7430ea49d041a38072068a972c56d25c948ee032923a8f1f0fcc3c744e387e6138a163c1cd058d122e1f8848aa86b0e74a1a54818bb252029b7c3bd26dd51ae1d0946aa6070104981534580da4d1276ec03f1db94c8e3309322a3b701c48ed53df873e4f7a3afc0530ebd09a60268268a62f01fc98b4be187ee2f8241ec06b10794a5625e864d05064a520e0c19b03813d1631c8f44a8870fdca214fef80aa3fba9a8c22f26a13d0e23d8f429117020444551e580aa4792a43c3c3215e42a42ec948103621bbc0bc8554a86b16d4a1a52af8b6a4abca1a54858b6a0f5c86d9434a90717644438893215e42a43b881b3217e0a0c8ab548187861d1a9cdc3a10b6e1e7c85a81a727364b52a3fc20923b94dbe2e8936ea8fb16c4a08547b8bb242bc85481b106321d1aa34c5b528d151e62e585e2a8ef08343539106a8eb171c2d585e2912f02bc01b8896a1fb0ef487e51238e9e448aa39c5dd0ea617ba8afc5e322be1d1a9aec3cb26b94f362c0857f076e1bd49e68746a8e30dfc1b7946f83ca09b29cac2a5055202d49ca537f87524dfc181546d872a4deaa35c5b703513b162918ec4a8d303240d4432787620abc12083d306d60c3c1474325864e0d9419247fba23245243fd4f4580a63d12a33c47b0f1545560389154a8b306740cf9458a8cb1504382546385ca0782a30c2d50dcd517e0079142a5774aec1014ffb80de3fea888c631222143168628a3ea2230104888545d80f6442a954c19f03360a7c03c8114a223100c88881dea42b4aa490a87b69b1712cc6c553498c624d22954c6312551516e0b289f4a8b3073c026802aa627446498980eaa8af049c04554558c46514e324866ea8a31dd4046544fa67e217aa26c6470c464b9aa25c6230805210e32a88428273012c09c526b8cb249aa7fdc13703dd2d1e14684bd1ff62d1a65bccb71fd11ed631782e50f69512613f8315269614f40ff54478ff2077aa22c38506e6067c07280e9009a09b2a21c19d033e0744040802aa88318c402091a7a34e077aa1fc59f0b1e067c07480e3009e128a8adc28d0c9e12e48ad543b8bb206caa1cca27080550de03c811ea72f16dc9cb5355a1620f5a977c08125dd4c863f983d2a343112c8d0531da6421f4e3e982b6a4bf4a6442a523984fe2e0a8cec44d2339473e14087d12449225e44b81669097114442551c38a4a4d6267cc1ef1aa23364091812d19f201bc6585175808218c48ba9354a337191c9705175a222100a704d3210c4a473a003c4b30932001a6f7c46f266d37860ce819f07ea01240154dbd896a09fc5e94db994c203445194db385c22e1240dc6552385001e220803b09ae068440d80070f02034a043c77b01a6001c0434daf826602222a5c05f0a9648926d0c37306f60f8a6c5c64d238535e68ba80d299e3466c6704ceda66e04ea675c3330479339e030931c8e0f12f43834ce180c210b266ec3350e05335631a847725e5329e3d8808683df07bc6a848b9946603245f941ef83de359a255c05d010d07be1b9838504e207bc66a8cb1117201246ac858f0b3e0124255825d093a2ab245cc59f0b1e329c0248047095622e4a1c8aac99ab335466c486180c2187c229864710c1335624d859f0b1e12a4096825d010a0dcc1c28271028228d2665c7ff01151f4e8a487d2996f0ccc90449a78b9a504a4aac05d24bd086632e8218917322e4a1b8cf09173096412e8d8a83df0dcc1c282710b3e163c0f78dbd19c222e42548d7904c2126c67648b999c236f41b9838504e2167c0ce858f033e073c8a98ccb005612ac6d783f7093a18a401d8db312aa031c45c8cd5134e100c04f8805196e1df4a1d4cd5888a111c6dc822f196d332e0ce819f1b4107be6658373070a09c42cf819d0b1e067c0f7825b04ba33740e79153005612ac67383f70c0a33ac0fb9439137212d42208cd5134e442c04f867b090507be6658373070a09c42cf858f03de12aca1c8cec9b4307dc0e786050055342e1da83d699db06740cf895312aa00aa0f7c373070a09c4676859f033a163c0cf83f50056255c68584a912a624bc0f7809f098a22b20f7c92f0c2a183c30c819d033e07ba685c19f033a0fd401586070b3e163c6f74ccb86e60e141388ced0b3e06742c7819f19e2332c01581cf0c0e362c12c892f1a1637846d08def895210726d0ccf106e60e14138859f0b1e368425489529b4318543078619033a067c06488ad013e07ba685c373070a09c40e78d8b19e209642cf858f07fa12ac24c895299970dcc1c2827119da3684678819f03360fd41fb8de11bde00ec32a806d1996362c12c863103be342c3d74ccb9b420fdc6f7806d0caa0fd46f0803b0c0a067c0cd81f7287e38241178ccb025a111c04587731a17047491d82032472342aa1fcda107ee37bc1fa8de10c4650fc4018ee2a87f195442f92e699db167c0ce858f033e074401583f507ee18142558ced19e237846f7803b287e362c0fb82210446332c704812d08be0184323862310c150fe1fa8de104b212644aa543b80c2022a676c58f0b3e0fd4255943b19d950f68e78762a877163c2cf83f50956096c4aa94398936)))) (q (q (ReplayFast.packedGroup 6 0x1e743e5828f173e2d6c187879a86230e74a3e8c96843b0f040788b5b0d321bdc3ce879b061e0c447518eab043a3a125a5cbe90dbe30aca3e879d215e2d2c1e18b7c97d300a41d1874f17aa2cfc1df83e5078a2fa20d7c3a32aca06ba5c0d47d0f9f0f7444f475d8eba02320d7c3a30d8e564c1e094bb035e0b241e293d505620904a778b812a0e53040fe87cea9df5414a4853d58052303ca7f9548835f564c3638029078253bca5d8be92b3a54441cf8241056206bc44393d4ab3b55d45c0559baa06098a5f4d5490f5a227c5f455938d8e00a4ac747358f4e1cd2ac7cc2d2a0a543aa88d5052a211f3e3e7828eab17031c607550d8b36163428b54ef98d254345ad879d07822e7e85794c096fb52eca1d4b31973e0ac45c9402982422a7c0148b3121ca07941d494952b265502014c3a9153e0794a458b7d00520d54a64834916621b7caa080c10d2f0e4c1eb87f10fe642a43cf869680532cc41d48a9f03ca522cac781210dba1b5c36f81e5075251c4aa0830104da0384a7781d3048e00a400d94272b1619ccacbd1b50d5d563e5be8a9f2b2e0d54a6483490726563caccd0db07ad565e0908a9f03ca0ea4acad4712a820c04ac9c04b23a1564633886aeab1f0e4ca348b0eab1b01bc03982a296fb2df457c42f186fe0bc4136558b846a08cc33a80a2aaaf1ca41d494a904da163c17c873e96fb2df48918b3096fb555c598837907be0ea45be8738ab13005c014816eaae7177c0c481c2aaaf4f8c59855078bb20f0c164833f2afe47de377817923ed2cc6aab957316620f1c1e78b630796315437b95072711561e1d09468ab0b1a8476b558381ea31d2ac0c6f5271151be1d090ca9663555c57c957306f20ea4a37957307920f141d78379164a0ea45988c1516b653043d5879f214e51aa598d57307922cc2ab9d5572ae62be28fac3c30bb247d485f4c658dea3192aafc3c32abd55fe164833ca9b70e84a6d552587425492abec0c12a4d1cd64498734aae755cc1ac8a9eaaf706fc03b90b89f13221c854936e9edb3db4765828d1f1155e602180a0aaef01c40c755318ce6186a598d531166255d637b9388aae70ea4aab83e315f155c602180a2aadf196438153cf8742432c3d393ceaadb1eb444f9480aad7174c1e1936f02fa47d2ab4c3c127494ade03792b6aacf01c40ca555f84860a8c88380ef0d36557ca1d556587920f8aab1c07324a955860228306aabf42ac85f420f830e083aaabc3d12aad557627c8730a24f16cc24d8732842f085c893821500fa155aaadc2432ab30ea4a375557aaae090c1d4946f153d555ea9982b31591536e86592d502b6536aaaad4231641554e0c481bca76b16fc9da555186fe0c22aa7c3950e6155363aa8f9eaa971c246ba5549967e53045ea554784860eac39f8b7d85f209b234ccb3f28fa2df234bc1a90afe16c43a386f718c517de34c85f70d2d0a1e1438744aa8b17543a355438dde1a6c3a5548f8752523c180554183ca09ba0d7c0f1035d54fea7c947caa7b53e4a3451a5a34a51a2a9dc0c71d1554e60f58300aa6f03040d45535872651a29c2c5d5270954ce3aa8f8e984f4dac6135531973e03c4598552f876a52baa8ed4a111412fa6a8e8be8a6bf52049af81b0aa5b50341528249022d54ae3cf82b52a2554a60eb8306aa330edca8c513fa17e44fca1d55258b6e5492a93c3dd28d55496399910328d54ef62c393bcaa471e7c1d49521a73651ac1bf90a6aa3f1cb4123838a835f42bc3e581af0f3554769dc8b3ea9831764a60551b8d361abaa8cc8871126545ea3d94a0a99f0e54a6783d8aa2b01bc05255138fe60f62605d49118155446a488b3eaa1f52445ea550da9222fa2143c369050e0c82a85c3bf036543360ce82cb219954262db83a12a0a069aa72c11329c9541e0798c74aa0b440c96a55038f921e8a0f8c1f12395540685c80b5297153fe9cd87aaa9fb1b8c18354fb869e2baaa7cd0db07b153de2df94b0a9eb42c41ec54f38812129aa78c4fb25d153be025816ea9db0304a3554eb86fe0dc41c282f4a9d32c840be8a86a9cf0dfc1b88302a9cb044401550d5837e43540ca54e3859a1b12a70c3a9219a43bc166861aa9bf151423f54938b7e1024a498514a7cf45ac1df93e6835f0a3c18d81aea9bb1fcc3cf9490a9b71b1c18454d9856a2e4aa65c2a529960aa2126c48d091e0932a6bc04f090d0bd687782f5071553561da83b116b5534e15982b517a95346026920ca9930ecca6454cf8fe6533685a946ca99701e492a40cb856a032a8b8d1711d16049476554c987623052a63c12f1d155316166838aa9870fd41fb847ea98303c40d94c97a8d2325aa5fc8670f6552a61d494a8a97752ec61380f3169552f60f9826ea97703c407a8b76a97306fc85c94b780ee0462a5ac02103294b2e24392cb08fd52ce0398214a963102425154af81e6175c0d954ad83e209baa55cd730f4952a613694a785d60e2a8abc2b322ad52961238686a9470ec486e54a18ee20f5aa4fc5d3036552761da81b2a9371fcc3cf946881970e548b380cb11260d9c3b883d8a9330794a388300a92f174c0d8549587520794a388308a927166425154918b6e5042a47c37f04e51b2e3659256a91b0ea40f9948b848609b2a44c6a50d4e186a998c03d2661068622081a0a2b701948ad544980be51228d0c12b2341) (ReplayFast.packedGroup 6 0x2d8e2db9383277124ae3cf81a68fb7015480147358c661b92174c7db05d10c9e009801b01410bd62db83a10e6a51aa162c27104da0a3e0269276816f0134025830080530a3c0148355153d00a619380b7051e0f2c16483ab0e5200a409082c505ea1f7436b86dd153e082467c833f21de24aca118ff91dc21aba495c20907960b2449594891fce454217ac121005202dc193828f058a2e04a6942c587960b241d5872901d21f7436f86d70dba2a7ca5d82c5001e4ab4885935c85df03a474c428f98f253ec1478327075600a417787dd17263a2c17a8393056a2ffc1db959928d10bd65f78c5518ea31bc9b587cf28690bbe63c82ef051e00a417c8af9298a3a2c7c38f5704c22ad2177cc7929f60a3c0148e8d2a9253147be428f98f20484014950301d202dc14783cf064e0eac394819b21de1f7436b86dd15f25224a628b6306be0bbca9f82f496c731e4a7d8f7c8d2f1bdc632428f80522d8c147869696c731e45b1802929a72e4ca698e8aaa93031c5f754d5825238c25b1c0c100520484074869798f253ec19383ab0fba1b7c5b194d50d2d2d2e5a587f096c72d8c63cc327016e2e061e3912296c72d8c62a83bb0bb21bdc0148bef064e0eac3ee86df0e8e2e0463c553f8ce61abaa9cd0a927a154ce8e3807b00de120aa83c00f02dd24aea83892aa20b03b4882552d808a08caa88c2a9054a01e48e350578e0a415aa81c025002e038aa5dc2c501c6067c1c5547b877a51ec3ce543b8bb20f0c0d8512f87561b7c2e0873e985b0f0ca1d4327964a30b4a888327005252ea605c41702d644ba193c327185a1d547c782b518ea302c62a4c2d864e54441a98c2d2a055446a8883272a5a544457c4c0ba922302c3ce54bb86aa52eca99552d856a54caa94cb1d0ad62c12a7dd4fb15f1544605b950f874646f2a82c4310909540e575936b162d53fe1db85d507ae427416e54d395f2531615a8ab4a97753645d8547d8d3603bc15353fd8ae213949eac409225d4db67428886a6bf074c0e882a4a2a30824a964fe784224f6403b82a69d4b40bc7f382611d4942b685f83c30bb242b2882c301180e07da851c20d054d3aae14b91dc9d4713942b885bf08121452742d0a91d0a1a6c85f4e85877642bc854943b063a03bc3cd823f0551061e0c381810055329610e807d05450c761de85d929020c740d84c2d8f9e5242613c887181717549b64bd58e565312162c37f0492038c0259538843b0aa415181358cc6495205bcbd5075600a409a80b706a60b1410e8135016e0d4c090802917aa0eac07487dd0dbe2be455a8ac9213616c458e4bd5805204d416280b706a654ca342c5bf22a10bae0078118816f04d417580b7075600a41628685043b3a2c5c987dd05f22be47c38f5704c208745ea4685805204d406082eb016e0eac1a4812101d21f7436f8af929921a5a175c0b70e9e04d405b83ab00520b1434282ea9727031c0648bfe966300440504685824205dc07440b7805204d416280b7074654ca05dc0bb0d0902de05b8029026a0b14175ce8b051f031c55a40b7805204d416280b72a65097eabc80430032038a05bcaeb005204d4147835907922cc45c9824103360f0405b8029026a0b141758f57057a04847c395010bbe097c382879b1f1a1e7437c8c0b194902de0148135058a354c090838b016e038c025804d06121b1c7424b31805230b460a950f0f3a42a4613428f851e2b22162cb3106b20b12742d4ef1799327e35e91050dc5325e41a852e98fb13b42d04c2b87220f624dfc9bf138200aa607c5d9078642bc854935e980f0c0431d830496fb0f3419f420f879a083a162d4d3058a30624cec89f0e950936126838a851f2bac54386f701e24e220d2c3c3295d04d64ce8135051e2b2401482c50756069419347dd8b861cfa162c2b305622fba0d2c39d018e09040d287dd05892d2e8549480933b0a3c1d581350e9e1ce23e3d50304c91e360c5957e851f04d401487c72b160a3ca69878d0052303c12081a50f96301c64f47c78b6e0a3c3c6909b051e1e3401494d3043b0ecc1c983b9043a1fc23c6c02929a60e4c616950f0f3e1fcc1dcc3b707b10a3e01482d5051e31f460c8bef0742031c3c69490851f2b241d1813500522674607958b073a0ac412082c5057a06945be8c0f04820ee43cd41a5873a1e743e381a5051e098a162c39d06060c140eb815b0589267656483a3026a0e8419380c705620904a48879d0f461f2413181d706061f7615e83c10f350a1e1dc90a90fba0a1c3cd42c5ab360692147c15b2a5106be2ef81c2826b0a3c36f81af00520b541628327133a031c1ce8b1d026a51f24cec2c501ea2c5a3c6d58302690c9e0148ab4858b30645ea8c2b0726534c1db953e852743241ec428f835e1b1c0148c972b1e2d2c063839d05aa04d4a488b24826b0f0412082b10f3a1e8c3cf83dd0f961e6c3c687c90fe60a4c14781cd026a0994131869f0d3a017c315803303c21ebc08e8205058a0c9c4ce8758969700a436381af2b1e325c07a8b4a992f2fbc6078bd50726534c1d983d918d3432496a4c07878203d49fe4be9892e4c0a5cfc5bf09452df61648c68969753bc64f46998bbe062c0e143118792428a10ed0a9270a301a0d7c3a32aca06bc5f48b4b0dbe0e8c014874f02ee0f941e2812101d20f0412082b1073a031c746821d0622)) (q (ReplayFast.packedGroup 6 0x22a8dcc6552371078e02081e2accf53e484c53fb876e17449fd83b8accb16442f456639006101ab30c5bf0a29460e8c18406aa0f006ca83473b8ea21cea85bc5b90ade42dab2fc39528f2457c423884d216a1dc4aa7871107ad59761d3874f02ed596e32d843499f30e3c67c56598b8e15942f153dba71a1b4c9ed56578732069a0dac3c3036957be37a8534ab7b0f048af51a180ce46825f8c39317e156661dd95eea70b0f049c2462f807a18ba277c2d309dd4c8e03f9322a9070e141b98270820b01dc0825395a6be4e5244ac5d111294dce1de9372a3a70ef48e94f5b82f23d6a785c0771e1549a61f69268a55f0e74957441188220b2c01551618726566281dc19d2b79409e1d99482a02f172c8b085e28877150c21d4ef19caa115c7334eeda02e3bb477f82811de1405e813903b202d59561cf8730aca70e740d44bf1873a2fc2b28c019001e03aab27c393076e5666acc81a8ac7b18d4b1e564d8a162e7aaffc0f12bfd440e8819166aa1703c4a85564b846619f221dc07f087528b600c800f01c528a65168a2921f62822b24c6690c35591e2e6879d215e04ac0d9561b809e1072a6ad13b0aa1389ea6a961b0266389a715c12b026638aab22c5990b161462b21c5cb27a1039e010801301cd59066a8963f826632c2b1bc1cf2c6d07c61d4826d03e209c25f8c3a117e147262b689fa859713a416542cd859a4722a42c39d290958f6027841eac771c0c2ad5639872606a2b1bc1d304d90ee61ca83b8ac6b4c54253563382f2155ab18c6330c6e0c0ab17c635083d58b61ac8754ac5742c46155629876e0a4ab13cb1f0abe2c8ab12d1150e61588e2b2856916f50bc61d482f0ac4324bc15a8936abeb0eaca13873ea2bf172c8af4e31abea38c2772c5c3094522c617b8ee48467073c11948adac4222c415788acac430ad4159894a991b15b4646561d88e604fa06ec0dd00553b968a5961c85970b2c772561f83260562b0ec2f90a35586e09594d4a3931b648e4561982d60282b0bcfef0a2e0bfc28a561587520c12b08c09f027d08ce0e882329c43584409281291c41584e03a80470149584673f812f1c4d5356a6a8eca8f5317343d481b0ac1f0ed4859560d8aca15a458d560b808e5452a53c2f3294d5826548834f152557f62a281beabeb04c40998e20a98f0dfc1b883089c63531c7184b8980ee01e4abf4a1d943a2e227bbc075027d2e5e141827f1eed29962b4856d14c92e265cb95fd1711409e141827f204d2876afa8a1ca0770a3481d56078c1617fc37156058ad22a0a149c3950526553a594ca0916520acc5935603a8da0e5486e5601ac022ccc1598a0aac030abc15a8a0cabff0efc4d355fd8562288a5b7c56916dd57ee2b48af4abf3159455955f7855e2a32a09c5cd076a504a50fc2b31519287650e8a1eabeb0ad41598b82abe70acc15a8aa2a96b0064a5a4a1d855e28725ffd0a9215e090c1e58bfeabe3006c0078174abdf174c0be81b4a1b750d486d8c2aa3db3fbc8f684a689bf137c2ad55ed8f3e51ac060826e85d31b4417454e9857e576a194c38b06520a8a651d4e915d5313e31d86e4989b31346518c4e989b1b3c6265215806a4852af5c08d0f62077aaf4c0770321579e0138194966301bc598811685d7004417555e58022003c08b55e3864e559a5d7c04701411dfe37b8bae85af42a441b4287850e4e8a0d5c2d70efe06aa89fc3a5078e44faa60c3c12981488e2ef9222abc30f2c8a84c4d8d9a313280cc28d2031577e1e895a0abbb0e54399428787360a1a360c6650d81576e12083970ec148a63059228a3ef0f2c10483c30bb251fc8fb833eabb30eb40bb55a1ab422b6a3fac2bf076231bc3fa8320a34b4694a5755d7875a0e2aab2c3992ac943d687a87f306a20f6aaeac1651e29574e31c86e8aa6319e4a984ee187323b84a3442e987320ba463c41158046007408a55d18042006c08c55cf8b7e168424f851a99471b4465155cd857e0a72ae5c2c50e7157261eb95c7a13a4ee2ae2c2090796557a173c2bf05cd570e10483cb220d43b61db90ec89df13bc36255c19f1e56fe0958edaab7b1cac169838aab7742bc8548bfeab730e3cad453cb878a4f2a143c2bf050d526e1cc949b2b5156de1598f8eaa7b0acc1c9953c8d5b19ec35655838726560aadacc7922064e32ad9c3a111322284a50c29b294156c60e781d1046956be30086a885d3059417441e783ce038413755ad879256ae1d283e6850f1bdc14355a9876e33e2ad3c7f12b4b42a49d2487988a2195443c55a38cf61ad2ad0c35115f1567e11f81fd05450f961e2835707c9567644c9480ab27196c30d4699879a1a623bfc2df05b21dfc13142d7872e0b5aac7c3c92245562e077817926ba0dfca3f5583876e559687a87f319f30d441eb429b874233e205dc29b017555261ab80aa85af1e743d1879b0f920b5a1b4c37107c50b5e1b482d704c50c8e1de86fd06464dbaa9fc2110545540e167838aa9a71a6c41b54c5848643ac136804d297718dc0fc5151a15e42a4607837f17fd44fe1218c6511321eac5ff510b8f4e224c8845101a1be43e49d250cba15e42a40d885270e8d3f9e9ea859922d93b863d3889321bd33e63cf90b521960b8c96a4c27984e437a63cc3990b6205940d34c6f87620f5a632c3a10b6e1e7c8804bff878644fa5c9c6cf29dd) (q (ReplayFast.packedGroup 6 0x21c26ecc71b19a1351e38a8cd29a6f1c7c38285451bd5348e394870d2d5e3754284960692cf259c6e396a3136619cc6e64d1f805e04bc0454967812208ec0488cbb1a3e372422381cf0c6e19cc6d68d970e5a0e1c395837d0c36348c1528dd1050219ec4b34d238d56376268fc72d0e56073c1fb89b31b9a18dcac949b3812219b411d449d893a100a4c4c7110e2e383c6ff88718a121b8a2a7c45f26351436048823b0ce6073c1c1837d067a024411d863702e61cb439596a30c3608ec2ca859b07ee156c1c1837d067a19ec28688710a9e334c6fc84471bd1153e2a78317063e34da438ccb51b36111c6cc454f8dea2622286c5950b360fdc2ad838306fa0cf44c189b30dfa375c6d483151a8d08061008cc51bd6111c6ee4201840232f42288dda8403110c22e8cc082e71cacab74091844208ac048843f02e608042a793630a1a0e0c1be833d0b2a166c2a987048a1b46bc286921d0896486c6e4450dad420e0c1be833d1a46111469c8d991b8e1cac394871b0e061c146f385ff0a3a1b8c438850d1a3d348eb50838306fa0cf439587291b92366c69d87050a3a21c4691871b0e0637dc2ff92658a1a1b8a915d22b1bae1c6c70e522b8e2a5a5a90dc71b1bed35162308d609a7f1c546e3454f82e608ac6ab87151ae10806048843f0402153c69ec54326b53046b4c82028a9f08ac048843f040221dc0b982030402024421f822b10ee5a640b94201845602440b9854f0402357a2a7c43f008e212498a917d0a16153a424c44b08ae376a2a7c43f008e0e1c1ba83830c7a107490e8305271e07ea101d6951b9508062278d6083ff18ec37141ed897230420b9c22f1ac902461178173012207fc6f6409182e608bcb55811d045637341108d9f1b7607b469f918100da4d1492291b9244a09dc18680910a3a48ac70641ff845e088411581731b765aac08e8dcd1b3e07b4b5c8d3e83db1cb40349285062a489432081ff2d2638320b9d6ab2302047411582210e5a0df41c19673289a216c88c8173067a07b432492a70a9e080c39585950b3634dc67b8d3d00de08046a388491a76154c036870b244a197c6a148498e5a16741c485950b1a073c1fb86650d825a8c31d8d391a825a7c6a242019a7a16542cd86ef062e49942aa82011a760a047758d428a9f4a9c324854f1a6e33dc4248d47062e49141008d3b050211cc99b8d42909346bc69d806d268a46e491282770a3a48ac6a1454f8c921cb4101c069250a486c10192251ba2375c13b96a682e7088411596ab2ce6513442d91190a9e190432481732d41153e110822b2d5659cc08e872b109207b4102830d01225a6c332854f0e155a6e8c0811d244a0814186820304ee1c14396851d085a5a6a048d6ab230208ac0488dd72d72372493ec6fd23710246b55811d012235c20f6c2211a9d05ce1c1837d044208ac93e833f07ee011c396872b0b1a166c0e796a30c36366431d81ed1b4e3b7468b915502a2150c0b9527d87ee1cb42ce83890b2a16340e78665235e1b04b518d9d0c7636646d1969f1b4d2126424843d24f95a6eb538df2a4fb0884b584849844208ac424927d2d3601b4b5ac7151bf15ac66af806d1a9d49f66e4806d1b2d2126110822b2d6249f4b5a8848ad730df4115927d045e0dd42ca858d0d6a0f8cb5bc5eb0e115ad693e96b52d5e375ab5ad27d062e1c7c70356b184425aac08e96b10402353ab58c22104565aacb39872d04ee5ac46d482811c365ace33086a8ad6308ac93e96af8e2a1c4c6e55673823a59cc6ca527d88e649f2b56cdad0e2a3712b39cdad1e3634d438a8dc50e3e36dc8d785451b6a59cc38256ab845608bc39487fd2d5636ec6d6871b1b8618ec38a8dc50e3e36dc90e8db12242188c27984050a1a00fc68c56ab845e08841158859289a3592b54c5ff0e015a9e32f86a8ad471cb439581cf07ea18f430d569f8c4e13d424b8400ad2709dc354544d8e5a16741c485950b1a073ca2683f728aa18f43609692a8ab5a7c6cb94551b8d5a7e1fb872d0b3a1cac1c485950b1a073cb4f86c10c361984b5196a58e2a37a2b51d2a30e2a386ab4fc63b2d3e192438d8da6ad3f2154b4ec71b1c2d5136a26969d2d3e5a8632386491b355a7e42a92e11bc55a76396872b039e0fd431e861b0cbe5a4ab4dc7151b515a4eb4996998e3e1c4c6eb5693ad26372c6eb921d2d2f1c346ea56938e365a4cb4ac7151c0d5a4e90e87151c395136a268dc91be64a8c38d871f1bb637dc90e8deaa89b5a4c6e8871b1c3251346f2921d0e3e380ab49c647254619bc310969110223662b48c8111b2e369c38f921d1b395a3e6a78d53254e33ea683cd9d1b6e4a9c683568d8c4618846f35439892e18a4a1c84dc8e770e9c39d568b80da4aeab44c25b03bd0196032827f25755a1e039804704420292b42c639216d5a0e22084970c5210ac0008402ad03196c33e52bb8c924aea09cc045027126762ec83c122d61a843d6899cacbf0edc2d4965eacff15a42d29478acfb1fcc3fb967b8f3e42d43f783eb87d64b52637c34f18dd59e62ee83c9037d59de01a86290809460e3189182aaf30884abc55eb84b657aa147c2f9051d485e01a8647242e4b82b3ac071251959ce1869244a0cb419482e845520e54196224844120c959c6b318868acdf24d449b834b126559b603780a2acd700cc045566980be) (ReplayFast.packedGroup 6 0x1f6c45888491bd922c604881ed0fb6011ca5d87c5109238620f6d1d700de1f140388073003e10fc048872d070e1cac1be8383039e0a8c90d8849116234146cd8d3b1b6a37b413f8637219e186c1a38df90cae0c7c0f68df29163475c94587c5243621246ea807100e601bc00f843f01221cb439585950b1a166c0e78e1926a218dc30d8d031a7222c45a34d398bfe433c8bc4b478bfe21241be8387054616540e1843f0706166c19e84411bbe34e46d890cf0cae156c5a3528b887e0244054521b887e02447f7914b242f340c0545201896a04ac5204d03870e0dd49c74c1386fa0e0c1a3859503862d1c6998d4319ee09fc25e8b9a968f2d1c67f8d032402343a5a3cb471b2e36a46d2852d06320a0c6094b47968e374470d92018a5a3d6a8ebc047087e024405351af9bda38662208dde9bbb11842248dec9bab375422a84411bd537566ed84491bb91f1621f87c51baa02440238075014d1f163e28dcb08ca377c4c1cdcb039e18f44328d9f0122260c7f74e078e2a1c346e392991bcd37661fb872d0b3a0e242ca858d039e379431e93150d82142470d870d1c3137560e787c5197a18f42ca83f70b1a1cb42ce83890d82334c6e58cc9087e4c542308cc50a1237363868cd08f8b115c6e647b9999e32d41c3837d054a1ee465c420783921adc18f85fd0f8a081a6e6cd651b97073c31b92848f730a045ca442d8e5619943dc4091812210b410f8223039e219431d8d651ada1c6c6ab4d47a436375438c8dca9a47199c6e496b51bd902460488d5e931300d47f248658e5a1cac1fb9648907b5a746e746cb9b8e377c38d8de6825b21943658692812304b40488989197a20f421682231992191c10f8cbb0e561ca4691871b19a2313c37182ff09e64ba46564d23885a088c048812d1992087c65d863b1bb13386331872d096a1aa414f8caa931310b41118091025a332410f8cbb2d46199c6a3483d885a088c048812d1992108c8cb412d889a10b4111812d0e5a1cac41e86410ca219347088e0d0e0608243544807900e10a241ec42d0446087c0968dcd00c220f431d863d1c1e377c388803519c120f62168223043e04b46e68061107a377c01a89891c1e1c44670ce11240214749ab4989806a10b4111872b0e521b8c279808d0eea4464b3b8e0a907b10b4111821f1b9a1cac39496a30cce2624708412d885a04b4b518667107a1c6c38f87151c0e46bc70e483d885a04b4b518667043e348c6eb412d88a6191c030842d043e4a2c41e8dad1b8e375467081eb03ca4b8401a885b10be44643bd944b01161254090812d024e33948eb8d02907b485c41e544d8a8a4802670c72b0e52313a41ec4530c8e513441e8ce0a89b203c42f88551bc520f628e842d08a620f469c96a50e56199c19d870a907b1474395883d253e37a2945c42d043e485c38d8dc6a42f114c0309216a4031cac94f4c2f985e367494c8da722ee1c346d451778e565132617c3f70e5a16741c485950b1a073c3898da90d8218ec6174caf8b2a0fd40e7863d0b1a1cb42ce83890d8236a494c870d1b4d30be38c8da6885b10b46a7454f8e5a1aa2216d28b10b20474048842d0a9e32e4617929919a21c3438c8cd3198a45dc1868337240232ba8bbc72b28ca43fc6609177199d4a2e048842d0a9e30bc324872d0b3a0e242ca858d039e4a2c65e83f50c7a4a6466886210e1a19bc66986c1232d55be2308cc4a51702442a78c2f0c924a2c6688719198a1cac3868cd325c21114660944d8cca1504380528ba53210b2702c63d07ea1cb42ce83890b2a16340e7928b0c4237dc70286c10e2638722a7c54f023a21646178649085a4a64a26928aa8a71c347ea544d8c3e188470b528b88ca19ba2a7cc2f08ca10b439587292516153c6b64daf8e5a5aca2a7cc2f1b5e354c02f945310be1dec9128649040a0c34386854f2899514eb469452a89b1cac6f490ff1bc94a663958729251536be6d78d52a52f01ec08c4daf80be30bc324842d244a4a5c0998daf05f20bdc70c8d290c4200c491ac66f253259a26d7c05f244a18f41fa8649040a0c34396859d071216542c681cf1b5e386c3608df3011e1dcc8c09235237136be02f92250e561ca43868daea52f30bc216864900be0814b51865f252e4d8c9a353abaa0238c29b1c6490e561ca43b9877b2302217c8dc866f0df218849458e1ca52f5a8c32f86610e561ca46fc870d1bee4a2e17c8c4e9b5f313c70c4c519b3e36ec396838706fa0a8c68486a91dd230ce3308dec985f10b41168d649307093cb51805f1b76198470689678266473a216c42d012208ea216c6730859232e570834f15dd14366178c51069a30ca216c1cf0c6e4a144c189670a1a0244396872b2d46186c2168ddb006a11646cd8db502f21cac6d786ef0e021c0c0c5830d2516232ca408ebf8bb24eaa6d7cd9b00be37e48df87c30ef636ba216c42d088e19ec47749b3a52e46e2216c72b1b3219542168de90e021c0c28e8545061a0804922922f19c110b66cc8655237e1f0c40780610dea113421649839366259c2868091039e332431b86732d4632f41fe9285198232d4396872b0c36260c6698ebf04024c6e2a287009d7f1954036872b0e023afc3814983996a0df41c186ef062e0cfc98d867b13054c6e2208cc0a50b1cb439583f72b25486e38f871b1c0946be31e872b0e52))))) (q (q (q (ReplayFast.packedGroup 6 0xa944dc8d6b1c4e354c67d8283147d10ce0fa96a301221f6c21985430596454a4dcc9b9086604624dcc595296e50aa10ac1f52d4601541fa8595039e19a410a8079177650aa365c09103ea3fbc15c859d0b1a12a406c80df2d4601541fa85950b36073c23586cb10aa26e433380790ab62eeea18811693730e1c2ca837d054a0464abd811a90af16a4ade48558cbe156ca188077238d1b2e0fa82b908d602447f7859d0b1a12a406c81ed042a357c6a78d531dd233ea10ac1f52d4618f41fa80910e5a0e1c395859506fa166c8da86670552156c03e9153030a085215cd14b0ae24c7a0facbc11b9635940e78bc110ae219431d80910572372c0fa80851a7607b4365849710aa370c5d9870d090e45dc6e24855931220143be93468d97073c5e0885710ca18ec6e586cb1782215c048927f066a215242bc2b91782372c0fa81ed1372187c5dd8db11b32017c5e1885704ee36bc6f24bbb857207b40fa8bc11b9626e44c4911910b6518c61794549373377c6dd8d9f006a18a424b813312772eec20142b99782372c0fa81ed1bc6382c01a86230572368c6df883d8c9204cc91a42b9839e1cac3968bc107ee24ec70a86610c3618ec70b81f51bc600d46e58e0b03da0244977885304ee36fc686813300b6022c3bb87d505721c341e88fd5256620f249dcbc11b96382c0e7893b1b46219431d8e170e323804040866922561504a29493b9bc62f046e58e0b0c4607d40f6805f10ae36fa3e2d13d1b4507d669d81f503da1cb41c3872b06ea073c3e286371b96376c66093511be209c424b8c071be624ec4dc8bbe980f1aac6fd47c58f8a2f025dfc4b91a091f165df8c07199a32b43e28e011a2f1c6470b4cad808e02446564ccb863e35c2603ce0b177f301c6b28d5b008e02445df8cad80ea332a5dfccad177e073c432863b1ad92efe0e78cad10ca18ec2cd858d0a2a125c69d8bbf09ea35825dfc091177d32b624b83f71a7607b4048872d0e56073c35786610c3618ec6568da71a2e1c646ce4d179b4e01d42c6859b08e64a3468b851b1e81332e23980a6995b1924330861f0e5a19bc42d91191fca0004b4992ba980f546c1fb872d0e56073c6648ccf0cc2186c31d8bcb99a21c3438c8cd322ee33125e2cdc906fa0e0c32c865d1bf245fc6cd4bc380be4aea5e0c1f51abd2eee3ff9668974f198c35449b9808e04dc8e5493b98fe26e45e1493980ce12d497141f583ea356a42ace071bd107fe8c0811d24fa49120facd3b03da0244396872b039e07fc0fa8637180d07d60ff81f5007e056c69d81ed012216342cd88550c76146c49c8fe5221a466a49cce0f092e13ec5df485583fe18a40fa803f03da2154323866f10b644647f2485583fe18a40fa803f1a76108c0f680910e5a0e1c3958375092e2ecc49d840309061ff4400804710ce07dc12792631c1a46d41388c511e7e367a0ffc1ff0f8a07d40ad81ff2a1a108c0f680911c2e13ec5db8481127211fa0ffc1f510aa07fc5d38e170c5a13ec705893919952e9e0fa885503fe191c0f694f11c2d07fe395872903fd21560fa815b1a7607b4048858d0b36146c42a8ba70ae215bc5d98bbb09862ed25d3c1ed01222e9c5e086f5177215d45e584c317892f0637a8bc0974f382c7fc8fd490ab13cc32392e883eb024442a93270b3616345d3851509e634ec0f6872b195a34940fa8497176610042b891191782216c37a919b1c224af435741f581224c9c6568d2509e607b43968d2922f20bdc2ff81f51c16093c6df92e710b6216442e911923021f54202840100024ad49718e15098a4a443544d2981224c9c70b8cad1b9e1c6c7054d258c4618b47074cad89e602449938cad1a4a332c3168e169a4b07b4048847d1529332e0f68ccd1b7e018401a924b0266332a656c63703da0244396872b039e301e24b8bb312762f0e338861a893b00ec24e4ba7812221549938ba7092e2f0c60389398c6e07b4048872d0e56073c70b8dbf1272186c32e86571b4625064088e14927324e44a0847d09ea3802603c0910c6e4c9c0f6872d0e561ca40e78e17199a36fc3168061006a04cc0458775223210146c58e150cae186c36689489787125c99a8091264e373cb4e8e0a974f024469d8a9690ab34ec0488cad10aa2e9c5df80910e522f0c94c918e90ab32b469d81ed012216342cd84f30a36543460388551a4932b624b8d26980f2ecc2b88bc11ff21bd469648558c8e188c0f68d27092e3b0442a4ba79a762e9c39587290dc6108c0f680910e5a1cac1ba87290706073c695830523ae07e400b8047009a186c656848319ae467432b8d28974f02441ba858d0e520e0c2cd863b180e349c695851b092e2efc5e186d3174d486e03092aa99bb1cac3338cdca3af2ef45db86d317491f1631d87c4a2ff0cfc8bf517980a24c22867c70f1b85386670b8e010e1e3f523e2c0910e561ca499387c491630a045cc47c5aa1a1b8a0f6c43f03da22c48a587c5168f11342208cbc8f8b07b421f88b122961f1466084591bb522c645881ed0f8a02441c383750b2a0df469d8fef2d46197432b8b47271e0a94a80811b1abe0e1c1be82a5089a333c65c8cb519560a049004d3b8b3a16342514d399a0633042318dea9a0711342248cc4968f02442ce858d168e3fbc2524b47870e0dd413848b19aca1f148cb81ed8f8a024402381ed2976) (ReplayFast.packedGroup 6 0x344c4e988d11a2e2702468c9d311a20fd468b89d713be356c7d78d5913cb179c2f290d293af23444e98c5f0aea33dc44c89d713ca18341fb861707ea1c0437a88370966416a68bc72f0c0a185c27986e307ea1b347d54c5f8ae624324e9c9d3098623ea4e9c9d31a2d27361d183e6937b23bc4688cad18be26f44e085b7139a211c4e9c3f50f3e51ac06084a711e927362ae85e313a617242b889cc937b23442ba8d07137927064ef89c10b7e50a262fccad11de317c68bc8471a2623442ae85b7121a178c2e488fa93a7274c2f14d139a0e23d2468c3f707ea11fc33d88d09a1f0edc1eb4d078b7650a24e9c5c90b8e274a67bc3a10f3e42d4669d12728d532be47d84c311e932b624c84972a49317e3cf90b528de13ec96a4c518d8e056ca84431789660c5a203c4fb080d30be02194d6978718acaf5432f865e4b025e0c07325192eae02e8baa977f018401991a6975700cc0464a6b9c563e0a50bc49922e91276314849c8eef1ddc7df844b1f6126e64dc8f310a4e3eea4dcc5250a463cda27cc4f91e1e13d478a44f989f213dc7d549838a2e4ebc28c48558c565a2241fd14b01be3fba3bbc46108923eca39dc5b90bd50c5e220923117d1085631292e6840719542268133236507fe020840483eb16f439d41ed80aa0244a21932c812307d40488fef00aa08540f684792296029c054806f01be04f20f6c20303da1c140fa96a30406197c18b866d01221f6c3599361177507b60fa96a30406199c32f866503fe0c5c10a81ed0b2a166c2a986ff0eed1ee6700871f1b9d1dde3bb8dad1b2e37244088dd08eef1c7c38d8d371b6e5a4470142b9874243749cb4203862e07fcb4c8317040607fe0ff821503ea18f4048858d0b360fa415c46c188de1a0a208cdf31c36148c70143899b6a37142918db683ff07d431e8215231207fc70081f50c7a0c5c0ff872b0e521b8c68b4317842a07d418b847b1ac90c5e0fa914b042a024490b8fee842b07fc0fa821508220c5c4c18df0862f08540ff8df1039e07d431e8865062e32bc0fa96a30cc202443ed8411039e18f441f859507ea1634396859d07121b0418b82f9042a07fc3208fef049e0ff40f6805f0eee022c3bd885f1c0a19bc23586211bb2473c6e14317842a07d4b51863d07ea0244396859d071216541be858d0706073c42a8cc1197621943608661196a0cfc66983170f71215610a81f52d46215432e86691a45215641f821503fe02440fa8fef049e5a8c6f88dbf1b46198402f91cf1c2908560fa96a3042a1cb41fa872b0c7a46d442a49419c361c546e8441183fe333210ac1ff1b7e07d4b51821503fe104432b8e0a882307fc6d181ff03da250210ac21503fe07b420889411b7d20fe0ff81331b7d10460ff8da2842b07fc10a8da303ea5a8c32f81ff0eee354c0f68133082259a23bbc1f50c7a02440188fd51a4e1c548bc8dce882307d4b51865f01223fbc12781ed0ee61ddc08e91810faa49148dc82bb069e1be49b18dd6842b07d4b51865f01221f6c669871519760be46e641ff83ea5a8c10a8bc3082226e466081f503da5a8c10a8bc30822332430f8641084620fc65a8bbf0cbe19bc66981ff10b120fe5e181f50c7a0fd4396872b2b2d10465e1809103ea3fbc1c3837504e25a8c0f68c51195a198c61784111a0a37b46da8d9b0c3e0192208ccad012207d47f7838706ea09c461796a30cbe198c5e1864103da104425a8cff1a1e3424036861f0cde20fc42c8cf7023a460495c92371a0d10460fa96a3195a197c33180911fde0e1c1ba827118a22f0c3ed805507ea07b42ca837d0e520e0c2cd81cf185e1ad450b80df01aa452c98f90b908f2025420886ed0aa2064c3aa8353067d285e7f4837d070e0a8c2ca83830b36070c2ad8347178211e462f8bab1a264804095827f142e29ac0be8d329a2733fc67b831f1a1d317e1be8383068e36dc6ca8dc51a6a148c18f8c5e995b2f0c3574c2f812207d402a8c2e98a302440fa8fef08de584c06f914a985f01bc603c13701412f0e04881f51fde0e1c1ba8271042a5a8c32081ed1b96195c32e8bbf08f63d0c06f80a89783322462b956b16cd2efe6608cb9199e32d433f84b30502493c8dd4bbb8b2a1634b5b4215842a07d4b518bbb012207d47f7838706ea09c4b5181ed0b2a166c5df86570cb2197433885512296037c5e08a6319121bd40998dc497830e1c1be82a5144a2e6409986a11b812efe04881f51fde0e1c1ba827101820214b5181ed0e52121435786a7176a2e645de85b7074206a44b3c7cf270910ce02f8966857345e428c421583ea5a8c5df8663086611dc32080911fde07b42ce859506fa163435382150aea4c7c25480df2a02046c628861f0cde216408e968e842b07d42198215253607d4b518bbf0cc610cc23b81ed263e142c15c4bbf83ea10cc23b86ae886707d4b5184331777372c4dcc6610d5d1b2e3a9857a886707d4b5181ed08661b2c42ac65d0d5d1b2e6b58d5f1a9e20446a9443383ea4c542ce914b2c9a5a8c0f686570cc60ae66b28d4f1a26354c30f80311079085604281f52d4602447f7805507ea07b42ce85950b1a166c0e782b90952037c06c86cb262a10cc10a88551c4e289210ac1f5057202447f7859d0b1a12a406c86cb262a1424b2690b701be0214b5182150cb21aba10ac1f52d4607b41c3837d042a)) (q (ReplayFast.packedGroup 6 0xdf411886ab0ce619e4152826d0c3626bc22689a912a22594681c6a11c2a37024d7ccb51972333c6938ccc882335d43558d751366357c5ce8231070e0df415280170b3616542a8872d0e5619cc33c8d030c3626bc4d489650d4210425cec59b0b2a1544048838706ea0df435582a504da0e245ce8d9d1b52369422484b30a4632221c4c59b0b2a15446db83891b8211242598c88973b2e3c70a828117322e6c2128b9c9c2b02446c7825b1c292e3e5c78b8b084a2e426f9cd9b012236141c3837506fa36d435582a51be609b46f890c98502096c5c149b38b2a166c0b990ab066e154c6af8017215614740b9830d0cb21cb439589b32192195403692450f86203c21790dd04620d5c5a387090c6a15bc30d8015083d437697d86ab0882434e2598de4a19311342208cb51b3208c493550b1888236c24d9c9b31a9d42ae39590658cb21c02831c5950b361e5466e855aa03f1bdc5f14ba38e560df41c1833f067a196498d463381221cac1ba8729070618cc80f873497432e841a78ba2a0b70df41c186ef22fd41661da83930b5606a43cf96472a2540d6272856f0a2940668ab90b129812e2600b827104da02d489940b7802e0f2c12182c90f4a43340cf9483016e00ac5c4953ea0170dfc1b88300a00701547f7925b20053db612c931c81bb005c06b80dc827304e40b64f1995263bce1a88a8e9d7b005ca2c81ee9c23004c9034d07a70a42ac8b54caf86a223d24edc3492bc124362b2915e91a314b47d848a9856a30aa1fcc5ab07eb51e442290a927a500961c98c6e803f0b246074017915232bc48683f5003e009446883f9022e005a468c9db098a341c4684d6d8b5651e2454c3f5115123d62d588f49a2f0d244774b97821e0f3c89849c58972405a4a4c3cf26c924863b883cb1a160d248a84915a82647ac1419016920b177c4d548fb814e050247ad479109a1dc4477c3931a1d005e00b88fa918303bc46048bd878a22f2474cef32032410a462c3c7220d23065cb8f6c917b0d4c97f460d8d9a59521fbc0c71d31005e00b860d07ed22d62e59418915f02446c38d8109ea36423b4c7690e650fde00b83f71da2185e25c8fb68c2703ccac0460d896a12cc76b460588fa029a2f3d0f922cd005e70888f5195e24342f387530c2618344778caf121a22d42dc88e90bce005c01280eb118232bc48687531292181430b80ab0d6a47ec3718e31118a22bc45e80d10d221b3475e48c1995e24343a989490c1a18140a080ab11821ad245ac8e9195e24342f3875312921574309860d0c0a005c01294730bde1aa42ed9371273e02ac1d180eb06921ad445a8141118311f468b48b5803e009408b9171118223149f688b491df4e7c35448e9995e24342f387530c2618341d3900a8bcf23a447783f5995e243448a83f50bce35b448243f5995e243448a89490aea562421f8caf02420fd47d78f19007e50e47eb4915995e24343a68914920b17bc1fb85e712423ef2468c8d1138923be4548caf121a0e4c4a4869b11ea133ca3488ef0f3a15cc4825033821e1a62482d0a9106e2412657ce11195d407e93283008f770e8c3dd500ba6e21aa2708ce1112293fe612d91109fd703bc85649ab821e26aa7b7c79f2ca53d061d983d89e630e7412e81a89e3b02441c3837504d93c3e39e83d69d834e044234ea78b7e146a72ac0912015394e117867c9c57069c3cf87f31a1d38462e19428905731e441584fe9c1f090407f93e69c0f13e47884e058b8237ee3a793f49bbf1d3c41c4dd9a192342a6e8c359015537361db8dcc8f770d4c3dd4daf874636ba223c4471c75373e7198f91088e3e4a6e6c38f2b4e56a26e5c6f521ee52026ddd471274136be1648353060935661d68738922b234448a4d3b8782405a656c3c52b5526de1da92ae929326dc6ac867b0be21d344688948936f32b42f8874d136d0fee11781f887f316f439483f907f634ea6d3c5db0aa135b62de89b69a77066c69d4d598be21d34a618cad136f23444db4d3793723cca699c5db0aa534b61e4932e9a5340d47f582611d4d344e1e39194995b344c22483f5195a0fdc7d04d17846219f2689cd1307ee0fd46968d371a5208a46998d59203e419469486ab1a2e4184693c4b30cfe349a6b0c25905e935662208d369a7717742d04d278c9a349a69bc3f71f6134b61fb8d2d1f6134ce22090329a5b10fc30686050cfa0fd4694c44b0882417a68bc44120c5344e68b8d129a4b01048c14d239f463ec42238e389a270fdc1fa8d131caa110472f4d1387ee0fd4226845920b1276e46889da93570f3c85c49218bba26ac49084b513cb12cc85645e787ee279468985e708823572689c3f70882357a2f3cd2313ca0fe41fd8cad0bca179c2d04cad87ee344a4f2c3f707ea356c7d78fa11ab211244f28fa291a3234421f860d0c0a3494656867c9a2711542208fb0995b23446928d2307ee0fd43558d2908b232b42208fb51c6e3e047db8629045e3c74020825b1a265a22694cd2507ee0fd47d08f7f1f523e9c22684b30c9a19fc71a82291ede349e0368281247e4892692c3f707ea34947d0844b1f49349622084571f65348e1fb83f51f5e11047de4d1788c60fdc1fa8c5e9a2752fc9314c5f88aa112472949df87520794aa890d693af440ca1a49d3839607343b049c1a1524e124dec3cf037d234647789bd11a2) (q (ReplayFast.packedGroup 6 0x33d41728cd690ef367c2258d9a900718fc3bb476384b6377470047278092029a31fd2c70d5d08de78e81c7012218fc40187631b1236346598d8508ca187c9738b8b0d5e216411b918112721c9c67e4763812221dc8cb8625171608dc43d885b10b245248c08763000200cc66092b525c63384667487d8c8e4ce243dc21526721bcc66e8df890ef382c6648ded026618ac432c44d177d200e04887c50266200c6c68e0b19ce37c2401c7c50266024412d8d891b0a119430f944f25cd1c9e3968663053e1aa231fc1ff038e35d4048863f0f8a1c9c6c4825b1c151f160488cb304b63332393cd75038e07fc31f809108ca1c9c6c68625006620f43e2472788ca024430f825b227a35dc03286af266e33f231fc63f266e1aba31fc63f1e3a1c9c89e8cab01220e1c1be8237054648e465a472788ca04cc51986af266e04fa31fc63f01221cb46c48e0b199218ac099803303be1ecc3db88670faa1dec15d82b707a209dc393849524c65acc7064727809e3c7420d872726823422393c0911b1200cc099805b04fe022c6cf8463111637fc2b787088c7f3c742ce858d09521b2c31f8e0b199233bc24d8133146a33b4357463f8d9616342ce84a91e3a024431f8ccd1952126c3938b8d12a618e443282368c7f1194099863e8e4f1b2c098863f08ca2f2a365c0910e4e1b2c6c6472784b60964679463f8d5e33b451944338122352a17dc033107907fe6ad858d0b3a128c0e3809103fe0bec31f8433002e1c9c048872d0e56125c22b820713461abc6c8861b0cbe1c346c94727802e02441c3837504da1cb43958d8904b6125c5f9895308821abc619861a8867005c2c6859d094602441c3837504da1cb439586410c3610cc6c4825b092e254a219c457092e268a17dc1c703fe16342ce84a301220e1c1ba826d08660bec322864908ae125c5f9825b1b2633746bb44338d8e02441c3837504da071c1a4859506fa362412d849717e6110422a86af0e4e37b434d933710fa42e485490bf16710bee22b8629040e125c04887290cde4b7442d803f2232345420082fb09e61b9a103c6290082096ca1e41ff81221ca46c68e0b008218c422b820708664b8442d9119229207fc0f084f328c110ce32286491faa33746d14207802e382c048872d0e5618fc70b82070c82192430d81d11b45081e0488d8d0c620104970885b223245240ff86d103c1071e00b8d7501221cb41c3859d0e560dd42c6820703a219741138cdd0c36483c30e86350d5609b42518433038e200c6ad8d690122352c12d849717e5200e03c858d0b3a128c43b8de310f64844401849b19d121ee5a3913d1bb521de2c6859d0946110422c8877199a21ec6f8487780f2125c401913d1981200e048858d0b364a34908851b080e096c365c25d19bd101e048838306ea0c243948bfb180246445ed41c7812235ec6e08dbf1b62370c6e281c7008219fc24b83ed0c961adc411880317d2101c22c8d19178232e2219c0171aea081c32e858d0b3a1cac39681d10c3618d425186ab227a10cc6e08db5216236fc6d884b3092e31fa219c017040e19741138d75070e1aac1be82a9043201cc89e90630f2a16540e1809106ea09b4395872d03a2186c31a8433027e1b2c50e4433870e0df41548dd508232cac5cc8d071769081e6ba84110d56196c2ce858d0b36081c2199253241e145425188771b6e36fc6d88dc3092e115427a8c8090ef494c3c58851870e0df4152809106ea09b44288877115e115422c8cc4915f2e2c457825b1162368a457c59b0b1a14540488d77115e0a0460e487781220e1c1ba826d199e380c70a8463171510ce1038091070e0dd41be8231054a09b443b8433199e380c70a846312a226ca219c09112ca361c6ce8cc5086638024b2c09112ca32d46598ccd0502096c4a589b292cb0244231813312ca368c6c689818502193c02f92f52cd525964d9809112a2259412d82811aed21de11880911b6e36546bd8dc1197236fc327805f08c600cc33f862b25ee340403d8885170e21dc6e28b950dee072410289810f7a1bc492b4b958e561ca41aa8735219d2e1e0488d7b0066017c2ca859b0aaa05cc18693e90119081e1c3837d22ee081c1528d5307060df48ff83471a9e2e545c38d70972b47fc6974b879ad60a0418f8961136719e49424207a2ee0e0c1be91ff068e196c048838706ea494c907867d299609b430e89a9135e363c6bb8d8d1b2634c46c08d910502193c33f806907da081a4d7c58d0b3a128c1c1837d068e26bc6d48da31b32096c24b86f717c926be4d78ccb1a8643246a049af972a2e1c1408e14935316342ce84a307060df41a380910e5236546df8d7b1b8237146d88d351b860724327867f092e01041f6831f0d6e317441186cd2cc521460488d991bc632f46c08de50867096c21944119aea02441c3837506fa26cc6af841113521aac152826d135e1a3442883171a0636646f290d305022e6a681cd271a06368c22084b304b62fd2693ce1508822e2a681c28108822e6218bcd951b7e370418b8db090a302441ba837d07061f9490e92b906120d1c1ae468d81220e1c1ba826d06fa0a941f787291af6363c6bb8d8d1b26193425981c9050219fc5e98c290d461bc43468850935f02441c3837504da0df415289af089a2e645da8d03171526a600b8d5f01221cb41c3872b06ea) (ReplayFast.packedGroup 6 0x8f428a820d029205cc11b913d062e0e240488d5f1a9635ac697862500d64ad21c4c20d0a190c5e286944d227a5ab42cd83171282145c42d8433229218cc98c8ce522e6335c0228389247a33a2319c04325b5166e18b8d6b0a2e166c6af451781224ce428b459b90b246049448cfa8a2f35fc38a8d928a2b14540b9450d8e5a2e9a106c173227a08348cb820d047b05cc3368149012208f454a420d9aea05240b9913d01220dd41be838300e614541f187090a2e4a0c180807301220e1c39583750152028c106820900861c0c286826b1afe375c6d68ce504b2407a28bc5e104ee02440908d531abe352c7b691a119b604dc67d4515a27a112c6af44f58b5e4f6a203c04908350c5e32286431c3508de11b817302920c5c39585950b36220c608438982a201143fd41038256040a18bd13d046f05cc18b823702e6052404883170e520dd41c18c111a8e0e243ab830123bd0e2604883890e3e33146db8d871b3a189417d4389812235fc6d68d971b8e192410387b8862f05cc6a2837d029202440b9866d046a0e0c18b9675067a2ea46978d4f062a355a18bc14901220dd41c18301174a1d8c395858d0e52166c37286e70c72145a100c6e723be145a0b9cd65029235d4048872d070e167439583750b1a1ca40b986330e6a0804136840707120c5c27a87630fca128c28a87c508b2371c1708de68f8b1ca45de8b8b0d9e1a3612d8e168a2b02446c08d8d08b2125c5d944f581220e1c1ba826d174a2e1422c844d09ea096c6c092531b0913d66f192531be10e263ff83891971101e00b82332a610e265d28459089a36c49298db4862f024465d8cb30f8a36cc66842019aea052420386790b361ca439586330e6a163420386350a2a1aac1008db71b861ffc6d88cb909ea118c6214201840244f4428420181220e1c1ba826d0e5616542cd8201062e220c1c4868d1b9237ac6c28ddb260237da346c0911c321a346598d871b22360403093328d1b096c5c543178122214418b8d7a880f005c396872b080d18ce00b80910e5a1cac1ba8383060658c43198407880e4a1430d865d0cb234e43398b9d1789101e307964a82e735940a48d7501220dd41be838307c605cc1818633177505ce00b8d7502923594424837d06ea0f8c048872d070e1674395858d0e521cd40b988030eaa09b434684a310e2101c30d86792426010c43d44078b1a16742518091070e0dd413680710b3619cc94692130a36010c3658bd9080e13045ee468d802e01c4396872b0c6a012495c841f24da19cc2b78ba32bce186a0b9cd7502920df41ba83e31776005c2ca837d037e1ca43958d750e6a0524424837507c61cb43aa887702e618d4024841f24da42dc5d1868d0ce6186c4b7897b2ad62462346c6ab0bf642ac1c3837d054a2e8c0538df300de304c5d08dac82e735d40a488490f1605cc32c865d0d1905ce00b8d75029221241be83750b1a167425186ab0f1621c43958091070e09b439683830c3619e40b9833d00e60864154921110f71b2c5524173802e1cac396858d0b3a128c438861b0cf205ccab1868c90ef21243f2870b174605cc3c5868d802e0e1c1be86ab054a16342ce84a301220dd413687290e561cd4396887110ee186c3398df30d1a26bc18b48778d560e1c1be82a501220dd4136861d0cf226a46f989af0d1921c64b98975098225da424c72b0e520b5439a8763008a4ca400b82d50ec60114396872b014e19cc33c861b004e05b2401c37d06ea0f8c5dd47ff812236b46bd82e11b850e261c48db48ec702443b18d7f1b220b8c68a4763a3260b841728d1c8d9702443658d7b19c609846df4317862e36d2385c07304524a3231fc65d0452558a2a9c33d25f1068e0d187ff1a3d153e02f966a88231cac394863910e108de232956e829305246a941ff909246ba0eec22525d5071e2db9160829307fc11b804903ba10440e38149044a029a0e3c0490b2a0df405190b9002e012478e872d0b3a1cac2ca837d0b1a043c09b810709521b2c0df841d12a22f445fa81870bfe50c43508be30d522fdc38586fd1c3505260ee81c708663c741c3837d029209dc15282a30d3603bc99b854f04b6382c6f88da30c4a5a2a2a7d0ad166d05260e381ff046e10cc20881dd00923c742a9854f0c7e052413f8ee917a2096c6f841498256367c6cd8067096a05222a7c63f0a9d154e2ce858d25b212a43658bf31ad2126c66d454f9a1233fc6868d050c4a096c03692bb166e341c5fa441183ba08dc1c3859506fa01cc038806f03860a8c208809319f604ac86241dd838e07fc11b84331e3a0e1c2ca837d03ba01cc03a807100de21dc0e182a30aa6153c13f876304b648046f8476397a628bc0798b328a9f153c6844553886601d40398877070e0df403782a30b2a01c478e859b0126200c3b1855317062e3c13f8d049007024c1c3807306fa01bc1518071009202443968375070648cc35786a90bfe197c20f83470a160c241ae41dd838e07fc11b843300923c741c3837d0c7e1c9c1128803014621dc357887b1c1637b412d862b03ba0a8c6de8d0890f7071c0ff8f1d046e10cc31f8727044a200c02480a310ee1abc1c3837d0c4a0774151854f04fe2a8c12d844b1be1153e2258d0483bb048490e80490b3a163409b84a90d96107420d85ff0a1607743d987d52522153a0eed2c503ba)))) (q (q (ReplayFast.packedGroup 6 0x172c367839f0e522e340a4859d0b1a253434894b112e9253636787290e66221c8548ba105ba0d5c4b7468d839e36443468dc29267181c30c87290dca183c4f5894506ae1c0c4c586f71c391dbe11983750ea60f9a39ac3e10c0e186411987290dca2ecc70f875307c208cc394892f12ba05244a6895b0b52172c33d91092b62221c1ab90a905ba253a1f0d0a504664d8449a86190c1e1c0c37b8d70846700540e9801d03aa008c11983a7071607bcb2e80ea846708cc3b7873507c21ad411888ce8e6b235439a81d303aa0e2c0e78d4904b635423b7c3e30ede0e8c4a6895d126607440e78b82926707440e981d50156468c355895b21be0a9444385cb129642a41e093c70e8e50144a7476f87c61cd43038619039e0e341d180ab122225cc49985b70dca2e8486f876f171d25cead881d103a619ec8d186ab054a073c2db8bcb12fa25cc2b685cb172a178c40b946a979724242e581d103aa2ea446b92d504820f0444391d32152237ca028746971f2e3c130825d1fd92e3e750825b1d5108ce39a823317960e8c3038619039e1b945c78bb31f1e096c7b54b8f839e41145c7901497970f9c119c73503a60754119838b039e35246a88b8f84b62352119cbe304652e365c786cf171908ce1f0823307460e344998947115616dc0a090df0edf03043b7889092bf043c15147359ace43bc5ed8734914b3fdc81782591d5d1cd61d186070c32073c45287351266251c49786e50d9e2fea459cf211e5a0b8478f4735874622cc0e8801503a618640e780232b622f2c39a80e3026e3e1c7cc8f631eea3f4c1518ed505c209fc4af48b38746005401383e1046247045f288b312fe253404f89732a4a073c060813d0d664cdc90c82591f0a112c7c04bfb9f1635847b34be58c0e186437281cf23dd22965f48be511492fa6a92891097cb03040a04bdb9ace43bc5ed8be3802a008c09080e31c612f6e5ed8121002a00740504bdb9f0e0054011812101c62f6cad883e102623a625edc0150046048407183a304622f2e30c81cf1d263e647b18b990e6a25341708fd2978b045c8b84bbf874a58da4f5c97d0d9e27aa5d3c3ad2c6d2e8e0b288da96fb074400e802703aa06445be819482e705cc6914b9d8b764e62456c5d127a257b444c42fd8ec24c8208ac121002a00740118b9d17462e9c08a82fd01c63a3445680a29777096c74548ad8cf61c6c74842fd97462e9c1194115973a0bf41e283cd0796048408a81d1002a008c0718e891cfe22b474542fd973a048400a80231776038c66c81d30c32181c66d8ba703aa074419e838b255a3a340e78e8705fa3a0c16f88db11aa1b7ca77891085fb0bf48f44bbb973a048400a802301c63a52456c8ad04fe258a5d3c121002a008c5ce8ba306ae038c5d34bb3929a1b3c4ae4ba991b61b3c4884ba791aa2ea44724ba3925e2e740e981d51746336c66c8bb3126e0f141c583a707462e9a5d9cb9d17462ea615a8e8a974f24cc4a386070c321b943678e949747048400a802301c52e8649986cf128d0f6eb0783da973b031c46a4b99972a3d8c12c8f86972b098412e8f56971f25fc36889e0971b1b344bc4b878cb64a925c2c2a926be1b6a5c1c235125d2d1e00c800f01c92ce61e493f282fb05f41a686f90776430a599d35503612cae16493d8946b16d40649160945f0ecc50ec2af21b526ce1da82b329ea542a091c3b50726226444f88a10f3e1eb43b881a9185a048c1ec468784961a1a4d7c3cf021e06ea280c69112ed0ffe1ff85ad0a0122261578888912b1b4444a49a9a74a42744774743895e12cc3eb88990e85268e06387c7106525de1ca93b707b125961c980c72a56594a4a9c3931c55254615a83b892831e7c85a90d092770edc8af482b8b62059441548b188b2068a457c79504ea11fa44bc33329650816019805f288e0812441c03302661134678487b806a116449d4877816a012c00b487188ba023a02dc05b28ad214603d84368a7b4a9c29e934a90933b640948e3e900716942f147c59132227c3cf87ad0f891ffe4438891215e0f743e2c1b30f7351bc44b946a8ed316ec2f74763889a4d1a00bc01721791c5600b95f4830f005c0c346db802e5392322c01729c1186e00b94ea8c13005c9ca459b802e52222a9c0172861145e00b942e8a2b005ca13450d802e4efa26dc0171e1510ce00b91c4885b005c36d4411802e186a015c01700550fee22c8be88713192402f80330712081404686251eca1dd21c4c05f0066480a1bed1430c12124a11cc44b09b624e211bc2371dfe12d48374237896612e477c420d80ea4b32028c051222d07fe02383fa82e7118c62f41499aea05240b98237041a08e40ff8d3d03fe0df41c1833d085a0e24208843308ae37a2219c457082234fa1c4c1ff06fa0e0c19e842d245507fe048838306ea465c33681ff243a1cac1be823507c64ae4384833d24561c0c38285ff23e6462211ec5a90b96457c2f183632c4908e610681730cda0524048823504720524106859506fa0e0c6a78d57217208f4595889f078617643d681b102f2154a11ec149041a08e42ca837d1a9e355c85c905b29022caa11cc14902e608343368091047a08e454a43178b52172c3b4423d829205cc10682370cda02441c3859d06ea16341c1806f046a4a341808ba50ec648741368b8b0d96128c908420d8a2a) (ReplayFast.packedGroup 6 0x3b6409b8e9704b2034c00587b490030bec31a854f087e012420f84f308923f1c8be921d0fca3cdc7ef8f17007a05143da454f8a9e200471f454f806604cc2a7890d8eea20ee8a4878a85f73f3c312883b121a0bec71f490d900220ee2258fce903b047479f92a71db1200632a8ee91db220047e7862525ce382442c8f3f1d2d200640887fd9fb61aac7f1478b90aa3f5226ac78b22fa3eec26a823123f63f1c2ab89b91771135679b81fd1f3a0d0c41d9005062a1ef45289119098a4c0a213c07508de028a200c133130104b638d8f9c800b125c33f864308ae188c1f684b3084e5a0c7f2930308022024002803f1ed204b478b93271fbd109e259867f0ffa20048c0886d10ce207421386a30d2613541e085a912191c7e38f8fc696fb1c7c7ce41a38346485474b88771e2d279e17c927693c300d40a180090ff651424eac013001e06524e7c19d0a1a520a4e4c26f137f1f6c253499f8796090c15182110e520eb44cd850d033a540a4cdc3ad21d5264e1c99164930b553c387964292ff0e4c1c647f58ba257ba048c38f0fe90146048805092fb01ccabc497b81224cb24bcc091261d25c604892f092df024488b496d80be48924b5c0451fd1258e2dc90348e1711f43854961844a2f0249cc44b1271078e31881e2836b17640da438786f20e1a4adc091243d07fe31b81fe83570e740d54957aaf64352194c3cb06511fd61a587f4929717449b9493583fa3d6a499c0392685186e04894a6870f0e1c30d46c5878a448a168c2d10d89246e993826e92234f1442248c3876a22a21c6cf0f0bc50b6e1d6938e83a71d4cad6417581be09ba00ec8d5177e0072011c7531fc1007601188d503a6073cb1b826f21420e341d680c102ea007449a899e803b05d406086e512360acc1d988c301be007448880c103a2073ca35879d0f4e224c96a82db05c21e6c13c8f549187230c2db835122c1246e49a896c916f1ca4aeb402391aa008c499891b03a6073c45b8115133e09bc85080c112e224d62db910b28d524ce5df88d49237235c48d8933133e07440e795ed11321eac4ba402391aa008c0e981cf21422302499c1cf04e5008e0e782730dca073c13780c1121216acb27401d802a0074013802322c21bac2d589be91ff2ecc68548a383a2074c15282a30d363faa3ffcc2d050642fa0efc0391af2077a375c5b522c1183e5df823282330e4c1da85cd07b2049485941158ffe228c08c81cf04e6183c08a84cb1265183e09080150046038c4cd895b056a54ea139c3ad29150466090801500461bac45187ff04e6045408c860f126603d44b18961076223fa499c99312ae26141d886158b562592307c96b01ea275208cc27302421854307801d039e008c08c8ed51d9239fc13086a9129656144ab427383a6073c1d6827292330e4cb3348ff8b562594265895691b70e64a3441d583aa073c9434735871e1cd2463c34f126913c628184f091830d4446d48ad87960d1a44ac5b102ca22523ffc74d0ffe16f4090801d004617bc2ee8bc491471ffc0e981cf074e09ac11947ff8242005401186eb974e038a1edc0f107b518661c985b5034d181e2de91cc82eb05d44b841c5a7921fc20bac17509e61b944be897f175216ac4518393038a54244f588871122224c85787ef0ee25964637897b12de181c48c83b50b9a06cc84b8063028a1ffa303c1d103aa0f340c58d17067905d6372817512fa25fc4bc85692cbd05d6013801502ea2e3430386190dd657541a8839313c20edc4c546e5915a231c37291f31181237e1a788de9183181c00a80270c32073c0b794fc8f1b0f343c646e5922222b43038015004e1864372816d216e2e3446048c7915a0d241c989c91222231c1da8d0b2c06262c3f988ff0d8e24ca4e4c8ad1392508c5e549c9915a24441db834907260f5c4c587f30d8e1e7c85a946f02b642dc9bc839307ae1fc485489c90baa4f42474c6c711d124ce3cf8932847312d411c48c1918254224d4c1d5039e2636181898798a20c0212ac7f10fe61e6c3cf82552ca522b645686190c1e1c040e8898706922df41a14987876e261c4d489e6930f0edc1c981cf0b6e253c4c589530d8e1b3c0ad897b060e0d544a1494f876e26a2456c6190c1e1c041db88ad11de1fc485489ce915b0edc0e7834f131a261c37a93a527f622b444c894f0f3e3da412c946a939f4e944c3936b139d2f2e37b88de977716ec8e64bb38fe242bc854897497470e541a88dd922112e8688a9658972b15cc2f84b8397323a4c5ca8bbb1d0d116e12c845a93d716a4aa7498b98d20f5a4bacc2d28fa42fa4b9c5691005257685a93f8929b16a42f14933a8de23a60ad90b691af07440e983cf12bd233e2e5874891832e8c47f476f876e43a4ad44735a13a56a2119c73504660d644674233839e08cc1b6873503aa0c0c363876f07920ebc9f188c70bb21bdc3a38899216a244446a839f21811dbe39a8233078a0db40ea81cf126a0d64181830127c6056c3639509131909f6854879b04fa1d2239ac2330792231c1198735078e235a39ac233078a1cd43b78d0713091dbe1d788db057e576c46a473584660ebc2ec87ab03660f1c30a860f03a21aa4460468d8d4203fc9f5458d8d3623a414182811ddd0f862819258846708cc394891104660f8430386190e521b9439a83750ede1a341f189330b52)) (q (ReplayFast.packedGroup 6 0x5449f7807d066606542ef929d0a0e44f42a841db814a021c11281f71c7d02960528e3f08023de40ed81f788a602ca0edc4011ef2074400187571fbe014c0ed850b22c6107c5db85ff0c0215f42dd86cd0da22ef438a8ba483b7000c3ab8fdf02871c647e340a580062584043c4011ef1000e0018f8c80ab44f47bc4003814a3da40ed814308f2021c76c806f00aa029c0018fcf03b6050c90e8fdf014a3da4115812c8287000c7e781db1f8e02947b4814307d207b20a1c1431f9d07b638c8fde83b7000c7e78f171c7e00c40ed84651c7e3de47e7883d0c3e3f520edc0031f9e3c5c0188fd503b63eec099886083b7000c7e781f71fb6190c7ea861f010e3b6433481ed0cde217c3bd81da83ef3f540018fcf014a3da40438ed91e2e214c10f8f9d03ee3eec99b81f988d61c7a0fbc4530c8e497c90d41db88ca4d1a052c0871db2000c78b803d014a3f5471f800b1ef23f3c01e81d710aa1edc8a4877b10b6076c7dd866903da4ce45d586431e6e3f6c4298ceb1e5d07b621f830a83b7114c43e40a580163de47e7878b2292216c05281b7842a3eea052c0792361021e0018fcf010e3da431280a5036e38fc2378fbb1272489c97341b7824e06dc7ea40a5810e3da40018fcf1e2e00f405241b780063f3c0438f691e2e00f442a87b70ef6002c7bc805b0956339c2338f371f764c5c7e3410590aa096c3e940a580163de405280b3a27a3eea052cfd510aa02cc3d7408781de000c7e78f17014a00040188e3f010e18f402a80ef1ade088403981ed1caa3eec7ea86631fb612f494a81b710ea10fc40792e2814b18f402a80ef00063f3c6b780a51c7e0414110807303da39547dd866300ce3f6c25e81b7087e4b8c4059293252a3f520dbc2212d0e20fc09e4105814a38fc07780031f9e021e7bc827f254e1f0c407808700063f3c31e80550ab20834237866122960a9c0828f9d036e1c7c2378d3c836f3e747bc8f3706860c5455d410580ea08ac90981f703f2584c165843305e64e3a052c0031f9e35bc29e8f79014a04147dd897b08d6087c0a1cb7d1f8d04169a587730167460449c40a5a6961dcc8c0853d1ef244f4043c9391f75000e78b80871db23e340018fbb08da519c71f8031024e4c1c7bc800b1ed201548a7931500fe13cc79b8145289212ac7ce8775045a1e4495894ba8007021c76c80671f1a18d478b812b096a000c32b80a5016604147bc800b1ca63da2082c635020902ce78b8f8d010e3b64033812b096a029471f844d010e04fc7c68ed9025627ea052c4231ade10fc23d84771c7e3f1c018881b1ef202243ba87732292460421584290bea26e403e879512f23e749508f6880073e340438ed902563f6c052843f08f61c1c71f800325d902960438f8d1db204ac25a80a50c6a02cc082c22925e502ce76c84b51f1a04ac71f813f089a298a052ced91f1a3f6c1418f79054e002c5208f69027e04f4117847b107d021e78b808700ee01bc03d80791e6e38fc7dd8f7908023da47c68031028a016400791c31f8e11dc98a84f304063e7411692fb2976195c16a8fdb02ce1e4c91240879e2e35bc0438f6912f23de47c680a5045e38fc01881330a961ff2052c0871ed201540528fc708ee452c6b78979229e3eec90694bb0166195c97d40b387523e347bc8fdb0166441c12183cf271e471c92d40b3850212cc60d844d014e38fa052d14f1f763e340438f69014a38fc6b789791ef23c5c018805f1ae2470c9ac84511e6e1474290851f011a1dcc08e896d1fb6017c0468773230246ec08e9245061a4d1413b928f037206dc13c83ef039203bc2578195020a050c0a0875d018202e405989570b461faa052c055045e4d4423d8f4303fe545498a83a924260b2c219938e810f3c5c2008f791f1a00f431a84d5014a3f1c23b926d1c7e04cc66a82271f3a0b7c40085090832107c24a804f1d2e09640ed87b30f6e1e0c04348019e2e3e7416f81d7060e27d2052c4011ef213547c68801107638fc1148049014920ee099846313f5200678b8f8d007a10fc23d846d1c7e3eec03087bf97863f5226ac1211f1a49b471f93071faa3eec315825b10c910060058f8c856f1c6c7ef400b80163eec2008e3f09aa3eb4a338fcf056e3b646f78fdb05021efc09081371eda3a5a3dfc4d51f5a100471f800b1f76109e0248426856f100471f800b1f7613547d694671f9e09fc953812b0f7e1f5415b854f84b63f5226ac54f1db2100471f800b1f7613547ed9337087e11d450b8fcf1d2e19247ac44d58a9e3b642008e3f00163eec3278801142e3a5c02181371eb23f3c23a84d49003002c7dd84011c7e01d421f8457228a3f3a2a7c4011c7e002c7dd8075095a4a047e7440188023eb4318813310f610ee24b8fd4880300cc02f800b1f7610047e78625087648949538fdb1db24cdc21f883c887700cc41d87bc880300cc0058fbb08da10ec2008ed9121a016a200c00b1f764cdc2008fda8877002c7dd846d0c6a196c02f854f1db24cdc7ed813308c648947e387c30ebe10ec3bd8f1709563cda2a7c54f08c63f1a2a7c12700163eec23686350cb600cc3af843b1e2e3cdc48684aa8017153c005844d1c7d002e2a7800b05f711047d6400b8a9e10fc17d865500923d0c31a841f092a13cc400812108923f1c90e87e51fbe3c5c01e862f0f5e1ecc08e87832476) (q (ReplayFast.packedGroup 6 0x2e7ea84011ed2011c0038fcf0c92000c7d686230cde216c42c9119023a127474b800b1f76005c1158f8d1f3a4a9c78d8ed91e6e04dc8be4017800e3f3c0018fad2c2604dc7c684ad1db1002e0018fad000e3f3c32486230cde216c88c849d1d2e216440e8f8c800f005c71f8f611f76002c0038f791fc61aac7ed88111f19002e00580171c7e001c0698f78801710fc0058f690c6e012cb408fba8097000c17d4017802e000c22c8fac802f001c7bc805f00063eb401a920b00063eb401a80170c523f5200bc00300d63eb2005c087000f000c7d68007045238fc22c80031f5a001c1148e3f006a3e341118f69121a002c78b80031f5a001c1148e3f006a3e341118f6903a2016c5d58ed91e6e21dc046400b80063eb400382291c7e089c7ce82231ed2012c22c9348800f001c71f80031f5a002c78b8d6f08b2012c00b8f9d26923da4028807912de01340a089ee80a3001c025813f13dd012e71f81331f19005e0038e3f0f2a3cdc02e80031f5a11640058f17007e02243ba91191dba3f7c00b8e97051e02947b4401780063eb424e8fd4800f35bc4ad8f69002e001c7c68ed91d2e04940018fad093202bc318825903bd001e00b8e971ade256c7b4807310a63e347ed825900063eb4098800700a1005e0398043180e3b640218073002e012c028d2811f75012e79b806300063eb46b7895b1ed218c432e9563061a01cc0058f170846110402586051f8d012e4dc9268802f010c0018fad1ade256c7b4807300163c5c3ca8f9d269a3eec220804300063eb4053847d22523f1a005c65d03a2000c6b78d710016147400b8e3f0e1601ccab180450bf63f1c10c83cb137205444b591db067200ac26d90b9049216442c3838b02724884076401780063eb46b78085006a11640258f3700ba005c7b48051264e01e47ef88490c5a02243ba911900d710ec20140178016012c79b805d00063eb422c80350a3a005c76c88531f1a3f6c0998d8b23c63eea00bc0031f5a116400b404b8016147432e807d009644ac7dd404b9ade01f40288f690f2a3e740a880031f5a116401a808503a2018445881a31d2e2124025808b0ff61dd2005c0031f5a002c9858f690c6201043ca8f37015a38fc3858073008a25847e3843f08ea02847dd806b01663b6425a842910124464202918709e649847ef40b38242000c7d68853026e3f6c74b84b3034102b60018fad00164c2c7b4863100821e5479b805d08b202b476c8f8d126604cc04594411d2e1dd412780b500964c4a056c0031f5a11643ca8f3700ba005e0948f8d0a9e5102005c0031f5a002c71f8017015a212422c813f144902b600b800b1c7e3e344298fdb00063eb401a84590266362c0594017801638fc0e880031f5a35bc21f80171f7611c4040927f1f8e01441868f69015a3e3450b81331d2e21c443b804b0ee63cdc3cb805d13c205fa056c0031f5a38fc42488710eea4464052c3fb1fa9005e0058e3f00c235bc00b807910a601447c68fdb1ed219344414017801610fc76c8e3f00c2000c7d68035109212d4403808a801707440398045043209dc005967502a225ac21f8475005604840848fbb015a3b6403384b524f610a2005c073043209dc32e9563079635bc4ad8f69008a07440018fad1e6e0d04167802b015a002c21f84751f7601ac00b8ed9016a3e34046ca171d2d005e25a842910161e240818f8c80171c2c7e380031f5a02cc21184430aae2ee2001c0171c7e02947e7800324da3de2001cf8d011a000c0528fcf0fca3f1c00b8e3f08f6049cb3a89b90aae3cdc0058f69261624d47ce4127814a3f3c00b8e3f01a708bc0fc40a581a63da400b8e3f014a11e47e3843f011a3eec3238003024e21648c0880d12723cdc76c84011ef2074443b8f8d1c123a5a093c0d31ed202340db40d38006034c7ef851305fe05c2069c0a5002e38fc23c8142811b005c71f946708de02947e7401783b63f3c0fb8f37002e3eec03f914e802f000c0ed8fcf011a3da49858f9d1ade014c0fb8f3712e23de402f81c902a21f947e381cf02b635c41f78451024e3b6403b8877002e3a5c05680bd005e4cec3ae887926b21dd43b9851d0a3e1e0408e9245061a0c4c1878199029e06e4288931f092a04bc069839d04820daa093c08d1ed2076c7e78d6f0006014c0fb8f3712e23de43f28fc708a23e344218127267e1f0a0fbc00303b63f3c3f28fc7011a3da49858f9d02f207dc7dd85571372212c7bc8223153907de00181db1f9e1f940468f6926163f1c7ce846d0eae1c747ef408d83b63f3c0468fbb260e021a046c00303b63f3c3f28fc708a20184019808d0eea45243c58f8c83b7076c0fb8f7883b7076c0fcc4011ed1076e0fc80a500060bdc0ed840902e1076e0018f45263e076c7ef41f9814a10fc00181f70cda02147ce8f7904760e247b49327056d07de7c681f71f76191c052843f1faa497c3b141f7814a11ac7e381ed03ee3e747c680a5087e000c7a284951faa04cc30f81f9043e3da401981fe83f34c9c9778f6904ee00cc08241f783f2029600187571fbe1c6c00187571fbe02947b4931503b7142c0a140a59f3a000c3ab8fdf0c4202940ed84011ef208947c68e3f006607dc2859163092a3f540ffc85504b61ecc8a4886710b61a542fc866e83ef02941128e3f00663e340ed800303ee3cdc02e87be83ef) (ReplayFast.packedGroup 6 0x15bc21d4207840e10141148443274e24b2221c2070c0e10144894207840e15742b9843b876e10ac481442d8da220aa032c70500c910ae1f983ef0dea4e942e88c9688531e7ca7641f98812086c0fc44058b6e10142ea88f888230d3cb014405840e0edc1ca83f307e21fa43eb87f1110e22641eb873108071c449e844018fae0ada1fdc0c11fcd0e2606094f285f70edc1ca895311d2262a103c207114e239c17d855d04650bee17d85dd11ce1bb44d5967902f22ce41c4875317290e2619c83f307e20e24189896913960fa69c285d50fcd0e261f983ef07e20e2219cc5b70b62278a17dc2291191086e3639492840f08a417d821b040e24b4b3c85dd02f21bb44f185b1067208a449685dd07e60fbc1f885bb2782001c2ae838993d2174441887f486730bec10d8207045224b41e481210672270a103c20704660d9e2ae83138b6e0fb41f993790d9a4632103c3130bba1bb4b3c8179079216dc090820713760ce606487532b560bba103c6ed07de16ec9e080070aba27743fa85d1040e20ba189c5b704520fcc1f88313124e4de444387e9062b175449243138aea08ca187c7532b55086e17d89a1132a175410d84c51321086e2db8229123a17742dd85eb0dda157410d899685f70bec11482fd8102247217dc22916722494b2e84c512450bce84a808684a70fcc1f786f50a6d08a61148253274d0ade44c93a4855b0e546854293a15e1eb43f8889f1a161c5c9e842298452244c2ec83f307e216dc3f487d7110e226496a870f290109e61ca83f307e21fa43f888871a161c74aa742338ea617c2114c229120608cc489426987da0fcc36685af231a51b2119c5d9046609568f9890084470e54aa787111a15080e111820283ff1f5c0ff42538aba15cc1148902846716bc10d42298ba60fcc1f786f50a5e088e889889b2785086e1f683f307e21b349ba881483ff20bc0ff42198bbe4e72102c31f040908561db824107220bf2106d0af21521ffa103c3f107e61f5a101c5810afe07fe37a852e83f316fca8492d502b62244abe8e8083ef0d3c1a68ace83db0e54a51954e83bf01ec44241db8bba049c0df41d58b524e0c9e341d1876e0e54b2f85a907ae1c5c38e93772c85073e1b3825704a653e40d441b79132227c3cf87ad0352502c61641a393aa484a0d0c5270a463d1a0ccc2c92c29061e1bb82ac82df043c15341519e8e3d2c2918f48802b00544cf414f802a273a0a1c01510ed02de00a80b6827300545c440dd802a0372097c015250904b600a8714824f00540c34115802a1b6a081c0150b3503b600a8de081a700542a940b3802a145a056c0150a29029600a850c811b00544204089802a10b2043c015082100ae00a802a80d301a4924407995be2a9c1578aba80b753dc2cc93d480771a84707401d8b861cda00ac60f11ca00ec02d8079003a021c00a88c0810f2e9c0e7808711a9005600a88de810f2e648b085ab1211007603c8755039e3e3c7b5801d04b2096c5f4407991ca1b943a681cf1f1e3dac00e825b1fad019637c800080b70edc30788e48077183c49b805b115604544a383b70075016e307893700ca235c49883b3072600ec4a38ba7125e016c61587f10fe642a43cf80790b5616c44a2893f23e64e944a14079839e2e9c4978b99035100ee307893700ca073c39785b70dca01e44a2892f00b630ac7ab803b0fe609847b740818bba479a032c065010224dc5d382328103245c0e8839301020074157893111fe228c1e588c68103245c1c983b503a20f643f890af215225d44988d07127901964a3891700ca25142d580810c1e24da040c3b500f224bc1ca83d103a20204157893111fe228c1a4836d079626a4b374081872a0ed42e681cf1eae0a4c1ec966704aa59f401e81470f6901e61ca81cf049e00741ec806babda1fca032c60f0dca24da02dc92f126e588415788ab11ae24c2013c9c10fe1005600a8027225e0d540b781d480ab1bdc00040518dea0002025d46d0083221c01fd0a927ad00ee2d48976806b13942b78554801749fca6a40078ae647c2002c23b008e08d2001c063015e12c2000c0071f9e000c7d684571f1a00147bc80011c7e000c7d680350076217c3bd805b1db201e400580070906121c0998669007d00ee7ea803b1f8e00147bc80071f9e000c7d692a31fb6198c0008e3f006a188c33786471f7602044c48133100a1df401fc08b00ba44ac2a18f368077001c0018001001615742434005800238fc0018fad006a001c7e78623107900067ea80071f9e00147bc86491f1a000c7d686230cde019442d8ed9223201bc24e8e97026e02d47f2800124ba4aea002cf8d0016001c7e780031f5a35bc03980050c82191c7dd84731f8e01447ea84971ff23da41108e550c7607b2002c00500063eb40038fcf0c4610ec96e4005800e3f3c0018fad007600fc0208e971e2e3da411093271fbe3f5409683e91fbe002c0038fcf1ade35c4134821b1fb600147dd8473028500160038fcf000600147d6400b801638fc0018fad000e3f3c01a804b22323f947ea404b9f1a216c3ba80031f5a002c71f8035000e3f3c31192a300b63f6c76c933725ce3eea005ca9500163de40258fbb1f1a001c7e7864700063eb41108f69040e3f52028c0071f9e000c7d68043008a011c74b8f171ed213dc22d404b8016015200bc2cf27ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16dc09194808ecb16dca9a8a350f4e1c44449954e8ec70afc1a682e88ebb0f0cb23813128d51d6e37b8bac85370e5414d8d0a836f189c0db4759899631ca38fc39903511c7650180e90bf23a6238dc40d094d1c662e5967c8e2f1adc34f869d036f06dc93145ad8b9a16b238ac79f2a411c2e37b8be68e0f0e7c2a546f98dee316a372c39f0db7172c2a545f98192031c5fe44039646280c2f68395076e17e45638403150a1b6c3ce87f107ae2a74372895115651b96ae28ae928d60d2c060925b15b11b6e85781a51629100e1db84030db62aca201c3b708062c3454e8631162a2b642ea95b30e921a6cae1936b15d117e68ab85f90fe1100e1db9535146a1e743d390a911264b5458a85d508051b6e15a94dd185519262ea90ec87730ad4a6e83b8804f009c8ab41b790ce1922001c1b700051a560db87c48cdf06dc3dc400d836e0032331c1b70ec919260db88208c8f06dc4114643836e495a2fec1b70bf918f60db87588bdb17b45018af70c8618f429e8a85162a06943d5879f28d65244060910f1565190e57b85ed158e18f429e859b8b362a1231eca03161a131458a4637a5920642195c3c7074a090c19590f28c630f3c0cd83a90486523492d8bd51e3a038408190cd170918b61d4949503ca05ac8e846238aea07e2310c2310151187e1fe84fc8bdb17b4590460f899613446484339867251ba303c4090af659122fcd0a9270a2c522f6c5ed140517d60fc92e48bdb132c58a44bf897e319a2d6c5c916e9086e10d87308233416409881188b4758342bb8f828a270d4c289459b9a0e2c522c2d5e1108916061e681db016a45a22b5d37b21f24f1a2acc3a903ca0b244c645558aee3f222a9c34f21d914f62dd947282ab055429e434386c20d0a2a7c3b707224e14157909e8a974dec88a89728a7b01f40ca453799ee1fcc0e845238d361ac2290d16b0a3f42bc28bc7f1108a221c1eb894d0e3a27aa28ac3b5055e58ac8b5431d878642bc854831d0f35144e1d182c90a1b4e6c24e450785920d548fb44f7872a0b7484e8c6e89b73c743d244d5a87612bc61644cf8b6e1e744438f31272d12fe3828054896316d41e186eb28f658e2257c1b70d9e018c86f9509112205140b083dd02fe51ac3ad8798893b1eac44c948128760fce37781791179007e1e28353003d0fc62df80dd082e3a021b1c0c122c10c4e3ce888719a509561da948484671c3c96a41b7836e16ac1f983f10b961e142ae849d0f4e50b442383132cb215b448188ed09ca08cc1b181a702b64f5447c84c311e508ce0db85ab07e60fc42e58785285a211cb2c8903062615743d588990e92095411988f8895b19dc35a449d836e16ac1f983f10b9616120dbc1b71215119e1a9950e88a3094c85c443b876654f2215c70f0e61050e1e485df028634b21f7c5df01a6070a1f6c1030d5d0d9e1c78c6e84ab23242e58747278e1bbc470825524450c4e2b4890085fb3b042f14143828606fa12ac18b1191094e0858107005508a61e781150375081e085941c83ff16a45d0910883eb4394289924c836f06dc0fa81ff04aa16dc4d082fd07de06dc103898f0ace080a0ffc25303ea08a41f783ed0ace07fc189820312450c4e10381f504a60c4cb2e836687db081c0fa8253062608a44d2965d13690c4e2e883f307e216dc0ff87d70ace2264189436783ea081c1f789b5125a159c10181fe84a707d4b3c817904a6168ca39433982b636ba0fac1f5120508a62da822904aa081c1f983f10ba207fc12987d70ace05e444c967906274f0c48f425583ea06dc103898f1332159c0ff425387e60fc42e8883104a508a60fa8207085507fe1f983ef07e217440ff41f58452157412a81f50626244a0fac1f50bb616f42f741f5845215bc1b38751067215741f983f1062607d441287e90baa27620fac5b106ce08a42ae83ed07e613f436381f512250d9e0db82290ade265c2028367134110162ed91e6862b42fc119c4b9185908a611981b70bb6119c4d085eb036e081c4c785b9132e15ac18941b7836e101421d41b7880a12741db8451072608a42dd83f307e247342f88315095a24a43a689e90b6e1fa40db87f1110e088c3a344058bb612bc2ae856f045216ec2f7874d080912be9e082288877157421d4229845223ca256c9d1099222fa24ec20711d9125e85a879f28de23a496a445b8eda12fa01ac5db00691016202890085f716dc17d43e982b6186213cc435086e17fc007841c84d310744b1422984d208a49d3426984d20fa4114873b0b8a47cc1db820708b616cc13c842b936213044e84279876e10ac13c88c888b7081c4da91f313d211462b3842a862b176418a43e98bba09a4114873a84d308a410382690bba116c1f4846708a10fa613485dd0452125c23389e30b66133c45d936912d2272c1f983f107d1119e2de8466892f09a422d80810809116e22d890088eb0d3c51a445b840e11d2134c26908b6240223ac56b11d9116e1148207274e116c2b5891e88b716b42ec8279122509a613489270bb20fcc1f885b507261fa43ce88872c7250d44ac93a9224e278a134c2690452116a233c74d0bd9116e9d3891288a326d413489ac880b09a448942298aba08a42024065861a0192221c7050001101620283ed08861d347d744438b7a125410384190c721d3439b44059226157413489008453) (ReplayFast.packedGroup 6 0x3dc217fc49505aa093c7e491c90fd615a4751840905fe4ff238cc3b1076628f238bd12f0ea9114e89784528dc3046c9a98ed28d4b04c440246458b5624ea0f8c3a9293104c604485e1026244bcaa581f10eaa13f67c78d73291a1ac435286a7025619141508eda83e304c40f881bd0112178408d912f0eaa570210cc6e10fad06f62f080892a9616fc89784e50336177c31885a1091e52e41d785df107a034c16581bd005601ec10c85710f7d114e2f0875486cb0e4c42441f189fa02241d4819b06ca090ca4683cf03e10d96265836485ff0bfc7d78d251ed50d961c9845310920d92229c7f30f3e54d43cb413181120ea408c84530262090c13681e509962cb227ec11905d3132c2688b6c8263114c08c839301120ea40988849169231bc5a18b2705920d540f293a106021b1c0ad90990f421e7c414884727c2160c4b9413188a616ac08c87f30fee1e7c41387ef2c72132c06081310f6e439436382e916e504c6265824f0261114e265819b01120ea42298243079e18c4a4681f197aa040c0f882a888a70e4c1db845307b20acc56144538b561fdc3f784478f5e51e21c4c0c105d315a44b9858309fa0ff42534131876e0e4c09883d9056607446144131876e0ba424a85ab0fee1fbc09887f3216a1fc485489c71936308caa795dd0b961d24b2186270e2d0ba61c982e907b20acc1b2c4d118410ba61c987f30f3e54d46478719192504c62b49478811b170c0964089826227e41748089011a04c41b280b3098627f21b2c3650262560c5034365826227d2174c13113fd0236098836508a60234423884d0f3e1dc463c8446811b114c09882e90b920d941c485ab0986178c407855d0ff60ed41c7835122c22ccc06081790119114e0988820871316ac229884a86cb04c41c98a4b05d217242d5854b12e629344228847075a42a43cf963901824e1442042e994d2292463c879f0fe63fcc3ac8cf88263132c098808905d20d941c48c7709a202cc6364389a1be19d4448880d18d90d961748131099631c42d28c790f3e211c3d985e30da2160c41542e98262132c61a41318112132c26885ab05d204645b68b4f06a204c45bc80b316e615a447a42e981120e24174836510a71e7c425c7f32b710d9626884cb2132056c9fe8b0885d316ac26884cb06a204c4425879f0fe633e41b283b305d2308c647804d1935212e63c8b1290930acc7a043898112132c26885ab188e212c3f988490f3e312c1c496389097132c1c98c6f284630c2424c5690b4a1cf2046c5c321ca508430884a9094e0234a0a480d87ba236a33acea318a24ff2044c0890cea295c2638a5a8ceb0224424880d098e19d2424c5ab0fee1fbc42484c713f52126531856d28f1210ea1189f6908343ac51d40898112132c2698c6b02322d9a41dc6a116891f160788c16811305240cd85df1076139426587c509a631042df883d18d616ac2d0848f01a60d440988c8b21ca0134044855d11e904c688490f5112204c4a93483d882e0384253483b8996134c6208c8718d615a465748318bbe06f485c818303120db41bc90bb0e0520960778c2c904305c4411942306b607dc786481d8bc215f4412480186b607dc7cf445f81c2079c4e444538f3e42d4400881d14de31e4526444794ba292c4108a18888b114c22f8445088d117e7d9845f1c6d114e7d08fa508a638d2417c19d18f920960b88a6510463c42381c70301b200aa411d45b140107ce04381f3291d20861da8cf8903b46acaa7481594a6293c51e8a1101fe504a0fbc81503ee2b7a40ac1f71029206e0c68185005520561a88acc902331ec61e86cd186d203e2b48a66901b56e4524480b876e2114a8b884c9013286c5218d0714d9201e50c938d141d20168a389fc9003297452f938d14891ffe2c492668ffb1a6c80b47fb8ad228623f5c56914011f4e16483468e071f4c01546d58b521694537467594ae56e452344ff8d9a13fa248c4310cea11fa044c7290bbe139491182190daa1684332870301121a6424892968fcf0df42d047bf8f7e16a426984cb19151f5e20a96608fa710cc14c47c589a6132c2688c7e8f7f13942ef82190ab61574377915e8f7344f499b91068f6f13445b794788f6715a463847af8ad22c4a3ccc4d116111e5e2658b088f270de4abd84328f17177c1e790b9037e060c08a47898996134463647838ad22d7a3c0ca0f03aa28423b1c4c516311d6e39b84a3195a1c143ad8403094637ec2e087372bb20e9c50183e52b560de413681e509a2316c624876319291cde201874f0945183eb068b208bf3040c35844a38806183c2fc87810b7a4ea43a68737140617c42f78593277a128c516921d238e389a3c0c4030102183a2fcc60f1406100c9d485f901d21d3474c477d842622b23acc36505d11afe1a88ad88c770844145415582aa0a8a307cb210c1e1d641db8a030b5625942658c048aab58342aa460f8806183c3ac8a03075a18ec875804d0182132c82c8b748c7716ac1db863b0566132c612463b8b96132c2698c89072624648b2815b0aba15a402d8c98809b4394139863b075a43ac0268243033618c41e79277116e51dc35f8103294a021a39ec73d28f1183e3078a0287b70acc1ed47598eb2280a0bfc21322b100360bf91fd001918561db8614804b2d2c012477387964f92187c3c7061d1d6e3ad80008edb)) (q (ReplayFast.packedGroup 6 0x208ca1291ab2a1229520eac3a5048609b478e910f01c20f1c8ea8d130d5607544be927f21e60d74a5482f71ace358c6588d5d1a2200c443041e9812e20120c6d4452905027604b809d13e608f44f6409d813a02241e484d70bbe066c1d28d2d2af60f8ca8082eb086609aa04ec09d023607a404b80891c0a0f7c15d8571051e27b49a993890dde2014a7b845f031a50521efc5a910110aee04b8089239207a4702809d0b96178c42390b505760f0c9a989a68577283c9fc8a1a851f027404481e91c0a025c4f98a070f0208f668389fe813b02241d283df01120f2404e41e9847a02241d295ab01560de40f48dd105760a3c13842bb812e022411e95ab078a0aea0f4c23d011256ac1bc8097074a1a946ac95cb03d2207430886ac8d4b022411e95ab0792025c37387eb0daa172c4f985e3235621144239045216a083435246ad8d521ab211ec09701121d3c11e936105771fac36a85cb0bc6211485489f32b7a4e1437b8a52847b025c04487eb0e9e1b5437385cb2356178c11e8845108e42a485a82bb0dc21d0435289a713e60a0c7c546a5900e286a15dc08905760e941ef42bb81120e9415d81e5214a0de413642bb812e02243f5874f0daa1a942e585e3108a42a41e8824f0bc21b9c37091ab1f163f1411e82bb0afa1bcc3ea843f0cf619ac42e8fcd25464ce47d5931f1ecd1b8680b90bf07822832352c0890e9e025c1e490a50c8b1b9c322423dab7a08f4521466b812e3a8c322c82302e246ac78a42058ca6081204bc089012e4e7c322428f9ab20a3c85046458112025c1d283e707923e3c08d95be865f19e4043420b8caa10ba100d3c715c907a688d87390b8250820eac24303d2082c081903b0e05025e044809704860e94887826d03aa43cca11936106ae53143ed832f2a6606f20eac2010112025c88780e104860e9413683c721e61e2ca88832f238e0a7cac681d52c82186a0eacb81078e132caaf81d4865f344c4be8e26865b090c1d28d13043e09b20eacb4f16f207545ac4329a1e6090c1d2832d06560ca4197942b266e23122fbc2111a25155e3688b7e84d7186c13540f195424de454d4097812e0224078811b0bbe0f2495b93aa89fb161c91644fb80e60282078c0891a5a025c2658b9b165a1d3c0788bc70eba3b2a248c91b21c90f7e1e4942306ba0f8a0dec4cb09a62ed209cc6030bfe58ea04bc097027202241d283e30cf60ebc10086af0d3606f42b894f70812124424686a8837b16ac26587af202d04e604483a5012e0f8c1bc95590112025c1d283e307920f149f18138830b3cbc11d41398996134c6458b6718822d8c62b4017830a005a04bc089037a025c2b883df0bee02242b8855d06ae34b471391fb0d5e1a6c26985ab21fa405a04ec3a50bbe34b4abd81bf03060bac2198138812f06f404483df074a13ec2f0857d0cf60e942ae835906ae34b47138097013a08ac26582010d5e1c0c13681710b561a6c1bf93f702f247d480b83bd16b113ee175811b2ba2177cabd9501086646b471841bd89fa139404483df06b20d5c0de867b09f6046c8b88c2f04021abc75193d529ee47648f494148403132c3cc41bd89fa02241ef85f709ca1d3c1ef8359037a389c2df81e70146006c03880752382155c100851889fb02243a783df01120d641ab864509f6046c26587af09fa3e0a322c4d3160e2b440ea8ae08bef0bac08d85df2af654040518e3089fb04ac76944fb874a177c69681bf03064eac04e822b0f26034c05a826a89af008400995d107dd0fae3d590af0f3e42d442283ea88a7381c7e284fb1f45054e0ce815287130794a7390d6837b389c8b88b472ae104762d485a7162103d607880f51501022608e89f908a604740448d75037a13f426b41bd8bee06f4229811d0c8a16ac52e866b2bb2297c9bc86cd111a224441483dd0fde0e24a35466b8c8a047452c84c314b51916229811d0112178432284d72a9613f2322c5ab023a508c2658c530f665092235c3a108d5135e08d81e31db5114e04485e10e2e114c08e80890bc2135c2d58a5d0ad219143188a130b961d544b994250b86211452795472bc1191608e84d714ba15a42f0870908a616ac04483a9284a43ac52794450f49135e229811d01121784a4685f70eaa439436b8103294a021cac884d68bef04743c444d78996134c635446b913259ec44f44538112114c08e846b13f111fe2f189c1108911ae08e95fb099631c460b85a50b9650942f18c53108a508c85794c116b9078e0f187c516b9078e07980f5168904c623f8049090904760448131023a090c0f142ff8ce21aca0f1d55913dd047608e813103c6046c9a98eda83c7177c098808905fe27ba08ec6a50bc21d542e18089225e04742ae81310b5615f426b85cb03c6046c2f188470f3e58e406084a9094e1664246840d08d6023437f818d277a156a0c6c18d030a1c0a26bc5e1225e15f42ae85ab0bbe508c38c86450dde0bfc41893f1202e1a6ca52808d086219c433542ffaa8255641bc9500842f0ea40f283552b29078e2d594251029047635281310112178417f8755225e1fac37080890d4a04c417f85e10eaa44bc3f5872f049e12547e085f710d61d9c434881f10c6047487285ab076e19140f1843f09ae405c35089f283c7508c16a824f10620bac4278fa303c63d7c0f282f92c16085c7ca8e39237e) (q (ReplayFast.packedGroup 6 0x438c7e287131f990b161d6873f225e0b12432d14306163dda430c85110b9217e57a8165159d2176330913d054d216e572834f15e520c64188abc813b027455e40c9819203444f8485994f205949b08a7686270e847c7820d062519be0a2866e90970ea463280b70fe621061a482ac8a030abc1d9850090630d4455c481d920a2072415d5e1150120860bc8034903b207c9b7881d15d5207e5909369158d20769b48aba902b2c8cab58aec901f09243c4480d86aa55fa2aac5e10aa91ede85a879f29b519ae08381268b1f1ca43d280b70b1e551a28bc10f194a26ba286c9af129205bc1b8833323790cb65ea810286571c140284293935e26ac2ca810f079e066c8798d1322620cac196807d0d4e49520bdc6f52b79029606a80a500b22ab44fe817b0c2a2bc2052c5ab01aa05ec5788393014a071457140a5814a40cc06a817b15e20e4c0528517076e172c2f08a7f0a1a054ca3c879d052606a4a0581b28a2f03540bd8af1023a074458841cf876e10ac1ca9519063a073c9cb442b8fe2133c61541d1872a0edc2e5965f03a2145c3f990a9216a10acb2141c5838a31ba286c845124221320a9d0a9215e25d4af08153280d05ee06a80a502f629fc482866a82f7035458485ab01aa12bc2b48b0b02f63814588417b8786172c06a88f10a3a14345718b6327721bdc9c491f901fa05ec34a450d91e20c34266851315a5135616483530a19133686f8887215e1352257c3c3138a269a06ac0d509990f7e57984c513f1035606a85df13560292125c09f028103561ef84cd014a12bc125880d01aa203c06887b6901f130c1e180a50dd2135c06886eb13b61e72406c0d51003130c55740d581aa266c06087b789862bcc2588ae484971edc2618aaf098612bc2f08755014a552c6b9824b1002556c54c424b97fe571412587a50fe22c6477982ac90131bdc57644af814a2e0425787b789861eda257c8090a3a2adc46983c707421f1c74290af154e50ec61695e1095e0d4c5524809898644fc58c48078d4e428a3ffc3cb236d0bfe35382fe8ff70424086802a850b0824142935c8faf56ec1b68c64849731dc5ff87c682a742a485783cb2b7650eca408975049605e43778297042604b489785890b0e1ffc2be961d0ab5035639483cb04860eb44cd801501b60354086802b02a6005a2c2c5850bc51f5611386b28f8f0e8418947bfab764e8a3c4c13d027e010c0754611a1524e1458442f5a86a03443e34267873e1a44a1a80d10f3a1e8c17a879b0f92099a14ec29d2821117e1208611286909ae1e094e8814b09ac052866a84d702945608789014a09ac22f958f16211e260528ac104d602943c483c90bbe06fc696818304a62c249c284c711321e7c57e809b29da05023c4c0a508bf117c53f40a5814a13362688804814b02941d7c4c3158502961d7826b09862c6405284c30f7d029626184cd0f120f242ef8d2d2af606fc083818301a602940a0809b15fd1e262618a810782172c261851d19ee22643d58747278e50ec616820111ee1bbc0bc84af117a1e223e2c56915611efe55787b793ae2c623dad13d2c651ece85482008f2f15b453e4793a1524e14540478995aa45ac53b43af875e13342618afe8ecf15b455f43af84d61d3c1d383af0b82446a1d7c26b0b4e130c3a783af0b961ebc2f188470f3e1d9c1e08523202d1ba6a1a8aae875f1d3c1d38e051bf635643d7858f0d621ad434d92290ce219dc80b86a90dd20ebc178951e8f030f0453a4767a86a2f4a3aec56d0ad22c023add5fd1f911d662b48ac483b70f340ed40658a3a01923a1c0590eb51d06121935c8e73089444b471986b21b9a381c5d50e851bfe1c9898a8dc30ed459946d5874259f2356cf1d295100f601e87b48d4b0e744d140b7875202da194c393122909ae194826b0d490d8e2d48362865309ac194453781fe269a1b1c395071909ae26b826b09860d8c2d38a8116320e542e68ac30766145c8549027130a597a1b1c4d1100a135c261826b076e2b0c54085cd0b4e0e4c48a87af052644bc6168ad501de0d441b1813c84d714dc13586a589ae2c242e483b715822c441ca89c10a2d19ae58484cb13f914de135832986522c221a0c5ab12fd0ca62e484d715820ecc2d583930d42405c876856906a22c2c8978ad284d709ac26b84c30a6e2c62135c7290b4e130c2ef819b09ae2b0c1d9826b075a0d043d784e50b8244bc2d08ad506520d441b18270868323d4a12835115ca2a6456a818b068118461ce95cc89af2bc42618af288bf341c5844341859255640f2835506f2091c9bf83410dfe02b2219ca7f07bf130c5404329848a091c24942f7875257b438a81e506bd0bae1a48714851f0ecc14742bba86a2a8a147c2af185509ae5178aae83d30d3c9e3909d03d108ee06981be83d30e4444441d58dee2b7a04ec34f1575025e5f881a8811308d411d804701450166044809d273e02243a7809d0486025c1d285e103d2443c0708f1d04da0164879936106ae279c3ed866b09fa2074194859f173d0166044809d03d23c7488783c7048609dc04b83d103aa09aca878631295254448e38d51255251746a68d5d00b2195493a426b8112025c04e81e903aa0e94121826d1e3a443c070874f078e09ac1479511140e0a7caaf8780851f13940cd85df022a0e2c1698153189e573a135c5ab0fd6) (ReplayFast.packedGroup 6 0xea40f280c506920d3c57682c90602056c30c80cf876e1e743cf820d2a2503162da83b70dd6033406288ef12a61fc485790a9019755a4434403b83da00ec0678af1076e2ab406589fd056a30ac3f9879f01d2031ca488ead0e9a2c42067c0cf01960f7a067c0cb0582033c4f88ab7076e16cca9a8265146a55943ce8a7306920d3c55290a915162a9c9d282090f1a128a067c2c1076e0e4406582c3274a128c17d82b5140e27bc8b380cf112627b43b88c6f10850bee1db8c2b0fe642d48b382f58ec6281a161c899114242d43b8916718560ad450342c18e9a032c17740cf819e1fc4adc8c6f13ea141c4fb40cfa15e42a4a4089750dee08244fb40cb81962ab49b48a7f0bb22bc41db82c1162213dc57182c3161a033ca36960313b6221a161c5d909ee2b8c6e682f515a50b06578839126d229fc2de874d05822c349b38b0b05861e743f88c7918de2b4c57182f58a0e2a5a161d0a90a4642fa160cdcd223a2b4a065c0cb15520b044eb8afa85831d342de936914f650d43ce87a1215220a488e8acf05822bdc2ed93670bd22bd42ae857302ca1b441ff8aee858317641e186f50357148c3a540cba6d2032c53985b50356099455b429190c210d2132c5d9174613dc5528aa70a0e2a2a0d5c0cb0e9a16f41328ab30bb617a42b981ab155509966e6911d154906ae2608aae8197032c4eb936903550956a1a879d076e276ca4240cb8b7a095488e83b726d250d4a42879d06a2032a12ad3690e9a275c0d5c3b7151250d4068948509621e741a495e115d9052e32e82a681970d240fb95e114ed03262708400807707b401d814b01922af455189f32be6032c1328aca81930f7c064850104a9032612a80c9035609ee262873e83570abc12083b3140e16f43a685b5255e06ac88d83ab13e909963a68f8e84ab27c42628aae807700ec0a5caf1155a2b042a78b08819f47cc585403b83da00ec06785b302962af455183950d220edc3998887112642a43b893a518de207ca118aba8297052c55483b304aa2acca1191f3154e1044558425587661f7c9d2414b8a02459c44390a9270a2bca067c0cf13ae2a8a067c5b3019e2aa44698a73204e2e8ca36954f156203ec55982fb092e1c44ace40fba04e51b42ec839507661bd49d2938927f6226407d828304f61d8434a814b23e9033e1cf8691048214044718a7b077e459c443888f215e42a418e820d0f361f24a1d8c2d274a09940a580fb01ee033c006403b83da00ec0408afb156e2b2c2a78b1883b32b542608ad0807707b40ec8af1155a2b0453f82af00762c220ecc1d9052216f43a68255223a2b3c5528ab9076a28720ecc1d905232bec55b8acb15120abc01d8b1883b3076412aca7b14e628bc53a41d985aa076441883bf04aa0d445549435041a1e7212ac3511552034412085b5035507663a681d905222af412a8aa285230a4455494350f3a42bc8b58af285230abc2f341d9864221f41df83d311c62aa41cb8241286a0bd442585d90f3a0f74347868b03b20dac85790a90f961ac416182c1185a1a6c07d80f705221d2c33186530bf90f4e1df838f07a617643f890af185a03bc87690310d361f542c64321864221f655e89b715450c861df83211552179e469888286434abc54941ed961e07b419085e717022c9443e8a0500523b8456d487d852644fc54345e7961e2b242f38b25162e21e69c287df99ee22622f3cac903da563c543874f0fbe381458e8c7910fa1e72190c1ed161e2ad419085e715b600a45028b81164a4d845758889150e241443c4889873e0f1c9b691668bcf2c3c2f388891569179e0f68b81064307b41908a870792179c56d90a5153d179e55a8b0f0bce222659286cf27be22441ee94348bcf0c84543958f03d90c865648ab503da2c3c1908b2511122b6c9b08aeb0bce4ee2444cab5077e099e120826686432b240f6874f06421f7e56d87bb15d61bdc4ce8b1686432b241df888915d60d3415f86f70bb209ac44c87ab0fbe1d2c616828d064122263a783a707ca2a7a425c0d12b3650d2280c5b30a010a26144831c842b0abc1a582bf0429209601d8b1683db2be458781ed140a00a4a4d8ada903b4f442ea8b1687d3571cadc41ed87d220741218825164a16cc425810f03da4d7454f484b95f22c945438ba303da2b6c3aa8d751095209640e83e915f2266c060886b0f3a1e7c85787f3104a2a1c087801529f623ba412c393104a31bc5754825904a005240ecab5103a275c592481d95f22ad41c883e904ee222408783b711462bac63787f121522072451c699164250d43e793a491132be455a8391150e0ed44448aeb29f65722446d51d27a122265438ab507d250d43ce90a902a64f0c59048858d424e142ea90ed05d622620f6caf915d653ec44481ed0d9e2b6a1f4caf915920e4c1f48aeb18de1fc48549385162d0fa657c8885111a2ad41c98ac9112e2b6c58b86a1270a1754876889906922a7c3cf83e903e1225e57c8dcd2aa922365648a2f15f122164428ac891132be41ca8aeb18de0bdc3f9488590f62a1a441c5b507660d446e695b90dd6254c3f880cd018a42bc854886890fb42bc8b58b1690f7341c58b487980ca2c8243bc39923a521c63a8938a90d716d4b1c42ef81920bba434d43b185a52040a280fb0dee0032433cd0715e51cfe21d89fe804b1bdc01247138002)))) (q (q (ReplayFast.packedGroup 6 0x21748a142b7969623ba156c3b7112908ee4298c78842b20bc06e4091812259740114091956a2b6c57c82ad04762bac15f83b1072e56e437b82150fe2024408783cf2b3e1e6a156caf904762bac1f48a8684771b1411d8a9e850f043c10389af26ba0604124802b013204fa11dc23b15f10a1625391e5170509ee1e18284847708ec10483932b4209ea142d0af215230b4a1d80ef02f25034aa1820c84f72b6c6e688ff164240cc543426581ba057a10bc3cd040e06ec10b813c84772be455a8ac904760abc4128a868477225c56d4223a3ca129a10bc18101b9057e25384a9082e123c015400d82be003210acaeb1592085456d420d87960a120f6d279068d07760ad895283b71c1434b800083b30d2c17341cb839607343cd41d3869a0a1a07ac0f5158603cc53a41b58ba21bd4298882d26f506661e18780832b174437a93ff0a61051e2e885d51629031627084fe813b0c6c0da406582b64df201dc5df0475008e0f6803b00460c3c0e9809d14fe2b049d487532b560f145718b1111e2019406293b9161a2c2c24b889881d32b9437e8b14813b0e949d487532b5a56ac1bc83c5013a29d45408a790d421bdc7ee92bf0001027604e90a728d61e7485485d905ba0c4c55d409d95962c640ca8aec804700ec0f6802301d21d4c04e8aad07ee27f204ec03b03da051c011c753013a4dc41d1837126d221c41e38023162229fc56985b70f7d008e04e936910e2066404e88710ea64dc41d18371078e16d4011879d286a2adc3df8aa480470274438875326e20e8c1e185d906e2468c2f883c7215e42a40d980ef05520a8c3c4813f0d3600443a581dd0ae615d401180b6813b02745568ac10ea607645888f8f0c22133a0ecd1e727e6176c1e2832b161902763a9809d05dd065637b899c828f1d4c17740fb86ae468a04ec7532346027407d8147032a4b441f383c9033329cc4eb8a88832b027407d81470ea6468c2f883590d6a08c409f81412ca202d4075811f002659e4a3981950b72151401188090001051e04091e714f2176c0328a8481f71d4c2f885d9078603ec35a814701de06cc3d587ad0f3e227c15d93850dd1051e09e8789027e5944008860481f702741e191a30ea617c41ac80fb028e008c9b385750e0a00040b1818d04ce07620a3cadd15962adc22f8aec81f7468c1ac83c30ea617c48f385db0e0a000407d857502c606340a381d8831b1bd45594147873250d43ce83dd215e051a0b1c6f5158d051e120916b06d60afc57240fbab4615e205bc6f5164502763a987bb23460d5c1e293f3154217c401185750d6a1ac432b95af0cf9008e373802313ae2a92011c6cf004500ee0f6803b013a02dc57880fb031a03ec4fc93a915f62bccac385d50f3a1e9c85488931e3a0b7486f8adf0f4a2b3a07dd3a915f616cc9b48a7b01f62b7c9dc8b6311320bdc56740fb84860f2c3df955f159e08440a784da816f02dc1db93a916225594569955b152d03362dc8518816f033407d814713de076c0a380cd076e27bc51a83491de63c7405b4147819a063407d81630332051a0edc3b708ea0edc57285d52a6a1d94a9c879c83330edcaad84c52aca2b520b1c5d90332076c12183cb2b761fc40b182ac833316ccae285d904862e8c27b9559159903ee9d48a07076e28d41a88aa12ab62b72066c24327524da406683b701f6559453b955914e103ee9d49369019a176407d819903b713dc548419987962ffcaaf87f104220ab40a7816389b63bca07dc2432b8a55640fb82ad0fe21f5c3f940cd95120334ae28aa0819b0094576409d83da00ec04e8af116124ea4588839515820eccab28ad30752221204ec1ed0076027406640f790ce2af2066d3a915f62af443c8af281970e844a040c587424f3c9bd8163110e42bc8548c2d01ee032a04ec1ed0076031404e8a8d04f627ba04ec3b72752033407d8acb13e6559451a8ab9042e027207dc3b701f654f40a3c395076e27b4ab289f503ca57b444c87f3274a31bc42184a281f74ea417a40cd876e17640668acb13e616cc5d184f715722aec1d481e505920d5418186c72a9e221c85794af1585033610685b3072a4064813910928da1cc44fa8a010d8e18b2062c1ed00764ea407d80c515420edc0668349069e3bcc5388a910752508c38a82b7153903361db82b909361baa062caa1151a176427b83950b66409c06787310c321b1c0ad80c506923bcc0cc8a90818b0e54067946b018216cc5d183b7018a23641d49565072a580c37f86eb07ae1b2406687f304e21e7c17b823f0c320c343b08147058e143c0b340fba75203ec0ed83950b660edcab28265018221ac375879d0f4e0d248548893274a1cc43638dbb14ee088c0fb4265a75203ec0ed83b72aca5504161826515710b0e0fb86eb03ee126c15c4265876e55941328349058229dc2ee83cd028204f40df80990cd50b060f290d7071231448054265876e559447787f121525504ab48a770447508c56c41db876e2b2c544839303b6030406d86eb0b0246120edc141027a026408381db16322bb42ea86a10aa503ee9d4820d0b6603ec060886b0f3a1e7c3d390a90fe6224c111948081f7176427b85b3174603ec55d8ab906aa0b241d481e5130e0e2207dc5b317460e5481380cf0e6251b430c86c702b6550446c8ad701f642dc56c420d9596243c441839315ba) (ReplayFast.packedGroup 6 0x2b1c052965d15960e842a58ac508be50943d4915f07e62aea06dc03b157a0fe406d445f8aba07e43b343f9957a44bc1db875914ea2b142d29017282612e456143b18b4e0eb203cc3ab02ed01962df840909ca3a8ca0b82190db20bca01dc03b00f22ae403283af875e2b02032d58f26c22b0c5658abb0b524f1c1d088990ad61e7c85a8ac525aa131c3638065157d01e601d807915790a7656984c315a908ae181817504564ec201dc03b053a05ec56c429d853a0ec41e485df014a34b40df957b020e060c06980dd0282012425343b1807601e4567438982f61d0a14ec03b05390ac62b286f510ad0a761ef89f4849b211c2df879f216a51bca3592d502b6030436384a90b3216fc303851a83872bec57a860d1551061606e814082f716ac1b240f18e0614ba064c5ab075900ee0bd85ab00f20a7401d958f270a226c3b584c715de03c41e083ab225e1f74afd8af50d8e032457b942315be0754391872115260d24336809f2c220614357403b853a05ec03c85ab00762bec1d0938511321e7c85a93790e622bd436384c715de0194078c4c315e101962df94f7081253cc2cc80650a3500ee01d83c9214a130c54b403b8792429455093851142226485a83c9214a0e8407884c707460f2485283c1033600ec54582410fda0af40e194f71529070e2ce824c80774d841e490a501be00ec41e93bd07f2070a14ec07915e60f248528a98839b07e4644417b80f205ec13181cd099659744fc41cd839a098e2658804839b132c9c28899216a281c4fc83c926f2280426389fb29e6102427e950082f705ec58484d113fd05ee2d580790b9605ecb2e912f14b657eca0c95bd17da1bd43a1417b892a05ec1c48743155e27fc120839d0782172c2d58833018e0ac414e879d0f461a940e690a90f921d1c46782630c961aec34e862b0c7a218c349870f29dd0e262ae85630abe27fc58c83b103f22bfa0bdc3c10b56405cade869d0d3e05ec3a189ff0b9616ac2f18847216a1e7ca0c838907421cc435b81b682f716ac0bd41b78b9616ac2f18847216a405c1d083170e62274c0db431b8806171cb139419140d01e618d807915710c6e03c85ab0636029456c83658aca05ea18dc3930b560ecc03c831b0b920d9435090ed202e131c2b28569218e2b640598ad6863701e456a41e981be58d40ba4079863607a403c80a508bd01e603c845f869a2b1a06dc5ab03a22b2a03cc3d10bc201e41d480df08be4e3c06d9541249a1d541bf8379048a034c24887dd225e06bc9fb8447109d01e62d585cb076e0744565912f28462b142b4807889b742a421541e983d20c6a24dd435156511d60f2817487ef15742b292e52c1a0fa60fc8b2283e70f4442d40798b560e4c1e89165071a0d3c03c41e987d207a489780a52c1a16acade86f5082107a60f483e9076616ac0f941e987d244bc2d581e9284658341fb847483d3172c2d583b307a207a4189942500f107a62b487c503d22b9a1f4c3d10bc21d541f4845f0b5602940e88b23016e1594ade445f8752091e358938f0d6a091c92043e987d204740e8845e88eb0634ade43e9872616ac1f482af03a22ada1f4c3b307d20f6222fcb11145e2ada223c10b04a6037438d43f9803653cc47d42f183020b2a0f9c0db225e0eac06f85c321ca05d49c7924d297a55049de84910dae0bc417c84a906f2091c20f81f30b32053c338960d07f1070e129813b2ace070a208c0a508032c341ffc4c316290fe63fe86ae80770ea49c780db06f2091401d43f7851e1fdc3f7854f28f22c4c2af8b1487d316ac3f9879f2c7203043fb87ef0fe242a41d9891902b6172c9c28d6d16321574b1486d50d8e4ed4589431b863627cc18d83e90c2a2a8a1a6c56507ed0c6e1a6831b14924e1444f87ef0b56153cb2c874314610c6e1a6831a87bf132c56a431b87260c6c42487430fee15943f7947486cb0e5c56e434d86ca0d341ef80591dce0f4425183f78b8e0fe2187c3b3061d0fd6534854f146d0f7e1d985ab07ea0c3e18785cb07bd0fd689787ea87d30f4402c84a30b8e16ac1fa83d10aca128a1efd165072227c21e9c5cb06250f1602191e086cb0d941a643b189962c4a1b2d12f0b560ec4426877106c90ec62658446875b5964ad28844869b0d3450383978b5207421c4c83318110d361e885e10eaa56da1a3c5e125ca15ec7e4431b8b56426c18d43218e2a211a18ec7df26dd0c6e2658bdc862716ac4c9430f85664002181c0df137e05d2180cef105f7115423084631cad0bde029841c8137026c04a802a85eb164c0df42ef875a037c8758175271e091492682ef0fb644bc0a0813d262a025408f42ef875a4e3c12280df21d6050409e8093023d053e0cd88b7029e0914069414f82b2094c0e140db81b652b200ac729002a1e94086814e8123024401180df05de550454f42ef8122008c06f83ad21d6597457c8b171592577c56d85d50d420e3c87642c58b820b1214ac409249902460488ab4813b0f0c12086a101fe1d8404e82948123008cb2e8af905de0e441db80910756008c3ee86c7225e2c742d880c91642508c57586f718de1fc4854881c85df008cb2e82ef15f103262e8856109c24e9406488990912209c30f8ee485df0e740488a8705de2bac43d8ac90a0e2a7a177ca870dee2d2c63742e78c7e04fa163c50909f90b0e35582a68577)) (q (ReplayFast.packedGroup 6 0xeac3ee85c30dba1b5c08186870d5e19cc09641a982d2062616a801f00ae043c2f0875507561f742e186dd0dae040c3578687025a19c40d441698bc2011428e85a305aa007c02b810f2c1a18c42e3874f0b56178c423813b0f3e42d42658169272e3cc44f84057808a1474b0685e10aee0b5400f85c7079e015c02385ab0eaa178c9b0813b037604fc76984b9096a01c47e18eeb1f61015e16a801f0c6201142e3851d079e178485c81bb0b0e164c0c4875507561f7436e86d702060aa41538387100e084c02b41898bc258342bb82d5003e48149b0874f2bc629acb0685ab0bc6211c3cf81c1018212a20b4c31b1471015e1af805682ab07aca96900a80b34dbc510405793aa44141bf8154808b0b5400f804507464dc402b804505aa007c3a78737021e26ac14993610b8a16ac25f8363036e178c09e8429108d015e02282d5003e481405281af0bbe0b5400f81890222044c0b48045120a0f3c05481bf0222044c0b485bf2cba241402c80d307ea105c2ae8057018206f42e585ab0bc6205c0e041bd89a6132c45a8bf4835317840de81a880af04441d180d3237a05ac02b9124835f0b5400f8045240a0b5400f8905284606ba0e0d46b2ca628e20d7c1d50b5606bc26589ee835f04eca3c41a9896e28920b4c57127fa0fd40b4802a831334b4022405785f2015a09dc7b31089011620882d5003e070408785e10c62011402385ab0eaa2c542e481b717e2178c423879f0352030409d81891e0610c403a83fe831315dca79857a808f0eac3ee86dd0dae040c34382a70d5e19740564045821e0f3c0d786990312060c06e829902760fbc04c8047008a0d7c805821c87ff2c541ff912a88633c0c25a907287ff12e425a90870cc241ca14cc2490531070616a801f094602943c581c10aba0fd40eac7eb09961eba0e0c5e105aa007c2ef83cf21721e2ca1181c102220ffc2d587550eb600041e981d103a90ffe05282d5003e17841d5912f0fba1b7436b81030d0e02b41ff84310eba1034a0b44318bc2029416a801f225e0eac3ee86dd0dae040c34380ad07fe19043978013092a09dc7e08fc3096219fc349886310da1a8c26384b309963ec421889fa89ff18a433f96710d2512c6314862b1f46454c7af43ffab2215f21fac4e518150fae53d8a8300962a2207ac0f526a50fa69cd8a8887a7281c2658b1881072f84041401f803e05ec06d43918f9e00da1bcd56b15bd035606a912f15e903562d283ac818755ac571401f81aa00ec06d80c30b960de454283bf003e2c3459187c7215e42a40d89481277205e437788bd15d10de62f0874f1bbe1eec2d5860f284a2ba21b1cb0d06c62aca00fc1b7003d0d8e4eb8b22836f17842ae860f07d24b9206ac1b7092a0352144c8472cfd06de06d80c3036e0294b2e8289003e0bbc6838675068315b457f4289814a59741a0801f8b560efc2e689a70bc603fc42282ef003e34ec1d0828915c90d0668387ae836f030c06d803b036d0ce6052855d2c0a01943cb41b7814a597454481b72c0a19d43cb41b7814a59742d58a8906720f04ade8d3b0de61bc434e81b68673172c2f18847216a1e7c42290a92caa1b1ca12938506722d62190ca7315121b9454142199416132c59d40c384320ffc10c80c316190c3e1d085cd134e1ea42f18817006d091e1a083490641086606180a4839b0e841f540c3848e086406d837909460c3c06183bf0b9a0e441ca83630a3e15748b5856d03990d8e2d583bf0b9a13fc4d38363055e03fc1a4832118090e462d583bf193a03fc28a89a7181a0a5464640c38b560efc2e68391072a030c2908500818716ac1c880c307e90e461df8ca1193a15a429b430fa25e16ac1878d070a0102769c28899113a227c3e687ad01390bbe6838b18848f0de410c80db00761784177875507220ea4123874287230e442d584e50b7e0c3c1e9916b08ff074458c43f5877e17342d583132826178c15780ff108e3024a668c0287a715743d590af0fe20a3c0658ab687230e44194c5a90b4a2c7a187c3bf06510bbe897830f05de16ac1c8c3910b9a504c2f180ff109a1dc41478aae861f016418783918f8a14543d7430f8b9a0c3c2d283f51366132c1c88c02861f57fc18743798432219c06d42f386f20db49c787428433036c01d821909462d841e983b305e616ac1c983d90fe61e7cb1c80c129e62da42638b7485e72decb1182f287a70abc597847516790bce2d28b750b5a11fa10cc4b10b7e139453d83d30aba1e5c10c8ea308121b64a0b82f287a714641e980df2a8220f4a798531828204f403780a687a70ecc53982af07a514661d980592c020f4a258c4b114f614641d482450e851466b028519150614c42f185c9150114c6423884d216a1dc4a36828f168109169c780df048a14be09e9391028112c6297912f2c0a16ac25882ef28f221343b8828f14e512c602c96010e7a12c2297d12f16be1e0c2d28d3b0d422d7228cc5a90b4a2dfa287c3bf122914062b48c9889ff173418944b1876630ac53944918626296a22fc3b50b5617342b4897328260d043d4884700c60d3c3cf800c86430ea4190894c87f3034425843f392225962175c5650805030e1d483b50b9a16a42f1834105d6211a01bc0630cde069a006c39d2ca6030c0d38037001903261da80c881b72ae401d80db14ea17342d58199075a) (q (ReplayFast.packedGroup 6 0x29da07ec2d904a903e61cc884729422132001c0f9000501961d0806481f312ec07e80f90fd2198c29586b909c509561e0827c848f17fc300833083d705d40f5822981be496a046c5b7011908760528af682bf16fc0af42138b7e0992062c5af0189072600781c883b30e3c0ec42118ba250020f5c30323d907463ae9528803f0b5400f41c980260fc20e1c5ab07e506f65b184cc83770e642d2816502d317340b485e283731a04351848b10e906de67c8bdc831b2f3c6838bec83131e7485790a9062905fe15f834b0645054e4ae8898829b0cac501413b8076043663c879f0511040e16b888681ab02fc08640c98b56030e1df83ac816f221c44890af07ba06c4056d0af0366072c01b408d87421e7c85a955d034d01968fc938907225202031d481287625d437787b480af28840128a22808b043c09f40158656128a006c00d05aa007c02385e1008a0054233875508ce552ca554045808e003416a801f008a090c1d4938f014a018c03280572ab2023202bc063008e003416a801f04860ea49c780a5008a019440a8057037606e406185cb15d21f1c8658246811b55ac54e4065814a29fc5428a89063a29e2031c057001a0b5400f8047048601142f082db014a44bc2bb960d02a5015e00682d5003e011c1d48243008a015c9c78113014a2a1489f8b2280af543c1e382432aad011e00682d5003e1784023954b00ae1e946b9858f0ea9015e00681130e85011e006874305aa007c2338112801b011c2b2800d024e003405280472bf2015c02282d5003e377c06a80630aca029454282551619018e00680571bbe029406a804502262a145868ab307f22ba202bc00d014a5834023c00d008a0622006c00d008e44bc1fb800d0aba011c032912f00ae16ac2b68aef03a22c1a02bc047225e00342b281b7008a00342b280630ada0b5400f83c70746011c89785bf0aba13940328b0700ae2b841648507093a585c3db40578b5223ac27982d500ae007a031c3391509011e00680632bf6011c194856903a22c7a031c00d008e0114b0282d5003e0f1c1d183290b9a15a447e8b1f00ae135409d405787421bdc74291f927121e7401b40478eba0b5400f83ab0fba023436b81030d0e5644056400d808e1784006912f016e1d5416a84f30b9a16ac2f1884521523f2400f806307960b249e18c0f0692015c2b885cd0bc6211485783c3202e457ca1d8c2d0d361bbc0bc80ef051644f47de84bd1632597c57940b7808e003405b85ab06a60b5400f85cd0b0902de2d5912f09e60b54031c3c3284a23741878aec808f00348978045151216a42e59425037a178c53c83a3108e0b241a983e8801b011c00682d5003e09dc02283290642172c2f18847078642d480b915f0f52269c32580b7031a0e7c18b873113a61a2431386b70c8e190c43786a309761e140a6852b26f61e3a006c51d008e0ca402282d5003e0c842e685e3108e42d406481c3065217342f18845215e50ec61680630786211c3cf8393071a202c1a495e1001904ee5768ae70e0e2a9a064c0470b56011406485cd0bc6211485490af287630b4a4090bf02f21bbc45e84b90275003657388dd001a2a9a064ca8915060e8436d404785aa007c1d5965d0fba023436b81030d0e02b402380d50bc215dc02282d5003e05fc0a982131ee207240648ab308be2c6a0a9c1930e0a044c799800115d20c6402b40d5808a29ec57b83c301a9011e1d587dd05aa007c36b808d02061a1c056965d008a054c0bf804701de16aca09417f808a0b5400f85ab284a24ec47a8a790dde0d241e5817e82a7178453d85cb15ea2bcc2d58803284a132c4228adf02a627e20e0c3cb04221f4a0dec5a90b96178c423879f0e5e01142f0965f0eaa2cd41cf83171e623e3a061c0a501862c320ddc37915ed06e61da83bb15bd06be089870500aa2ba20c4c5ab0b96178c422884721521e7c0c493c30353029424d8b0c831329fca1a8a72817f0924084848f01ae02fa086c09b027e050408680dc811b17fc300808c82d74664af441699256211a093c0a506c50476226906c814316249d9405981422ebcab0405791ea2bda022c0450a3a0b5400f8057068e155441c8127023a044c02c810f040e0bfc76d912b1f7a12d43dd847f15e5049e08982f1081216fc1e7812d0db2139c166851b02d608a408a8127067621ca0aac3cf0336090ca4683a9065a2e5a096c4ad0bf1015e02b82d5003e04b40878058825b0b5400f819b025a17849b087090f4a015c3aa83ab0ffe09243c48058825b0114089c51d0655016640282630f31015e02b85e100b24d8438b405980ae178438b80570b7e0b5400f8631008a171c28e83cf240a1c14000812d021e044c02c815525ca05241488fb10a5a14a479981b912ae12242d5878482ab1024a0f825f2c323a6a02cc2d5003e015c90283cf025a043c31880450a3a17842bd805904be578c17a916c80b301142ae82d5003e015c902812d021e18c42e3815523c238c402c415580ae011428e85e10af6102416a801f079e275427e81be825b011428e82d5003e18c41e790b90376164c4ea812d027e01c4a7b80a6825b1474a5a89d50b8e578c0718e211dce01662d585e3108a42a402c405785aa007c02b8111079e04b40b4820906aa20340938155283600120b4c12d26c20622096c5e105aa007c0b481a90eaa) (ReplayFast.packedGroup 6 0xec57b40f9800603e407e856509460294a1180b32392046608c879681fb1facb0681192846581207cc5cb0187159410e95fb0e86128c059830313f1000e00f80c301f2000c2e585ab0732178c4228847216a049c09d83bd057e405c3cd869b047e252407e413b94f205ec4828ae8824f030c081965d0b5603e4a128adf03ee23d2001c0c30242173400f82770b560e640dd81690bc605840ae8845108e000c13e40f981f2007c13b80c30242172c2d583990bc62114423879f0e3e31e4b2b816102ba000c85a810303fe03f68848a8881f3030c081965d003e09dc06181210b9616ac1cc85e3108a211c3cf871f18f2595c0b0815d000621343b880f902f640cc57b86bf11e903e6adc8a7a800742a485783c3185a50ec85f94810396000a070c0df221d030e06180e10b9616ac2f18847216a44242e585ab0bc621148548a0715da50649b78743156d038606180e10b5603e42d5801f0b96178c423879f0e3e281c06080c7221e2ada07cc5cb05f9038600f80c30b9616ac2f180e1076e23d449d80f9202e0d24377869b25a62a82070c5ab0b96178c42390b50186442457d40c38186036e5c0801e8187172c06d85ab0bc621343b880e101860aa2070c5ab0b96178c423879f2cae1c7c42687710fde0e644f889f9076e23d461582d904a20daa06dc5cb01b6007a06cc19b0796090c1d2910f0716038406c82cf022a17dc01540db8b56178c423879f0e3e03044cd40cf8e8606a2061c3b7115256e4552403b8ada02cc577401f8076030c56380a51586131c55f801f158a02cc33a8aca803f04ec00f403b8186007c01d851d02f6033c4f982d72cba099a067c01f0a3a030c093803a8193451435740c3803e00ec06180c909961344584965d1632048412a87430d9e53bc55740c9803e00ec06180cf0192036c0bd8153270a2c54a11820081b7030c00f803b019e03240bd810305aa563c1158b1916462adc9c29423113209ac57640c9878216ac4ff86a1270a131c1cc80c9202e22644fd855d216a086cb2e8a06819f007c01d80cf0b520e6c39782d502e21b3c37387311e2a221c854938502c9033e00f803b0186563c58c896718f22c7a064c3c101b5030e1e085cb003e00ec06184cb15e60acc268831312322c242ae84d302b6059402d8afe8187007c01d818d072e007c01d818d01fa172c0db80c302f616ac0679479029e08640648b188433172c1c78219047b2c540598340829f0a54179814f163207d62638b06829f037c80e8599107a4ef414a81f505b64b941bf814e84331a843b740c3803e00ec0c68dcd018506de00f803b031a16ac2e5801f0076033ca3c8735270a1eba0c6c3c105aa2bcc4fc86a1270a040c2d590171132131c2ae879f15de595c38f815b07f6217a07ec3c10206036e05282ff1405033e1c783c1108a211c426879f0ee2595c1ec80fd07ad03262a78ab681871d0c4f889f90a9e27fa00fc0c914ea0324061801f0206033c06d8a89036e19d40c641b782f62a120c6ca7d098e2a0206dc1030b560d945428a81098e02cc53e40cf950629dc63c87930f39032606480db0186040c2d580cf1586062438f80c129e61d9c25740cf81b62b1463c81891585032606180c91a0e007c56a88f702f606f2064c0c3003e03240bd8d070b56040c1778b1515aa5974059839910ce2bfc2b6850e8193030c00f8d0702060bbc5898ad52cba31e41cc80cf10cd030e0618a750186007c0c680c907a227b417481b70bda070c33a84d314f9070e1668a76836f0ac40c6c0c313da0324174965d1511032606183c113da132c1c485ab16ba259410c40c381920bd4064801f0185032611e89f2818753043d590b50186341c56a93f905dd030e06181c30e8606dc4f981191579030e17c80c3019206340dbc74f2cba029438e418d801a0efc25180a50166341c14194c10f5642bc3cf87f1031a0a3c0db418d90660632181caef0ada0aa2141cd07077e17342d591c9134e405c141849085ff0ec44fe40c38b56030c3a142f985f20bd426587af0b5657fa17cc3c30b561fac07a89a685eb132c56142d789a22b02166d5b515050aa6a0c8aa8853b043458f428986ba02aa023c04713e909f63cf871e84c701c40c8424d87924cf20b2c1651625080e06f899a83ff043c10b417b820600340bd965d0b5607fc56e83a1001a171c28e81030bc2080a0ffc1ff049a040c0bd965d0b5615941d69659284a0f0c4228263151242a4a69850c849b07fc081817b2cba16ac1b28aca8407152cb2c824d15ad05ee006817b069a2b3a0f5d5c503d503de07b8a7a82f705ec6e6856514f61bd41e1938922be080c25a8af284c707fc576417b820614740bd810f042e06ba0bdc51d02f6049a115c0df04563ffa12fc3c1220109560ff8b188207029420081c30206003453b80a5150a0a2413e8b81020629fc2d380a5150a06641d6410384fa040c13e958f04aa098c13e958f04aa097c2b28410851307fc544427d801a0a7426b8dcd0821099e56381ff1595049e5638dcd1579040e14980a5135e043c08194b50f11040e5c08293024e1434143869b04ce2a5c13e810322cd09f62618b1884cf200455642658216406c038813e84c70ebc20883c104c64404588426389862abc1338b1884bf104421983a507920f8c1a4825f09864fb458c425fa7da2c4212ac01f0076))))) (q (q (q (ReplayFast.packedGroup 6 0x537c0c842d986ae51fa168d6070e250aae3a980ea84fb420c2259070823b0b6408e82db1cbd03ae1e383e706de4da4028827d05120aac07580230b761da49ee82cd0b22064c252815901b904268a0914281d70f1c1f3805105120aac13e836f273e0b449b4809f172a04fc0a081930212013c01580eb02b216443b442d1878e0f9c0288289055609f41b7936905f60b4405f85bb0ed200ac9ee85912c3d0b4617d8051078e0a2413e83e706e20dbc055936908364d9c0c993ad0ff60b4217dc051078e0a24179c099051d0b461518225027d09f61e389cd02e201449b381ae84db180cb544051825a468c1a4812d04da0144377827d0d9e1d4c2f8855d10fd09f61ab812d078e4fcc550426da6c209b4096936914ed09b602886ef025a0f1c13e8335271203bc151837104d909f68d1812d825a4d840e1412d83f6080c02886ef2902226485a90df025907ee0fd8051078e09f41b489af2276257a0fdd54906ae08240289361078e0f8c879926f06e24d749f28109000b197c3558235000a07ec40d9270825b000c0c6405185a20bcc1ab83c727e62a849b082f306ae04b4547936900a2437c44390a9217e1a6c3a986b080a347cc0288a8485f353dc01142f18426008a168c2f306ae059213ec10f04fa0a4c10b880e84fb0f2c087901b0666257a096c2d126c21cbc011827d0b761da42f893dd0b2204b42bc427d8e5e09f2168c2f306ae0bc2096c12d0aea1b9c16842f385e602aa17ac0cf1d490bce1e591bd06de0cfc10482f18ea605920f6c3cb03d9031e12780c71b7109a624c8ee3144e07d2029c26912c6014c85b42ef8ce60cba175c3b7078204aa174d56503850b6e16c844b1ccd0b6608e84610892398208ec46508c6047216bc589233d0b3e3e9834285930c24164835e800f47cc003841e83430684828425384a61e1a166c58b21e10afe2c58a2a837b372c0de42b1910e224485783dd293a502cb1c421184224e92157c8350fe90aa61db888c853b0e842db86cf008d0a5683f908b089e424a144c9cd05110a3e0278140842320d410842858bb61d4c3b44283a9ee164c376426d8ea64dc20eec1ef1d7a0e141b9826d287d03fe0e480ff03b909f637382331fc1083e0e28351038609ac001818d0046059410e834904fa08041078203076a10ac14195e103fd0a0e0b2826b038a000c0c6834900460d440e1827d0402087410782030a2a049a107c0230006063413e82010592083c1db842b21520a0c0ff82af299e0754178821285070edc81993a5036d09f606f82c084d7071409d835104cf00a40e1425589561de44aa425188f6012420f4091844a13ea001c003012108e60018238847b000c65142338006313210ec00329f5086e00194c88433000c8d0420380062a1a100c003156907fe0018ac883eb000c26e41dd800630520edc00318a907560018b1c839b000c63141cb80062dc20e4c00316b5071e0018b52838b000c57c41c380062b6a0ddc003187506e60018906836f000c59041a980062baa0c6c003164906260018b0482f7000c59f416980062fba0b2c003153d05860018bcc82bb000c5e44153800613620a7c00318c104ee0018a048257000c60c412780062c5a08cc00316ed044e0018c82821b0f0c2ec849711321eaca4081b10dde2082081c3b7038d008e001802281fb15cc2ed93c081f31cac396808681b70db47fa4029800600a206cc00303b5033e452825b04ba3a72058c5d1076e16dc21589d7215e42a4a1d8c2d290242fc37d852b0fd202c425d81b88083010486f40cb93722344000402d805a230a062c5d92939030e0618b510d9a2d52061c6cf0aad02de00194d881670c0417d846508b2417a052c0031761019609581331c51018e001877e80b715848c580c4808f3e24398402d8fe242bca97401f80061a5a006cc750007003400f8003005a016c482804680b7172c02d83a10b56000c46c8a770786018c05b806504660c3a031c00314ee172c56a805b08d6073418a405b805a040c02d965d00062b7202dc01f000600b40bd805b159e2b641c99033038a2b3202dc05b005a040c00185cb14ee2b540c4946b018204f40778c2d098e073456894f315ad016e00f802d0206000c2d58a7715ba2b3c56a820307262a940c495370509011e0bd8ad8805b00b400183de80773c7406c402d808e000e001803b005a016c081855d03f216fc00f85ab014a139406588990f56018c05984c7120a29f2059c01f120a2a02052c1030aba17d202dc03b005a56d400f80032c1a23f40bd8905037a070a016c03b005a040c0bd85ab16462c6414e805b2cae056c9fe81f480b7007c0c48905151100ee0168003007604342b2856d0e86100c02d83d30cea1b3c8e494ef1555016e14e8a0117262ac201dc0a505d500b606d803b071e00b4081805b03ee343c3f887f321521e7c0bd8c790402131c0e28ae715c202cc574403b807600b6001805b01860e3c2e5872f003e07dc1ad8d0f21da1fcc3cf81130946033c7cc81d501664724016878b023100b62798495005a105c27f8f908187172c061800280b7049c07e85ab01f2040c00f80030aba05ec02d9033016608f43cb81890e3e595c060815b027a072400b87fa80b716ac2ae92e50d7e077402d412781f2000c0b88103003e1784b0681d1002e035207ec0f90077000cafd85650206) (ReplayFast.packedGroup 6 0x25e00f9056812320fca6884830103111401240478a6a160c29940278d9a011a012c027004a2bba02ac4b51f6d009e0c480550b7251cc01340558312009cb3c85dd004601549e0402794fa009c568808118f22c040c491f31606008cb2e8dcb160d009e53e8091004e2c1c580851326f24eec570409183121d443dd840504cd009e53e80270f76144c04b8188804f02040c4809102b651bc01380978ea22c1a013c027031102461338a7d031242dc36f810d160d01562bc94230a8a015457040818312008c29e81890ea629f43ce90af010229f44fd81a515fd02060c480eb15fe45ac55f4035acba008a013d36704cd00960488035018e0edc01280271466298c2ea84db0e8d009e01a80811555009605880270dde0244012803517f20edc0c483d10b6e25945fa8b3701e606948d290ad0f5642bc5f9869b0f3e42d43f885bb012e4b5414d80c10d8e2f6425480a129c61abc5c5848d05dd02c601386ef012200d406383b703120f445198a63142a175428a8a3f0b6e10ac05881cf215e42a42518ae1185a50ec3a485db01de12ec0bc869b05161fa489e84de804f031c0138a63018e00d4519854f026a28fa013c091006a02045fa802717a204d61e781890bba031c1e881bf0dee1bd4570818b094502061dc8090806b020401a8025026a31140ab8b6b0bb20e4c4d9818e82af009409a8157190a020462280350876063e60f955b1779055e0408025026a311401a86310726307c42487f121524e146454135826a2b842db8395018e0edc0c483d1069e13dc37f89532c0653fc2e886c702b6128c85b8c86826b2a540738135218e23ba09ac0c7076e06241e887f10fe642a485a93a525aa128c24b939281cf0d542ac4091804a2c1a040c0252b062c1a01ac0c713f500961c981892752039c04080c7006a024409a8a15004a341c5708a3f0a0e289209ac135098a2d9209ac5d5004a26cc0168ae117a2141c5c54091818e0edc5318bf518fe0ad486d403583124ea40738081018e0edc0488035026a310201ac0c7076e0d44adc86eb22c200d43f84135969a30fc8d28a4681cf02040c485bd27521d3403c93dd018e0f4425180e71b9a2d34620802d148d00d601a8a60810302040c441138dea128a063c0c7022606243a68023160601e46e68ad08227031c2028188818f2c1c1ca80c702260f4453e942315c2232ca7f8afe818f044c583818900460edc0868b0103d20094056946d299e2aac5708349018e221caf095f682272c1c58183b7274a22843b888990f3e42a48808a9515a216dc1ca83b707ae10ac0d383491556056c0f840e797d62f646e68bf6806b044c09090a907a215fc2d88c8127a21bbc37a86f709462b842ed84e50ade00d4a43818b16c90396a4b958b293d02b61ca83b707ae1fc42ec86e10fe61e7cb0185b72aca02b2063c3d11196431c2838abf1a0e2bfa05fc5892cc9024606388b880fb14947dc400b801604d43ca833300fa02fc89c9255043e024424380e507061ca41ba80f90816103c20986391e3a055c3c59135031e466418480e71c421b2c4118a37147228c43698d2a81cb002c3ca8091090a04d4072854d2782008a08ac69b0c910396199879500160244242819b026a15242a6848700fa02fc89c80e5081a49640fe818301a6045414c41fd866601f492a818f04964664710813a8337066c904944281cb002c199807d02ae07f4904818f004203920fec13b00161e540488135017e0ccc03e91390f1630bc718415780161e54199813f1e5e1aba048c00b0f2a024489e811c81cb04ec0728e3082631074b42841a812344f405f833300fa44e409a8091026224140aa4131826a02442ef813105ae1542098c1fd02f20d243778131064a1f8444d83bd2a8a2bfa098c33315c10246199807d026a07f40bc80910dde04c45ab956d287504c61a483250fc61eb4a1d8a7c817f002c09a8795066601f4a8286690cce047404885df0aa216242ef85eb031102460c781570aa2176c0c4400b826a0ccc03e82250e724cac048800b0b2a165c2ed85df2aee32dc9049137226a484c457835d06be000c01085ff044a0f1c1d190cd07164d3c14b94c72c0e10243c44091866601f411281350e72055c0c782d9066601f40ab818f026a1394112932b0bfe1ce413a8795026222bc0698091017e108216cc905015107963738712826b478c3ca8135090a0794199826798b2110a09ac795066601f411281350d5d07963ca8333087e047411281a282ab06a409d82670dee0ef409385d50e8e226485a90df03b1042e363887e80d70f1c28b400d83b209cc397821d0eaa042c0aa903105d60d7c0f2806b001a0b6c0959047257e1a84821406b874201ac1ea410b83b20bec37782d90e5e1d5410e810b05b20ef40e286ef07aa1fc485485230e89042e0ed810b029d0bee0ec872f0eaa411c37b81a885b71bdc0ed42d9872a0e7c0b44273805204ea0ecc12d031a075e01480232cba07140d481c305b20ad4159820103fe439413986c703ae076216cc0232cba07140d481c3069643620e6c6f7039907660ec87d906cd04b60c68111800604ea085c5d5055102de85493850019029605b80a48113177c085955280ef0dfc7554005800a0dbc9e5400584120d5c09683cb05b20cfc03b90f326c202ac9e58371054a1aac0028089046a10f4010811123ca)) (q (ReplayFast.packedGroup 6 0x92c71e429b897212cc768428b85ee14440ccc5ff033200648a1427185920d8212fc2111bf909061208e35046638ea120c21104810946128824b04663942128ce4f0422412a120c24b1f4908fe21e91e3067d08f638280e90001081e73c908f043e596c83d41f5a70e4b5c9ad828a83ab075410b821f1cb90756732824b20b906ce125822520c106ae0d285dd27820f3410381bf0af2060410941a58bba0f348b481bf0302111a0ccc601082a124a0bec2112109058620380d4828f3ebc7e482511c8103861aa822f060d03567d782171f79027632d886480ff09cc0d9405b80b63e9410b8fb280b708cc10e8fa08077083caa64027ac1e23ba002c0232cba00143a9814701aa009c1e1805b08061bd401d8a07034a1eb444f81aa8077008cb2e805b08061bd401380d5000a1d4c29e93c3113e1eb403f87bb0326069401d407f8046597402d8403004e4f0c44f87ad01aa372c0d289f480b7009c06a80232cba0014155807f00b62c8c5638ab30742027457480fb1539016e37a87530be215748d183492786226c3b587250cda1ad2013c0d50046597400287530a7a2a1454486f5004e27b415585f100b6066454191010aea29dc07581ad0f761c1483f402780465974002853d15120e8454280d50ea6038453b87bb14f2009c0b786231505038686f88872152148c41b40d58046597400287530a7a2c545408b191b962b546e88a9880ff1d4c06f93bd0ed100ee382917b1ea5001600281a90076080401a818d073e06dc09385cf004e075403f81ff04821a3410181650792429443b81c280ff06a40db936f113e1eb444d91130fc2008c03f8203032608f40be9599038603cc165813b01aa03ac11187f4800b4d840e18035031a06dc09390f7270a20dc0ff869b02ca0014a06403b804600ecb2e818c8077049c0db803b01c206a402881ff07824d8488081c281c3008c1d080df074a038413881ff047e1a844a581c32a82059201dc127036e05841e4803b214a059201dc1b70386049c0b0803b053a06a201dc0230076097c0ff41618276184c101405b8742009c42c805a82bb281c0ca8a0082671af4ae940a58c920462047c1330422023c98681f4809b029414b802315260ad4545804d0c622a84ada8a8e814b2a4c15a8a8b053602949d48aa0814b0a6c14b80a502ba058412182c485370a5c0118a93056a2a2c1db86312aca2a3a14cc2990536149c2968ef885373b1476142999df63c042928ec6852f287c5494295ac123e4c10f8e3284fb085c76740e38492090c071422b8d861c02114c5db0d0902fe05f8d3283d7003c20f41b39f4a06247df41ad8d06214409f41a19f5e08cc10b827d1fa105460a881a1209a14b482a41a18a4a0682086c1ad07860b541159565021906b601181ad052a06cc56a8d0703d62ae20d9c0230786176406f8229281206ca114c7ab215e548c3f88840835b008c06f81ad045604f49b080ef2aea0a5a0d6c1ad004603dc1148ace845708ac01142958046037c14a429780462b341d48ae51a0e2aec121938e852b17641e884f7159a02b41a482c12c1104360868afb21be56d44438af521520a542b78af7278655a453d800b15790a56011810d15f6238c5dd81bd14f50a4e54d8a9d14e243ec55042879c2228b431b414f9fde3b7a07fc0ff029d016e02d937a84fb596c7de427b89f2114a13ac113000101f67e2807d1e6909ce11981fd1f4509a615b8a2284cf16e44c142598ba21bd4154408b887e022a0fac43f03e9023e21f808e804b11a4012425188ba0092127c4c10049092e22c80248467115c012422588c60092111c5670049087e2268024843b112c01242198892009210bc44100490846232802483fb118401240278b5e009a0fdc34f29fd073e22b8268836b0edc1084109821258b20d3c1370789000e8f3800283474e9c001406b80d604220cdc63504a103c62e880f0806f0e8401b41918b6e073a0c7c5d904f5062e341965b0165062622a802482ff1cdc25193f5080505de75f90be82e7093c11182f48197032c69b416f89920092003c5f3000d01960328f7c82b70264049802a80e301c4ab3916f0321055e3bb802482ab004c00d80a6826b50848a1411d890205cc012410f9b9e0092010c0210036047a086d3a9000502ce05984870049042e7cb8f931d9a08647be4109800609ca075c425004903261e7914102120a441859572818f4b1c06440b1886e3bacac8912a81571a9c3399432812f34a404b8e9f04b63ac204bc25904ba401a03fc00b02a901ae1d5874d02ed0116242811d0049007e03f8eea80174da4001810f079e26bc85c890502f2025c0fd801f0e0a076403580ab008a15dc058843f001605bc99180c70c1e0e840da81d4818f40a4780903d1dd241c2058c577034607441ac871904664222055c10f027e01ac1a49369012e07ec0ec8905021e1c1400f8293079e42e42c889af22aa52d4055878927aa10242ae810b1d4d02ae012935b034615ec11880b080d74da404b81fb120a043c382801f079e42e44d783e301560dc44a4806b26461aac09f809f004a15ec058d40f04f9025e058810f012d02c608780b1042e008a058d369135e05e448281c3038a06a40bf81b6812f04fc48289af26d2000c058809f050e00949ad80972c5a08c42bd801f0e0a0a5204bc755043a025a058d36902c9) (q (ReplayFast.packedGroup 6 0x9dca1b420f80fe05040d080e7044a086471b41a182220364992419580e60d1203fc07f013a018a073c0e7025a06b2086d13d032901b67d48fa1097a3b3a00ec0ff02d2046400e81ad022203c40d08fbd043e08747208fd124da3dec036865524da3dec7a18f8f024249d413f8edb026e4ef200ec0ff041e06b40d08fbd0a12087c10e8e411fa23d0c7c7801d04362c5458c8a8127ae04348548221899e2aba10dc0eb096a12cc8568a8484270b1c00e420f820e03fc07881110af1080e7e5821d1f69074e274857883030f340c08450836f3eac1198fcc83330d7c4ef835a8137066404d91448333080413c814909ca04b408881b70b42066420e82f7001e074a100d15d0832101c20d85ff28be01120efc5fb03be04fa0ffc635000d074e08881d3036e00443f3419f81b2067c87340d1a59e097a031c0d100c63e8a0edc10710762d72006c2c9001906ae0d5800c83b3447c00641d79e7a0032020c041001902fe05f800c829f053c00641d384ce00320e8c22900190436086800c81fb03f400641cd850a0032038c0710019072e76f800c819b0334006413182620032029c05300190726155800c838f4f7400641c5850600320e1c2530019001e003800c83770b3400641b985ae00320d4c2bf001906965dd800c81f703ec00641918a7a00320c7d3c1001906365ce800c83131da400641858e7600320c1d473001905ee9d4800c82d34d9c0064165a34600320aed1f3001905468e6800c8287479c006413b8dda0032096c5db001904ae2f2800c824f15bc00641198aea0032088c5b9001904263a6800c820f177400641038ea6003207fc5f1001903c62f7800c81cf17ac00640db8bd2003206cc5bb0019034610c81891f41031610c81fd1f65030637a80e6814b196c89e830b054d014600685bb095100ae6d3800c8053128c0c9870502a1003601580d903b2003402881c902320ef49b588990f3e42d486f81c728d603040529483034a00ac0ec8051001a072408c936b00522262052c79f28d600340bd80c501a100a685a800d25aa0b2c3cf946b018200a409d813d02820084037821319ee072a028c02b03b201440e1818f024d01461e1802b01b2076401180510402031444c87ab014a42fc61689750d3603bc014813b05ce1aba062c5b707420e8c3cf90b528d64e5c06084a71e62098412b8f570ec23fbc15e8359273502962ec88990f5630b416e800d01fd014601581d9004603641d180290276003489f824480570034014802b040604ec02881ff1a0e049a015c1c507a2083c0158395005204443aa83b7001a036c1eb80ef0fe242bc06285230149036e0158029027604f4060820f02050366014813b024e0034101802301b2341c0ba924d01be07fc80180db02820884aaf40d9805600340e2820303520644100409b801e3cea044ce77043e41e2015c02902590036014813b01e200ac006826501b209340c182f0807702dcb17402b805204ec07880d9011200ac006824d1a5a060c083809b030900ae2be8029027603c4006826501b209346968183020e00ac05b8109007609cc0e88fbf1f464514031c2171f6100ee01d8109005204ec00680f101b234b40838265049a060c01580b7013612040a0843d0286000413d81cc807704240788029001a057401d83590222327c0318000821300a409d800d01e2057406c8d2d020e0994126818300560fd401140b780920a3a006c03b01e20d7c014813b00160bac1a4815d01e20764084800d07421ad411680b71132228485495ed0ee2133c1eb8168816f00a409d80f103b216dc1d0815d001a002c17580b70d621a6c09583d722c21fcc12e95ed040104ae16d8744816f00a409d800b05d603c40ec93970572221c05b812a807705741888029022200ea0aec029027603c40ae826502ca03641268d2d0306041c0ad8185830a008a0aec18d00520444078813b0016086c0ae418d805204ec07881d90b6e002c0ff81db03a606ea014c02903860634101812701e207640c7cc27035106360c7818d037200a40de81c2831f176401181212cba075c035826b038a070cadc83db0fe207fc0c7816484d31abc0f686a884bf09a450441b7836e08940fe8cc6836f097c661403d9e9e149c83f4009a662002401e40d182f603440e541a5874a090ca8783c70c3645320cac2430f720a8a0aec2e9031903c6a1180f1041e07144a781b681e3508c00240e78ba20edc84f93d0808315cc020874d055a568c54e4041804601042b981af034a00142ba80e716362bdc5428b230b621764158937881cf008c2b98041035e06942ba8573000a0facac080ef2c220a4a020c5730aba15d400284a3055a06bc02080f10bba0f340df817902ba065457a8b1f076e4f344b286f515624fec073804c832b06d40ca8afa855b008c3a68079008103c600284a307d61bd40788af5163e1db450040f1800a128c0d783eb07864e94ac08899113642d488980f50a0e2a8437a84e128da16bc0788af28083008c2ba855d00821d341668edf08ee1ad2020c51d000a0ab457a8b1f00822b5a156c51d000a13841568acf15f6217c27a42ad80960ab456e42cb8d9a2a0a164c5bb258508562508214811700cc04542c59c2245f2160c033194e2152140c67f0502193c351420b80da082a15bc53f08690ad62ff8864855338d410f8fa0853b) (ReplayFast.packedGroup 6 0x1ae0358277061a08240e986ab01c208bc78995c317062f7c11882e31f35074e21182031f0a3a447b9825d0fa24912035cfd90d563f32025c115076e012c095806b000a074c1c981d680d70454094857880970e4c0f08a8300d6012c54241e183a60edc1c98115000a075e0118a89150a44049eb80c114ee42a423a84cf14e5074e1c9872f021201aa0d1c01d02a904560d1821b14f62a2408a8a83009601fc01180fd1509045603f81f9004501ae0118a8900d629dc358807906a204520e8d63d01410136083804c838f46ac07980c2838712cc10b8e5a8367128cb2e8402836303d414c41ad848e46220cec2a707960a941bf824921c21df206ec19d03de03740ee419788de1c9a099c1d703b204ca01ec03d20e50576341815680f301e4083815d030303c406c802280f3057401180d9038e008c06c819702ba01e40c08b13042603c20d0c0d9038d01e65408023032e15740ae8b1521f6138458c842d00f22b520cbc0ff02bb042458c815d021206040ae81971eba00020cbc10702ba08f41e681bf032e0e5419b81a127ae03046e6889921522b54a91822083432c540aec15d02122c620aec197076e0e540ae960326f606841a481f3110e2b0ca11882a82bb057458941a1872a0edcb01937b03e6409ca118a80832f040c5794181962a2a0401b8b1882e313ac273857882bf04b414840b389da074a04dc0b3013601120aac57900fd04d6355801c8253008c020818e82470bb40b840378b6e0e842e986f50786372c87d93c32712226444f879f13a61eb401b81b0814f029c8324117878646ac37f8a6f0476293202bc057141102d6382865f0e020f2c91440afa0fe087c73e40a789ce1af40664091a0ee08cc82e407180e2087c1088fb2810339741089068809b0f340c081be801b0034af2841a801b471c0068116808715e4002c127000a000437a8a9c800b010c08c80050152049c7fe8be10101010e0218005024e1cdc081810913de2a8454985b727ae1bd409193fb009a29c2038ce3b043a38da021c0430d6901be05a806f043e39c2037c21d0169010e08c86350cfa195c35840058232049c09480050046031409e80df029201bc1f080cf027e010c0aa80710386029c00e805b012206bc3558ffd0c76068407b40919f02085c7bf406f800a04f401180df003a0dcc2cf814f173e593428480af020609c2002c1290046049c08c806f06e6167c7fd8141173e593406f80910a1202bc002827080df04d40118197026e01bc0af41a1abee2a2a0cbc1190292008c062814107c204a408c808a826b04a408c81490046031400981550a62039c04541298232043e09381ac819f040c00e408b8552085c04540af818a033c20b850b0a06142408c81490a6220fc92c80df060e359c78c8d1b1b56374c6be80af05ca096c5eb40cf882e031428181191b4207240a49259033e14bc0a08265014d02be1e88361024e046405780cf016e06b409482170466413a067c1270232033c05381ad00de042a067c01d025604640a482510282140c6aa9258815f05241e883611de602bc01d80b70fb63cec2818127003a05d409581091efa1f6c77983d106c2043c06792591ace096c6be410f832e3bcc12c8b90815f0f441b08ef3015e3d847c882171f2502be08781df024e02ba098c4a7004504be05b841e8253412c10e9048815f010409f92fd008200ec0578217055102be01d82a90117092c71b4033806621543d8808a805f00bc10f8e3c805f00bc7da4069825600ec0a080b70a06496479d4053805e014c731821d1cdd014e108821f20e900be14e8053026a04bc0578131034244f48158d67036634f45f08f511faa0c7c03487bd0f8245248fe81290a3a04b429c812712aa496498a8f291d6e403c3af802f0c3a17fc0f0914305aa57c2094c1b317c23f5489e902b1a7a3d4403487c30ef60654428850b1e0a3ca409484aa8367089484041a18262596c8a2800f02ba58ba098c135015e419c0988f230cb60c2c77a93051e9a596c28e913d204206cc0948be104aa0c7c7ea4131826a419c8a2965b015e06cc093950680a704d40978d671f4e09e409681eb02620044007914306fa17fc20c850500a504be7058de30c6a04ba092c7f90c5d02be09a8e591cde18d432d80af28be1072057c0d90cb618d46668d672cb6451489e830b025a003c7248e2d083e049c0e8849f01b6388c09286ab015e456c73941358422396409a81fd1cd104d601181a1024e4c5472186250a8638bc2a08fd50a7204b46668d6724b2388c89e80391c9201a43de914903c20b543868e75246604d20d0c1950a12068473a41eb8516458a0d0cbe128a5065621b84350bfe07aa062c12b003902d683b82111cc901fe05a81a10d0601fc06280b503421a0c03f8fb1043a3efa03fc20f00fe02d47a181a5009206540d08219054e08a42cd8ac68453088c05a807f009206547a18219054e06842fd8eed046e2b0a10dc10301fd086609b818c841f1aac07f41a1816a01fc096815d031e101a05ac0b5027d05660ac8225043239920acce6d043e41ca0a8c2d303261c140ac875709dd039e0ce84e924b1023657b8a8516462c6ca4e808d0f5502d603f80ff016e050405a81a102a2039c0228f3b092a1aac107821b043e3ec210dc1211c9a39a47358e5f0cfe19342598153103221b414086a31c8e)))) (q (q (ReplayFast.packedGroup 6 0x5e0c88022801703f401140098082000e00180090126031c00540098012090400592fd027d002e004805b001204c400b800b0d560024017400b80120352001c0030012002c010801d0d560094017c13700f203ac0368616804b002409840218016005e004808a80170274001c00900fe002c0178003000a016c21c960715362a8436681b680170904004c023007601fc00585030af200bc2cc81490142085403980b301ae056c0f481a70a7605c427891a90c0217fc0c4800915322a2c08186af04d217541ce8a930d365824876400b80fe052401d921d005e02dc01280d90012067c0058579262a04bc0f486030042000c35781ad0d3609dc02384a9027a14c42cf80ef017601ac3fd82a1046a048c00b90ff0ab605e401c817715061b345444039807e00e2023c49f24b208541bd83852b1900fe090821d1d6640247b690368073048481f9011211a3ae401c8104804300bca1180d30271002e00486af005e05240cf803b00fe00140ad80e7027a03bc06c809301ba168424684890a161054093921d004a00242ae869b0042002c0e4804d00f20fb404384ef1fe21bbc9218179008e3e047da8e8f009609740f88ab2804304f401081ab0e0a01340008fb90e1a3eca01dc025001201c2017c07f025a03140aa402580fe043c15a812e801301fc01d812703be008c31a807f0076001433980f9024e026428180c50fca00bc01280091a424962017c03b0c6a01fc0288004801318d403f803b000a19cc07c8503018a008c0cf8417024e026428484f30fca0484012925901ce0e041b98df502b632fc0048d83045a0c14a014025807601fc0678127013219b41fe855d00a600bc5548141010a009401f8812805f00ec03f80050ce618d407c8023203a167c0938099012e08bc01780690091014e01d807f000a049c04c8ab3012e08bc0a0405180a2050406f961a80a33d0c1178174809340e412e8eb4808f173c22d8046803b03fc00e847908fa012409b8e991fa23ebc09081ce8093012476d84b500f1012600e84731f7900760188051003a0ff410b804901210076029803100a2017400e812120ba3bdc03384b502a620648c0804d0a3a1514217865120d50176127807880a3150c0d1401d803a18cc0dd805102c101261fe80ff08fa0352018c031009201d49638f610d65012606a80310092014e0d1812d02d20624203404980a600c402480a9084e028cb36807300ba08c4044806f017202bc04040b9a622068444040af8062109c05f80bc811300c4054805d046201240518427246602fc05e8081a0ee07f4839406f80de403479390251dfa41f483b8081207101be10e806e81030494953406fa1223c2481690131e564104317865525bd01760188049014601cc054805300ba05a40cd823480bb017401880492cda109c029810101fe48741838079017a05bc793905305be27d202ec031009259b4213805300f201743f2819b017e10c411180e080bb00c40518073046a02a2029c031015208bc35a403181b600c4029821104663974336806f010215e42a08e7d228648cc02e408182d210d2029c03101b60844336806f0cca39f41198e5d00a601763868e7a80a717fc3058509284207643714031806239c406d8f390046036402e805301023992029c0311ce23ce4011805d084602f40ea81690c6a4944029962f262a58f4044813303ce3914712826122422adc55886cd1cf5017632e86570cb619647258e791cca02bc18f84b30a5a02e2029c111017a04b40b481d10ab500c606d8f3900a600c402e80e982de01e202ec1d5049644f48a2965b17c2408c28e816920d60c7c12a95071e4900c606d8f39043e03a403c816f0d621f947938031028a017432b9251011240e416084ab201a1dd498a822d0f2213cc284905302ce0b8c83e40e98046036432d8081856e03c2029c0230496020403780db1e72014c445902d10a24e1c96b8f092126081c25c828d01d207d40b140539c2601bc0a4812d02d2150429c9259262a424c75d9013227a047c02940db82b2051c06d813503fa0894738413582b2051c06d817d1cd9036eb2d812d02d2036c06c915c823f40b43158261040904468a2965b001e05a4b1740ed8a8e44b2075c27d1da10386088817e817b008c05e80ab036502f621180bd009a01c205ec21f0132013405e81c300f102f609a815481734914917820a8133055403f80050cf20264179841c813301340aa807f000a19e433980f9018a02641f0821f1961026602681408097012c35f8af680972bdc02585d7004d01ae14f9436809b055403f8005018a026404980bd0a06142428580ed017219e43398f43046208bc07c95cf02ca0c1c0ba807901d603845598173023e07dc080804d00d5047e183817305be0b845c788b281c3059461c8bdf0d7e05ca05cc21d0172055403f8005017a142c2848099022204dc0358183009a01e407580230e0a3f2c7c28e91000209743858475033207dc7cb40b9843a055403f8005012602f407685030222031403c84b3096a342478385a1017204f205ec0bd026e04c205ec1a300db108c02d86ab00f2085c036406b826e01ac09840ab81d601e2035c02300f203ac10e815500fe001408880c51ff6052428185a1017a056c2858509003a04dc0498121084610542468079023e021c259806a810f1c140a880ab010d) (ReplayFast.packedGroup 5 0xc50040078dea1be2002c0050206002c00380168017001408187bb000a008cb2e819114e22a3c55088cd0379001e1e38288800b0034002800b002a00740088007000a06bc00f804100890056001801d0022001c1938b310042098c00a801f004a3c6408540158006008400a40258006005c1e59273165655fc94f86bd00b100860058004803b000c00e80050022008c07e84a302120714514401d8006005c1af83cb06c2007412186ad03ba3544ac6963e803b00440104013866e09d2003c005000e11b423881a90049001e002804100060044002867700f2005c07f86ab0026006459895e52332047400380e30c120f2c00e40198536015476b4013831a008a008c00500820694011400d81fe0104002c003000a02a400b800d008a026c0af818e801b000c00280ff037202a400b86ab014a047492886590cba00ac0068107030a063c100400d8006005c0ce801c800b000c0548017008600140068029011601c4af292510d4e052a006c003000a010c054942306be0a52002c043025a005c2a189bd0006010c2a18be1227a004400280a9002e0034516807b1c4207b402b400d8006451415d800d0481004600c80c70006006402180a90052022c008801322a6013c13740198006010c054800f003200a603881ff01150066001800f0032005c12180430152043489e8543019201ec1bb83cb005e00a403280d0803f000c00b83cb23c600b40b5801f030e08fa016d1e3002e0f2c16791dd0cca08aa00ec00300390086010807914e22a4c0168a8a805f010c00b835f06c2206c04181c08053005c1a493d92c1100761af96090051005e00e8017005e008c0d2801c805f2a4c0108005052e2a3454d83b30b62533c84d8aa102f62a2a010c00313dd0076010803500060084017801d0236010c08180050066389c23e86b48067000c0a687bb0c8900be01081cd004500860018021023603d4765402180062ca403c80f701ea42b43508a1f13e5007601180ff031e0424096800308062a8401b8a7080131884001c003001200740178e390042017c0308f711f62002c8f14021805e0024010801d1c723f04001812100663d7c00e8009005e38e40a080210352000c011849501be023c0a7867b1f7d00be017801d8006002c00480ff0212000c04f81a9003a008ca7b8292804300240d4800300423e1401c847b004900e60048f83005f04fc077800901fe06a400e8003004604a40848103022a03f4a7b85c52b020232010c009000619b4010813f008a01ec01180fd0161008600481a90006027c04a80211f02065c012c1cb00450086004801d024208e403c89e50229007601180090349)) (q (ReplayFast.packedGroup 4 0x3041598a748027000c002812d0e0a041c95e80b524521b0c104833d02d61d0414391708023000c007812d09461bd408380010e0a0024006811b03c6076c76b400d800600140968107281a1dcc0b58076801300340208008801f000c08389ec8013003400480ff001e042400880130cca0b42009c003001a004408380ff021200140078009069204b425192cb254a1b041f581af06aa389c001811713f1003e001810701fe00340048349025a128c2e2800500f2042400780cb0e0a09b4890835500fa030c0e380271021003e07f8109000a19ec096810703260cdc1aa81e4801b04b40048579001a018c0ab963d031a4572006c12d032a062a004c0090b260be2004c00d001e04b4004815c801f000c006812d020e04ac08c82c500610036006800f02560464018400f801e004a00ac003025a044a009c003025a09d2007c013025a165c2ca85930b0e1644382804501da199400d800f248e005406640138006003409684a300262e1c0658003025a004c08395e523321c140538015800a0d540b64013825a004c00280790cf64e1c07f86ab0031004e001800d025a128c083801306be089c339867b015610d401e82c30361004e001800d025a128c001812d020e0014339867b041a10d40d840118cf60012006c003020e04b400981928017) (q (ReplayFast.packedGroup 3 0x49c201803713d9002e001800501f627e40008003000e508c1e681bf02f2100c00781b50015003e0008003000e508c20183cd037e05e40c2813b0aba02f415793d6801b000c0038a0680130004004810303010026004839303f601e2004c00313f2000409480e8800f050c000c003025a00240008403074e280c39b800500f206cc1f28443098a001a004c12d0656000407d80048003000c09684a3001200040028079001a03cc4fc800f27ae227c3d68003078655ac07289f6801f000c006810701e9003600080152ada000c00083c3025a527c25140018006002409684a3020e1bd40008705001e004c00680110726) (ReplayFast.packedGroup 1 0x1025203a4001800913ee000c00280fb13f2000c003800b001a28044f680ad26f20d2444390272bc227ca003c0010006002c0068007030a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33939 : (runProg 6 (evenMask 217) (s33939,get4 s33939 0) p33939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h20 h40 h60 h63 h64 h76 h78 h80 h88 h103 h104 h118 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33939 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,Z7529,(R u1 Z3 1)⟩,⟨(R Z958 u20 20),(R (R Z4744 u12 12) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1733,Z5479,Z1733,Z1733⟩,⟨(R u113 Z2507 113),(R Z6636 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3861,(R Z7818 u118 118),(R u65 Z130 65)⟩,⟨Z1155,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1155,Z1155⟩,⟨(R Z1866 u104 104),Z5754,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2693 49),Z6887,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z321,(R (R Z4095 u12 12) u76 76),Z321,Z321⟩,⟨Z1354,(R (R Z5014 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2162,(R Z6124 u88 88),Z2162,Z2162⟩,⟨(R (R Z3046 u124 124) u127 127),Z7156,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z550,Z4475,Z550,Z550⟩,⟨(R u93 Z1494 93),Z5305,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),Z6364,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3373,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3704,(R Z7592 u118 118),(R u65 Z28 65)⟩,⟨Z1018,(R Z4787 u20 20),Z1018,Z1018⟩,⟨Z1763,(R Z5551 u103 103),Z1763,Z1763⟩,⟨(R u49 Z2524 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3886,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1194,(R (R (R Z4950 u12 12) u20 20) u76 76),Z1194,Z1194⟩,⟨Z1968,Z5841,Z1968,Z1968⟩,⟨(R u63 Z2807 63),Z6956,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z353,Z4216,Z353,Z353⟩,⟨Z1382,(R (R Z5042 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2194,Z6198,Z2194,Z2194⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7243 u118 118),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u14 Z688 14),Z4547,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5340 u20 20),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2328 109),(R Z6430 u118 118),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3454,(R (R Z7444 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R (R Z7677 u64 64) u88 88),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),(R Z4818 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1819 40),(R Z5609 u103 103),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2575,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z247,Z4028,Z247,Z247⟩,⟨(R u29 Z1260 29),(R (R Z4970 u12 12) u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u40 Z2031 40),Z5996,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u113 Z2933 113),Z7054,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4288 u20 20),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1409,Z5220,Z1409,Z1409⟩,⟨Z2223,(R Z6276 u118 118),Z2223,Z2223⟩,⟨(R u63 Z3229 63),Z7311,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z774 u80 80),Z4604,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5384 u20 20),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2361 109),(R Z6480 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3503,(R (R (R Z7469 u16 16) u80 80) u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R Z7749 u118 118),(R u1 Z92 1)⟩,⟨Z1114,Z4859,Z1114,Z1114⟩,⟨(R u40 Z1835 40),(R Z5682 u103 103),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2613 113),Z6850,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z292,(R (R Z4075 u12 12) u76 76),Z292,Z292⟩,⟨Z1322,(R (R Z4992 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u45 Z2084 45),(R Z6054 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2992,Z7085,Z2992,Z2992⟩⟩,⟨⟨(R u14 Z476 14),Z4374,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5262,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u60 Z2245 60),(R (R Z6324 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3323,(R (R Z7405 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z907 u20 20),Z4666,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1645,Z5441,Z1645,Z1645⟩,⟨Z2435,(R Z6550 u118 118),Z2435,Z2435⟩,⟨Z3575,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,Z7536,(R u1 Z9 1)⟩,⟨Z967,(R Z4768 u20 20),Z967,Z967⟩,⟨Z1749,(R Z5486 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2511 113),(R Z6654 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3874,Z7830,(R Z163 u12 12)⟩,⟨Z1164,(R (R Z4935 u12 12) u76 76),Z1164,Z1164⟩,⟨Z1871,(R Z5762 u103 103),Z1871,Z1871⟩,⟨Z2743,(R (R Z6933 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z329,(R (R Z4102 u12 12) u76 76),Z329,Z329⟩,⟨Z1358,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1358,Z1358⟩,⟨Z2176,Z6148,Z2176,Z2176⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7162 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z556,Z4492,Z556,Z556⟩,⟨(R u93 Z1498 93),(R Z5316 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),Z6380,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3385,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7616,(R u65 Z32 65)⟩,⟨Z1025,(R Z4792 u20 20),Z1025,Z1025⟩,⟨Z1787,(R Z5564 u103 103),Z1787,Z1787⟩,⟨(R u49 Z2528 49),Z6737,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z192 u76 76),(R (R Z3976 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1198 u88 88),(R (R Z4955 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5956,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6979 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u40 Z360 40),Z4231,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1388,(R Z5197 u20 20),Z1388,Z1388⟩,⟨Z2203,Z6220,Z2203,Z2203⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7278 u118 118),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4558 u103 103),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),(R Z5353 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z6444,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,(R (R Z7449 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,Z7688,(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),(R Z4830 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1823 40),Z5619,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2579 49),(R Z6813 u118 118),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4055 u12 12) u76 76),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1281 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z2037 40),Z6008,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u60 Z2947 60),(R (R Z7068 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4308 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1413,Z5228,Z1413,Z1413⟩,⟨Z2230,(R (R Z6294 u16 16) u80 80),Z2230,Z2230⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7346,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4622 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),(R Z5398 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2384 45),Z6500,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3531,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,(R Z7758 u64 64),(R u1 Z102 1)⟩,⟨Z1138,(R Z4876 u103 103),Z1138,Z1138⟩,⟨Z1842,Z5700,Z1842,Z1842⟩,⟨(R u113 Z2617 113),(R Z6864 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4080 u12 12) u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1330,(R (R Z4996 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u109 Z2116 109),Z6064,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2996 u124 124),Z7092,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z495,Z4395,Z495,Z495⟩,⟨(R u29 Z1477 29),Z5271,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2254 60),(R (R (R Z6332 u16 16) u80 80) u118 118),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3331,(R (R Z7409 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z922,Z4687,Z922,Z922⟩,⟨(R (R Z1657 u80 80) u88 88),Z5449,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2482 u104 104),Z6564,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3594,(R Z7502 u88 88),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z7554,(R u65 Z20 65)⟩,⟨Z979,Z4772,Z979,Z979⟩,⟨Z1753,(R Z5524 u103 103),Z1753,Z1753⟩,⟨(R u113 Z2515 113),Z6668,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3878,(R Z7841 u64 64),(R (R Z167 u12 12) u20 20)⟩,⟨Z1170,(R (R (R Z4940 u12 12) u20 20) u76 76),Z1170,Z1170⟩,⟨(R u109 Z1917 109),(R Z5790 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,(R (R Z6940 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z340,(R (R Z4114 u12 12) u76 76),Z340,Z340⟩,⟨Z1363,(R (R Z5027 u12 12) u76 76),Z1363,Z1363⟩,⟨Z2180,(R (R Z6174 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u60 Z3056 60),(R (R Z7195 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z560 u76 76),Z4519,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1502 29),(R Z5321 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z6392,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3413,(R (R Z7434 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R (R Z7642 u64 64) u88 88),(R u1 Z37 1)⟩,⟨Z1035,Z4800,Z1035,Z1035⟩,⟨Z1799,(R Z5590 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2532 49),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3994,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1204,(R (R Z4959 u12 12) u76 76),Z1204,Z1204⟩,⟨(R u40 Z1981 40),(R (R Z5970 u16 16) u80 80),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u120 (R (R (R Z2890 u88 88) u104 104) u118 118) 120),(R Z7004 u118 118),(R u120 (R (R (R Z2890 u88 88) u104 104) u118 118) 120),(R u120 (R (R (R Z2890 u88 88) u104 104) u118 118) 120)⟩⟩,⟨⟨(R u40 Z369 40),(R Z4258 u20 20),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1393,(R Z5203 u20 20),Z1393,Z1393⟩,⟨Z2212,Z6240,Z2212,Z2212⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7298 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4567,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),(R Z5368 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6456 u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3489,(R (R Z7454 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,Z7703,(R u65 Z69 65)⟩,⟨Z1098,Z4839,Z1098,Z1098⟩,⟨Z1827,Z5653,Z1827,Z1827⟩,⟨(R u49 Z2589 49),Z6833,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u14 Z267 14),(R (R (R Z4060 u12 12) u20 20) u76 76),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1293 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2045 40),Z6020,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u60 Z2962 60),(R (R Z7073 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4330,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1426 60),Z5240,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2236,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2236,Z2236⟩,⟨Z3306,(R Z7383 u118 118),Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4627 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5421,Z1606,Z1606⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6520,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3545,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3821,Z7780,(R u65 Z116 65)⟩,⟨(R (R Z1145 u88 88) u118 118),(R (R (R Z4921 u12 12) u20 20) u76 76),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1852,(R Z5725 u103 103),Z1852,Z1852⟩,⟨(R u120 Z2660 120),(R Z6873 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z308,(R (R Z4085 u12 12) u76 76),Z308,Z308⟩,⟨Z1342,(R (R Z5003 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2133,(R Z6082 u118 118),Z2133,Z2133⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7111 u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4426,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1486 93),Z5280,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2270,(R (R Z6344 u16 16) u80 80),Z2270,Z2270⟩,⟨Z3339,(R (R Z7416 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z926,(R (R Z4736 u12 12) u76 76),Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5462,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6584 u118 118),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3614,Z7512,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R (R Z7577 u64 64) u88 88),(R u65 Z24 65)⟩,⟨Z985,Z4777,Z985,Z985⟩,⟨Z1759,Z5537,Z1759,Z1759⟩,⟨(R u113 Z2519 113),Z6692,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z179,Z3882,Z179,Z179⟩,⟨Z1187,(R (R (R (R Z4944 u12 12) u20 20) u76 76) u103 103),Z1187,Z1187⟩,⟨(R u40 Z1937 40),(R Z5817 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2760 u56 56),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z349 u103 103),Z4202,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1370,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1370,Z1370⟩,⟨Z2185,(R Z6188 u88 88),Z2185,Z2185⟩,⟨(R u60 Z3066 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z564,Z4531,Z564,Z564⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5330 u20 20),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2322 109),Z6412,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3424,(R (R (R Z7439 u16 16) u80 80) u118 118),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R (R Z7659 u64 64) u88 88),(R u1 Z41 1)⟩,⟨Z1039,Z4811,Z1039,Z1039⟩,⟨(R Z1814 u103 103),Z5602,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4016,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z4966 u12 12) u76 76),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u40 Z1987 40),(R Z5984 u88 88),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u49 Z2907 49),Z7024,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4276 u20 20),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1400,Z5213,Z1400,Z1400⟩,⟨Z2217,Z6256,Z2217,Z2217⟩,⟨(R Z3206 u118 118),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z768,(R Z4592 u103 103),Z768,Z768⟩,⟨(R u29 Z1564 29),(R Z5376 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),(R Z6470 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3496,(R (R Z7458 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3793,Z7734,Z88⟩,⟨Z1107,Z4850,Z1107,Z1107⟩,⟨(R u40 Z1831 40),Z5666,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2603 113),(R Z6843 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,(R (R Z4069 u12 12) u76 76),Z283,Z283⟩,⟨Z1310,(R (R Z4985 u12 12) u76 76),Z1310,Z1310⟩,⟨(R (R u40 Z2054 40) u56 56),(R (R Z6042 u16 16) u80 80),(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨Z2982,(R (R Z7080 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z455,Z4343,Z455,Z455⟩,⟨Z1450,(R Z5250 u103 103),Z1450,Z1450⟩,⟨Z2240,(R (R Z6310 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3318,(R (R Z7400 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z900,(R Z4643 u103 103),Z900,Z900⟩,⟨(R (R Z1630 u16 16) u64 64),Z5433,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6532 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3564,(R (R Z7483 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R (R Z7790 u64 64) u118 118),(R u65 Z126 65)⟩,⟨Z1149,(R (R Z4925 u12 12) u76 76),Z1149,Z1149⟩,⟨Z1859,Z5733,Z1859,Z1859⟩,⟨(R u120 Z2667 120),(R Z6880 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z315,(R (R (R Z4091 u12 12) u76 76) u103 103),Z315,Z315⟩,⟨Z1348,(R (R Z5007 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2152,(R (R Z6110 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u60 Z3009 60),Z7138,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z512,Z4442,Z512,Z512⟩,⟨(R u93 Z1490 93),(R Z5290 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6354 u88 88),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3355,(R (R Z7421 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z933,(R (R Z4740 u12 12) u76 76),Z933,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5471,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2495 49),Z6596,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3619,Z7522,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z7532,(R u1 Z4 1)⟩,⟨(R Z959 u20 20),(R (R Z4745 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1735,(R Z5481 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z6640,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z139,Z3866,Z7821,Z139⟩,⟨Z1158,(R (R Z4930 u12 12) u76 76),Z1158,Z1158⟩,⟨(R Z1867 u104 104),Z5756,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2719 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z323,(R (R Z4099 u12 12) u76 76),Z323,Z323⟩,⟨Z1355,(R (R Z5015 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2164,Z6128,Z2164,Z2164⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7157 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z551,Z4476,Z551,Z551⟩,⟨(R u93 Z1495 93),(R Z5313 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2302 45),Z6366,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3375,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3706,(R Z7596 u64 64),(R u65 Z29 65)⟩,⟨Z1019,(R Z4788 u20 20),Z1019,Z1019⟩,⟨Z1765,(R Z5559 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R Z6726 u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3923,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1195 u88 88),(R (R Z4952 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5845,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z2810 u56 56),(R Z6959 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z356,Z4219,Z356,Z356⟩,⟨Z1383,(R (R Z5045 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2197,Z6200,Z2197,Z2197⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7252 u118 118),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u14 Z689 14),Z4554,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u93 Z1527 93),(R Z5341 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,(R Z6432 u118 118),Z2329,Z2329⟩,⟨Z3455,(R (R Z7446 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R (R Z7684 u64 64) u88 88),(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),Z4824,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,Z5610,Z1820,Z1820⟩,⟨(R u49 Z2576 49),(R Z6801 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z255 14),Z4042,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1261 29),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u40 Z2032 40),Z6002,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u113 Z2934 113),Z7059,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z406,(R Z4290 u20 20),Z406,Z406⟩,⟨Z1410,Z5223,Z1410,Z1410⟩,⟨Z2224,Z6280,Z2224,Z2224⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7316,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z776,Z4615,Z776,Z776⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5388 u20 20),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2363 109),(R Z6484 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3505,(R (R Z7470 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,Z7750,(R u1 Z99 1)⟩,⟨Z1116,(R Z4860 u103 103),Z1116,Z1116⟩,⟨(R u40 Z1836 40),Z5688,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2614 113),(R Z6851 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4077 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1323,(R (R Z4993 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2107,(R Z6056 u88 88),Z2107,Z2107⟩,⟨(R Z2993 u124 124),Z7086,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u14 Z477 14),Z4378,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1468 29),Z5263,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2247,(R (R Z6326 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3326,(R (R (R Z7406 u16 16) u80 80) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z908,Z4667,Z908,Z908⟩,⟨(R (R Z1653 u80 80) u88 88),Z5444,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6552 u118 118),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3578,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,Z7537,(R u1 Z12 1)⟩,⟨Z968,Z4769,Z968,Z968⟩,⟨Z1750,Z5494,Z1750,Z1750⟩,⟨(R u113 Z2512 113),(R Z6656 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3875,(R Z7832 u64 64),(R Z164 u20 20)⟩,⟨Z1165,(R (R (R Z4937 u12 12) u20 20) u76 76),Z1165,Z1165⟩,⟨Z1894,(R Z5766 u103 103),Z1894,Z1894⟩,⟨Z2744,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2744,Z2744⟩⟩,⟨⟨Z331,(R (R Z4103 u12 12) u76 76),Z331,Z331⟩,⟨Z1359,(R (R Z5022 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2177,(R Z6150 u118 118),Z2177,Z2177⟩,⟨(R Z3051 u127 127),(R (R Z7188 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z557,Z4494,Z557,Z557⟩,⟨(R u93 Z1499 93),(R Z5317 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),(R Z6382 u118 118),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3390,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R Z7618 u118 118),(R u65 Z34 65)⟩,⟨Z1029,(R Z4794 u20 20),Z1029,Z1029⟩,⟨Z1788,Z5567,Z1788,Z1788⟩,⟨(R u49 Z2529 49),Z6741,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z193 u76 76),(R Z3986 u20 20),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1199 u88 88),(R (R Z4956 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1975 u118 118),Z5960,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2871 120),(R Z6980 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u40 Z363 40),Z4236,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1389,(R Z5198 u20 20),Z1389,Z1389⟩,⟨Z2205,Z6224,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7282 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4560 u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1533 93),(R (R Z5355 u20 20) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6450 u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3462,(R (R Z7450 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,Z7691,(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),Z4831,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1824 40),(R Z5625 u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2586 49),(R Z6817 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z263,(R (R Z4056 u12 12) u76 76),Z263,Z263⟩,⟨(R u93 Z1286 93),(R (R Z4977 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2039 40),(R Z6010 u118 118),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2952,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u1 Z420 1),Z4314,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1414,Z5230,Z1414,Z1414⟩,⟨Z2232,(R (R Z6296 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7351,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4623 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5403 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6508,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3536,(R (R (R Z7474 u16 16) u80 80) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3817,(R Z7768 u64 64),(R u1 Z103 1)⟩,⟨(R Z1142 u88 88),(R Z4877 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1846,(R Z5709 u103 103),Z1846,Z1846⟩,⟨Z2626,Z6865,Z2626,Z2626⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4081 u12 12) u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1335,(R (R Z4997 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u109 Z2121 109),Z6066,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2997,Z7093,Z2997,Z2997⟩⟩,⟨⟨Z505,Z4402,Z505,Z505⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5275,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u60 Z2256 60),(R (R Z6336 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3333,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z923,Z4702,Z923,Z923⟩,⟨(R (R Z1658 u80 80) u88 88),Z5454,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6576,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3595,(R Z7503 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R Z7556 u64 64),(R u65 Z21 65)⟩,⟨Z980,Z4773,Z980,Z980⟩,⟨Z1754,Z5526,Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R Z6670 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z173,Z3879,(R Z7842 u64 64),Z173⟩,⟨Z1172,(R (R (R Z4941 u12 12) u20 20) u76 76),Z1172,Z1172⟩,⟨(R Z1920 u103 103),(R Z5794 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2755 u56 56),(R (R (R Z6941 u16 16) u80 80) u118 118),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z343,(R (R Z4115 u12 12) u76 76),Z343,Z343⟩,⟨Z1365,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1365,Z1365⟩,⟨Z2182,(R (R Z6176 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u60 Z3060 60),(R (R Z7198 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4522 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5322 u20 20),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2319 109),Z6396,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3417,(R (R Z7435 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,(R Z7645 u88 88),(R u1 Z38 1)⟩,⟨(R Z1036 u88 88),Z4803,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1811,Z5598,Z1811,Z1811⟩,⟨(R u113 Z2550 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3998,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1209,(R (R Z4960 u12 12) u76 76),Z1209,Z1209⟩,⟨(R u40 Z1983 40),Z5976,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z7006,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u40 Z372 40),(R Z4262 u20 20),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1394,Z5208,Z1394,Z1394⟩,⟨Z2213,Z6244,Z2213,Z2213⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7300 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4568,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),(R Z5373 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),(R Z6458 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3491,(R (R Z7455 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,(R Z7704 u64 64),(R u65 Z70 65)⟩,⟨Z1099,(R Z4841 u103 103),Z1099,Z1099⟩,⟨Z1828,(R Z5655 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2590 49),Z6839,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z270,(R (R Z4061 u12 12) u76 76),Z270,Z270⟩,⟨(R u93 Z1299 93),(R (R Z4982 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z2048 40),Z6024,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2965,(R (R Z7075 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z4334,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1440,Z5242,Z1440,Z1440⟩,⟨Z2237,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2237,Z2237⟩,⟨(R u120 Z3310 120),(R Z7397 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4628 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1627 u16 16),(R Z5423 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2395 45),Z6522,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3546,(R (R (R Z7480 u16 16) u80 80) u118 118),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R Z7781 u64 64),(R u65 Z117 65)⟩,⟨(R Z1146 u118 118),(R (R Z4922 u12 12) u76 76),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1853,(R Z5726 u103 103),Z1853,Z1853⟩,⟨(R u120 Z2661 120),(R Z6874 u118 118),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z309,(R (R Z4087 u12 12) u76 76),Z309,Z309⟩,⟨Z1344,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1344,Z1344⟩,⟨Z2136,(R Z6084 u118 118),Z2136,Z2136⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7117 u64 64) u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z509 u76 76),Z4430,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5285 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2273,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2273,Z2273⟩,⟨Z3351,(R (R Z7417 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z927,(R (R Z4737 u12 12) u76 76),Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5464,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6588,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3615,Z7513,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,Z7581,(R u65 Z25 65)⟩,⟨Z986,Z4782,Z986,Z986⟩,⟨Z1760,(R Z5543 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2521 113),Z6696,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z180,Z3883,Z180,Z180⟩,⟨Z1190,(R (R (R Z4945 u12 12) u20 20) u76 76),Z1190,Z1190⟩,⟨(R u40 Z1940 40),(R Z5821 u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2787,(R Z6947 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z350 u103 103),Z4210,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1374,(R (R Z5036 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2187,Z6190,Z2187,Z2187⟩,⟨(R u60 Z3067 60),(R Z7203 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4534,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z5332 u20 20) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),Z6416,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3427,(R (R Z7440 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R Z7669 u88 88),(R u1 Z42 1)⟩,⟨(R Z1040 u88 88),Z4813,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1815,Z5603,Z1815,Z1815⟩,⟨(R u113 Z2557 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4023,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z4967 u12 12) u76 76),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1993,Z5988,Z1993,Z1993⟩,⟨(R u49 Z2908 49),(R Z7026 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4280 u20 20),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1406,(R Z5214 u103 103),Z1406,Z1406⟩,⟨Z2218,Z6260,Z2218,Z2218⟩,⟨Z3207,Z7307,Z3207,Z3207⟩⟩,⟨⟨(R Z771 u80 80),Z4595,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5377 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),(R Z6472 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3498,(R (R Z7459 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,Z7739,(R u1 Z89 1)⟩,⟨Z1108,(R Z4851 u103 103),Z1108,Z1108⟩,⟨Z1832,Z5674,Z1832,Z1832⟩,⟨(R u113 Z2604 113),Z6844,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,(R (R Z4070 u12 12) u76 76),Z285,Z285⟩,⟨Z1311,(R (R Z4986 u12 12) u76 76),Z1311,Z1311⟩,⟨(R (R u40 Z2055 40) u56 56),(R (R Z6044 u16 16) u80 80),(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨Z2989,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2989,Z2989⟩⟩,⟨⟨Z459,Z4350,Z459,Z459⟩,⟨(R (R Z1462 u76 76) u124 124),Z5253,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2241,(R (R Z6312 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3319,(R (R Z7401 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z904 u20 20),(R Z4644 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5434,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2409 109),Z6536,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3566,(R (R Z7484 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R Z7793 u64 64),(R u65 Z127 65)⟩,⟨Z1151,(R (R Z4926 u12 12) u76 76),Z1151,Z1151⟩,⟨Z1860,Z5736,Z1860,Z1860⟩,⟨(R u120 Z2673 120),(R Z6882 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z317,(R (R (R Z4092 u12 12) u76 76) u103 103),Z317,Z317⟩,⟨Z1349,(R (R Z5010 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2156,(R (R Z6112 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u63 Z3016 63),Z7143,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z524,Z4446,Z524,Z524⟩,⟨(R u93 Z1491 93),Z5292,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6356 u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3357,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z934,(R (R Z4741 u12 12) u76 76),Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5474,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2497 49),(R Z6600 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3620,Z7524,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,Z7533,(R u1 Z6 1)⟩,⟨(R Z960 u20 20),(R (R Z4746 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1736,(R Z5482 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2509 113),Z6644,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z141,Z3868,(R Z7822 u64 64),Z141⟩,⟨Z1160,(R (R Z4931 u12 12) u76 76),Z1160,Z1160⟩,⟨(R Z1869 u104 104),Z5759,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2720 113),(R Z6920 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z325,(R (R Z4100 u12 12) u76 76),Z325,Z325⟩,⟨Z1356,(R (R Z5016 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2170,Z6136,Z2170,Z2170⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7158 u118 118),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z554,(R Z4482 u103 103),Z554,Z554⟩,⟨(R u93 Z1496 93),(R Z5314 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6368,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3382,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R Z7604 u64 64),(R u65 Z30 65)⟩,⟨Z1023,(R Z4789 u20 20),Z1023,Z1023⟩,⟨Z1770,(R Z5560 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R Z6730 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z190,(R (R Z3974 u12 12) u76 76),Z190,Z190⟩,⟨(R Z1196 u88 88),(R (R Z4953 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1972 u104 104),Z5855,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 Z2817 120),(R Z6971 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4223 u103 103),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1384,(R (R Z5049 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2198,Z6212,Z2198,Z2198⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7256 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4555,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),(R Z5342 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),Z6436,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3456,(R (R Z7447 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R (R Z7686 u64 64) u88 88),(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),Z4827,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5615,Z1821,Z1821⟩,⟨(R u49 Z2577 49),(R Z6805 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u14 Z256 14),Z4044,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1267 29),(R (R Z4972 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u40 Z2034 40),Z6004,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2942,Z7061,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z408 1),(R Z4294 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,Z5224,Z1411,Z1411⟩,⟨Z2225,Z6284,Z2225,Z2225⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7318,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z830,Z4616,Z830,Z830⟩,⟨(R u93 Z1580 93),(R (R Z5391 u20 20) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,(R Z6488 u88 88),Z2382,Z2382⟩,⟨Z3506,(R (R Z7471 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R Z7753 u64 64),(R u1 Z100 1)⟩,⟨Z1119,Z4861,Z1119,Z1119⟩,⟨(R u40 Z1837 40),Z5693,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2615 113),(R Z6855 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4078 u12 12) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1327,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z6060,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2994 u124 124),Z7089,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u14 Z478 14),Z4382,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1473 29),Z5268,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2248 60),(R (R Z6328 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3327,(R (R Z7407 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z920,Z4676,Z920,Z920⟩,⟨(R Z1654 u88 88),Z5445,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2467,Z6556,Z2467,Z2467⟩,⟨Z3589,Z7492,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R Z7538 u64 64),(R u1 Z18 1)⟩,⟨Z969,Z4770,Z969,Z969⟩,⟨Z1751,Z5497,Z1751,Z1751⟩,⟨(R u113 Z2513 113),Z6660,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3876,(R Z7834 u118 118),(R (R Z165 u12 12) u20 20)⟩,⟨Z1167,(R (R (R Z4938 u12 12) u20 20) u76 76),Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z5777,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2752,(R (R Z6935 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z332,(R (R Z4104 u12 12) u76 76),Z332,Z332⟩,⟨Z1360,(R (R Z5023 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2178,(R Z6152 u118 118),Z2178,Z2178⟩,⟨(R u60 Z3054 60),(R (R Z7191 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z558,Z4506,Z558,Z558⟩,⟨Z1500,(R Z5318 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2316 109),(R Z6384 u118 118),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3395,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R Z7622 u64 64),Z35⟩,⟨Z1030,(R Z4797 u20 20),Z1030,Z1030⟩,⟨Z1789,Z5579,Z1789,Z1789⟩,⟨(R u49 Z2530 49),(R Z6743 u118 118),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z194,Z3990,Z194,Z194⟩,⟨Z1200,(R (R Z4957 u12 12) u76 76),Z1200,Z1200⟩,⟨(R (R Z1976 u104 104) u118 118),Z5964,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u120 (R (R Z2888 u88 88) u118 118) 120),(R (R Z6981 u64 64) u88 88),(R u120 (R (R Z2888 u88 88) u118 118) 120),(R u120 (R (R Z2888 u88 88) u118 118) 120)⟩⟩,⟨⟨Z365,Z4247,Z365,Z365⟩,⟨Z1390,(R (R Z5200 u20 20) u103 103),Z1390,Z1390⟩,⟨Z2209,Z6228,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7284 u118 118),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z724,Z4563,Z724,Z724⟩,⟨(R u93 Z1535 93),(R Z5357 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2334 45),(R Z6452 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3465,(R (R Z7451 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,Z7698,(R u65 Z67 65)⟩,⟨Z1091,Z4836,Z1091,Z1091⟩,⟨(R u40 Z1825 40),Z5633,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2587 49),(R Z6822 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u14 Z265 14),(R (R (R Z4057 u12 12) u20 20) u76 76),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1287 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2041 40),(R Z6012 u118 118),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u60 Z2958 60),(R (R Z7071 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u1 Z421 1),Z4318,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u60 Z1417 60),Z5237,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2233,(R (R Z6298 u16 16) u80 80),Z2233,Z2233⟩,⟨(R u120 Z3304 120),(R Z7357 u118 118),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4624 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1591 93),(R Z5410 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),Z6512,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3540,(R (R Z7476 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3818,Z7776,(R u1 Z104 1)⟩,⟨(R (R Z1143 u88 88) u118 118),(R Z4881 u103 103),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1847,(R Z5717 u103 103),Z1847,Z1847⟩,⟨Z2628,(R Z6868 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4083 u12 12) u76 76),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1336,(R (R Z5000 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z6078,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2998 u124 124),Z7100,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4414,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1484 93),(R Z5277 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2259 60),(R (R Z6340 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3335,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z924,(R (R Z4734 u12 12) u76 76),Z924,Z924⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2484 u80 80),Z6580,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3596,(R Z7509 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R Z7565 u64 64),(R u65 Z22 65)⟩,⟨Z983,Z4774,Z983,Z983⟩,⟨Z1755,Z5527,Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R Z6676 u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z174,Z3880,Z174,Z174⟩,⟨Z1174,(R (R (R Z4942 u12 12) u20 20) u76 76),Z1174,Z1174⟩,⟨Z1924,Z5796,Z1924,Z1924⟩,⟨(R Z2757 u56 56),(R (R Z6943 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z347,(R (R Z4116 u12 12) u76 76),Z347,Z347⟩,⟨Z1368,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1368,Z1368⟩,⟨Z2183,Z6180,Z2183,Z2183⟩,⟨(R u60 Z3061 60),(R (R Z7199 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4523 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1504 29),(R Z5328 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2320 109),(R Z6404 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3418,(R (R Z7437 u16 16) u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R (R Z7655 u88 88) u118 118),(R u1 Z39 1)⟩,⟨(R Z1037 u88 88),Z4804,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1812 u103 103),(R Z5600 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2551 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4000,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1215,(R (R Z4961 u12 12) u76 76),Z1215,Z1215⟩,⟨(R u40 Z1984 40),Z5980,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u120 (R (R (R Z2892 u88 88) u104 104) u118 118) 120),(R Z7008 u64 64),(R u120 (R (R (R Z2892 u88 88) u104 104) u118 118) 120),(R u120 (R (R (R Z2892 u88 88) u104 104) u118 118) 120)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4266 u20 20),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1395,Z5211,Z1395,Z1395⟩,⟨Z2214,(R Z6248 u88 88),Z2214,Z2214⟩,⟨(R Z3183 u61 61),(R (R Z7304 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z750 u13 13),Z4583,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1556 29),(R (R Z5374 u20 20) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6460 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3493,(R (R (R Z7456 u16 16) u80 80) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,Z7716,(R u65 Z71 65)⟩,⟨Z1101,Z4847,Z1101,Z1101⟩,⟨(R u40 Z1829 40),Z5658,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2591 49),Z6841,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z276,(R (R Z4062 u12 12) u76 76),Z276,Z276⟩,⟨Z1307,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1307,Z1307⟩,⟨(R (R u40 Z2051 40) u56 56),Z6030,(R (R u40 Z2051 40) u56 56),(R (R u40 Z2051 40) u56 56)⟩,⟨Z2978,(R (R (R Z7077 u16 16) u80 80) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),Z4336,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1441,Z5245,Z1441,Z1441⟩,⟨Z2238,(R (R Z6306 u16 16) u80 80),Z2238,Z2238⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7398 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4630 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1628 u64 64),Z5426,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6524,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3547,(R (R (R Z7481 u16 16) u80 80) u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3824,(R Z7782 u118 118),(R u65 Z118 65)⟩,⟨(R (R Z1147 u88 88) u118 118),(R (R Z4923 u12 12) u76 76),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1854,(R Z5727 u103 103),Z1854,Z1854⟩,⟨Z2664,(R Z6875 u118 118),Z2664,Z2664⟩⟩,⟨⟨Z310,(R (R Z4088 u12 12) u76 76),Z310,Z310⟩,⟨Z1345,(R (R Z5005 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2150,Z6092,Z2150,Z2150⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7132 u118 118),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z510 u78 78),Z4434,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1488 93),(R Z5286 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2279,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2279,Z2279⟩,⟨Z3352,(R (R (R Z7418 u16 16) u80 80) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z930,(R (R Z4738 u12 12) u76 76),Z930,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5465 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),Z6590,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3616,Z7516,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,Z7586,(R u65 Z26 65)⟩,⟨Z988,(R Z4784 u20 20),Z988,Z988⟩,⟨Z1761,Z5544,Z1761,Z1761⟩,⟨Z2522,Z6704,Z2522,Z2522⟩⟩,⟨⟨Z183,Z3884,Z183,Z183⟩,⟨Z1192,(R (R (R Z4946 u12 12) u20 20) u76 76),Z1192,Z1192⟩,⟨Z1943,(R Z5826 u103 103),Z1943,Z1943⟩,⟨(R u63 Z2802 63),Z6948,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z351 u103 103),Z4211,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1376,(R (R Z5037 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2189,Z6192,Z2189,Z2189⟩,⟨(R u60 Z3068 60),Z7206,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4535,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5334 u20 20),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2325 109),Z6424,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,(R (R Z7442 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R Z7671 u88 88),(R u1 Z43 1)⟩,⟨(R Z1041 u88 88),Z4814,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1817 u103 103),Z5606,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),(R (R (R Z6788 u16 16) u80 80) u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4024,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R (R Z4968 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1996,Z5992,Z1996,Z1996⟩,⟨(R u113 Z2921 113),(R Z7028 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4282 u20 20) u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1407,Z5216,Z1407,Z1407⟩,⟨Z2219,Z6268,Z2219,Z2219⟩,⟨(R Z3208 u118 118),(R Z7308 u88 88),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z772 u80 80),Z4596,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5380 u20 20),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2358 109),(R (R Z6474 u88 88) u118 118),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3500,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3795,(R Z7740 u64 64),(R u1 Z90 1)⟩,⟨Z1111,Z4852,Z1111,Z1111⟩,⟨Z1833,Z5678,Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R Z6847 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z286,(R (R Z4073 u12 12) u76 76),Z286,Z286⟩,⟨Z1316,(R (R Z4989 u12 12) u76 76),Z1316,Z1316⟩,⟨(R (R u40 Z2056 40) u56 56),Z6046,(R (R u40 Z2056 40) u56 56),(R (R u40 Z2056 40) u56 56)⟩,⟨Z2990,Z7082,Z2990,Z2990⟩⟩,⟨⟨(R u14 Z465 14),Z4362,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5260 u103 103),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2242,(R (R Z6314 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3320,(R (R Z7402 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z905 u20 20),Z4651,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5435 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2412 109),Z6544,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3572,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R Z7795 u64 64),(R u65 Z128 65)⟩,⟨Z1152,(R (R Z4927 u12 12) u76 76),Z1152,Z1152⟩,⟨Z1864,Z5745,Z1864,Z1864⟩,⟨(R Z2678 u124 124),(R Z6883 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z318,(R (R Z4093 u12 12) u76 76),Z318,Z318⟩,⟨Z1352,(R (R Z5012 u12 12) u76 76),Z1352,Z1352⟩,⟨Z2157,Z6116,Z2157,Z2157⟩,⟨(R u63 Z3018 63),(R Z7144 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z531,Z4450,Z531,Z531⟩,⟨(R u93 Z1492 93),Z5293,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6358,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3359,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z936,(R (R Z4742 u12 12) u76 76),Z936,Z936⟩,⟨Z1712,Z5475,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6630,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3632,Z7525,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R Z7534 u118 118),(R u1 Z8 1)⟩,⟨Z962,(R (R Z4749 u12 12) u76 76),Z962,Z962⟩,⟨Z1737,(R Z5483 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2510 113),Z6648,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3873,(R Z7829 u64 64),(R (R Z162 u12 12) u20 20)⟩,⟨Z1161,(R (R Z4932 u12 12) u76 76),Z1161,Z1161⟩,⟨(R Z1870 u104 104),(R Z5761 u103 103),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2731 u118 118),(R (R Z6932 u16 16) u80 80),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z328,(R (R Z4101 u12 12) u76 76),Z328,Z328⟩,⟨Z1357,(R (R Z5019 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2171,Z6144,Z2171,Z2171⟩,⟨(R Z3049 u124 124),Z7159,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z555,Z4490,Z555,Z555⟩,⟨(R u93 Z1497 93),(R Z5315 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z6376,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3384,(R (R (R (R Z7429 u16 16) u80 80) u88 88) u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,Z7614,(R u65 Z31 65)⟩,⟨Z1024,(R (R Z4791 u20 20) u103 103),Z1024,Z1024⟩,⟨Z1786,(R Z5561 u103 103),Z1786,Z1786⟩,⟨(R u49 Z2527 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z3975 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1197 u88 88),(R (R Z4954 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5954,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u120 Z2820 120),(R Z6973 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z359,Z4227,Z359,Z359⟩,⟨Z1385,(R Z5194 u20 20),Z1385,Z1385⟩,⟨Z2199,(R Z6216 u118 118),Z2199,Z2199⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7264 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4556,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),(R Z5343 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),Z6440,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,(R (R (R Z7448 u16 16) u80 80) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R (R Z7687 u64 64) u88 88),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),Z4828,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,(R Z5617 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z6811,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4054 u12 12) u76 76),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1278,(R (R Z4973 u12 12) u76 76),Z1278,Z1278⟩,⟨(R u40 Z2035 40),Z6006,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2946,Z7066,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z414 1),(R Z4306 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,(R Z5227 u103 103),Z1412,Z1412⟩,⟨Z2229,Z6288,Z2229,Z2229⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7344,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4621 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z5395 u20 20) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),Z6496,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3527,(R (R Z7472 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R Z7754 u118 118),(R u1 Z101 1)⟩,⟨Z1120,Z4869,Z1120,Z1120⟩,⟨Z1838,Z5696,Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z6863,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z296,(R (R Z4079 u12 12) u76 76),Z296,Z296⟩,⟨Z1329,(R (R Z4995 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u109 Z2115 109),Z6062,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2995 u124 124),Z7091,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4384,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1474 29),(R Z5269 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2250 60),(R (R (R Z6330 u16 16) u80 80) u118 118),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3328,(R (R Z7408 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z921,Z4686,Z921,Z921⟩,⟨(R (R Z1656 u80 80) u88 88),Z5448,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2473,Z6560,Z2473,Z2473⟩,⟨Z3591,(R Z7501 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z7552 u118 118),(R u65 Z19 65)⟩,⟨Z970,Z4771,Z970,Z970⟩,⟨Z1752,Z5501,Z1752,Z1752⟩,⟨(R u113 Z2514 113),Z6664,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3877,(R Z7839 u64 64),(R (R Z166 u12 12) u20 20)⟩,⟨Z1169,(R (R (R Z4939 u12 12) u20 20) u76 76),Z1169,Z1169⟩,⟨(R u109 Z1906 109),(R Z5789 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2753,(R (R Z6937 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z334,(R (R Z4113 u12 12) u76 76),Z334,Z334⟩,⟨Z1362,(R (R Z5024 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2179,Z6164,Z2179,Z2179⟩,⟨(R u60 Z3055 60),(R (R Z7192 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z559 u76 76),Z4515,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1501 29),(R (R Z5319 u20 20) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),Z6388,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3408,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R (R Z7638 u88 88) u118 118),(R u1 Z36 1)⟩,⟨Z1031,Z4799,Z1031,Z1031⟩,⟨Z1791,Z5588,Z1791,Z1791⟩,⟨(R u49 Z2531 49),(R Z6774 u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3992,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1203,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1203,Z1203⟩,⟨(R u40 Z1978 40),Z5968,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u120 (R (R (R Z2889 u88 88) u104 104) u118 118) 120),(R Z6987 u118 118),(R u120 (R (R (R Z2889 u88 88) u104 104) u118 118) 120),(R u120 (R (R (R Z2889 u88 88) u104 104) u118 118) 120)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4254 u20 20),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1391,(R Z5202 u20 20),Z1391,Z1391⟩,⟨Z2210,(R (R Z6236 u16 16) u80 80),Z2210,Z2210⟩,⟨Z3158,(R (R Z7293 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4566,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1553,(R Z5358 u20 20),Z1553,Z1553⟩,⟨(R u45 Z2335 45),(R Z6454 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3488,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,Z7699,(R u65 Z68 65)⟩,⟨Z1095,Z4838,Z1095,Z1095⟩,⟨Z1826,Z5645,Z1826,Z1826⟩,⟨(R u49 Z2588 49),Z6829,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z266,(R (R (R Z4058 u12 12) u20 20) u76 76),Z266,Z266⟩,⟨(R u93 Z1292 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2043 40),Z6016,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u60 Z2959 60),(R (R Z7072 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z429 u13 13),Z4322,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u60 Z1420 60),(R Z5239 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2235,(R (R Z6300 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u120 Z3305 120),(R Z7369 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4626 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5420,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2393 45),(R Z6516 u118 118),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3542,(R (R Z7477 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3820,Z7778,(R u65 Z115 65)⟩,⟨(R (R Z1144 u88 88) u118 118),Z4887,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1848,Z5720,Z1848,Z1848⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6869 u118 118),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z300,(R (R Z4084 u12 12) u76 76),Z300,Z300⟩,⟨Z1337,(R (R Z5002 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u109 Z2128 109),Z6080,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,(R Z7106 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4422,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1485 93),Z5278,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2269,(R (R Z6342 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3337,(R (R Z7413 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z925,(R (R (R Z4735 u12 12) u20 20) u76 76),Z925,Z925⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5459,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6582 u118 118),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3613,(R Z7510 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R Z7571 u88 88),(R u65 Z23 65)⟩,⟨Z984,(R Z4776 u103 103),Z984,Z984⟩,⟨Z1756,(R Z5534 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z6680 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z177,Z3881,Z177,Z177⟩,⟨Z1186,(R (R (R Z4943 u12 12) u20 20) u76 76),Z1186,Z1186⟩,⟨(R u40 Z1936 40),Z5797,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2758 u56 56),(R (R Z6944 u16 16) u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4190 u20 20),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1369,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1369,Z1369⟩,⟨Z2184,Z6184,Z2184,Z2184⟩,⟨(R u60 Z3062 60),(R (R Z7200 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4527,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1505 29),(R Z5329 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),Z6408,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3422,(R (R Z7438 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7657 u88 88),(R u1 Z40 1)⟩,⟨(R Z1038 u88 88),Z4806,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1813 u103 103),Z5601,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2552 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4006,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z4964 u12 12) u76 76),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u40 Z1986 40),(R Z5982 u88 88),(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u49 Z2895 49),(R Z7022 u118 118),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z380,(R Z4270 u20 20),Z380,Z380⟩,⟨Z1396,Z5212,Z1396,Z1396⟩,⟨Z2215,Z6252,Z2215,Z2215⟩,⟨(R Z3205 u118 118),(R (R Z7305 u16 16) u80 80),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z767,Z4584,Z767,Z767⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5375 u20 20),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6468 u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3495,(R (R Z7457 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z87,Z3774,(R Z7732 u64 64),Z87⟩,⟨Z1105,Z4849,Z1105,Z1105⟩,⟨(R u40 Z1830 40),(R Z5664 u103 103),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2602 113),Z6842,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z277,(R (R Z4066 u12 12) u76 76),Z277,Z277⟩,⟨Z1309,(R (R Z4984 u12 12) u76 76),Z1309,Z1309⟩,⟨(R (R u40 Z2053 40) u56 56),Z6036,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨Z2979,(R (R Z7078 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z447 65),(R Z4338 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1444,Z5248,Z1444,Z1444⟩,⟨Z2239,(R (R Z6308 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3317,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z883,(R Z4632 u103 103),Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),Z5432,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2397 45),Z6528,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3560,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3825,(R Z7786 u64 64),(R u65 Z125 65)⟩,⟨Z1148,(R (R Z4924 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1858,(R Z5730 u103 103),Z1858,Z1858⟩,⟨(R u120 Z2666 120),(R (R Z6877 u64 64) u118 118),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z314,(R (R (R Z4089 u12 12) u76 76) u103 103),Z314,Z314⟩,⟨Z1347,(R (R Z5006 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2151,Z6108,Z2151,Z2151⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7136 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4438 u103 103),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1489 93),(R Z5287 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6352,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3353,(R (R Z7419 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z932,(R (R Z4739 u12 12) u76 76),Z932,Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5467,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2491 49),Z6592,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3618,(R Z7517 u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3694,Z7590,(R u65 Z27 65)⟩,⟨Z1017,(R Z4785 u20 20),Z1017,Z1017⟩,⟨Z1762,Z5549,Z1762,Z1762⟩,⟨(R u49 Z2523 49),(R Z6708 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z186,Z3885,Z186,Z186⟩,⟨Z1193,(R (R (R Z4947 u12 12) u20 20) u76 76),Z1193,Z1193⟩,⟨Z1957,(R Z5830 u103 103),Z1957,Z1957⟩,⟨(R u63 Z2805 63),Z6950,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z352 u103 103),Z4215,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1380,(R (R Z5040 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2191,Z6196,Z2191,Z2191⟩,⟨(R u60 Z3072 60),(R Z7210 u118 118),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4546,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5335 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),Z6428,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R Z7675 u88 88),(R u1 Z44 1)⟩,⟨Z1042,Z4816,Z1042,Z1042⟩,⟨Z1818,Z5608,Z1818,Z1818⟩,⟨(R Z2574 u118 118),(R (R Z6791 u16 16) u80 80),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z244,Z4027,Z244,Z244⟩,⟨(R u29 Z1255 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2003,Z5994,Z2003,Z2003⟩,⟨(R u113 Z2928 113),Z7039,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4286 u20 20),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1408,Z5217,Z1408,Z1408⟩,⟨Z2220,Z6272,Z2220,Z2220⟩,⟨(R Z3209 u118 118),Z7310,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R Z773 u80 80),Z4602,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5383 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),(R (R Z6476 u88 88) u118 118),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3501,(R (R Z7468 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,Z7748,(R u1 Z91 1)⟩,⟨Z1113,Z4857,Z1113,Z1113⟩,⟨Z1834,(R Z5681 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6849,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z289,(R (R Z4074 u12 12) u76 76),Z289,Z289⟩,⟨Z1321,(R (R Z4991 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2083,Z6048,Z2083,Z2083⟩,⟨Z2991,Z7084,Z2991,Z2991⟩⟩,⟨⟨(R u14 Z466 14),Z4370,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5261,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2243,(R (R Z6316 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3321,(R (R Z7404 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z906 u20 20),Z4656,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1639,Z5437,Z1639,Z1639⟩,⟨(R u109 Z2421 109),Z6548,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3574,(R (R Z7486 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R Z7796 u64 64),(R u65 Z129 65)⟩,⟨Z1154,(R (R Z4928 u12 12) u76 76),Z1154,Z1154⟩,⟨(R Z1865 u104 104),(R Z5753 u103 103),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2682 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z320,(R (R Z4094 u12 12) u76 76),Z320,Z320⟩,⟨Z1353,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1353,Z1353⟩,⟨Z2159,Z6120,Z2159,Z2159⟩,⟨Z3045,Z7154,Z3045,Z3045⟩⟩,⟨⟨(R Z536 u12 12),Z4462,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1493 93),Z5296,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z6360,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3366,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3366,Z3366⟩⟩,⟨⟨(R Z957 u20 20),(R (R (R Z4743 u12 12) u76 76) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1723,Z5476,Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z6632,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3633,Z7528,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33939 ok33939)
