import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s38302 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 1153022669072302092) (lf 57349)) (node (lf 88255274414894044026257412) (lf 13423370312) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922748) (lf 116559910174766) (lf 140750441922748) (lf 140750441922748)) (node (lf 140752589668568) (lf 16846225512) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 11208417415) (lf 3318163) (lf 134151425392676) (lf 11208417415)) (node (lf 90673421184014633310388236) (lf 9297933711458680799248) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119310502125765) (lf 9298167919530025418806) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 130852286480432) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365067) (lf 918841536031588368) (lf 135255903092846) (lf 87420906365067)) (node (lf 93089501971846011145191444) (lf 9297942726354516951070) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726246480931749908) (lf 1130493675550572552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566565) (lf 138005219033168) (lf 8389566565) (lf 8389566565))) (node (node (lf 12282224791) (lf 954858789453594670) (lf 1098979471933440056) (lf 12282224791)) (node (lf 1414164371881738282) (lf 7084369473998944649260) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1008925627905638600) (lf 891797947900542990) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 210014640652382) (lf 828737103596027912) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1335431) (lf 3375413) (lf 107761669537806) (lf 1335431)) (node (lf 10847144912192639614982) (lf 963882483530252364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 7379562419573154644020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 891802896575283236) (lf 1892515) (lf 1892515))) (node (node (lf 9731907717) (lf 3244397) (lf 15570108464) (lf 9731907717)) (node (lf 61026184060971) (lf 7822230214356251344912) (lf 61026184060971) (lf 61026184060971)) (node (lf 12175328511995280900106) (lf 7896161332227578953792) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1941613) (lf 1130537659237564472) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898509) (lf 819744752982736926) (lf 882796791798988838) (lf 44531361898509)) (node (lf 9002857885867424645268) (lf 8264961087021922041886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 1130531058946473992) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298262528114529304756) (lf 1130538761970434152) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14563860617) (lf 963869287243235380) (lf 1044942872669454404) (lf 14563860617)) (node (lf 9224227824150015983770) (lf 7822320301741961707564) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 1130494775867523092) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 972852292208951304) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 140747018207246) (lf 2483200005)) (node (lf 15637733513) (lf 16912769148) (lf 15637733513) (lf 15637733513)) (node (lf 12027736542807803314182) (lf 123157382692916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564517) (lf 137999849750566) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3219847) (lf 13153992772) (lf 13624270987)) (node (lf 1071961176664260750) (lf 7527172381168909221904) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121509793800333) (lf 8265096218100487585864) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 1098986071620747332) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 1135014319085289502) (lf 108857020432432) (lf 1543675923)) (node (lf 101717107859607) (lf 7822338308443889827870) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 1130493675819008012) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805122822326) (lf 9076428662987640897544) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 156136825323532) (lf 963870386754863158) (lf 1071965570347958342) (lf 156136825323532)) (node (lf 16980091061) (lf 9298122878036193493036) (lf 16980091061) (lf 16980091061)) (node (lf 1024093) (lf 137998776008726) (lf 1024093) (lf 1024093)) (node (lf 3375377) (lf 9003074032256896827400) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1543577607) (lf 3457357) (lf 17181098006) (lf 1543577607)) (node (lf 15772000427) (lf 6715326490739862650896) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 8265042165009354391606) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 1130537658029604902) (lf 7047274567) (lf 7047274567))) (node (node (lf 95117487743109) (lf 105564055560256) (lf 15570108496) (lf 95117487743109)) (node (lf 12282405043) (lf 7084324430306089467934) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 138552693194836) (lf 1728595) (lf 1728595)) (node (lf 17248919785) (lf 1098987171132375110) (lf 17248919785) (lf 17248919785))) (node (node (lf 12147925125) (lf 954857684640038947) (lf 1108016358136594480) (lf 12147925125)) (node (lf 106115288719541) (lf 7379481350381815316524) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288983) (lf 1071941932861472780) (lf 6510288983) (lf 6510288983)) (node (lf 2072827) (lf 118756383326216) (lf 2072827) (lf 2072827))) (node (node (lf 1335331) (lf 12885450816) (lf 1062977062656868432) (lf 1335331)) (node (lf 12953575583) (lf 7379562416274619760686) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 16845668388) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 135249326424076) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548871) (lf 3326251) (lf 8707754992490189996044) (lf 548871)) (node (lf 12148056197) (lf 963880284506996808) (lf 12148056197) (lf 12148056197)) (node (lf 565315) (lf 7896161322331974303790) (lf 565315) (lf 565315)) (node (lf 827427) (lf 16846274670) (lf 827427) (lf 827427))) (node (node (lf 1188959098322862084) (lf 3514795) (lf 101166210285606) (lf 1188959098322862084)) (node (lf 130303739125925) (lf 7379481334988652527632) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125705) (lf 7896107289032050409536) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257865) (lf 135250333057072) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938927759) (lf 954842291477438480) (lf 8781397866791225835556) (lf 96217938927759)) (node (lf 99517816152213) (lf 7527082316872943042590) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 137997836484616) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329169461) (lf 1130533263338471512) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905047) (lf 1008913530592428078) (lf 9076770962947600744504) (lf 14429905047)) (node (lf 1548443) (lf 7896026213243641315372) (lf 1548443) (lf 1548443)) (node (lf 778315) (lf 972862741193359374) (lf 778315) (lf 778315)) (node (lf 1720439936224313406) (lf 7969876220142187741192) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 1597579) (lf 3359031) (lf 127552879132686) (lf 1597579)) (node (lf 12282290311) (lf 1135019264605519939) (lf 12282290311) (lf 12282290311)) (node (lf 117111478853765) (lf 8265006135112823734324) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 1044925283906158628) (lf 1990851) (lf 1990851))) (node (node (lf 13490004101) (lf 3244399) (lf 16509747248) (lf 13490004101)) (node (lf 61026049810471) (lf 7379517363785671557136) (lf 61026049810471) (lf 61026049810471)) (node (lf 1053954476615417994) (lf 9298122889031309770816) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13429720636300764741676) (lf 891820488761327684) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 26939175837705) (lf 900806791725080606) (lf 1062940778772955174) (lf 26939175837705)) (node (lf 65424767508531) (lf 105563719991326) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426780905495) (lf 1130534357481406472) (lf 65426780905495) (lf 65426780905495)) (node (lf 974951) (lf 1099009161364930670) (lf 974951) (lf 974951))) (node (node (lf 14564139157) (lf 1008913530995081268) (lf 1107993268392165444) (lf 14564139157)) (node (lf 532541) (lf 112161729380396) (lf 532541) (lf 532541)) (node (lf 1663131) (lf 1130511268542185492) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 1098953083654373384) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 140747018469390) (lf 10000343173)) (node (lf 15637880969) (lf 963886881576763476) (lf 15637880969) (lf 15637880969)) (node (lf 127008023044231) (lf 9298113875234985246772) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 891803996086911014) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020005387) (lf 3441021) (lf 130855037943876) (lf 3020005387)) (node (lf 26941189365777) (lf 9298059812248247402512) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062962225558880396) (lf 9298167929425630068808) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127393965) (lf 140750642962500) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 878300894926897196) (lf 1098987168514752560) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 116558836432926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 1130504670935449612) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913337) (lf 7969633025762309292040) (lf 7986913337) (lf 7986913337))) (node (node (lf 1302559) (lf 1008906383028650038) (lf 8560262136579375169606) (lf 1302559)) (node (lf 4362592311) (lf 98967723868206) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 891797948437413910) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 675616913140924428) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 8560181045397803286550) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 86871082516496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 7896125297933001785398) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 138001057775664) (lf 7449927719) (lf 7449927719))) (node (node (lf 774698310208405636) (lf 774708755769425936) (lf 16509747280) (lf 774698310208405636)) (node (lf 16308953267) (lf 7822194193255813709854) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 8265105231896812109908) (lf 14295916691) (lf 14295916691)) (node (lf 17181819112) (lf 140750777180230) (lf 17181819112) (lf 17181819112))) (node (node (lf 954862087049461892) (lf 1008900885470511148) (lf 140753998102576) (lf 954862087049461892)) (node (lf 12953526455) (lf 7895990184446622285868) (lf 12953526455) (lf 12953526455)) (node (lf 5973385289) (lf 140747891376140) (lf 5973385289) (lf 5973385289)) (node (lf 1711436585663037532) (lf 135249057988616) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 417827) (lf 963875884313002048) (lf 140753863868496) (lf 417827)) (node (lf 1581121) (lf 7896071250339426730030) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 2056240) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473695) (lf 7969732107153134878732) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506477) (lf 140746884251660) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1135017070347386952) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 9298122879135705120814) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 2097307) (lf 1892581) (lf 1892581))) (node (node (lf 1188989885118226438) (lf 3228003) (lf 130853024677926) (lf 1188989885118226438)) (node (lf 846771849111306380) (lf 7895990169053459496976) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595131529) (lf 7822338327135587500096) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908937) (lf 1130512370469748792) (lf 1908937) (lf 1908937))) (node (node (lf 711647915559436422) (lf 1134996725959720976) (lf 1098968476816900132) (lf 711647915559436422)) (node (lf 134702591025301) (lf 8264952079822667284510) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 1130511267736879112) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461525) (lf 1130538760896692312) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100615985488007) (lf 900818892459933748) (lf 1153055657374416952) (lf 100615985488007)) (node (lf 1564827) (lf 7527136367765052981292) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 1130533258372415502) (lf 1810643) (lf 1810643)) (node (lf 17248821441) (lf 9076680864566774104072) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1089541) (lf 3359035) (lf 17181032462) (lf 1089541)) (node (lf 127005338427527) (lf 14228676692) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670172896167502018) (lf 7822320306140008218676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 1071946881670430756) (lf 7315726437) (lf 7315726437))) (node (node (lf 1646729) (lf 3482023) (lf 12348686392) (lf 1646729)) (node (lf 96218744414351) (lf 8264961079325340647440) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 7896125307828606435400) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 972885282054144068) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10035244958226898321416) (lf 10603749406) (lf 882806686598234160) (lf 10035244958226898321416)) (node (lf 65424767508503) (lf 9298023791147809767454) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038389123694614) (lf 1130538755527983112) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 140753461534830) (lf 7986798679) (lf 7986798679))) (node (node (lf 118759605059732) (lf 900819985864507427) (lf 8781623064364780814404) (lf 118759605059732)) (node (lf 8389107765) (lf 116559775957036) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 1044920335634071572) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 8707836055084459556872) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 134150351650836) (lf 11074117765)) (node (lf 1044936279761125512) (lf 1008923977362178134) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8486466154191170060422) (lf 7379562420672666271798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 972868789379727398) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217707533) (lf 3359103) (lf 13288210502) (lf 42334217707533)) (node (lf 1369121227842879504) (lf 116557896908816) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750395977) (lf 138552156323916) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449927727) (lf 972886381565771846) (lf 7449927727) (lf 7449927727))) (node (node (lf 5704425491) (lf 900814488306286627) (lf 134148203872304) (lf 5704425491)) (node (lf 9076653869361651826838) (lf 7896161313535881281566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 1130512367516958732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852597337) (lf 8707538817509052563464) (lf 7852597337) (lf 7852597337))) (node (node (lf 1288081174635470862) (lf 1135014320695902262) (lf 9003056051943247773766) (lf 1288081174635470862)) (node (lf 4228309039) (lf 9297969756748374245422) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1130522263792844822) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 101164465455116) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 9076843001849941131286) (lf 4765048839)) (node (lf 59926672416811) (lf 6641602564839673528336) (lf 59926672416811) (lf 59926672416811)) (node (lf 57730333745221) (lf 117659958689846) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 138001997414448) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891447050372) (lf 819734300642795536) (lf 135254426697816) (lf 918828891447050372)) (node (lf 31339638579221) (lf 6715398556030482104350) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 698134917183275016) (lf 1744981) (lf 1744981)) (node (lf 7852679251) (lf 138004279394384) (lf 7852679251) (lf 7852679251))) (node (node (lf 47832447049751) (lf 810743601377476654) (lf 8707746009480191049784) (lf 47832447049751)) (node (lf 1515701) (lf 7084360466799689891884) (lf 1515701) (lf 1515701)) (node (lf 14564384981) (lf 16845488142) (lf 14564384981) (lf 14564384981)) (node (lf 14020088509751603462204) (lf 7969741112153366380552) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1466531) (lf 1135012670153392192) (lf 9076897081329353392216) (lf 1466531)) (node (lf 1441187619047702584) (lf 109962840309806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457315920) (lf 16845930564) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195173) (lf 76971183046668) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 82472901722126) (lf 1335429)) (node (lf 30239724199943) (lf 13691805772) (lf 30239724199943) (lf 30239724199943)) (node (lf 1613893) (lf 7822239241346715402292) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 90170355744804) (lf 1876131) (lf 1876131))) (node (node (lf 1122439) (lf 3211625) (lf 13153894448) (lf 1122439)) (node (lf 8707709974640019669132) (lf 7084360451406527102992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262138234951729288) (lf 116561118134336) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 1130531062167699512) (lf 7449960491) (lf 7449960491))) (node (node (lf 783713206178758790) (lf 783715955963707422) (lf 1107976775717486630) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 7527091324072197799966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 137997836746760) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 1071984265065775208) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10134659209) (lf 12080144436) (lf 9002902928456405270596) (lf 10134659209)) (node (lf 2056371) (lf 8265006130714777223212) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 1107970730014720014) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 8560181037701221892104) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 78070694674446) (lf 4630585349)) (node (lf 11208532105) (lf 15033172003) (lf 11208532105) (lf 11208532105)) (node (lf 8412670172895966150788) (lf 7896125296833490157620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 1107975678689460260) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3424633) (lf 134152767569976) (lf 9597722763)) (node (lf 131404458745999) (lf 105562780467216) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939107644646129676) (lf 117661166649416) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676941) (lf 1062957274601717828) (lf 15906676941) (lf 15906676941))) (node (node (lf 79724123619464) (lf 963857187447791646) (lf 972885277557686320) (lf 79724123619464)) (node (lf 65424633159703) (lf 7896107270340352737310) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653084887) (lf 698140415009931276) (lf 135804653084887) (lf 135804653084887)) (node (lf 135805928259798) (lf 140753998405750) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1302683) (lf 12215148598) (lf 9076843027138708570180) (lf 1302683)) (node (lf 12953559221) (lf 7896161321232462676012) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 140747891441684) (lf 8389369941) (lf 8389369941)) (node (lf 3195149) (lf 8707908112678497615880) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3375433) (lf 10066722838) (lf 13221798021)) (node (lf 3154485291) (lf 1135030262339436640) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 8265006136212335362102) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041038983332) (lf 1062940781927301158) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 130855172161606) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 9298113855443775946768) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791060552) (lf 9298122895628379537484) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 131407344877742) (lf 1062958374113345606) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10182981059645083369476) (lf 918841537910636588) (lf 1062968266563715120) (lf 10182981059645083369476)) (node (lf 3825655861) (lf 9298122870339612098590) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 1044920335097200652) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693418338862825560) (lf 101164197019656) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 999886538786652302) (lf 918839888039215168) (lf 1071975465952673872) (lf 999886538786652302)) (node (lf 516143) (lf 7822239238048180518958) (lf 516143) (lf 516143)) (node (lf 778327) (lf 1130534358420930582) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 118756651761676) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 108862657576996) (lf 13355786375)) (node (lf 59926672416805) (lf 7527046280379342618640) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852041) (lf 8265096208204882935862) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 127553751547952) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603750411) (lf 878307490117713936) (lf 17181769832) (lf 25840603750411)) (node (lf 31339638464533) (lf 95668115193886) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 1130484879457419272) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 138004682096720) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671546515) (lf 900827139535339566) (lf 8560181064089500958776) (lf 10671546515)) (node (lf 499755) (lf 7822230229749414133804) (lf 499755) (lf 499755)) (node (lf 123709622493385) (lf 85221681004558) (lf 123709622493385) (lf 123709622493385)) (node (lf 9445872513900345131196) (lf 74772159791112) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10773132750418740527108) (lf 918844280247222339) (lf 9076897093423981297774) (lf 10773132750418740527108)) (node (lf 141300197744825) (lf 112161863598126) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942040) (lf 2056272) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326245) (lf 140746883989516) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 882782498147827724) (lf 90117)) (node (lf 12148121765) (lf 954873077803057187) (lf 12148121765) (lf 12148121765)) (node (lf 140750441922744) (lf 117659421818926) (lf 140750441922744) (lf 140750441922744)) (node (lf 140752589652184) (lf 15838961772) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 13355901063) (lf 3375457) (lf 135250937036836) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 6641611572038928285712) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147973) (lf 7527172407557188288576) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 138004682096688) (lf 15503777959) (lf 15503777959))) (node (node (lf 96216999387275) (lf 9663963152) (lf 135256305746036) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 6715425577628246376478) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400518164) (lf 747682759421771784) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566549) (lf 17181139024) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429708439) (lf 963865988708352046) (lf 140749837041720) (lf 14429708439)) (node (lf 1564861) (lf 7527091331768779194412) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 1130512367651176462) (lf 778333) (lf 778333)) (node (lf 210014640652350) (lf 8560117987306438590472) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1597575) (lf 3391797) (lf 108861181181966) (lf 1597575)) (node (lf 12282355879) (lf 1008918477656555596) (lf 12282355879) (lf 12282355879)) (node (lf 97926681115941660810297348) (lf 105565196386356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1130512369127571492) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499205) (lf 3309933) (lf 15838576688) (lf 110510650499205)) (node (lf 26941189316623) (lf 8264952072126085890064) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 8265096213702441074752) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478797) (lf 1130538758749208632) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 26939175854089) (lf 819741998096760862) (lf 7969876236634862157862) (lf 26939175854089)) (node (lf 1499191) (lf 9297978755151535980574) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1062934733338279944) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041811574325428) (lf 140753058881640) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14564139159) (lf 963869282075697204) (lf 1062957271447371844) (lf 14564139159)) (node (lf 1548349) (lf 7896107278036934131756) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 137998641790996) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 1044909887320621064) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 891790796914212878) (lf 4630683653)) (node (lf 12416491657) (lf 16912449603) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821732469624815622) (lf 138550545711156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1130504672680280102) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 118760409858116) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 109960827043856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 9298113886230101524552) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 1130537660042870852) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3422740499) (lf 783720904101576748) (lf 972886377069330480) (lf 3422740499)) (node (lf 135802102669479) (lf 7896125284738862252062) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 747682759690207244) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 1152998479547695112) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 156136825651220) (lf 963870381587324982) (lf 1098987168514834502) (lf 156136825651220)) (node (lf 16980091053) (lf 9298167914032467279916) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 1130504671606538262) (lf 15101305045) (lf 15101305045)) (node (lf 3457297) (lf 78074720927756) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3178833) (lf 1098960780235505686) (lf 2617319431)) (node (lf 11745452171) (lf 7084261372214724771856) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 9298059833138968330294) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 1107976778201088038) (lf 7047274535) (lf 7047274535))) (node (node (lf 112709673787525) (lf 734173610343907344) (lf 15838576720) (lf 112709673787525)) (node (lf 12148170899) (lf 7379472335485979164702) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 123159664394326) (lf 5839167571) (lf 5839167571)) (node (lf 140753462198504) (lf 1130537660177088582) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 14295408773) (lf 954857689941966892) (lf 140753461166128) (lf 14295408773)) (node (lf 12416639157) (lf 7527055302971760164908) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 1098963530625744908) (lf 5973401673) (lf 5973401673)) (node (lf 2056435) (lf 127552476479496) (lf 2056435) (lf 2056435))) (node (node (lf 303139) (lf 13087801408) (lf 1099005860212703312) (lf 303139)) (node (lf 12819292335) (lf 7527136368864564609070) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 11141341222) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 17181016076) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3375405) (lf 972854491232206860) (lf 155659)) (node (lf 15369412773) (lf 1008916274136809507) (lf 15369412773) (lf 15369412773)) (node (lf 581699) (lf 8265096203806836424750) (lf 581699) (lf 581699)) (node (lf 876647) (lf 16846323828) (lf 876647) (lf 876647))) (node (node (lf 9740205138888510980100) (lf 3539297) (lf 107763280150566) (lf 9740205138888510980100)) (node (lf 130304812884133) (lf 7527055287578597376016) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908967) (lf 138005219033136) (lf 1908967) (lf 1908967))) (node (node (lf 96217938911371) (lf 954870333050617872) (lf 1153012775078117412) (lf 96217938911371)) (node (lf 134702322573477) (lf 98966650126366) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771093) (lf 828747552714588168) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576213) (lf 1071975468972752984) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615985488019) (lf 1135002774548742190) (lf 9003056044246666379320) (lf 100615985488019)) (node (lf 2056381) (lf 8264961094718503436332) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 1044920335231418382) (lf 680011) (lf 680011)) (node (lf 17249050849) (lf 8560172030501967134728) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335443) (lf 3408183) (lf 129751902421006) (lf 1335443)) (node (lf 15503646887) (lf 1135019269370642508) (lf 15503646887) (lf 15503646887)) (node (lf 125908377247941) (lf 9298023803242437673012) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 1130531060825522212) (lf 1990819) (lf 1990819))) (node (node (lf 1187977) (lf 3285391) (lf 2097200) (lf 1187977)) (node (lf 61026049810447) (lf 7527091316375616405520) (lf 61026049810447) (lf 61026049810447)) (node (lf 1679437) (lf 9298167925027583557696) (lf 1679437) (lf 1679437)) (node (lf 16980484331) (lf 1130512371275055172) (lf 16980484331) (lf 16980484331))) (node (node (lf 44531361882121) (lf 900827138461597726) (lf 9076770953051996094502) (lf 44531361882121)) (node (lf 34638441930791) (lf 7822284265248361283614) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151174) (lf 1098963530357309448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974935) (lf 1130537662861443182) (lf 974935) (lf 974935))) (node (node (lf 14564139145) (lf 1135006073083625524) (lf 140750642348100) (lf 14564139145)) (node (lf 8389140541) (lf 7896125292435443646508) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 891797948303196180) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3514795) (lf 1107960283043332104) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 9932505108) (lf 11074084997)) (node (lf 101166211170440) (lf 1008922877850550356) (lf 101166211170440) (lf 101166211170440)) (node (lf 1035945575462789314) (lf 8265105214304626065460) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 1130512369261789222) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167489035) (lf 3473789) (lf 134153572876356) (lf 5167489035)) (node (lf 35737416622097) (lf 112159850332176) (lf 35737416622097) (lf 35737416622097)) (node (lf 1062970472097464460) (lf 116561923440716) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298226494919463764140) (lf 140754334285892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7748434236364146507923) (lf 819749701120606252) (lf 118753162035248) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 117658348077086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 882790748511567884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986815065) (lf 8707502788712033533960) (lf 7986815065) (lf 7986815065))) (node (node (lf 1288063580368977934) (lf 1135007169977434147) (lf 9002983994349209714758) (lf 1288063580368977934)) (node (lf 4362592303) (lf 7822230230848925761582) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 1130512368188047382) (lf 16980353237) (lf 16980353237)) (node (lf 3277077) (lf 90169349013516) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3424597) (lf 972859988790345750) (lf 4764852231)) (node (lf 1417261) (lf 7822131135164449013776) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 8265060179407863906358) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 107762541953072) (lf 7986798663) (lf 7986798663))) (node (node (lf 918813498284261508) (lf 878296495001272336) (lf 2097232) (lf 918813498284261508)) (node (lf 16308920467) (lf 7895981169550786134046) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 9298122900026426048596) (lf 16309215443) (lf 16309215443)) (node (lf 17181802728) (lf 118757658394704) (lf 17181802728) (lf 17181802728))) (node (node (lf 1237015) (lf 1008913530458210348) (lf 7305793459875714990136) (lf 1237015)) (node (lf 1515703) (lf 8264925065921484406828) (lf 1515703) (lf 1515703)) (node (lf 6510288969) (lf 698140415144149006) (lf 6510288969) (lf 6510288969)) (node (lf 1711436585663037500) (lf 17180983304) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1351843) (lf 963875879145463872) (lf 8707908156658962727000) (lf 1351843)) (node (lf 35738356228145) (lf 8265006131814288850990) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 12349300792) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490079) (lf 9002749775282748817420) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 8707836057283482812428) (lf 1106053)) (node (lf 125905692565637) (lf 13690830883) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 9298167915131978907694) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 2097403) (lf 1925349) (lf 1925349))) (node (node (lf 1188989885118226436) (lf 3309923) (lf 135251071254566) (lf 1188989885118226436)) (node (lf 1062952877763674276) (lf 8264925050528321617936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044953874296258756) (lf 7896125303430559924288) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449976939) (lf 101165472284728) (lf 7449976939) (lf 7449976939))) (node (node (lf 783705509597364358) (lf 1134986279256612880) (lf 8707755005684329529380) (lf 783705509597364358)) (node (lf 103915996881045) (lf 9297969747952281223198) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 891797947497889800) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461493) (lf 140751985139800) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118208171532423) (lf 918833290969448500) (lf 891820483728162884) (lf 118208171532423)) (node (lf 2056383) (lf 105564659515436) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 1071941932995690510) (lf 1810635) (lf 1810635)) (node (lf 141304157438144) (lf 1153029265873731592) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 872488965) (lf 3391803) (lf 6125057700878335901710) (lf 872488965)) (node (lf 127005875298439) (lf 14362632278) (lf 127005875298439) (lf 127005875298439)) (node (lf 7822338331541218279556) (lf 8265042163909842763828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 1130534359360454692) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3252619) (lf 118759604551736) (lf 1138699)) (node (lf 105015105872015) (lf 9297978747454954586128) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162573) (lf 8265060189303468556360) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 1130522266879852612) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 79724190736521) (lf 13087522846) (lf 1044936275599491120) (lf 79724190736521)) (node (lf 30239992635415) (lf 7527172388865490616350) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 140747891343368) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 1130538762775740532) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684649324680) (lf 900819985864613942) (lf 9002983993249698086980) (lf 972878684649324680)) (node (lf 499757) (lf 117659287601196) (lf 499757) (lf 499757)) (node (lf 8389402717) (lf 1071941933398343700) (lf 8389402717) (lf 8389402717)) (node (lf 3227913) (lf 8781623031379431981064) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 135249863294996) (lf 13221601413)) (node (lf 127555698213000) (lf 1135024764781297750) (lf 127555698213000) (lf 127555698213000)) (node (lf 1035945575395639430) (lf 7527136373262611120182) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 1130522264866586662) (lf 16443547845) (lf 16443547845))) (node (node (lf 3020005381) (lf 3383707) (lf 118760544075846) (lf 3020005381)) (node (lf 1369129474381430800) (lf 117657408552976) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 44535388905489) (lf 7896161338824648720460) (lf 44535388905489) (lf 44535388905489)) (node (lf 1648378493627318318) (lf 1130522267014070342) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 3556941829) (lf 900814494413422636) (lf 135247849717808) (lf 3556941829)) (node (lf 9076653868811560468630) (lf 8265096195010743402526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 85221547048972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852597305) (lf 90169080578056) (lf 7852597305) (lf 7852597305))) (node (node (lf 10551960982613777367054) (lf 900825483422728227) (lf 9076843028238220197958) (lf 10551960982613777367054)) (node (lf 4228309023) (lf 7084369475098456277038) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 1044920335768289302) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 107761535320076) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 11006246948) (lf 9597689991)) (node (lf 59926403964965) (lf 6715389541134645952528) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166948361) (lf 123157516910646) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 10402529328) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891648401540) (lf 819744752043212816) (lf 17181638744) (lf 918828891648401540)) (node (lf 29140480991253) (lf 7084333437505344225310) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610181) (lf 1130480481410842632) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 129752774836304) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777044239291965458) (lf 819750800632234030) (lf 9002893914660080746552) (lf 10256777044239291965458)) (node (lf 1581241) (lf 7379508371979579588652) (lf 1581241) (lf 1581241)) (node (lf 123709622509769) (lf 738675560569667598) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224719085) (lf 8707610875103090622472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351717) (lf 1135012667535679552) (lf 1153055659521900632) (lf 1351717)) (node (lf 1441187619047702576) (lf 7822320302841473335342) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401323098192) (lf 13288824902) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227941) (lf 972854491231944716) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 90169483231246) (lf 1597573)) (node (lf 10846928735012479320070) (lf 954875276826345539) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734412161093) (lf 7896026217641687826484) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 137999715532836) (lf 1925351) (lf 1925351))) (node (node (lf 13490004103) (lf 3309929) (lf 13288128560) (lf 13490004103)) (node (lf 1062952877763625100) (lf 7379508356586416799760) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044953874296258696) (lf 117660629778496) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040960235) (lf 1071957876786708536) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 783713201077731358) (lf 140748628820006) (lf 1187857)) (node (lf 9002857885867424759956) (lf 100066161770526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 972862740790706184) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980596) (lf 1130534363923857512) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12416376981) (lf 13087703092) (lf 9076689904751377694788) (lf 12416376981)) (node (lf 1400987) (lf 9298023798844391161900) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 738675560972320788) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 9002902895471056437256) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 972855590743572494) (lf 1409392645)) (node (lf 15637733541) (lf 15033720928) (lf 15637733541) (lf 15637733541)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1130538757407031332) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 3449251) (lf 135252279214136) (lf 11476770955)) (node (lf 855780147877691534) (lf 7822284257551779889168) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871749) (lf 123158724870216) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 1130533261996294212) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731948684) (lf 1008895937332641822) (lf 1044942872669356080) (lf 9731948684)) (node (lf 93694038668630720082395158) (lf 8265042151815214858270) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 10403020812) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805928259766) (lf 140754334695542) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1269907) (lf 12214362166) (lf 972886377069412422) (lf 1269907)) (node (lf 12953559213) (lf 8265096202707324796972) (lf 12953559213) (lf 12953559213)) (node (lf 761941) (lf 16845553686) (lf 761941) (lf 761941)) (node (lf 3244301) (lf 9003056017858387312648) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3293515) (lf 101165136543766) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 6346391609265000529936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 9298023804341949300790) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 1130533259983028262) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 3539327) (lf 135253218738246) (lf 95117487743115)) (node (lf 3557187603) (lf 6420241643651337650206) (lf 3557187603) (lf 3557187603)) (node (lf 1513254010118275088) (lf 9298167931624653324364) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16040960233) (lf 1130533262130511942) (lf 16040960233) (lf 16040960233))) (node (node (lf 12147925139) (lf 11543085091) (lf 1098997064119550000) (lf 12147925139)) (node (lf 4362543159) (lf 9298167906335885885470) (lf 4362543159) (lf 4362543159)) (node (lf 48934106603593) (lf 1130531059214909452) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693418338862694456) (lf 107761266884616) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 999903581552459926) (lf 918841539252813888) (lf 1098997064119550032) (lf 999903581552459926)) (node (lf 516127) (lf 7896026214343152943150) (lf 516127) (lf 516127)) (node (lf 6376054815) (lf 1130537656955863062) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 127552744914956) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134610055) (lf 3440987) (lf 11006509092) (lf 10134610055)) (node (lf 59926672416781) (lf 94567664025616) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874249) (lf 9298113876334496874550) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 138004279394352) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603750407) (lf 900809545336029200) (lf 134156257230956) (lf 25840603750407)) (node (lf 64325255864357) (lf 7822203200455068467230) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 1130485978969063432) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 134150821412944) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 918829992434565166) (lf 972878680488017976) (lf 12282159251)) (node (lf 516147) (lf 7896017206044386557996) (lf 516147) (lf 516147)) (node (lf 15101272277) (lf 137998239137806) (lf 15101272277) (lf 15101272277)) (node (lf 9445872513900345000124) (lf 972852292208689160) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10773348927599370608674) (lf 918844288233209928) (lf 1153056760912593012) (lf 10773348927599370608674)) (node (lf 106115624304824) (lf 7822338317239982850094) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958095064) (lf 14496784472) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162407) (lf 7231952416195958210572) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 7969876222341210996748) (lf 90119)) (node (lf 11611185285) (lf 954873077803057219) (lf 11611185285) (lf 11611185285)) (node (lf 140750441906360) (lf 123156980039726) (lf 140750441906360) (lf 140750441906360)) (node (lf 843877) (lf 16846258284) (lf 843877) (lf 843877))) (node (node (lf 13356032135) (lf 3408225) (lf 17181212708) (lf 13356032135)) (node (lf 90673421238057828838834188) (lf 6715398548333900709904) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 110514274869385) (lf 109964048269376) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 134150821412912) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365063) (lf 9664225296) (lf 17181868148) (lf 87420906365063)) (node (lf 93091568025198314593337364) (lf 7084360459103108497438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 1130494775062216712) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566517) (lf 1044953871208480856) (lf 8389566517) (lf 8389566517))) (node (node (lf 12282159239) (lf 1008901980485435427) (lf 8560262128882793775160) (lf 12282159239)) (node (lf 1548467) (lf 100067101294636) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 85221681266702) (lf 761939) (lf 761939)) (node (lf 210014640521278) (lf 7305793433487435923464) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1204363) (lf 3424565) (lf 9530114062) (lf 1204363)) (node (lf 11745419399) (lf 1008918479804039244) (lf 11745419399) (lf 11745419399)) (node (lf 97926681115943859833552900) (lf 7822284277342989189172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 972867689868099620) (lf 1925315) (lf 1925315))) (node (node (lf 1122437) (lf 3342701) (lf 15972810800) (lf 1122437)) (node (lf 61026184060967) (lf 9297969740255699828752) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 9298113881832055013440) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429645) (lf 140749837656120) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 44531361898505) (lf 864780749256523806) (lf 891803991053746214) (lf 44531361898505)) (node (lf 31339772796967) (lf 7379562407478526738462) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254295) (lf 1130533257969762312) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 1130534364192292972) (lf 2023543) (lf 2023543))) (node (node (lf 12416360585) (lf 963877534721294388) (lf 1071964470836330564) (lf 12416360585)) (node (lf 4362575925) (lf 8265042159511796252716) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 1130504671472320532) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 1062924286098538504) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 972855590743834638) (lf 4630814725)) (node (lf 15637880997) (lf 16913031292) (lf 15637880997) (lf 15637880997)) (node (lf 127008023060679) (lf 7896161325630509187124) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906709733) (lf 882796796832153638) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3391869) (lf 127556503011396) (lf 1155085)) (node (lf 8781505959233624260750) (lf 7822320286348798918672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097464516) (lf 8265105225299742343240) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590573) (lf 1107993270875504708) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10109185075051545919507) (lf 810742501865848876) (lf 1044943972181000240) (lf 10109185075051545919507)) (node (lf 135802102669463) (lf 8265060166213724373022) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 85221546786828) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913385) (lf 78074452492296) (lf 7986913385) (lf 7986913385))) (node (node (lf 156136825651212) (lf 963877534855512118) (lf 1107994367903793222) (lf 156136825651212)) (node (lf 1135012671898681516) (lf 7379508373079091216430) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101305037) (lf 882790749182656534) (lf 15101305037) (lf 15101305037)) (node (lf 3490065) (lf 81373255860236) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 7231952421693516349462) (lf 4764803079)) (node (lf 15772016811) (lf 7379409277394614468624) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745223) (lf 112162400469046) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986864231) (lf 1130538757541249062) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552868493) (lf 711647910458277904) (lf 15972810832) (lf 112711552868493)) (node (lf 16308936883) (lf 7527046288075924013086) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 138552827412566) (lf 14430150867) (lf 14430150867)) (node (lf 15973843176) (lf 1107994370387132486) (lf 15973843176) (lf 15973843176))) (node (node (lf 14295670933) (lf 954857684640227372) (lf 1108019656671526960) (lf 14295670933)) (node (lf 12416639157) (lf 95669054717996) (lf 12416639157) (lf 12416639157)) (node (lf 53332287332425) (lf 1130537656284774412) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056427) (lf 129751499767816) (lf 2056427) (lf 2056427))) (node (node (lf 319523) (lf 954868685058244672) (lf 1108013059601662032) (lf 319523)) (node (lf 12819292319) (lf 105564793733166) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 16845684774) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 7305649320498383061004) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548875) (lf 3391789) (lf 1044912086343876620) (lf 548875)) (node (lf 15369281669) (lf 1135017068199903304) (lf 15369281669) (lf 15369281669)) (node (lf 614467) (lf 9298113871936450363438) (lf 614467) (lf 614467)) (node (lf 843843) (lf 16510050422) (lf 843843) (lf 843843))) (node (node (lf 9740205138888510980100) (lf 3162467) (lf 11140726822) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 95667175669776) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 9298059838636526469184) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908965) (lf 882806692436803640) (lf 1908965) (lf 1908965))) (node (node (lf 96217938911367) (lf 1008895936393117712) (lf 891802890870849572) (lf 96217938911367)) (node (lf 101716973625493) (lf 7822230222052832739358) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 1130504670667014152) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576181) (lf 1130534362850115672) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171532435) (lf 819754099167117364) (lf 9076843020541638803512) (lf 118208171532435)) (node (lf 1564851) (lf 9297978762848117375020) (lf 1564851) (lf 1564851)) (node (lf 1558297154291384394) (lf 1130531059349127182) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 17249050817) (lf 8707745983091911983112) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597587) (lf 3424567) (lf 130851414065166) (lf 1597587)) (node (lf 100617059360903) (lf 14227767331) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747289221) (lf 7527172400960118521908) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 1062939682415673380) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490069641) (lf 3309935) (lf 107764488110136) (lf 13490069641)) (node (lf 61026049777679) (lf 100065222246416) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162635) (lf 112163608428616) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726093) (lf 107762542051396) (lf 15906726093) (lf 15906726093))) (node (node (lf 44533509398541) (lf 918821190502998046) (lf 9076897053841562697766) (lf 44533509398541)) (node (lf 31339772698647) (lf 7896071241543333707806) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 1130537656016338952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974903) (lf 1108016360619688046) (lf 974903) (lf 974903))) (node (node (lf 101165137297544) (lf 1135014320561684532) (lf 8560262135479863541828) (lf 101165137297544)) (node (lf 4094074925) (lf 8265060173910305767468) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 1130512368053829652) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 140746615816200) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 101165002326036) (lf 13221568645)) (node (lf 127555698213028) (lf 1135023665269669972) (lf 127555698213028) (lf 127555698213028)) (node (lf 963880284776317062) (lf 9298122882434240004148) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 91269867634726) (lf 16443613413) (lf 16443613413))) (node (node (lf 3020038157) (lf 3506557) (lf 135253084520516) (lf 3020038157)) (node (lf 35737416605713) (lf 8265060158517142978576) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854107422429315212) (lf 117661435084876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 108862053679174) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 878301994438541356) (lf 127550328799280) (lf 1220629)) (node (lf 9076653869361651925142) (lf 123155906297886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 1130511268005314572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986815033) (lf 81372987424776) (lf 7986815033) (lf 7986815033))) (node (node (lf 1288081172555022350) (lf 1135007172595253302) (lf 9076770970644182138950) (lf 1288081172555022350)) (node (lf 4362592287) (lf 7896017207143898185774) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 85222218137622) (lf 16980353229) (lf 16980353229)) (node (lf 3162391) (lf 91268860657676) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617434119) (lf 3539285) (lf 1107967979624726550) (lf 2617434119)) (node (lf 26941055131685) (lf 9297870661063897497616) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 9298077847537477845046) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 138001863180336) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046280383705464964) (lf 783715955024183312) (lf 127557845188696) (lf 7527046280383705464964)) (node (lf 8929043885775664726162) (lf 8264916051025648255006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 9298167936022699835476) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 138003205521488) (lf 1990771) (lf 1990771))) (node (node (lf 30238650327059) (lf 1135001675037114412) (lf 882806687403638840) (lf 30238650327059)) (node (lf 12953526453) (lf 9297942734051098345516) (lf 12953526453) (lf 12953526453)) (node (lf 123709622509781) (lf 1130485979371716622) (lf 123709622509781) (lf 123709622509781)) (node (lf 1711436585662906428) (lf 8707601867903835865096) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1368227) (lf 1008911880586788928) (lf 9003056061838852423768) (lf 1368227)) (node (lf 11806208975238779568176) (lf 9298023799943902789678) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348696) (lf 16845832248) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522847) (lf 747674507178983436) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3506479) (lf 1153040261258608652) (lf 1138821)) (node (lf 8412526040113556504708) (lf 13691543628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 7084369478396991160372) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 747687708499165220) (lf 1990885) (lf 1990885))) (node (node (lf 9731907719) (lf 3342691) (lf 17181229094) (lf 9731907719)) (node (lf 1062944631225090188) (lf 9297942718657935556624) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 972888033719779464) (lf 8265060184905422045248) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742763) (lf 138001057972280) (lf 7315742763) (lf 7315742763))) (node (node (lf 783713206245908618) (lf 774708756708950046) (lf 8707836070477622345764) (lf 783713206245908618)) (node (lf 134702322458773) (lf 7084369466302363254814) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 1130512367248523272) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664330421) (lf 1062977065811017832) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782210711) (lf 918841538447507508) (lf 7969885260326791331908) (lf 118209782210711)) (node (lf 1466539) (lf 7822284272944942678060) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 1130534357884059662) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 891787498379329544) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1153012773601722382) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 14362001475) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 9298059832039456702516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1098968479434702884) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3375481) (lf 127555697705016) (lf 1006739467)) (node (lf 131404458746023) (lf 7379562399781945344016) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 9298077857433082495048) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 1044942876092203076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 79724123619464) (lf 954852741804097566) (lf 891820483057057840) (lf 79724123619464)) (node (lf 65424633258023) (lf 109961766567966) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415315) (lf 698136016963354636) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805995245751) (lf 140753864188020) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118759605059720) (lf 900827140072210486) (lf 1153040265016705092) (lf 118759605059720)) (node (lf 8389107757) (lf 123156845821996) (lf 8389107757) (lf 8389107757)) (node (lf 794717) (lf 1130534358286712852) (lf 794717) (lf 794717)) (node (lf 3293449) (lf 9002983960264349253640) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 17181081620) (lf 11074183301)) (node (lf 127555698196616) (lf 1135024762163740739) (lf 127555698196616) (lf 127555698196616)) (node (lf 1646665) (lf 105565330604086) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1044926383417786406) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167489029) (lf 3408255) (lf 127556637229126) (lf 5167489029)) (node (lf 1369129474381414416) (lf 123154966773776) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 53331750395921) (lf 8265096220299510841420) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943791) (lf 1044943975603830854) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704425477) (lf 900827139401121836) (lf 17180524592) (lf 5704425477)) (node (lf 1515577) (lf 9298113863140357341214) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 137998105182220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852466233) (lf 91268592222216) (lf 7852466233) (lf 7852466233))) (node (node (lf 122606218043535) (lf 900825489529700416) (lf 1044953867785797712) (lf 122606218043535)) (node (lf 516151) (lf 7379517380278345973806) (lf 516151) (lf 516151)) (node (lf 794719) (lf 1130531059885998102) (lf 794719) (lf 794719)) (node (lf 3293463) (lf 108861046964236) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 101166076067876) (lf 10134560903)) (node (lf 59926403964941) (lf 7084324422609508073488) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 138550679928886) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 16844980272) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 864780748316999696) (lf 134155988795496) (lf 1171471)) (node (lf 64324987412517) (lf 7379481342685233922078) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 698136016694919176) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 138004547862608) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256777044238822162438) (lf 864786796906020910) (lf 891813886658396216) (lf 10256777044238822162438)) (node (lf 516157) (lf 7527082324569524437036) (lf 516157) (lf 516157)) (node (lf 15101272279) (lf 1130493675953225742) (lf 15101272279) (lf 15101272279)) (node (lf 141304224719037) (lf 882780298319101960) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 29140078338053) (lf 918844280247222307) (lf 1153056759033544792) (lf 29140078338053)) (node (lf 1441187619047669808) (lf 7896107279136445759534) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345490649) (lf 16845946950) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260709) (lf 1098955282677366796) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 91268994875406) (lf 1138823)) (node (lf 10847144912193109418018) (lf 954875284275494988) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115943860034904130) (lf 8264961099116549947444) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 1130504672546062372) (lf 1990887) (lf 1990887))) (node (node (lf 13490004103) (lf 3342697) (lf 655408) (lf 13490004103)) (node (lf 1433647) (lf 7527082309176361648144) (lf 1433647) (lf 1433647)) (node (lf 1044953874296242312) (lf 123158187999296) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943819) (lf 1130534360702631992) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 810737553727979550) (lf 7969822193439333613606) (lf 9346855575561)) (node (lf 9002839869819446395028) (lf 7822239229252087496734) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1130522262853320712) (lf 1761367) (lf 1761367)) (node (lf 1135041812513849524) (lf 1099005862830047336) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14563860629) (lf 954862082686615587) (lf 1153030369411907652) (lf 14563860629)) (node (lf 2056363) (lf 7527172396562072010796) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 1130493676355878932) (lf 2056415) (lf 2056415)) (node (lf 3227907) (lf 9076689871766028861448) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 1098956382188994574) (lf 2483134469)) (node (lf 12416508041) (lf 15033172035) (lf 12416508041) (lf 12416508041)) (node (lf 47833655336967) (lf 116560312827956) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315693605) (lf 140748495478820) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 3539321) (lf 17181376568) (lf 13624254603)) (node (lf 1071961176664260774) (lf 8265006115321614434320) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 138551887888456) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 1071964473856475204) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731948680) (lf 1134996726899245086) (lf 1098986069003108400) (lf 9731948680)) (node (lf 93696104730989123407855654) (lf 9298059819944828796958) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 16845471756) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805928128694) (lf 76974940848136) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1269899) (lf 13087719478) (lf 1044943972181082182) (lf 1269899)) (node (lf 16980123837) (lf 9298113870836938735660) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 738675561106538518) (lf 8389369933) (lf 8389369933)) (node (lf 3162383) (lf 9076842994153359736840) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3391821) (lf 10066984982) (lf 1105927)) (node (lf 11745468587) (lf 6420178585559972954128) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 109963377180726) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 1071947981182058534) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787531) (lf 107214061027363) (lf 17181491270) (lf 112709673787531)) (node (lf 7717953587) (lf 6641602572536254922782) (lf 7717953587) (lf 7717953587)) (node (lf 1513262256791060496) (lf 117661971955796) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 17248936173) (lf 1071965573368102982) (lf 17248936173) (lf 17248936173))) (node (node (lf 14295408787) (lf 11544059948) (lf 1099005860212703280) (lf 14295408787)) (node (lf 4362543157) (lf 6641611587432091074604) (lf 4362543157) (lf 4362543157)) (node (lf 5973401685) (lf 1062934733606715404) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338057388088) (lf 108860778528776) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 999903581552459918) (lf 12885426211) (lf 1108004263508508752) (lf 999903581552459918)) (node (lf 12953575607) (lf 8264961095818015064110) (lf 12953575607) (lf 12953575607)) (node (lf 778271) (lf 1130538756467507222) (lf 778271) (lf 778271)) (node (lf 3473693) (lf 129751768203276) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 118758262374436) (lf 11208351879)) (node (lf 59926403915789) (lf 7822194185559232315408) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745161) (lf 8265105215404137693238) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 129752774836272) (lf 16040911015) (lf 16040911015))) (node (node (lf 81604190059559036492267526) (lf 918813493921341456) (lf 135255768875116) (lf 81604190059559036492267526)) (node (lf 64325255864341) (lf 7895990176750040891422) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 10402988040) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 138005084799056) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642899) (lf 11678277678) (lf 1044936275599687736) (lf 14429642899)) (node (lf 516139) (lf 8264952087519248678956) (lf 516139) (lf 516139)) (node (lf 14564368585) (lf 1130504671069667342) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513899808129212) (lf 140746615554056) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773348923200854310916) (lf 13423108168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151800) (lf 7896125293534955274286) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942040) (lf 16846094424) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211559) (lf 828739302619283468) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155655) (lf 3244331) (lf 9002893890470824935436) (lf 155655)) (node (lf 15369347237) (lf 954873085252239432) (lf 15369347237) (lf 15369347237)) (node (lf 1597507) (lf 138550143057966) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 15973179502) (lf 876645) (lf 876645))) (node (node (lf 1122313) (lf 3490145) (lf 11140464678) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 7084333429808762830864) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906183) (lf 7822320312737077985344) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621353597059760200) (lf 138005084799024) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96216999387271) (lf 13087408144) (lf 17181884534) (lf 96216999387271)) (node (lf 93091568025198314593222676) (lf 7379508364282998194206) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771141) (lf 85221278351368) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852433461) (lf 1130531064315183192) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429642887) (lf 1008901984982138926) (lf 9002983986652628320312) (lf 14429642887)) (node (lf 1548459) (lf 7822239236948668891180) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 137998239399950) (lf 778323) (lf 778323)) (node (lf 210014103650366) (lf 882780299124572168) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1335435) (lf 3522869) (lf 118756785979406) (lf 1335435)) (node (lf 15503581351) (lf 1135019267223158860) (lf 15503581351) (lf 15503581351)) (node (lf 117111747322053) (lf 7896071253637961613364) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 1130522264732368932) (lf 1925283) (lf 1925283))) (node (node (lf 13490004101) (lf 3162479) (lf 16375513136) (lf 13490004101)) (node (lf 61026184060943) (lf 7084369458605781860368) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772246155) (lf 8265105220901695832128) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 140754334187576) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44533509398543) (lf 864777994370547742) (lf 972868784883367974) (lf 44533509398543)) (node (lf 31339772796951) (lf 7527136360068471586846) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426781003799) (lf 1071941932593037320) (lf 65426781003799) (lf 65426781003799)) (node (lf 974963) (lf 1130537662727225452) (lf 974963) (lf 974963))) (node (node (lf 14563844233) (lf 1008905283517022260) (lf 1098986069003206724) (lf 14563844233)) (node (lf 4362575917) (lf 9298059827641410191404) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 882790749048438804) (lf 2056395) (lf 2056395)) (node (lf 3416479) (lf 1071931485487497224) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 1107963581578215438) (lf 9463472261)) (node (lf 15637717129) (lf 963886874261880899) (lf 15637717129) (lf 15637717129)) (node (lf 118210990497927) (lf 8265096207105371308084) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 1130511269750145062) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140957195) (lf 3416479) (lf 129755526299716) (lf 1140957195)) (node (lf 35737416622125) (lf 8265042144118633463824) (lf 35737416622125) (lf 35737416622125)) (node (lf 990904631520952460) (lf 9298122893429356281928) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 130307497500845) (lf 1130538759554515012) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 810742495423397932) (lf 1062958370958917680) (lf 10134659219)) (node (lf 135801968320663) (lf 9298077834343338311710) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 828747552983023628) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913369) (lf 7305550239107557474312) (lf 7986913369) (lf 7986913369))) (node (node (lf 1279072875734794252) (lf 1008906378532012067) (lf 140750776565830) (lf 1279072875734794252)) (node (lf 1564735) (lf 7527082325669036064814) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 1130511268676403222) (lf 16980386013) (lf 16980386013)) (node (lf 3490067) (lf 7231790286609372577804) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1543626759) (lf 3375445) (lf 891795194960723990) (lf 1543626759)) (node (lf 15771984011) (lf 7526983229984559317008) (lf 15771984011) (lf 15771984011)) (node (lf 48933166964745) (lf 7822338321638029361206) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 140748629696550) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835717) (lf 878288798419763216) (lf 16375513168) (lf 112711552835717)) (node (lf 12282388627) (lf 94568603549726) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 138553498501216) (lf 16309199059) (lf 16309199059)) (node (lf 17181819116) (lf 1130538759688732742) (lf 17181819116) (lf 17181819116))) (node (node (lf 117110136283269) (lf 1008900880973791267) (lf 140753863868464) (lf 117110136283269)) (node (lf 12953526455) (lf 7822203208151649861676) (lf 12953526455) (lf 12953526455)) (node (lf 6510288981) (lf 1107970729880502284) (lf 6510288981) (lf 6510288981)) (node (lf 2072701) (lf 134149546344456) (lf 2072701) (lf 2072701))) (node (node (lf 352291) (lf 954868679756505152) (lf 1071986461069115472) (lf 352291)) (node (lf 12819226783) (lf 7822284274044454305838) (lf 12819226783) (lf 12819226783)) (node (lf 53332555800657) (lf 1269808) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440927) (lf 738667310071709708) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548883) (lf 3457325) (lf 1062926485121794060) (lf 548883)) (node (lf 99517413499013) (lf 1135017065582231619) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 8265105211006091182126) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 16846340214) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1188989884648439812) (lf 3195235) (lf 129753513033766) (lf 1188989884648439812)) (node (lf 130304812884109) (lf 7822203192758487072784) (lf 130304812884109) (lf 130304812884109)) (node (lf 119310502109321) (lf 112163071557696) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241481) (lf 1130511270958104632) (lf 15638241481) (lf 15638241481))) (node (node (lf 6420178585566483398790) (lf 1008913528579162128) (lf 972867685371478052) (lf 6420178585566483398790)) (node (lf 134702591025317) (lf 7896017198347805163550) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 882790748243132424) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706483601589) (lf 1130537661385048152) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782145171) (lf 864790095440904244) (lf 9076897063737167347768) (lf 118209782145171)) (node (lf 1564843) (lf 7379562415175108132908) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 1062934733740933134) (lf 1827037) (lf 1827037)) (node (lf 141304224555201) (lf 9002893888271801679880) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 135249460641806) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 14227767363) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840311429) (lf 109963242962996) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 1130533259848810532) (lf 1876069) (lf 1876069))) (node (node (lf 13490069641) (lf 3342703) (lf 108863999754296) (lf 13490069641)) (node (lf 91276186993368266130636814) (lf 7822239221555506102288) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162629) (lf 7822338331533634011208) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726061) (lf 138001863278660) (lf 15906726061) (lf 15906726061))) (node (node (lf 44533509398537) (lf 918841536971112478) (lf 1153055656166457382) (lf 44533509398537)) (node (lf 65424767508519) (lf 8265006123018195828766) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215052822) (lf 1107970729612066824) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 1130538762373087342) (lf 7986667575) (lf 7986667575))) (node (node (lf 118757323341960) (lf 864791194952532022) (lf 8707836088069808390212) (lf 118757323341960)) (node (lf 499765) (lf 9298077842039919706156) (lf 499765) (lf 499765)) (node (lf 6510321749) (lf 85222083919892) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 8560262102494514708488) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 9932767252) (lf 10000375941)) (node (lf 127554490237064) (lf 1135023662652096579) (lf 127554490237064) (lf 127554490237064)) (node (lf 1035937878814244998) (lf 9298167918430513791028) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 137999850012710) (lf 15906676933) (lf 15906676933))) (node (node (lf 5167521805) (lf 3539325) (lf 17181474884) (lf 5167521805)) (node (lf 1369129474381430828) (lf 9298077826646756917264) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1062970472097415308) (lf 123158993305676) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449960495) (lf 138001997496390) (lf 7449960495) (lf 7449960495))) (node (node (lf 3556941843) (lf 864785697394393132) (lf 129749620490288) (lf 3556941843)) (node (lf 9076626847213796245654) (lf 138549069316126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 891797947766325260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986683961) (lf 82472499068936) (lf 7986683961) (lf 7986683961))) (node (node (lf 1288081174635470870) (lf 1135007169977540662) (lf 1153040265150922822) (lf 1288081174635470870)) (node (lf 532543) (lf 8264952088618760306734) (lf 532543) (lf 532543)) (node (lf 1135030266232471756) (lf 137998776270870) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3211543) (lf 9395634188) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 8560262110191096102934) (lf 4764917767)) (node (lf 26941055131661) (lf 6420241635954756255760) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 116560447045686) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 108862053597232) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891648401546) (lf 810737552788455440) (lf 134154915053656) (lf 918828891648401546)) (node (lf 1482805) (lf 9297933719155262193694) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 9298167937122211463254) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 127553751547984) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650327047) (lf 1135014320024813612) (lf 7969876246530466807864) (lf 30238650327047)) (node (lf 12953526453) (lf 6715425585324827770924) (lf 12953526453) (lf 12953526453)) (node (lf 119311441764553) (lf 10403037198) (lf 119311441764553) (lf 119311441764553)) (node (lf 1711436585126035516) (lf 747672310303211528) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1400995) (lf 1135012667535654947) (lf 9076843038133824847960) (lf 1400995)) (node (lf 11806208975238779568176) (lf 7527172397661583638574) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348688) (lf 13154607172) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178789) (lf 891789696731316236) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1153049057351761932) (lf 1204357)) (node (lf 1368103) (lf 13690830915) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 100067638165556) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1130494776941264932) (lf 1876163) (lf 1876163))) (node (node (lf 9731907719) (lf 3178857) (lf 12348489776) (lf 9731907719)) (node (lf 1062952877763674252) (lf 6715425569931664982032) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044945627757707400) (lf 9298077853035035983936) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960523) (lf 1130522266074546232) (lf 7449960523) (lf 7449960523))) (node (node (lf 783713206245908614) (lf 774706001822973982) (lf 1153055656032239652) (lf 783713206245908614)) (node (lf 6936804533563976614036) (lf 7379517371482252951582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 85221278613512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134705544077493) (lf 1130533264412213352) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7896026205551422750854) (lf 12080930868) (lf 8560181070686570725444) (lf 7896026205551422750854)) (node (lf 1466523) (lf 7896071249239915102252) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 1098963530759962638) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 7969885227341442498568) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 891790796242944014) (lf 2483101701)) (node (lf 12416508069) (lf 14362894422) (lf 12416508069) (lf 12416508069)) (node (lf 8412670170696942895236) (lf 112162266251316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 1130537657895387172) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033287691) (lf 3408249) (lf 129754720993336) (lf 5033287691)) (node (lf 131403384938639) (lf 7527136352371890192400) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 116561655005256) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484325) (lf 1130531062973005892) (lf 16980484325) (lf 16980484325))) (node (node (lf 79724123619464) (lf 954849988058832926) (lf 107757508788272) (lf 79724123619464)) (node (lf 65424633258007) (lf 7822320294045380313118) (lf 65424633258007) (lf 65424633258007)) (node (lf 122610110881991) (lf 698139315498287116) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805189939383) (lf 140754334679156) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118759605043336) (lf 918841538581725238) (lf 8707908145663846449220) (lf 118759605043336)) (node (lf 1024061) (lf 138550008840236) (lf 1024061) (lf 1024061)) (node (lf 6241820749) (lf 1130537656821645332) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 1153040260990173192) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 972858889278717972) (lf 13221666949)) (node (lf 1400875) (lf 1135024766928781398) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 7896071254737473241142) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 1130531060959739942) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167751181) (lf 3441023) (lf 129755660517446) (lf 5167751181)) (node (lf 1466419) (lf 138548129792016) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 8265105227498765598796) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 1130531063107223622) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704687637) (lf 918828892922937388) (lf 1044953867785797680) (lf 5704687637)) (node (lf 35737953558581) (lf 8265105202209998159902) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 972862741059141644) (lf 1777753) (lf 1777753)) (node (lf 7047159865) (lf 9127198728) (lf 7047159865) (lf 7047159865))) (node (node (lf 855771350710796430) (lf 900825483422752832) (lf 1062968266563715152) (lf 855771350710796430)) (node (lf 4228243487) (lf 100067235512366) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 1130533258909286422) (lf 6510338079) (lf 6510338079)) (node (lf 3375389) (lf 9395896332) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 107763145932836) (lf 11208302727)) (node (lf 26941055082509) (lf 7379472327789397770256) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333810761) (lf 7896161326730020814902) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 138003205521456) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 864770297789153296) (lf 135255500439656) (lf 25840603766799)) (node (lf 64324987412501) (lf 7527055295275178770462) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610133) (lf 698139315229851656) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 130852286480464) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777044239291965446) (lf 900815593925050414) (lf 7969885253729721565240) (lf 10256777044239291965446)) (node (lf 499763) (lf 98967589650476) (lf 499763) (lf 499763)) (node (lf 14564384969) (lf 747682759824424974) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131228) (lf 891787497708060680) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 55528894341157) (lf 918844286085726280) (lf 9076897090125446414440) (lf 55528894341157)) (node (lf 1441187618913452080) (lf 9298059828740921819182) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 141302345474265) (lf 1269840) (lf 141302345474265) (lf 141302345474265)) (node (lf 3309861) (lf 1107962482066325516) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3195187) (lf 9529851918) (lf 1204359)) (node (lf 10847144907794593103878) (lf 963882476215304259) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926090784102505085681668) (lf 9297978767246163886132) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 882795697320525860) (lf 1892547) (lf 1892547))) (node (node (lf 9731907717) (lf 3195245) (lf 14496235568) (lf 9731907717)) (node (lf 26941189349415) (lf 98965710602256) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 138551351017536) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1098979474550980664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854093) (lf 810734798842003486) (lf 9076626837863919976486) (lf 26939175854093)) (node (lf 9002857884217955877012) (lf 7896026205547059920926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 1044920334828765192) (lf 48934106587207) (lf 48934106587207)) (node (lf 1103514964915290292) (lf 1130537662458789992) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12416376969) (lf 954862087988478004) (lf 972885277557784644) (lf 12416376969)) (node (lf 2056347) (lf 109962706092076) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 747682760227078164) (lf 1826971) (lf 1826971)) (node (lf 3260675) (lf 1153030365385375752) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 1107963581577953294) (lf 4630618117)) (node (lf 15637880999) (lf 15033983072) (lf 15637880999) (lf 15637880999)) (node (lf 12027664485213765386246) (lf 117659824472116) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564549) (lf 91269867372582) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3187075) (lf 108864805060676) (lf 11476787339)) (node (lf 1071952929991475342) (lf 9298023783451228373008) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629957) (lf 7896161336625625464904) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484269) (lf 1130534361507938372) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731932296) (lf 1134993975838007326) (lf 1107993268392067120) (lf 9731932296)) (node (lf 93696104730989123407855638) (lf 112160789856286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 738675560435449868) (lf 135804250415255) (lf 135804250415255)) (node (lf 1112522164304265398) (lf 8707493781512778776584) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 156134677839884) (lf 954863187500105782) (lf 1062958370958999622) (lf 156134677839884)) (node (lf 12685058221) (lf 8265105209906579554348) (lf 12685058221) (lf 12685058221)) (node (lf 761933) (lf 85222217875478) (lf 761933) (lf 761933)) (node (lf 3244303) (lf 8781713103371979554824) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3440973) (lf 135249997512726) (lf 1006706695)) (node (lf 11611234443) (lf 6641539514444890226704) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852103) (lf 7896107283534492270646) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986815079) (lf 1098969578946330662) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835723) (lf 98966985793588) (lf 14496235600) (lf 112711552835723)) (node (lf 92487031301390908245950482) (lf 6715389548831227346974) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396644407632368042000) (lf 123159530176596) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17248936169) (lf 1130534361642156102) (lf 17248936169) (lf 17248936169))) (node (node (lf 117110136283283) (lf 13087637548) (lf 1108013059601662000) (lf 117110136283283)) (node (lf 1405158271937331252) (lf 6715398563727063498796) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332287348809) (lf 1130533258238197772) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693417238545760312) (lf 9127460872) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 8191210140077751713934) (lf 12886237248) (lf 140751984590928) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 9297978763947629002798) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 11007123492) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 134149814779916) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 129753378816036) (lf 13355835527)) (node (lf 90671650296583557193433100) (lf 8264916043329066860560) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 99135164195684672269221896) (lf 9298122883533751631926) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781959) (lf 138004547862576) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961448974183116652550) (lf 918823943845543952) (lf 17181802604) (lf 9961448974183116652550)) (node (lf 64324987297813) (lf 8264925058224903012382) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 738675560167014408) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 135250333057104) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 13087653934) (lf 1062950674377605176) (lf 10671546503)) (node (lf 417835) (lf 9297969755648862617644) (lf 417835) (lf 417835)) (node (lf 15101272265) (lf 882790748645785614) (lf 15101272265) (lf 15101272265)) (node (lf 9335178535360133824700) (lf 7305739390291907379208) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10773348927598900822020) (lf 13422362691) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027620231151800) (lf 8265060175009817395246) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668572) (lf 15570526312) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227943) (lf 8707691942095406694412) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p38302 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14a422153759136023c3dac8810f690d4633f807908a10d3e1a7838d06a14dce023813301d94b9e0f192e6a6e31c64172871ca6cf07949b3536f8ffe1efe45987bea6db14f4228536b83ca087c9b4d313011d4d9e331806d0441112e209844aa6cb07940a0832d044222ae0ba88010fa722ac3e9432180fe113a18ec321070a0c729b1c5d507b64d863c2935fa422073a9aec5c326b7177c2fd53598306178c2a753578a76112a9aad35518560ed45b8535587560e941d38b7ea0ab441484282ff20a94d4e1e685d725b51c8e2e185790bf51c7639186150e394d462e3878b0bfd4d3e465880f9162203a9a6c7050e0e32929a5c65704294d2628285aaa68f02e407453458de61c6a9a1c6f30ca61c6a9a0c6d90dc908d61f283e704694cfe1f18348913b20e444e41fd83c600f413e81fca67b02e4089533b8172043a076c0b901d91d063b087928e7b1cf430e8740a67307b499bc68104694cd61c782928c0710442e185c508711806301858f0c014cce46d88378702211441b5331867e235c416c8bb10594cbe149829b04be03aa996c73b0e720d1c2a6532b8bc217ea994c0b901d54c9e0de80eaa64b02e4088532383de097c017532180ca4c0a98fc32f04414c761ef83faa637008431651f18cde11062058440a31347c43a98751231147c68c7875723e14c66205807108854c5e17083a0a30b1d243a39184a62b07b433e862ca62748943d74f41825a04bc7a05311a6222a943818aa0a6231c143838ad8a61f02343f8c7f1261b23043d8481b9166206a985c687043e4c269128896a60f22fc40b5305a5e2218a981c40b08820234980c851117e1eba468c8d111a6219a97fc01f004a044297ec7451e014bee23d84611a294be612e82baa5ef3a8417c8db6a5eb13ec464886b917621aa979c411091e013421b46f98c5a1d8c37c85aa918b0f2c1f747a7918a1e9c44285ec917323243ad87a98f5222e23b4c5b30ed1108620484209f8f00f40228fc6a5e322fc42852ef8b2e16a426352ed83c607f237ac7630de94bae204863508da1082974c7bb0fe51bd637a85aaa5cf0be431b804103fd02fe12e80bf021d4b96972812d023e4092972cfc3024e3f5a971c7150ef503ce0c185e303bd03be077801501e548ae1f2922aa5b74b6c2f652e18b92109c26352c187964b02388c7110e1618b296fc3b50d4e1dba96ec5ef25b70fcc96cc887111221020edc1b903b514b629692870fcd4b5e2f684f703851df62e6877c880b1d843bd877d0de619343164403880a0e0c20152d580ae10ca969c025003e178c088479b8f621e66008879b0f31114e0418452a5a317bc967c787259b483c44144538826152433f8452a597192421852c98c6e07f2963c1290256427239fc6f3068a1cfa962c2e90741447e2e484caa23b44743a5911ea2571d5c3a6912aa5870b841a552c187560fca417c8ab105d4afe20881eb00b200ba95ec4e50b554aee24187f89b2b193c25f84388f9323043e448a7917e229a6c9cd951b2616aa95cd2b511314ade32b805908692136440884ca56b23043f852898de61cfa3fcc67525651e963d287f8818706f406147e3a5121f8a226c41308994ace209844ea557104c95552b1a4f635e2957c205005d1eb63f685ef0f5a222a953d2a70fc54ab636682c0a5571a0c22752a983da08d2953c8d311054a960ae8163005d4a8e12e82c0a5431724289529f8826114a94ec4130d06114a94dc1ed0d0608d23ddc8b30f754a661de84008f9722ac3e548a19166228294bc6f30e314a5635e86c117854a4e2e284c6904f1eb441352918ec21df2947c8c1109121be469886ea51b1f64442480d918e2032945d21b11094a2646988c290eb222443a52878f5221ca942c84d11021fda941c3bb24ad4a0641288bb0fb549fe0c181b4a4fb21244608898a4f706e40de811097c30f3c1ec8be0a4f31c141d8876ca4ef23444698820a4eb097415e52738c221cea938d2710ea21d4c8595271a16a1d54876526fa17243bc3ab90f4a4db0fdc466526b838a1dbc06286a124ad49a633c873aa4cf0f6c58b52658f0a498e90788c2a4c3235492fd21b249949761dd83faa49b0ebc926525b86e60fea162c395058949660f781f10741495692a83f0a4af097414b5255a40a1e1a929c76107861b243bf52518e8e1d14876524f80f60442926c5c10e0a1db2925d23307e1492641e87d9918e1f623e2d23307dd1eae3d587c4a48f080c1df8290a48b20f4411c8c71045490e20a84170b5549062ae84e309fd48fe271852ca47b039c1078298a477070c3b6814d0dfe145291cc2e1246f09741df83a0a46b17040e15233a43620f2918c36b036948be2e0876ca45b05940db522b837206040ed52298ca610da913c7ef244b22fc3fd411781ee407a08ac115003a045a446c8db07de210e3d688428f2f1e5c446860ea4470dac04c8185036948862ee87869027234c409521f828e00ba0eec1b903b948762728514a437231c462521983a2485e41d921591a61f8a909c1d1242323643f5c8890fd5483e46988d0a41b031414b520b86da0ee41fd5209877e0a4a903c3f3240b2344469883a8fbf0f2c1d482c707e6033442081c507ef1eac3ef43f587ee0dd41fa52038b6a0ea40e152018bae0f340e751ff816206da2f9c4a3098917c62f985830be147f634f839b0b55) (ReplayFast.packedGroup 6 0x50de28484368c5f136c34384ab0c5d50d61c18352a85750ac07f5433809a50c632484348c5f18bc21a530b865a4c2aa17c673274950b654f835d157141e6173814aa0ef41e422b9076a8571efc3ce54298a26168426354278b3617ea425c85b109550963f6858ca847050401d9421816a1e62a0fc50f2451507603c844ca83701e44635419894a030aa0bce211c4616aaa0ac7d30021504e1ca8352a7c712c42105399a4fa4daa984d30926d54dfe9b58635008622649478422a6fb1984220537780d24f8a9b7c663043d4dae31a8686a65b19ec228530ba3e24e449d152e385e21f1a96bc4b125d549c60359270900b20148f852c98c9e10d2938d1f10cde0a8c402526f8f22100a8fec5e103b9461607f936f043d201642b8805043d44ae3e58010a23b1a4c45748d38d061142463c67508a123062da92d6917f1a0499648bb80c64daa459c663261522c631886869157199c9cc489380e222aa448d12b223922263b291fc910f49c4937488180be4f8a43fc06327391826036860890fb10449bf487b88164dda43cc745230921de0f192c890cb1d8497141fb83c607ea100c1e3040107e60f181f883ff078c0ff441d8812107220fc409083d109620484248437079410d44438816110a10fc1e5043d08760f2821c887f102c21f484588e24df23f6c8450fd91f8642287e09013222440441459112051241cc889110d1e7e41c879e8f4720e43d147b790721eda250c88109411e8644087a090ab220442a47d591021f52430c8b110c11f0e45887c2904b22ec4124807918e201a3e3c8c70f8d2176463885c903f234c40f482991a620a212dc8b304b5216e459886485bf230416f47b991821ee23cac8bf0f29183e449860e906b2244307458d90fe1632419c87b0b19207e43b858c901321f42c6480790f21632250c85b09410e0641a83808f8f20cc1c042df903e0b7a12dc80704b51e7e404825a828b1f1c0a240118f3e00423cec79d00211e563ca80108f431e8400847a38f460042a08c67b08954f2603593c8a6bb15b49ae53a380e24e8a1a8c41306a10c862098320846b07b411a534b83d64d2a0fec63d03f947c603891f09f8f01047e340f3837203ca3bec7610ef94b5620892d4a81f0f7c92e4d9588223652965c4112595052e0dd814a8dfb1d8c37e426983de09a2254c415095108560f58214886710442194439882210e234fc7650d3d1dee3b0877a8ef31d843bc47778ec21dda228c41308a10bb60f882ec83b306e40ec41df8372077a0ebc1b903ad1dfe3b0877ea45f0edc9174435882210d2218c41108614f4e33f93d2a537021494d52b788224ada929c5cd24a540ce0358071206550361ca838f06950a6e0bc802e852b0a541c3829aa81705340d85409890a4acaa03c079253d501633f92b2a6fb010c9be54038cf64acaa00c489082614ec1a853b58c9e4ed291cc3e32471201641c8804a7ff129426553fd8c56188439c53fb8cf24e2c934530b83ca0a9498553f9a6121a1a9fbc02502254b462ea92d0a7eb4e2434353578cfe4d5a434c8c710d14ebe32993af0ee613c49a182ef02b14df6204863526f94fa620593e8a5131a041a19288a53b021494e53498a1a4d229f9c1e5055a087a211c409084508860f28220a77f079433193bea7e30f041d0539983ca4f241569398a7df04740465337810207b41a39336a7db19349d753eb806a023a9f4c52308854e1e0f29386a7cf4aac1a753e58d064f82439c58d10e622ec43d53e38cc64e729f0c07f253d4f7e31a865d0d0d4f76094808ca7b71a0439c489d8f6e227434353d9913a1eda9ebc849011d151698980888a8315142a04895900a183c41c8894a7ab19d422a92b2a6db020c9b653d38826020c2a48450a6cb01b49b253d18b921452005c00b01fd4f3e33a844f882601e4227489f9182227a3dec8bf0f7922a645988a8a79b09ec31d84b527794f2e3fd82d091570ce429488ab27450b4e0f282d2915f1b4c4028839115d4e7e3248509273d20c6469883107014e760f2939ca793199c22053c78de61cea28dc4130cea122c22745178a2e164428d539780e24e5a21bc411086d4f1622093c381fe1efc42953078b42166c2a542d3843e0b4c3fdd3070ff54f061ee8349070a0fea3e6c8bf0f9918263048605277f0cb411053b58822014c9da5397a72e4e44049c1e501254ef634986a8a77705040ba536d8cea104c243936ca773187c310802ea76f0a740895391a72221529dac4c308694ece26084bd0b5515062a085aaa63f06240da488f9182223c307466d83ca018c049c66d263d0246048800101254ec6204803908454e7e208939ea75f1bcc3b98718a75b1f643f2530d84ca0e82424d30d1091154e01c8552a7570794336833904414ea633a93a78826121c22753a58de61ce29cfc057273d4e8e0f2866f04414e8633886d8a73f123421b539d8546087a9cdc29d02314e6642a9391043d4e5e205866b0a42110a9cac51d0e794e4e00980230ca6141c21b485190a222fc3d7808ea7232204401538f8b3613129c6c6790e864e2e31186d8a7134bc444b5387854a087a9c2c6230e31154e204863f09e6108a2a8c5510b32154a955c08525554e0e2b8938189ca153a9bfc6f30ca618b29bec4f508454dee329850725e548a62089228a6f30ce49b34fe7806e00cc7f353778cd6)) (q (ReplayFast.packedGroup 6 0x57be1f2819103ad57b635e84ccabd716d4af0928d0bd957a62da95e12bcf4a342f755e58d12111424955e38b42166c2a7437983a20a1e95385ec85030a1c1bc8280abc30ecc06681c4abbf115c2378f7eabbb088c15f55dba6260882aecc2230495575e055813eabab195410a42c386d608a412542bf85860e3c15f4137818a04daae9c6bd098956062ed9580aba3088c1a755cf8e4a0d2aa9fd40d0579542e3c2950b06ba54faae6d21b2a21572e9028784ab93177cae3c5750bf5571638287071985570e366821707be0af2ae0c197036956fe40982aeab7b16cc93c55bb89da052aadcc3df24b556de1de878f0fd156d61de9290ab670ef43c7840087ff0ee41b783feab634f4c469834aab37566c464522187b64882a9ec14d2a7956be1ef920aab5b0c4438d53338e5a0b649998784ab5722e491752ad81ea4ab240ac7eb102956a61dc87e8a9ef170ca7b55a784460af2ad2c78d0805568e1b78402ab43159c27f559f8d4e16f43b852df8b7a4b7aacec0ab06e206daacdc86b09fd5666116933eab2f1aec357862cab2b027c09f5593879e55462ec9550ab231bfc917558f8e5656361e78784a8a70f74a29558b919e5442ab1c7052ac556264419587a41e56162ea950091a3138c2ae872b09fe23443c255838bb6483cac0c3db2aa149962ed83db0e564994a88552d878654b2a05c16b281555fe04181b4aafb17142fd557981c255e2abdc203062d55e606d802eaaef166c26555758c9e10da3e2c7c50ed955ce413886caae31c940b5834eaadf08a41a4554d8e125532ab6c8c3241e55ae2ee9500aad348cc3b755678b42132aab2c0e5027d558e16c954caac3085c19e554d87625532aafc3d30bb605c439781d3067e1f9e41687e6aabb15d4300552d8b8e54b2aadc653086954560f99514aab313a40a555578fc221b245ec843117954b63c5952caaab1e2c3005553a4361db2aa8c72b0f09553e4619278aa9b0c14412954b91921db2aa4c373013206d2aa3c3b70b821a843b755458406550c3b98292aa87080c18c550587765412aa0c4e50a9954fe383875aaa7b1bfc18d4c5f8e561cb462f553b8bbe15d42fe5539a84e132aa9bc3b70edd54d60b2831aaa67026412a55318e061c14618552f853e0cf2a96c6bf252154ae46688390bd154a6360952781ca0a5aa92c5b924f1548e188871caa431784915551f87b20f6c57a54fb87ce53eaa8ec5610be1546e1ed92130f09546646a921b24f1545e2c384faaa2b031414a55138b721c0c3b655118e0648baa87d2630ed954363ad950b8f52235aa84c80911b1541e43584faaa0b0f7c20055038e661e12a80c3d50e5a1e1217ac2f5050953de2ef94f6a9eb53d425b54ff875a16dc06b94fd82ae071aa7dc10923f953e61b98402a9ef15b42fe54f590c21f72a79c0ab026921d643a88d8a9e319fc22754ef8e4a1e12a76c5150a22015c96454eb82d61c941a654e984460aeaa73c08308991fa61ee836907fd1f0e3e187e8a9cb018c233866f2603023c9808442a9c7190ca45541b8916506aa70c05f02460222a6fd4890fe2024290fc07b243d53760978090a9b719bc10f53f18e3e1c6417093f0a9b3522c094930ea9af1ed404854d580fa5182a69c03702524c3ca5d54d18bc6076a963d2c70121533e33194cd8c6e1a1aa65c07f280518fe27c863ea87314741919438a9930be40fc54a98cae52a2a63c64105fe0224a62c7f103fd530e135813d01dd53060278168a97f014c2195437890250daa5ec547253d52ee31b948aa973195c02c8438a96f20f41f854b58cc211a401b94b38c6e2272a58c039011d52be31186130e3d52b631b865d28ea522a9f7c03300be4fbaa55c53d0902234aa54c059086d227644e808c8a6f14dc29985aa8f971f2c0ff53f58cba4fd2a0fc057283d524e3249492a70f19a49c354a784ee0362a52c0852575528e04187f8a943190c21053e38c864f8aa4fc4a30d3d5276170834ca93719d419047cb8f960562a4cc66900c604941569497811a5256989821ea927120c21a53038cce0194019812b260552461778200a91f1184343548d87ba482a9fad3f5088149f6210927d0d0d4ede039813301724edaa45c03d04ee4bb2a44c04305f207faa43c06d065a0882a42c53d2839520e17083e3069952062c7854ea8ff1844959547d877e495aa3dc0e5099151e60b2921ca8ef05f40a55475a56a226434354738d065022a38c5990bf551be022864328d60be442787a503fd51b6038866f270d51ae27a8422a8d3190c97692850845519e1dd83fb28cb0e3c14b47f580f2146a3e5c7cb0fe9518e1aa81b0a613011431b868711324a3c95a842125da12ac1359372899f198c98444c98992164c26748058cde01c41528804a88f010ca2353b78cde01c491293b7043d214e36086e48c5f1984230844110a64bc442d88970c5d518615b945f8cfa4aa29ccd39925ad51761f2834ca8b713bc37d814aa8b31984a2bc89728ab4bc422053e980de4fa2a29c36907f54f262f6880711094f0e03593c9054e4f0aa28c2e1062d513e132862ca89b143c21c544b90964b5aa24c4af25d5511e27a841ea88b171c3bb53bf80da4efaa21c81f0fad51061ef83fea87f19ec94f543d8b86144a984d30926ed50ee2e284c482bf057c0a552d7807e4b5a31fc63f084550e611093910885) (q (ReplayFast.packedGroup 6 0x4fc53c41fd825207f41068031111218f4a4587f70f6a228c0328088914718f4a4587f70f6a1fcc3dd812904f600c46ae84550112001402f80d90966228a6aec63d29161fdc3da87f30f7604a413d94d927de001406c84b31b1e361476684832995251e4a38ecd08f23b424a3c46308ce3baa451cd8529963b32444c1fd04f608341c4839b052e16a40dd8597037a222495f8209048a13346c78b7507120e4436f83fd17220d7475248898dbe38f23cbc1bd03720adc08c41fd87360e443cb82c1053a08341c48297037a06e444489470062228c0fe8cf1009a012c6a58d5d1a7e18ec16892ed113f4ad440c41fd84f60b4440c889f256a4f340fe8e7d00b2013467f4e7d9a1e012c70f48a38b52165c6b08d2704f601342668ebd096a028453c488987360e443cb82bd05820a74106803111463574444863d25da1fcc40d82d107360e44b1182c091470e6c1c88797057a0b0410681bd0372228c4a3c11b0221228e0de81bb257e0a7401888a3128e39f413d82d1103a1ed40444e7d9a96117473e4947837a06ec95f89470119228e0de81bb257e228c04889478f621ecc947881b05a209ec6a5863b1b1e1082451c06508aa39f44a388a31db939f622a88a31a9d251e13d82d11032227c9e68ea911471a0c1904889806216a42cf85970b4a357469f812911120b4440e87b5258e022422a8065128d1e5e45187971bbd2d762eb8378928f0c84a0b48898cb61a0c33b8e211c520194318846911391e5e3cb88a31c0e35740fe87f310364e740de81b9023235ba3cbce7d07120e6c14b820d1146381c6ae85970b3e16a42d28889006234fc678863d25da1fbc91287971a86018c9c347978d2634fc31e803125da1fcc45086a9256a22643f787cd292e356433b823f1b1e351c69f81e30032006c1c4839700ae192469b83170c5a0be4376894716ba1b443cb54978cba1a1c22a847508d211f46a58d4f1aae015ca5588d3253634dc69c851d064601849dd4e7d9a76165c2d4820d009a13341c4839b052e228c70386931aba39f431e81fd0fe622846c786a8a73b0a9c08f82d09cfb01340de81b91c3e12d45b182a70142043c6b948a39c0e165c2d481bd03764afc266820d07120e6c14b8055009606f40dd92bf0062082473e827b1146343c094939d1c8a0a94334806305a21fec10f539d837a06ec95f823b1d6a197467b88b11e2b4f649634cf788f63ab2451c27b096a18ec9e68b6316ea228c152884d084210940ab8d9f19ee08ec23a8db09cfb1a4c02581bd03764afc6a58cf10c7639f46a1823b1ab21974b104e7d854a19a403188af043d396645486d29c5b4f649b54d5d9c5a58946ae4e2d84ee09ec7164d939b260a9c1518e5c9b2716a42cf85970b4a35dc1528d929a0f06f40dc8118841b0e241cd82970b52165c1068e7d1a8a341c2658e1904fa39642598e729a0f351473e838907360a5c2d481bb0b2e06f40f592bf005e13347358413096a18ec01f8e6f12b203344808f1513f61084057884f1a0e1edcb144f1588b6117473c82471a0d110672282a31afd083610685a90376165c0de844104f209ec69f81eb257e00bc2668d8f14313bce0de81b9023249ec14e811b292d3b66989808c888308341c4839b052e16a42cb8441099a363c72c4eb9879a0fc272cc1bb037a255c4ac802e9b1f363c25984af1a95363e6a984b51d59348e0dd81bd12ba257e4af802e88830e241cd8297037606f4208895d005d08361c4839b052e589c2d481bb0b2e06f46ae8441005e07ac30c8e2d04ee348c75c820d099610d2106cd5d07120e6c14b85a90b2e08342658956841b189c310862b037606f406788e9015e0832691c38907360a5c0f58e2d1aba09dc2d4859708321334b16895688830e241cd82972c4e39646ae81bd037210442098eb91db200fc3378071088238b413b864325da363c3f744419cb2104c76c80710cde104475c803f037a06e42208f15048e348c094845d011a1ebc6c7d225273a087c9cd8d8e888339642098ed900e219bc2088eb908b618d4779885508813bce337889b291e3bcab13c5a90376165c0de81ed005e104420984cd2c4e357475c8ed9007e58bc71682390476348c78a812908ea58ce03286612c6318d444e562f88223ae413b89592c5b12c4779562980ca0232b13c5970b52104426696292c4d58aea3a8876ac53165c2d48411099a09e44ac96291a9612bc6a95629882258a2b13c4130822589c13d89592c5312d42598eacac4f352c6a78d3f0c7608e411d8cf11ab200e423a80650cc24dd4343562584f234fab11c11b24f558860de81bb257e352c018804b19e211d4343889b0f6a587e0de81b90122538408d81111a6921962e583c110c9587606b81c4ac37088cb0cc36b04a5585e0b2837103650836348824f03d600bc106862c8d5b1ab435c862cac2b193c3268510ac2716cc925876eac230f2419d83f12c1f20b441f469d8eca1a742d5560d83de07b415d4193831a064c01755e58d7a1734272856f084e579428885f30e21582e2ea85b5100d5826272856f0a25581e18a95d4ac0b098c16056038822105426246ab8d6e1aac31656018e1a1c4c31655ff8baa561496685ecabfb0f942f1819503b557ee30e86110e3d57e624e84950cea4a7aafbc5b52bc157d61f2818103ad57ce2f1818303b157c62f1818303b5) (ReplayFast.packedGroup 6 0x228e45193d5114607f436d8e511a0633c44518de7073606ec1c48391037a0af469382a51a1e4afc241829119fe09dc5b04d0f9a2e33c42d48597098e343c258869117dd39466f38e67114607f47288d4300c63c2c77d8e8d011a1ebc91293871e2b1b6c6b04efb9e1639446a180631bce399c0dd81bd257e3bec6898d61011a4c4c9c34f0b9ca2350c6a98de71cce06ec0de846f1a964afc77d8d130a8a3582728c8a327aa394277dc8a31da31b6c0fe4eb180ae36ba2a2c0630a8a4e1a728cde71cce228c0fe8eb10db600cc20981bb037a3b440f5802f00aa3944031808d0f621ebc9479225270e3bdc75e8db30962511c9d48f0a9ca33b440de81bb082607ac01780550cea39347228d9f096202443d8928f288e4e9c7284ed180663b447268e451c2a538c94293e29da300cc031808d0f621ebc95a9225270e38c4a718ebc9d634aec451c3431bce06ec0de8d591a3e3bbc72a88a31d6a4afc12748a380c604a401984b108de02343d887af251e4894210860510fe087c4518d8a9d3f0af46834e8d806600e46a54dc98cce4c826e2c7b1256a538c7644d898c865362697d2e901b1346e91393869a2700dc0198d3e99eb0154b03434383fa34bc34d834308aa379c1cd81bb07120e5c2d281bd19ee104432792bf052236246788cff1a2e09dc01e94bb08c211dc09687f31a26346c3dd867b29964cb467a81390a76083447484ab0c5a10c4365870b0df936260de81bb068633dc95f8d2f08aa379c23d84691aa63f9c83d8ecd2976532c3fb8d850f6a5382697c343037606f469792bf19ef362423a8cf69b13345c2368d0e9a5f0d0c6f381bd037234bc6788d2719fe345c13b94bb025a1fcc40d939d05a233d414e813f021d34be23e847508f611a47338ead1dd6354c7f38ef720f63b3413b94bb0fe61fdc40d87b505a20a9472694ab113a3732685cf0b27be3ac2451c29d1a0d0d0e6f38cfd068607f47338d2f0066228c6858d570d0a16a42cf85970b4a505ca6994ad00c6017c0308edd1c9236046e494611acf0d0412a4d639d5237ac70f4d0b8066399c0dd81bd257e342c7548d578cc24c82685c0331aae58cc76648a399fa07f46f383431a5e06ec0de88a31dd6342c71292bf1d62355e96b884f0f6e4b1a685d4d3295a018c02f8f0b1ca21e5c6c448a383fa379c1a18cfd1a5e228c6ef868503fa379c67e83431a5e355c3748e67006606ec0de92bf1a163af432e8f150d0e18cc7608d631b8a018444e87af244a4e1c6b38e449c5b188c3654d6783fa06f40dd92bf1ace3b143a682371d19359e29d93ed0afa234a6b1c1bb07220e5c0dc81a30a7a065c74695b10e9a15f49f68ec49a173c549ef936b0cb6197c6858f2c9aaf228c2098033037606f434d86dd0cf64b1c3d887b5251e226c71e81eb0ca24afc6ab862d1d924b5c9b5863f0cbe3bec3798efe9aaf06ec0de81eb257e00bc02a8daf25ae369a697ce671aae38b42098d671a7e18dc01b961f0f621ed494792b5113607fca678d4303da358c3438d4b0cba197c2408d611a5e14ec9964d6385de34fc01b86370712165c21193df26d613c43838d610cb6197c6b1869b0dba34bc202871c9acf38b420981bb037a07ac32892bf005e352c01880551a6e587c3d887b5251e226c31f93df26d6358c6b0865f0cc61a6c6b38d430de64c52716c1bb037a353c716866100ca4afc6a580392c61399e09781291aa538b669f8d4f1bd70194a5a4dbd811a01946f94d2b816a047c9e14d0b8a764a7a39fc53b25110d0e6f381fd037606f4685834319e2343c95f8cff295a349c36e8d328687379c2ab81fd037606f43ab87510e9634ac95f8d2f0e7e358c74f8e3529a652b4031805f1e52397c6cb834328c134be6b38e3929a652b4031805f1e5a398c3cb8d988e7f06f40dd92bf08221cfc9f68d691c7a534ca5680631ccd1cfe0de81bb257e1cfc6b488a31c791cfe28786f3037a06ec95f864f07120e5c3b9871b062e1b74697873f1a730244963812f1aa51cfe32e85a90b3e165c2d287b10f6a1f2444d86870c6e34fc83d8d9b00664c0c9d79417028219fc6de85490e7d34be6b08e311147228ca5d4d2b8b2e16947468ec11d9237ac7624d0b8aae07f420c87570ea21d2c69c85970b4a342c6958d331a5e37ae32693ed0de61dccad685129a7307f43ab8e2d1a724a3c44c93df0e961d4420c85570b2e169476885112c2a144c6f58f2d1e623a6c37987732b593b460fe93cd1bd71b746f54e2d80721d2c3a886350f621ed4947889b08464f7c27893cd1c5a19843318ed108261b7479c8e671e694f367968f3127da3ca29dcc065088537ae9638d689a7300e44228deb258e34dc0cd808f00c234e2733c64d0de64fb47988e671dd31a6c98a4ed19dca3ba49f68ee09d4b0d0c39d4e7d8c6a18dc73580591c31363e032808e9abb06ec0de93b88c37186c36547f18fe202220fec1fd1bcd29e609684b114f107f60fe8e02913b0184044420d816a047c06c41fd87120e6c14b820d03fa33f444e804d1bde165c2d4804d099a09ec25a80a114f204b46fb489d814a33c20fec1fd1a752226032863108d2198444e41fd83fa04a413d820d006222242598d8f1dde016483d94bb0fe61fdc40d87b505a20a7468394e11b0922262d48597099604a413d808707120e6c14b888891471fdc3da92c69113)))) (q (q (ReplayFast.packedGroup 6 0x39ba4fac83d07d9257e2e0876e928f364c54648a38dba384244fc47b1d992076a5d87f1913e0b42322d3d91161121e231930288830a949e5938683fb44ac0ac40a38a465392045c0491bce34ec08f81291ade01cc67e4089808a190c24394e280930224024808b03f9022604480a303da228c6f381bb037a34ec12082390882104c052802e8883110475a8e291daa12c401f82770c864bb422b8487a50a1082220c5a90b3e165c2d280a908824b5c9cc884f0cc21e94a5d941688833aa470f8661041b52ec31b9474815311842368ea88093022405181ed1146379c0dd820d047a08e432280a91a7e35646b08d4b1a8e011431b846d27be226494792b5084607fc97384f105de34dc02481688153379c04480a303da228c106823d047219141c4839b052216a42cb84c70fe2121c054846d0881121e6f38089014607b4451820d07120e6c11c8291047a19140968487014229ea3f8ce291d6a09dc2588ba88c8b354c7568ef71dde3a4c83d94ad08e2116c7758ecd28021d3477f4487837606f44af4441825a09dc2588e292896136a106c0890482028a054c81d1a95028e10687f1041a028c04480a91be60d0e24294ca8153379c0448df70c8a0e241cd829101463b442d48597098e0d0c69d8def1bfe11b4054431f8b52167c2cb85a51a9e09dca0b420d81460e241cd8645052237dc0448de703fa121c18f8d930db6251c01e827712fa52ec3f987f70f76213410692d708810836096864f009a228c47480af086a12ac1068d81009a3574a04497d9b160a8c72a49479c2a0a8c6b9431f9bce121c1c8839b0576028c1c486450522022418f8621128609dc06b8e2112f65024977431f9bee379c243812d07220e6c15d80a3011206ec0de8343063d228e0dd81bd08220134017448787220e6c15d80a31bee02246f38d4f1a8634d409382a3082606ec0de84871aba00bc95980af11d9121e0508a8c814737dc0448de7073606ec1c881bd090e228c15d80a31a8634d409382a312fa0c7e54680a1005d028e1c8839b11460aec2d48487071219141488df70112379c0fe8597063e27d42638947096228545608277173a028c53c4ac1825a38548198d730cde02d415193c4942b06ec0de8a15005d27d61c8839b05760c7c09681bb037a01346ae802f0c4e27d436c8d9293eb23b40578976863f06ec0de8457128e0134017831f0db6364c4be49479c3e35fc722827705462d92451c48707120e6c32282911bee02246f381fd0b52165c69d87f11da2251c26380a908c2115c75a40a9825a228c05480a11582035c53b48a3825a06ec0de88a3005d251e09681bb037a0134017831f1147228c6ef8277015e23a2451c95304ee377a18fc389072e1154230845f2aea38a478285070a1209dc78e8db1063e0bfc4a247f187360e4474f44879bee379c0fe8411090e352c6a184570cde20146b086db1ab24dac44b92f123e1121e3f883890736191414885a90b2e1044263801b1bee02246f381bd037204446918487103b09dc70f44878962115c24347f1873607f42088df71bce0e4415d87f112fe364c36d881d1caa391433084612731207633782a31afe115c9cc8d8a8fe3350c69a82a312fd19166fb81bd03764afc2d48597098e07ac044804b005e0d0c6f38d3b037a06ec0f5804b005e4afc6f7812d0962115c4808487815e27ea1a1c4131be5022e36e8f028113379c1cd8391037a06e40448d171cce228c77b808b057a393408c82a502722a32045c0891a2e121c76680650c8a379c7338d530686022c0dd81bd03da207483d8277047e3a4c3f88947005e1044756845d1b11251e032894700ae117475647f19d2636bc3f894c8928f09dc04694d90f62190c95a8ead29923ac240ecde70686121c11d808a811333c40448645837606f468992bf1d19022667884870112353c2318de71cce07f41a1808b2642199c78a408999e202246f38343090e022c0fe84b10c8a3aa423186db13e919166788de701120d0c243808b03fa0e6c0dd8389037a4afc14884ab0db606f40dd92bf1cce19142d4859f0b2e169468f94171dba09dc40e8d0f10321a444a392b50862522c2838cfe9a3f1b840de81bb257e118c68782771c79343e3488b9e811302246784d0386e2092a678cde7090e0d0c678808a9147379c0fe8343090e1b6c045408983fa379c1a18487011616a40dd859f0b2e16940de8e671146118c2378d4f1d524afca0b82770112207436d8edc903b06f40dc939d05a24e6c6c040898066206440e87b9000b1ed406c8005011133fe3208ee093eb4c0c75e48a39bce399c45187b310b6136a451cd391bcd022e2d481bb0b2e06f46ac8d1f1dde3b540198e6708c6102c03288a319fe09dc71481eb257e131c24b8eb513ea27ec064802f00aa36c468187b10115340e947879902a2107a67fcd591a3e3bbc76a8e671146019423180330b5206ec2cb81bd19fe38a40f592bf098e125c75a8b9d13f600bc02a820f1b6230b40ab808b1092107a67fc8a300ca118c01981bd03724c0c04694d91e321ec430287b9041a362c7798119056e3952451c06508c600cc0dd81bd09623ad495f8e2929b218149904487868637fc9ea92bb037a06ec20988a303da00bc6f381fd0ff2121c67886e11ad23c4c69c87b11b8a4a3c7818ec91c7a12c402a94471b7133c60fe86e11a65) (q (ReplayFast.packedGroup 6 0x18dc02f808d0f621ed495a889b03fe1a1c17f865f0cba3b04762897d1d792856009894700a2013c20980871c06341c97584ab027a03bc1358d1f0f621ed495a889b10ee4f7c9b58d9b0cbe18fc50a4d1f811a017c6b74d07909e1edc0484a159c6238e471a897d8d361bcc3269314928f06e408d812f024a4c946bc48ab8c0e004c455811b025e049495848ab812203f43038051009e014c00c859f00061ed444d88ab128e018c68f49478f6a226c3d8928f0826380c72289471b3e1a6c33d863f26d6397c32f864d1cc61bcc31648ab9c3e3854451c635113f198c34346078b3e000c20980fd1c0606ec0de8d330c0e12ac26188ab113e228c04687b10f5e4a3c9128d4525d6387c72281eb110200bc03f897c914706ec0de805d00c600bc0f58e14913f03f42cf86071156000c2098d331146227a455ce03037a046c09780e91a864a146a248a39c06130c25587b10f6a4a3c44d92eb299e3912303c003082634cc2cf80fd037a03c4993826b0236181c43b87f70f6a227e04680631bc5181e993811b1c0606f4078828d082634cc70c8e1500c6198c04687af0f6a489444d888126de4dac303459f8006104c07e80871c0606f40188039006e00d4699859f0c9e130c9da843901e212041468e251ac2366a303c97d053a341a2cfce1f1b4e19441468215061a094a001c0fd010e380c00186070b3e00c401c8037006a227c2618dee913f06f4078828d1c3e366c32793b50872142424d45a5913e28522cfce03037a228c2cf85a5023603ac07485a904d60a3442788ab20f516962cf88a31c063b34032808d0f624a3c2d285a9895634ac44f45a580ca02343d892b51c0606f4078826b051a21dc83d459f914604bc2cf87b11b79167e0978e030b52167c2cb85a5037a4a3c95a8d4f1bde4bac25580f104d60a3443b8d57282d353e09780871c0616a42cf85970b4a06f432784c3276a10e4078849b0a0e09ac1468877282e38d403286610c6602349ec948e9147380c009805300a2356445184ab01c6353c9478d2b1d52227c70f8d63825e37aa6acc051002609ac0708d4f256a21dc6ef4d4f9a9e1ec40474d4f837a06e4032806300be39246c082b7021d228e028804f00a603bc08d88a30f620242451cd63256a4a3c7018635084613c46ab8dab1c4218fc0ff8ee105de1934048871f0f6a1bcc44d8ee50cbe4daa303ce03037a39bc03286610c0e228c04687b10f6a4a3c95a889b1a8635140788e7d0d0d351625584c31ce64bac7354d439c0609ac14688771c31228e0de88a28c0f019470181bd0236181c018803901d6130c73546078236380c0de860701d603a425584c31ce609ac1468e6b25d6386442788ab8f4a21da303c0531cd61984a2c936a800703f470180030236181c7378e8100ca22ac69ac1bd1a8603aa455ce7d27e9181e08d812f1d9a3bdc3308e030c0e227c99380ef0062014c028826b1c3e18dcb1546078cc20194a2b93de800703f430381ed1156000c6ab8edd0cba34d49ef8d39a9ae226a69ace03037606f4754841100a600bc69a805d29652856078828d20f5227e2618eac800707b470181bb037a00040188003007200dc01a8a151a6a4f0c4be807d005e10446b18da7051a581c44f8ec09a6b16a42cf85970b4a06f4a0b8d351d5128560de8ebd1a6a38c24bec1bd1afe34d46b948ab81fa380c0de897d114700c469c460781fa380c0de88a300c6198c3038e6f1d0222ac6bc8a15264234e601c80371cd6386469ac4c314f30a340784a1580c6004c0188ef28c0f228c703866300c60a949c388b30ffe181c72c48a381fa021c7018e491cba01946f58e150ca20a340288253042a0c3c72f889f8c664fd207ec0fd114601241cd839100fa0af40438a7881fb03f4024805d0116285476a8e6f1b02353c05a889f27de1ebc3de80ff054e228c76e4a15809201740458a1508d2198469a8033264134d633084691a6a3624a2a87ae9a5718d4210487f8cde21fa50ace031cf2362c6ac8a151a563c6436e8f22942b118c777497d942a39bc73c8e810cba4c8207ec049010e021407e824e928f395472e93df1c8903f60438049010a0e4403f839b0576020c02e808b027235144a380fd1b1611ec6c240fd92fa11ec6e68d531c9a00cc05a82a301f925f66ac8dd31caa25f401980b501fb03f43d7889c928f01fc041808500ba251c6ac8dd31b1639544be8d38928f021403f89470042380c34d8651004619ec316807f0106021402e8d931aee35ac69a8663006602343d787b5244a226c9bc86871b3218cc3798d969b2702146c487af244a4ddc6f14d89a7de34ea6a2c04900fe021404180211c0638fc6bc8e791a8a36fc7398663006611eca4c93ef1d021ec43d787b50d3619ec947922511364b5c9bc8e6b1d1221f47428d698c661a1a451c8a31c05002e00581749ac3143c3a88e349a9706240d84d478026011c0244d438d8203a23e5c64105fe1f2a69fc0f5026934e601993ef016a03f43d74d3787360e240de80eb01de01441494d33837606f40f68085005d349e98792ec8c1b0ab4334918481fb07943de9225043e086c07e860d02da1e52691c57f0aea112a68fc47b0cc652ca68bcd5d2565344e2ee81d09a1f046c08a4d0780fe341a425c84b084133fe03e811899e31704a9b4ac1a42e0fc253cc1b9027e045250ace7908d2) (ReplayFast.packedGroup 6 0x155c0da410d821a3cb2975c20f02c20c7273cc0f707ae39e2974d26d245d4b9e40787dca5cb341c63552d79a0e2ffa958c20f26514a2621396089e333c643168259131149ee6c987e4a4cf0f2c96082592b7e20ea913c719063539363488e4ca31349241f951878b923aa28c2d21707e53a363488e8ca257109c2645033829a48d27f3c35b21793ce60628d169e6b0d6c5904f31872a0e1c1cd8ef69e5b042c0174f29841602c412a4f2382b600ba78ec2e50df93c664b4896b0c593c56171802e9e270efc91b925905ca18b2785c5c9084e397c2884333855e0ccc0e54f05876a170472c926d0edd3c0e41e87d91cb13bfe06080b9098d09a61d085ab094612941344efb80a6127277bd259289e0e82779c3cd07922c82777c2cb059a2daa775c051268d3b661e58ed89dcb486c68f4ee18872127276ed2e51f9e4274090901e817f02fc99d92469db30f245ee4ed582563f3a768c2e507413b3607b81d09d93341c66a4ec591421fca760c3a124b209843164ebd9d7a3012108c21105293af607b8b4c9d6b076c0ee807b02253ac6029843883f74ad40fd4ead893a501c2494ea9884e131274fc20f05293a6e213857d0a2d3a4e16592c09d1b088c058825281a31a9c0684e8984c2527a742c84307e13a06917814d0dfe145a73ec6910dc939e62ed81d09ce70f340e84e6f8fb2341a735c3e50741399e130869e9cc705c42ed81ce9cbf16842624e5d84c6351a72cc5c12bc139560f9828081a303441414e5185c25172726c0b119f939261df82111c8b09741494e3f8daa1b5c3164e3d8082531a306c0690c1938e633188b09c6b0eacb094e3180c6023a6c7c4671b1d38a62d795a09c4b1984a474e2188da4e62267c46d099d08d60428234872319041c842c381320b0a44ec0351139387e2e695ec9c331774a8d4e15877e550a6ffc041299137ee02294689bcf010ca3542df83d20b7a3cfc1e70f3d096e0f3825a894310342504da78766369a6cbc5dd1b2d36161ea8d849a2f0edc68b4de3808a52826efc07129b5154e23985528c7f010c31f4dd38cf652f26e6c3b52b3d371602b94369b7f020ca554dbd88264d5a43dc06f10f536e68c487450e9a1d2c8c34cf78ca233da440c653110134ce2098d329b671244a1948d3810a234a6d8c059269536ae1ed9215241e36aa6d7c3e12be136ae2ee8d97039e1c940b5854e9b4f16fcb0e4d9f8bc215ec2fe4d9b8b7e0fc4924961c9b33177446188cf242a483c42181d124420a9c9604d9787b61e126c9c3b70b821f6490d81c32a7a48ba6c5c3c102ca1c5418d4d8984464cfa6c2c5d92a0536062dd95e09aff177490a920f039e0cc43c24d078b7e341a6bcc5d50bd935de6b9862d0ec60b9491b4d73844e1b5c93a4d6f8ba616d42f6452d8a5a073a6b5c38f1ac30e0c14941fd816a00ec0fe4d5d87aa499a6acc78d2531355e2f087910bfd354e2f68d4fa59a1e126a3c3e329d135160c083e50691350e1ca83851a6b080c1494d1f8756544a68bc5c10389342e364877c9a0f033c0e24cfd8406095267bc051051a08524bec4bb097e16aa4a3c64d1dd108d6341929f0bc608d40ed48ab80c64dba440c05728991cfe24893ce8b4b01143218422806306ec0de8030872f14ec39e439185fe07fa18fc2ef0e3902be00992b2813b4fe410f405d80f60462001c00300ba33f2045c37304950176701805d013a022c04b84551a8e01246ae93b5256602a66f78dfb08b237ca045c09d1a8e0254057808a813b027404c8048813b380c6a38d3480bb220402e80790912351c68b40758356093202ec00319fa1cfc04e8e031a8e017402493b500ea022e0dd81bd13fa2804017407581523b3422d8eac80bb351c39f809d1c060e241cb807700e60e4402e8e491d9a36049bb82a3024e1ffc4a3881b01520b44327937b25e64ed4135831f0a120854121831a80bb01cc6b7809d0e7e0e4403b807500ba351c70181bd12fa251c04b808b024e4ed407480eb11563ab413584ab20f618d42d2497d8816380c22d84611d5a39346e6864f25e64ed40f293770a12354c3fe94231b5d251e04b8ac287230e4403b839b00e60aec0dc8e6f1ce635e42308bf1166a025c07b8ac28e7f1cfc6ff48ab837a0a3407445a5808a169204ec00319fa22ac04e80489157380c02380af1a6922060018cfc8f2f011432192ec8007000c39fce030dc238422d4c02326351696210928525d9167e32194de81fb190ca444003810e380c07e800308aa4ed467b8dfe806307ac028802e800737fc07e8e03037a167c0018031007200dc2d240038b3e000c07e85a90e7e1e5c2098d3300a63ab239fc05d010a1cfa2d4c59f000616a4440805d0e7f01fc739873f1c9922062d4859f0f2f39340318e730cc63bcc39fcd8502463b644404607824602322d4c59f000616a43cb811b010a1cfc44d87b5011e49ec3034797810a1e5c73981231b0916a600184131a6603f40288d39010a167c0438e0311561ec494792b50b521cfc3cb907b298621da455cd39010a023430387970e7f4f7c77b460780be36122cfc00301fa167c303801300a6013c02888ab128e25f43cb8d1f0c6a34e49ef936b1c6236cc32f94df1e5a3a6c68393df0c7e2114794873f1a15347e70f86371d7a197450acd390d0d25f60098053128e014402784131c06285470f8da71afe))) (q (ReplayFast.packedGroup 6 0x1b8a05fd3ef292e02fc1ef8c9c9bf70edc68340bfa7de02fc64e479d876e48d205fc36f292e0f743ce929b07c20e3c1c683bf04d6046c1018e1505260c5c360864d1102100c370825500ee02fc954861d1d7a1c6481490232036409481084f108c237ea3ced497071e0efc1018293049a1b84201425b84b61e7205fc073017d538e9f78c9ca9bf1cac63e541787b6505a933c3b724cd536e1708348a92f0dc4a4b52d7876e4b5aa64c0c527311dc64678770a98f0dbca4b54c39186483c6c250a5a10e407c15690a4a97b0a94880533da67a075aa5ac719063152ce345862ca95b1d543b654ab8e5a3862a4bd3ef292d52860979024a92f0efc1fd8c9ca91f483c3c15489829a0c5aa3ac6730e7551ae1db92350fc2562aa34c1650ae206c227bc4f703f94d7e2ed83db1b0a05c49af545f87b25542184c309074151560a681b2a82f097415d927501ea1b34a0b8d12a89b0f841fd543784aa093499cc0772671508e03b945ea82f48449105407832255ba9f7c3e9018d4b9627b876c9c931aec72452958b7a12cc3b74e5587c609741df820306c6088c14992750db609324c4cecd16b525ae0a6948890df0eac3b6483f8f2642f22adc7411c2514e65768ecd16d514d612e83c10d7e1dfc134c30f0525031ea2a80c7131209a41668eef06e20ea41e78535175a341c3eb87d910de20f41f8835b17160b841f18e8d1b12088c6c58ba502d606241a58bbb177e1c942ec855a8a6b0dc44b4896b0782173494a877f0e2a1c343898e3f0a6a0b841f18d89044657740c0834b01ea2bb43928e188a6b0ea41e78b8b06b60fc441d883d241e1f6429c426993120ea41e7826906aa0d949f7883b107a483c3ec853525ca1cb43c285831a0e57845d64535a8aa2624134835506ca17341e793ef107a1f6441d920f07821af43bf87150a7109a64c4945504d220fc1d483cf07e614d441e483f87520f041e785cd0d7a1dfc38a83f3107620f490787d90a720f8c17083cf07820fcc41e87d91076483c35e85cd0efe1c546c4822303020d2c9fc87251b2d14e6a3a95e1176909a64c483a928aa0f3c1f9883d04d214d63ec83a9288e3952134c98907520f3c1f994550782173435e877f0e2a1c3441f82e10b9a20f440687d9107648541e08761288e508c18b8ecd27f206046a283e5045608e41a681b30e7214d429c81b904d14fe65768d8116a520fe1e086bd0b9a1dfc38a86ff07520f3c1f9883f0f5220f440687d91076483c90a9447286e51d4a118d850fbe3b345768bbb177e0d6c39681830eb6155c2b49417036526261b8946b28aa0f0408d940702364fe435f82cb0782494c101946928b20a4c18b944d01ce037c0f7826102b62624b00802f0d1654caa35c37128d551d62c185bb0f0a1cb463c546ba8aa1afca35814d079e51d2a44c0c5037d51d6a2c80c5075246240df52e587524b92a35d4550782080c18b94698d7e350a154c2a90f0551860b2831ca8bb1c943668788a8b3080c14a545786ca352aa2ac0c719cd513e3608294866703dc199544d84ba0f04aa2544ba312341aa19c0cd1f9d4f8e104831c9cab1f64a1983a91a0e20341e093e3175a1c540668e54a88f05340b281c3037e16ec0668bbaa86f2e2c6c08c78a86717342e593e2a8470f045b580cd1b0206fc605814d0e2a39563bf831d0d423952a0bc0b11749501e3be93f98782080c35f932fa65e350c9fac161062d4fbe1d483eca7c70ea47648d071b022eb23bec6bd0ef94f561d48d06818f0dc406353cd8f2642aa9e5c0530a254f160d181daa7873a1446d4fe79fce2e2a9d7c7930dd54e760c384470aa11c066cb94eb039d031e063939d0e014ea6a5485910b421332380c3cf07560fcc41e87d90e014e9e3ec82cd26294e761668bb4a73707cc18e530383e23c52063d303018d4ab691092ad1a254c0e12e83bf0756080c923930305254b5e2e092d6a7330fdc68b536f896a45b2981c6a10b82031496bc76f24da345a933d21b0fb2170468b876f018a1a84a3e4f198b1e55da34ac38d062d031e06386951dde0eac1e783f3107a1f6499383cf1dde0eac1f9883b242a3b3441e87d9265a3bbc1d583cf07e620ec90782e107ca35140c0821703da0d3439286810f0a1e0c2e885d90d9a077c07a9267177e1cd478c4695818e0b841d592d70b821a5470a814d0dfe4c0a96bc0c707960b2c1df82e1075648fc1f94333a42a204c19988309fcf55ac5764ecd8bba3b32063c0c71db23bbc1d583f3107a1f6499087670f263f9a819cd7f1d090a6e0bf829a818f3b6481980c68d2b080c1df8695062e23346a183f70d824b5a819c3ab05964b0441e87d920660b2c960883d24360eac34ac3bf04061a529abc14d010e06b29a5d18924694c5641e83f2818f2f742e083ab06b60fc441e80c726293c6677783ab0796499c960883b107a170440987d92436364c73782af03861db43b78387175a053437f86a1293e0c741058f18a47f364c41e455b8ab648fa996ce5915d94c9e72c8b6aa64339645c5479f82f25562380ce5917691a5618b831d1a861bfc350876a86ff031488f40c7907a486c3ec83bf04d648bc68b8d0706fe1c0406386950f3e2294354437f907a20ec6c982d710610aa61bf82a906794c6e1eb81d0a62b486c3b7523783760b8c91b530f8b820edc981d2e903854bbe2bb81b49e5b) (q (ReplayFast.packedGroup 6 0xd6462c568185d20d2ab08c22307c6505a181c2d90605495611183e324e945561e792549ff33f44858812d212d3df616c96109e873d0c7be8ff9025645527a1d681025a04bc7a15683abe21cf2b40d01102523eb2b3fd0ab2062049c875561186ae5842175c76305d60e8200bc025002e03aab3ed215241e4ab2b3dc5d919c51e063668780acf30e94b2d417798e605ce16c82a8800f05dc0038172acef0b2c85556758596512e1d4944a8dc71a443715639875258e2b39c5710a2959c63ec95acacdf56b49369524acd30edcb34566d840a029412a566ba4da37eab34c8d511b656c4742566783d607b4126554382ae550ab32c20501ce0a52b31c04701d559861f0925aa46b230c3eb83af246a0bdc917565f87c259761dd840085531cb4154565b879e58d2b2cc6bd0eed595e41d9655a41e5542ab0c72d2ac1594e13a8830aca3119c33788baa89b0e1ca26562f849a58bc129556187aa0d6416c85dd1b2e386499988d701ea095c41695610575593e1de83faac9b23546cb564b82ae1c1c18256498cea18b2b23c691084e15f424e561d8dfe5872b22c3850699590e1ad8c1c83bf0f940ef56418de657ec39d563f87c23562179c2f304fd54fe1f1822306ce58fc3f588d91b2e488439286cd2a7d58fe1b383db0bba344c0e780f502d658eeb1d8d46ac7b0af41b5963b872a3622b1cc3cf2c6f497c41e963586ba0fc2ad8c3b72b6158ce1738d88ac6303d46a3562f80965752b16c181278158a61ea8733266236123d1c14f02a61e8ab13c22d0575589617383a0ac474eb46895621a42a483c38083952559587e12e926b11aa1f94956561d83e60c0ab0ac7e12c27233c93c560da49a498caa856078d421322af6d2a10b424b82adfc7e1119e4932ad8c7d9243648d417e922eab5b0ebc2dd8157038555362e081572a9956861e483f0a4d70edc2e087d9243649aa956c3db2559398e1e98e62ab3f1c1493d55998e0649eaac8c6110e35562e2e09577aa3255aaab7c7d903855516323871aaa874a0418247718b820edc3b88d16aa7b009c00c80eaaa6701440278316a9d703bc7f154df8e5a537aa74c1251ead538e973883aa9570f7c6ac548987be1e341ff544d85820af403e9324a7eb08249fa4d7f87aa35fc3eb54478bba0f6c0e7540787821c542e5877ea7f30f6c6bf4d1387b6344a05fd4e3241602fc1ef94e2a7c71b3407a82bea73715bc27292a1884e4a823f3c1ef03da0af219dc7e70675484e91083db0bba484a9b0c1112c194d3e0399324a65b089c15f530d8eca4c320c8c4e50ade17242138510831706440c5802e866f0f542ee8d97066e073a768c7631da14af62e492bca64f004c08940bfa9c60dbc05f52e98fb2578243ac72d2175204e43a852a855f0e9c1f941cba42a204c0e582af02d6085c1a44a239446289401747018bba0f6c90a920f0e013fde18b865506353bbe2c584fa9d930f94a034e6b85c239aa3e1ceef25d22faa29cc2750f8d034612c80d087a31cb4199c0f71c31031e3e18130817f3b241998539018e02fc97483c107a23fda405c5cd10154ba616582c91731031e76480c717d5202e35e877e87a30ecc066825910160f4497452e7a41e365a764c53907820ccc3c688650ef21df43508c05264e0ecc06682c904b23b24141d2e705054c860b093e28a73339c2e0853926421f7c993c0bf17694c8605f8eef0752304c99387d9107a3f9e1e783f290170ecc3eb880b037e3f9c13f52e987660c6418d81f3029a4ba21e8c2d707b220c2154c3d1241e20a41548830a5d354f40df4fe7829a4e6a4c4c053268d14e619980bf0a7232ac5f58b99076a396406682c904b21f743f0880f119e09fc0f9831d02ca5444651453987724ba4a26833307b214e416482591fce0b5c12c83b310621f1c3eb87e51cb226227f3c0cd076602fc18c831b03e654f4a234539817e14e41708fe6a5d30ee419980bf18264c9c3eb87e1241e233ca888c0b02ca0c6c1708bdd2ad6361457f8daf181d3fde05f80c717313fb691983f29f934cec009934686670ccca714ebda46648ba6e6c5c9098903461da8dcd269e03421fed48904fd077e2f1819503bd0cce1dc944d06663af49748715077202fc3c6877d07fa0f7408d80ef07b2096416483b3019a3f447e48ec90fae204c15794eb16420c944184ec9876636047644fc987b203dc59093f90e5a1f5c4188325064e3fb47fb93371f914ba675e8715181636043eb921515fe0f6ca744ebd817e0ee43c68b6b15da0f5c1fe83dd1fcd0cce1dc944d066520561fb88d88f371e6c047433387721bfca9983d91d7a0ccc17083dd0a720b2412c927b16b64d847668217102949ee9748e588a7302fc5e1927b0a710ccea9986ff017e0f649908ebd1fce52ac99683b504b20b2419988c32b2152aea558b5aaa7b4b9c13f4fe78a721fac46c8fe6aa671bfc05f9532aa6f0f8490547718fc21dc2a99cc1325d24c9a996d2e92659205640a82aea64332049908b212a371f5ca81c3d929d7485476654e99d7a344aa63d24907e114b62ed852ca92f437c87384f3218102fe05f94e2a91307cca4453ef9eb204bc8585335830a5662185c39506160a4a134c78d0d7e4cd41fe40bfa98e4fbc05f838f07f21afc1df82690ef14fbead280bea6c317741ed82e10696536c814c72502d64d8280dc78d0d7e) (ReplayFast.packedGroup 6 0x5e762e18510af3716842c98510aebf177caa052858baa5d7a8f4c5c90a21460e83d91e905f6460a212d285084917ae94685eaaf331e3c3bd521d8b8615b490e57978b8217a4945922eac0f22143ec921b1a2e33c40629606af2b0eac6bc96f9110a222c90d884310de1d241f8553585c20d94a9a5793917221babc8c3bb28a55e3e1de878d0ef95e3639591dcaf1719d422557898be24b64b2d549f86ba2232358c6b1293d58d61d29634af0f174c2b085ecab375494384959aaf0b0ebc0e141d387b6074a297c72b0a5d5e0e1ec96f8ac5b0da4b164e8d86d63a326c7c0371b1d5d361d4974cac670dacb19567b8baa59ea990c37126411e7e0ae879e9b3f170c6cf439180820e426e9c0831ba55e061cd80030d420e2414b577f806e41ea468c5d911a14cce1ea9332aa170f3ca85577d8852057c017577b87aa2f4aa63c3a9298d0bae0dd82ea9b330f2c6cc52cf8baa4b3c2f656e38a7a5b8abbccf8908da3ebabbbc319283e0c5abbac3b50ed95dce1d981c4aee31f64ba0576f87060d32ba6c3b32e995db600e801301e15daeaff8b80aed30ea41e794c7a98e0712a3bc15b28ed5c3e3298438ad9f03dcb67526da4da4b7a906cd931a2e0e549064d538bae0f6c6a94a919522297298dc0f726355b8e0418450a9d3007400980e8a54f4a9c2f754a18d0618b27a2c5d70fae1f6490a888503a2049c2f74eb189863ac234fd4e92e1e52847a2426784ce1a7a7a4d6e32ed204bc7a45769adc64112b9ed73b2e795d9e1d492dcae7b3e24b9e8faeaecb16842c98514aec70f043bf5761adce2362bafcd4f0bdd5d762ea958caeb70e341c18318aeb317541e792dcaeaf12d47eb575587b24b42b9fc1eb2e7d4ac61df829325620a5aba9c57d09355d46a5c8496ae9f0f3c968574d876e2e6a0afc4e902bd5ca6b9495ff15515d2e23a919e9cd706e47354d9b8766366aba4c6bf280d5d1e6c98884a5d71eb468942d3854a0b4a185c3bf041e4bac1858316ae8b105c314861f0e761552ba1c0c52e830ea40e2573bae7646b422e91c8ae7f07bc149573d88b63e5ab9dc46908ea4652b9cc5b10b5e32427f3c3ab1fcd5cdea5484c8ae6b1a84001547789da51dab99c35503655cc60c494daae5f09e413b900eae5b135c26a8567195d5cae95b843125aa194c18e572989a257fc55553858c9a4e1436542d38cd20b4ab93c649086d5c962d985af19495c8eaff8b14ae4315842b38b5086170efc185571f878258043bf56f98baa354a76ad6f91da95c762e684c49c5b1854716571b87523ae2b4ec37102ca5a72b85c1eb2e15016e104805aae335c6447682c711d15c6616682cb12855c5ea9980f0991315ac64457158ad6331ab89c0e3005d057e171815eae23186431386caa8ef0b8ca3b461b8c22186a548ca851cc62a42b87d4e90246049c7af47178e2e0c62b86c4d5190538c64248e309d830efc760536fa6de45fa791c04f1e455c2e0f6824aae131f646d35707a37647542348fa0ae0b193c2184eb18c9e3ac2b81d7032e0a3f5c08e8f5eae0b04840928f3ca54f4a9c0e75703a04a3f0c0958f44a9d3407ca74909c850f175c14381ceae030f3490c56ff81ae299ab7ecb812bd62a9ab7dc1af061a06d2b70d10f2dc15be6b7c8fd702523d7ab7cc12d025e3cf2b7bcd4306e2385276ad09d1daa3d5a650c5610ace3282b7ac1830aee1532b79c07b00fa536ab78c5b30b622d1ab77c2c917d15bb62d985b1192d5bae26b8cb49e2b496478a83a0add301e409e5091854e0a8c84856e7907217bab72c5670ad62b12b71c123024e3e82b70cae115e60b2453156df8c3a184438c54b583d607c4a5a56dd80f601cc0d956db8ace2d527f6c3ab1fda21ba681c2031a0552d6315861929695b6668f83ab2495443e8878adb0596296a887c2c7059a29727f9cff304fa443ab6bc5d7079a5b562f792a703a15b4e2b58b24ada32b040e856cf87ae2d72b66c35b15bd4b061e592c1055e2bbab65c4d709aa2fbab64c56b0ace321ab63c56716810de62eb83cd06f1489e18d86f31fee489ab62c8390be14ab6907921504ba0f8c95656c3803e004c0b456c19b4e4924157488d879e2234aa856bf8c52185c38f5689815604f24afc3b70fb2486c68b895f018a5a22b48c7072d215abe32a871aad175abcb458c4ead5f1c14b5756bd9b62085432884c4a64f005499356bb833e076ab5cc01500260442b5bc3710412029412554fd875e16eca7e562fa85e58bab53c5cb0a21553eb53954eac6705ecb1956b586d2100ab59c1712c51587e1dd83df2c3d55861d795609d9b0f6476656b18bc64e02b10c3e32c415abe3818c46a2370ab488d56ad874a0c12b55c3a5074e2df244ac1e5112a0872b54c3ab0edd5a9e1d88172ad4b4f1c37995908df319fc37c56a386e65692b50d67d11855a7e12c83ad0f8d4e2e30e938aa0530f8c11183db0bba3624814834a9a170f0c685567389ca59cab07c2d907925684b07833ca6c3009c0109360ad3b15f48ff569b87860e82b4cc22306d63512b1bc3af2c6d497e92f883d06ba0fd2b4bc207052941460ab9050ad2b1a34a5955bf875e56fc6835691875e5a42b49c557035d5a46aa195ac9cf34eb473c568f804e0084087568d804a007c089568b8e0e33b2b44c6a105295a1e924965aad0b4814ab55643ad0a590c614568586ba))))) (q (q (q (ReplayFast.packedGroup 6 0x52a26eac67504a537463b087451cda3a8428396de9b9f373c74797b91b961a2c74c4dcf8126094c0498d0d1b9e3a4422e81eb0c961a2c7348e430eca0e743b183930c5a374415e8e9d054a1a444bc4dd18dbe3a9a6e7c7650ec607ac2098dcb1d32192cb244dcb81261a141294dc3896a10826dbc7490e9e3c7c7838dad8a0e1c626d1c47529611cce04982530d161cca4e2c72b17b51cce0f5839907260d2404982530c9608743b287632f7218b4129859d0b46104c2aa839907260d243488733138a368c6988ee708ba3b1a6d1c891065e0ce46e149c59a0a392c22e8e4691231cac4e247338b3a168c209855507320e4c1a489b514121ccc7518e65065a3772229c4531a3a3b4c22e8eb288a7114c68884671d55114e22c84731a2908763b19474812708e4121809308aa0874229889129e2368a6b6cd6d1d6611b47764da39b460e641c983490b3a168c2a6873c9b471154a008dad29524dec6db8da31d2136dea008dad0a124decbe1839907260d24230873d0a3a3a543a98e611b6e4d946ed4dadaf860e641c983491b5a116c6e38e471d1e1d8c3b087530e761cf476186110a3a1c649b2850b1b5136b6be1839907260d243b187611d22392c6e5873d0a3a4d946d687530e763b8c3088dc18a161c626d1c7531dc535b623884771d5d224610e82431bda1d347074453812611542298891114714f4a73463faf7a18fa448c2430126115422993d3043a18fc229809308aa090c9e997bd0439114e049821d0342114c6fa4847908e11842368eaa908f3b3c22d8eae8c7f5eec74b445388ca37f210ec2471c01024e12384530126087476b409388a6091c423922504863a6411c8e571cf618fc6ea92f100e2377c9d19319270e0a7419180930a3a4e3478d421d848e08e412184531cf6104c42392251d32395c31f8dd50eca169c1cf859d0b2a07acbe58f1b0cd20a9410e8891065e1be479048918ca21b9231fc76500da521c19693870cb6086c7658f1a88a7211c9789225048608e43b283930732368c4518899251e114c1a488910cc64ddc6e0863f0ec616742d18dc31ada374403993791bba373c6e5854d00e21d0c9c386791bb1373e3b285a7073e16742ca81eb082619fc37c97b90ca219546e38dd71bb65edc6e753799ba216742d18725065e4e5c2a7821d1b960a94a1f8dd89b834ddc3318dc11b8635b49bc8ddd065e4e8c10e8dcb054a1224a658dd8a6f350046e580711bbe4c649c3829d0a3a4e346ec4dc18cc61d9431fc06d290e4de410f93871d3a3a8c14e97c088a708e412188471b46228c44c928f08a6196c331863f2f85114e11c8243108e368c912876308a6224411083230126370433f85490e8537069789225270e0884191821f053a1cf43b2851d08865212049c847244a4e1c978824301263a8c74e97cb1d22368639993188127211c91280931c1d224611c8de48c7f08e420987650ec607acbdc862d1c8e1954730863f03323682229c89108a63702a42d7c11dbd370611c9484912308e412188911b825efc038874d1dcd52166fa80711bc9370674880711c85224611c8243290a3704bd18890af970e4c1218dc10826091c3b28763071616742ca81eb0cf618b432886eb07f65f262fd8740af473704bd18e6d1d455e8e6e0832f0eae3c42a42c239108e4894a42821d1bc9521611c8243108e368c3b2829d290a39941528f2f0cf61b62a42c2431b8239b63a6874b1d2d368e9128da31c81370624494849b4739a49df8dc10e9a3a2c3ab8e77280214fc73897a30e79211e12182470ec2211cbe48e7b1cd21d4c74386550e9a3a2c3ab8e7726f639b494b863509e2108c28580431b455f2612382390486225c4518e00af8f184439c57c18cf21b62bdcc7650ec607ac20886570c595ede31c84f3095e1072765c29d0db1225615286931129228e3b285a7073e16742ca81eb1d96104c45186570df25ee2451d7b71c86228c74757b788261d942d38763073e16742ca81eb2f6e1be4316867b2f825f163a68ec6af834f7c3a68f2eaf6f194432a97b70cc61d4c73057b791621d4c7934ecbaf6e5f0476597c38cc2198c7254ecb91624dac75d86dd1d955f063b2876303d6104432b862d0cf25ee2bdfc74d1cc95ee6bdc97bd8eae1d2c75157b9af723a5c751937b0e8a3a82bdcc7532f725eee3a68f10af734dec3a68f32af6f5edc7488edf27be1d4c3ab8eab1dc64dec76957b7af6e3a743a98f2b2f723afc9bd87571e195ee631a8e251df15ede33093df0d0e18ccbdb88051c8d5ede4028e431cc21d5c9bd8e52909718d43198ec289bf12bc31d884b09bd5e661de9798813b01c404e57b584f24bb2bd9c069054602727f4c2791fd10276331809caf2b0f3c2d99794af63159c2d78d78af5f1b0437352dd879a175c96e56d58bae16ccb6a57ad907a2104460c7d9243620e4460922eab430d6cad057ab8bc20f840ed57a9807218ec2115375807219849ba936aaf470c8c9d14fb79f6e5e8c8e7846323bd5e8e2338479238d3ede7db8fad08be3e7a3fdd7a3238e467423591ce859f1fec16757a3af4646d422b91deaf4710ec22f97a2840300f417d8200a7bb00cc9ee57a7806e0232bd2c06301194c663379318af4746ac22c91c6884b011421257a191aa486c6785189a312480abcfc5591add572e1e785d92b963f9abb0d7612b19) (ReplayFast.packedGroup 6 0x131c35084f5818a4b5a279c4f309ea4c3a6e6c4150822105c2e485111b9a131c37f86a1018a1dc26e5c4130822371e23c84672325370e0238efa9b6f017c092847b011936b60308dac9a4f019401b8d269b5b00dc0474da98e2a54d26d0d5212d0502262588088807f18ec01f4d4d9a9a43b486f846121a535f6289955b0a2935a631e97b49a9b3534870846521a1353623b845f21a935262e185fa9a6318dc7124d2d808a108a688c5c72f3134361db924b19e133ee2ce85952f911106031844099f319cc37248bb80f64c92424c849084122c6331812f1175227e15288aa90932124bd2487b8e8a1d44780839f1dd9212e36e8e128e8701ac9be403f807e370a336c06527d519ae3b186811d49192e3a38e8688a7118c6fc4345a5f634642348ece81db049c546409381260d1411b823b03d603b432a8e011c161d4c6f64093812637d220fc039289103b63b2876308265282049c0ed0126114c688841f068a08ec6908661046e34343b187610c961d4c69696af0e320c54278937f19f1192e1a2823b012603b469082371a1a19546ed4453868a08ec04980ed1a4208dc68697b90d02376220fc3450476024c0768d210876227a076c345047603b420f84631de1107e1a2823b01da1d943b1841f0cb619ac3338f211e361cec11186d8883f0d1411d823701da3a64032841f0caa195c78f8eb70e9200e4325441f868a08ec11b80ed1d3201942298eb70072107c78f87490c973c84221851d2601107e01c834504761d943b187612d5e1c6410184f1011e1ec494797a9083e3c5c25586ca88a70d1411d82371d321d8c3b097b90d0236dc79040ed868a03b4bdc868108a61d4c3ab874d1e2236b47994453868a03b4bdc8681046e374475140ed88d219840328345046e192c2298e691d1e3a843a1820904064dac01c889911364a3c3da8d2b011a12ac08d8129024635240768d7c88a7114c33647438ec61d84b57466d8c963b0c234866100ca1d0c33693b88e87215c42a87b71136023c96388b1006a353475d8da90df30c5467b466d8a3a0d14234866d1b8e5f143b18681068e1d0a336c51d0ec621ec9ed8ec68c970d1411b84530ea63a3a229c46900ca4dd2221c76327b50e7e3b1884a868b0d146f2439799ee04fa1a2c39f112e489404984430c9634242298da11a5a1d143a88d311a3a0e5c191834526ce33ea1cbc763072e49a468a946d1a510e7e04984430c96114c33187650b4e0e7c2ce859503d619b468884110cae368469686330e8a1a1c69886f9113f4bec68c466d8126192c22986630cda34b43a88d1d0ec61d14698936b08b63454425c67f0a761ce2336cda10885192e2218da108a6192c91288970cda11a46e584530cda11a43259225112e198c2218da1109635a4743484b8886114c32588030f6a489444b866d08d2368442a93190a3a018c9ee8e3908a6212c229844306c6373c39e86330e8a3894780484b909638943198d6519ee3c9a425cef519ee3552336c64b244a225c229866308861d8c3b0884b1bbe19b432b84110eca169c1cf859d0b2a07ac44f86331dc63c3c37c874b1e65377e6d086631bbe11d49b54ddf9d861d447594da38c6a11d49d8484b8c96489444b88030f6a114c331844303d6368442584110cae368c44f4db58e8a43f26d1c0630c6218cc6d18e871dc63c9c23d93dd09024ed46b2489f913e11ec343489f8eca169c1cf859d0b2a3b3c77e86f925f9212e2218da10c96489444b84531096227c23d84751d5d192e03184530c96115423d84691cea4ddc9c38ef91d9e532c6c34da38c663bf2325c4430ec61d843368e0b08a6192c6f480631b96226c3da93870cc6088419187451b4636d26e5c84b113d36d63b18ec724d23afa6d0c7630ec219b2325c64b1bd11cce03f81128c97018c229866308864e1c3998ef9025e192c187830d1e5636d4319803511771a1c9ec97a48c97018c9c386570822198c11083230eca169c1cf859d0b2a07ac3258f2f0df23b7c04887af25e24e5498c464b80c64e1c3b187610e8a192a399c4532f72198c031822108861d8c3b086790e6622ec9ee8dcb1b4238e43a28dcf1bbe33dcb578d649bbf1d8c3b096af1e4d373e32b87650ec20c3c1018f271aca130c3654da188a6110c331806304425ee433c87331176372c44b92f11b41372ea6e8f009177198c3b187610f5e1ed4978889b26321a1c39786330cda3cca399d7b90cf219ec3b187611dce1d14771866d861e5aba325d6af1e5514fe33d8ed688a7110c1228e00888304bc22044438886024c12944438d1607ac3258ddd1b96373c39980930eca1d8cbdc862d08863aac01c845308de3b3a229ce710ec6114c72580631dce19b440187b5011a04bc7674443888600e422e853f11760e641c9834b0d2226d639689b491773a2c732866f11763cec15286df1e5d14fe3b184538e72062439d44438ec6391c33784431d8e1ce439d851d0a7e0c8c22993a327224ee2221ce470cde19b4401885500ca1cac22184631d5d372e6e58dcf0e66024c0f58d210c961a2cbdc8d110832377468a8d050eca1d8c3168ddf1a6237f4229853f0e7137f633780710ec61ce4a1c873a9bbf34141c983990e4a0cbc1a58ddf0d2226d26efcd1508ae34626eec7650ec6104cb244dad8cae1d8c3b08dac9bb71d4c6964dd98e9a34c26ebc5070902)) (q (ReplayFast.packedGroup 6 0x37066e08316a4831b34441920f0f0e0f3c4f152338b625d3a8ecc3bb2cc146c631a804524f91d660848758882b105450e5197818a04ea8adc4b1095e3f728a3c411221a28aa89ec0f5026d28865108a10a2470f2c1f9510da1825d5c87148918e5a224286cc093052541de06281c09a37346c11e940ea00f579c6d34fef876609ec0e24e6f9cde2212497c093073a0e2c14948e78b6a175496885ef06ea0f6c44288e71cde24ba7ebc5b507524b722f5c5eb2b593e2696c83f09ec35c244424f59815a04f279dc5b30b6228aa797c5d71265250601689409e570314bb94f218826178c0c195fd2e893c462dd870724813c3e0e187d9107a26a220ac5cd08293c1ead6955709fd3bee2e58eed8f1a1afcada4ee3a4c6488276fc6bf1c893b4e3c688649d9748cc75c4ebb879e3aea750c3b91d413b1e8578f5908d242d2762c45d1ec53afe7ac90ad08ba42ba75dc3a52cae596a75bc2d906b25aca759c72b24c2365a3e2c3ab0f893aae2f196f49d4f145c751871a9d4b02b40db4ea38822105c289c5cb0a25350e6a18e149d430b841b0831a9d3b56144e84e9985c20d841ee83489d2f0f0c35f87789d2b05ac748c7250aa13a0626a85ee9ce34b342f44415882a1044ae94e698c021e2c50e4dfd8b8e1d8420a84171bf939963958a369bfb06e47384df785b255326e8c5df0a99372e8a3910d04fa3fba68dc3df25f11fee3fd8df708be374468d8dca9bef10446e88413217d372e20984111b96465c23b91929b97119422f91a08ff7372c20984111cd237f41208e651d02448c3fd8dfd0dbe1b846fb91af115f1a4c4574e8f8b8e177c2fc4e819cd2115c86f4e7b84f21e5a738c5e10b5539b61f395f0915f199c4574e698826434a732d14b08ae44e2721c277202537f66fe919f08b647526fec46108ae46b26fbd1d908ae46c26f9d73b08ce11f423991969b9b11642328f8a9b97372c6e64def8822105cb534959819e25626f6c4711f31376e86190d308ba3d826e6c413082237347c48f9708ae3e826e6c41308223734231846f232937362098411233e11748dd4a458bae0f4c9534a1d805a29123acc3e703b902a620984110eb2376c6e680a91be6115c50e4ddb882637d422d84571a3638026e6cdcd0eb2105420b8dd10bea17dc2d54dd1882637b468d8d4c9b9b1d6420990dd1bb6116450e90f28eb31d6420984111be2433c85f8def08be3734861402d88223744860802d1ba2346c6fb845b21c137de6e8841321a1346e20990d121d61d6422e86df0dc243947af909d21c6091c120863b20f6423402280711a365ed26f6c46b08ae434a6e8c02d1bda376c20984110dbe1b846fb846f1bbe115c86b8f5d2136436431d824720ee011413c8dd12f6937de6f68413082242fc84c90c9218e118c33386931eb6090484588af80e20a9445793869bdb104c2088ded217e11848624ded88ae11b486a4ddb88261044867845721b9372e6e584130822373a6e8cec52779373e6e78f8508be3e1a6e7c46b08b23e526e5c4731b95292e1708a31877e55ea512d26d1b4d13e61b2973089e7079c0f487c6805b28c451084f314962894016876728d6292c30b862909f21c6487344f3805a13cc50ecdf71bf2373487544f3940213cc485c4130822373a279c4f3003600a473280eb146200b450e890b019e3f5a279c6290ece28c430b8719144a13cc38190ee946337445108a31140137465108dd1147d373e0568494944300b450085c11b9e376c51084112c0d376e5128ddb110a1f6490d8d17096a33c26edc02d140217046e7c5ef0ba2175c2e98413082e24ccb7a8a36944300b450085c1144228945008411110a376c50e857d1bd9294606794f4944b00b43ac4a218bde174420984170bde54742eb8a212dea24ba487c14d0f391d6620890c0805b28044878759005a10445128a51149637c48678def1b9b17dc2fa924294a300b43ac8a318af228fa512c7670c2e18a4278871908221c0c8654759805a155c2e087591c7222142bb8dcc8eb300b42e08a25110a22dc3ac8a30944b00b420887d92436345c67880c50d421324a888dce921f28040168ddf121e294451285c11462221490d8cf108221f6468b80c50d4213246e7c57d143928c62ab8dcd0ade28c2528c02d0af2399450e4a25949628942e48dce921f28046ed8885116e1d66487802d0aee1c0c01685570b82104c2088dcd1cd2294424b86850e561d626e6ce430bd9243e2bf802d8826104424a802d015a243a4d4c3cf07e1243e31487670c2e374438c8e650822243c4d489010e06377c86549a99ba2243c31487670c2e1c641db84110e06544c46683f71a2e04b489e84f322b5243e00d80291cca03ac208890b143a033c6ef8fd2805b10442098dfd092a1d9c30b802d0046006c31480291cd2292c6e68a231bbe02b448789a901d6033c05f87050e36401a734d66f015a26a2732c5c51b9d26a648780bf1351391e25990c69bfb10442ea8dfd110a1f6490d8ded1c72345c9178cf1018a1a8426487031439390e2e98a36949315845244dfd8b8217b46fe8567146138e61db87d924364a5468b4dfd9b9a104c20884951432135405689069bdb1f6490d8e810f39377e25884af25ad376e3ec921b0f3a13e49174dd18822105c2e18dd10a26376637f814d261d374620884172f39373e20a84112c06) (q (ReplayFast.packedGroup 6 0xe641c9936d06a637944fe83391c1d27f69b68dba86733824152833912e622be3468ddc888309e422044539c26006c6fa87650ec6092436f86e10d161a3431688af08a627f2457cd051a1234a44578d249413024c71982791e49281e33987388e13011494792b51a5a1c240ff44b5823e12d24f1c0930ec60e2c3b083990c8e3704aa249bd8ec21c74705899bab8a54c461a4933879a0ea42da81c50fb23d1498a492b89ca15b428848e79d26485c766481d80360a5c14980b9255d1fee00d83e304ba0b8491c9237037a5e04a99802f2de6589a328c395070e0c5a25ac2771039105e00d80dd2e25104e00d86511dd100c600d80310091104664a8c3b1d76335a203c6f32d010dde1bb8407201612bc8024407896612d48cf4377a3ae404c25891ae80530ddc1f8401b91ce28fc00d89e308263cbc0148417080e155c3fd892b0ace3a5450387d71422104446ec14d2405101e50487251266278c4738a3f133616d41e7828702d61cb420389a51379101e20b893313c6239c51f85b506f20f3c143801b1e5e17b444287d900ce4b3c28e84070752480c0e292db028200ec05a82a702ea2374a0a4a11882e00a44738a3f0ae205943fd8ea3144128264f183cf11ce28fc2da96f89337266c4738a3f13c626de1ae8e6e9267006c49949ad874a5e224d2c3652905105e4f188e7147e006c7978e652b1a236441c84171ade239c2b08a3e882f239c51f89e300520f3c504856b082e5be24bcc3552c41105e47389b6805b0534a31401b803600b451f857b1cd100b64f1802d075216d420b8d791106222c907884312f23a74737975d2cb60f940c083550e4a52744d6497993c6105c2da801b1af222143ec9203029a3a8c2b88a370ec206e400d85cb248617444f1841711d716d4314cd791106483cac744178aae1fec00d81b913c60ea40168561082e1d842e58def1d46490c38a814d0bc62694b439202882f104c20b8a571d562882312c8430c3f0ea4ad0461787ca0604054c3652939006e0548a3f0b6a3c8400d862507ca48ac0c0858f147e16d431289e3079e25e46bc888b108622143ec88830c3e18a439c83a91cde480c0e283f306aa05341a6949d036206b416b83852d7e160405688310efe09bc35e86bf11d5006e0548a3f0b6a3c844f1801b0c2e18a41e789790f261c64b7c91050e9239ba312c9e3079e25e431240a9a08200b46fe80a914214366395950aa14b15846b75091821257d242fc86b10bd41062bf8e6893c7006c4f1503f8e0616e4468500f8b6a35e2737c5b51cdd3cee1aa89a89d2b485490792011d2a5632753c37926a60a9c9674e818bc61d62737cd791116210c4d4c3a91351346e1db81c693a303d44e84a4986ea07124cac3dd132928ae820911b22c528761ef92749403280481f4a19a3f244b4152916494034464156916093f7159caff49db877656e200dc01b1439274684890a4936f16d451f49b58baa3a0220ace712b09006e00d84150d7e1e34373499586c252724bfd2e91109104630b862908223a9a4bcc567149125be0668fe292ab1584af5494da4f21584a9549498bae57aa448c7052f2d189644896f880e306ac0cf85508053104c20886910162125a00dc01b2f1e2872011d64528a5006e0118a3f13f6286420889490c4a468c20991bf13b627ec30f8629003609241b38fa50e7611744da90fc803710444a486252346253483d80450c86104c8df89db003600a403882411f4a453c22e806529b203c480740719292189420891a3129a41ec321841523ce104c8df912900e225548a782a5270e1ff495a948b201e4dcc15f897e92ab092c4a6c415129218948f38413237e10448d189db13f6185c00d8215048a08ec123914f077244a47d282a508ba4c744bc46258c4a185cb5186ca92931a844fd8023147e1054373878d1e7625543fd8557132a25bc2ea85e911062214907921b2a0249e44a6948d129126560118a3f0d421054373878d13f625543fd85571e76274451585d50bd2220c442920f2436540493c89b7291a26524e8c61713f61a8420a86e70d4e1e340118a3f12aa1fec2ab8f3b0baa17a4441920f2b0a274400d8029291a0854078907b01ae09e47f8495984fa09dc8a748eb92b223aa4fdc69113b7105431286170dd21b943c686ca92ab27ec4aa86a7142125063d3876e9217024c83d82791ce9008e3c88022920f0e7486c40239cd2008c014890712165414b2f8119080606ac09e490b9216171c30b84150b8a18944a0490792161714014801b01d6171c4ed8023005254140898edd120d276e20a86250c2e250636586e6921717fc2ef8a1d2b6e187c31487391122441a480c36924dd23e693192de882b105451f88e79cd215fc0548a00882b1b3448585b52e9e1b3420a890b1282239c47c85b513b6175496885ef06ea39ba47cc901246623e2473c6250c3e1b6447383e11282242c20a86250c2e52ac68d86dd2cba1b2a68dc029003603ac016914691cf250448584150d9a239a4a0c6cd121610549308f3b2482189430f801b00524b441ed89410db2042409d813d1a3603c2930d2410f1a242c87552418b6a242c2ea92410bdd492e1b4940e92171054312861f2496242c36c8a1902123d62485c4151216286650c84d11401242e92586cd121624cc1ed85b5259d242e2ab890aa497241c20a84d51431) (ReplayFast.packedGroup 6 0x49d2365c069270d196632c869b0e161b2a303c05f0c0d254e03f844c928f4ddc98994e0824b43a481781251ed10c9e0a1832705be1f3c0ba49418b5e17b2483c8d511b21f643f589069217230c466921507ee241e0e881fd8f3a07f468b48bf82f6061420b48b588c6537200dc01b243d22be00d977c911f006c760487b80365c7a423c01b26051ca600d8f148e23006c791418b8036062a14dc01b0535043600d810c8d5b006c78946ab80363bda335c01b1e61197e00d8d768cb7006c77446598036251a31fc01b2b2d18be00d8e3e8327006c0c9462d80364a922cec01b0d5514fe00d95e4890f006c356445380365802220c01b2af1107600d9322880b006c388439f803610121a2c01b0c5900be00d802e85fb01e4a0442219b9e11cc6e3406b80d6088204bc5b30baa2502035c2fd012e1a14035809304a90bf6709806b05fa025c049838b07260e641a283fb0e82069c18b857b13790d169558df508c237e218fc5b92b350bfe026843285fb088404b806b05fa1d8c2ce85a3117e18fa17ed2ab044301ac04980970d0a093210ed4f10a9902762bd9310812f380404b809c81db006cb859694813b01ac346801b0eca1d8cb8594b2812f38040358e1301260e2c1c9839907f6025c18c89e319f5025e7008e1300d6025c00d87630eca265cb4a40978ec61d841779545012e069c1c9838b07f633ea04bc093012e387471b82fd1b39025e97b82fb05fe369203bc0632f4d01ae6f48e130ec616741c985950ec2168c18f8345009a01ac3279575034a06ac2fd85150e36482c3a04073a9764ae4a67406b868a01cc11e806a80e716741c996ba80d703b410e831f083a11041ce839300d60a7415e82bb0d9a03d4a65807304f23c5c76d8e5b0c6e0272039d21315c501ae10e831f068a107403980ed009a110404b8077090e114c03582a324e22d8413c8eda80d7049c72b8e4b00d618ba04bc5a70b2a0e7c2658221173a38146fc84b31a7901de6c88279173d01ce076821d068a107403b8073012e35c424381271585121e7788e4f0c6e5eca076c21d063e0d14220839d0726121c03b807900e6196415d80950cb60a8c5b280ed0a7d196e32d8d8c890f08741a281ab090d196e6c384611b05196672b8e4b08c2393a243cd4d08a7500c372439f8b3a0e4c099839e868b0c7c10e8e130126114c32c8487068a41ec7158e2f1a02388c23d86311c4a1b9444b824f25e21d0c32d8d74868b024c32f8345049e19ac44c8897256a4bc443b8001006e4df468a466b8cd63b3c384c661299919ae69894cd0e5219ac773465f9de23c5c6908ed7025e18f42318d26890f196422093b50dba197c7788d211ab63b5c2438f1a8cbf0d145cf4659812619649da86dd0cbe41ec6808e231a82121c719465f84ee356c6aa8cf31ac6354232cc0930a7e1964097865f1c5e3c5c6f58eda8cbf1964097809304f238ac711847b0c6234e4712465b8eca19f415b86d88cb3024c68082791a49114e10e84528a7f242c77a4453a556024c12742218126114c1108e2e88a709e413b8d5e8883024c1ce838b05224ed4483431f843a380418f8e1301261d943b0845320f63abc02286430dba3be432e853f08824f7c8d8889909564a3c95a86cb1a5a07fc32684f12b8a3bf2220c4411d5d14fe049907b1d5e01141358877256a226422093de88a70c7c7098df10dba382420e865d08da18d43b28761236253342558899256a1e5c13586cb0c9a382c3b08709197910760498de0873f5aec99d431f9be216542d384c5043a024c18f841d0cb20e7c229853f20f63bf419c887b108d14fe00d845301261d943b184af08da0ce44fb86e51c6e18b433c87451c75114e00d8093073a0e2c14987650ec638ac7788279095e2e744ab84570dca14fc316439f803616542d384c501260e741c582930eca1d8c32d862d073e38ac7788279095e255a1cfc1ed0cbe198c1cf8e4f095e27da20ec21d063e16542d384c501260e741c5829308a6107432f8663073e223c2578b9d04f238ec3358e16911f3c043358e4e873f11b44238d6d073e3c02229c6ff01260e741c58293043a0d542ce83931c563bc413c84af173a115c23586e50ebe3b5c36694cb116a0774907922115c9107620e846d088335b423a81ab1a31107631d8093067241ec25780930ec21a1c93e889900864a3c6ce841d062213c438e43398c76011413c962a863f024c3b08ef51c5e3c5c022864308da0ce4220936b11324a3c95a8d2d03fe13c418f44418cbe198c87e866b1cb50ce600d8f1701261d943b186591e4e0ce432d86630c5a07b472d4339812638bc321804526d6226494792b51a5a1c1c0ff421d847e0872110c27b1a81087670984530dbe0ce4049839d07160e4c12486e1057a0a4c10e82211a523c3477c8a0908f2254c45742218126223c1108e271ca634742208f08911f024c83d8e4f111e3bd2110c093044234146808d25111f0a9413c8943115d08860498479025e088472d8e2f0c970a943348063292a5e9a110c8af0126254c4bb8279054a385a10ec249012639dc7208e751c363a0c6848e7f0cd2018c23c80370d2618f4a4c8d7b00fe231c10e93d31d16192c39681e5044226cc3fe8727111d192e3b1876106c65514325421d8126386c01b80630b3a168c2a7821d0646576c0474339873a0e4c1cf82bd1bd2)))) (q (q (ReplayFast.packedGroup 6 0xf741f089151232045c49086210c3218ac39d871b0e5a459208bc2c90116238a087c04907c2043cb51893c821f022c313804907be008401383e1021e0f740b7894b11e60b2408b416f8c5601241ee86210e761774045862707be008401383e1021e0f1c1f481ed127623bc474872d06b20b64b4f88d510561e2419f833d0d9a05bc1698a00927718ac02483dd0c421cec31385a32d461864315896d0e361cb416491648c4f01241ef96a31315022e055808a8b4f1b3451582a7054a40d22d1c6ff00920e0c2d385a3128a1c1c4b185cb0f1a1dea2d1c5a700921bfc68883df07ba0f841e383830b461e343bd85ad0b961754313898d133e1cb42b396f88c4f0eb43838981080226fa2d1c93b1392261c2d189a68b4f01241ef83dd07c235dc2d386270d420f741f08d9d1b4a1774bd095008c4f0f841ee83df1322264c21185a70c4e35c46c38da58e0a2632313c6270c421e4436c86e69b3b1c1448e4d878b6635962b595fe932334e42e485c31ae226444d589cd13161754506c3ad0801264631586210e7626424c9cd390dfe264c2138ea90afa5e6a4c9c62b0c421cec2d3899193221a9c87e87050e5a26324c8c7051325169e4d5893d139a262c2d1c3ad0bba100612c9332809301243b08a410092482c30c862b0ec21c6c4c8838b080228346b2870507f6361c2d983b51a7201ac2d385950b4617546d297111b3a4b826d2c705076a1d8469c806b0b4e16546d286a71d52264a6d2c7050ede230c907950106ce26326cec1ed03de1a84b8886dd0ede130c15e88c30a2225c4907856f28be26826b2c06b08aa1d840f681eb1c6e3984743827704f2359479397110dc212ac2618f1f1d86198c8d84d878c3218ac3b0871b0c4235c41b3873b13921cb47994a0d80920e2c3c884009323482c30c862b00921d8438d8d771e6e1e4490580490ec225b4035894512d216cc2ea869124f2599c4618367241e54044a5427d8e5a2732024c01903de00840f8802704fa0ef41d080492f1e03c2400c5ed251a5dca13ec37307f609f41dc894512da599c0f681ef03e2100c93786df12d2493415e88c30baa250c90783d92b0a1e14ae7894a84fb0fec0458d870772283431596672a8a1a4493781eb0b8209f44d389910ad617546ad85ed251a345a13ec01903d6009c41780e904fa34f40668800941b599c348926f141a29642b585d52bd602ac488427d9b3a09f413d91109b3b3fac13c8ff49aa3459c13c91169a7335443828d389b23042415d4d878006496404583b906e607b400c81ef0c5607ac01396670806361caa286e101d204cc85190b720fe423c87d82bb20560bec15189709b1b031409f408b83da07ac0454d8788061b8431581eb1fba42dc83f8d5f2a8a251417d90fa9b07044476e4d7583de07c41dd973f2e6a0e826b8c9a70e0a296269ec9110e0a23ba69dc6c907865cfa110c2211bb527d62e29538909b05acb14482f81565c2a285c5d92b1a257c46a435f82d6511a0e5c7c713e9031e0f681f103d60dac1af86ff0a16031c1a481cb03320c723e0c2791f9d072e1b5882f018e07c40f6834b1ae2142c0438945039657f49fe41cb8396046c9b041cb923a07c44b88d8704b20f5c164813103961f02063c82f0a16021c1af86ff06d635c40f583dd07ca0f8cbad898f123a361c4b88945059a031c766482f86be0dac6b8811b003207ac01380e910033f2c17d8fd08a170dacb85442393221c14506435f9ae20d7c1ee83e507c6046cb4781ed0032009c0748fcd1f86360c7e7435f9b1a0dac6b8811b0c3207b400c81ef0c5607c40f5802706460d2c1a480e91a7a3f2c7e68d3b1fa24fc4278835f0a16141c7e28fd31f8e190c07e87ef0fee489442693a308463f5422a93d286bf35c408d8019004e36340748d3b03de18ac30c8d3d06460dac0f881ed06960d249f88fd11f9a07ac7e58fd91b223f1417c818923fe06dc1a88fd527461ff440092b5105e37fc6ba835e9b2313c42878fd3033201143218f3d08e638c49d84d8d9ae2046c00c802701d23f7a6c3c91d01ee25c26c1d719054625d26bdd2b30aa135de4a2870512d935d61668fce9ae303344ae4d6dae020fd26b0c1ed03de599c36d82bc9abf356c83f82772145356e13e827b20e5355634896669aa326ac3838a4c9a830e0c1a44d398e06267a696c1810e720d4a694c0a5040a092a38ac71528f1349e11192c2958f02fc5634d219b9a3e123f3c2c10fce043200ec01d002603aa68ec3e12b652b0656081ce946f00740098a369a330b841b2831a9a2b16fc06794c69a1342ec859874b2169162e25b858b09f934161e582c72d8134061e682cb230a4c6a67dc3e723f91ac61e683a911aa236446d87d90fd6210c0e28d13023e0fca132c2650d6108c611882be99e70f9c08481d694af15a420d85b70a0528fe1d2949e918b0b1c46244b98b6e106c25c48d18e0e234251bc5e1053604140ec4a218c8e4a5a508d551240a26a2141c0cd050657da504c3ab2ad20fca4fec3a9019a4e9cbb949f78baa16bc3d395248827097495182bb24ae104c14849e387523c3a4dec14d0fb21e724d9c2cd1fcd265e3ec921b247525de1e796f8909316ec0ab8f0685130a2414583a08137029c04d802e89b3118426c930526f919e601c846f1091013e05c804f00350e7e33c92910d360e7a4abc25d1ac2) (q (ReplayFast.packedGroup 6 0x7ac47a829913e224f414a9209018a263c4a1c5c12c2a345a49ec8f503de07ac35086c113b22454a9e8290922b0a644f885bd074659ac3b7484b821e07b450e8d39109624ba43ac5a3124a21d44f881ed03d6257c46a87e512d121d60f589348147043c0f580a30b4624d41e7887512170d544174875875207ac1f8883d12be242c49e80ab117913de1d2833e88470064010802b004e531c6bb85b51445028e0f681ef0c5607c40f58935022e21d436089572e7e48241c184f726c25a6405196671aaa1b7caa28dbb230646446b88d3d09ae108a051c4f7022e0fa4310861903da008431581eb0f261c6caf89085212a415494f819b034a06a486e90611ed643cc01b80a290eb07ac49a861903da07bc315953d052a0a441c183bf057a4d8427b86dd0db621d412781a50e36415243ac3e71ac10cfe69f8eb8821f360c08788748553344c1539220821f01244a7836b06e2252c19f8945021e01244a795a11076483c90a82d91b0624541548942922b07b42d18914821f01244a7810f11d121d6310862b105e23a4063873b10ea252a6c1c049129e0d541ad894b018e20bc4744d2f807a34bc9764d118afe4caa4e8c9d11a2124564b489149aef16fca634d759aea01226b6c35b1119277e1ab82d92d5926e635f973e934f0ea41e685d71fae0fcc090921893430ea4bac495d859a50ca49ac3c31dbd0a6608d8019004e24d44d389a10532031c51d89df12ba26e41e48d3b8b6a27f214cc1ef03d60f0c35f82989a730f7c6ba4d11a03a40b4152901e94b30ea48c44a4d8b6a531a508c5b50fbd26f61d78d06935716ec468c15711a126863c589a10b8e046c01080270bfe17846c149a7934207bc0f583bd052201224d0c11b133f0064013893581d234ec075492b875216fc0e1491d8b8e4caa485c11714b1237e27b898e8f13349c50883b9129d13de08b89a709ee26343aec61f0e43561c41d44f7822e269c0f681f109ee0f940c083530e4a4ff439086279076483cbae44f78c4e13c408b89a713561d742da8789022e269c31384f113561d746ce85d7079a16d446f83a903c234446e094c723124d4c6b6814100ce13da3c4c7490eaa25da3aec5b511be0ea40f0930f1302230c46688cf242a20e442197872b4226844c68721123a0f342eb81d12402019c0a0890a8e4307b40f883e5032a3cec1a44627822e189c4d389ab133e159cbca4627805600640b48d390c3218ac390905106ba0ea452683cf12e5142e37f8626822f142c08b837106aa4d7469c83a90eba29344b983c7079a57c449a475d87521d744d595ad2d221f641bd94b68ebb0ea44b9966f078e0f34af8891c822f186431587890e36142c1e7875d137a3704495922f261e23340a683f7243a345c0628d772cde366408b882f11dd36660f781eb05220e0caf8882f26c225c46cc891c9aef0d744cf492b8a161e243ae89bd0c3218ac38d85df003207ac69c85c309ca24ac90e814d0f3a1f844678cf10d42371c6bb82952e7e0e241c593b30e4610d26e3c2cd105e34f26e0c5c1075207ac1f889731a1a531c41e827b12be35da6ddc35d06b626324dec9ab06ba0f3c2ba85df075226f41f8475d879e15d42ef83a90eba26ac1ae83ed137b20ec41e87d92b5a29342e184e5265636ac49e475d879e170430c862b0e360ea41f98fed107a34e43ec875c8f13142c1d481ed14560e0cb9895f10f1237044de8dbb127926f66e081ed0a1628ac1c197312be21e240f589bc9b83142c51583832be20efc51981ed14560e0cb9883bf0aea177c3108619003218ac0f580270e7657249ae85910b8a1c642a780f1063a066409f49bd8b820ea41f989bd1fd936ee1f9883b04fa4b9a6d2c1ef03e2381c70483a09b230314a7e4d8792be1f92693c3bf1421294e1b18d26937b1bfc41e89bd063928ce9b09718942307c40f583198632376418b450b8a160f3c31586210e7207b40f88a1106aa0d741a7834b02d60e0c1f28a2b123a2684aa89211288d28ae0f881eb145528461e78a331422294a519c3cf075207ac2e089c112e6278c37f8705029a26841b2831c93830f3c508450b8c56188439c83cf0a1626a441d920f1465142e1e781eb06b627344e0872b2aa2572c28588d512961f6484182771a2d356e2e1857b265528ceaa88a329aa317149954d3f9076485490789689a23175c5604a2b862e0594a5a4a198b6628061d5835d1d9649e24dfd28b2f0d264e2b986009323357c7ee87c19ab61f047e549818b6621ba4b9cebd07e125b61d488bc92d3344c9f1922092c725a416389869277159c4a048bd8bae16d41f894c71076031490a8d3f03a120ae90d95bc8f130f341e489208ed716cc2f6475d8f3a189e0a6921c8b4707b40f783e71b210cfe1d283a712890b4eaf184ca82df16cc7f64117ab5a36044a2410f859a2572045c3f1117a1d72024c08b06de07ac0248383011607c418b83190c3218acad281650e31022e02483dd07be0b4c4b9894b022e043c3b385a30c3218ac38d833f0f2227240b788c3242a3b3404588f2867f0ed40f681eb22ce44bc6a882a51dc61daa169c10f0ece168c02483df07ba188430c862b0e761c6c169897106b21cb48c783f923f50b4e30c862b021e1d9c38d85a3009218ac1ee86210e7607b439691fb14320fe436f966682df16ccbba4117821e1d9c2d1804907be) (ReplayFast.packedGroup 6 0x43f46b492b5113201dc7b481230c9501de00290f7047a42ec2a28661299a119403b464b800a43dc28d908320a601046b487f70f6a01d48498607113a37ac23e905f21b636fc878448b8a36420c03a9093000a43dc829804109160a9c880867d053a18dc32793b51fc2047c05a94bb04ee34bc3fb84ab0f6a10d4009804d25523da412a889d0682417a25acd6904f21fc2245c075212612d47f0848b0a8b4aac86d448ba76a43f46b4848b0fdd146e00290f720a6151401a8f690472146a2a2c5451ed208e42a28f69000a43dc28dd09326ee200c42a851b000a43dc12190bb0c96260c24288a28c9742ec00290f70ea6440c9bd81b08a8b001487b89472126151432590db090208dc33cc97b21e1192ea7087af09174bc42454545a9c21ebc978894721264aac28dd0db09171d0c87441f9848a42ea002d053000a420c11d90932152091c7b4803521d204bc2a28a1c800b43a48298343212642a40208649091643c424682411ed204bc11f90bb05f2146c2838431086e12ac0298fe104ee07e43f987f70f76001228dd0531ed2440c71e8065035a4db486d448b8686424c24582411ed1122e2ab8087047e06da1a1c075215101de878937b0ea6440a03ac48b219a192c7b4807721b6146c8178343220243a439f90f703e6085c03a898b08ee43c228dc64b1ed201dc86d848b219a1cfc87b90e9090a0a8c9bb84b5024e1ffc7f0881b276a0b4413c90fc891743a428d902f0c963da403b90db0cf24404a6584550916022487b8fe10cc64c2233cc51b205e192c7b4807721b619a433c80891fc24c2487b848b137119e603b90db0c963da403c845508da1fe487b451b8c963da403b90db00f243a4267851b21ed192e51190cd041a289c87b8a23219a190c874812f0c9619e488084af13b1289e51190cd0c8600dc23a8d38944700dc031807721b6289c87b86370cc6288c9c39377220240bca6584551a71288e01b87fd244a4ad451194bb1ad211547f093b521f9289e01b806300ee436c2418a27148240bc15186070f621ebc95a92251ad2087c87e8605276a522c7f04a4180ee436ca6590e90c964402513c07721b6120c324867500c6289c81794cb21d244040978479270e43c44018dc52dc61ed4829889d20bd289e51390f108f243a2513c12300ee436c24186490cea00dc6e296e320a6417c44e87b10a8a4ad450a9100841b11bc874407780ee08347b4846321d1083603b820d219a115c874420d944e192403b8455009a10dc27890e908be43c40d0937b273e417c8819053008205043e5407780ee08347b44077a1d200dc5138805025e440403b87b1256a2852513d0f70c6e289c5208f69006e34e645890e89483289c106c20d21d1289e87b846121d1288e31b88970d0d19be91293b726ee40ba106c66f24e240bc51190f70c6e38941068897276e3f82511c805143b440436f9106942b35a44ecc6db21f926e69e789d9034243c41248199137242ea4ecd0db0492417c98590ba937351bc829498b83e6085c39f90f70c6e22cc126819f00da417a325c12f0c951b2e32e812f08f62852146c239051a42a484993730d9640ba4c3c7532175260e3ab90f092f71d5c85d496b8b361664970896b254125c6009844c917316cc38288b924f125661b4873c928b142475841bb83761104bc049438aea069ca2d873888270f8c12e82bb045a1d841e18413088206ecb12441387861d841f1825d2f024b14209493d87524b6a48cc3a903c124564ac8ff08a5f176429746fd874a1bf2144c09305111c562b8871492171754ac748ef82ae3c42347c4671b9908063208200873b1a3c1ce48ed878236a23a1c4610e852386323934483a717740e942a1871e0a8243ac6b51d11197e724865e8dfb0d5cb07430b82c20c2a335c3a51ef909a61e18268873b0dc479442d586e24fd2150c39d0cd50a461ee8d58851f0ba437e41efab06220a0f0cf890bd9043e1e186c92a4d028e1e189b880570394a274021821e00841dd973f0d7e29040f781eb07760a44062973f0d424b5a010c0a3021e07bc0f580212e7e0a5490483c3018a237c015894313e100ae46f80c5022e00ac16583cb03c20394485842283c324442e0835d298d00ae4a1898a8043028c08781e100560e0c1e381ef03d60a4406286a10d7e1b04010828f131625ec1d585bd0ede233c42183f106aa0d745158970851f0b2c48888ff075616f43b788cf10860fc41aa835d145623ba010c021121635da015c6a1000607bc0f881eb053e1b040158021022e16fc147898b130e4b5c4af80c5110a0a441df88df14325e1c48c95f113050a3e16a828f2bad00ae35081f103de000c14f86c105420b2c0158910854307c40f78003053e21d44bd429f8ec25a6a015c3cb0d7e0ea435081ed03d633c468688c3119a0d541fb8d270f3a237c17882f910620a7c150910b0dba4422010c117003200840158027144e25ec51183cb121638d243ac98b11da212e06792d684330d5474241e18d42043c0f080c50d7e086216ac6a1000649640f68de51c260a9436e8da484334b5c4f841e1821e07bc0f58291021e1a841e189f125ae028c1df898f19e223341fb879d0d82276406589150c32053c01d89750c561c6c38288f511c207b40f081eb05aa20bc055824f10320dac3708799135e086489740a3821e028c425887503de))) (q (ReplayFast.packedGroup 6 0x3da401c803321ee18d49ef8607220240bca6590db1c4a43a2000c001212600fc86d90a9006643dc3308005219a08e4841833921fa08f485d87532206441c3b9805f1132151202fd28f256a378c2d28797095613c41359384807f000403a403785ce56ea000d0a90002436c874803321ee198c00290cd0c6a389444b8e210cde3f82000d0a9006e00048174037800a433401990f7099e43a2000c343210600dc87e90a9006643dc3318005219a18d4a65910111664f7c000889724fa4894255828d1fc2388487440378686420c0f5803321ee198c00290cd0c6a1a1c44c8897251e489401f8fe1048642a485d9377277e40bc82f804f0342414c42290f08067017c7b48033006e424a02fc0332126122c0fc80332126018c00290cd007201949b4805e80cb001410690cc80bf00cc8498063000a433401c93d700be420c019909300c60014866803900ee436c044905f26da43c42a990e92206023c302863b043e019487e408f800a43342108de7095e12c482990fd0df23f82044c033212600148668039290e1824334842122021b6c87e84af21d101de019909300c60014866803910a200cc8f8909280cb00cc84986db297a42a202fc0770067001486682411ed2083400290cd04823da401c90a90476420c01987b1256a35a402f403380ca414c00290cd04823da401c90a90476420c0f686071b5a40bc82f804f006643a2032c005219a09047b4823f217608ec84190e900ca11bc2cf4065a1d23da409790a880bf43f43709106806702247f04005800a3da401990f700be0904849405f806643dc0028f69006f091c245403382b200140588f68800b017c87b806520be001486d808325750016002805f21ee00dc84182452176383402b806520be08ec849806303ca051c9cf90f103d60534707840b08ce023c817807b009e006c7f080b3018200cc963879b2ca253943d887af0a3a147c3dc922527460c8c1958325032e05140ea9349297212ac874812b01b20ecc12c8380811f00dc841805f21ee001411d9093273e43c423390a910fe048ca6b880280cb001402f90f7273e00dc8418245010e05ac0da403780be43dc01b90db294a01da01bc00500be43dc9cf90f108ce019401b809120be023c3d887af256a4bc49f486672202285485440918686424c0f6800500be43dc9cf90f108ce02442558037010e015c0a38081005e363c05987b10f661ee442d90e90622049426d431183da013c8548fe11e82529a048c077000a017c87b939f21e2015ca4990db1102440c048823f2175024632080371b1e0beca62405f8622424c87480910622424c02f90db1ac642a2188c1590986109c1c887af244a22ac14e8311010e001402b834321060c346d890a92aca4ddc0b496c327ee40ba261c0051102440c3a890f10a1252e4245c34321050e460ac84552152537487440918122420a188c3110d0a021c129431181221a140438254812342a402f90db000a08dc85d80911fc200cc094888921fa1d4c881860b1101024686d89830cc2056422a8005128a43a487e86451169017e854815921d2017c880865d090243c422a8005025e02443ab87510f6a42ec881910711360c44287871d0d0e1dcc31890fc80bf056424090f1000a0e44287805e8723056424090f100be122c85d90a902b2115400280571c1a194c44084ab072243f432d84c31b2a12ec37a8fe11ba6417c03094d32106182e3608cf4872318c411b9083006e0e4225ac0370969122e32c8159800a507c881875302b242ea1c8cd6904f21fcc95a88a111321aa4305868682b30014a0f910303521d4487840778686424a002c005215101d69559092806b00ec0ac4005800a43dc01a807726f6440c03a90830486261a03bc005006a01d484182430cf243da02fc751220500d600290f720a63da401a805f00ee436c1c8847b21d10e467b4909300c643dc87488b1025e18c404690fd0f5e489444f88ab22020a7433d869a80ef3da402f9093000a43dc829803508d243a440288b1220218c424590fc80bf001487b9053006a0e4487e805f21b6222409790e880bf001487b8633220219741c890fd0c62017c81786830c961a1c874889b0f6a01da319c39121fa001487b80752106017c8179053046e42ec31990db2996196624089828c6711a433086450cd90e461c8851ba202122e36e91068723001487b9053006a01d4841865d07221ed444d90e908f604bc6e4868721b618cc881823721761d5c6eb90f08723001487b90e900ef11eca6e407580be40bc00290f720a6010403a8637212601dc7b4870921fa193c2458899256a52ec43b83911fc209ac88184c31d62196487486cb2201122e7b490f70916146c86d448b80ea424c87b86830c96122c34182b70d371a6c36c47099ed201d484990f7008207cc6b487f7256a1ed444c851b21b61a0c32594cd1b5a197482f91011ace5352325c4550641146e234870880ef01d484990f700ee4ad444c851b21b6151669890e88a3701f4a394077a97621dc6b48fe104d643f4261937280bf001487b851b210618dc03b805f1ed2121486d90e90e864e24712405f80ee115428d908300ea424c00290f720a6010402f81230c0e534c32587b10f6a3f8487e92b51136193c2618eb110ee0e4413591030cb2122e880865d299901de28d908300ea424c82980410916) (q (ReplayFast.packedGroup 6 0x19162bc85a48c83554449c46358c6a14ac31fc197124d18d62958d1d126118ce0c189ea8c63102420693d50b7e2942317c5f3018d14c6207840b0e5614c2295c52b0afe5552302c40f081a1812316c8d52aa118ae3818fec8c4348543f5883b11b23ae43a7958c8c17230ca88452b8a56290c2ee840f081a170440f880711862354305922e8c3302b40d7460b8e8e365a304c3ab081e103440f883b11863ae43aa886e8c0b50940e7452b8a56290a2a2c40f081a16343f687e103a204840e2452b8a5615142ce8605145d181e05681b28c0b14ac2ded35d1469168e25281ec8a8b15fc2a285a30b4b1e4430045a3a6ba27aa2a2c59f0a8a1e444f345458bba15122cfc57f0c011676204840f0e0616e497a8d1e8aa705340d744538aa6114a220c807088115162dc85448a57176c207840b0e5614ac2a9d28711ae56022a2c409081e103438195071065110643884408a7f178caa041cb879e09641d381ca8a3f09741c282e70526495c028802e8a375bac66d42a9a42a483c15445098702133e94689bc8987080ca1b448b8b7a26d2243c40d081e201a12dc1e704de096a229c5850b061106395852a88471724987922f029a2334a649428884342b485a845b215d107e03f88c682575cbc48a4125824a04aa20bc5b32a325612209c3dd1b12574411183950e4a1e0415e4405879e0eacbca85b307e21d3c3aa950f2eb90fe62ea85ee873f0604afa81ad020204140f643918d824a0a1c0c5b113690d165638c3286870c7412381b6858b0e34162421b854601a410d40198032104a0ddc0190375013e00c804e8673006451b409b8032026a19ac019117d0cae00c839e864b00643fd43118032207214dc019082d006e00c801a85330064457428d803221ea13ec0190e21062e00c818a84e7006414d410d80320432136c0190cbd083600c863e83f3006431741938032064a0f6c0190c5907ae00c859c83cb006429f41598032121a0a2c01908a5048e00c8440822f006443e40c780321012051c019068900be00c802e812301b49d5404982ca15f4013d1870b424a82010c5cd2cb100660f681eb003201241dd826b2e7e00846f490ab1aea0fe4370824c8033006401381170f1607e2013c01903ca07ac4f883b7004e031468b87e1119e4934917951311be1bfc4f2837128c1009e4f881eb004e0dc43c4882f0f823c1447a402793e2186431581eb131e1c6c38290a721023f7c13b802080330064063802713da24942eb809106aa0dac1b889af131e0b6475b969113d227942b88123053223d405580a303d607b41278159213d028e0f581ed049e028c4f6814520fa05662b5869113a905164a783af04da4cca091c98f075e186431581eb13e21c6c92687051186429c840883104da0082048c9ed03da07ac125882f016223d44ea829909ae15ac4f895e90be2253c4af8884804f006406381ed03d60244126824b105e02c4013812302b24f32091c3a91222243447188fb0b8228642eb856b11be4b6c5158d27070628ca013c1eb0532028c4cf88e90f8207e401386e11fb9024651d83a901220d5439083f081230dc41b58355124227244c68a19139a0a6447980ab12d9006606381230c4218ac0a2873b0002024405180190e5a252a00cc1f9075207b40f58027041a0064839908721460fcc139883b107a20c43ec83352ee616d44e44019804e028c1468018804f0a640f580c501ae357c35e95d711fd006600c81eb004e09f47e5428d83f2028c00c802704ee09e41068fdd04fb03a441785a306aa29344b1420d8d7a1b8421183552ccd07e6051801903d6009c8559085004209dc13c8fe321fe1af4078409183d61e4c04890ab210a008413b827925ad048e4f685b5024507c639780008247048c4f48561028a57fc4d741238c4218acafe8123135d07960518049053223d4417836b135e0dc44c782d901560d542e3813d2b9203d44f4955f032e24920eac57b1a91031e0f280c7079e01240ea40c78092031c1e788f507b60f6449285a312e907960f883cf03ca0f544d783db07b22494b4c897483cb0f1c1dd925a83ab0f544d741978bc24d420acc2cd0041051631081ed0c5607c41f295f11a5904ae8ad8fd2824b44348ad8e4680c7483c90a85dd00c6073a091c73b01b31cb400040918c4218ac39d827d0001023e3958000811b347c461920f2b250226a87958080ef0d743e240758b662822031d5711b2d0186272856d0a9d017e1038e44807f17343bf40338ae64d6a002c067016a50aa000c03321ee0014866800108da43a2000d0a900be424c01f8f69000a433401c806311361ed4303902f00fa000401990e9092e1274097868300c10196028932880c7018c87e803321ee001486693df0a35018e03190f100be424c01990f7000a43349ef91010cfa00fc7b480390c6a1a1c33090db010a43a420f812f109e1edc030c08d00c24a7c29e905e80c700cc002803f0002155c24e405f807e3da400290cd007200cc87b86351a7100fe0588001a20e00047b48005219a00cc87b8039007e4a3c69590e909623f84a2490fd0956368c31a806322021974343889b0f6a36dc81780b900be420c0288a7880bf4ad400290cd006643dc31a81ff0e0e440c3b9805e80c7001486680011ed200e401f928f006643dc87494490dba43f201fd0a911321ec400290cd0002) (ReplayFast.packedGroup 6 0x197c2de85cb0cb24f242ab858d0fc21c544cc97852b0a05344dd83691a9517f632f85bd0b96196401685b5081e10342ea93c90aae16343f0960b110a23542fe8daf0e2a247c2b595852f0a24a4491814d25120da4752892d070223922fec02d0b6a103c206960b110a5e1c51a45bd8cbe196401685d50b6a103c206960b110a17bc9e48557101223342c687e10cf219f46d785bd076e17f468b922f0ede4a540a680c50dfe1a84bb2911f2f0e287a33ec65f005a17542da840f081a582c44285ef101223342c687e1279224fc2b583b70bfa345c91792951252053437f8e9b125919e601685d50b6a103c206960b1012233446a93c91b2e290c337c747245d197e01685d5081e1034b058885127628ba32cc9e1005a17542da840f081a582c9e4883d11aa0ea41e7975d0e9e0fc22c6c02d0b6a103c20685d50b19192e35e94068bfb103c20685fc805b00b451e4641875205c42ed8ac08c7f0f2cb3a46358e8e1db2318c0a52c66026401744e98b3213a40b1810d03b918261d295a08b7b158452a45a5815a04fa23fc40f081a54241ed847e8a631e7c27e827303ad13f60828101005d13d61f3810d03ad114e08295ee888316cc4df927888171b24929850f28f500b601685bb0b4900b601684fd088218242e089f30c7e102c01684f513ae158c22944418a6213f431a840b0c82158c22085bd08a624b22dec4f509fa14c4318978f0b79190627a84fd0a6218c431a89f92f1e283a318c5d9081e10342e08441100e158c46a86308b7b13f427a840b141e24fc2b18453088114c627e97ab02d614c42d68d5689fb13f42de8a468c6b16fc2d2c5a50c1213d4207840d0bb2110429888070ac605ac46a97ab0c635604494460989fa00b427a89d713d6158c2204531881e10342ec88730a611106207840b081a176422045a589fa28d22a9c5df0b8e17fa27ec5750aa512de25b885f09f9154e2d2802d0bbe0ce44f985fb005a13d44eb85c30aa6279a302c4a3014517f63ce85c12885154e2b48658890f171c3c785fc805b00b42a983cf090e28d22cec5c52b8d00b62ef85752afa00b450b455389ea27fa285d21b0fb21e74285922e80c3177c030452b80a648a223fc6050a4a365a043c44b089a18440098434805b021c23f802c890f158c31a447f8b7e1034207848708fe202446c83cf0a564d74320452b8b7e1034207858d0fc2202442083cf135218144958355281511fe2ee89308813153433f8320810f178401684871a9100b624384f5005a178423f8087067214aa043c087145d0ce62e3864a810f11fc204878b005a121c995847f005a178424384f50b2216742a9865f0672021c52a4409890e12ac27a84088aa7154c48944098812102c8da91cf086610c4009947e88ff28bc27a856913fd021e9ac8183280a1532016c087005a24dc24384f5140a158c52385dd2aaa572452785ad0c1100b627a802d0ad224a2016c5b7090e00b2043c631126e177427a8a050812103c205840d0b7e0ea42a9881f100e24243eb885911861f94ba08da71a2603144b280f52a5a293c09c8087252a11fa318c59d0b6e121c31846618e0e43ba325c78b0bf918c6aaa893f005b1774016455389a618c2295ca0f0b3a2812243c4870a5507c619181f08a5f1cf4000452b8aae15d429585e124561cf4000865f0e5a270a295c65f1271121e2df85dd081e103440f84871076219c46a8d970aae1024207852b09f61d244d4452b8aae15ec2ba865f148d14064b88432805b0ea41e6840f081a202440f860510821f5c0b58eb9005a070a27ac52b126213d42978409081e17840cb8723148628bc2dc859d1a3e1c0c2ab855d119228d443580ad0306154c28044f58afe13d4295864b2aaa24fa325c57f09ea14ac330864a8cdb10a4b0446618afe2474297857f09ea19846a88a288cc34f543ec883d0c3e54844e7465f879e18d2325c8e5123a244a322c707109107c639e81f08c6b103c20586448af31cac409955089eb14bc207840b09ea155c2b98579079e18d452386458e5655442ec88128c6b14bc2ab859c89eb18d44824423884e108c37f8f0b2f361a8427a92e08c6b19142e1932b0c9614bc29589390b8218d2325d35d0c8b170429783cf0a5618d4322864b148e5484b6c835b1385192e2978a2f28d65b640c1802c8c8b0f3c4fe8937122e59bcb6c891f0c560d6c16589231caa246a31ac3cf081e10342ec862d900e18b2319c0c5225514be319852f0aae1692297c6350bc218cc39197ab02d634742978791132514be322852f0cb228ba297c40f0816103429746458b8216ec52746358a5618d449f85c10c66192c4728409081e191449b87032a221964464855710d61404056814d02ae06dc1b7891e8c6714ac4938633032e27ca319c64b11ee14ac49385e10e46279c2dd8409081e15fc05687032a2223244358501029a13ec0d7855d0c65197637f876f0d423c2a32dc7d91bf5192e295863513c2192c49f97ab0bc205ac3918a4f0b76196c295893f0bc2103c205840d0b8a55f401985570a5f29542ec88730a5d196e31a89e10c9614ac49f83e10236196c514464b8c9616942ab86598b82102420795110e064bd2325c64b0bc21c8cbd5816b07c2170408d86591436196e06787912cba53aa32cc72308161714abe80330aae291c29785d9090e21c2325c52b1261)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20f430f9679163e3954587474380ea178420a83e703b633ec08582731b42548406c80010e861b04b324743879e2b4c3a187ee81b3105412e80d9165a1d5c3eb88c31a2e49344178cf08eaf1774907967d2a021d5a06cc0d900e91d1e2e086b11b2d10565698015082a170464d82cb15fa1ebc68987e51b0e486c40347438b824f5468a87e10e92233c437460f85b20d64b48441580ea548400a8ad30e7a036400082cb0fe501d6569801500ea10543078743177e0b24607474398061d0c40985b3059220243a384d517551d0e1f0920b0ffe0b245d9441599c601d400a8ad323b22d2c08fc5d70b660f6c7a28d17025a047c975426d8baa105203ac075002a2b4c64d8ce30b662d2c1e687431e8a345a03ac01515a620cc03a8c9b059a2eca03acc9b00ea02fc1e7967b189659a43c3958d0d9a49543968c7c80eb0f9c0dc826d00ea101241acb6905962e5a419cc9b103b0b2c6014015802a33923f8c3af038919864d389328b7b159c3304391803a4c9200ac0150b7a0e423d0c7d11fc50e4600a8ad3103a326c1d585c107220f3c4fe8a0907e61a8441d883d0fb2486c5d99741249a0974062947d24ae2c3c1c1967c87230e442e083ab0bc20f9ca9081dd03b636841e7810b04e600047f689fd07e61bfc41e87d90f3a05343f887a10f62206a3f8c57b085a145a1c8c5c110660f3c3f8944b1fda27f41c88b430dfe2eac0b285dd077e181c68c8c6890670f9ca908da1079e0004a2587ee905f0314350947d184d207600a8ad319360f3ca258fe7107620f490a881d0f5e344c5a5481da4361784a90873d00021fbcabe857b1a3e33723f8c5c128963fb43818cd281b3548406c8c568fc7031478c47a18e0a1c0c62247818d1a18c4b0d40758b6620f490d8780802b338c00a8ad30b663f9c41e921b079e01d43c047978baa5eb203ac3ab07e620f4a2588411072486c03a86a1199a347c66e80491972135c2b585f08da31bbc36886cf0f2b1e549de4391a4be30e200acad3002a4f341c880bf18961e5cacf8bbe8f2f0e441dd879687230e44569860f87be482c5d9959f187d0e462d98ad32b5e183c26a8ccd0722031468b87e1119e1e0232fc41718e1183e1dd85d50b661c442f743d18f42183a00ac7f1193600541e88ad3002a2d5c60780bf189649343f18ecc87a30f4432f47ff96d2567c5e643d186d20dbc569895900020f443f947b5882e2f6a32fcad30cbe1d1e3ff8afd16d2175c1da8695181249ec78295eb0dfe1a842ab856b1e162fd2384c57d0845197e2d98ad30d8217543a38afd0cbe1c2446188cd242a0fdc41c8d131a2e04842f7465f8776080432f88d52a022f6a3a3cad3169619be1ec85b301ee19bc76643d18b660f4493c84171186540c58f43d1961e0f4460d42018fb2483200acce315a61ed400a836912b21d1a00ac7b507c20724569920b07f6425c1c2881d06460604afa8d45069a4164764822b000e044c99e87390f9e00547e786150de64ad40668215214e0804839481d8e7a000440d874924f51d1e00085d5103649ec3a395ea90371cb45c447b58776514c39e87b500011ffe5a58bb30ffe3b32409c5d7169520262f795e91106540c575480784061c22402d21b12be49341018b0e8f5f1ebc5a547ffa75a57da3f8c7f1193519be70c87e516ba486c33747fb8e3a429a3fbc3b50d291fce39689c48fe32b4c3f880bf19ae56fc62547f195a61fc407787d11f9d1fc61dd94530e7a000424587ef8e5a31a23cbd4530f2d1fb61da87e78baa1a5232dd51b1bf5122e245865b11091f4606780cd17551eb62eb87ad1d991ede36988a90f6d1f163b192c48f83080c90447bf859a3c0c7f3479591421eda12dc7950fdd0026004825a800b002400247bb8012241a0fec00903f91ee600488948f4700243d14011801200423cac0090f291ede00488348c1f002430747a180121e823ccc0090f311ed63968c70824b049488647b3893e132a3d8c3e703721b041df825d1c9251f4768892f01ce07e491b87e68f5f03dc601479b883213ea357c6cd22a909b61df826d04061abc722479781b231f23c4c4d519990db61b68cfc8f0349e461f477381b231fa32ec65d0ed91d5e1f18c568ea724cc4d38743823e04b4b6b473f859a5bba388d26b11090d861b0865e8e1349e45e646fd8e5a2c7a03bc70500ed1be693b8d968a3f083428f46cbaa26498cac246a9907a187a18cc3bf04060b8418c469bad8a233234ad513251624ea343c74f0bd91a162f7888b108659e233ec83b1106230c1f8876b0eaa260233cc6ff27a10cde1ed9215241e0cdc418465f87720b846c9840e8cb31a5490546538e5a1bf2312c2e106c640a2303c3ab2a024814ad0447fa88e11fc68945fd8b821f5c4618fef19e116f63c890aa81b31cf406c458d8b7e0f6c6bb8d7f2e8115161c7870088ff00243828067249a4c3c466814102a60fdc0ba8d1728421f3a207c7e511aa365ca23872502d62652206c0c5298d0aae3eb88831186345c94a85ee81ff1894445402d8aee52a2007c653086100362be8606801300b42da800f001a0024207840d0baa582c2c693c911aa1f9444285ef0cb2197c2de85fd244211fc1ed8d13288e365c0b587250cf256144e1817507ba0da4476834d0fa2268c16b87bf075e20dc2a282ab01fd19e6207840d005a582c46a85d50b6a) (ReplayFast.packedGroup 6 0x32141fc8b34823b146c08e85d7114216d42f78883110a48543ec8ecd12120ebc0e280c5078621c45f249098a36308a450c5d70b6a17bc442921b184622569268c9e823b146c08e806b2da615c486f451b87f201ac08f89ad1615047e2b58b34823b01ac08e84d7190a32dc59a85af0ea5047608f96c90be222143ec811d1931047e08f83f98b6a1d4a08fc11f00d61afc1e185b507f222143ec93d52e82146c06285cd24a6495cafd811512120a5c14a970304be52a402584cd0b3620bc04c92b31129146e5a095ad1611047e035811e823b56b4611407781ee2f92035c06b0372178c03b84e5023a227426b8c2f0b921b040738c850b6a16ac252819306ba04b465e92530dee1ccc2ab8e6e825b49e492f88cd025a4e6208ec07709ca178c0dc806b0bca22842b8818308124d6429f81df01e61c9433f94f10f260f9c9e3811d0a3522860dc86bf0b960f0c3bf857103060194399411da3d24ecc08e40e7885a039c264407780ee135c6178cb7190a159c4db407780ee5b2444bc5f11106483c330d5fd10fd01deafe807700ca19842ab889724a65904afd806503061afc2f195f3264e0c8444cd2290aaa1684b8e48978be222143ec85b5114101961e183e70dee24d4438806501e5198603b818307861afc33081df08121644275877f0e3e57eca5786472681198633088990be2220c445920f108621da330d2530b9a5904af1971d0a56132a03bc5e50e3a01dc4638793220901de2da80770aae17c4442921b1116210c33040778e3a179403b96c9118e1e4c8f94077830616d403b83e701e6225c2a8872512231754bb040778bca1e4c03b91de92134ea414a44098306178c20493588be710dc2f948df8ad62ad2455c68d0dc9047e2f285b50f2643ac08f88ab2dca35e203bc56b075217541e78077186a1a5461840778b6a159c6618bf3059601da450c9ad07524f54bac82cb178d22662da972d0ad617542f788850fb226841658bef137a2f12330d5fd079e198468f96350c3e307a330c6610c3e31ea330c8df10dd047e2da84d7023e242228dc5b50a3622642ea88a08a3716d42ea958d11b2236c41c88430a3617ba08fc3a9023e1d4c59e411f879e1754330966f2f5a2c1c08f83f28cc32cdc08f8660921b4f545a348a18bde22846a74909990e3084b378c8c8a37179426a851b1d265b2a483c4d51665241602692c891ff2b14ad68a9a91f723ec47f845b1d8923fe86a84751eb923ee85f90c508d23d6a47bc4eb0d6923d60268057035d22c6763804d0841227e44f80df005d22ae44288b1243622aa479c3711c9922c645488851116486c42188b1079a23ccb1a8aa491e74c4443748e9818212a2472c5671691238e2eb8b3e91bf49e41d587032b423062463d34d18561c0c61248bf8ace2b4245ad679153d22ce1e788832066222a458cabb157e549454c48af8b225202455ca6b14c6347c53646c78ace29aa1a9c2e106a51ad636386b50145227e44f802e915316cc2d78ad88b531cdc39a85a8911f0b8439b888e89ff1c0c27f430981260c22451c3cf11430f64bbd47338ec2178c27296b10a7e1c2c2d5867f0e76031c0ef84a70e65226e2ea889b0f0a16cc46c88390be2135c65e411d9f5a412408e9010913f1074a0c489d89ae1354656489b89ca178c29f85550aae1c94b7c489989ae5c3244bd2ab299649d244ac5550a9a155c444c72512ed21feac28c5490fb561463a487b831226921c0c3812d8e35e243bc3cf2c6a561460b48759116210cb1a48598baa2162417c187105d21ce2b38c9890e31afc92b485f8762554a42dc1870a9a01e40d7429f85ce0a7a42cc3810bda07762b38cca831b57fc62d410d8bc60f9c0ee81db031a043242ac4d5191d21462b38b2a909f16bc2d88b40908b15dc9ce483589aa2cfa419c1872a9120be0be802e903b111c24a48138e0e561439683592a19202603f802e900f159c65248058e5a4cc4ac243d1802a0bcc77685cb0fa21afc68585b5077a2b4c3f4965d071e0a4c101880509aa0f42402cc691872183c66943d187a20fe23e8c0150f1a0bca1e8c883110a483c3ec89bd07a1015602a821485e7005417987d1100a171ca9686bd0f161ddc56986010bfe166c78c84c529d24dec992869e900b00540cb82f28fa30bcc56980152a5a1f44077878b1fc51ffe1bd969085e7338c1798c9b079e1ffc56945a3a256461c01394e90b451ffe2da89fd17651f4e2b38bb885e7005417986bd19362b4c1e187d324ae1bdc062893316951f4e2da83cf103a175435e89a109ae32e41d48a5925b605342ab8567004e337237bd253126a195412e81b907ce0a7c6b986f703f21ebe43a80a28eaf4b646bc42f399362b4c1e782f30b6a1f443ab83810f135dc4442475793fa2eaa179cc9b002a2b4c1e186bf0b6a1e241fc88850fb20bcc2da89a105964f545fe43d1ab0a306a179d74324ad07de40683a507960964179969e83eb07d40fb83d08d8b05d4008c7d300211ace1e78d3a8d631754af440d98d8a1acc0514075a9c6187a00acce5002a2b4c03a80d9082a1ac43ab952106d6088c3d783ab059a2bac312833f06ba2dea3d7cb97165a3964b1087d68eaf1cf4000881b059a1d0e3968c568e7f0f8cad346b18e7e20d206cc07501b210563c894f881b3105406c874315a617043ab86b12c2255ac6384757900a)) (q (ReplayFast.packedGroup 6 0x2a402484fb112d0ae62f287930d7e012403285b510aa14dc2bb88730be2220c9078be50b5221fcbc181890e4a0ae22d4c8550d9a5d5229bc04910aa5b2405485f11106483c024866089f7135c642443f91aa230446c41fb822a01dc81341d98b961c52054c115204a01de03b8b28809301941df80a9009209740ec86c128fa0a4c29b85d5018a037c41784fb28ee155cb7d809b114107660328049087e384c7089239053a02a41df90ab03b20bbc13582030d220b4484290f9103218dc0fd41d98b6a43ac0ec83c906b6187ca63883d018a49ac4388ad68a6f0efc91e443f809201942f2843f0f2513ee2da87890bd90e062c88e5e809302a403280490aae0e0427d86bf1a1614da27dc0490aae02a42da8065077e17542f985ed05c222143ec9203029a15c40c48365244e0d3c18b823903590e060248557015216d403283bf0bca189c2ad879324a61c4ca3b83810baa17cc08a85ed05c206241b288850fb25d0490180c5029a06b418b937b0472083c70f834f113e128c2d443818aee494c389870d0b9a5d2436085570372178caf98183070213ec99387251131189e0248557015201942f287930d7e14de2f983bf04060d8c9974419818a244a024c0a900ca1064360862721e614dc02488a08a6f14dc313c065015216d42f287932e92175445f85ed110a1f642f9836511ba352a2f9c5b50adf57fc55644c382ca4e6a20cc065083215bc0b2820306e251846a584c3090b19cc9e34419883243cc0548065000215bc272816510ca4d6445085f3115e15440d784852c1117ce2ea816b079e2b5c53483ab0e9e2b022b7c4190a6f43cc05488be883310644798064883301942f2841908935d243c94419815216d4b72888901525b9486f85b500ca5ca40c4836527ce15421c0c5770d8214dc1c08449094a044c20c44fb8b6a25da222c3e5111d0b060c188af2bc61b049ce84cb05821066a3b83bf01e6227c1c7923c87031b0405192b3002617ca160c0df02250ae645795e30aa21e4cbb184451cce05120eccaa909a22aaa0afc67f0ce6126a054c0650bca02a4ba482c10d82156c0af8793032742ac7088e490dce43ac36a86d7024e1ab415c903082bf02a416080e700ca179408a97490f2659fa041c4e50a96020c9c040e78bca01942ad86c10b925d2427281b90bc61ec42d584a51d6a0f1c2f184e501ce064c0af81d9005e01fc29f85550aae15bc392889a85830b041c085e500ca02a4ba4879321d50e0626a83f9167d0b0603280a92e920efc2f281b90702097472483e71da207e416082bd256208343c986770dd10e0603280a92e9217943c984190ade5d24272838088332274875438187520e043648632870320ec907975d0e4a4d62054c065077e0e0412e80a90d8234d2054c38100ca0efc0548419087f080c49a44198b6a1d4c20c88850fb249ac48644198b6a1d4c4da8b3e870302a42da8753075201941df83810d922becad08af105c20d8c1018e15062e1bfc0a692030fb61f6443588851c52161c49d4381815216d43a9883d10821f6443488392e82031421f86bf0702494c37f8419169110fe135843e832b2d2468f8b4e815306e42da8065077e02a412e83e70f62392476881f905824ac435f86d1110a2162054c3a90b6a019413583cf087e1afc05483f307e20b2c1aa8c010ace5684b7c8bd70e4a060c72840a98ec206e441d883d1082483c3ec886910724f5431392530dfe1c4c38684fb0d0a0f940ca888f015113ee2da9741018a10662b3893b0b0e13ec20c84c88d0b56146374627af62332a21fc3cf075210fc1f982cb080a301a21fc3cf0c4e12ac2da8841107210fc3424733ab0a31ea368c7d924364f546658d1f19a11a1641e921b1076483c5168ce1180221bcb5485d50f0e5d7431c86d08c4f0ea431383f3059618ce5fc848b180d189e1d4883d0fb24f54665879719a110fe2b38d7880d71734146406580ca01ac55c412d8c6656b2035c06b025a15bc03285b508aa147454f8903074a50b431385d514d20f3450c8eb91582531c56b883b107a21040b585cb242a1f6441c81d1240617bc03380b5029a1e8c9cd9609035e215c5658485087e12cc35f90d68c4f0194035812d0ade13949ac87250c4e22d2096c06515a22a7cad687d9107a50b43ff9634822f146c0f28c9e80cb01940358117025a1a1464f850903ca323a342d24d0a36233448a8c8e8c671f64442893a825b045c0328c990b5e56b43ec888510e617b438385871091045e611806580d61a1426a85b500ca1d4c59f8b0b06ba04b45a781e51692159c737406580d61a142da8633022e04b4032837b8fb220f4b3c40658ade13940dc84d5240605349cd8cd10b96060c03287330a29045e2da84d506ba04b408b87d9107a58d41bd83cb2d22300466586f719c1045e2da97412b5a03146658ce10aee060c08b46c98596448a319c06b0d0a13542da8c370d821d5c41e86c90fb230f431997408eaf0ea4ad095fd182d1b262b385af0ead045e36485cd24a657eca5784cb0992045caf1468590ee16d42ea8684922b0fdc4de4877875216d42ea97592e9e17bc16586cd1106222c5e4920f1086495443b491386b6531a34dd5110ace1a6a28dc1911bb24e6a035c06b0a362ae2484c5ed114315ac561451b80d622d42da884110722b0c08ec56b1af101ae035811d09ae) (q (ReplayFast.packedGroup 6 0x12e620d85691dde12e24c9c8f92aa1263e06285a4931b482c1c787c087fb0ff40e3498b8e5a0d644a582d92a5d261e9d6931a89c317742708daa9307170c28a40298bba0f34396835b1c32563407a88d711b60afc4168843042e00a419e4981876e265a4bfc3cf0fae1f64154931492f716fc1e78d7701aa032c4d489e3107648549078945a8be25124bcd70525961baa4bacda70fae0f3c4bc8d9a92e707ac948462d89c618b24b8c1731075259612c82f483970b1c1ab82d90395258eb42967892bf2054aa8494fa78656324a5c3af2665251e2df9740928b511c6898d97028203ec39686c480eb1cb403a493f80024944877874b21e911ce8d091d508e63e8a49cd2b306425ba214fc25d07c60a7a49bd73d1be6348233dc67b25560afa499c49d0cea1252498c71d21f507f60a081fc87930f2442c472f8e5e22e2296c3d30e5e14b2497cbaf2bc22b3a353c2630d4d24b6149961d0efd2436131890c92530e541c3831a924f1cac48849258dd21b9435f879292471cf404749218e565e0a31ac83b0bfa0aba202c3ab079e1754bca84050cfa20f4907921b0c6a5d72390c7212b41247e1e483cd163111fe92688c3242a11fa48ec97f0be1246e1da86ca9233187c5c244e189c2207a104c20904a9104e1b38412922f048c43849158dae4cb2489d3ad2bc124361f19316894f129c56b49038206041c017486f8446504c6a3409b8126026a3b8cb4f144a2b9a38ad58516450aae1db85b105551a9e09d813d008e03c232ac78d077a3a5c35f8efb05261954187886f0e290bd61da86a71b4e035c3eb87dd0ee220c440782f491ff134426a8ac891bb0e3c6ac456fabfe2e32108c6bb0421084e1a6834f072a0b9c174822b045208342b740d98246036414b829504c2107410980a28b4f169c2a548c5828a3c72460cda714f519b62e5866c9157215455c462780ae189a402c3d5100919061e9864086271aec455430986260c220f8c51d03e121c61e1887087a301241e848bf84ba351a45ac3e314a522a61d4897291370f3456048998baa3a523dcc6690f711f2e02087ca85070ecc1414325877e0c9244bc3c30d7e1dfa447c3a91d4d21de2d983ab03c121be9c5871e90b316d448c48579c7220f2424cc8f09a2321240cc5e527991ffe6d38b928f63316c96f8b808f470d54100479787960b1c15746e3874e5682368c35b2b0a481432cc3a7118915be0918296894f289453d426795961a9c53d422d894e099a0c9c3af26a9039eba681c48137097411640498092276c024809b01ce05941b783bb04061962073c0490776514c0c9804901363bec2da80e704d309a4058869125365d4a073c8a101cd09a605886910a25039e2ea80e68403486c10040e78bda221490d8ad72b7a2a7a04dc0490ade568c0c980490ade1e5c1dd87e91d2e52bc35f86d11a1617542da83732cba1b8c134838f2dca5ca410282970bda4ca400e888525521f6407388ff151e026c541479783261e5a371c6d90dc515be02483bb28a6064c3c688a9117e15ba3cbcad7117e2b444fb8a9e8f1336e48f6477995a22ab43078a9e8eaf0edc2eb86948ea7013421c4201aa8e08023a0c7352d011c561dd86bf2036091414946d1a5221de42e595fa8a270dcc129422d845a144c01883a08d5b20bc0d941938092276c0c945f3845e1ab228fcb4f082e2c6a289c2e9045e147a275c70716a90cc60f681b6865b139428942cf8b1e4e3a15cc673260d0a9e275897c84d71854939421b852e1b9413097c083270ae40c9804907760fec1f0811501621a7a0c9c04907760ae41fd83e1071e09ac08a8193054e080c90486c1113a086c34f42a78326012415c83bb07f60f841ee95a5022a09ac36885f304370f741f4909d2162409482e821b211a508c99c90e500020a9c1988bd684370a8c19682cf0435064e02482b907760fec1c683e1022a064c101831703321a7a0c9c16b00920ae41dd83fb07c20f74ad28115078e1b440d085b50be6427481290df25a20a9c2b581928da3012415c83bb07f60f8435ac1150d3d1ab639b834e8cc301fc94d87f904a5194632892468c6719fc9e34627a592507c3bf45f389ae32f459a8c2f2b1631722f5c39504c20d342d4c73501450a3e275828e8b4f4cdc2a6453789aa30da29ad2ab29e20d3a01bc18f006d0a3e39a828e88931b7c1294445a76a430221fc41d06210b0693c8b5485730dcc02441fba946152a0c9caf5148a2f52073c3d90b4e4b42054c2eb0d69026e2da85650bd5019623e84711f0d0126160809b009201940fd86c11c26039c0c980a881cf07ec07382b90583012455c42b98136012403285e503f61b0415c80a90ab6064a15cc5b5009257f462a88732bfd07ee04d804910aa43aa0afc3b7087d02a608a80772061026e03285e50892026c02480650bca02a42da8abb0ace057c3d88a630baa1e4c49d95ff0b9a220c55385352c41057e02480a91576159c2f28741013616d403283bf0f2657fc43886bf154e34dc91c40a98136097403280a90d821f02054c09b009201941df85e50b6a1d043c988710d7e34dc91c85d510aa17bc441920f10fd026e03285e50892012455c85e50f261afc3a0804900ca0ae42e692530e1a1c4c0548577013621cc0fd409b8aee51dc0dc82c1088a4f1c33f815f1d56026c2d080df099502a602496c909f6) (ReplayFast.packedGroup 6 0x1d7e014897517fd07de0fb8c9c8e0f5db407881ed27951b160819604865b15c419641f783ee0c1438386bd0b961b14602470786ba07dc43088808d8b02ac1b582232c66586c125875b0d1a004c10a41f783ee0d7464e41f783ee3272173c3851a810576173815d2ab107de1ec825906460eb4163888d0cb220ec41e9215106213cc16d8b4d058e0eb468981f7288e03ec07c80d30d890c16b5183048df30b644e64305860a3102246d4e313510c162469643075a1be43d98ca318b21c1c0ab82d9060a1d7c4108ca72be23a041e38beb04b220c23d9c6f9091a590c3ed88ef05b21ecc6058e6d19e6213467448ef97ba219e08496888fb71234b21886f18e51be61d6848d2c861f6c6518b2f18b21c1c0ab82d90e5a1be418247db891a1a9c5908b530f6725c44da46a7acf2258c41e967118f11236620848d0d4e4244afe8beb1816303c1e789aa8d4f12343d985cd0d7a1a9c6518beb165e17743578ca7031227ca353c35d135220f43ec86a68f6722043d98ca3192a1c1ca7f81570fb621ac52b8e8d19151ece0148cd506f70decad646af8b76270c47784e3018a219c3d9881e891b1abcafa8181245657f44b386bd1e320b3c0998db106d6209412a848d0b01259e4ba8ca312ce32524bac029058e28fc66b46af993a1abc5a985bb06ba196441e89df12e30314aeb46af875a25fc3574967933e2712496cbeb13e22ffa45bcc59005231aa440cbeb13d22ffa437c3ad12e21962436c6bd0eb514fe1ed853e90c3088c430453fa42a483c689944701ea05acaee945d0a7d21861e783a9067e2bb46cd8b448eb70a6c3ad4827815a15f40db4825815648c2411c57d1e151ea613788308ebf23bcab989ce8eb71324265842d094a00ba0fbc7d903ee06fa361c1510d891abe62086a7ab5a337a328c6c300d514fe1f1886e81b314fc06c8b4c8a7f084c58845318586097c4d745038052001c6028c41075225fc4958947029a0314328430799fa098438680ec81b3114c170836501b208ac6a24301815a4bba0f4c4092be5001e17780072c8600a41e186bf03d20c1c18044b9904614c43e343078b96225c17796430b7e0e941e186bf060e1bfc0558503018a038406d82730a7e537cb3d958d11aa235c3ec87a90d4d0c1e1d28b2115fe05cc41d8998860316fc17796430d5e0e9425c81832be657c4082838d071e35ac14b831103e60314add814d038e1f6c4128301060e0b643838c788d5f0e945908aff16a605cc41089a689733b641d294df2cf6563446a88d711b61f64411882d108612e41f78c791316302a29fc5710a7e18ccb5846a7838e1d6c0a696928a63095c4964503852e56541ca838f04be14c20f4ced9074a0f0c35f81c91aee2664062883b052e095c19b86a912f62f72003c02903d2001a25cc1570e0e53f4a8a830684e31caca86945e800f0bbc055836b04262bfc1ae85bf064609c40c480070ae206d2003c51d0b7e0e945a981570e0e06d40d685570aee4b5459d841b22624194281800710da21a43e787e1104e22dc95a94fd060e52ec3af4271879e2d5c25c872b28be172c46b88970f521bfc3ad85570ac606d40db8b3b030a09c2109c3c32456084c2c7889689732d5c4688b5284270f94afe818106d6276410995fb274907a62df8323074a0f0c35f81c9079a17741ae8d771332278c44d80c50196035441d814f052e485412b8d131062019c0f487990f9e3aec0ba4271910257e2014c96713ca1d84014827117162df41e0835b07521abc57681b91cda33cc1f38109177e05acb1482d70d4e0e82138c9e512ce00a413889eb1e6a39b41cec73d29be0002138c0d70b1a035c15a83c11b4e1f5c90a94471a26019c3ed886b0fba218490783cd0b7e0e9c6cd8d972d82554419394df0e9202ac12b827103b259f463c838d09720b541ce8c60856b163460e402985de590c4ba8b8b05b200a45768e6d19e621345df4029874a558401482b5067d25d6177964313d5259e4f2909112ce25d45be862515d925d61e78d9b06aa0f8c848897516220f0417080ab044658cc45a961b1b120b5427c824b0d16061401787390062098c3e24967a1220a7408d89f712ce2bb41ae89d493ef0d744f549f381560dac111961b035a092c02ac68d00a927964f28c0493e32dac5ee83cf06b6366a4f6c02f03da19b21cec39d0d2215dc77049eb879e366a4f4c3cf16d620361ae8d9a87fb20ec41e88310fb2203416b83fc93cf07b40d74177874a0d7432c8177107527966828bb493c3040405589af0359277e16383a90fb207dc0e349d981560dac1cf4327a41e20c46cb8727064d275e06d8123105e02540da46af8bba1aba4eac5dd075216fc1e789a9298e226c4f1883b01aa050490a800503a11aa61d481e703d2271c3e386a88d5f00a41ad86ae8a8b0e542a240d986d60f0c10182e11c2a0c5c386815b01b1273e1d7964a939b0ebca7e87072a85272667f8348938b329c4e1d4fd2aae23ba4dfccf3021205e40bf812329e526ee1ab83029373088cb1988bf06d6041c0818d29005d26d64d3928129f924b61e1892c934f055c4d349af82b6058401749a78e0e277a4d1c16b28a9194610183710ca126860ad802e933f035c5cc464186b619024ccceb907e20f2c57f464589c61574322499783ce07a4418456986b2553a1d8c7050762022227fc4e309fd)))) (q (q (ReplayFast.packedGroup 6 0x310a3adc8ef10c224b4b1f8daf004e0f645bb8c3f188609641d9945f11aa486c3e38cf12a260b5c3508c3d0b921e7c3ad492d812a041409e492192b2023a430c8ef07c235644778daf10c2005248bceeb1da923be0138419184523ae43083d091bb57ac5bf48b7953e135c6174769a4361a843b4471784161c5a436d5eb1761009e20c80272a6e21b2440c561191121b616f886d0a5e1d0e395874290db51dc32a80d30aae15dc009809f0b6a21bc424886c90df0a6c09f486d84da3152013c4192a6e009a430c5b50fe5009e55c83d9004e21361e8855f8b6a1c9a141c5672bd5009e2ea802717260bccaf495eb0ad622ac2b38c8509863262013c5d517260964af595e905920a0c2ab85590abe22ac3508c99190a059401347b18f62314a40ec42319711b4626a95e88c53135caf444198c522f2431485b507961b442028c430d7e0f0c20c87f3187d1066af895fd071e305c20c82968da30f2c5bb82c70da217543028c170ac257f461f47f38ac224823efc0e50d825cdc01547db8e7a1fcc000477fa41e18d2314c62905be1dfc3ed462b858e18aa3edc73d00021cb43958c708eff034c0c1865502c207dc2ab83551cdd098636097af2a521bac13093a08d530efc1f485e50d8254a413086a90db219c49d746a98f265eba32ac0d302c2034c0c1809f035d18a632a8bc90caa18a435483e90b6a1dfc3ca82f28eff16d42ea83cf03b2060c547856712ee2164aff872506aa394454246a98caa18a43548a948c53195431486b316c919862b0877e8cab198454f86610ca91e6e9d2808e8cab0ea432a86c907a221042b088391add1d7ebc380148cc31d7c33086290f351e563ca97868f370f2c3cd85d50c0a0b1c53d479b87d215842b382f303b22b423bfc5d311d518a61f4804905e6174c2da877f0c511e56441920f12151dfe1f4856105e51d7e3af877f07a11d7e33082cb07961d7c2da82cb07961e542ea86048f2b159c3ef8bb08ebf0fa40ec82f30ba61d7a3bfc5d305960f2c3afc5610c091c9ebc396551105198633086a915ad1be629490dc8d5316cc20246a7abee2eda330c3e90bca1e4cb3b46558b6a1f7c5bb462d84022212302c5b5127917ae3498794850b0eb40e382f905090af611180ab29f256e41c382bc866315c419842bd86e60f7c22482bc8a07170431a8d0d2ca6531a217c5711a950dfe350837e885710bc01743fd8992447c2158604856b019415a4307870a50d2032c30700ca11ca183c46b08ee11e47c543039f465c1c2328f94856b5de47d0429fad164642014c0e11d3d001e014800704670394aeb4213871e0e541b58348800f5a8c00341bb812a15dc40e40d9871e0d940c4947709f217ac119841c800f00a4003802d8d7e1f040558371060e350a003c0290d7e001c49a887103e6031400c9643137e03642e581bb18523164597872d075e0f5416c802d1b2d06ee5a683cf053e06ec2ee8029112e1bfc109429f9aee31aa109c3a50e5a0c0c93b958c81b300a400389bf003221c406280d904262c4459089b516a5084e35381bb856a30ea00cc019020e245c0dd829e805b12e446a40078052084c07080db018a00b4b2188a301561afc1e1839d105e0ff400395f12be6178c1c684fd0f3e56ec27680d90a06153c2aa81a90aee1982281d6410efe16b4a63421380521afc1e18297071e00b41ce83fd2be2001e5978007168900b60148213005a0ff664e8503199d001e0038b1082ef172c3858896805b00b459740ed8f1a100c46e865481b3316465196430df230a2069d5f328ee13f2031c42728f500b61f48029168a001c06c4029976a00a4016817705be0e74a3b95f309fa027c071813e805b00a4bc78c9d07fa2d3428e817700521af4a03802d00c601d463c406382ee0f0401483cf0d7a1aa403183b310161c34389807501a62f741f881f906aa099437280ab01d9018e1d982590f2e20ec19b80d2805b05dc01486bd280e337c0bb802907660f0435e94070b7606241b282e128ee0f3c05582d500c61f5cba081c3018a05342648317005a06ca031d2150a8a018c689822901ea0a6ca0c802e81a716ec1d9883b107a48543ec8d13288e5d040e1806701a6032436143fd879e0ecc0bb83c10052202c37f86bd280e18b41fe94df0e7a365c87e88d511b61f6442195a1055e31e42dd8fee87fb05dc1b283fc8c5b2d4c5ab85bb0bb218b21fec3cf02ee00a435e940707fa33a4aa888db10861e5c3128c0a87fb16ec2ee83cf02ee0f04014880b0dfe1af41fe862d0c4a303a316c55d09c6554431688d5093e21a43cd971c87fb0f3c1d98259058e1e5c4bf883b107a0ff40e19215241e13cc06980c9128900a60bb8029060b1e34ad140298052327216fd5f50302114c1b289e0805300a466741f7815606b20a1c14307b61774ac0878502ea1c9c16f87ce82ef2ed462096a3193a05dc0fb9643060a1f6c3af48218ae213940f281e88fb71af405596892bae040408280e303da1ecc139879f035e06b41c2838d278a202c28382ce8ebf22dc01482d910de24b47368cf3109a335a0bbcc9d060a07dc3af81772c860eb45a689a91076483c90a85dd091a25a444d872529be089c112816b0ae207946bd417783ee05dc0fb8bdd12c62bfa3afc8b70052258c5a241f7860a07dc84881812bfa114c0ae87b30ebe32723d9c5cb10d9) (q (ReplayFast.packedGroup 6 0x50a035c02b0c5a03640aa97390bae084443983d70bae2d7414385ed110a1f641db806b09e6050a108cc91041f0edc34a4155ae72323c1078c9f10e61afc64c85d70bda22143ec8883241e48541eb8b5d01f20efc4ee887f02aa0d942a2894520ee0a5a107c8730bae17b444287d90ffd070626a87ac823b0efc1d588851116086410040d98056009c31680d903820474b78840483832d3c08ec1d911ca07640e0884f0baa17b44458843005a04720e0c3cb00925b8448940d9804e2ca2035d511119221ac38183b70b621a6c34a8ddf2a2d00ae035802b0c5a0364107821119ca05442ab856b103905461eb85d7038221dc163835502a22eca031c6c100c508464bd8ce503fa0842107c64b0b6a25ec0b740d9993601ae06c802b0c5a1794035879304c2083c191862b0d3305942b894568c570ea41eb85d70b6a084431581d1240225fc07c80fb0d32070c0e2879702824eec01d895b0021127e07b8ad684c30efc13083d0841f0f5c2da849f0aae083c27285c902ca130c28a86ff0d523fb416386ad8ad62e7a354c56b1979083e2da83a907ae175c31581d12402083c34cc83d0ace1f64516814319c118ae1d483d70bae485441d87970cfa16ce2b38bbc89c3159c53e449f842213942e485710752175c2f69353110a0b1c4c08bb684230f5c2eb85b50c0a17b41638885176e3b945d8406b8b6a05bc035802d07a101ae2ab85b50b9a1af41d4897f038a03142658f19093e128c270806b10761a64107c797123105be1eb888e81b300ac31686ad01b213c4261816f106e1aa4315416f87ae05bc46f867101ee13ecb6a416f841e16cc64f40d98bca1e4ca3b87e7062a0efc360952901ca00a40b7841d2f5e084406c93fb10890c562eb83148fcf3264b928567041d1ab61eb85d70c9632642d7856712822d741438883110a03ec0b5920f0fb22774ac28d9710fe1c941b2822d293a06545c946a98ad63212338c56b191918ae2da83d70bae2d742f68287110a327c4ee87d92e9a050a18acc9f19321fdc5c9420fad9e2ae20cac38f070654a41e8402b8c5a009c015416f8fbe0f4208ec79715cd00ae5a5802b09ca047410781650ae24f4437f816f106e0f420b7c3cb134e05bc5a7402b841e047418a802b0d52146c0ca87968a37159c574402ba8ee266428d83bf0d8254a401587df28f6097c95f88891089146e4cc83cb16922b9c3158b4e862b012488792c1032b20f490d8194861f1b6433886ea823b083c59885b3061e13942b8851b0b922604592888502390c3e1db87e71655083e59483c110161af4a0389a30baa26d4a94802b0fbe097c18a820f061e02b42bb86ac936b23944d5c3cb0c0a269e1638ae693470f2c024910f1227175430286c70ace244a4cfc09f005d26662d985af16a91e7646188cd242a0fdc0e789a30f3925ee2b38cdc92cf02ac0b596168383175c302415581aa05540e0491394222ba23d1c5d7000a24ea3b5c067045918b60048bc884eb244c6894151877e18b43b540058b6a0f342eb8883110a48543ec920103a2480cba0815502a20012004c7a30012009c57c827512ce0dbca4687db12eb15c4055922c92cf175c1b783b9291a482c1c683b71b261a5446a956b17b109d6013800915f216cc13a855f87a20b5e0f7978684eb009c00487a315f2175c1b783b90b661d9c4b3827514de0edc16b85610ad600545b084c316c61354af38d0685af0edc53781650bae16cc2f68883110a48543ec921b1b26341c3b682e116c61bfc2af85c92ce509d657c896706de0ee43b38a2504ea155c2b0856b002a13941348a8b09862a22134c16506de0ee493d86ff2a6a518428b93d10cae0164134843484eb0ed42eb85b30bda57ac44287d92436364c0e2876f05ae0b8413a8a8507a61f1a4b3cb650bae0ed434a8c00927b15dc7524837840600aa3d1c0090b6610145f241fd877e0f342eb85b30bda21643d188848287019c0fe81c28013009c004836f0286175c182948d17be1f6cac2872d11b24d8c41c816b127651a4606455f8bae2a44af58b691cc62d7a0a1c3051601002601380090286301c2af89750ac2159c60488ed00ea2f6a361c5d7242a4fe490081d1298e278c0b6893c8abf159c0ec8c0084571f5c3a792e682872c042b0856715fa076457d4009804e00240a1822b17da157c608422b8b6a08ac1e683c10bae17b4442888b0fb2210c361872712cd1b0e1e687270bae17b444287d906f20f34143806711062da41d4860510b25d04137832684572fa4ac188832f0e5e7c2d88be70c962f8a0a1caf316022bf41e787270b6216bc57b864b15f50026013822b17ca16d42eb85ed111657fc44287d91106483c1bc83cd050e019c9678143075218149019741106e050401d80b5001108b61d997730192070c01d86c2845751dc5798b010782076457d83cf0b5e57fcbd896f9259e2bc444287250d9a0b841b281890fb20d3c901814d1a323fdc16a822904561c3401781eb045a028a4bac56117d1157e1e6855e92cf480c30f837104060534a288bda8d330d940c48737069e1a0c2a840098d32002249ec03b000924b6738958091df0f043be407780ee2a1a430c52900011066a2987da804f10640138bc92a6e2f923cfc56104d91d6e30e9590804f009c20c875b23b2308a3adc02711de1d6cb1f8daf16ee0f6461f8c371326) (ReplayFast.packedGroup 6 0xa862da8679080a56bc33c868700960a8233cc3b30d0e19e42da804b2b5e2cc46bc89771cde0f3c34d8883110a1c943ec9773116a09bc591832910611a6e2ea83cf0c091a1e33c86872b5e16d41d985d70bda22143ec921b0ede3fbc40c46878b6a19e4ad7868f0d0e3292347c5d70bda22143ec97730766220c90a82ef079a4d4c1bc8859240209bc033920f2aa20c9a343d5af0bae17b444287d91106483c90a89ef07b657fca238d132aa21daa33cc67900965b6c33c85b50096159cad7840516551a16955889882db00ac39283db0bae511c689816b00ce05b42a887bb255625a2015d3631c3200ac6cb4679862a56bc40385670ad604747468cc2862b16d4ad78405062919de11184f88cdf175c2f68885076e1a542798154851b0a344324219954e2abc47887a282e3175c2ab8c9f043257a42b58c8f084605c2328d27b169d192e0258ae684c3159c13046398ace2e1a0a8c0c502a100a648f80288c57033c0668ae48bcf5ec458e44a58f1a510218ec2e1266a26bc0dec1bd1219052e1e987b08097012c055804b021204f2025c3e7094a0b840c0861706ca4cd499f822f2be248acafa8599021626bc0d6814b09ea012c9d2831c814f15dc05381b2894b12941f395f10b4f248c17945858ace2e52252c3e724150d4e117835285432b843f68b2a82cf023c00a40c387b60a1a050c2630206129406e80c280b70a6c017842d02ce028402d420984a6095411280310412094c01788470e52089c98682a109de23122b7c29b099114b630886130ca1138631c87b8851b0a343e844c58b9247a4bcd84c509ce0562261d56f1109129eb9e89371be61a3c6f6440f88c647221cac5912acd0c160eb81db268e3c62155cf1900a60b3a104c0a104110a3628e892284fb41ac29491ba84631b5c1184269872a1c5c15041c187821af440585cd0e261c340fc82650dca1a2c146417189f62ad20adc3c10d7a202c389870d03f2099415f86e50cee05120a8c263283104ee7318171242a220ca8e97870b0a179c2964095885a1462015c81502850036015800d0772009c0a883d1060a0dbca2985b50baa1cf41fd877300020e341e386fd1b261f9444281cf03a217b40b580f50aae06d409d81b1012a036c13e4151805600341dc802706de0c1400a948d24161dcc2ea873d071a0f1c00086fd103628946c987ef0fca073c0e8816b01ea07dc0ad849e80570034015836f28ee16c41dc862d004e05442eb83d703820c14a4683fb071a09a4155857102ca48b449e81b10636027c0b586ff13ae073c14394670fca1da435442ab8b62175c20783b70556483c34a8684881f31d44fd8ce084d30dbc1dc83fb071a523418285d70b6225d4134840f0556364c90782a9110a365c3439096881f16cc2b742698bae09645128da707661f5c3ec8337110a24ec63d41c1804e18b40a88269009216c40e084a684d301240a8836f0f1a3b4c13442838d22126a134c4ab01de0f5c2d881c104d2138414397832bfe05ac392899514e509a62eb80d71b4e40043eb87d927f22214207893b155d05461b785b107720c140a88305009217541348a5b09162bba134ca250da229b2027c8852f6100ae006836f0c5a00ac1eb85d707720a0c182920b071a013c134857102ca06c40b581cf0fca364c66842698bae09a2027d20b071a0dbc182947707ae175c1dc804f0b6a127c07a81d116ba1f946c986a8893f04f409d809505350a0e316802b001a012424f82830b6a2b2c2eb931b0fca1f64337892e8507012476985d71596332c1418ba8893f01242eb978f093e13942e48571098616d42d389810fca221476689088b4f175c56b89870d4d127ebc785b5093e169c3ab866f15a1169e2b38ce0893f0f5cb678b5d093e1d5c56842699996083c66842618ad62e820fec143039d00ae00680270055077626b8a68805700ac1b783b9060a16d40a8d48d07f60e34027806b0baa5d1c06cc11f0bd901ae5918d651679013e2bb893d015a169409e802d809e06d2015c0490056299c57285d52bd6155cb638ed309ca09a45a3402b8056159c5a484c3023d00ae01585b50092175457385ed076a221434a921b16925dd4272857102ca19e2015d78f169d003600682f30c5a009c015806b169603640168ce502a215ac4798cb8805b00b406ccd05176501ae0068c9a805700340158ccc8053012453389fd15c9003606c806b0c5a07740148261001a0f4208ec07518f500362d883d7023a06241b2816f03fa059400684050d5107f62b3840519c104762d881fd0bae15ac47986a918ba047430f88570bdd07f62eb85ed1116210c0fe861f18e909862d88d05080a2eda014c26107a21afc01483c10b620f5ca3b816f0aae0ea44bf8947125603140a6829704be107441780952e6622f2130c1d90b6205bc6828567176108062028ad683bb0364035862d005609840ee820111e615ac6564545a536169a0eec1dd09e216d41d4862d07ae175c2a2921503a248041d48cd114262ea40a192490f2d151641d87970cfa2eba0eec1dd0c5908462b3821084030efc2da83a907ae175c2f681e1110a0d541008cd084c307640eec5b503ba05ba108c56b195d01ae015806b03b25bb406c8c8f0c5a098410884f107ae27740aa856b11e63212130c211043328945c9421183b2327a0aac3b70bae2d7414385ed251a))) (q (ReplayFast.packedGroup 6 0x36bc91583690302163c2cd80ab104a575c2c080e30d225af412a40a7815633cc084817f02f20a6c09a405b89a22cfa025c1db05560c12018c8f92a0100a6050849f020e0a6caca802e801316d41778029001a1fcc0044029805206f401880ff0752016c02587210b6a00ea018c04b00b603fc01888ed03b2029c1d485b5038215843908b1e814f2bacb668adf0ac2174c1e44029814e0dc407f83e90bca16d401482f30f2642f485583eb0e4d00a6018804b01fe5a742da80a706e2016c0b2857109ca0c545a7814b144a00a42e493d113021bfc41e86510275052eb668ae30ad642ca09dc6e314c103fe02d804b2b5e2ca202dc0ff037a052c02d813b01fe00c41d485b5079a13c4177817102b618d44cb921502aa48042ab896682b702ac2da816502b6155c0a8816b24021f9490a87d911065d046d380c502da57b4bc3971482db31b43208cd882b716d42eb85ed06f2221407a87d9026e5d020a5c0ff037a016c09d83a90b6a0f3407f811b0bae00c4278829d05de02ac0b888bd02b61a1c0a594ac82b7056c5e0405b827603fc018869902da0764a3b8571075216d41e680ab02a222f40b5818724021f9490a87d90c6a5d046d380c50272040c02d835b18d905b601881d90ae204ec1e680ff0bae05b44b3920082a302acb0b414b9186233490a83f7041504ee01880ff2b5e0dc405581bd02a2175c2da814b02e2082451282110bda155c440842318a604ec6494211876622143ec897103890826654813b18b505c60de80ab06e21d841e08865280e362c36e86e10d6e1cf41c686c50411052e2da803101fe56bc1b880ab037a05442eb81650ae213940ec81b302d605c40a585ed07b615ac51283b3039e1e743f292150eda26042fe87550ea2172489986911905052e4418885242a486c4c081cf0b92052a0b8c5b50bae316c1e981cf050e1f9433887d92736369c64b41518bae0bbc0b28b8102e20f4c2da857103b206cc5cd816b0cde073c522856b0fca38e40a8420b839e079e90a81d1132e050a0dec37105c2088cb1993352d6e00bc0818e5c82e32e0409d8b9682db485441d83a90cfa187c5c64151971e4e6c5c840ff8b6a00c405380ff02a2485444185d70bda0ea43104151ad3a0f341f483710bae05942f2920103ce07440b580f5036206b448a85710132114400a87930e7a218486e40ff8b6a029c07f8015037a5e1a07fc1bd02da029c2eb803101fe16d4b4e85ed02e2237a07fc5b5077200c42728571037a05b41b885d702ca17bc0a883b501fe230cbba876f0dfe1a84a30831b0a2e4f4410582e5256e07e473e4151862a51dc018857106e2029c0b280ff0fae05443f588d910f90546a238d1302d603d40d980a50162026447f802f2ee6054449741bd814e175c4419215037a005473181e701fe1584b7e40ff86e200c40b280fe83cf0dc40f341bd91064854018857106e205941af81b081ff0f7c1dc920f242a59f44b4822701fd05b605385b5037a1d7c05385b50bae06f42f682ef06e200c40b28315176e16d42ab84f10ad62e14ab5872d11b24d8c3f5816b036602c44a883b702d906f60538883241e06f4ac0801483cf0b841f182232c664cd41a496b7005e05ac1319631039906f618a95891709056e09d8b8c828b2e6c53a8dfb172103fe134870f1251029e01881d911da0a3201dc405164500c60a2803b00960a84a448ae1079e16d428d95ff0e4e2b7c0188aea8077051401d80a70ac21f4a053c1450076098415083c10ec251dc07f82e106ca4cd418e81bd0312029c01740ff828a00ec31c8075028a19e401dc1450542175c2da85ed1116210c44287d911064854177948903ce08441e683a906f2480490197412e3603fc0338141007602d4393815a84230b5c5cb41e78bae16d42f6888b108622143ec8883242a0bbca44851d00625dac1e683a906f2480490197412e3603fc0338141007602d40adc1750f9e1e640f38326828b012c10885b5054208640e0855700960864b909477079e27f436381452d8e369c6cd87d7241e1d3cbae414587821af429685cd1016056c386810703f20a6c13286e50996051433a82b88383012c0e0822d006217542f688850fb2369c1e78727168500c61e083650ec20c7468c870d05c23fdca28933507c606242f980310d5508b61d9900f110a1f646d3872116310866a448851291217542f688850fb2369c59386bd2e460f043b082e106ca0f8c99a831d1a3251447fb870d00621aac0fc822f19f20d2a108c677045a0a8435383b30b660f04a4483f90aae175c3b086212402344c0b580f50432056c11582110c96319a115c3cd1b4e08ac6cd4219853a189410c46a780ea08b2347c5ed26a60de40f0828711062214033920f0fb25dcc137890b064d19de116829d0ace00161fc83cd076616d42eb85ed110a13cc002422d854208b4a448c98845b0a842b383db0b6a52242eb85ed2df20a1c441872502d6483c4d287430a3a561411643378b6a0fe41e686c303ce0cda325c0ad06ca0c740d945b38b6a1a3a116c5d70b6a17b444287d907662d74143806709e608b218ac3e30ced0a86150864b062a16ca34dc3b70fb2486c97281c28d0f0f341db85d70bda0de414388850fb213cc00281428cf356bc2c245b3854256bc5cd83cd2e9a175c2da85b306f20a1c0f080f502d60d541ad963b1719) (q (ReplayFast.packedGroup 6 0x17bc48888850fb257a40a2415b81e603fc011803105e6052c2da80090326178c0c193830e4a1754af883c715ae1e1446a921b04ce1dba0a5c0ff004600c4179815b01e703cc01883e1004636bc3e89299002903ce07f803100460bccaf980f30ae213942f181830a9a1724204807f0226109c77f40f38ae213942f181830a9a0f9c079840900fe042c0a5415b8bc6060c9c1857109ca15340dc87610b9615040ad81df02ba102403f80c113d9056e2f18183270606e42b884e50a9a172c3b085410cfe1cec31184a9018257ca011c02302b605b40ed84d51751076e0188a7a82db174c4aa85b5004608240b641d98fb22214bc3416d80622b2a0adc0230ba600c4004815b0b6a05b40ec81db0a1217bc441920f1b0a2e0cb5a878d129a2eba0edc5d3006215844a6826d15020a4453941d9804e2dd453894ab09162dfa0b6c15b004600c400481d9012a3aec0b641d98b6a249c5b84163899e17ba0adc0310ba616d4af4815b07c206f46ac894d15ad056e2e995e90b6a008c018800902b6401c75d8ab682b757a42da8a9d1532035caf38946804700c407f80090046056c0b184d716ee0764bc78441176d07660ec8bb70d7a064475d8b8e83b31c245cf41638b6a056c2e980ff0bde220c442920f0fb2058c0ec87f1018a25346c2978f0b922e34a2f818124562db40ae84f50b3610b426341d982b6058cbc783e10b6a174c2f7888524361474018800916fe33c449186a10302012a0b1c5b50ba617bc441920f02b600240b18ebb1725058e4858b7082b7076c011c5d3006200242da802314e2056cbc78a81027649e453988c30302483ca2f841314dd056e018800914e2025675d8a74804700c42da80ff0b9207641f0978f00462b5c04a85610e5604ec93c88b91186232c466920f101e0fdcaa8945f06fa2ab40c0922b02ba012c2cd86a1050a0314263842d09ea2a3204ac51d006203fc00480270ac21cac45b84270afa06440ad86b90e364d1430e91f50dc23ab2011c00901fe00c42da81d92f1e174c04a894d2f1e0f842e485d30a3a158413685e91566220c0c0922b241e05742cc945f152a13d4011962d02c610b434093a50a3102562e485d3004e1e7c5528561152e5e5c0c0922b0dfe057427a859902c602520ecc031001207643308a9908822afa0ecc00901fe16d42e4851d0d7a15846b788850fb25dcc06289232456166c2668db11abd06462be85a282db00245c8850916e1056e2be84270b923a6c2748510829707b49504135a0da477429191c482030f2c0b6403181fe070409a815b0062064408081d9004e052c6348b890f6a0f644b241d9a12231c2080c1910062056c09a80ff03820764afa84530302175408083cf02ba07b4017809f073e06bc1aa855710ed07666348a251711064643380270882056a018c15b0062105c013403183b2056c09a80ff038200243ac8cf30ba205ac018819116f500c60c88031187107660ad88670276009a0adc0ff038207640ad82110432052e105814a843331fcb1f8c56842304d407f81c102b616d40ec83a9042257d422981810baa04041e7815d03da00bc04f839f035e0d542ab81e0842300246348c1b13ee2e220adc1d9026a03fc330886713b2009c2da815b0ac20844b1f8c7484230ebc4518b8117a6554406b825911aa1f1c3ec81c705ee0bc4138415b82b6314a105d5f508a606041b4810102ba267c1cf42099ec25e1a0ecc0ff038200240f885d50eba0764013894b1766096460141d999e605ac0c88c4d2c7e309a0e0d5f3020a04040f681830ae218640ec419186b20b64402413581fe029c01389d9026a064432f80ff13b2064409a80a7004e1f6c0e0945e82db0b1c302413581fe029c013816d180e08240c885d5026906462f181830ae213942a6935903b218cc0c84209814e05b4603802718ea0f6416c8d8511aa5a7c5db416d81fe029c01382092c7e20842ea816d0416315c5068b96841731c41d2872082db03fc410873d2c7e05b43a1800082db029c0b6420981fe029c41087da83b313940f441c190562352096c4d5199503fe0ec8daf025a03fc0e08c9883ef173435e872505a5076609681d901fd076e2ea895481ff04b407f8ad083b3175466e856110d907063598bb0825b03fc0e085d5025a07640048daf184507660048a9f187e175400485592bd62dda0e0c5af01fe05fc00481bd0d662dda0dec009153d05fe0ab835d13c505e61e783a911062214445920f0fb2210cbae81c513520abc19487a882130dacae8402386d2008a07fc867004e16d41d780ff245606042e8817906d204242ab85ed110a1f640e1814d03ed05e607f95fd10ce05e466e8c9902db3aec01340ff90ce05e40bf8daf19ba05e4433817f01fe05b466540ff82f2219c0bf85b50fe603fa0bfc17f1932009c0b8835718dd05c62ea95f1078e0e340c195f30b6a278c42c814d0aae56ec0b881ae82ff009c64c817f18ee2ee40e58c0882ff31bc6c292050c1105e64338027009f56b43ec804e82e3027c27e413b8ac204ea0b6c867004e2ec460083d904b20bd4b1f8ce082b758fc636414babfa326a09dc3590e5d04d663f8a0d178104260c0882481ff029c01380090bca5e3c0848c0d01fe105c5ec4109af1e36bc0538027075e00242f280ff026a1564084413598221b2c5ed410982ae138c18f8c0681ff) (ReplayFast.packedGroup 6 0x30846b28c14822f03fc04a8005022e002404a800501ea064c2da800907b6344c5ae87e5242a1f6490d80e7023e56b45ca8ca5246a14e43b7411f984a1a6c615411781ea173435e85b507b6344c70c8b5d0fca1fac39285572d9232842c287d911b25dcc91080c50d9a132c26486e509064c1a07fc09500462ca207ccb05165659bc59840d98c5a56b45f34029ac6600a204ac0f901b2175c00280f5079a074490a883b07f20254004963514e103e606c80950b6a175c00280f5079a074490a883b2e361f943ec92032e820ea41f983790aae5b5c004826f06aa053497191ff116d03660118ae7012a001401196b9268e25745344095800a02542eb80f5079a07442da83790752175c3104095812a03260118ae6812b008c04a800501922cfc6828af88193008c081810715ce008c0b683a90b6a002406c814b01ae013c3908ebb080a2d0458c8b43168e07b407d866d005d02560118ae7004617542da80952cf220ec41e8841241e1f6441c92032e8217b40a680c5019203cc08f40c98aae16d43ec9741018a008cac2972101925d742f3818903ed03263ec95ad2406486c1d48b5501f20f3c064922e81f705ec0ae40f98fb256c4ad68b54812b008c0b6400b8bae13540b140058016001404a88ab0baa16d42f7888500631f640184095800a002c0118009012a0f341fc8acb14f650b46cd40958b6a1754534862b2e821f6444288350bdd002e01180050012002c2ea85b516522ae46118b932bd25784af584fb0fae485490794471b2e1494179804f022e3262005c023000a00242da80f90baa2b9c1e683f914e2002c53e8095080a0d741798a8110b207942b58a7681f316d4002800901f2175c1e683f9153e50b40278ebb0402216456882f303ca228207cc6b30046001453440c985ee140a04bd5bd0ad61e9a002c0c90046025c002800916520f6c5c983b317ca323c61189dd0ffe096406b87d70fba20c490a920f0552203c16d82dd1a26365c910827f01f603e433286cf03e9001607f80c9012e0f6c2da85d5000a323c3ff87d70fb21c9c90788851936488443f85ef0ae213946d586cd07c62124b0280ad0272163c3834097804603240028b29012e1c240808c9e812f16d42ea81cb0ae213945c983b3190a077c35086bd193e15ac04b41df8b6a15ac2f68883110a36ac3ec8f2b1e31072e1ed88810bda220c90795511935054e2da83db13ba327c3938145882e11fa080c0ad0afa109c49985c90d7a18bc41140ff80462ca4064c14501fe03240568023079e04041d48153039600243168d0516ed054e0a981db87520f3c0e54153801230da080c009167e052c06b8ae68193051401183cf01fe16d40ed85d702a6032443a85ef09a22fc46828b9e8193175c5fc8ba9019204020a9c00902a615ac617416f801205bc3b88b3311c62d1c02d856b112105167ac8144829716d4ba087d9107a59e4585414581fe08240a281df0d5a052a0efc3a90b6a0f340ef85570ad620341e6872706ba59e40f08cb0828b00241058b730ad60512105c20b0ad608ac616420b875216d41e685d70d1d082601185b501b105be56e8b09144a2c4a06cc5d500120364442888b0fb2210cb3c8add1b4e2c220a5c3cd0295054e31685d7001204045bb40ff800a03fc10582090b6a00240a9816f0ad630bc0648b9e82a716d42eb83cf0956046c31687270422054cb3c42118ad618b40a5c5d70295082e00280ff0046076c104c0ad2c8d076e2ea8b3503b62b6c2b589aa83b72be408f810082db002458540ff800a05b42da85d701fe1f6444285ef0bda1f5c14e84ab023642942b581da83c320ec342833e82db028401185d50b6a0ea407f87d90fc2221446785ed0aae047c32e80ad084e05b424a8933253a131415f86d5018e15845ac41cb86ba22f20b6c0ad084e4e6c24a844703d903ce2be95ec800b001464c8567000a03cc2eb85b5001217b444287d902da30948cb87f082db001407985d70b6a17b444287d92b5a00240028c2281e7008c004816c800b03cc00281cb075216d41e685d706ba078445e80ad04c1002e1d483cd0bae56b40ab87d70fb225fc52c9215066e221490081d12f3e0b44033800b102d072e0048b76828b0ea42da83cd0bae002442c85ed06aa220c459962116dd00161e68005009e077c0e580c90412046c11583cd028908264068bfa8397077c2da83cd0bae046c25580c91d7658d42b58153841620ea064c1cb075216d41e685d70f2e0b1c4bf883b14b2071490a920f132e054c0a780c9240207443c2852501f600449dd41cb839608220a2c145053a16d41e685d7242a483c90087850a4a58d42b5820b9082076cb7342098752182419b883a83bf0ea42da83cd0bae181442c85ed110622143ec81c3038a0bc43d44005801230f42b3800483b70ea490a833703b500162eb81010009076e1e685d72402074403384db10c6002e3de87cd001505e62b08c4481e703cc0bc8023009e2d220bcc02302f103ce4db802301e505e60048567161905b6582815b809e2caa0a5c35d10b1051641d963481e700242da8add0baa35e41e7810102f203cc96740ff8b6a465cba040f38c5a2c0c36695dc80631ffc64740238062008c07980ff1b5e03bc56987d10f4103fe07f802300620bcc2f18183270603cc0a5815b028a135442a86b3175105162da87250baa))))) (q (q (q (ReplayFast.packedGroup 6 0x495c10d400b937e009a002c0090276008c2da811f000a01ec0058ae70bae025c538924d119a0fdc460409789aa579c6fd400b80122bbc540800b16fd01ee09d80c91751001608f813b00f603242da8009000a02b42be80dd0bae3d6409f80f52eda02e40f680f1035e10a40b58517039a1bfc3f28b7710be2eda002c13b0046032408f816f0b6a025c004800501862dcc4a883b102b9030e2eb84d10bde221490d927902a9001609d8005004601ec064811f02de16d404b8009174e2dfc1d784d10ad603ccaff80c31782077c5c6409780122ebc5ba8ae5173a175c04b416d89a243aa0a2c5b505ad03260a280c900f604ec5cf857d08462eda0aed58b08fd032609d8145176e07940644145af1e0012064c0c9027706cc0f785b502ba175c004813b2bee57a429b84d50fc2584c668413b82ba05b40f781b3001204ec0a28a2515ad051654e88fd028a2b3a09dc1bd0ac2110409d8ace836701ec2e58005077a05b40f780ef02ba06cc2eb878d0ef656d438581eb0d1207dc06695f703ea57aa0fbc07b02ba05b40f780050b961e34ada81b3077a1dec38581eb0d1203bc56588c10276035c0fac7d7202e483c3a58d9683df05741d985b5001201ec0d980052f1e05b40c886b903de05340e187d7241e48542be842315ae3b34603953f10f907be2be8e9b2542139c38d41b3801205b40d98ac32bee1f8446781ef197a493461741ef82da06cc0ae85d7000a2b0caf4978f113906ce0ae81b303cb175c2da809702ab16d42b58154836705742eb8629076616d40b6807b000a047c2b580c3029a175c2f68883241e365c39285d70bda220c90a83db2bfe1c9ca238ab3002a05ac1b485710aa214d40d9412b825641ea0b6c15d0bae00142da83730156575c0b6968883c3558463141dd8ad617b20b6c0c501ea5dcc3eb87d9242a22140e685ed02d63cb20aec07b02ba15f4002800906e61a4405882551b6212720aec023166a002401180dd02ba15ac08f85b502da49e446688390baa07742f4416d94da135c3588a6c82bb2c1c0b68a5e81bb001403d80dd015a15f40ae41df829a0da421740dd8046047c0b7800506e6008c00496892bae0374585851f07ba514c15e8335070a27220b6c4d70d6101ee03d802302da2ba400296a3177a00245bc8961088205120b6c1df02da01ec004804f0bae083c5bf41df809e00143c683bd0fd216bc03d800913f62dba0b6c02300f600240278adc822f0eb4606840118f503ce2eb8561125901ee0798005004600245a4807b022e16d4afb87e1119e04b667092791879045ebc785d7025a57a203dc07b15a203ce079811703be05b40f0857700121c742de41e1804656640048b130bae159c46e416d822e002403d802303c259bc52f85d702d907860278aa481134c4404441df822e01ec00a85590ba657ac2e98009009e05b63fb8aa4822f05b403d8117075a159c0fa416d80f60014bc780ef0f1a25bc03d80f3022e0014bc780ef0f1a008cb7f86c7202a270c2bb8ad2822f0014bc785af004600240b681170ace5b3ca55862c822f159c0ef40f38ace008c00480f303c207944a4811683cb07940f0c0f300f6008c00483b314d2175c0fa8695154903ce2d7807b000a008c00480f303c25e3caf5891d0bae241a0f0c5af14ca2a6c1d981ee81e716bc03d81e1000a5e3c011800903be0eb407981f58b5e07be0ab80c281e75bfc533815701e507962d781e189ae247208bc117160d077e52f813b1539058e0b18ff304f63fa20b1d1151c864562073c17d03120bb203dc00500f6155c07380ad02bb3d6409f837302c5039e0738009023e01ec011815d0ac215acae28b371406330c91788c3241e55ac23f417b8156575cb44802d805a06da0b1c0ad005a3a920aec56b1861039e2b3807a8187175c26185ec80f700141b980c307ba039c0c49453070a0d3439281df00f5030e03d85d7015600141b9811f0b6a05740b185ed018622140b587d9121e06b20aec07b023e16d4004817b02ab0f6c337407b815600141b9811f0b6a039c011800900f60eb40aa8189035a05345a795bd119a0fdc6c681c682ab008c0ae95bd119a0fdc20b8b1d1b22575a03dc37316262c340aa83b700f617540c483dd28a60af446183850c5a483c1a683d929dd077e2da8d5282c7175c2da85ed009e058c441417babfe307a0b1d20f0e6505765aa8813164505565898b0d12362c0a09dc5d70b62035c40040e7800a008c004811f0b6a039c027813b19d62d44ade85d70f4d04ee2da85d302c62d54160813b11862c74907945f057a2bea073c5b50766039c0ae8b0d189226741ed815481cf2c3c2eb80e682bb174c0ae816383de17b20aec5d30d2a2c4a08fd6a30009045e59e966f166d03fe326871a81fb062491840f38b62134420d856501e622142f485890b0e12da079c85d10d2162a073cc4d0d2a311204ac6970da6128445640438086078c12d80fc80f7544c589403187065132002c023012a01ec594800501ea344c01887e480f701ec07f85b5012a001407a8ab904ea2e4a03dc009000a02542ea80ff022e01ec0c985b501ea0f6c0e88b5d0fca1f6407381c3018a05342b580f3190901ee2da80f50d7a040408f87b300f601fc0e58e190ae23a4208fc5b501f6047c1d783db1a2638645ae87e50e4a1d0c2ab87d902fa07143f19380823f) (q (ReplayFast.packedGroup 6 0x8c0028011015a16d41e681db12da0d6c4798405183d00ae00289b900150066031802b000a002c0118011015a006447985b5007630544fd8c2480770f344b6835b182d00ae0118011015a013c0ed80631931008e002800b13b6001400589bf1652008c0158005001626fc2da85e50f2603641df803b06ca384c19240238056001400589bf002216d400c83cf10e2008c206403b80b6187c01d405b907620f4907926b0e2900ae002800b137e00ac03382ef01f200ac002800b137e019c5988417162a493446683f705de0044056805b1a2d019e0158005001626fc0ad8063800a002c00885e5126a05dc103869103f22492015c02b009e0bbc002800b137e16d40318067000a002c4df8011015a052c02dc05b026d019e1d783cf2c6e1c845914063880a2d5202dc107020602b42be81ed01f6240c21495f90a2e12740c4960911c222ba015c2ef000a002c4df8871018a052a011c35b11e62c0a006c8c3119a48541fb81d1227a1fc2005c011015a16d4002800b0bae008cbc880ed027e04f406280f5005618b41eb81d116ba1f943f585610fb223640068d172b0a307a015d6230fe1008e005802b00460f6c2da80630b6a1c9c202800d1885008e015800b07b60044056802302a500ae02d800b0b6a00ac031c2d7001a308a015c00b07b616d404180110016016c015862d000a1afc1e181c9015a16d42f2806700d6031414b82950272097ca5c80f502320de40dd856702f100ae31681c90b6a0014031974900560314611806b875225fcba0402b8d7e0f0c05682970272097c08c8cff00fe0552011c35d12d9002e0088005015a01ac0159791027e0314011800b0b6a2d3c68b87d9110a5e1c0068b0a804716d43f887d70fb21f849078885119e5e1c9269585004500ae03585b5000a00ac005862d01aa032c06cc405162500ae035802b16520f3cb1b8b4e8057013c0088005015a16d409f813d018a038406d81050fe200ac3ec813b107a59e464c406b800a03b400285b500b6002c03580d58c5a2c14065c3d9010501ae002805b0b6a0f3c03580838e4e0032035c00b1615016e027801100b60014056813f027a038406d802b193215f42e5813b035e225c03f850f0929016e1ae805a80cf0f0c080880b295e57ec34886d91249016e00880ad0b6a04fc0629768805709cc02e402398fe36bc5914011800a016c01189bf00225e44ad794ab07be00acb0f81e1186900ae0418b068023016c01185e500d61e4c06585b5000a26fc03385d50022035403a95850e5a274c646815f076e00aa06acc63080a3142008c5b5000a26fc03383db0e4e004407297af032a53cca6a9416819726e4002406b80b6001401189bf04ba00640878d5d0b6a01ac62e80750e5a2124942406b964a1d7458b402380b60014011979101da01aca8f85b50e4e0034617951f0b6a1c9c0418cbd082e26c40ae4083967a105c58b406b800a008c076979100b6002c65e841718b900462da8727002232344e9815c802316d420280111969019e59284051679008e03585e500461e4c02d800500ce1b0407287df02da128c88f402380b62f842ea806b000a1afc1e185b50bca019c07287df28f63c64087880b081605dc12f850707fa53cc345811919fe017449280232dba020c10986cd06aa4b3c08f83a91101019e5f08b35190a32b42da8727001a30bc008c0750b6a1c9c1d485d506ba59e4a6389e311365b4441d80cb01aa053c03393bb132e0042035c05b190a0014005835d1d7605c465c405b800a16d406c825d137e175402d83bb2f2252ac1ef81dd11062214935967d00d5016e0028233000a03642ea85b503ba220c442920f0fb205bc2b585b5000a26fc2ea81dd0366220c9079215053a046caff805b255a25a41ed9581255619bc0c689cb18fe1e8c08e85711131016e2da85d503ba220c9078885000a016c0de8b3124ce2c120dec90b122210145ac8725162621ec03541b39116210c442921b110615ac9268005137e16d4b3c81df255a2cc20b7c5b510e20064062974110fd0366002823301b105b6360816c81b303643168005001606cc0b797910ad616d4aff83d9163619bc63a41b3800a03b406c8005001605be2ea85b50ad617b4441920f0c5a0f64a2f800d161630dc61182a909a25d9a06cc005046603620b6c30f2f5d047e451915511024b3a06cc00501b2047cbc885d50b6a15ac0d985ec823f17542da856b0bda2214445921b10864934b3c8c9e81b3047c00286bf01da16d406c85d50ad617b444588432cf2323a06cc0050baa0ebc2da84d10bde22143ec81c5018a03540658295256e0ebc2da85d50bde22143ec81c3029a222c4218883241e4854b3c80d9165227744a240d98baa16d457980d9065a072a08fc005023e5e44b1f8daf0e7a00040de87ef03e2319208fc16f02da047c2da81cc82db17943c9816c83bf59e40c6416f8b6a05bc08f81cd8ad657fc632411f8bca047a0b7c56b000a1afc1e183af0b6a13442f888850fb207140628297071e57c42b584d10be2220c90789ad02dd06f62ea84d10b6a15ac2f481b391062214907921b249a21f20b7cbe528be326a0aac691049e5d4cba8413b8afa279a08fd5fd030227642c0882481e70d9419240dd8aba4362064c5b909fd030e1d289ba80cb155c0324097877a129203dc62d179d0036177800c8047) (ReplayFast.packedGroup 6 0x145884211800a2cba107c005191508360028b7c841700146234209800a30a2103c005189d08060028a7e83fb00145c541f7800a2f0a0fac00515d907c60028bb483df00145d641e5800a2e620f0c0051775077e00284dc83bb001451c41db800a337a0ecc00518e507360028ad48397001460741c3800a30120dec00517d506ee0028b4c832b00145ad418b800a3322081c005141503960028cb280e70014619406b800a2e92001c0032f02097492a88bf04460f8c03581f90f8a039436e828b0db6040ca6590f921d64374230807282071154039d08521f23f8c8558073212903961b588bf24aa000c12e924700d607e41f182e92f021f141dd82950316042c08180e50446101c99f82530342221a072c0f504460f8c12286df0d22091cb4084070e82532c95b8725032a3edc7a180e4832b001476a80e5032a4c442bd812508210656a1681948317000c14a820524aa01ac0fc82e9117e088c0dd8245048e4cfc09f818a8377000c14a820524aa01ac0fc82e9117e088c1b5933f04a602ac0c5c18b249d01ae35d969680bf02e409996628007000c1c288bf13725a641c84003917e02e492a825d07c6000c149805f00a207e407582eb1205000e35086bb000601aa0d9c5730bbe55f20cad1732bbe46020c6c7630eca028a0c3c8c1159505fe10183bf248e14c4a2841798706519203cc07908a102fe00280be82ef0efc1b8966d06160b5434582e5041905c699d869e82db0dcc00f8099030e20cc0d6857102d1056e08a8edc825b00141ce4117800a2bfc5908b110ad22d6a05bc00500ce03745978beb07ae329c00380b7185103760028067194e001406e8c59000e30a41ea80b681bb00140038c2921222fac1ec80b7800a583465540a7800a59bc66040958bb20f3c2e08635144a485490794471a26365c91087310a4e207c05b809480cf001403380a7000e312cb1c8cee814f019c61f80a706ba26a441e87d92b5a55542bd8cdc814f019c0ad8c3e80cf00140338007025a1e4c06e80a7022e42441ce4117800a0d7406e8007022e27641b5811e822f001476c800b0e7a45a4163960d1825029e0028007189e0f3caa8808d1326236c6238c3b1086276405396430cb201ea06ec005000e05b400283cf189e1dfcaa8406782e204b403395211ab60f3ca7d85d901ba58340cb811680cf05c409694fb2a420e9c6ad819702ee019c04682c7179505de5e88c1f058e35b20b8cebb02e105ce03f943e82e31cac585816f9c32053e07a9688825b053c096815f000a0f3c0b7963719dd05be00283cf0bb228fcaa880dd11ae20b40b6960d19da2f0c4df8c1313162764640416d800a0f3c395835d2c1a12345ad415f800a3102096c14f02be30fc09683a9079e554446a921b0fb205b42bd85c303aa166462185c10eda1bfc28a814d12e2071a0b6c3a9079e554446a84f311b21fac3ec85d90e56310c2e0808d161a07f470c412d8bc207541e7955111aa486c62185c1011a04b20afc14f1d76056e1e7963719c9055616c84b8829f0014003952d0f164d44aaa859f0ba215ec0a781538d7a0084167852b1e31053e5bb8153029e16dc0bf41539d762ee20a7c0dd1755052e2ee8e72828b051458687031625051638284ea827704ec3c48db923161d3c8fb413b8dfe21e46dc91ef0eaa463209cca651536258c5544137826e04e47dd84771f5104e623e847923c504de7da91ed08f6476a032c2b500ca04dc239846f235904de23d974a823f001438e829e823b00141668b7d0ca62e2a080c101021f00143e14107800a5aaa082c005197504060028abd14fe0b1c54940f9800a2a8c1ae8abc81ef439c7b3812f214d03b60028ce681cb386453240e1800a13dc62040d9800a01ec4b18bdc81ab1bec36b87388137088cb1e4083800a316475b8b2e80cf0eac046888d06b63062027d4c30ed901261ac8172804f001407b8c0480170014a6f4009993a00160028009004e002c12e8049009e0f9c06c83bf1cd606041b286170886536a027c005004e56bc02785b500ce020c3ca81f11629020e0028009004e56bc2f2855b01e5019e0a2804e800b002c002804f0092020c04d85b5080a019c611409b80ce310c2da804f03b2009c0028871018a16d40278a490e4d020e1dd808280cf019c2b0804e80cf002c06a809b004e001402785b51ade220c442920f0fb21fc40628d8501ca03849418ab30d82019a072c04f0882013c6b78883241e361444588432cf2316a070c02707a20eec3888d6e8137026c0278ebb009e110406a8c9e81b31cf4047804e81ab175401380050b6a17b444287d90fe20314438409b804e492c002406b84ba0f8c3e281f904ba0f8c3e29275045e026c1068292804f009c027c00500160f42013c51d004e01ac00283bb0831009e02780271d7601ac5f24083a8a6248a035c3d9000a002c426404f80160354041804f160218b40358004809f001404180d514ba18b41e88ebb15e63becbc78509009d03564758004819719943db40838b6a157c002406b88820f42033c9bd18d9018e60380f7169d016e82390450a42410a027c64517f500ee1f094d0805753b43bb4023870a5dba00cc1590dcd00461ec960c801b486c3ec83b719e2071c35080c528cd002e002800b13b6001400888f3003200ac01d8011004602b461185d70b6a0f6c00688948077))) (q (ReplayFast.packedGroup 6 0x32e209cc1050f164d44aaa857b02a6171cae480db21d60fa43eb80670b7e5d041b2972b0962433a09bc7d7107601d449589a918ba05341aa8d4a80c317741ed9215241e511c3c2958102d61c9403082f2824728940c5411787560f3c1f8883b0bba226c41e87d92db21704b1b81e681ef52a4bbb40e78bc2167406d409b82d6085c0408341047e026c0cf817d01ee04fc09e81230536535405c802f1b86014c032837306e2045cae485df064a16542cb85c70a8a1b9471683c505620acc07383a081ef026c0c1819f047e0d041aa8205041e57242ef81d50b8e0dcc1b8871d01ee05e498881370272126c2a4893e81ef1c7476a8eb100ca12744cd80f6841f026c0c1819f047e0d0410b816b06aa07341128ed5041e20ba112c1cd1daa370c0298065044e0b4c13783db288e0b6419d420f817205b2102c09b033e0d04107816d0bbe0754102420f847e0d040fe420586e21a7c3bc41fda9aa1b920bccaa715762afc6fb8a9882db04f434f81cc822f09bc107866b00e5026e94e823f033e126c04d834101b7317c297409b847e067c181407b87c6026a02ec0050f25002e005979103c9003603d82870f1a0574146400b8156002c1b6800b29f21b844c6400baf220014a7c83bb06e6497498e83e1015607f406185c1022e081411286e102f204f406d811900ba05b40d6800b029a0034b26422587760dcc98e925d07c202ac289813f027a036c67f41fd86e649741c783bb052602aca7c86e104a907960e680bf01860794382815e83cb07940e680c30ece02fc08e8793025a082c88285e303065a949c141e5823a07666d7812c823b073405f811d0432086c06183d5075e4934b1b88c30422012639683d506b20b649078829009220c43c1833d052e095cae1411d823a07620aad24d018504760e680c3017e55b4926815e821f1e2c74741078f22167a070c575035d031e1d783a90411030e076839d04fe01c405f80c307ce031caf8800a818f5e3c06186f701c207c408d80f9020e0f3c16680c6820f5e3c00440e1820e0ebc10440c787de20ec90787850b0627f2061d78f0d7a17340618009017e031c06cc2cb0385031e1d48353023603e40ec815f07de055441e40c3af1e043c08d80f9017e04b4410826d07ea20f43ec815f067e0d4c19b4071873a046c076827f2f1e02fc35e80d900e203d4b5c80c70186342c08e40c38dfe046cb5c92ff01f202fc3ba8009023a24d421f81f3044a038406184f70435038607082188187030c9228608823b4d1caea899103fa079410640c7817e5e3c40583a300120b6c41d9215029606ea038d78f023603e405f85cd00e2202c44b8383070e0aec0048217023a1a7c11e909680e35e3c08d80f90d7a0efc1e48915278e0004096869f0dca02c419480710daa0d2c06383b487931b7c34f8241057d0efe35e877d07060e1c15d86eb04821a7a1dac421116248a20f2c1e512c607d206cc39d023603b413f978f017e0454013901f00120b2c06c8296804f009c0dd43b181f242f213fc39d01da5a8c13f43a783ea0b2414b41cb83960b2412f427384e60b240fe8359041909ce139835900f507be08d80ef03de3f4213fc009079e046c07c8d1504fd0e7e0589646873b03b41ccc00503990e4610482cd041909d60778fcf03df033c13a81ee865b0fa4033432b8e061574ad543298cf6113a181c30306560ca41968f9686fb1cac40d43798c2a5f1a1afc5c7000909d606680d704e90d7633493f286a70f3c1ec81bc869b01cc382818a86971cb4137434580f60b2c104433f80f656b41324337875203e41f88337107a59c4134433787520fc4024883a84db0824136860f04cd047e3c9811e865b0cac2308fae86570c0c194847708be3e62194c47b08f2103a181c3032e0e11f423391bc864f1224a0e43258b2251c2019d35d006610da18fc5210a4641c218ed17122fe12c47ff431b87564d2a18bc067118d0c562c99426861f22bcae4430b82ca10ba0aeceb302b90ad611183e3288e0ad468943058aba138c2bc42f5879e253a176c5df0aea121a175c05328610b16029813e840307dc0028200856b03d40b5810906920e1419582c4855f1c0c2dc9792826704cc01642a18732024c18b417782fe080c0bb8a4b01b60b0c4d0420b8f261c7415c910481f3002407c82b506b602fc15040f980120d5417480f907520d74105820d055e20ec364807b04460f8c085941704310abe1ae83cf01f24854907955105e657f410c96111d9a0baa105c3cf07520b3406682af13fa20ec41e85bb241e1f641059551037e0bcc0a6842e85d70d7403d42e9817e0732085c3e304460604b4c963b04260ba408595a70f0207e2172c1590add0b76324864f0dd50b6e15582b507e1029e0c580a700e50b5e22588d31ba90b56248804d086d0b0623782c0800f0f8c39b8352800b001400342d3800a0d12168c00509b10b3e00284108583001426f42b9800a5a2a15ac0052c850aae0028ef2855300144e342a1800a2ac214fc00516d50a5e0028afe851b00146094287800a2612142c00519b509fe0028cce84eb00145664273800a2f72137c00518c109b60028c5884d3001463c4267800a328a132c005181509860028cec84bf00145df425b800a338a12cc005198908be0028b56845b001466b422b800a33ba113c0051675086e0028b208433) (q (ReplayFast.packedGroup 6 0xb047bb40698cd201a4156911c821b02e4992810d02250d5e2ef92bc869b1844227418b8de64a5c0c5871e8697004c21b431fa18a0c7c8764341a83a254c09e4335a1d6433c169827f066a43e2030c06110750cfe3958014867b3eec8f182a123a108f611e823f02390cee2e08e792bc10cde38e8f66866b5e2c86e413382660002194c32905a60b6486f4329a186028c860431f8292438218dd53b0633164445794f11ba10c3e1aa89c086130c2418791a7050e476a187c29904fe46ca184d1cb233205248e143058b8635f20bbc12b02c60a640bb421d8bbe0c9410e826c860744ec8a2828722ad0bf689c82a722690b7616e820885c70bcc16ec5d90e560bd216dc11b03c9019e23a806685b311c403342d789a6019a16ac46f00cd0b4e2368066858311e403342b78ac6019a159c46900cd0ac62338066854f119403342a188c6019a14dc46100cd0a6622f806685171174033428988b6019a143c45900cd09fe22b806684f710f4033427788fa019a137c47b00cd028e23b80668127028c04940858aba0212027c5b9009d09b62ba830e84af0f3c182417f86e205fa01cc039058101a6034835c846f4d440024137826e062a11ac38b0541086e32482d4832f065c0024143876e050a0fdc5dd0a7d063e0d0894282ab5074bc58064829311ac0334139a952039a064d38109ca07ea054c7d105e656d400a40498432086c039800b03ea0eb402480a880e701cc3c940a99186055410c40a3863e41bc29491ee812741a48e4852523a5021681f80c90e0616e41ba886b2a9500ee03385632f19006e00d82570d060bf4042813d0399006e11d803b056e006c37240858cae01640428683253e00ce301803280371a0c9f0801b297212fc01d82b10566095c04980591a66195c341826d014616640a48139042a0a2c054413985c60c24add40a3812604e201dc01b2972095c11b809300b234cc95586830cae4a6c051803b031e12ec9f28541046a178c72885ab11ee085211ac01b031e045475885a52555063e32b92ab04ae006ca5c80a30076120434193e125361a0c0c783951e32132c2a784a30b51063e04280b9046a046201dc5c5098200ea051d29b0d06028c0c793e081470164699801b2972095c04992ab0d06021401780b901464ffc9f0826d8a86151c4be40a38b8a00ee2d281cc8037095c04980591a661a0c17e826d04de141401d8277003500ee137850504da024c02c8d3304ae195c11d803b056e0acc1588309042a028c0a4cd33010a00bc48180c1039a09642d540a382920a24372403b8d06021404980591a6609b41378505253e143c95582570902195c17e823b25360a3c051827702320a6401d932b0bc6085434e892484ef02e406085ab04b204fc0e6426f846e1a0c17e92ab090206da136d2ab090208dc34182fd0a1a06da12bc68305fa3b5408d80591a661a0c04286570126095c05c802f04da3bac13793b325a64a7a137c4ed09de05cc3d7426d82364ca212cc683010a177c94f42578d060bf434f423381ce532c37442279a9a019a112d5fb2565088624a82178442019a107cebf00cd007e012801f02310196032849d00cd0816a0e82d683cf12cc9b7418b800a0ba20bec35f0b8e0ba20bdc72b15a505e63a182cd06f905de6e581771fca09e4804417784ee09ec8894139854e056209bc3c102471e2c3be411d89360c0c033410b85ba10da082c36b0215040e18e8ffb095e3ff2073c49711f6019a072c4a700cd036e20d8066814f0304404406b8b9217041db87d9243626040e28cf10b420dfa027c703009d019e0338c8529f2029c035878f00e700140f2406b814e1e44061810300d60d2c0738227023a036c512815d1c32039403980f528ee127a073c0a70f22030c2e083b718ba36bc12c804f2a6e0d32035c00b00d5029e3c880a701ca002c03582910245029e3c880a72bfa089c073810306c2057403940a78f2209643c880a701cf5e3c0c540a781ce089ca9b8767001601ac1a680a724f627640e640e786c23acc039406780ce2b0c0738b9f0f7e04dc65e40e7826e32f40738c5d0b82019c1e7810507d20d6c30388a913c65b642ec86ff029a0bcc90e8cb681cf05bc1d580e7027204140bb86c9178a5484b088b0682ef019c1e7810507d220ec41e920f2436554491782f30a1654c20b7c3630631039e1e796370272041409b83cf02de2cf4a908c5d06ae039c68a8cb482df04dc09c83a50bba34045fb89632c22317209cc067158504de082952d026e019c1e78ac3173e32b416696c0826f04142e3878b11de54ec03383e905e63aec61741338e560bca033c105027204cc0b7813700ce15ecb4480f51a2638643f2872b2436331c68f8cbe80cf04e4099816f026e036c1f4806706ca05ea09bc1050bbe57242ba85911b5604da0b7c105079e05bcae4857526ba16440f48b3d166e5b64a35835506b605346a58c5c82df04cc08283cf01b6548459e8b3913263aec1b58ae302ee2c1a099c10502de05e406d9521167a2ce404696892bae0dac59b857b026505e6ae485750b2217140f48b3282df04140b785df2b9215d49ae85910b8a36ac65a860b195d05be1e780db02de32c466380ab0466575c1b5802917460cd40d68bf5058e053418d416f8e5605ba09cc10526a21e2caaa857b02a632b408285c72b920f3c09c920f2aa2) (ReplayFast.packedGroup 6 0x5c9c17284c90452031427c83831a3205340e3948f0fad001e0c4947706ca52340be82e10b1e16444d29335000e1e4c39a92b30a9a15c42e7801901420b9421581f88213042408f90c504fe435208fc2d3053642fa076c11f01da07c42e083cf13fa073409482df02520f3c0dd86350bba483cac68725079e18d490a944702d60b841b289a50e02070c1c1923f0f2d04a61e785c113fa07340ee815f065a57f40ae81ba823f0f3c076963702de057a059c0ed0166057a084d0d121820a2487041019f5a0a2c8e340eb86060bf414482d92285036608d800b04e903561b580c181f2425a059d25f0011025e15c87fa810704d413e85250a42419a03bc6e100c901c6801900d05b2402a036c4150085018e0008d090e9e1d348764049a5fe05a2021c2db0086012401f953f0385012608d82e9007e002c00881f5052e08641b980972b3e0652021c03f00160b240f8403f807e0364004403f82360794024811b01f20044174800d01f6488c1b58223107e010c0f786bd00c60e1c131940d007e18c4198962e80c7046c6a393251ff10126004811b01f20044174804900e20aac3b382b911510126166811b05d2003491196330416010c1c8837b03c1010e12e88bf07861afc188400d801a15fc08d857700860bcc17480c701f20b74006857f0afa046c2bb804305e60044024864516923a3475b82688093046c174834500920b2c3228264809319141334043823600342bb857d0afe002c02481cb05d2070c164804303c10126006857f1d1a0b6a021c6450419003600685710086046c174800300160044024836905220ae4036927b00c501b60fb82c9051a025ca9f819480c70834b3781e0809300342b880430006018c08d82e901861d9c38e82b90016004420190b9009209cc1ef931d07460e1c2e096a10ed9018e1b98002801b010c001800d06d204b2006c00d0002046c001840300a31cac3e8400d808604b40019453070e0e14201800d0446362439f81a108910036001804308061c9408d82e9001600441d383330019010e001926f0aea000c490811b0fa253e2020cf9104fe3e7201bd1a9238a0a2c7d540038006018a01ad0e100ce4302001c0350aea15ec01b836b0006010a017cf9b04fe3ea2001c035006e01b4008800302361ad2001c68d06d615d42bd80a7044658cc0c2824b2952010410a802f2a5a22fc060800301724a4a020c11b00a20102036c68b06d6046c2ba801100da01cc05388b5044606749d2824b1252245c6a3407382363b547e4869e80db1a34345818d0236340c079817f045205c2031c0350aea0d82021c25304aa234c09c40358022046c174803701f24fbc1b581a30352030c3b380631e9e3d340a080731eba010c7b192ab1eaa01b4331807709e215c417985c101060b2c155821f0ffa1f24b1b8035298d020e041820880ef0ae419b407383463d3c0d48f4d06d6030c3b3811b05d201cc7b1829b1ebd01ce0a0823f048a3d547a98893000223847b380770571018e01b811b05d203e49f7836b01861d9c0d481a3025204bc0318073047e091476a905d209e4344846907b02820a2c44990c10002014c470972721ce01de27887ca80e70ab41ae93b500e61baa031c12f006e010c0b68ed521c2532c03384450dc9010e01b811b05d203e49f7836b01861d9c0b6841f0ae2082a020d6b92e0500de08d8043006e03e40314037823615c407c8037017e01da01bc11b01f214740d581a1034e1d9c82d904d00e20504191803701661cdc29d8735215e01bc0f58175216e1f3c3ea92b510064e8c844823920ea01046b440b3814a026408d8109069e040411c83c30d7e10741494071802201c203bc1ab023d018e0d581a7209a068482d81410086046c17482f300c616042788351215e01dc85a824720ea1f2ca1790b880ef0a24856937b21721f2c83a92b71b62494c0af870501d9018e0008529283a010c08d81ab01f242ba021c1a101aa05e476e811b0aea0bcc2bd80a5013206ac0d38011089a060c03182ff01d602cc03b827b037242c482790c102820a2402190e1048e41ea0dcc12704fe40820bcd05d024e406203bd0d1024e408a031cedd00c6046c179889f00ee58ec49140778d820d7c83c838125e6184430986d90625018e062811b05e603a405d81791a8e5b840dc83db0bb65d342dd81c50fae1f6490a883d03a23b34031807713662d920c1c78b0b8e54b42ff815301dd059e131825d01d1035600881a1035615d46878361014f01ec08480d51b1100460b380112a42029c0c1857503425eac1af41838022105414f8011014e060c058821c837306e416682cb16cd06e65ca82c917cd029e00885e102ce06e408d837506fa0dc41b695f1030657cc1c981af264e5a34053816886db004420a836c86fb0dd400895210bc2059c2ba93c507c20d7a1bac01124de0d8c1b6d52102ce0d7a1b1c57524fd0d7e39e87db00020b2c3a140a78b861394aa080a70b550a7e1b1801182ce00440e182cb00160022008c167023604041f08d5900220b240e1401182ce046c0808daf039654dc14f820d002207da0b3c3e702360d7caf8836d24de52ac4ac816686db0d7c1f395f106c754841b0c11b0b4d05e639e817900010d7e736810502590d761ae90c5051643521aec2b300ce42fa156cfd505663f6a089c1131ef20ac48a041138532)))) (q (q (ReplayFast.packedGroup 6 0x3d400f81d302d60b9c03e80ab10dd02760058043039a0da403dc09d0009002603d9791001102760c48300812f1bac374813d027e05cc09a811d1d6215f49da407b87d2010e03d800b039a0024021814f0295010e00581cd00861f943ec8f392bad01ee01381ba80e7044c7bd82a12285012e7bc914b04ee044cbc5914c8087002c1ce4027804e012c00581cd038204b201fc06f2e4d009e021804b025a15dc025812d007e002c0e68daf2be6034c013809f005601be02682c4808700fc025800b039a1954096403f8096076400581cd10ce0e6405b81c10415002e03d811b03ca00fc1b980430236002c13a80bf2f1e025c1cf8005002a0274039806e813b36c484c820521360a2c1448f57048e4282039c03f06e6010c84b811b001609d4bc780bf20e601cc10c81f5032a0bec93d4073807e0dcc005809d2bb201ca04ec043007e41cc08d800b04ea5e3c05f8097073e001400a8373212e069c0d0904b014e0be40e182070676083201fc2db023600fc06a407b8236012c0f2405d8e3a439a02ac24b00aa094a011c64f0ea5008670c8144800f058c1bb8ba8800b001caae807b000e01740028021027a04fc011802b00a6042a015c101293608ca011c57101f900860e6804305d202ca002c05d000e008c0028105004213942b885cb005501ee1b5805d000e02ac1d8405dad6a001e00385750ae201ec02e80ab0046001c2ba857100f601740d3804b004e3a841ee81892c9e0ae49e08223034501ee1b4802680bb001c2ba8571004e001c2ba800b00ba15c40c4807b1d3209441a78db10a76039a03dd2ab01ce52a412a405d800e15c42ba802303120dac02e802700f64f04955802e80f70f743c6920b057101769cf81ac800f001c07e402780ba0412003c189043a02ac0e6804300960dac003818900460a3c03d8115004e40e481b8299207501ee03d82230dbe07e4126865701d5001e0c4800706d614d2003c1892556001c1a78369060e22bc13681af0182019433a809c8183008c3c9880b0c4d001e39b92b3000e0276190816c800f0624ae4935d035e001cb6140238182177c0ea80c1013a1c743c58022813b0274060c02301820014066871d291a1e4a066c005031215c43c98369015606d2060c1cd0086035417480c106d20f7401181890f1a033429a92ab0e8203b2066c571031204c42a840c180461c743c6810480470dac06080cd01f2001438e82e1031203fc1a7802301564aac07b810182b2040207fc18b1442193437540f9820a0f741ff82910e39030606681890ae203e495585512a821cd439b858f01fe0734021813112e60ef406040ff831215c42a8873502a200149a195450156039207cc0cd03120b9c1a787350e6e15c407c95410b1e25cc09881512a8a03fc37541318ae21cd40e6804306164d0caa280ea81f306242b88535036903b6aa296af04a10336a7b80cd06ca154c38e40cd819a15d498f40cd8aea062418d409d800e5722044c3b7159616fc0e6879124de0dbc04e86010aea15ec0448ad2813b0734937836f06aa041c0768791159616fc0e680cd15a605ec39e82b723ea0274ad540cd839a36bca7b8a6114be03345a440ed9202073206cc29514f501860309678819b055cab140c7819e03345d4406f856e427a025c0c7037201bc0e683e50302002c021804b01b1031e03780c7001607c2063c06f06ce1a840dc81cd07ca0ecc06681810086075c07a80c710220a040f9962d1f9e0b0c111933c818f0fdc3d581bf26ae04c2037c00901da01bc0dc80f9039a0f3c68a82e92bfa0b3a037c1b901f20ba4063806f10420b8a0dcc9d900dd065e1ec967b0f0a1cac12d40dd8bb20f3c903958c80df0f94af8806f05be54dc082406f832e06043b383e501ba002c1b4962d08064a7438e82b9245e23341fb81b9039a010c06c914920c612ac037804b22a21b84168915c8373065c2e08181015606b40da814d0b02263c68d40dd81ba04120cbc197023604140dc81bd001607da0dec11b052204120dcc0cd02360414a4683e52bfa356411582611386081a0cbc1cd032e219c130828d07b216ec0dc95fd291a08ac4688206837357f443382df016d04160f2800905d2073402180c7020a057c07c835307da20f43ec81bc820b04140e680bf0416031c0e68767018603e402181b9079e0fb441e87d902be06f6ad681da8373082413382112b5a17743eb921503f64c6c0de41a3839a04540218027207905fe0bf90c082eb05d47d34185830a3dba0c1c183226d040608091aa833b109473d418d8d260a9433486d2830b4484145912482eb05d48d241839ef20a2c8a0417f9ebe0a2c868417d9eb60a8485f417985aa3d9209ac6e902e6039a01ac135006a3d6c1698f62806b09bc01a417585160b548e04035a18a0b5401a4171ab3a0dc4abf89ae82b3056413f82a11f2505667cf82d5233900be01791c31f520a2c8d3414185aa0b048d741398c7a190c8d14045a0f65dfc0228f86805f00bc8cc82a11f1d00be16a802e82070c740f38102826b00d47af412992f2433a08fc67512710286a5f82ff027d001e003857503120d9418c81b480330ca418f400785d206241b28007255614d41a7853b0369001ea46817d0f26001c0c485ad0b1e16442aa854d0e4a1cdc39a85710b9e1f7c0ac80192e9a1bac51086cd02b252341a994772642) (q (ReplayFast.packedGroup 6 0x2ec7e040bd84de438a05dcdbd1b6901ee226807b0895027e07b80f902a2113403dc611069501ce07c80f70a01010e24782fe8083010c7ce826f238900de01b804105aa0a848cd40718e56473200cc0ab003101be06980cc8033006409e404b80e6012a00cc019019a01bc09f80b9276a01e40968071023a50c425586df00f6027c86982a121bd027e08d8fa11ef63ec47d98f970d26199c0ef8863114e06343698f71053a33fa03dc07b003204fc03c80711ebe0ac4868407b803204fc03c807105820a647ae407981da02b4a5f40198032047c04e4071818204141a040678fea0272028c0f70e710036370800d00e2008c07c81a12e0a039c9e9806712a604f4028400d80e21b84072807b004602ec3e880bd0212008c07c81ab034e035c46980792802093430d8203013e4c44006872b227e454c169915e81af19349b8871d14624e1205ec071004602ec03d86e101ce02f446981a904a5007600e844c817b06b41b880230dc2039c46996190e7a093c0338cf71daa05ea04fc09f219502ee011834100f61b8405580e6813f439c16990f4810f0d04073407b80e203e4b82407180e21b8400c4071920a1b8408e806500d25c12036d41b083e04f2034c131010e055202ed7270436015c0db4007820a03dc0b680070162029407b843508660d340e54007800e02c402e8241049203dc066819703d2041406080b30262008c36f80770e3a42b4863908b2192432c03487490041017607b80b10031001e07b80b1003203dc082807b032a008c0de80b100ba05240988247049201dc0038017298206c4a5190d280bb03dc0588105018202cc011813100ba0064123907b0c86438c84e819d292e01dc38e4007852a001a02fc0e901de02f40de405d8156017405880db0b7e12ac17f802301ee017c0778a7d0256035c123807080bf02ac0588005155e008c07b806d052a017cb31406d8486091c1018aa106b245f416c917a80bf02ec0118d6b03b20a4caf88aa107760f0c5a48abb14022b6202ec0b109560bfc05580a5004603dc16b809f048e0924120907b2182036c0368d6b052a005cb31805f0176076414982bb02d20f0c858805d208a449c82b82f917960a8c8a5405d8eaa0172036c0b1004602ac25582ff05ae027c12382492182036c00280ef019e04ac0818ff1170e01b41ad8b94813f02c416b84ab05fe026407b814f02c2500c04f416181ee02c425582ff05ae053c04c91d523420a1ca0191bc829f008c372409f83aa0a9c16c919280ef1a4403b80f706e2027c3fa8076824b0a5409289911751027ea5181b480ef04c408280f7032e152c0a780b3144201dc1b8834280ef03dc0828161032e15340cc822100671924019406389ca071a00dc25300360952011c0f7019a1b840a781310046076c07b80cd00ca06940cc81b927da03dc443402381ee0334370802301ee0334098807703c24fb4031402380ee078407b81b1029e02b40988023019a1b840f38493013e07543aa830883cf152409d41e1829e02b4098802301ee02c4124801880ef03dc0d781b7013601dc0f0814f015a04c40f2d4b9049d078607b81dd8dc2033203bc0f700ee03320edc0571b29066e1b281a9032e066c082854d088e26bc1868161034a06e40b6826b0066019437081d703b23b5414a899114f5076607780bb2411075e2d280b90279027e0eb81d90532027a0ecd16d050e45d204ec09d2186434c13f90de83af45dc8bd827f22dd07560ea919f232a0a6c8d641d583aa46ec14491d483ab09fc16991c883970734272819903950026aae800883a72404004406180c200220e8d445001103860708008839b5d7c0044107820e00220e5c3050011071ea1e8008838b0d5c00441c386c600220e0c259001106ce0d980088247048c00441bda87600220ddc9830011043e0878008837309b400441a385da0022019c0330011065e1928008832b0c54004418f83aa00220c5cd11001106262cf800883030ce4004416daafa00220b5cd5b0011058e0c7800882bf27d400441579b3e00220a8cd230011053eae48008829754b40044145aa42002209ad26f001104c69ae8008825b4cac00441138e460022082c5df001103fe2fa800881fb15b400440f98af6002207bc575001103b62e1800881d715fc00440e58f16002206ac5e10011034e3c88008819b180400440c38bfe0022060c5fb001102fe2fc8008816f17dc00440b38b8e0022056c5c50011027e0a4916a80f7002403d957d015a027c86981d521be028413f90c2813f002403d957d015a00240ea80a1013b027486882872181027614c8149217d01ee3fa80092afa02b40ea80a10031019e03d80671f560b4c7de406780ce0b548f2407ba3723e4413791a880870a6c1598faa804f4c44498401f89320392005c397049d002601381bb0012030c005815f0b8255dc154815c8017002402183b90186002c0e6836f24160e346c987e5029e344a004c043291a002c1cc8043039a0af40e183d90012057c00f809d04020a1406b85bf00160e640138195075e0f640e6836900f608acac089c311aa09843ec969f038e053417b82f1104e0adc138409d804e0da403d809d2c1a08ba04ec09d12ca3acc116409d9d66097a03dc00b00f6073200fc027037602740058043039a0af40e183dd032e23641b487eb07f65a24013800b039a) (ReplayFast.packedGroup 6 0x3607b80ed09ca14440018005020a003424280c8801b03dc082801103020032008c063039a066400f400d81ee018c0b280ed09ca14443ad8003089e0192001c0eb026206cc00180b1036e06d400a8549001a019402b970f0275003607580b1000606dc0da8147032e00440d98131021e008c03b871d2982003200ac11d092a015c019401183863aac003c43b000d000e0d9813101d602c400181b900220514348826b00ca23d421c401181d6043c09880b100060384a9180cd0336065c082854d088e06e439281b300460034a608025002e046c09e80f502320a7401090e71ece43ec8538039219652e425a9080801b04fc00697032d720122006d3111596009c87384b31fbd000e075809b036604c4058869103ca0192000c001006a005400680e500050036006801501d603e40089705001e07440014011802a03ac07c80ad0022000a006c00101d601ec0bf400183560054000800d005203ac07b80f928020de4979810901f203dc1bc92f30e7a05140d081ab0dc219cc05381150992029404c8163113e017a006c0f90086000400a80eb0056500408480f70e7a03e402180eb001a06ac0d08241048e0b9c109829301de0242015c015035600a609a80f70265000607b8327002a06ac09a8029034203dc17980bd000100a607b80eb01f20de49798334802b02ac07580f9005600540728153046d005607580f7068204fc01580e301d603e407b8029007e10dc1bc8015008100a602280eb005604f409f80b9010e03dc017807301ce005401b86730e7a014419181450052188c37686d919fe04043708175030a138401e4045808a00ae07580f701f2028404b806d009e00ac017404f809e03ac07c80a101ee025c036810101ca034c18b404f81ee03ac07c80a1012e01b408086ff01ee03ac07c80a1012e04f409f80b90dc24c84b7b80f0805703ac07b80f90142025c09e813f068200ac07281008057191c05c80eb01f21c7438c937106e2188c08088e9016e03fc37086f507120e6c3e09716802b03ac07b8341010e03e40228015005e470c7d4803f05660cf200ac0f901d603dc1a0813d027e038c00a8749062e00ac01f8371015d00ae1b8820e802b02d4015400381f203dc02780010e7a074c03a80f700021cf40a2801501d603e4001807f193e2ca4044d265193101fe1d480dc80eb005455c8ad1011a2b5a027c0f7067d00d607580f7013e5e2c01a404581f2013c38e837101ee03e402796df274a03ac22584ab00ea021c09f852b00e6039c1078101006e191c36f86e10e3205d4022803d0dda08ec0c2832f0f7218ec8604075809e04d407b82f301f25b7c3cd404f81d603e405680e50023054c06140098012034c0728c9f191e01d41db82d7019e2ca406a814501d600440c78c55032e326402787032a26326c46680231cda57cc75583f717ca01fc99394fd01a20434611945917250026004808b011202cc05d8c8e816702cc59f810705ad02ce06a83e108064f14066408994d22ae4b1f808881170ea41e78009016602ec59f814502ae3194066818902521cb41ad855705a6022a05dc18905ad02ce53480d5028a055c55680cd01862b44396835b0aae02cc1578ad680130304004814b018e53aa004c009018201d603a83db019e02ec64f93d50c7e34542c687d7180e0d54b108c74817716fc1ed85dd076e37ec32d884b1c721f5c3f086a3095a1a9446a8997119e207c3c38785245e1bc40654075991e33443a388e70b8201d450087250e562fe46328c3710f60052004c0c10176041c16b8a1319a2057461b95a918ca4d7c0048014817703040e480b301760ef4adc815a8183030404480b31dda061c3eb921503a62ab473181a315a502260448ad681832ae45658075155a030456b8117144a50b40b78a7a81832b2c55c8075155a0ea41ed80b30296061c53d87d712fe366c90a8a8d06aa0ad205fc4e70de606ea05ec6f920c101f603e8110815f02bc05e917504de45e205ec2b3054245f2020c04123ca3ef415091d281775e3c77680ee815f3e047bf829b1f0501ce0398182808b00f4073907b030601140ba81e3027209e433285eb277a1bb437788a5005e1e9432394910e3501ee0be827f00f502462648124810f024407c80eb015e02ac12a94a9010d02be05580eb01ee01b407c803f015d024607581ab01f2024405080f7012e01b4057c0af02f9025e09e80e7012e532c00686e4816b034c085402b81a600aa048c0f901d60244a5480b4812302ec07581ab027e4ed407b80bd00da024205ec1ab010f03ac07b8086817706ac09f80e3027a03e407580b52e4e0dac0fe824e816b06ac07580af01ee0d040be40af81d609fc07b8341015601ea048c6e102b101ee16a8f5c80e701cc13f82d51eed01ce7ba82a1226900f601e8f650542438a01ed0d7007a05e4871403d807a01cc03d8091013e47ac16091e0812301ecbc587f9002604c4b93407b807a46dc33a8073234605440a04073807a3e347dc86490cea01cc057843480e702b433a86491a4a380cbc587f925560c8408280131ee63d2c21b80fd038a12f47d280bf1e7e048436f80b50c1a3efa01ec0bd1f1a00f47d880a31f4900f6039807b01fa52a47b686370a7a3d4429d90fd0a6604146928e0327663cfc955803d1ee602443fe92b503fe0bbc3a28fc12726089203dc07b0a0e))) (q (ReplayFast.packedGroup 5 0x176c00080eb020e0044056800b001e046c000810702961af409b8b7103221abc5ca40118e56365c46a8c9f00d60222002c001001603ac0588691000a0194187801a8007002c00181451245002e00081070006002c179400f801e002e00085a501d602ac0eb8f5900061a44002817100ca05cc3728eb100160704089400f8002041c2ec800f15720edc000869101d602c403280050006006c1aa817b05e9003e002843b00021a4407580b100ca001c0838c9f0bb20f3caa8825711aa2b643ec80ed084e062c5368061030e23cc552400d846a03ca003c00101ca0622002c00101d602c41414001800e0004037800500060334006800f042e0474370815f1daa4adc008400f80320bcc1b5819f04921cf4007400d80065e2ca0e800311a6000400c806f000a019400680ad02be04b44a9844d08965044a7382312e06004c0d7957502ca005a006c0690a01001e006800700065e2ca0e801a801f024c041829b014601c2003c001044e00340078059000d003e0078001000a005476a8010802b00040ee4011803205dc06c400f801e0036001800102aa0032007c04d000d0036000809c800f00040ca80cd000a0174a1886e1223d00160008005044e001c023800d2e4e001404e400d800e00140068db3013900360b58019000e011c1208003018a4d3c00687250e7a19cc00781d301f60dac39c814d02ca066404c86fb05ce227c1a4812303260f1c0b685d10f0a23543ec81be801b000c00c80cd011e1f42003c0050032000c10b811d000e01e49da80532e4e05ac054800d0022005404188bb00b5005639e800f01f605941b59223005a06d444f834700a90046002811d019a1b7c003800d0032000c10b8079276a02a4029972701ea00ec39e800f01f605941b592232bba06d444f933700a9003e05f8a06801b00640028217276a001c029811d2e4e05ac06686df001e037c006811500fa255c122802c801b000c00c8005042e014c08e972702d64ed406680d30dbe001c00780110096003406f80151a06005e4e88ab914ba01845414015847a06d40db808103d9004615f803102ce08ec149400f8006001408e80cd0dbe012c06980e50032085c03c93b50152014cb93816b29d22624074800d004a29ec55c800f057e577411e95c0801f0b1cb708095152900367a4812f024e0a647a34007842e0bac08e40058006001400c94e908990016001800528225e2c429400580320072001c10501ee05b40018005000e04c4218826b000e000c098800f259603dc49f4007801a000c07b80070022085c3fc94a301ee04140cb885b036a0dc4b6140118006001c07b8066800f03dc03280070211) (q (ReplayFast.packedGroup 3 0x2ca400380050002041c005800d191e002c0008107001e046c0678009193e03940a580ef202100362e083b70bb61cac1ed8eb324ca560470c88d511b21f6427987eb0286073a003c005000e0f6c0018001020e002c00785d90e560f641ea8af3162a004459887091656021438186450656053493d8b0506aa003457040118002041c005800f000602b408d8010800f002c4af80068023052c35e813703222c143578b2a800f00140098005002a002c00080eb020e001c008401580060004083800b001e03ac72c83b31b022cc4595896b0301004e0018001020e002c0098ae102962cc4aa8870911aa573459540138016) (ReplayFast.packedGroup 0 0x40838003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38302 : (runProg 6 (evenMask 217) (s38302,get4 s38302 0) p38302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h60 h63 h64 h76 h78 h80 h84 h88 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38302 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R Z6991 u64 64),(R u1 Z3 1)⟩,⟨Z908,(R (R Z4560 u39 39) u103 103),Z908,Z908⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5559 u39 39) u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6328 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z128 65),Z3756,(R (R Z7408 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1118,Z4811,Z1118,Z1118⟩,⟨Z1846,Z5700,Z1846,Z1846⟩,⟨(R u113 Z2616 113),(R Z6478 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z328,Z4016,(R (R Z7484 u16 16) u80 80),Z328⟩,⟨Z1328,Z5233,Z1328,Z1328⟩,⟨Z2161,Z5976,Z2161,Z2161⟩,⟨(R u60 Z2957 60),(R Z6624 u104 104),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u76 Z544 76),Z4394,(R Z7709 u104 104),(R u76 Z544 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5443,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R Z2289 u124 124),Z6134,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6831 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3563,(R (R Z7072 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z960 u20 20),Z4600,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1735,Z5598,Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z6366,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3813,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u84 Z179 84)⟩,⟨Z1152,Z4831,Z1152,Z1152⟩,⟨(R Z1894 u39 39),Z5732,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2734,Z6524,Z2734,Z2734⟩⟩,⟨⟨Z357,Z4206,(R Z7589 u104 104),Z357⟩,⟨Z1359,Z5253,Z1359,Z1359⟩,⟨Z2197,Z6008,Z2197,Z2197⟩,⟨Z2997,Z6668,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z600 76),Z4446,(R Z7742 u104 104),(R u76 Z600 76)⟩,⟨(R u93 Z1499 93),Z5466,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),Z6184,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,(R Z6856 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R (R Z7117 u64 64) u88 88),(R u1 Z43 1)⟩,⟨(R u84 Z1025 84),(R (R Z4642 u39 39) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1788 u39 39),(R (R Z5627 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2531 49),(R Z6404 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),Z4859,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1968,Z5769,Z1968,Z1968⟩,⟨(R u120 Z2776 120),Z6558,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4248,(R (R Z7652 u88 88) u104 104),(R u1 Z408 1)⟩,⟨Z1394,Z5278,Z1394,Z1394⟩,⟨Z2229,Z6048,Z2229,Z2229⟩,⟨(R (R Z3050 u124 124) u127 127),Z6729,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4490,(R Z7772 u104 104),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1533 93),Z5497,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6248 u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3392,Z6875,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3675,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z4772,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,Z5667,Z1824,Z1824⟩,⟨(R u49 Z2578 49),Z6440,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z285,Z3931,(R (R (R Z7462 u16 16) u80 80) u104 104),Z285⟩,⟨(R u93 Z1281 93),Z5211,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,(R (R Z5821 u39 39) u103 103),Z2083,Z2083⟩,⟨(R u120 Z2877 120),Z6590,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u76 Z499 76),Z4341,(R Z7683 u88 88),(R u76 Z499 76)⟩,⟨Z1440,Z5421,Z1440,Z1440⟩,⟨(R u60 Z2248 60),Z6086,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6786 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z830,(R (R Z4523 u39 39) u103 103),(R Z7803 u104 104),Z830⟩,⟨(R u93 Z1582 93),Z5532,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3458,(R (R Z6944 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3525,Z7004,(R u1 Z11 1)⟩,⟨(R u84 Z923 84),Z4568,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5566,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3763,(R (R Z7412 u16 16) u80 80),(R (R Z162 u12 12) u20 20)⟩,⟨Z1128,Z4816,Z1128,Z1128⟩,⟨Z1853,Z5711,Z1853,Z1853⟩,⟨(R u120 Z2660 120),(R Z6486 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z334,Z4023,Z7497,Z334⟩,⟨Z1341,Z5238,Z1341,Z1341⟩,⟨Z2177,(R Z5984 u88 88),Z2177,Z2177⟩,⟨Z2965,Z6636,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z548 76),Z4404,Z7716,(R u76 Z548 76)⟩,⟨(R u93 Z1487 93),Z5448,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),Z6142,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6841,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R (R Z7076 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u84 Z970 84),Z4615,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1753,Z5603,Z1753,Z1753⟩,⟨(R u113 Z2518 113),Z6378,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3821,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u84 Z183 84)⟩,⟨Z1161,Z4839,Z1161,Z1161⟩,⟨(R Z1920 u103 103),Z5741,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2757 u56 56),Z6534,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z365,Z4215,(R Z7607 u104 104),Z365⟩,⟨Z1364,(R (R Z5260 u39 39) u103 103),Z1364,Z1364⟩,⟨Z2209,Z6016,Z2209,Z2209⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6690,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u76 Z607 76),Z4452,(R Z7746 u104 104),(R u76 Z607 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5473 u39 39) u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2326 109),Z6196,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,(R Z6860 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R (R Z7151 u64 64) u104 104),(R u65 Z63 65)⟩,⟨(R u84 Z1035 84),Z4652,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1811,Z5636,Z1811,Z1811⟩,⟨(R u113 Z2551 113),Z6414,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3876,(R (R Z7449 u16 16) u80 80),(R u14 Z255 14)⟩,⟨Z1204,Z4866,Z1204,Z1204⟩,⟨(R Z1973 u104 104),Z5781,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2780,(R Z6566 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),Z4320,(R Z7657 u88 88),(R u65 Z440 65)⟩,⟨Z1407,(R (R Z5285 u39 39) u103 103),Z1407,Z1407⟩,⟨Z2235,Z6060,Z2235,Z2235⟩,⟨(R u60 Z3056 60),Z6741,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z724,Z4494,Z7776,Z724⟩,⟨(R u29 Z1554 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),Z6258,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3413,(R Z6920 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,Z7364,(R u1 Z100 1)⟩,⟨Z1091,(R (R Z4776 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1828,Z5674,Z1828,Z1828⟩,⟨(R u49 Z2588 49),(R Z6452 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3990,(R (R (R Z7466 u16 16) u80 80) u104 104),(R Z294 u78 78)⟩,⟨(R u93 Z1293 93),Z5215,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z5838,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z6598 u64 64),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4350,(R (R Z7687 u64 64) u88 88),(R Z510 u78 78)⟩,⟨(R u76 Z1445 76),Z5425,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u60 Z2256 60),(R Z6098 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z6791 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4530,(R (R Z7816 u64 64) u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,Z5536,Z1606,Z1606⟩,⟨(R Z2456 u64 64),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3464,Z6952,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3533,(R (R Z7015 u64 64) u104 104),(R u1 Z18 1)⟩,⟨Z927,Z4584,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5575,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3769,(R (R Z7419 u16 16) u80 80),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1142 u88 88),Z4820,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1860,Z5718,Z1860,Z1860⟩,⟨(R u120 (R u84 Z2673 84) 120),Z6500,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R Z348 u103 103),Z4042,(R Z7509 u88 88),(R Z348 u103 103)⟩,⟨Z1349,Z5242,Z1349,Z1349⟩,⟨Z2183,Z5992,Z2183,Z2183⟩,⟨Z2989,Z6648,Z2989,Z2989⟩⟩,⟨⟨Z555,Z4430,(R Z7731 u64 64),Z555⟩,⟨(R u93 Z1491 93),Z5455,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6152,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u120 Z3310 120),Z6846,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R (R (R Z7081 u16 16) u64 64) u80 80),Z35⟩,⟨Z981,(R (R Z4624 u39 39) u103 103),Z981,Z981⟩,⟨Z1759,Z5610,Z1759,Z1759⟩,⟨(R u49 Z2523 49),Z6386,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3830,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1186,Z4844,Z1186,Z1186⟩,⟨Z1937,Z5755,Z1937,Z1937⟩,⟨Z2768,Z6542,Z2768,Z2768⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4223 u39 39) u103 103),(R Z7633 u88 88),(R Z374 u16 16)⟩,⟨Z1370,Z5266,Z1370,Z1370⟩,⟨Z2215,Z6024,Z2215,Z2215⟩,⟨(R u63 Z3016 63),(R Z6698 u64 64),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4473,Z7750,(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1507 29),(R (R Z5481 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z6210,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,Z6864,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R (R Z7199 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z1039 84),Z4676,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1815,Z5653,Z1815,Z1815⟩,⟨(R u113 Z2555 113),Z6422,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z263,Z3880,(R (R (R Z7453 u16 16) u80 80) u104 104),Z263⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z4876 u39 39) u103 103),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2041,(R (R Z5794 u39 39) u103 103),Z2041,Z2041⟩,⟨(R u63 Z2805 63),Z6574,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u14 Z466 14),Z4329,(R (R Z7664 u88 88) u104 104),(R u14 Z466 14)⟩,⟨Z1411,Z5292,Z1411,Z1411⟩,⟨Z2239,Z6068,Z2239,Z2239⟩,⟨(R u60 Z3066 60),Z6774,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4508,Z7784,(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),Z5519,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z6268,Z2382,Z2382⟩,⟨Z3425,(R (R Z6935 u16 16) u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,Z7386,(R u1 Z104 1)⟩,⟨Z1099,Z4800,Z1099,Z1099⟩,⟨Z1832,(R (R Z5681 u39 39) u103 103),Z1832,Z1832⟩,⟨(R u113 Z2602 113),(R Z6460 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4001,(R (R Z7472 u16 16) u80 80),(R Z298 u78 78)⟩,⟨Z1310,Z5223,Z1310,Z1310⟩,⟨Z2136,Z5954,Z2136,Z2136⟩,⟨(R u49 Z2901 49),(R Z6608 u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z531,Z4370,Z7692,Z531⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5432,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u76 Z2272 76),(R (R Z6112 u16 16) u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3183 u61 61),Z6811,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4546,Z7830,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5543 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6312 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3489,(R (R Z6974 u88 88) u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R (R Z7053 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z953,(R (R Z4592 u39 39) u103 103),Z953,Z953⟩,⟨Z1712,Z5591,Z1712,Z1712⟩,⟨(R u113 Z2510 113),(R Z6354 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3794,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1146,Z4827,Z1146,Z1146⟩,⟨Z1868,(R (R Z5725 u39 39) u103 103),Z1868,Z1868⟩,⟨(R u49 Z2694 49),Z6512,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4198,(R Z7576 u88 88),(R Z352 u103 103)⟩,⟨Z1355,Z5249,Z1355,Z1355⟩,⟨Z2187,(R Z6000 u104 104),Z2187,Z2187⟩,⟨(R Z2993 u124 124),Z6658,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4439 u39 39) u103 103),Z7738,(R u76 Z593 76)⟩,⟨(R u93 Z1495 93),Z5459,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),Z6162,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,Z6850,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R (R Z7110 u88 88) u104 104),(R u1 Z39 1)⟩,⟨(R u84 Z1018 84),(R (R Z4629 u39 39) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1763,Z5619,Z1763,Z1763⟩,⟨(R u49 Z2527 49),Z6394,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R (R Z7441 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1194,(R (R Z4851 u39 39) u103 103),Z1194,Z1194⟩,⟨Z1949,(R (R Z5762 u39 39) u103 103),Z1949,Z1949⟩,⟨(R u120 Z2772 120),Z6550,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4231,(R Z7645 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1380,Z5271,Z1380,Z1380⟩,⟨Z2221,Z6038,Z2221,Z2221⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6710 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4482 u39 39) u103 103),Z7757,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5488,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),(R Z6230 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3373,Z6869,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z4702,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,Z5658,Z1820,Z1820⟩,⟨Z2574,Z6430,Z2574,Z2574⟩⟩,⟨⟨Z270,Z3885,(R (R Z7457 u16 16) u80 80),Z270⟩,⟨(R u29 Z1255 29),Z4887,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2051 u39 39) u56 56),Z5805,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6582,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4336,(R Z7668 u88 88),(R Z483 u12 12)⟩,⟨(R u60 Z1417 60),Z5301,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2243,Z6078,Z2243,Z2243⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6782 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4518,(R Z7799 u104 104),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5525,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6280,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3452,(R (R Z6939 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R (R Z7402 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1108,Z4804,Z1108,Z1108⟩,⟨Z1836,Z5688,Z1836,Z1836⟩,⟨(R u113 Z2612 113),(R Z6470 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z314,Z4008,(R (R (R Z7478 u16 16) u64 64) u80 80),Z314⟩,⟨Z1321,(R (R Z5227 u39 39) u103 103),Z1321,Z1321⟩,⟨Z2156,Z5964,Z2156,Z2156⟩,⟨(R u113 Z2933 113),(R Z6616 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z539 76),Z4384,Z7699,(R u76 Z539 76)⟩,⟨(R u29 Z1470 29),Z5436,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2279,(R Z6122 u88 88),Z2279,Z2279⟩,⟨Z3206,(R (R Z6821 u88 88) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R Z904 u20 20),Z4555,Z7849,(R Z904 u20 20)⟩,⟨Z1639,(R (R Z5551 u39 39) u103 103),Z1639,Z1639⟩,⟨(R Z2482 u104 104),(R (R (R Z6320 u16 16) u80 80) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3496,(R (R Z6981 u64 64) u88 88),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R Z6993 u104 104),(R u1 Z4 1)⟩,⟨(R u84 Z920 84),Z4561,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5560 u39 39) u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6330 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z129 65),Z3758,(R (R Z7409 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1119,Z4813,Z1119,Z1119⟩,⟨Z1847,Z5708,Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R Z6480 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z329,(R (R Z4017 u39 39) u103 103),(R (R Z7486 u16 16) u80 80),Z329⟩,⟨Z1329,Z5235,Z1329,Z1329⟩,⟨Z2162,Z5978,Z2162,Z2162⟩,⟨(R u60 Z2958 60),(R (R Z6626 u64 64) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u76 Z545 76),Z4398,(R (R Z7711 u64 64) u104 104),(R u76 Z545 76)⟩,⟨(R u93 Z1484 93),Z5445,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),Z6136,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6833,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3564,(R (R Z7073 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u84 Z967 84),Z4602,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1736,(R (R Z5600 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z6368,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z180,Z3816,(R (R (R Z7429 u16 16) u80 80) u88 88),Z180⟩,⟨Z1154,Z4833,Z1154,Z1154⟩,⟨(R u109 Z1905 109),Z5733,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2742,Z6528,Z2742,Z2742⟩⟩,⟨⟨Z359,Z4207,Z7590,Z359⟩,⟨Z1360,Z5256,Z1360,Z1360⟩,⟨Z2198,Z6010,Z2198,Z2198⟩,⟨(R Z2998 u124 124),(R Z6670 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z601 76),Z4447,(R Z7743 u104 104),(R u76 Z601 76)⟩,⟨Z1500,Z5467,Z1500,Z1500⟩,⟨(R u109 Z2323 109),(R Z6188 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,(R Z6857 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R Z7137 u104 104),(R u1 Z44 1)⟩,⟨(R u84 Z1029 84),(R (R Z4643 u39 39) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1789,(R (R Z5630 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z6408,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,Z3873,(R (R Z7446 u16 16) u80 80),Z244⟩,⟨(R Z1199 u88 88),(R (R Z4860 u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,Z5772,Z1969,Z1969⟩,⟨Z2777,Z6560,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z420 1),Z4314,(R Z7653 u88 88),(R u1 Z420 1)⟩,⟨Z1395,Z5279,Z1395,Z1395⟩,⟨Z2230,Z6050,Z2230,Z2230⟩,⟨(R Z3051 u127 127),(R Z6730 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4491,(R Z7773 u104 104),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1535 93),Z5501,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),Z6252,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3395,(R (R Z6886 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R Z7340 u88 88),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z4773,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,Z5670,Z1825,Z1825⟩,⟨(R u49 Z2579 49),Z6442,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z286,Z3982,(R (R (R Z7463 u16 16) u80 80) u104 104),Z286⟩,⟨(R u93 Z1286 93),Z5212,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),(R (R Z5823 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6592,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4342,(R (R Z7684 u64 64) u88 88),(R u76 Z500 76)⟩,⟨(R u84 Z1441 84),Z5422,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 Z2250 60),Z6090,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6787 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4524 u39 39) u103 103),(R Z7805 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5533,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3460,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3527,(R Z7009 u104 104),(R u1 Z12 1)⟩,⟨(R u84 Z924 84),Z4569,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5567,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3764,(R (R Z7413 u16 16) u80 80),(R Z163 u12 12)⟩,⟨Z1139,Z4817,Z1139,Z1139⟩,⟨Z1854,Z5712,Z1854,Z1854⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z6488 u88 88),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨Z340,Z4024,(R Z7500 u64 64),Z340⟩,⟨Z1342,(R (R Z5239 u39 39) u103 103),Z1342,Z1342⟩,⟨Z2178,Z5986,Z2178,Z2178⟩,⟨Z2978,Z6638,Z2978,Z2978⟩⟩,⟨⟨Z550,Z4414,Z7720,Z550⟩,⟨(R u93 Z1488 93),Z5449,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z6146,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u120 Z3304 120),Z6842,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R (R Z7077 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u84 Z971 84),Z4616,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1755,Z5606,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6380,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3823,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1164,Z4840,Z1164,Z1164⟩,⟨Z1924,Z5745,Z1924,Z1924⟩,⟨(R u120 Z2762 120),Z6536,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z366,Z4216,Z7616,Z366⟩,⟨Z1365,Z5261,Z1365,Z1365⟩,⟨Z2210,Z6018,Z2210,Z2210⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6692,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u76 Z611 76),Z4462,(R (R Z7747 u64 64) u104 104),(R u76 Z611 76)⟩,⟨(R u29 Z1504 29),Z5475,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),Z6198,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3337,(R Z6861 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z64 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4656,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1812 u103 103),Z5638,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),Z6416,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3877,(R (R Z7450 u16 16) u80 80),(R u14 Z256 14)⟩,⟨Z1209,(R (R Z4868 u39 39) u103 103),Z1209,Z1209⟩,⟨(R Z1974 u104 104),(R (R Z5789 u39 39) u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2785,(R Z6568 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z455,Z4322,(R (R Z7660 u88 88) u104 104),Z455⟩,⟨Z1408,(R (R Z5286 u39 39) u103 103),Z1408,Z1408⟩,⟨Z2236,Z6062,Z2236,Z2236⟩,⟨(R u60 Z3060 60),Z6743,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4505,Z7779,(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),Z5514,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),Z6260,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3417,(R (R Z6932 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,(R Z7370 u104 104),(R u1 Z101 1)⟩,⟨Z1095,Z4777,Z1095,Z1095⟩,⟨Z1829,Z5675,Z1829,Z1829⟩,⟨(R u49 Z2589 49),(R Z6454 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3992,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R Z295 u78 78)⟩,⟨(R u93 Z1299 93),Z5216,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z5841,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z6602 u104 104),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z512,Z4352,Z7688,Z512⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5426,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u60 Z2259 60),Z6106,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4531,Z7818,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1611,Z5537,Z1611,Z1611⟩,⟨(R Z2457 u16 16),(R (R Z6306 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3465,Z6956,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,Z7017,(R u65 Z19 65)⟩,⟨Z928,(R (R Z4589 u39 39) u103 103),Z928,Z928⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5579,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3773,(R (R Z7421 u16 16) u80 80),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1143 u88 88),Z4821,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1865 u104 104),Z5719,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2682 49),(R Z6502 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4043,Z7534,(R Z349 u103 103)⟩,⟨Z1350,Z5245,Z1350,Z1350⟩,⟨Z2184,Z5994,Z2184,Z2184⟩,⟨Z2990,(R Z6650 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z556,Z4434,(R Z7733 u104 104),Z556⟩,⟨(R u93 Z1492 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6154,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6847 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7082,(R u1 Z36 1)⟩,⟨Z982,(R (R Z4626 u39 39) u103 103),Z982,Z982⟩,⟨Z1760,Z5612,Z1760,Z1760⟩,⟨(R u49 Z2524 49),Z6388,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3854,(R (R Z7437 u16 16) u80 80),Z194⟩,⟨Z1191,Z4847,Z1191,Z1191⟩,⟨Z1940,Z5756,Z1940,Z1940⟩,⟨Z2769,Z6544,Z2769,Z2769⟩⟩,⟨⟨Z380,(R (R Z4224 u39 39) u103 103),(R Z7637 u88 88),Z380⟩,⟨Z1374,Z5268,Z1374,Z1374⟩,⟨Z2217,(R Z6026 u64 64),Z2217,Z2217⟩,⟨(R u63 Z3018 63),Z6704,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u76 Z615 76),Z4475,Z7751,(R u76 Z615 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5482 u39 39) u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2332 45),Z6218,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3353,Z6865,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R (R Z7200 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4686,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R Z1817 u103 103),Z5654,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),Z6424,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3881,(R (R Z7454 u16 16) u80 80),(R u14 Z264 14)⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z4877 u39 39) u103 103),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2043,Z5796,Z2043,Z2043⟩,⟨(R (R Z2810 u39 39) u56 56),Z6576,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u14 Z476 14),Z4330,(R (R Z7665 u88 88) u104 104),(R u14 Z476 14)⟩,⟨Z1412,Z5293,Z1412,Z1412⟩,⟨Z2240,(R Z6070 u104 104),Z2240,Z2240⟩,⟨(R u60 Z3067 60),(R (R Z6779 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z750 u13 13),Z4513,Z7785,(R Z750 u13 13)⟩,⟨(R u29 Z1565 29),Z5521,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z6270,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3427,(R (R Z6936 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z115 65)⟩,⟨Z1102,Z4801,Z1102,Z1102⟩,⟨Z1833,(R (R Z5682 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4002,(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z299 u78 78)⟩,⟨Z1315,Z5224,Z1315,Z1315⟩,⟨Z2150,Z5956,Z2150,Z2150⟩,⟨(R u113 Z2921 113),(R Z6610 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z535 u12 12),Z4374,Z7694,(R Z535 u12 12)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5433,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨Z2273,Z6114,Z2273,Z2273⟩,⟨Z3195,Z6813,Z3195,Z3195⟩⟩,⟨⟨Z883,Z4547,(R Z7831 u64 64),Z883⟩,⟨(R (R Z1630 u16 16) u64 64),Z5544,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6314 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3491,(R Z6975 u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R (R Z7068 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z957 u20 20),Z4595,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1723,Z5592,Z1723,Z1723⟩,⟨(R u113 Z2511 113),(R Z6356 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3799,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u76 Z176 76)⟩,⟨(R Z1147 u88 88),Z4828,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1869 u104 104),(R (R Z5726 u39 39) u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2708 113),Z6518,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,Z4199,(R (R Z7577 u64 64) u88 88),Z353⟩,⟨Z1356,(R (R Z5250 u39 39) u103 103),Z1356,Z1356⟩,⟨Z2188,Z6002,Z2188,Z2188⟩,⟨(R Z2994 u124 124),Z6660,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4440 u39 39) u103 103),Z7739,(R u76 Z594 76)⟩,⟨(R u93 Z1496 93),Z5462,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z6178,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,Z6853,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R Z7111 u88 88),(R u1 Z40 1)⟩,⟨(R u84 Z1019 84),(R (R Z4630 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z6396,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R (R Z7442 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),Z4852,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1956,(R (R Z5763 u39 39) u103 103),Z1956,Z1956⟩,⟨(R u120 Z2773 120),Z6552,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4234,(R Z7646 u88 88),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1381,Z5272,Z1381,Z1381⟩,⟨Z2223,(R (R Z6042 u16 16) u80 80),Z2223,Z2223⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6712 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4483 u39 39) u103 103),(R Z7769 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5489,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6236 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3375,Z6871,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3668,(R (R Z7296 u16 16) u80 80),Z87⟩,⟨Z1065,Z4769,Z1065,Z1065⟩,⟨Z1821,Z5661,Z1821,Z1821⟩,⟨Z2575,Z6432,Z2575,Z2575⟩⟩,⟨⟨Z276,Z3886,(R (R Z7459 u16 16) u80 80),Z276⟩,⟨(R u29 Z1260 29),Z5208,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5809,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 Z2867 120),Z6584,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4337 u39 39) u103 103),(R Z7670 u88 88),(R u76 Z488 76)⟩,⟨(R u60 Z1420 60),Z5305,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2244,Z6080,Z2244,Z2244⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6783 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4520,(R Z7800 u104 104),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5526,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2395 45),Z6284,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3454,(R (R Z6940 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z125 65)⟩,⟨Z1111,(R (R Z4805 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1837,Z5691,Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R Z6472 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z317,Z4010,(R (R Z7480 u16 16) u80 80),Z317⟩,⟨Z1322,Z5228,Z1322,Z1322⟩,⟨Z2157,Z5968,Z2157,Z2157⟩,⟨(R u113 Z2934 113),(R Z6618 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z541 76),Z4386,(R Z7705 u104 104),(R u76 Z541 76)⟩,⟨(R u29 Z1473 29),Z5437,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u76 Z2281 76),(R Z6124 u88 88),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3207,(R Z6822 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R Z905 u20 20),Z4556,(R Z7852 u64 64),(R Z905 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5552,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6322 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3498,Z6982,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,Z6994,(R u1 Z8 1)⟩,⟨(R u84 Z921 84),Z4563,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5561 u39 39) u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3759,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1120,Z4814,Z1120,Z1120⟩,⟨Z1848,(R (R Z5709 u39 39) u103 103),Z1848,Z1848⟩,⟨Z2628,(R Z6482 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z331,(R (R Z4019 u39 39) u103 103),(R (R (R Z7487 u16 16) u64 64) u80 80),Z331⟩,⟨Z1330,Z5236,Z1330,Z1330⟩,⟨Z2171,Z5980,Z2171,Z2171⟩,⟨(R u60 Z2959 60),Z6630,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z546 76),Z4401,Z7712,(R u76 Z546 76)⟩,⟨(R u93 Z1485 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),(R Z6138 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6839,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3566,(R (R (R Z7074 u16 16) u80 80) u104 104),(R u65 Z28 65)⟩,⟨(R u84 Z968 84),Z4604,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1737,Z5601,Z1737,Z1737⟩,⟨(R u113 Z2516 113),Z6374,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3817,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1155,Z4836,Z1155,Z1155⟩,⟨(R u109 Z1906 109),Z5736,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2751,(R Z6530 u64 64),Z2751,Z2751⟩⟩,⟨⟨Z360,Z4210,(R Z7597 u104 104),Z360⟩,⟨Z1362,Z5258,Z1362,Z1362⟩,⟨Z2199,Z6012,Z2199,Z2199⟩,⟨Z2999,Z6676,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z605 76),Z4448,(R Z7744 u104 104),(R u76 Z605 76)⟩,⟨(R u29 Z1501 29),Z5468,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),Z6192,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,(R Z6858 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R Z7145 u104 104),(R u1 Z45 1)⟩,⟨(R u84 Z1030 84),(R (R Z4644 u39 39) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1799,Z5632,Z1799,Z1799⟩,⟨(R u113 Z2549 113),Z6410,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3874,(R (R Z7447 u16 16) u80 80),Z247⟩,⟨Z1200,Z4861,Z1200,Z1200⟩,⟨(R Z1971 u104 104),Z5774,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2778,Z6562,Z2778,Z2778⟩⟩,⟨⟨(R Z429 u13 13),Z4318,(R Z7654 u88 88),(R Z429 u13 13)⟩,⟨Z1396,Z5280,Z1396,Z1396⟩,⟨Z2232,(R Z6054 u88 88),Z2232,Z2232⟩,⟨(R u60 Z3054 60),(R (R Z6733 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4492,(R Z7774 u104 104),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1552 u78 78),Z5511,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2357 109),Z6254,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3397,(R (R Z6902 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,Z7343,(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z4774,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1826,(R (R Z5672 u39 39) u103 103),Z1826,Z1826⟩,⟨(R u49 Z2586 49),Z6444,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z289,Z3983,(R (R (R Z7464 u16 16) u80 80) u104 104),Z289⟩,⟨(R u93 Z1287 93),Z5213,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6594,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u76 Z501 76),Z4343,(R Z7685 u88 88),(R u76 Z501 76)⟩,⟨(R u76 Z1442 76),(R (R Z5423 u39 39) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2253,Z6092,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6788 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4526,(R Z7806 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R (R Z6300 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3462,Z6950,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3528,(R Z7010 u104 104),(R u1 Z14 1)⟩,⟨(R u84 Z925 84),Z4582,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5570,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2497 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3765,(R (R (R Z7415 u16 16) u80 80) u104 104),(R Z164 u20 20)⟩,⟨Z1140,(R (R Z4818 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1858,Z5715,Z1858,Z1858⟩,⟨(R u120 (R u84 Z2667 84) 120),Z6494,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨Z343,Z4030,(R Z7503 u88 88),Z343⟩,⟨Z1347,Z5240,Z1347,Z1347⟩,⟨Z2180,Z5988,Z2180,Z2180⟩,⟨Z2979,Z6640,Z2979,Z2979⟩⟩,⟨⟨Z551,Z4422,Z7721,Z551⟩,⟨(R u93 Z1489 93),Z5452,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6148,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R u120 Z3305 120),Z6843,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R (R Z7078 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z979,(R (R Z4621 u39 39) u103 103),Z979,Z979⟩,⟨Z1756,Z5608,Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6382,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3824,(R (R Z7434 u16 16) u80 80),(R u76 Z185 76)⟩,⟨Z1167,(R (R Z4841 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1927,(R (R Z5753 u39 39) u103 103),Z1927,Z1927⟩,⟨(R u120 Z2763 120),(R Z6538 u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z369,Z4219,Z7630,Z369⟩,⟨Z1368,Z5262,Z1368,Z1368⟩,⟨Z2212,Z6020,Z2212,Z2212⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6694,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4464,Z7748,(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1505 29),Z5476,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,Z6200,Z2329,Z2329⟩,⟨Z3339,(R (R Z6862 u64 64) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R (R Z7191 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4666,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1813 u103 103),Z5641,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),(R Z6418 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3878,(R (R Z7451 u16 16) u80 80),(R u14 Z261 14)⟩,⟨Z1215,Z4871,Z1215,Z1215⟩,⟨Z1975,(R (R Z5790 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2787,(R Z6570 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z459,Z4324,(R (R Z7661 u88 88) u104 104),Z459⟩,⟨Z1409,(R (R Z5287 u39 39) u103 103),Z1409,Z1409⟩,⟨Z2237,Z6064,Z2237,Z2237⟩,⟨(R u60 Z3061 60),(R (R Z6749 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4506,Z7780,(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),Z5515,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2363 109),(R Z6262 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3422,(R (R Z6933 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3715,(R Z7375 u104 104),(R u1 Z102 1)⟩,⟨Z1096,Z4782,Z1096,Z1096⟩,⟨Z1830,Z5678,Z1830,Z1830⟩,⟨(R u49 Z2590 49),(R Z6456 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z296,Z3994,(R (R Z7468 u16 16) u80 80),Z296⟩,⟨Z1304,Z5217,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z5845,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2893,(R Z6604 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z524,Z4362,(R Z7689 u104 104),Z524⟩,⟨(R u84 Z1450 84),Z5429,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2269,Z6108,Z2269,Z2269⟩,⟨(R (R Z3181 u61 61) u64 64),Z6801,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4534,Z7820,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1627 u16 16),Z5540,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6308 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3467,(R Z6959 u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3542,(R Z7021 u64 64),(R u65 Z20 65)⟩,⟨Z934,(R (R Z4590 u39 39) u103 103),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5587,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z6350,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3774,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u76 Z172 76)⟩,⟨(R Z1144 u88 88),Z4824,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1866 u104 104),Z5720,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2688 49),(R Z6504 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4194,Z7547,(R Z350 u103 103)⟩,⟨Z1353,Z5247,Z1353,Z1353⟩,⟨Z2185,Z5996,Z2185,Z2185⟩,⟨Z2991,Z6654,Z2991,Z2991⟩⟩,⟨⟨Z557,Z4436,Z7734,Z557⟩,⟨(R u93 Z1493 93),Z5457,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6156,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,(R Z6848 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R Z7106 u64 64),(R u1 Z37 1)⟩,⟨Z988,(R (R Z4627 u39 39) u103 103),Z988,Z988⟩,⟨Z1761,Z5615,Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z6390,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3858,(R (R Z7438 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1192,Z4849,Z1192,Z1192⟩,⟨Z1943,Z5759,Z1943,Z1943⟩,⟨Z2770,Z6546,Z2770,Z2770⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4226,(R Z7643 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1375,(R (R Z5269 u39 39) u103 103),Z1375,Z1375⟩,⟨Z2218,Z6030,Z2218,Z2218⟩,⟨Z3041,(R Z6706 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4476,(R Z7753 u64 64),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5483 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6220,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3357,Z6866,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4687,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1818,(R (R Z5655 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z6426,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3882,(R (R Z7455 u16 16) u80 80),(R u14 Z265 14)⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z4878 u39 39) u103 103),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2045,Z5797,Z2045,Z2045⟩,⟨(R u120 Z2817 120),Z6578,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u14 Z477 14),Z4332,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u14 Z477 14)⟩,⟨Z1413,Z5296,Z1413,Z1413⟩,⟨Z2241,(R Z6072 u104 104),Z2241,Z2241⟩,⟨(R u60 Z3068 60),(R (R Z6780 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z768,Z4514,(R Z7797 u104 104),Z768⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5522,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6272,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3428,(R (R Z6937 u16 16) u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R (R Z7400 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1105,Z4802,Z1105,Z1105⟩,⟨Z1834,(R (R Z5685 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z4006,(R (R Z7476 u16 16) u80 80),Z300⟩,⟨Z1316,Z5225,Z1316,Z1316⟩,⟨Z2151,Z5958,Z2151,Z2151⟩,⟨(R u113 Z2927 113),(R Z6612 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4378,(R Z7697 u104 104),(R Z536 u12 12)⟩,⟨(R u29 Z1468 29),Z5434,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u76 Z2275 76),Z6116,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3197,(R Z6819 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z900,Z4553,(R Z7832 u64 64),Z900⟩,⟨(R (R Z1631 u16 16) u64 64),Z5545,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2467,(R (R Z6316 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3493,(R Z6979 u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,(R (R Z7069 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z958 u20 20),Z4596,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1733,Z5593,Z1733,Z1733⟩,⟨(R u113 Z2512 113),Z6360,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3800,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u84 Z177 84)⟩,⟨Z1148,Z4829,Z1148,Z1148⟩,⟨(R Z1870 u104 104),(R (R Z5727 u39 39) u103 103),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2719 113),Z6520,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z4202,Z7581,Z354⟩,⟨Z1357,Z5251,Z1357,Z1357⟩,⟨Z2189,Z6004,Z2189,Z2189⟩,⟨(R Z2995 u124 124),Z6662,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z595 76),Z4441,(R Z7740 u64 64),(R u76 Z595 76)⟩,⟨(R u93 Z1497 93),Z5464,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z6180,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3321,Z6854,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R Z7115 u88 88),(R u1 Z41 1)⟩,⟨(R u84 Z1023 84),(R (R Z4631 u39 39) u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1774,(R (R Z5625 u39 39) u103 103),Z1774,Z1774⟩,⟨(R u49 Z2529 49),(R Z6398 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z227 65)⟩,⟨(R Z1196 u88 88),Z4854,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,(R (R Z5766 u39 39) u103 103),Z1957,Z1957⟩,⟨(R u120 Z2774 120),Z6554,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4246,(R Z7649 u88 88),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1382,Z5275,Z1382,Z1382⟩,⟨Z2224,(R (R Z6044 u16 16) u80 80),Z2224,Z2224⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6716 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4484 u39 39) u103 103),(R Z7770 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1530 93),Z5492,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2337 45),Z6238,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3382,Z6872,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3672,(R (R (R Z7299 u16 16) u80 80) u104 104),Z88⟩,⟨(R u93 Z1070 93),Z4770,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,(R (R Z5664 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u49 Z2576 49),Z6434,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z277,Z3918,(R (R (R Z7460 u16 16) u64 64) u80 80),Z277⟩,⟨(R u29 Z1261 29),Z5209,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2054 u39 39) u56 56),(R (R Z5817 u39 39) u103 103),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u120 Z2868 120),Z6586,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4338 u39 39) u103 103),(R Z7675 u88 88),(R u76 Z489 76)⟩,⟨(R u60 Z1426 60),Z5418,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2245 60),Z6082,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z6784 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4521 u39 39) u103 103),(R Z7801 u104 104),(R Z774 u80 80)⟩,⟨(R u93 Z1580 93),Z5527,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6288,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3455,(R (R Z6941 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R (R Z7404 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1114,Z4806,Z1114,Z1114⟩,⟨Z1838,Z5693,Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R Z6474 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z321,Z4013,(R (R Z7481 u16 16) u80 80),Z321⟩,⟨Z1323,Z5229,Z1323,Z1323⟩,⟨Z2158,(R (R Z5970 u16 16) u80 80),Z2158,Z2158⟩,⟨Z2942,(R Z6620 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4390 u39 39) u103 103),(R Z7706 u104 104),(R u76 Z542 76)⟩,⟨(R u29 Z1474 29),Z5438,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u76 Z2283 76),Z6128,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3208,(R (R Z6828 u64 64) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4558 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1654 u88 88),Z5553,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2484 u80 80),(R (R Z6324 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3500,(R Z6984 u104 104),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3521,Z6998,(R u1 Z9 1)⟩,⟨(R u84 Z922 84),Z4564,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1659,(R (R Z5564 u39 39) u103 103),Z1659,Z1659⟩,⟨(R u49 Z2491 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z141,Z3762,(R (R (R Z7411 u16 16) u80 80) u88 88),Z141⟩,⟨Z1121,Z4815,Z1121,Z1121⟩,⟨Z1852,Z5710,Z1852,Z1852⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6484 u88 88),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z332,(R (R Z4020 u39 39) u103 103),(R (R (R Z7488 u16 16) u64 64) u80 80),Z332⟩,⟨Z1333,Z5237,Z1333,Z1333⟩,⟨Z2176,(R Z5982 u88 88),Z2176,Z2176⟩,⟨(R u60 Z2962 60),Z6632,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z547 76),Z4402,Z7715,(R u76 Z547 76)⟩,⟨(R u93 Z1486 93),Z5447,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),(R Z6140 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6840 u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,(R (R Z7075 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u84 Z969 84),Z4614,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1749,Z5602,Z1749,Z1749⟩,⟨(R u113 Z2517 113),Z6376,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3818,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u76 Z182 76)⟩,⟨Z1158,Z4838,Z1158,Z1158⟩,⟨(R u109 Z1917 109),Z5738,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,(R Z6532 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z363,Z4211,(R Z7605 u104 104),Z363⟩,⟨Z1363,Z5259,Z1363,Z1363⟩,⟨Z2205,Z6014,Z2205,Z2205⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6680,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u76 Z606 76),Z4450,(R Z7745 u104 104),(R u76 Z606 76)⟩,⟨(R u29 Z1502 29),Z5471,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z6194,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3331,(R Z6859 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7150 u104 104),(R u65 Z62 65)⟩,⟨(R u84 Z1031 84),Z4651,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1800,Z5633,Z1800,Z1800⟩,⟨(R u113 Z2550 113),Z6412,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3875,(R (R Z7448 u16 16) u80 80),(R u14 Z249 14)⟩,⟨Z1203,Z4863,Z1203,Z1203⟩,⟨(R Z1972 u104 104),Z5777,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2779,Z6564,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),Z4319,(R Z7655 u88 88),(R u65 Z434 65)⟩,⟨Z1406,Z5283,Z1406,Z1406⟩,⟨Z2233,Z6058,Z2233,Z2233⟩,⟨(R u60 Z3055 60),Z6739,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4493,(R (R Z7775 u64 64) u104 104),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1553,Z5512,Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z6256,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3408,Z6907,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3707,(R Z7362 u104 104),(R u1 Z99 1)⟩,⟨(R u93 Z1088 93),Z4775,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1827,Z5673,Z1827,Z1827⟩,⟨(R u49 Z2587 49),(R Z6446 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z292,Z3984,(R (R (R Z7465 u16 16) u80 80) u104 104),Z292⟩,⟨(R u93 Z1292 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6596,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z505,Z4349,(R (R Z7686 u64 64) u88 88),Z505⟩,⟨(R u84 Z1444 84),Z5424,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 Z2254 60),Z6094,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3158,(R (R Z6790 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4527,(R Z7808 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),Z5535,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2446,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2446,Z2446⟩,⟨Z3463,(R Z6951 u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3531,(R Z7011 u104 104),(R u1 Z16 1)⟩,⟨Z926,Z4583,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5572,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3767,(R (R Z7418 u16 16) u80 80),(R (R Z165 u12 12) u20 20)⟩,⟨Z1141,Z4819,Z1141,Z1141⟩,⟨Z1859,(R (R Z5717 u39 39) u103 103),Z1859,Z1859⟩,⟨(R u84 Z2670 84),Z6496,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z347,Z4032,(R Z7505 u88 88),Z347⟩,⟨Z1348,Z5241,Z1348,Z1348⟩,⟨Z2182,Z5990,Z2182,Z2182⟩,⟨Z2982,Z6644,Z2982,Z2982⟩⟩,⟨⟨Z554,Z4426,Z7730,Z554⟩,⟨(R u93 Z1490 93),Z5454,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z6150,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3306,Z6845,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R (R Z7080 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z980,(R (R Z4623 u39 39) u103 103),Z980,Z980⟩,⟨Z1757,(R (R Z5609 u39 39) u103 103),Z1757,Z1757⟩,⟨Z2522,Z6384,Z2522,Z2522⟩⟩,⟨⟨(R u84 Z186 84),Z3825,(R (R Z7435 u16 16) u80 80),(R u84 Z186 84)⟩,⟨Z1169,Z4842,Z1169,Z1169⟩,⟨Z1936,Z5754,Z1936,Z1936⟩,⟨(R u120 Z2764 120),(R Z6540 u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z372,Z4220,(R Z7631 u64 64),Z372⟩,⟨Z1369,Z5263,Z1369,Z1369⟩,⟨Z2214,Z6022,Z2214,Z2214⟩,⟨(R u60 Z3009 60),Z6696,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4470,Z7749,(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5479,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2330 45),(R Z6202 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3351,Z6863,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R (R (R Z7194 u16 16) u80 80) u104 104),(R u65 Z66 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4667,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z1814 u103 103),Z5645,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2554 113),(R Z6420 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3879,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u14 Z262 14)⟩,⟨(R (R Z1223 u20 20) u56 56),Z4874,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R Z1976 u104 104),(R (R Z5791 u39 39) u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2802 63),(R Z6572 u104 104),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u14 Z465 14),Z4326,(R (R Z7662 u88 88) u104 104),(R u14 Z465 14)⟩,⟨Z1410,(R (R Z5290 u39 39) u103 103),Z1410,Z1410⟩,⟨Z2238,Z6066,Z2238,Z2238⟩,⟨(R u60 Z3062 60),(R (R Z6764 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4507,(R Z7781 u64 64),(R (R Z747 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5516,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2381 u78 78),(R Z6264 u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3424,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,Z7377,(R u1 Z103 1)⟩,⟨Z1098,Z4799,Z1098,Z1098⟩,⟨Z1831,(R (R Z5680 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R Z6458 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3998,(R (R Z7471 u16 16) u80 80),(R Z297 u78 78)⟩,⟨Z1307,Z5220,Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z5855,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),(R Z6606 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z529,Z4364,Z7690,Z529⟩,⟨(R u76 Z1451 76),Z5431,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2270,(R (R Z6110 u16 16) u80 80),Z2270,Z2270⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6810 u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4545,Z7821,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1628 u64 64),Z5542,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6310 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3488,(R Z6973 u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R Z7026 u64 64),(R u65 Z21 65)⟩,⟨Z936,(R (R Z4591 u39 39) u103 103),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5590 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z6352,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3793,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u84 Z173 84)⟩,⟨(R Z1145 u88 88),Z4826,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1867 u104 104),Z5723,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2693 49),Z6508,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4195,(R Z7565 u64 64),(R Z351 u103 103)⟩,⟨Z1354,Z5248,Z1354,Z1354⟩,⟨Z2186,(R Z5998 u104 104),Z2186,Z2186⟩,⟨Z2992,Z6656,Z2992,Z2992⟩⟩,⟨⟨Z564,(R (R Z4438 u39 39) u103 103),Z7735,Z564⟩,⟨(R u93 Z1494 93),Z5458,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z6158,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,Z6849,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R Z7109 u88 88),(R u1 Z38 1)⟩,⟨(R u84 Z1017 84),(R (R Z4628 u39 39) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1762,(R (R Z5617 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2526 49),Z6392,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3859,(R (R Z7439 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1193,Z4850,Z1193,Z1193⟩,⟨Z1946,(R (R Z5761 u39 39) u103 103),Z1946,Z1946⟩,⟨(R u120 Z2771 120),Z6548,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4227,(R (R Z7644 u88 88) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1376,Z5270,Z1376,Z1376⟩,⟨Z2220,Z6034,Z2220,Z2220⟩,⟨Z3045,(R Z6708 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4480,Z7754,(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5486 u39 39) u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2334 45),Z6224,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3359,(R Z6868 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R Z7265 u104 104),(R u65 Z70 65)⟩,⟨Z1042,Z4688,Z1042,Z1042⟩,⟨Z1819,Z5657,Z1819,Z1819⟩,⟨(R u113 Z2558 113),Z6428,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3883,(R (R Z7456 u16 16) u80 80),(R u14 Z267 14)⟩,⟨Z1254,(R (R Z4881 u39 39) u103 103),Z1254,Z1254⟩,⟨Z2048,Z5802,Z2048,Z2048⟩,⟨(R u120 Z2820 120),Z6580,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u14 Z478 14),Z4334,(R Z7667 u88 88),(R u14 Z478 14)⟩,⟨Z1414,Z5298,Z1414,Z1414⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨(R u60 Z3072 60),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4515,(R Z7798 u104 104),(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5524 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),Z6276,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3451,(R (R (R Z6938 u16 16) u80 80) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R (R Z7401 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1107,Z4803,Z1107,Z1107⟩,⟨Z1835,Z5687,Z1835,Z1835⟩,⟨(R u113 Z2605 113),(R Z6468 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z4007,(R (R Z7477 u16 16) u80 80),Z308⟩,⟨Z1317,Z5226,Z1317,Z1317⟩,⟨Z2152,Z5962,Z2152,Z2152⟩,⟨(R u113 Z2928 113),(R Z6614 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z537 u12 12),Z4382,Z7698,(R Z537 u12 12)⟩,⟨(R u29 Z1469 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u76 Z2277 76),Z6118,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3205,(R Z6820 u88 88),Z3205,Z3205⟩⟩,⟨⟨Z901,Z4554,Z7840,Z901⟩,⟨(R (R Z1632 u16 16) u64 64),Z5549,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2473,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2473,Z2473⟩,⟨Z3495,(R Z6980 u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3555,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u65 Z25 65)⟩,⟨(R Z959 u20 20),Z4599,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1734,Z5596,Z1734,Z1734⟩,⟨(R u113 Z2513 113),Z6362,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3811,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u76 Z178 76)⟩,⟨Z1149,(R (R Z4830 u39 39) u103 103),Z1149,Z1149⟩,⟨Z1871,(R (R Z5730 u39 39) u103 103),Z1871,Z1871⟩,⟨Z2731,Z6522,Z2731,Z2731⟩⟩,⟨⟨Z356,Z4203,Z7586,Z356⟩,⟨Z1358,Z5252,Z1358,Z1358⟩,⟨Z2191,Z6006,Z2191,Z2191⟩,⟨(R Z2996 u124 124),Z6664,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z599 76),Z4442,(R Z7741 u104 104),(R u76 Z599 76)⟩,⟨(R u93 Z1498 93),(R (R Z5465 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),Z6182,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3323,(R Z6855 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R Z7116 u88 88),(R u1 Z42 1)⟩,⟨(R u84 Z1024 84),(R (R Z4632 u39 39) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1787 u39 39),(R (R Z5626 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2530 49),(R Z6402 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R (R Z7444 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),Z4857,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1967,Z5768,Z1967,Z1967⟩,⟨(R u120 Z2775 120),Z6556,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4247,(R Z7650 u88 88),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1383,(R (R Z5277 u39 39) u103 103),Z1383,Z1383⟩,⟨Z2225,Z6046,Z2225,Z2225⟩,⟨(R Z3049 u124 124),Z6726,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4486,(R Z7771 u104 104),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),Z5494,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6246 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3385,Z6874,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3674,(R (R Z7305 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z4771,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1823,Z5666,Z1823,Z1823⟩,⟨(R u49 Z2577 49),Z6438,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z283,Z3923,(R (R (R Z7461 u16 16) u80 80) u104 104),Z283⟩,⟨Z1278,Z5210,Z1278,Z1278⟩,⟨(R Z2056 u56 56),(R (R Z5818 u39 39) u103 103),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2871 120),Z6588,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z495,(R (R Z4340 u39 39) u103 103),(R Z7676 u88 88),Z495⟩,⟨(R (R Z1434 u12 12) u20 20),Z5419,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2247,Z6084,Z2247,Z2247⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z776,(R (R Z4522 u39 39) u103 103),(R (R Z7802 u64 64) u104 104),Z776⟩,⟨(R u93 Z1581 93),Z5530,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,(R (R Z6943 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R (R Z7406 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1116,Z4808,Z1116,Z1116⟩,⟨Z1840,Z5696,Z1840,Z1840⟩,⟨(R u113 Z2615 113),(R Z6476 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4014,(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z323 u39 39)⟩,⟨Z1327,Z5230,Z1327,Z1327⟩,⟨Z2159,Z5974,Z2159,Z2159⟩,⟨Z2946,(R Z6622 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4392 u39 39) u103 103),(R Z7707 u104 104),(R u76 Z543 76)⟩,⟨(R u29 Z1477 29),Z5441,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u76 Z2286 76),Z6130,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3209,Z6830,Z3209,Z3209⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4559 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1655 u80 80),Z5554,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6326 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3501,Z6987,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38302 ok38302)
