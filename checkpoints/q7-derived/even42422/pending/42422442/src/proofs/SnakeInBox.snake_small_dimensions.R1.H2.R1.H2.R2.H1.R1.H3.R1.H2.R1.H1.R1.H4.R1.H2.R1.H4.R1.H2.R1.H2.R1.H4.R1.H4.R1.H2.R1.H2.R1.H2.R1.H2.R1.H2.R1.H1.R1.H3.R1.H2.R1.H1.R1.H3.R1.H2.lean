import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s31256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810737553325326360) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 900812294920405020) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502125705) (lf 140748629696550) (lf 119310502125705) (lf 119310502125705)) (node (lf 141303419363565) (lf 127550328799280) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7305658333200028598407) (lf 107213927055404) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 1008923975550238806) (lf 1433647) (lf 1433647)) (node (lf 65426781003799) (lf 127552476479496) (lf 65426781003799) (lf 65426781003799)) (lf 3260675)) (node (node (lf 1215997189164187654) (lf 1008923970718318659) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16577454265) (lf 8855401024664405458996) (lf 16577454265) (lf 16577454265)) (node (lf 17181712606) (lf 108861583835156) (lf 17181712606) (lf 17181712606)) (lf 3309873)) (node (node (lf 48929945346069) (lf 963880281084444744) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926223011888) (lf 882790748645785614) (lf 175926223011888) (lf 175926223011888)) (node (lf 7584161865) (lf 127556503011396) (lf 7584161865) (lf 7584161865)) (lf 3195245))) (node (node (node (lf 1335435) (lf 1008889885857701912) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 783712102170083356) (lf 15503581351) (lf 15503581351)) (node (lf 59928820162629) (lf 107762542051396) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007283) (lf 1044936275599687736) (lf 2007283) (lf 2007283))) (node (node (lf 84122371432581) (lf 963865983540641827) (lf 84122371432581) (lf 84122371432581)) (node (lf 1071961176664260750) (lf 864785691555921964) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 9002893888271801679880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162383)) (node (node (lf 3422740499) (lf 963853892805378072) (lf 3422740499) (lf 3422740499)) (node (lf 3825639449) (lf 8855401035659521736776) (lf 3825639449) (lf 3825639449)) (node (lf 1925283) (lf 135249997512726) (lf 1925283) (lf 1925283)) (lf 3547567)) (node (node (lf 828746454143238280) (lf 7895909108658213191704) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1613893) (lf 1044920335634071572) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 16375513168) (lf 15906726059) (lf 15906726059)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 963856087936163868) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962452104) (lf 8265042150715703230492) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130856783528078) (lf 118757658394704) (lf 130856783528078) (lf 130856783528078)) (node (lf 7986913337) (lf 140750642348100) (lf 7986913337) (lf 7986913337))) (node (node (lf 1006739467) (lf 1008905279020367907) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 810743595539005486) (lf 16308936883) (lf 16308936883)) (node (lf 123709622509721) (lf 101164465455116) (lf 123709622509721) (lf 123709622509721)) (lf 3490073)) (node (node (lf 10268876947) (lf 109962438246472) (lf 10268876947) (lf 10268876947)) (node (lf 1548459) (lf 85221278613512) (lf 1548459) (lf 1548459)) (node (lf 16443580645) (lf 11140464678) (lf 16443580645) (lf 16443580645)) (lf 3178833)) (node (node (lf 86321998758028) (lf 7895981166252251250712) (lf 86321998758028) (lf 86321998758028)) (node (lf 13490512007) (lf 1269808) (lf 13490512007) (lf 13490512007)) (node (lf 15906676909) (lf 135256305746036) (lf 15906676909) (lf 15906676909)) (lf 13087604880))) (node (node (node (lf 1543626759) (lf 117660831776854) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 95668786528302) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564352197) (lf 140753461534830) (lf 14564352197) (lf 14564352197)) (node (lf 140753864851644) (lf 1071975465952673872) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 9887652997285959254020) (lf 109956263641155) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103916265447589) (lf 8265105211006091182126) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510321741) (lf 9529851918) (lf 6510321741) (lf 6510321741)) (lf 3326245)) (node (node (lf 1677910035) (lf 95667175915566) (lf 1677910035) (lf 1677910035)) (node (lf 12953559213) (lf 882790748511567884) (lf 12953559213) (lf 12953559213)) (node (lf 7449927719) (lf 15972810800) (lf 7449927719) (lf 7449927719)) (lf 3440993)) (node (node (lf 1466531) (lf 7379562404179991855128) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 1044925283906158628) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080995317913796782) (lf 7969822193439333613606) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 123156242235488)))) (node (node (node (node (lf 548871) (lf 900809545872900120) (lf 548871) (lf 548871)) (node (lf 8412526040113757855906) (lf 1080956280015552540) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128106595131529) (lf 118757658394672) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507124990184) (lf 1071975465952673840) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1188963496369373188) (lf 1008913530458210348) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026049810447) (lf 7379481350381815316524) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311441748167) (lf 17180983304) (lf 119311441748167) (lf 119311441748167)) (lf 3449251)) (node (node (lf 9731956871) (lf 1080981571400237142) (lf 9731956871) (lf 9731956871)) (node (lf 16577355943) (lf 8265042170506912530496) (lf 16577355943) (lf 16577355943)) (node (lf 106994141370981130044981282) (lf 135249863294996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424565)) (node (node (lf 48929945329673) (lf 123154966773836) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027620231151800) (lf 1044920335231418382) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789388457) (lf 17181474884) (lf 132506789388457) (lf 132506789388457)) (lf 3244399))) (node (node (node (lf 7158066364012550996100) (lf 92369916755996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 7379508363183486566428) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344237589254090412032012) (lf 1071964473856475204) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547829) (lf 8781623057767711047736) (lf 16443547829) (lf 16443547829))) (node (node (lf 110512261111941) (lf 1008901980485607470) (lf 110512261111941) (lf 110512261111941)) (node (lf 62125695688749) (lf 900814488574951468) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332287348761) (lf 9002902895471056437256) (lf 53332287348761) (lf 53332287348761)) (lf 3326223)) (node (node (lf 14161191059) (lf 774704907478728732) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 8855446079352376918102) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 1044917583902015510) (lf 1876069) (lf 1876069)) (lf 3293509)) (node (node (lf 972878684850667656) (lf 810740302104395800) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 97926681079912863791333380) (lf 738675561106538518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129722712141) (lf 129756868477016) (lf 62129722712141) (lf 62129722712141)) (lf 3383707))) (node (node (node (lf 10000375941) (lf 1080953531236483100) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1080949679992700956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418185) (lf 134150821412944) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852597337) (lf 1153040265016705092) (lf 7852597337) (lf 7852597337))) (node (node (lf 13624254603) (lf 900825489529700416) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 7379562416274619760686) (lf 1482805) (lf 1482805)) (node (lf 14564270233) (lf 129751768203276) (lf 14564270233) (lf 14564270233)) (lf 3473693)) (node (node (lf 86321931657349) (lf 131952670802032) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564827) (lf 1071941932593037320) (lf 1564827) (lf 1564827)) (node (lf 15906676933) (lf 11140726822) (lf 15906676933) (lf 15906676933)) (lf 3342675)) (node (node (lf 19193315342) (lf 7084333434206809341976) (lf 19193315342) (lf 19193315342)) (node (lf 1646665) (lf 14496784472) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 7969876235535350530084) (lf 7584211047) (lf 7584211047)) (lf 95668451541038))) (node (node (node (lf 4764917767) (lf 131952670957680) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307651596) (lf 900818892795478068) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16443449541) (lf 7305577260705321746440) (lf 16443449541) (lf 16443449541)) (node (lf 3129462) (lf 1099005860212703312) (lf 3129462) (lf 3129462))) (node (node (lf 86321394720901) (lf 963880284506996808) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702322458773) (lf 864790089602433076) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843423) (lf 118756785979406) (lf 1843423) (lf 1843423)) (lf 3260711)) (node (node (lf 10256777027746147745798) (lf 864790094165835828) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12685058205) (lf 1044920335097200652) (lf 12685058205) (lf 12685058205)) (node (lf 16040927463) (lf 107764488110136) (lf 16040927463) (lf 16040927463)) (lf 3539297)) (node (node (lf 55528357404677) (lf 8855301930079440338968) (lf 55528357404677) (lf 55528357404677)) (node (lf 57729259970569) (lf 1107975678689460260) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946225) (lf 972868784883367974) (lf 62129856946225) (lf 62129856946225)) (lf 131952335257712)))) (node (node (node (node (lf 1106053) (lf 89620398833688) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 7379472334386467536924) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 882806692436803640) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986913395) (lf 140753461166128) (lf 7986913395) (lf 7986913395))) (node (node (lf 1188989885655097350) (lf 810743593928343587) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 11142328842320922066958) (lf 8855220876281263800364) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 135804250415303) (lf 8707610875103090622472) (lf 135804250415303) (lf 135804250415303)) (lf 3178761)) (node (node (lf 79724190736521) (lf 702645114417414168) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287270054) (lf 1080969471202000960) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1876163) (lf 882786896194338836) (lf 1876163) (lf 1876163)) (lf 3522875)) (node (node (lf 10330573028832560971784) (lf 1080987065535823968) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 565315) (lf 10403086356) (lf 565315) (lf 565315)) (node (lf 1080992019110461608) (lf 129755660517446) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3375473))) (node (node (node (lf 2483101701) (lf 864780749122306076) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 8855247889082935050268) (lf 101716168319113) (lf 101716168319113)) (node (lf 13624729743) (lf 108862053679174) (lf 13624729743) (lf 13624729743)) (node (lf 974951) (lf 9002902928456405270596) (lf 974951) (lf 974951))) (node (node (lf 110512261243017) (lf 1080959575597277230) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369155862660497452) (lf 963864884029259820) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 6510288969) (lf 1098953083654373384) (lf 6510288969) (lf 6510288969)) (lf 3162391)) (node (node (lf 15944596496403) (lf 900805697045331996) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115288703145) (lf 698140414741495816) (lf 106115288703145) (lf 106115288703145)) (node (lf 7047258149) (lf 107763145932836) (lf 7047258149) (lf 7047258149)) (lf 3227975)) (node (node (lf 1269899) (lf 963862689435271192) (lf 1269899) (lf 1269899)) (node (lf 1026930679425286276) (lf 891797948437413910) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429734148749317144620) (lf 17181638744) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3506559))) (node (node (node (lf 13221666949) (lf 95668787241006) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 783720904437121068) (lf 11745452171) (lf 11745452171)) (node (lf 1513271053890756680) (lf 1071975468972752984) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1693418338862825560) (lf 1071965570347958342) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 7453250302387237781643) (lf 107215269232704) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 8855301942174068244526) (lf 31339638464533) (lf 31339638464533)) (node (lf 190221686292554) (lf 76971183046668) (lf 190221686292554) (lf 190221686292554)) (lf 3440927)) (node (node (lf 10268876933) (lf 900814493138354220) (lf 10268876933) (lf 10268876933)) (node (lf 855787295240175770) (lf 698136016963354636) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15369543845) (lf 17181229094) (lf 15369543845) (lf 15369543845)) (lf 3359067)) (node (node (lf 1335331) (lf 8264925054926368129048) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 16510050422) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143666995246) (lf 8707908128071660404772) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 107215269789760))) (node (node (node (lf 11208302727) (lf 810742494416699427) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 1008911880922333248) (lf 103915460010125) (lf 103915460010125)) (node (lf 134154915823812) (lf 7305586267904576503816) (lf 134154915823812) (lf 134154915823812)) (node (lf 17248821441) (lf 8781713156148537688168) (lf 17248821441) (lf 17248821441))) (node (node (lf 702640716170477700) (lf 1080973874818842696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9002839869819446395028) (lf 900818886621462580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1585320401323098192) (lf 140747018207246) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3244331)) (node (node (lf 118207768879239) (lf 1008905282241953844) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548445) (lf 1107970729880502284) (lf 1548445) (lf 1548445)) (node (lf 16577847527) (lf 127555697705016) (lf 16577847527) (lf 16577847527)) (lf 3260771)) (node (node (lf 10773348923200854310916) (lf 963853888912982040) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745161) (lf 891803996086911014) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722695761) (lf 8707908129171172032550) (lf 62129722695761) (lf 62129722695761)) (lf 878287699444989976)))) (node (node (node (node (lf 1597573) (lf 963859940656201752) (lf 1597573) (lf 1597573)) (node (lf 11745435815) (lf 8855211860285916020764) (lf 11745435815) (lf 11745435815)) (node (lf 1663051) (lf 1071957876786708536) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 8781532985775163473976) (lf 16577896691) (lf 16577896691))) (node (node (lf 110510650499207) (lf 900815593925050414) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403384938639) (lf 7896017206044386557996) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191327264458147414166) (lf 7305793433487435923464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326217)) (node (node (lf 9731948680) (lf 810731505474502680) (lf 9731948680) (lf 9731948680)) (node (lf 1107989973884518550) (lf 963880277192048712) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1892547) (lf 8707908119275567382548) (lf 1892547) (lf 1892547)) (lf 3440961)) (node (node (lf 101715094446217) (lf 6641530511643681980440) (lf 101715094446217) (lf 101715094446217)) (node (lf 1614019) (lf 882790749048438804) (lf 1614019) (lf 1614019)) (node (lf 1080992018976014504) (lf 14496235600) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 85767007526940) (lf 4630618117) (lf 4630618117)) (node (lf 828755251310133384) (lf 8265006121918684200988) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040845455) (lf 1071965573368102982) (lf 16040845455) (lf 16040845455)) (node (lf 16577781975) (lf 1062957271447371844) (lf 16577781975) (lf 16577781975))) (node (node (lf 7379454317793297612932) (lf 98961147199523) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7717953587) (lf 8855401020266358947884) (lf 7717953587) (lf 7717953587)) (node (lf 15101272279) (lf 8781713103371979554824) (lf 15101272279) (lf 15101272279)) (lf 3326231)) (node (node (lf 29139004465157) (lf 1080949682140479516) (lf 29139004465157) (lf 29139004465157)) (node (lf 499755) (lf 85221278351368) (lf 499755) (lf 499755)) (node (lf 7852564517) (lf 129753378816036) (lf 7852564517) (lf 7852564517)) (lf 3424585)) (node (node (lf 1279072875734867988) (lf 6641602569237720039448) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 98531217821732469624815622) (lf 1071941933532561430) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726061) (lf 17181769832) (lf 15906726061) (lf 15906726061)) (lf 107212585435160))) (node (node (node (lf 1006706695) (lf 11275624524) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 963864889532268588) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 1071984265065775208) (lf 1728659) (lf 1728659)) (node (lf 1693417238545760312) (lf 1153040265150922822) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 24740957888517) (lf 1008911880586788928) (lf 24740957888517) (lf 24740957888517)) (node (lf 93089501971846011145191444) (lf 8855337970971087274030) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728715) (lf 1062926485121794060) (lf 1728715) (lf 1728715)) (lf 3195173)) (node (node (lf 12147990677) (lf 1080958478233501740) (lf 12147990677) (lf 12147990677)) (node (lf 4094074925) (lf 738675560435449868) (lf 4094074925) (lf 4094074925)) (node (lf 7047274567) (lf 655408) (lf 7047274567) (lf 7047274567)) (lf 3539291)) (node (node (lf 417827) (lf 810731500911099928) (lf 417827) (lf 417827)) (node (lf 57730333745223) (lf 828752501791981604) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192058031) (lf 1098969576328527910) (lf 132507192058031) (lf 132507192058031)) (lf 13087408204))) (node (node (node (lf 13355835527) (lf 900814494413422636) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674276) (lf 1080973873006903368) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1761367) (lf 107761266884616) (lf 1761367) (lf 1761367)) (lf 3187075)) (node (node (lf 774704907479523460) (lf 123151745384515) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416606359) (lf 963869282075770932) (lf 12416606359) (lf 12416606359)) (node (lf 141302345490649) (lf 1062927584633421838) (lf 141302345490649) (lf 141302345490649)) (lf 3457327)) (node (node (lf 963853893275631750) (lf 963875883037933632) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1581121) (lf 738675560569667598) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 17181376568) (lf 16577781927) (lf 16577781927)) (lf 3178857)) (node (node (lf 95119098552453) (lf 8855401009271242670104) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502125765) (lf 1062940781927301158) (lf 119310502125765) (lf 119310502125765)) (node (lf 13577312605488510992464) (lf 107757508788272) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 878296495538143256))))) (node (node (node (node (node (lf 90117) (lf 878300893584719896) (lf 90117) (lf 90117)) (node (lf 125906229502117) (lf 92369446338588) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147913) (lf 107762541953072) (lf 128106595147913) (lf 128106595147913)) (node (lf 141303419363561) (lf 129749620490288) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1122313) (lf 1008900880973791267) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 1080987067146436704) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426780905495) (lf 129751499767816) (lf 65426780905495) (lf 65426780905495)) (lf 3293443)) (node (node (lf 96216999387275) (lf 1008923977362178134) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416508055) (lf 8855446060660679245876) (lf 12416508055) (lf 12416508055)) (node (lf 17181712600) (lf 9932767252) (lf 17181712600) (lf 17181712600)) (lf 3277107)) (node (node (lf 31337759301641) (lf 1008916277358231624) (lf 31337759301641) (lf 31337759301641)) (node (lf 175926222979120) (lf 891797947900542990) (lf 175926222979120) (lf 175926222979120)) (node (lf 13282160193960349040712) (lf 129755526299716) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244397))) (node (node (node (lf 1597579) (lf 1008913529116033048) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 7895990175650529263644) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388872717) (lf 972885282054144068) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662517) (lf 1062950674377605176) (lf 16443662517) (lf 16443662517))) (node (node (lf 92918464454789) (lf 963865983540813870) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664227982) (lf 7896071249239915102252) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1777753) (lf 891787498379329544) (lf 1777753) (lf 1777753)) (lf 3211535)) (node (node (lf 5570224147) (lf 1008889889079164952) (lf 5570224147) (lf 5570224147)) (node (lf 4362543129) (lf 1008923970718318668) (lf 4362543129) (lf 4362543129)) (node (lf 1990851) (lf 7305658333195195957270) (lf 1990851) (lf 1990851)) (lf 3178821)) (node (node (lf 972861642219094152) (lf 8264843990133075312664) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 55530505150469) (lf 1071941933398343700) (lf 55530505150469) (lf 55530505150469)) (node (lf 16040943819) (lf 16509747280) (lf 16040943819) (lf 16040943819)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 1008895937198424092) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 8855337961075482624028) (lf 1400875) (lf 1400875)) (node (lf 130856783495310) (lf 127553751547984) (lf 130856783495310) (lf 130856783495310)) (node (lf 7986815065) (lf 8560262135479863541828) (lf 7986815065) (lf 7986815065))) (node (node (lf 2885804043) (lf 1008905279020490804) (lf 2885804043) (lf 2885804043)) (node (lf 1466515) (lf 7896017207143898185774) (lf 1466515) (lf 1466515)) (node (lf 119311441666201) (lf 107761535320076) (lf 119311441666201) (lf 119311441666201)) (lf 3375389)) (node (node (lf 99516339626131) (lf 11275468876) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548443) (lf 972862740790706184) (lf 1548443) (lf 1548443)) (node (lf 15638241477) (lf 101166210285606) (lf 15638241477) (lf 15638241477)) (lf 3211601)) (node (node (lf 103364630364308) (lf 8264916047727113371672) (lf 103364630364308) (lf 103364630364308)) (node (lf 15503909063) (lf 13154607172) (lf 15503909063) (lf 15503909063)) (node (lf 1080994218402152620) (lf 17181884534) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 94568939913260))) (node (node (node (lf 2617368583) (lf 123156577935456) (lf 2617368583) (lf 2617368583)) (node (lf 90671650296583557193433100) (lf 1008901985317683246) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16443449555) (lf 630578719991365640) (lf 16443449555) (lf 16443449555)) (node (lf 17181868220) (lf 140751984590928) (lf 17181868220) (lf 17181868220))) (node (node (lf 9887797121270128132100) (lf 109964249628744) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973625493) (lf 8855401021365870575662) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321693) (lf 101164599672846) (lf 6510321693) (lf 6510321693)) (lf 3162407)) (node (node (lf 1677910023) (lf 963865987433283630) (lf 1677910023) (lf 1677910023)) (node (lf 12953559197) (lf 891797947766325260) (lf 12953559197) (lf 12953559197)) (node (lf 7986798663) (lf 16375513136) (lf 7986798663) (lf 7986798663)) (lf 3473761)) (node (node (lf 1351717) (lf 864774696439644184) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 1062939682415673380) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 882796791798988838) (lf 1974385) (lf 1974385)) (lf 123154966773827)))) (node (node (node (node (lf 548875) (lf 900803493190197272) (lf 548875) (lf 548875)) (node (lf 8412490009117514285188) (lf 6420241642551826022428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668906121) (lf 127553751547952) (lf 128107668906121) (lf 128107668906121)) (node (lf 140753663541484) (lf 1062977062656868400) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9740205143286557491204) (lf 1080958479508570156) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026049777679) (lf 783720898263105580) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441748119) (lf 8707601867903835865096) (lf 119311441748119) (lf 119311441748119)) (lf 3482023)) (node (node (lf 11745239183) (lf 1080987063388209187) (lf 11745239183) (lf 11745239183)) (node (lf 16577454247) (lf 8855337980866691924032) (lf 16577454247) (lf 16577454247)) (node (lf 1892581) (lf 17181081620) (lf 1892581) (lf 1892581)) (lf 3359035)) (node (node (lf 48932092846089) (lf 131951059927116) (lf 48932092846089) (lf 48932092846089)) (node (lf 140750441922748) (lf 1071941932995690510) (lf 140750441922748) (lf 140750441922748)) (node (lf 128108474212521) (lf 13288210502) (lf 128108474212521) (lf 128108474212521)) (lf 3285391))) (node (node (node (lf 1089541) (lf 774708756574732316) (lf 1089541) (lf 1089541)) (node (lf 101716168335497) (lf 810733699934355484) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114947084) (lf 1098986071620747332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007221) (lf 891820483728162884) (lf 2007221) (lf 2007221))) (node (node (lf 92919001391241) (lf 1008913530592428078) (lf 92919001391241) (lf 92919001391241)) (node (lf 62126769446959) (lf 7896107278036934131756) (lf 62126769446959) (lf 62126769446959)) (node (lf 5973401673) (lf 972852292208951304) (lf 5973401673) (lf 5973401673)) (lf 3178773)) (node (node (lf 14161207443) (lf 783712106733486108) (lf 14161207443) (lf 14161207443)) (node (lf 12953526441) (lf 698134917183275016) (lf 12953526441) (lf 12953526441)) (node (lf 7315726437) (lf 1062931982679932950) (lf 7315726437) (lf 7315726437)) (lf 3342661)) (node (node (lf 972878684850651272) (lf 864783497632940056) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11953940559313576148996) (lf 747682760361295894) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129722466349) (lf 130856380121176) (lf 62129722466349) (lf 62129722466349)) (lf 3408255))) (node (node (node (lf 11074117765) (lf 1080971123422527516) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 8265105201110486532124) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192781) (lf 135250333057104) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852597305) (lf 9003056050843736145988) (lf 7852597305) (lf 7852597305))) (node (node (lf 11476787339) (lf 900827140743299136) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 864786791067549742) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709622395033) (lf 135249326424076) (lf 123709622395033) (lf 123709622395033)) (lf 3490077)) (node (node (lf 99516339658901) (lf 783720902826508332) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466539) (lf 1098963530357309448) (lf 1466539) (lf 1466539)) (node (lf 15906676901) (lf 118758396592166) (lf 15906676901) (lf 15906676901)) (lf 3408215)) (node (node (lf 2342934) (lf 7379481339386699038744) (lf 2342934) (lf 2342934)) (node (lf 44535120453701) (lf 15570526312) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584210991) (lf 8560172045895129923620) (lf 7584210991) (lf 7584210991)) (lf 107214061830190))) (node (node (node (lf 4765048839) (lf 783720896249823267) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307602444) (lf 98967321411636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564237461) (lf 666607517010395144) (lf 14564237461) (lf 14564237461)) (node (lf 3129454) (lf 1071986461069115472) (lf 3129454) (lf 3129454))) (node (node (lf 95117487743109) (lf 1008916278633300040) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936804533563976614036) (lf 7896071253637961613364) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827031) (lf 135249460641806) (lf 1827031) (lf 1827031)) (lf 3309863)) (node (node (lf 10268893331) (lf 900818891184865332) (lf 10268893331) (lf 10268893331)) (node (lf 1548469) (lf 1062934733606715404) (lf 1548469) (lf 1548469)) (node (lf 16577798375) (lf 108863999754296) (lf 16577798375) (lf 16577798375)) (lf 3162467)) (node (node (lf 55528894275589) (lf 900803493458673688) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333810761) (lf 140748495478820) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856913489) (lf 1062940778772955174) (lf 62129856913489) (lf 62129856913489)) (lf 131954482741360)))) (node (node (node (node (lf 1138821) (lf 83567984533528) (lf 1138821) (lf 1138821)) (node (lf 1324083581831888902) (lf 774704902915325980) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 8560262138234951729288) (lf 891813891691561016) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852679219) (lf 882806687403638840) (lf 7852679219) (lf 7852679219))) (node (node (lf 1188989885655097348) (lf 810743601377476654) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 96218744414351) (lf 7084360466799689891884) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441649815) (lf 74772159791112) (lf 119311441649815) (lf 119311441649815)) (lf 3211529)) (node (node (lf 79724123619464) (lf 92369178460184) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974287270038) (lf 8265105220901695832128) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1876131) (lf 891794095449096212) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 84122774184073) (lf 756690509505986584) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 738675560972320788) (lf 581699) (lf 581699)) (node (lf 8855486620552901755048) (lf 130855172161606) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457393))) (node (node (node (lf 4630585349) (lf 878307490923020316) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160357) (lf 7379562406379015110684) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040681615) (lf 972886381565771846) (lf 16040681615) (lf 16040681615)) (node (lf 974935) (lf 1153030369411907652) (lf 974935) (lf 974935))) (node (node (lf 6198790635083801870468) (lf 1080971124630487086) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1369155863667154990) (lf 1008900880974053420) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 53332287234073) (lf 1107960283043332104) (lf 53332287234073) (lf 53332287234073)) (lf 3211543)) (node (node (lf 29139004465171) (lf 85771571265564) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973658265) (lf 10402988040) (lf 101716973658265) (lf 101716973658265)) (node (lf 7315693637) (lf 108862657576996) (lf 7315693637) (lf 7315693637)) (lf 3293511)) (node (node (lf 1286173) (lf 1008898685709058072) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 85222218137622) (lf 1630279) (lf 1630279)) (node (lf 110016382146554406048989228) (lf 129757942218856) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3539327))) (node (node (node (lf 13221798021) (lf 105564391891008) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 810742502201393196) (lf 15772016811) (lf 15772016811)) (node (lf 12470512451469747699730) (lf 1108004265991782488) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1693418338862825528) (lf 1098987168514834502) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1155085) (lf 963875884313002048) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 900815588086579246) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827027) (lf 891789697402585100) (lf 1827027) (lf 1827027)) (lf 3490079)) (node (node (lf 12147957909) (lf 94567664287788) (lf 12147957909) (lf 12147957909)) (node (lf 4362575925) (lf 698139315498287116) (lf 4362575925) (lf 4362575925)) (node (lf 1892455) (lf 12348489776) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 303139) (lf 8855220865286147522584) (lf 303139) (lf 303139)) (node (lf 48933703852103) (lf 2097307) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194347) (lf 8781695104366632828964) (lf 16175194347) (lf 16175194347)) (lf 109964250185800))) (node (node (node (lf 13355786375) (lf 810742501865848876) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 109962437689416) (lf 130303739076749) (lf 130303739076749)) (node (lf 118761350267028) (lf 91268592222216) (lf 118761350267028) (lf 118761350267028)) (node (lf 141303419248833) (lf 9003074085033454960744) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 774698310208405636) (lf 117653516156995) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857884217955877012) (lf 7896107282434980642868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 193520556802136) (lf 828740402130911246) (lf 193520556802136) (lf 193520556802136)) (lf 3375405)) (node (node (lf 14429659287) (lf 1080962876280012852) (lf 14429659287) (lf 14429659287)) (node (lf 1581247) (lf 140747891376140) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 129754720993336) (lf 16040911047) (lf 16040911047)) (lf 3309923)) (node (node (lf 10773348927598900822020) (lf 1008889885857775640) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99135754527527676485877828) (lf 91269867634726) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129722695729) (lf 882806686598234160) (lf 62129722695729) (lf 62129722695729)) (lf 107213659242520)))) (node (node (node (node (lf 1138823) (lf 963853888912908312) (lf 1138823) (lf 1138823)) (node (lf 11342766215) (lf 6641611578635998052380) (lf 11342766215) (lf 11342766215)) (node (lf 5167996939) (lf 1098979474550980664) (lf 5167996939) (lf 5167996939)) (node (lf 1108019665060905138) (lf 891813886658396216) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 92919001325703) (lf 900827139535339566) (lf 92919001325703) (lf 92919001325703)) (node (lf 855780147877691534) (lf 8264952087519248678956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571222) (lf 882780299124572168) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178765)) (node (node (lf 9731932296) (lf 864774701003046936) (lf 9731932296) (lf 9731932296)) (node (lf 1515577) (lf 1008916274136842312) (lf 1515577) (lf 1515577)) (node (lf 1892515) (lf 108861718052886) (lf 1892515) (lf 1892515)) (lf 3473729)) (node (node (lf 119307280490633) (lf 7084252369413516525592) (lf 119307280490633) (lf 119307280490633)) (node (lf 1630403) (lf 891797948303196180) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 15570108496) (lf 7449976939) (lf 7449976939)) (lf 3375481))) (node (node (node (lf 2483200005) (lf 89620667269148) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962468516) (lf 8855301932278463594524) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130856783528134) (lf 1098987171132375110) (lf 130856783528134) (lf 130856783528134)) (node (lf 135805928259798) (lf 1071964470836330564) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7379454317793767399558) (lf 98966985867316) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11289920812058490978322) (lf 8855446056262632734764) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14564384969) (lf 9003074032256896827400) (lf 14564384969) (lf 14564384969)) (lf 3375385)) (node (node (lf 10182836929063844724740) (lf 94569275457580) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 172627352502314) (lf 828747552714588168) (lf 172627352502314) (lf 172627352502314)) (node (lf 6778560549) (lf 130852890460196) (lf 6778560549) (lf 6778560549)) (lf 3457353)) (node (node (lf 1279072875734867980) (lf 7084324427007554584600) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12027736550504384708614) (lf 1107970730551590934) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177957) (lf 135255768875116) (lf 16175177957) (lf 16175177957)) (lf 89620667826204))) (node (node (node (lf 1543577607) (lf 13087604812) (lf 1543577607) (lf 1543577607)) (node (lf 26941055082509) (lf 1008900885806055468) (lf 26941055082509) (lf 26941055082509)) (node (lf 16309215443) (lf 1099005862830047336) (lf 16309215443) (lf 16309215443)) (node (lf 17248985325) (lf 9003056051943247773766) (lf 17248985325) (lf 17248985325))) (node (node (lf 42333143932933) (lf 1008911876090257472) (lf 42333143932933) (lf 42333143932933)) (node (lf 93091568025198314593337364) (lf 963865983540887598) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728667) (lf 1071933684510752780) (lf 1728667) (lf 1728667)) (lf 3227941)) (node (node (lf 12147925125) (lf 810743600102408238) (lf 12147925125) (lf 12147925125)) (node (lf 4094074909) (lf 747682759690207244) (lf 4094074909) (lf 4094074909)) (node (lf 7047274535) (lf 14496235568) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 1351843) (lf 7896017195049270280216) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 882795697320525860) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194287) (lf 140748628820006) (lf 16175194287) (lf 16175194287)) (lf 117657408552995))) (node (node (node (lf 11208417415) (lf 900814488306475052) (lf 11208417415) (lf 11208417415)) (node (lf 1062944631225090188) (lf 117659019165772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426915254343) (lf 108860778528776) (lf 65426915254343) (lf 65426915254343)) (lf 3195139)) (node (node (lf 1171471) (lf 123158389325900) (lf 1171471) (lf 1171471)) (node (lf 16577405107) (lf 1008905279020564532) (lf 16577405107) (lf 16577405107)) (node (lf 140752589668568) (lf 8707908115977032499214) (lf 140752589668568) (lf 140752589668568)) (lf 3178801)) (node (node (lf 1253401) (lf 1008911879311720512) (lf 1253401) (lf 1253401)) (node (lf 1441187618913452080) (lf 747682759824424974) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15503777959) (lf 108864805060676) (lf 15503777959) (lf 15503777959)) (lf 3211625)) (node (node (lf 125905692598437) (lf 8855446045267516456984) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147973) (lf 1071947981182058534) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577312605488510795824) (lf 972885277557686320) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 783709901133471768))))) (node (node (node (node (node (lf 90119) (lf 864780748853870616) (lf 90119) (lf 90119)) (node (lf 125905692565637) (lf 963862689703706652) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906181) (lf 108862053597232) (lf 128107668906181) (lf 128107668906181)) (node (lf 141303419347177) (lf 130849266335792) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 40133852209159) (lf 1008900885470511148) (lf 40133852209159) (lf 40133852209159)) (node (lf 61026184060967) (lf 6641611587432091074604) (lf 61026184060967) (lf 61026184060967)) (node (lf 12618104419557713788998) (lf 130851011411976) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3326211)) (node (node (lf 9731956875) (lf 1080981565829988387) (lf 9731956875) (lf 9731956875)) (node (lf 16577405095) (lf 900825483691229248) (lf 16577405095) (lf 16577405095)) (node (lf 843877) (lf 127553281785876) (lf 843877) (lf 843877)) (lf 3309875)) (node (node (lf 48929945346057) (lf 1080973871396290632) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115624304824) (lf 85221681266702) (lf 106115624304824) (lf 106115624304824)) (node (lf 132506789404873) (lf 134153572876356) (lf 132506789404873) (lf 132506789404873)) (lf 3309933))) (node (node (node (lf 1335443) (lf 1080953530968047640) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 8264925057125391384604) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162573) (lf 1044942876092203076) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662517) (lf 1098979471933440056) (lf 16443662517) (lf 16443662517))) (node (node (lf 110510650499205) (lf 963877534318641198) (lf 110510650499205) (lf 110510650499205)) (node (lf 8781505959233624260750) (lf 8265006130714777223212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348809) (lf 7969885227341442498568) (lf 53332287348809) (lf 53332287348809)) (lf 3244303)) (node (node (lf 10134659219) (lf 1080947483117223960) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 1080981565829988428) (lf 12953526453) (lf 12953526453)) (node (lf 1990819) (lf 7231952421693516349462) (lf 1990819) (lf 1990819)) (lf 3195205)) (node (node (lf 972878684850667668) (lf 8855139800492854706200) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11953940561512800755778) (lf 140747891441684) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1071986469458493610) (lf 2097232) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3416479))) (node (node (node (lf 11074084997) (lf 1008892084880957468) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 963856087936237596) (lf 3154485291) (lf 3154485291)) (node (lf 1071978770662473870) (lf 129752774836304) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986815033) (lf 8707836088069808390212) (lf 7986815033) (lf 7986815033))) (node (node (lf 9597722763) (lf 1008913530995081268) (lf 9597722763) (lf 9597722763)) (node (lf 1990835) (lf 8264952088618760306734) (lf 1990835) (lf 1990835)) (node (lf 15101272265) (lf 9395896332) (lf 15101272265) (lf 15101272265)) (lf 3391773)) (node (node (lf 10537312403) (lf 117659019640918) (lf 10537312403) (lf 10537312403)) (node (lf 1564851) (lf 1044920334828765192) (lf 1564851) (lf 1564851)) (node (lf 15638241445) (lf 107763280150566) (lf 15638241445) (lf 15638241445)) (lf 3244369)) (node (node (lf 103364630364300) (lf 8855211858086892765208) (lf 103364630364300) (lf 103364630364300)) (node (lf 14430036103) (lf 13288824902) (lf 14430036103) (lf 14430036103)) (node (lf 1957999) (lf 7231952429390097743908) (lf 1957999) (lf 1957999)) (lf 94567664214060))) (node (node (node (lf 4764852231) (lf 123156577386563) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 1080959579355742254) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564352149) (lf 8707502788712033533960) (lf 14564352149) (lf 14564352149)) (node (lf 17181802684) (lf 1062977062656868432) (lf 17181802684) (lf 17181802684))) (node (node (lf 86321394720907) (lf 963880282359513160) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702591025317) (lf 8855446057362144362542) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241755165) (lf 107761669537806) (lf 6241755165) (lf 6241755165)) (lf 3211559)) (node (node (lf 5838675991) (lf 1008901983707070510) (lf 5838675991) (lf 5838675991)) (node (lf 1581245) (lf 85221547048972) (lf 1581245) (lf 1581245)) (node (lf 7986798631) (lf 16509747248) (lf 7986798631) (lf 7986798631)) (lf 3490145)) (node (node (lf 29140078338053) (lf 7896071238244798824472) (lf 29140078338053) (lf 29140078338053)) (node (lf 57730333745221) (lf 1071946881670430756) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856946281) (lf 7969876236634862157862) (lf 62129856946281) (lf 62129856946281)) (lf 123158389719136)))) (node (node (node (node (lf 548883) (lf 900827138058944536) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 6641602571436743295004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044953874296258756) (lf 129752774836272) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 140753663541480) (lf 1071984262045827120) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1188989884648439812) (lf 1080958476085649452) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11142328842871013457958) (lf 7895990184446622285868) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 122610110881991) (lf 7305658325498614562824) (lf 122610110881991) (lf 122610110881991)) (lf 3514795)) (node (node (lf 11745222791) (lf 1080987066810892384) (lf 11745222791) (lf 11745222791)) (node (lf 16577257623) (lf 963875879145537600) (lf 16577257623) (lf 16577257623)) (node (lf 1925349) (lf 8781478922788425629716) (lf 1925349) (lf 1925349)) (lf 3391803)) (node (node (lf 10330573028832560988180) (lf 1008923973939626070) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140750441922744) (lf 1107970730014720014) (lf 140750441922744) (lf 140750441922744)) (node (lf 132506789159081) (lf 118760544075846) (lf 132506789159081) (lf 132506789159081)) (lf 3309935))) (node (node (node (lf 872488965) (lf 783715955829489692) (lf 872488965) (lf 872488965)) (node (lf 128105521160359) (lf 7896017197248293535772) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939107644646129676) (lf 1107993270875504708) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023543) (lf 7969885260326791331908) (lf 2023543) (lf 2023543))) (node (node (lf 110511187435657) (lf 1080959575597105187) (lf 110511187435657) (lf 110511187435657)) (node (lf 62126769446957) (lf 8265042159511796252716) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106505241) (lf 1062924286098538504) (lf 48934106505241) (lf 48934106505241)) (lf 3195157)) (node (node (lf 7748434236364146507923) (lf 810733704497758236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526425) (lf 698136016694919176) (lf 12953526425) (lf 12953526425)) (node (lf 7852597349) (lf 1098960780235767830) (lf 7852597349) (lf 7852597349)) (lf 3162439)) (node (node (lf 1286299) (lf 900812294651969560) (lf 1286299) (lf 1286299)) (node (lf 11953940561512599404548) (lf 85222217875478) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 59930162339885) (lf 134154915053656) (lf 59930162339885) (lf 59930162339885)) (lf 3441023))) (node (node (node (lf 13221601413) (lf 94569275613228) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 8855401011470265925660) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192777) (lf 17181139024) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852466233) (lf 972886377069412422) (lf 7852466233) (lf 7852466233))) (node (node (lf 13624270987) (lf 105564055633984) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864371) (lf 7896071250339426730030) (lf 64325255864371) (lf 64325255864371)) (node (lf 1008925627905540248) (lf 17181016076) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3359007)) (node (node (lf 10537345173) (lf 810742500590780460) (lf 10537345173) (lf 10537345173)) (node (lf 1466523) (lf 1107970729612066824) (lf 1466523) (lf 1466523)) (node (lf 16443547845) (lf 130853024677926) (lf 16443547845) (lf 16443547845)) (lf 3424599)) (node (node (lf 2342926) (lf 783709903146827800) (lf 2342926) (lf 2342926)) (node (lf 48933166964805) (lf 15838961772) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960495) (lf 7969885242734605287460) (lf 7449960495) (lf 7449960495)) (lf 107214464483380))) (node (node (node (lf 9597689991) (lf 783720904101576748) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 1008905283852566580) (lf 130303739125925) (lf 130303739125925)) (node (lf 16443449493) (lf 8707529810309797806088) (lf 16443449493) (lf 16443449493)) (node (lf 17248952545) (lf 1099008059235991632) (lf 17248952545) (lf 17248952545))) (node (node (lf 95118293082253) (lf 1008916274136809539) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002857885867424759972) (lf 8265006135112823734324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843297) (lf 17181032462) (lf 1843297) (lf 1843297)) (lf 3326247)) (node (node (lf 118207768879251) (lf 98965710798900) (lf 118207768879251) (lf 118207768879251)) (node (lf 12684992669) (lf 1071941932861472780) (lf 12684992669) (lf 12684992669)) (node (lf 15638257863) (lf 12348686392) (lf 15638257863) (lf 15638257863)) (lf 3195235)) (node (node (lf 10773132750418740527108) (lf 7896107267041817853976) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852041) (lf 91269867372582) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856913457) (lf 1071947978161913894) (lf 62129856913457) (lf 62129856913457)) (lf 734172511369134104)))) (node (node (node (node (lf 1204357) (lf 107212584878104) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 7895981168451274506268) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044953874296258696) (lf 101165472284728) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7986896979) (lf 7969876246530466807864) (lf 7986896979) (lf 7986896979))) (node (node (lf 84122371432583) (lf 864786790262095907) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403384971431) (lf 7379508371979579588652) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 828737103596027912) (lf 135804116066455) (lf 135804116066455)) (lf 3227913)) (node (node (lf 79724123619464) (lf 774702708455473176) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107986675349635222) (lf 8855401031261475225664) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1925351) (lf 1044916484390387732) (lf 1925351) (lf 1925351)) (lf 3375425)) (node (node (lf 101715094462601) (lf 6346382606463792283672) (lf 101715094462601) (lf 101715094462601)) (node (lf 614467) (lf 747682760227078164) (lf 614467) (lf 614467)) (node (lf 1049465172316979368) (lf 135253218738246) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 900805692213452828) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 864776895462899740) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966907023) (lf 1044943975603830854) (lf 14966907023) (lf 14966907023)) (node (lf 7986896983) (lf 972885277557784644) (lf 7986896983) (lf 7986896983))) (node (node (lf 7379382255801213173892) (lf 864790095440904244) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466419) (lf 1080958476085723180) (lf 1466419) (lf 1466419)) (node (lf 6510288921) (lf 8707836055084459556872) (lf 6510288921) (lf 6510288921)) (lf 3227927)) (node (node (lf 29139004497941) (lf 963856091828633628) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288604825) (lf 738675560167014408) (lf 106115288604825) (lf 106115288604825)) (node (lf 7315693605) (lf 11006509092) (lf 7315693605) (lf 7315693605)) (lf 3342663)) (node (node (lf 1279055281468375052) (lf 1080956279747117080) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12027664485213765386246) (lf 972862741730230294) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16175177963) (lf 130857453863016) (lf 16175177963) (lf 16175177963)) (lf 105564055560256))) (node (node (node (lf 7231862348606289805445) (lf 109962438402120) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 900814494748966956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1761491) (lf 140751985139800) (lf 1761491) (lf 1761491)) (node (lf 1693418338862694456) (lf 1107994367903793222) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 24740957888523) (lf 963875879145463872) (lf 24740957888523) (lf 24740957888523)) (node (lf 64325255864341) (lf 7896107279136445759534) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827019) (lf 972854491232206860) (lf 1827019) (lf 1827019)) (lf 3522847)) (node (node (lf 99516339626117) (lf 963864887921655852) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575917) (lf 698140415009931276) (lf 4362575917) (lf 4362575917)) (node (lf 7449944167) (lf 13153894448) (lf 7449944167) (lf 7449944167)) (lf 3440987)) (node (node (lf 319523) (lf 7084360455804573614104) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 747687708499165220) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507192090799) (lf 91264834207782) (lf 132507192090799) (lf 132507192090799)) (lf 10939924556))) (node (node (node (lf 10134610055) (lf 810742495423397932) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884109) (lf 963880282695057480) (lf 130304812884109) (lf 130304812884109)) (node (lf 134154915823764) (lf 9127198728) (lf 134154915823764) (lf 134154915823764)) (lf 141303352131776)) (node (node (lf 774704907479523466) (lf 117660831105100) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 9002857885867424645268) (lf 8265042163909842763828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 193520556802128) (lf 882783597659455502) (lf 193520556802128) (lf 193520556802128)) (lf 3391789)) (node (node (lf 14429642899) (lf 900825488254632000) (lf 14429642899) (lf 14429642899)) (node (lf 12953575599) (lf 698140415144149006) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 130854232637496) (lf 16040911015) (lf 16040911015)) (lf 3342691)) (node (node (lf 88255274414894044026257412) (lf 1080947480969445400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135754527527676485877768) (lf 972868789379727398) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129722499121) (lf 101160438923312) (lf 62129722499121) (lf 62129722499121)) (lf 774702701744513048)))) (node (node (node (node (lf 1335431) (lf 963877532842246168) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 7084333436405832597532) (lf 15503532199) (lf 15503532199)) (node (lf 1925323) (lf 140749837656120) (lf 1925323) (lf 1925323)) (node (lf 2007157) (lf 9002902921859335503928) (lf 2007157) (lf 2007157))) (node (node (lf 110511187370119) (lf 95668450983982) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176664260774) (lf 8855247897879028072492) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076770979996205891734) (lf 7969876220142187741192) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195149)) (node (node (lf 1204243) (lf 900803498022076440) (lf 1204243) (lf 1204243)) (node (lf 35737953542169) (lf 1080973869248512072) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990891) (lf 10066984982) (lf 1990891) (lf 1990891)) (lf 3506497)) (node (node (lf 119309428007061) (lf 7379400274593406222360) (lf 119309428007061) (lf 119309428007061)) (node (lf 1663171) (lf 85222083919892) (lf 1663171) (lf 1663171)) (node (lf 7449960491) (lf 15838576720) (lf 7449960491) (lf 7449960491)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 85767007789084) (lf 4630683653) (lf 4630683653)) (node (lf 1044928033423917192) (lf 900805692481929244) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 122059348295822) (lf 1107994370387132486) (lf 122059348295822) (lf 122059348295822)) (node (lf 7986913385) (lf 1098986069003206724) (lf 7986913385) (lf 7986913385))) (node (node (lf 7379454317793767399556) (lf 98961147322420) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1482931) (lf 7084360467899201519662) (lf 1482931) (lf 1482931)) (node (lf 14564384921) (lf 90169349013516) (lf 14564384921) (lf 14564384921)) (lf 3408153)) (node (node (lf 86321931657363) (lf 95668787085358) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564861) (lf 882790748243132424) (lf 1564861) (lf 1564861)) (node (lf 107598678076773038304034852) (lf 135250937036836) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3391821)) (node (node (lf 10478164998020038557708) (lf 7379472332187444281368) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 14430052551) (lf 11007123492) (lf 14430052551) (lf 14430052551)) (node (lf 132507057823917) (lf 135255903092846) (lf 132507057823917) (lf 132507057823917)) (lf 107212853870620))) (node (node (node (lf 2617319431) (lf 117659019796566) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 1080958479844114476) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134419) (lf 1071986464089030764) (lf 14430134419) (lf 14430134419)) (node (lf 17248919741) (lf 1044953867785797712) (lf 17248919741) (lf 17248919741))) (node (node (lf 42334217674757) (lf 1008913531800387648) (lf 42334217674757) (lf 42334217674757)) (node (lf 93091568025198314593222676) (lf 1008901980485681198) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1663131) (lf 1107962482066587660) (lf 1663131) (lf 1663131)) (lf 3260709)) (node (node (lf 6641530511650192507012) (lf 864786795630952494) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094009373) (lf 85221546786828) (lf 4094009373) (lf 4094009373)) (node (lf 7986864231) (lf 15570108464) (lf 7986864231) (lf 7986864231)) (lf 3375457)) (node (node (lf 1368227) (lf 8264952076524132401176) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 891802896575283236) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 7231952430489609371686) (lf 16040943791) (lf 16040943791)) (lf 117660831580246))) (node (node (node (lf 13355901063) (lf 900827139401121836) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674252) (lf 123156577386572) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48934106488855) (lf 9127460872) (lf 48934106488855) (lf 48934106488855)) (lf 3219847)) (node (node (lf 3154239499) (lf 131952334995532) (lf 3154239499) (lf 3154239499)) (node (lf 12819308711) (lf 1080962874132234292) (lf 12819308711) (lf 12819308711)) (node (lf 15101313240) (lf 9932505108) (lf 15101313240) (lf 15101313240)) (lf 3211569)) (node (node (lf 13745439023113) (lf 1080969473349779520) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187618913452080) (lf 85221681004558) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1908841) (lf 13153992772) (lf 1908841) (lf 1908841)) (lf 3309929)) (node (node (lf 99517145063557) (lf 774711505353801756) (lf 99517145063557) (lf 99517145063557)) (node (lf 110514274869385) (lf 1098969578946330662) (lf 110514274869385) (lf 110514274869385)) (node (lf 13577312604388730732592) (lf 108857020432432) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 783715955561054232))))) (node (node (node (node (node (lf 155655) (lf 878307490654584856) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 1008898685977493532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 119310502109321) (lf 10402529328) (lf 119310502109321) (lf 119310502109321)) (node (lf 1153054011731837160) (lf 134148203872304) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 40133852209157) (lf 1008900880973979692) (lf 40133852209157) (lf 40133852209157)) (node (lf 61026184060943) (lf 7084333445201925619756) (lf 61026184060943) (lf 61026184060943)) (node (lf 12617969311018801217558) (lf 135249057988616) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3350935)) (node (node (lf 96216999387271) (lf 1080981565829988419) (lf 96216999387271) (lf 96216999387271)) (node (lf 16577405079) (lf 7896107289032050409536) (lf 16577405079) (lf 16577405079)) (node (lf 876645) (lf 129752305074196) (lf 876645) (lf 876645)) (lf 3391797)) (node (node (lf 31337759285257) (lf 117657408553036) (lf 31337759285257) (lf 31337759285257)) (node (lf 1153027620231151800) (lf 972862741193359374) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789404841) (lf 135253084520516) (lf 132506789404841) (lf 132506789404841)) (lf 3162479))) (node (node (node (lf 1597587) (lf 1080971123154092056) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 8855220867485170778140) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 1062957274601717828) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007269) (lf 1107986671322398776) (lf 2007269) (lf 2007269))) (node (node (lf 92919001325701) (lf 1008901984982138926) (lf 92919001325701) (lf 92919001325701)) (node (lf 35737416622125) (lf 8855301941074556616748) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510288983) (lf 8707754990291166740488) (lf 6510288983) (lf 6510288983)) (lf 3260687)) (node (node (lf 12013707411) (lf 92369446895644) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 1080987063388209228) (lf 12416622761) (lf 12416622761)) (node (lf 8929278100447367282850) (lf 882787995705966614) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227973)) (node (node (lf 7969822186296669536392) (lf 774711505085366296) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11953832472922519257092) (lf 10403102742) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941613) (lf 127557845188696) (lf 1941613) (lf 1941613)) (lf 3359103))) (node (node (node (lf 13221568645) (lf 1008913529384468508) (lf 13221568645) (lf 13221568645)) (node (lf 3020251147) (lf 1008892084881031196) (lf 3020251147) (lf 3020251147)) (node (lf 53331750395977) (lf 130852286480464) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986683961) (lf 8781623064364780814404) (lf 7986683961) (lf 7986683961))) (node (node (lf 11476770955) (lf 1080962877555081268) (lf 11476770955) (lf 11476770955)) (node (lf 16308920467) (lf 8855247898978539700270) (lf 16308920467) (lf 16308920467)) (node (lf 15101272217) (lf 118756651761676) (lf 15101272217) (lf 15101272217)) (lf 3440925)) (node (node (lf 12147925139) (lf 123156577779808) (lf 12147925139) (lf 12147925139)) (node (lf 1564843) (lf 1062934733338279944) (lf 1564843) (lf 1564843)) (node (lf 16443613413) (lf 108862791794726) (lf 16443613413) (lf 16443613413)) (lf 3277139)) (node (node (lf 846763051944411276) (lf 6641611576436974796824) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8486466154191170060422) (lf 1269840) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211051) (lf 7305793448880598712356) (lf 7584211051) (lf 7584211051)) (lf 107213927612460))) (node (node (node (lf 2617434119) (lf 123158389915744) (lf 2617434119) (lf 2617434119)) (node (lf 90673421184014633310388236) (lf 864790095776448564) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16443400341) (lf 7231790284410349322248) (lf 16443400341) (lf 16443400341)) (node (lf 16376496316) (lf 1071984262045827152) (lf 16376496316) (lf 16376496316))) (node (node (lf 95117487743115) (lf 963880277192015939) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025301) (lf 7379562419573154644020) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101321431) (lf 9530114062) (lf 15101321431) (lf 15101321431)) (lf 3227943)) (node (node (lf 5838659603) (lf 1080959577745129518) (lf 5838659603) (lf 5838659603)) (node (lf 12685058221) (lf 972862741059141644) (lf 12685058221) (lf 12685058221)) (node (lf 6912794663) (lf 2097200) (lf 6912794663) (lf 6912794663)) (lf 3514795)) (node (node (lf 55528894341157) (lf 8265006119719660945432) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 1098968479434702884) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856946257) (lf 891803991053746214) (lf 62129856946257) (lf 62129856946257)) (lf 131951059927075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83567984271384) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 7084324429206577840156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972888033719779464) (lf 130852286480432) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1990771) (lf 1071986461069115440) (lf 1990771) (lf 1990771))) (node (node (lf 9740205143286557491204) (lf 1080971124496269356) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11142328842871013457934) (lf 8264925065921484406828) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 122610110881943) (lf 747672310303211528) (lf 122610110881943) (lf 122610110881943)) (lf 3547567)) (node (node (lf 783705509597364358) (lf 1080987068958376032) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 855785096216887446) (lf 1008911876090331200) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1990885) (lf 7305793440084505690132) (lf 1990885) (lf 1990885)) (lf 3506491)) (node (node (lf 10330573028832560988168) (lf 1080981567977685078) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140750441906360) (lf 698140415546802196) (lf 140750441906360) (lf 140750441906360)) (node (lf 1080992019110461640) (lf 127556637229126) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342703))) (node (node (node (lf 1409359877) (lf 878297595318222876) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 8264952078723155656732) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040681671) (lf 140750642962500) (lf 16040681671) (lf 16040681671)) (node (lf 974963) (lf 8560181070686570725444) (lf 974963) (lf 974963))) (node (node (lf 110512261177481) (lf 1080959579020197934) (lf 110512261177481) (lf 110512261177481)) (node (lf 1369129474381430828) (lf 8855337969871575646252) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5973401625) (lf 1071931485487497224) (lf 5973401625) (lf 5973401625)) (lf 3277077)) (node (node (lf 1220629) (lf 864776900026302492) (lf 1220629) (lf 1220629)) (node (lf 12416524441) (lf 698139315229851656) (lf 12416524441) (lf 12416524441)) (node (lf 7047258181) (lf 11006246948) (lf 7047258181) (lf 7047258181)) (lf 3211591)) (node (node (lf 1269907) (lf 92369177903128) (lf 1269907) (lf 1269907)) (node (lf 13490495621) (lf 882790749182656534) (lf 13490495621) (lf 13490495621)) (node (lf 13429734148749317144652) (lf 135254426697816) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3473791))) (node (node (node (lf 11074183301) (lf 107213927809068) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 8855446047466539712540) (lf 15772000427) (lf 15772000427)) (node (lf 1513271052884082760) (lf 1044953871208480856) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7047159865) (lf 1062958370958999622) (lf 7047159865) (lf 7047159865))) (node (node (lf 13624500363) (lf 105558217089088) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 8265006131814288850990) (lf 64324987412517) (lf 64324987412517)) (node (lf 761939) (lf 738667310071709708) (lf 761939) (lf 761939)) (lf 3408159)) (node (node (lf 99516071190661) (lf 864785696119324716) (lf 99516071190661) (lf 99516071190661)) (node (lf 1400987) (lf 140747891343368) (lf 1400987) (lf 1400987)) (node (lf 16443547813) (lf 135251071254566) (lf 16443547813) (lf 16443547813)) (lf 3490135)) (node (node (lf 19193315342) (lf 7895990173451506008088) (lf 19193315342) (lf 19193315342)) (node (lf 57729259987013) (lf 15973179502) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927727) (lf 8560181053094384680996) (lf 7449927727) (lf 7449927727)) (lf 105564056191040))) (node (node (node (lf 10134560903) (lf 878297596391964716) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 963875884648546368) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443285653) (lf 6124994647185017716744) (lf 16443285653) (lf 16443285653)) (node (lf 17248952513) (lf 8707908156658962727000) (lf 17248952513) (lf 17248952513))) (node (node (lf 95118293049477) (lf 1008916280780783688) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759956) (lf 8855301945472603127860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1585320401323098192) (lf 1153012773601722382) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3195179)) (node (node (lf 10268893319) (lf 963869285968166964) (lf 10268893319) (lf 10268893319)) (node (lf 1548461) (lf 1098963530625744908) (lf 1548461) (lf 1548461)) (node (lf 15638257831) (lf 118759604551736) (lf 15638257831) (lf 15638257831)) (lf 3228003)) (node (node (lf 10773348927599370608674) (lf 8855337958876459368472) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57729796874249) (lf 882796796832153638) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856716849) (lf 8781623047872106397734) (lf 62129856716849) (lf 62129856716849)) (lf 702645109250031640)))) (node (node (node (node (lf 1335429) (lf 963853888912646168) (lf 1335429) (lf 1335429)) (node (lf 1324114368157466630) (lf 8264916049926136627228) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1044953874296242312) (lf 972878684984377400) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986896947) (lf 8707746009480191049784) (lf 7986896947) (lf 7986896947))) (node (node (lf 92918464454791) (lf 864786796906020910) (lf 92918464454791) (lf 92918464454791)) (node (lf 131404458746023) (lf 810742496027377708) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076798002144061571270) (lf 9076626821371245559816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293449)) (node (node (lf 9731948684) (lf 783709907710230552) (lf 9731948684) (lf 9731948684)) (node (lf 1107989974287171734) (lf 8855446067257749012544) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1990887) (lf 1062930883168305172) (lf 1990887) (lf 1990887)) (lf 3408193)) (node (node (lf 119307280507017) (lf 6420169582758764707864) (lf 119307280507017) (lf 119307280507017)) (node (lf 680003) (lf 828747553519894548) (lf 680003) (lf 680003)) (node (lf 1080992019110232232) (lf 17181491270) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3178869))) (node (node (node (lf 2483134469) (lf 900827138327379996) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 7896071240443822080028) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040648847) (lf 1062958374113345606) (lf 16040648847) (lf 16040648847)) (node (lf 16577880279) (lf 1044942872669454404) (lf 16577880279) (lf 16577880279))) (node (node (lf 7379454313395251101828) (lf 878307492533633076) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3557187603) (lf 8265105209906579554348) (lf 3557187603) (lf 3557187603)) (node (lf 5973286937) (lf 8707908112678497615880) (lf 5973286937) (lf 5973286937)) (lf 3277079)) (node (node (lf 29138736029701) (lf 1008892088102420508) (lf 29138736029701) (lf 29138736029701)) (node (lf 864792845361676440) (lf 747682759421771784) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 7852564549) (lf 118758262374436) (lf 7852564549) (lf 7852564549)) (lf 3375433)) (node (node (lf 1279072873654419468) (lf 6420241640352802766872) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12027736542807803314182) (lf 1044920335768289302) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057873069) (lf 135255500439656) (lf 132507057873069) (lf 132507057873069)) (lf 89620399390744))) (node (node (node (lf 1105927) (lf 109964250382408) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 94569274900524) (lf 1417261) (lf 1417261)) (node (lf 1990867) (lf 1062977065811017832) (lf 1990867) (lf 1990867)) (node (lf 1693418338057388088) (lf 140750776565830) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 42333143932939) (lf 963877535526600768) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987297813) (lf 8265042160611307880494) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826971) (lf 1044912086343876620) (lf 1826971) (lf 1826971)) (lf 3178789)) (node (node (lf 10537312389) (lf 1008900884195442732) (lf 10537312389) (lf 10537312389)) (node (lf 4362575901) (lf 10403020812) (lf 4362575901) (lf 4362575901)) (node (lf 7986815079) (lf 13288128560) (lf 7986815079) (lf 7986815079)) (lf 3490139)) (node (node (lf 352291) (lf 7379508360984463310872) (lf 352291) (lf 352291)) (node (lf 44535120453641) (lf 90170355744804) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194343) (lf 972868784883105830) (lf 16175194343) (lf 16175194343)) (lf 9664299075))) (node (node (node (lf 11208351879) (lf 864785697394393132) (lf 11208351879) (lf 11208351879)) (node (lf 846771849111306380) (lf 1008916278968844360) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134154513055892) (lf 101164197019656) (lf 134154513055892) (lf 134154513055892)) (lf 3162371)) (node (node (lf 774704907278172292) (lf 123156241842252) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416606375) (lf 8855337974269622157364) (lf 12416606375) (lf 12416606375)) (node (lf 193520556769360) (lf 972855590743834638) (lf 193520556769360) (lf 193520556769360)) (lf 3457325)) (node (node (lf 14429642887) (lf 105562780565568) (lf 14429642887) (lf 14429642887)) (node (lf 1564847) (lf 10403037198) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 135252279214136) (lf 16577781959) (lf 16577781959)) (lf 3457381)) (node (node (lf 99517413531813) (lf 8265105198911463276568) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485861384) (lf 1044926383417786406) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454063665) (lf 972878680487821360) (lf 62129454063665) (lf 62129454063665)) (lf 774708756306296856)))) (node (node (node (node (lf 1597575) (lf 1008889885857439768) (lf 1597575) (lf 1597575)) (node (lf 11745419399) (lf 7379481341585722294300) (lf 11745419399) (lf 11745419399)) (node (lf 1663115) (lf 891820488761327684) (lf 1663115) (lf 1663115)) (node (lf 1675403390463279156) (lf 9076689898154307928120) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 110512261111943) (lf 107214061273134) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071952929991475342) (lf 7379562415175108132908) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061472918) (lf 8707745983091911983112) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244301)) (node (node (lf 1543675923) (lf 83572548010008) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 8265105225299742343240) (lf 4362543157) (lf 4362543157)) (node (lf 1925315) (lf 129752439291926) (lf 1925315) (lf 1925315)) (lf 3522881)) (node (node (lf 119309428007049) (lf 702645109854011416) (lf 119309428007049) (lf 119309428007049)) (node (lf 1728707) (lf 972862741596012564) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 15972810832) (lf 16040960235) (lf 16040960235)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 107212853313564) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468488) (lf 7896107269240841109532) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130855441318030) (lf 140750777180230) (lf 130855441318030) (lf 130855441318030)) (node (lf 7986913369) (lf 1107993268392165444) (lf 7986913369) (lf 7986913369))) (node (node (lf 1138699) (lf 963869282075697204) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 7379508373079091216430) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509769) (lf 9395634188) (lf 123709622509769) (lf 123709622509769)) (lf 3424537)) (node (node (lf 99516071190675) (lf 105564391735360) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548467) (lf 891797947497889800) (lf 1548467) (lf 1548467)) (node (lf 15906709733) (lf 17181212708) (lf 15906709733) (lf 15906709733)) (lf 3457357)) (node (node (lf 103914386137229) (lf 774702703892070424) (lf 103914386137229) (lf 103914386137229)) (node (lf 15503794375) (lf 11141341222) (lf 15503794375) (lf 15503794375)) (node (lf 16175177901) (lf 17181818990) (lf 16175177901) (lf 16175177901)) (lf 11275624592))) (node (node (node (lf 4764803079) (lf 117659019165763) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 900815594260594734) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309182611) (lf 1108016360619688046) (lf 16309182611) (lf 16309182611)) (node (lf 17181868268) (lf 1062968266563715152) (lf 17181868268) (lf 17181868268))) (node (node (lf 42334217805837) (lf 1080969474624847936) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573477) (lf 1080959575597350958) (lf 134702322573477) (lf 134702322573477)) (node (lf 122059885199514) (lf 1153051256375050252) (lf 122059885199514) (lf 122059885199514)) (lf 3309861)) (node (node (lf 1237015) (lf 900815592649981998) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 828747552983023628) (lf 12953559221) (lf 12953559221)) (node (lf 7449927751) (lf 15838576688) (lf 7449927751) (lf 7449927751)) (lf 3408225)) (node (node (lf 1400995) (lf 8855247886883911794712) (lf 1400995) (lf 1400995)) (node (lf 48933703852101) (lf 972867689868099620) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911023) (lf 828753596270444582) (lf 16040911023) (lf 16040911023)) (lf 123154966773795))) (node (node (node (lf 13356032135) (lf 94568939356204) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763625100) (lf 131952670539852) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426915254295) (lf 118756383326216) (lf 65426915254295) (lf 65426915254295)) (lf 3227907)) (node (node (lf 3154239495) (lf 131954482479180) (lf 3154239495) (lf 3154239495)) (node (lf 12819308695) (lf 8265105214304626065460) (lf 12819308695) (lf 12819308695)) (node (lf 140752589668568) (lf 107762072190996) (lf 140752589668568) (lf 140752589668568)) (lf 3244337)) (node (node (lf 31337759301653) (lf 109960827076680) (lf 31337759301653) (lf 31337759301653)) (node (lf 175926223011896) (lf 828747553117241358) (lf 175926223011896) (lf 175926223011896)) (node (lf 7584161895) (lf 118760409858116) (lf 7584161895) (lf 7584161895)) (lf 3342697)) (node (node (lf 125905424130181) (lf 864783497901375516) (lf 125905424130181) (lf 125905424130181)) (node (lf 128107668906183) (lf 1107976778201088038) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507192107241) (lf 118753162035248) (lf 132507192107241) (lf 132507192107241)) (lf 878297595049787416))))))
set_option maxRecDepth 524288 in
private def p31256 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c3aa4fcb8ab63dea7e4c52f0aaa17b42c146e38f421b8c35b477f8d321dfc2c14fc78efe1a627e2c5f30b053ef608f818102d106660cc8fbc9f873c740444f6180fa3d823c0c46509bd10d621a84de892b0e6c03e8495078d110e3d18780887f10fc26a84428d431e8435047898f321e227ccc25f0a66109c7cc4fc19e1e0ac27ddc56700d607541428fba856707541594fbf83363ef602180b89f77166c10a878f8ba21bb4389878e9f7302fc0804fb784be109c0714fb5821602ea385c7a90e160cea7c6c56d1f193dee0ea8f7a89f713a427d4fb38c3218ea35cc7130d713ec629f859f0bfe170a7d7c505076d3eb634c87130e6a0ed61c983b49f57066c02180b49eef01ac7bb8f7c9f53064c05c4f779eee1bb27d3c5411e07180c7814fa5876e3e8e08086a50e613e8626c84d5092d1c962c8852704a6175415040938e4a1e8c0358092856708541598f0f9e1e1b8a24fc56700d6127a7cfc34105353e3e2b7822f08123e3a7cec03d023e0eac0b487230d631e843584f9b873201341d84f799ef2023a7ccc59b0b653e5e08f81689ec315b41cd83ff1ec13dc628c851b00510be617c83508ac70e4c2b18f7d1ee21cca7cac39b0a7e01341fd83b09f1b150c7c64edf873615ac1ff8ede8617157c1db430986120c2c1a84f938a0a3c2a3b6c7a30eda14227c8c56d07f63e3e2a1859481271cbc7954091812200040494f8d87f6163a7c5c5671e153e261c88f809f0f1b143674f8584a60d427c1c43702313c5678a87249f0300cc1d54f7f83aa159410b4f7d83aa159c10b4f1f83aa060c78f80909ef70a0c10a4f798d323dde38987351e553dd622a84a09ee73b0c397449f893e1bb27b8c75b0dd5123e28e85e08917123c24584de9edf3c043bc4f6d850a08527b5c3910a6e0eaa24fc7130e6a0eda24ec49d09a6127a7b4c4bd1dc1333e018802d199d158e2b1848307711a5e3ad8696868b065c03780b8862f15dc03983c6862b0c541a283169ecf01040888f429ecb15042ca40f983a603e235bc1d50d6d3d8e37386a58f321a927b0c493078d3d7e00881788d6f156c033821685eb1e2c35b42f185ea0cfc1784f5d8cd23d6e74481ca9eb313ac1de84969eaf139c27e4f55829a11d2280c4e90a013d4e26284fc8def1e5437b40cd888610ec066810e8603167c2f042fb86020bec1a84f518b8a10ea7a7c377061d3d3629280289e9704940bc4e938a1614342f0428f9d260a3a3bfc7130efd07c60e9803704c207c27a4c15905dd3d1e062810e9e8b13ac26f4f43818a03ca7a0ce031c0a17947004f3f828a39ea79ec3751d953cee3d9871186761c843884f398c760c3424c41c5835a071279bc0c501e13cd60d881ad01e13cce0ef824d00513c2e02f8f0a9e630dd41c2472d8212046233cc6790e5a0eda797c4570c353cb600e85269e57159c1dbc393076d3ca602884749e4f135c21e4f25857a0d42791c343069e09da790c1dd0aea149a78fc2171e3b3a6c3484f1b89d210f278cc22b0aea01c41114f17811a1b6636c8f158f461a4a37fc7990dfd3c4e2c182151e233a6c3bc4f0f8f421bea786cf010e813c2e1c983b71e130234783c72d0f421a42782c4050b1d3c0e2b4859083eb074c75c81f48f3b0d5c1bf46898d121e721d4c39107513c063d0872c9dff074c0f84efd80de02d277dc5690b1d3be61c8852f07c20ea277bc69f0db53bd627484fc81f30b44298803b03e503d63158662802703d400980f89ddf3bbc2794ef38c4e18842934ef189ea3bbe1c0867d8eca1d9c38e438f9d7a1b421c6c6630cca18642a385268463076c022854f05ca08c410640bd871e0cf41c640bb817a004405d467b801e19f433d4eed819203ca775c4f51dd319ac773ce870eb93b960c887610d7f1e7c35f4ee38a6207c2770c45509353b7e24883c69dbb0b141a84edb857a0c4276cc36b06de083a76bc39903b6014c0144ed5849609da356c7a30d591e1e3d0878697172e2c26f4ecd8aa2014c1d847298eb61ca2370c7a30db11a1e34386e081a306c4068468f8daa13d434787688d9b3b343664ed38b8a0a82768c75d09e93b3e1b681c29d9b1ea43ae415182ae05140144141828205440144ecb84960a82764c36307153b1e393869f8f321a7a762c36507153aee0d68eba8d5f1e2c35747838f321e0a761c7a30e493b0600480010a6616cc1d487830f321c9a75fc6c50ebd1bd63d286f48e9f1d9c3a74ebd8d121d323c9c1ad0f253aee1b181c49d731ca43ad86de9d6f1c943d1877a8f270dc40e245fb8f2617ea3d3c24b053916662b5858e8b2f165c28585988f271e9c3d487908d171a2c3c94eb586c20e12759c31906960a92758c1df03c20d42757c24b04f93ab638b86c58f4a1b12755c1f706ce09da754c7170e0f1e943834ea7873a0e7c26f4ea5857a092c1b383509d470c8c18f89d69d430da40a58e7a9d3f054c0d54e9d8dae3a6e3d086e29d331b2c1c14e978e2a0df274ac7b306fa1c7e347871e8ed719e43b585089d2719ac3d786f98f2a1be2748c12500513a3e22a84749d1b1c54745c7a90d993a263d886d38ece1b4a743c7a90f4d3a161af83849d070d9c13c4e8187021b2e3d387a90e291a3634686ca9cff336466885e919b539f61b881c3835a05340e14e7b835a070a73cc4e306ae06e273bc0b1035539d62d2834f09bd) (ReplayFast.packedGroup 6 0x430601685550bd61dfe3bf808c8913123424484de8dbb1b740f950bf85163e6285ec18b012142ee29d8eff04ae3d0a85cc05320b942de12d82b0a16b14e4843505d84524172848c543212110d621884349edb15847b650b3889e42c63a28694a15f08cc2a282e3041942a616990a8a15b15042c750ab8a760ea2854c53903e5429e1688a689f5f14ec7d750a58abe00b478550a3857a0c4a374c6af0dd142862a1909f880a165284ec08d21373c7410a50999fae023a84bc56d07fe16527ebcfd70d2542562b78594a12701ec82e509187f60ec2847c57b04450b861e4859484e30b84138508d80e202e2845c5f707aa160a77ec1971df942262118a72a10f00dc12d8efea10b00f4841c2d103e50d162058045046a0d12840c54f041941fe15e8377062541f62a284030ada165283dc1531d1d41e60b6812ca0ef01bc0ca80b8a0eb08d4022807120b941ce370877b0b053d1622a8f44a0e300fc29d83ab05a241be395868703e541b601f853b1fad41ae12d905ea0d301ac2b38f6ca0cf405c36b506587ca417a138c271040d418e22c812ca00f15a480346dd8dba1abc09d5061808a09ea82fc53b1dfe3ae41d5505d8ade151482dc223041a0a5c105505982c219da770c4eb1dc1415e7eb872ea0ab01cc20180b6a0a7011c20480b6a0a30c6c18a504f9fd23d8a826c03f0a62160c3bd86e11dfe412e12b8f66a09300fc1d54dcb8ab6372a823c4ed0ce941162b3806b050a1bb21d3c03d074d410e2bd810b04451e7e14c879e9b9f373c7894fcd80d23f322d0c32d0709114625a845084df09bc2d0902ca0830dcc1c3503f8072108c3a04f1189e61c143af4741889e1d0c3a08ec31e023c4281ec06506160a1c7d1503b9d860ea281cc2530a4d40de150834b04a200a4096903589a61364220503389ae137421e4f739ee60c2a818c2870ba140be1d9843ea05b031c12a502b9e26108c7ff5029a0323d8a813c4b5094e27e2763c533018200e412f80e31d8e0ea2812c5690a7e17fc2c84ef988423be2811cef91fff3ffc227502186ea0e2280fc4e91ea5407625a84a71241372e7cd85f71b95406e74d8216a0331de480bcf011e5540560a3812c9e2700e478947958ee21b9c2838794935b26b40b28a74a02724740b28980a02308bc05c467f8cfe04023d1c2830f45403e2b58594a01b0d8c73d500b807a3daa804c5db0b2d401e301858ea00b08bc03880b6a007077401450018a0a0ea233fc6a50cfd3ffe3a2872694f317dc53c4ffd8a160ec27fdc0730eed3fe60238fca9fef2f7426f4ff585ea003a759c3771d653fce76183a69f5f108c1d44f119f5e0ea275bc06f02f1373e75b8f629b973c447b14dc79b96373c1f08dc69fe33d8c297803d1fd31dec7ebcec307553f2e2a183b09f8b13a42664f9d894e12d44f64f9b80c63f2a7ccc55b04293d8e29785829e7315cc1e34f0d8ab217dc1db8f0d08a1374e2fb85ef1ba53c4e2118ef89b970f541e58dca9e0b00d4771c423074d373603287348ddb1bb47954dc98a920ec23d4c4d309b210f23d2c0e500511e8e0808f6304291cd6795856705061bb639a86ed04291e8630185968f3f15d411147998f3237341e58dc88f330f7c1e98dc68f2b1e242e8478b8af60f1a3bbc56d078d06060c08f9c8eeb15e479c477387fa3fa23b8c55b1e251dbe2958fc48ecf15c47eb476580b23f2a3adc5e91f311d6602e8f7a8ac701ac2b1475783a63b8a3a9c5431e0907be0e981ee83db074c0f641f383a607ca1d2c39107490e9e1c883a6875b0e441d6421383aa084a1dcc393077108560ea821487770e4c1dd472187ca3e6a36ac7210da91c363b3870c8e271d9c3b246c18ece1b02342c7130d091aa638986a88d331c4c34c46838eb61a0a399c75b0e6514f63ca853c8e7f1e5439f473b8f2a1cea39cc79f0e711c263cf87088e0b1e9438246f18f4a1bc239ec7a50e791c3e3d4870e8e071e2c38146ef8f161bba124c79904911d163cc87448d031e8c340469d8f461a7233bc7a10ced14f63bb853c8a131dd428447518ee614223a4c7710a111d1e3b7850889a31d64268470f8ea21342386c75709a11c163a984d088a71d2422947038e8e114a19dc70f06751bc6386833a85771c1415d46ef8e060aea124c6f104911a063778248801f1a04007467f8cfe003a33bc677001d1a0e341800e8d0b1a1400741c1835a0702185c06506153d5e25c8f569efb01ac7be4f1983ba3c620f8c53503e13cae0358f2a9d6b0dd475a4ed983b63b62096c1af025909560ef82548447077411141c7835a071a107c1db041d08360ed820c8413076c104420b83b6082a1e3c39b078d081e0ed820687630e641d844958aee1252766c3991d993fbe1a5834706213fb6014851904453fae22a849684ff141c2e8427b84f60d0413f4fe9808e0e6c2a683b09fcf176c3044fe5818204027cdc03d0ea90c5e200839b09220c5a752c5491f350a5e1bb8ea4852b077478c8295052e3f8a376c7130dd93f8e17b83509fc315c431d4f1383aa0a142f68f129fbf3c442c14fdd808e101c1a24fdb89b212827eccead06f53f361c98fcc9faf123c31d4fd583aa0a2c10a43ab87220eaa7c0c3910a5e3e0210bc1d5042d3f4e1b583509fa315641db4fcf805e06240474fcd88fa0ee27b6c1d51ed91d561c8852f07551d3624284d10e9a)) (q (ReplayFast.packedGroup 6 0x76c76b85250052300c1cd84270a6600e460287d90e6a238c1d480af0e562ce434c91b68e6b0f3c1e88c0b046a2ce20ffc343069e09f40d78349036246cc62281ff0536470c0ed8ed70a4a00a41cd91c516b62d445b08b6300c61cd41e783d116d208d459551c584be47348d651c386920d0c1a7827d236607fc14d8c45035e06c48e2825f238646b40148399239b21fc21391cb97de0a0c5c051c596b62d445ac828304ba46b28e1cc4504be0d0c1a7827d188a07fc8d9884d0a26137426b843d10fe470c8de4679873610f2292c1af036247120ffcc4506860d3c13e91b3086e06bc0d881ff04be21fc8de842507323b5c5f98c31005234d42b3806b0a2607c41d886d7079219e20ffc1af03622d942fa91cb16b2097443f91bd073200a429285130a361484426888b0762176c0ff80af021d472e21b8b6316ca06bc0d881db1dae00a45b091bd0796216c47f88e30bb6163408780af08214726057858d0821471e78e808ca38b082c0ed8511005121fe0d781b110fe220401451bda37a10942108b60a37b2d942138c20988b0d0c1a7827d236606bc0d88b6b17f2311401481db0a262f8c12d884d237a309c8e18c370ace2dac0ed8be304b6213401b851307620f243e18f0b015e2d1a8e1c3b107fa0fec11e51bd86860d3c13e81db17c62dac12d91bb10fd31161a1834f04fa46cc5b58399184e31148de8be2988b2fe41cd8c370ace0e6461380390a22082c6228c57046a2d1c1e88f0a988b2fe41cd8c3700d6159c1cc8c27079e14bc6228733076d31162b3877d211631128dfcec31ed546ce0d781b103ba00a41cc839b0a2246cc5b58c27186e00e48df8be30416089c1148b4718ae0fa48e0c5591e1546fe1cc8c27237b096c44091bb884631128dac399184e14ec12d8039073630dc427822f168e0f448da51b98f8e0e6c61b8399184e0f3c3ab887d109e1b7c0578697168e46de02f808ca36746c41cc825d110246cc5b0842116c946ce1cc91b2a36b017c87751b18a220e6c1cc91b104be22048d9c427084a30828d8cb6116c62d64299820b044e08a45958b6900660fa42f98559209d46be5b68b6b0a560d0c1a7827d16ba06bc1a481b116b60a7414291ad04ba2d640ed8ed700522d841cd8b6300d60f3c3b851ad835e06c4437886d005146ae12e8b58a35306c40d78ed716c201140278b2b16a60fa47f840f586d603d286ec57b00fe4372104c2e50411469e06f81baa34b0864197823e83ff163411e81db005207fc29345a38b46137a8d1c1df03ba0a6a8d0c4e32219467e3c9804922e146762718704a337094415051998b7616d429346298c4618a429344d589b2135424d5197839a09ae36684f284cf09ac19c8266a32b3a1c745866b039a171407d8444a32713ac7ed8444a323115427583bd09763d6424c918f8c5a057c7ae51518a32146c8a8518d84320a7a8c5c109078a10fa8c4c0d301f6045a8c3c219066d461604b8118a3070dc4331518188da3bd28bfc71706f945de1aa82a722ed45f6055811aa2f7153c10742a3865e086c11c429f85460d1c14f516186d245828bcc10b0bb60a828bbc24504d145d60a68472a2e73fbc14e517186e239ea8b7c6cb0cd145b622e812ca2d70d943388c70a2d30d94332516786c6070a8b2c1730625458e1b98350a2c3052c0e345178ce21992247c517091d445e1549116a2bf19c4280515d9eae2c82769c0fb1da5456e2b885e0a2b319bc05e5157848a0aa4134515586e219928a9c5db021611028a8cf3f0051453e336850081a3107c068514d843e3d3a2dec6830ea116de2de85b70a4d452e050811a8b430dcc2d0514982160a6a8a3c32b070944ae1b680ed038e04f40a4809501563ccc895513186de44c289fc0eb227d45160fb82eaa28715bc2c751418b9619aa89fc0e70051034608280d0a27b07dc11c513b857a0bba89cc62d02be0c5289bc15308e944d62ed829ca2670b0c83151318cda4452897c66d0a0544b63198668a25703b40e3827d04ee05242a5820ca25307dc89291278cb609e2892c1f705d9448e22a8498a24303b43c9511f8786149a88ec4c11de9446e2638ef4a23301dc01451178b9617ea88ac5bf0cc917ee2fd866aa22719cc2805111894e13da887c6691d120732886c1350371442e179834b04f144260ac8e7aa20f1a243d651058e1a1ec2880c4e72201440e19a80bca20312e427f474f8e9e1ec287fc47100a23722742c373064a3a12691c15f0c5a0c4a646c219053531c61b9832d071131be6918c7100d601a46374c719a4632340338c709a47016c02e805f1a453c1e02e83db0ace023c78383b8a1fb14ec8434f4b83263d2a87dc545008a082a87ccffb080605cc05c4ffb88063fea87bc059011143d60c3908521e71b640484e9180ea3a42878c56704293f4e15e8fd2a1df3c5c84350ed80623c5c86950eb8ab6017410b50e98ab614c42fb8582a07740ec3495099806642623cfc0770f3d437e01790dea1cf012c10550e585a207b2871c53905ae0224870c6d903e542be02790aea09314ec82450df87ce0eaa86ec55100a6416a86dc29704454366027854f05d2083286bc52f1fad43564c283bd131d434e2989086a1a314bc7eb808ca19f1bfc15850cd8ab20f7401890cb8a621dfa864c5310aaa17b48399086a18f00b4862c0590119430e24983f90f15) (ReplayFast.packedGroup 6 0x3b5c02781fd04661c048de856906862a5c3328603215a0f243928b9517322e5c02e8533064240ec0444725835a284c26d8135137e1324239470189b611da28ec25f06860d3c13e8a8b1a6a17d455a860317d50b861d48f1501190abe0f882af05c215047818bea85c30d0c33342af83e20d0c1a7827d035e06c476b854504be1472104c25f03e207fc1a1834f04fa06bc0d8820905c20abc76b85450a3b295c7818427185d0abe2b4822305020c6c12f8343069a22345f586951f4e1bfc17682af063e294a170c20903e2097c04181ff06860d3c13e822905c2223434a84370e8a34d45ee85f5084a0f5c2274209841208a41168bd8841307c42b4825f03fe005c00c8343069e09f41a4879f04461c042a282090a3a1c92380c79f01060b861a1834f04fa045469a842512a508263cf8569003206bc0d88ed70a8a3c841048b7f1822109c1708ec684130d3426d8305041114ae3c2872907510826104861a83e30d3c295828103fe0d0c13e870100562f8c2f481f11656011c0228b61181a2d6429982b11dfe110e37086fc83e317a412f82b10dfa110c370875b03e22fe65fc8053008e2cd25fccb3d008a2f6a5f1cb6d1692097c0238c2916d7109c59cca570146254a380c34f069214ac14e828103fe00ac3808c0d167214d477f86db0dfe0ac42f485f5188d1c061a783490a560a740ff834304fa013c0d881af1dae0a040158b6b17f217a46138be304be0ac437e870108861a5c3ad8089173205f40c38c37975e0c0c6084c278bd206c40d78ed7011a1a4c34a8ec30dfe309a5fccb6d1852097c213821914ad2dae0d881af1dae00145b58bf901221a4c34a8ec30d3a1bfc61b8b6d1f6e30a261bc5e9184f0ac412f8b610a6646f41d44bf980b6017c0d881af1dae05ec5fc8c2702f230dc1818b9b030e304a61bc05b184e0c0c61b8493030e062c5cf4c278bd2166c5aa8c27175d30de2f4859b16be3044613c25f084e3b025fcc05b17462ee40c3830318312dae0028be316d630a41f18c4697c72d841f18b6496d717a412f82b10dfa1a748de80e2967300ac6068b5917ca17a415886fd0e02110c34e86970eb62f6c0288b930b66022400280e31517109469a45b3830e05f45ec8303175114ae29585b31779223601584dd09ae136c446808d0122017c02d818b1fee2ea47b08bde911b303401584dd09ae136c1e4888d0112017c02d8ff717521e2c0b98d35084a26fa446c1870316060c5c98bdf175201447b08bdb07a22f72307cfc7011916ce5458b330c1e14ac5e7859b181a17a429a81f10db61e0c2d984250dfe1b7c1588285177e46f40e98c0d03fe00ac00b801906860d3c13e84dd035a135c0288b9d087615ec1118b391432035c44683c907f64324621488d911a06b450c8697155e1e2c5b589c5026202143414b6b82f605cc044805b17652ce62bd8b9d09ae137426d8e7506860d241a68609045a150c2c68777182a0bac29382d1030e18dc8b289b88c1f2a2c1a1834f04fa07fc2958bcf0bd2303426b84dd09b639d40158b59165614d477f86d71d362ce43078b5b10eb01747b6460f8b3617a45ac853500563bfc36d87830b661b843bd86d70d622dac5b4856f045a46f45af8b5903a6005c00c8343069a01442a18b5305d6149c168860f10ea2a142e7876a96d715542c183c907d20f741f88b6116c62d9c02890c30f162d4c5aa847900b605f47cb4b3986860d3c13e882f14ba2ce45ad4a8b96ae07fc0238343069e09f42958bcf0bd2166c6068a8b0a6a07c436d8783237a16ca5a3c28705612a2e02381b117b6109c5458a57050e028c0878b788f1f109c1d6452b8a562f3a39ac56f044514ae0d881af1dae07fc022802b06860d3c13e859b0bd21e3c2958b2b0e6a2d6c11185530ade46a45b4452b8bd2097c29584270a661d6c5458ab50f0a0a1439483a916722cdc1f18bf29673088c2b786088a57097c59e882f17de088c2bd856f183e309402f83dd0a564304610482f850a29423c7c5e9009e01140d881af1dae00ac3c7825f105e2cf45cc8b3917de0a142b0805d05623c3c10a4b39836206bc76b82250452304461281870aaa226c3b78fc70121226e1f78c20905f109c299875b0f0a1ca41d6478f8bd2166c0228b2b0e6a2d6c1148b690aaa46a239ac2850ac201743c7821483ff0d0c1a7827d035e0d240d881ff1672076c0f18ed70a4a1cd4014839b17c620bc12f91b116da2d845b18b5b235e0a742f4828516d222cc11a858d16560f4444d482f87360d3c0d6834916d631746138c37168e0a745fc8285113e037c4174b478abe00e41138229168e315c1e8805f011a17b47e38f6297c72f341a1834f04fa06c40d78b3910fe076c014873503c607fc1a491b1053a400c6224b3983fe0d0c1a7827d035e0d240d88b39181a21fc5f1829d03ba00a41cc91bd07322dac8dd8c2697c7303443f81af036246b4622900318ba2f8c142803717f2077401491b9236a315a801d1ad10fe13740d784d703621094623843b050a0e6c8018bf2988b46b40d781b116d62db41428b5b03ba00a41cc91bc981b30348d58b6a981b096c12f8be297172e2c143828317f52e2e26e84d709b62dec1428b8a96730d0c1a7827d181a2ce45ae41ff86860d3c13e81ff181a2d7439a8b3997ae098443f8425180d1cd65ae8c0d06860d3c13e81af0362))) (q (q (ReplayFast.packedGroup 6 0x2fcc0ee90c300522ecc02881ff173922c606f894a915b013c5cc802d18520d3c0d6834905422e040608059050e22c45328a27115a07f45638133026a19ec349808887573f242978fe8860f2f045998307026229e45b38b650bee0eaa53ccbc116662ee453c8f290bee2f1a53cc1b1035e2ee476b81310a96076c599802d17822e3c183839b00522ea42cf85c303f229e462286931d86315c2fb8c21189a3dac32d8c4898af0ee44a44a798afa310420b8a78975306c40d78bb91dae2f045998b8f060e15f462b85f71752308c20b842316392ea65e0830716662ee462b85f7036206bc0ed839b0052013c76b81e3171e04c40d68c5d17323c3c3498ec317523e047cb811b12913e5e2a581f90b86145426484bd078d3e064da89f5134a07e406f89c4975305ec0be8ba89e1f00b404881ff02f63b065f18bae98af06c40d78ed71882311c61085ed18b92ee65e08b33060e315c7c08bbd17723c3a5c7cbc116660c1c09885e3171e00b47608f2923823e062be84dd09ae136c7fb90ed2192017402c805b18722fc45c18bb11ee31e7c18182409e9b307c6138bda9e5300b42be81af03623b5c2088f292382307a794c02d1e5230c42ac805f0c1d3ca60ed81af035a06c478984231b9e1cac4718a73147a156434c802903fa02440278af1026a2e6a760cb3302622f041838b8f035e136c0d8839b1d823c3c5ef81db1dae00a402784729e1f43b4864805918a210dc5c34ec182622f041838b33171e2ee47608bbc9d8f035433b4ec18afa04c45e08b33060e2e3c760860d0bc62ee41cd81af0362076c76b8029009e31746148b990aaa3b1c2c1852d1e07196c6154ec7805a1dec3be8ec30d2e02440ff817b17532f8c5d44c5d873600b4763877b0efa3b0c34b8c5d1e2602440ff817b17c62eca763cfc92056311a760c5e317720e6c01681af0362167c3008573188a1a4c34b8ec30efa2fac0ed854b1dae149c6178f131ec63dac2ab8c490c32312a62ec1af0362076c76b8029009e2e747898b98975306bc0d88ba917663b5c7898bae988b00b404890c7011a05ec02d8be318892ee686990ed21921b7c02c805b0d2e02440bd8be31772311621b8b74971f178c5b383ab988a31745ac853100623b0434986971d861df41d5858316c215542ab83f916da2e3c2488f3887572d64018853107553b06048808d02f6016c7604c5d988a0e6c0d781b103b6152c76b802916c200ac0278b5318ba02440ff817b1d832f8c5aa4c5d8d261a5c761877d1ed63f247b18b6f16da155c2ad859f16e22d6c30c8f20988b06bc0d88b63188a156402f8ed716c200cc307c60f1ec5315e01691c0988b2d645b18c2780be433260dc52f209d304e26e84d708751dd6035877088a3030481e43b9886e0452183c13107720c1c32484508c8700b4048808d0316061402e8bd917520c0c5ea4307978204c40d781b10c9e192432187751dae2e3c1838b6f18362f9c876805d060a2ff25c7cb7117d243b4864805f00b2317c61e843717190c1e0d881af1dae11bc32d8c1d16e62fac18390f321a50c1e0c28189060e2e3a3bacc2b0cb630ba1dcc1310c920ee4228cb4b0cb62d3a1dccbc10c8619242518033184e3e043918ec31e021dec7e484511ec617dc2bf8c130eea017c1dc84af011d1dd63ba8c3a8aff017404644519782309c7c08ec30ef63f2439387450c860e8425184db0ab2156c2bf847108a21dd626b84db187a2fc430c877488a3304c2288090984f00cc86b43b980be0ee2609cb65188e431c21b8b84981b167c790441387320e6c2094be3835e124c0bc4b7f835e06c42918f4c96d7017c545c18b011d294e0d781b11ee12236046878f9fe61a4a3c2c53f0ea717fc2c747258e660eea380c543080a4252098c13117811a7e2118952826304c45e641ff80b605f404441f18182038a098c343069e09f40ff81f102622ccc34f80471786097c5b5469f80560d0c1a68b2b008e01140218b61181a2d6434f8b690ad21c048de872508163d940538237137e2d7c1758321152d1c9626d84728d3f1d5c36f87291df22d92157cfff075104c60988b5684130c0c60941318262097c04181f103fe00ac1a1834f04fa08241578425237a310c61880531a6a074c86986d70dbe1a5c21b8115170a01643c290f6855f097c0418343069e09f4157451d87de10dc61a42098262097c04181ff06860d3c13e8209055f046c4a9420980be10948de8c4300a617cc8668d348263097c0f881ff00560d0c1a7827d035a0d3410481e303a614d484386d70dbe1a5c28e82af0726017c877808907a20f5c6108c4900a20bcc5ce82d7141a2a5c06b81310ced0abe28e8535210e1b7c34b86db0d3e1b5c0e9856904be020c0158343069e09f43a982af01121e1408a84370e4a180c61f4785805606b44a989290f8a10948de80d700a219dc0988b9c855f001402c82ae8ea714d484386df0d2e1b6c34f825f21de431c00282af81c6109415747258a6a421c36f872900561c943a9878f183d1c9626d8c3307ce3ca460f451d8a6a421c36d869f04be00ac28e80e3000a43bc1e4854104be020c1a1834f04fa254c08a8437200e31341eb8c3e8a3b00ac8de8051084a14d484386df0d2e11a45ce8c410312024487b83db055f2e1421b8c30841307c412f81ff00560d0c1a7827d035e06c410482af0a3a) (ReplayFast.packedGroup 6 0xac2bd81310b6630a46088a610bde024434986e10c8608a445690431291190e5ed90a91e0516ce5e0834f0686108c2d98c510bde29fc114827717be096c55a45b3884600ac5e085b30bde306485e86931d863ebc1d38be5009e2e8a2d9c1310a7e2f041a783430b2208a413b8ab504b6196c5ec864d17cd0ee613f83ff02622cec5a18b4f0c9a196c5a5427f87422f0409883b916562d045a48b3d0bde108c13f8b1c8773135c26e844103aa0ee41148c1687732f041d083b91ec22d5c2d986431f4a2986608818b1845190e5ec818b17bd16ce04886930dc22f0c87e8bbc8773135c26e844101f60d241a683130c5a443a1d0c1310a7e06c40d7839b03aa07740148bc1069e0d0c0d6834d1dae0fec02882770f160e841dc8a61165e0bac5cf8495034e31245cb825b1a6a2f7c3218be517261a542f785b30e8a267406f844e973f0d0c1a682eb0f16135c26d849b02e631245cb825b17be2f643238be8972f06b45088a95137a04d45cf818b172d31261a1834d05d62d645a98b5f030e0b444eb4c17a11e2fe60858940965f135c26d822d0606403c24d4a618af61bec116909e87732f0409881d506860d3c0d881af1dae09dc1d083fb0f1611e41cd81dd0052014401583b916ca2d4c1f68b671ec22d5402d811f02fa07fc37ec6910d6205a21dcc4d709ba0fec220878b036206bc1cd81dd0052014476b802b06860d341dc8d35173a096c5308c4103121bf418182eb182a0b440b989b88dfb2ecc0ff86930dc2439437e8f9094c315ec7b08bb300b605f40ff90e30d2631243708f6521ca1bf61168c1487730fec3c581b1035e0e6c0ee802900a23b5c1a1834d07da0ee4847822d05d61bec5ef8b9f182e096c0c382d1137205cc0d346fb86920d3476f8f6106250ee608583fb036206bc76b853f0af60ee412d8beb0b2718142c743b9843224ea1d0c1b1035e0e6c0ee802900a23b5c1d08b2b16822d245fc85ef04b63e445978343069a08b459d82eb05a22a7413fc605169d07565e081af03620ee40ea8b2b16822cdc530859316920a142b085ef1e0a3b5c59a803704b60ac437e86fb0dc21e1c13f8efe9e0b2d041a4834d167a0f7c5a18ba99dbe3d8418c459394c20f241dc856d0736164a530c3b90ada0e6c0d784db036229845d481db1dae00a4027859307fe11ca5d4c131077229842ff859f0a7e0d3c1a18b8f84ee170a530c1d5166e2d0459583b917820d3c0d78343069206c414e8b49050a17bc5308ed707f609dc59a825b151129865a08b2b167a108c5308ad30b1a2b7a0eacbc1077204c429f839b069e06bc1a181b103aa2d6c02e8b8f17523ca404686911d363db47828b6c97532e3c0ea8b5b00ba2f040d781b11dae2ea45dc8b6d1fe7023478e8f6c971f07545ad8b6517820ee40d781b107c60fb45b08b671dae2ea42358f6117722db45a98b5502fa21ea0eac1d507360ee42b68b8e97530ee45d48130971f0f2426e834f09ae0d240d88593053a2e3c2204fc398422f6c2f790b69f6f2fcc1f18bee90f701747e18f6c8b2704c429f834f035e0d0c0d8859f0bfe170c2c9827703f2076c01441d597820ee4098853f07360d3c0d783430362075443d8f058b3e17fc2e1827703b600a40fc902490f700b41cd81af036221ec0ed8029009e3edc02e808d0d261a447618e9b1eda311c6148f0517453ede43d81b1035e0e6c0ed8029009e00b45f98bfb17de2e542f784232166300604881ff03122eac7b08bf490f700b443d8bf317de2f54557d0fd1d723eba43dc02d00ba023434986910dc23a6c7b68be521fa30a20eacbc1077215b41cd8131069e06bc1a181b11dae0fec13b8ba903aa017443d41d5836206bc76b853f03aa21ee5f98bfb17aa17bc12d8aaf0c0a30020eac02d011a1a543a286911d361a4c37081b1035e3b5c0d681d51eda2f9412d81ed10f621e4508802900a22e8c2c781330bc619ec06b844f188d2ea62ff8f8c87730c1c5e0834f035e0d0c0d88b69168a310c5fb8fb718b22ea46128ed704ee2f8411e825b077224ea5d4cfb718b20174016842307c6023434986911d863a6c1d485050eb22ea27dbc05d005a06bc0d885ef050a3db437386eb0dfe1a5c158808d04b60f8c5f08ed718493e9e089893c9f4b00b48354f97835e06b402782e3033a05727c0cb5b17f62fc42288b7a9e5300b40198b609e1f3c3c794894f055225f2794c2a705562562787c94b12ce0ab44ae4ef78abe3c2a667c6930dc243f46174c5d8a7e170c28a858e98af3bdc0714c459d3a3db25dcc031005a2d625d4c43717112d1e0608fa494f308a42c847c587921f141e88efb18691f161e48efb18490c1e0988a790b3e0c1c1e48bc1069e06bc1a1834d09b606c444d83990a923b5c13b87c516562cd45a0825b07aa0fac59f8b430ae610dc79c811509221f0c2938b2d8c42186a3e2c343069e06c40d7830711363b5c13b8a7907922f041f883ef07ba31045b28ccf1a6a30c40e9825b21a610dc79c86d70dbe04545c284930d2e1f1406080591766416487b4a79860e06bc0d88a791dae226e59683e911352cb65a083e1167929e61838bc1036229e45958b49166a17b412d90d30db61bfc5a382b1165a0a045c7c11b021d29e60d781b107e20fa41f783dd184231045b28ccf188e34d461883990bda096c86986db0dbe1bfc34b82b1050a)) (q (ReplayFast.packedGroup 6 0x96c59a90d30dbe1ca459b8f1323952cde2a4804716621f0c1d080af07612cd65c4828317ed22b65ea828316f1164e3918349069e0a6c1a1864304ee06b42c9886d105a037c44e4593978e2f043918349069e0a6c2d983430c8609dc0718131035e06c459888ad0b2600a459a8a5104b62f6c1f08be094a3252c0518a50966b137426b8a78966306bc0d88399008e00a2456c72306920d3c14d85b30686190c13b80e3035e06b40d88593115a00a253ccfb1088122b65958b2f0146297a391c34f0b660d0c3218277178e038c5e0813109ba06bc26b81b116c62d6c5a8839b088222b4014804716c21c8c7d88dcb16d122b61a4834f05362f045ad8b510506045c3e4472396c23ec41f08b688b6716cc1d98343069e190c13b8bc701c62f0409887231826216c4568a7907aa0f2c6124a79835a29e45958b2f014642245e14b2f92fe24c406f8950965702a405289271286037c49d4a79835e06c453c8028915b06bc0d88047005222b453cca79177a096c1d08ab5815e1f0a53cc87914e7096c5de48ad86860d341ea83d317c2313c234846b04b6316c5d082f305ae21ca42dc13106860d3c32182771f611c8e3918b5a8f8b40648744723835e06c43918b610a92011c1d880290792148482285c316da18045b947238ace0f2c8228b6d1f622da42fb90288b670d0c1a7864304ee2f1c5e081310732144428f85c30bc616cc5b08b5b0796159c8228b6d1f6240a45b445b38e46147c1a1834f0c8609dc09885110b862f1c0718349226a16ca3c7c25b17b516ce28f85110b860e641d984dd09ae06c4087843b0c0230bc21183cb0b651c8e26e83b31e4d190e5e381b1035e076c07180450052164c5ab81b1035e076c02280291dae2f0c21183cb0fb216ce47180af10b5164e1cd8bc4874306bc0d8884d109e00a2183c601189907561d98c1281c716cc5a081d51862017c3918bc116ca0c1c1d084dd09ae10ec21e86431f162fcc07185931a69190e0ea8bc1060e0e8409883c90e8916ce0988bc1060e07541d0853f09ba0d3c0d7834309ae06c432185b30e4610ec21e85ff1f6209dc76b87c501c61e3c2118c1f1f162fba3c7cb631f162d6a391c1af03622ee476b8f288b67190c5e0830703aa0e8409884dd069e06bc1a184d703622cac2118b3d1dae09dc2d9464382622f0418381d5074213740d784d70362190c5958b3f0f1e2cd476b8b3d00720f2c609843d169e196c5a5853707521c8c7808f2b166e038e114879e800b0f2c01c844f207e1d0c002869d01c521fe19982388f1f075426e84d708760d0c1a781e304ee2f04098830703aa3ec41d047458a7e1e3a321c13117820c1c0ea83a10a7e190c1e483d70e8a30e43c7c5ff1df51d1626e84d71ea1190e5e0830703aa0e843218b6300be06bc0d8874516b23b5c7948b61011a1a4c7618f9307511d1602f813117820d3c1a181e3006209dc04686950e8a22b47d88b6c8c872f0418381d5074204c41a78343005a1e3c0f1827f04ee190c60f8fb1214a30a2321c6430f1e0d0c1a781e304ee21fc1d78aa88f1f2f0418381d5074204c426e834f0686135c26d8a7304ee3fdc852878e94e7190c0168bc1060e07541d081af03623b5c53c8c1f14e608a45f8805d111929ce0d881af1dae076c0d68a5714e6280c42d840f0052013c1008b9b14d604d426489ae94f300b402f8f0914f12abe6148aaf170129e602f81b1035e3b5c0168bc1060e07541d0808d0d263b0c55a822914f12ad60ea8943022a137426b8f2b076e141421d83a9155f1e7c5f74a799e560edc8008bee94c315bc2c848ad8bde113a321cbc102620c1c0ea864307411e3e7d88be48c87095c26e84d70b673ec421d43a1835e06c45b48b45188630d401683d700be16cc1d0825b17c23b5c4468c2487432da45a28c43186a16cc02f83d7005a06bc0d681b10c862f840ed8ed70822309451e8aa911c600a4027820117422bc409a83a08c87017c1eb802d0b2516ce02f83d7005a06bc0d88423184a3b5c5f085939f2643ba1d0c78f0115075618381d5179509fe1f18aae83ab0754098834f068614fc13f859f0bfe40941148b8e84ff04c429f81b1035e0e6c0ea81dd005200ac2bd8bc1069e135c1a484db074209fc1168303211e425c18282a109361ddc82185930b6616443028c4c8b670f242d98c29184630b45d785ef08fe43543028c2e8b67135c26d849b0c862d9c62984230b65190e1e4864316e2317c5dd84230bde016c0c2844f2162022a321c3c90b66108c5b68b550bde11fc86a860516e516ce31989868b27135c26d849b16562d0459e8b3116862d34211847f130d09fe098853f03aa15ec13f83c90b260e8413f8b4f185e0f8c62643b98772308c1f18c4087730f9c1f68c2084ff0e840d881af073607540ee8029178204c413f83ff077216cc3028b73183a31540c580910d26333c7618c4d185e2fac211804f074e2e922d9cbc1077209fc1ff83a103aa16cc5b98c1d0c8602440c58bc88c87313432185ef18c1190e34986e1185e108c87e8a7f04522faa2d9c3b904fe0ffc1d081b1035e0e6c0ea81dd005200ac09885b316be2d845b390bd0d263b0c7b5865b16dd16ce1dc827f07fe0e84098853f03aa15ec5e085b31842305462090bd0d261b8487e8a791a6916ce5e083b904fe0ffc1d081b1035e0e6c0ea81dd0052) (ReplayFast.packedGroup 6 0x1a4434a8f970dfe2e54158811f1d8d2d5e05480570dd61a5c5ab808c96cb2d945f9802d238e3e6228ec51d18860f74618456396d22d545ad8b7107ba158a5a8cb5116af00b45ab4b518152190c3718077179a180461f8b8916a23e2c5fb4b898ab20f747854b7d8ace1d625b0c59f0c02178259ccb3907ba2d461eb8c42967330d41f78c3086172de41858be48e471c8c6028c0b181e155478546e3a066190e0548083179a0d3c1a4807f00f20a6c3718f23047a04545be8593127a190c49d82a912911f065fb8bfb1f922fba371c083015201fc5b0823f00f201f402b8b7d0dc61f045c483ef17091f060418b3907de226c1f88bb316ca2fcc620802d050611ac3e08b9d0d2207fa59ccb69176e2fdc59a8c43005a0fb43e08c4f0d223e5c0ff8ba08dc701e403f80570dc62da45c48bf7166a2ce2371c07900fa01fc02b8b8f16f62dd45a8802d0dc602325c7c07f171e1a4474d8f9b177d2e3e8638b5696fb02a403c807f00fa2fb45be8c0b16ba2eb460383ef218e1b8e371869096c302a40418b611816301c1f78b9696c302a403c807f01062d8459a8b8f172f01e41e0811512812e3e1f78b7397e60a0c5c24b61869202a403c834f00fe0a6c0418fa696b33e045f64b4f878202025a3c04b168d16ce29f85b2969b11bc3248be6969705cc0d24b49832602ca5a3c54b04e6082a5a2c11101512d0e0088041015104c60d781b102612d060369032967f3c547e746dd8a720b5c36e4b399672431a59ec233212d2cee141818321ee2ce678e821296633a7477f4b2b869e0d0c0d681b101e2004c0258278955f06b40d880f694a306bc0d881dd00fe00a242dc04901ed215e29d803f0fe73c5c77f47c19d36084a28ec3d70a39183e44d860f18411e8e1ab84e31ddd1e3e6038c471eda2fca3b7ce8d06fd1c8e60583dd18091a7e03f908e8d0f1bdc38d44ad895a05945da467987aa3c32321c60117a5164e26e84d70881110e7e3876e87430a147e08f6c860f061423e8f0683ab00fc29d868721f904c628885130051038e03187a28153038c098859303aa02a41838c43045e4092183c0e30b26077459880a9184206bc0d8857d08860c1c0228029073630c41e7839b035e1f0442b80ad081a1fcc25d817910c205945d9430781522f042c981d50886038c0ee8b310262167c1a7834309b609dc3c783a100860c1c2e1854708ed110e071859303ba2cc40548c210a5e2d9409881d50b3e2f041a781af068606c4115822704ee1e3c69a90870dc21dec22180290736144461885c3079e15642f18f62888734d460a8343069a010c0518b9d05d60b444a640a981c6164c0ee8b3117820d3c0d78343035a0d340d88b57088608bc115822704ee19e41cd80290086028c05480a705d62cbc34f83e10c862e644948915026a253234fcc2517c2096c34f46798cf230945f08c35084600e412d853b1dfe0f2c343ceb9075119e626e84d709b617dc42d86791e26373c39585590d0e434c7fb4679983e2f6c2ac90d30a6241ca221c0e30b26077459884430cf21c8c42dc3d507c2307a391c6790886164c0ea857504460a045ab85c501c6077459882110e46307c557855900ca2d1a391c1b1035e164c0ee8723005207543cf8b570846045c3ec47239782110c2fb859301c607745988b57069e0d0c022827720561c8a33ccbc10886164c07181dd166207542ba822316ae0d3c0d7834303620e6c014804504ee19e43918f130e561a1c8698bbc8e4701140d686431656295233cc5f707c2176c3218a5c888704c42c980e303ba2cc40ea90250f3e2f045ab834f035e0d0c0d88c25084640cc1cd8029008a09dc5f0825b16710f9633c802883ab038c2c981dd16622f0439181d50456089c1f2844316b22da45b68b61007e14c41f08fe91f91110e5e080e30b260774598872303aa08ac11383e506860d3c13b84dd09ae10ec11381dd166213740d781ad09ae06c41cd8029014602a45978441021e0a04221869f07c229421f2cb651842311c6218c151a6a43241f283cf188230c418b86451895075639180e30b2607745e081af0362075442d8b65188e310c2f68c130736423c0148281008a34d459bd0d314e7433c36d485b81c6164c0ee84dd035e135c0d8885b008a29ca42dcbc101c6164c39181d503ba2cc41a78343069209dc59b80431826423c14082a110b6110c085869e888730945ed8c291f86110c869485b96d22d841f0885a966f13740d784d7036229ce0148525873610ea0eac2570a4a07543c74525808a14920eac1dd1662190c0ea83e116d2294612d8be083ab07745988643035e06c40ea8b3b073600a4015804310b6096c2118be11ba6408a42dcb6916da2d4c2fb85551fe11c8e26e80e30b2604c426b853f045e15bc391843a8f1f2d9412d8d348c871e3c5b04005884600122d9c6050b21164e0718bc1069e0d0c1a4864304ee2cdc2c9829d0b651c8e20185948b6716cc5398b568b6729448d645938b2604c45e080e3178e190c1a1834f04ee16cc42d87229677137426b84db16c6096c7fb4b378b2616cc1a1834f0c8609dc5e380e3178204c459d885b166e2f0259dc723166f2efc1428bce8e47137426b84db086e2d8c7fb8c3504b6434c2fb86df0e523c4c60f8c3f16621804445459386860d3c3218277178e038c5e081310e46164c5c58fb1115a)))) (q (q (q (ReplayFast.packedGroup 6 0xb8c5e684dd09ae147414c843c80570eac17180110152012c0268bcd04120d3c0d6834917de2f545f8805f07a200ac2b4851d0536042c42b8257002500ae00880a9009a2fbc5f883d100563bdc5fd43ab80ba0b8c0158bcd04120eac2ab85690a3a0a0430c8643187a159484e46438ace1bb230ccbcd05c608241d585570ad2005c29f80190b3e149c00880a9009a00ac30c805d011a3e2c3498c1f237e30ea2abc02b00ba02343488e9b1e023db47958c3887570044054804d07560f441f18c308757307c1eb8c2085c70044054820907560b8c76f8f61069a0d24108831885c701742b6804b009201340158017002200645e6853f07720b8c2ab8b93011a215c34882571d363db47d88ba28aaf01341dc805d009600ac5e6808d0d261a447618e9b1eda155c86f8bdf18a2215c12b8fb08aaf012c5e685050a7608545f282810a3b167c2ff85e085c70ee402e8bcd17322f6c61182e31f9e21ec8718691185230ac74d859f0a4e186461685650eb210dc5c043ab979a08241d5851d0aad183e29d90f48aaf136c00880a9009a0124239451d802214fc28e86fa87570eac10480110152012c024804d00562fbc5ca8bd50a763f5c60043ab802202a402683ab1f6e082400880a900960124026802b179a14fc1f183b9173a34d47b0851d0a762ecc60a81ff0db2421228ec22d212d0eae00880a9009201345cc83ab05c706241718c2287570044054804d00922e6410483c900560ee43bb84791ec22ebc02d81ff023e1bf2104c083179a147410483c91d4a226c5e542e382f605f47604209979614745e681ad03620b8c104802b0062190a104c2e3041214741d585570e460e6c528804d1841155e28e820907560e6c2ab8a51009a01240258c03185217b4395455784120b8c1d58699035e06c42ab8ed71a6a311c6038bf30a62183a2abc55718051a6602b807f00f2301c34c8bf28e472fcc02e8c07086e1a665c291c70ec9183e02e87708aaf020c62385550bda2fcc02e860e8757082429782e31fae14bc7f4808d075610dc6238fc917810eae02c8b8485c7082428e82e307560134024804b0e462f042fb8699086e1cac2978fe91f923d8c5f28ba30aae43d462f830518311cae5ed8b990a6230a42aa85830ef61df4370869701f207fc61b46998bee0134025804907362f3434c8bdb17322e042988059011a1a4c34b86e10efa07cc2c182d70aae15546158c2d0eaa30a234cc5f700960e6c0418bcd035a1a6408c801304ae1cac34986970dc21df43ab8fc91ec6155c7b587c08e57023402c8b768d331cac76186990ef602347b1805900b6155c5ba830d17191f065f28be917ce1d562cf86190a8e3c82391c51d0756012400882e304121c8c046809100ba016c0bd8b9517562f8c0c48bf48e4714741d5804d002e0b8c10487230d2e1df43498ec307362f345f68bef0f8217dc2cf85731ed63d8c5fe85570a8e2ffc30c85268e471a4474d90ea875708241cd8a5105c614740d681b101ee095c1d587570dbe1a5c04686e380ba2efa1d5cbcd036206b407b827304ae0e6c5288bd717aa17dc02e83a1011a2f943488e9b0eca0eaa171c209073614740418bcd035a06c40158033006200bc52882e31d4a03dc1fc827317be2d345c943ab886e1b8a171cbdb1732152c5a38273041e0b8c11f42098a3a020c5e683ab041200ac0198031005e06b40d880f704e62f6c5c98ea508d61052321c0f704e634d2104c2090c861a4c046805f1789190e5e684dd035a135c26d81b10dc203dc12b82730eae47047fb4209979a167c104804b0022095c07586430dc21d5c5de46438c861cbc7e88bc48c8706c402f805d00b22fc45c18299021d08260258049009a190c349808d00be017402d8c1f17362f745f88bb10a5e43d41044643979a1b842b18b991e9a2f6c2f1853103e6170c16b85471855158e7618754875714742b181dd0c861c8c8e08c390aaa17b41d58bcd035e06c460f8399009a00a43f3805721952ce612b80f68e4707745e681af035a06c40158003006600c439185ed0fce40f4371807700520e643ca8f4c8fcf13740d684d709b606c43ca8ff68e4706b40d8879517c91b8e0d681b10f2a2de2321c51d179a06b40d8872300561f9a2b1c51d179a06b40d885630ab6190c60286e31e161f9e0188bd70f2b09cc07b46438c86158a371c02b1e15190e5e7855b00ba0a142f687951ed9158e28e8bcd035a06c45f68bf117f617b46138bd504e6012c07b451d8152190c37180770a3a2ce42b18b5b17e242945fd456381521b8c03b851d0c862ce42b187e71e5200b40178b5d16c62db45a987750a5a11bc5b747e78ab602a402b808d0d223a6c7cc87e7050a3c2c60247e78ab63c2c61c45638152015c6058b6917ee31640168ff28a3b02a437180770c8614742b18c3516d22fdc0168f8a8ac7190c371851d015201d402b85630dd61a5c399808d1e5200b40178b6316aa2d4c23585591f9a2d9a2b1c6430dc62d4428e87e7179a167c054807500ee007400f834316ae1564785802d0ac615c45b0838c96af190c37180a900ea01dc5f886b717611f9e054807500ee015c14081070fce30d45f88b571f311f9e054805707261f9c5b48bf7005a159c84e47e78152015c04181ad16ca2d5c7cc8bed16b62eac87685f7005a2f544a487e712722614046823f082a) (ReplayFast.packedGroup 6 0xe025d1c66b1da607325d0c4bd08aa3d5237bc6f70d91054e0a982ea82ab01ec1114143828605540144b9f9d5a0e025cec32317371dbc37d4b7f8b1a2dfa5ccc3691e912e5e74681cc972b0c8c4d94b9386960d041764b8f8582186a5c6c2ed05de013c1054b8b910a222429346c18d821c72486c90d121e149a5c4c36702b2071c13982f08b4b10742d24b87968e0bca5c2ceb120720d425c1c1c51cf601247a14525873a1492065c0cb04a92e060ac81c696ff0864058823e96f71c7c1bf4b79899245d25bbc36922112dd6128855696e7092c7414b718ba6175c2934b6f83ee09025b6c4eb0881176612582788bab17542ec85268e8b1d148954b6b8076438a5b4c3ef21812d9e1e5903e9677017459d4a8b80ba2a2a5b2c3db16d52d8e01f906496c315648454b5f8452424a5aec3e11b9d2d6e1f08dca8547017478f410d8a72043213fc03104fd026e04d82a296b3041c8c241ff805e07fa5abc35b22192d561b3912496a700ec8724b5180ba42fa5a6c0371f5d2d1601f905e968712c47ce4b4180c63dea381c3970e05114e1cb84528577076415d46ef83b21bba124c1d704911a060eb868096730d7444c4b35807e42aa557c07d17c529e60378f4a84e3012c13845d180fa430a2afc5e90abe0a1c2cd85d08773152c1dc4a518736294228bc3650a2d294e11a90fa935b10247fc478b80fe1e2a456ce8b1d0e19a40e5862d02be126a44dc4e1089613d244cc4e5234d22362728fd9234d1f9e272837f1d5a469a3e0c4e306b612d42798ebf23411e560e2919f01e51e3e73d81c5018a05423b2c157038d1d561b581530c560bba3a9c2191e9d1d1607691608e571d74279472389c613ca37ec32307051bee0b281ca8dc70aac1be469989ea3bac3ae85c51d163cf4347c0fb0399190e3378ec48c3313cc2fdcee70cd1155e1bb8c8c89bb172c15585fa895b0d2c19f81f704f10f9614e82a1018a44621e0c68f03990ee60258273041d0d362a38c0c869301747cc430b88063fe20f9c4b7096a12bc58f410d85ae07ca04ecfdf042900ae0158b33013a04340368b44821b2f34185810d069201cc819434987922d0c26e81af09ae06c40548ea509fa0d341cd8a51005211045e38bc306920d3c14d83e107be313c6048b8717ea17fc14188a7089a22ba1a6cbc317920f345e2410d813a2d0c18584dd035e135c0d8810d069a0f945e08b77069207748d1889905062efa1a6cb4309ba06bc26b81b1015e0f941a481dd234621445df8b7705062f02086c34f09ae0d2426d8073013201c40378097012a0a6c24c8a5f135a0d3204ecb43013a027e79a80a8813b043418584d709b601cc038809f013a01b4037849906920d3c14d893d122625140b2834d895a2eb2086c30b069e135c1a484db069a02a4039807100da01bc14d8499021a0f042ab8c0b180a2eb460483b908fa26022abc30b069a02a41a48071069e01b414d83c1021a01cc26b84db00de126459a83b9095a250404d9012895b2eac1418b7487730ee41ea83eb18650f0603984d709b601bc24c895f127a258c04d84ad122d04361a680a9179a1d14039810c869b2d0c79a42e38a760b8a18bc53b007e0f02185c30b0aae01cc200839b1686294452983c709260c5c1a683490631164e05a80b7033e08ea2abc02b16662d0c5a085570152137426b843d02163cd22abc4dd09ae06c421e8b45021d1116035864285c700fc17143c19ed60b5c83743b996e6301a185c02b1665082601f853b1dfd043626e84d700da1112015cbcd041204341e48745182608245e684dd09ae00ac054807907821102015c10d07922f34752839b005629441048349069a0c2c03c8ba907710c2e08683c9179a08242b6853f0ea6164a086c10d06162f12086c10d178200ac1048bcd073629447ca86fb0aae1b8c5e1839b14a206c40d7802903b61864019808d0d223a6c7b684370d31186630c8bee8aaf0e6c0158a510aae017402c8b7a8aaf0d241cd802b14a20d3c14d8bc1036206bc37d802903b62dfc0868209179a3e542ab86fd17022fbc5ed82830062226404683bd0d223a6c7f08f7b0aca30b237ec02b073629440ed8619006602343488e9b178206b40d880f704ae215c45682128c3306b40d8861917a91bee0868209179a3e541cd802b14a22f040d681b100ae0f043ca85568ddb00cc44643c18ada14fc2ff83c10b1d155e34c855718421e3c01991c68d3306b40d88be51852186659c88568aaf06b40d885ef16720e845ea885717dd04365e6820909ba135c054810d00f2155c7918a78821b2f0418580a900ae2f341048b63005a02343488e9b206601dc5f88f6d021a30e22abc02b0152007c1048a5100fa01e42ab834d06920c3a2abcbcd046640942c9430b8412155c185802d005e2d4c794846b16ce2ee48578b5f08de19345b74557861600c45de8bcd005606b40d887948a3b08a45a3430b80560c2c02f808d0d261b845e68f0b0a0a2abc12b82731dfe2ef21d5c01f1e590c2e1d98bcd041202a4185810d8b3e17fc2b4810c8617017c04686911e023a6c5e08bcd041214fc1d5851d0ade3c2c282855f16da43bc18582290b221814630451d87662d645c590f08757017c04686911d3602a403b8bcf1eda2efa086c4dd09ae04342f042e387523ae477f410d821a10f2015cbc105c6304c104802b0ade)) (q (ReplayFast.packedGroup 6 0x369c2aa8013198e431c5b486910a0e1e1c8188d5a855f0f242c682ae9fef2db41e34bb9887e0e6c1b58ce91ab635bc6d582871fee2ee448b832312b930f620f8b6c965f0c941df836b175e18ac2d386050c0216ec61e802b16ee413c8218b2f09a613ac89b8b42a09f0c9c21f85b71f2e0a7c1bb8305057a3cbc5c245a58a4e093c2d25043975e18ac300844109b243fc26c8474a07f0dac33345fb8bf613d281ec41f0879408e27b867d07053fc62138cc49b5b076c81143bf877e2e063008bae8fcf18145d7462586d22e0222bc4b108ad0afe22c82be877f2ddc07d8baf0c561814209919709463fc425185a7005612c41df8457896a2472209c4e309c224ca1dfc413077d0b061608624882b0d743f343bf882a10d41df83bd08ae466480e81dd1b5940ee2df8bae8fa71f6422387d2a073050c73d502b81a640a61ab81baa047077c13c501b8b4e00aa80ac355054e0e02809c4b11551400e2588a3ca00312c450f4fff84ba096c66c4ff98a5e1dd26d6cd991ab631fc6d58d4b1b5a369c02e83ef0a5a1dc216fc36705bd3e461b586290ccd0abe7c882af006635fa157c5e30c0a3e446d48d7f084214cc1574ff78f9e0c8c3db4fe988b23fa27ecc1db1fb12cbe0098c7f1b32331c6d383ef165d0e261c480f69fe712c458342bf857e40527f8c3291d3d3fa615f90788c4b18947974fdf9ab636646a58da719d22d6c6bf4fd983ba08e27ebc6c516713f361b3910a9f8704a421a4c3f987e03da7e0c04305e53ede6ad8dab1a9641146c64faf80e6011405b46cd8d9a072a7cbc69f1f2e2fa449e426b84d6072a7d3c961054e254a7d2cec31f113e5e7cb893e9c530a1c1418d4c9bdf0a1c1418dee9c130a2c704487f83ee21fa6fbc76f039937866fb8de1050a38a27cec4a713813e6638984f69f2f24f4153893a97473a1c745824b06ee2e8a2fec4490bf93e5622084df08ae1772756cb391d5a307274ace9522591bce37991569f2702ac08c46f781be16ac37b4f8186e60e2a7bdcef30cc5177e11085df053d1bce44c86f28da312bc0b286d10df53dae2728b569ec718743314f5b88aa22b2794c21922910bde1a882f705353ae604786d91dfd05267948f5b0a4d03be0778149038d374e75c8dd29eb70eac011810e9eab08ec11c80b10b1d07f619981fd014e08e27a8c5a70cc931860b58c609e9f441c32b476586da03bc3b24ddb8516376a7a6c4eb11593d2e60782da9e9314e477f4f438f26467c3ca8f4323350cd619a91589e6b09141ac86f0981703ec21f4753981644b2188c37704321d4c8c78310859f1bd437882cf04c93cb61b7835097cf16245f34f29804200740874f278afa020c11e42d986b604d416c8b569e4718743334f2184320ddc5ee4f1f84320ddc3d3445f88be186a78bce8b1d0e2e8a786c35319193c261ab83809e0f16fc33791689e0b0dcc8a34f03863a2ff45ab4efb83b6077411d4ee7808203c276fc36107153b5e25586569da71c54763ce8722593b1633481cd0cd6072c31680fb0b8a057c6a04e8d9d163a1c0e6866b01f63a32760c0b1034d3ae618f832113cd3a362e282a49d130d943378dcb86e6372a6e9caed064627726e7c35d111a2bea44cce8722811bde8ab86f71131372e19583869a8308647594d2386ee08641958d230da61ec4334866b0c5a17148b94d23865607340e580fb02be33862ab834b0ea5333e2ed918c98a30ddc6284c8d863e0dfa630c2c30ea5317e108828c98b70b0c1a84c59809631562a2820c98a73a2c0e64c519d163a1c5d4834b1745313e0b98c4b89d63da216cc6c70e120b62624c27d04f2311e02590809887008400b80f0987f01241794c3d873e0e6423843898096012417542e786d60b9c1c44c3b86ea190a61cc35504c909a61aa8268829f07f40a74c3786be3cc261ac3bd179713ac5e54c338b8a03ec14f4c3196f619aa617c1df03ba0a72616c41d1e89304e1b48b8102b2304a2eec5dd0bbe149a615c5c50cd530a6024804b05e1309620f879485cf0b9c8c14c23a25a27da5dbcbb71839307e22a847708ea12ec752474f8e9e121260ec35507012e663158b988da31b4435f818c9833076c0f082ec982f110421f841d223d305647b88fb0051304e60990e705d52ea67458e871751304e175854f05dd304631684a0981f04bc8b84b8d85da152c5c64c0b8f621b4c37d4c098dee09a2603c24504c5301680d86d6966b108459a45fd8b0217f2601c69f087d300637b826297ff0c8c41142e785ce45c25fecead06fd2fee2c2860882df05bc8a642df86960b7c13c4bf786ce09ec17481c6972b2e545384bf586ce08045ef4bf38cde03d25f8c5db053d2fbe319910e8b6f0efc21f45a58b6e16942934bed9eb619aa5f5c2bd061d2fa66a08ce105163582101c36704052f9e2c3852697cb0ef45f1c4eb08752f861a582768407080c2a082ec97bf010413b4b2b8b4e2caa5eec24b05361e9c5edc0fb0b8a2f5e5eb81cc97b33a248a04bd79d1219aa5eac62d02be0c625e5c7a909312f2633a8d66978b18b43344bc386ae0d5450b4bbf81a607dc13d4bbb8a960bca5dcc6670c52094c2d24bb78d0e45da5dac3290eab0af43aa4bb38cea03d25d8c5a70cb609940f182ec975f0dac5d6414f829e0baa5d6c62b0ccd2dee5bd87b297570ef421f4ba98cd2348c0e54ba58e2e) (ReplayFast.packedGroup 6 0x6cc486c32b10cd06ce8ac85230a22146428f890d06ca38cc4558e85118a06cc6078027003217842e585a1104605741908d0c9c8f16fc2ec4e339a46219a607c755104604bc6078e329c8b170c8aa447387320e7c2394e33908e04d463888c49c5b0c9482042ef86d60bba638c399073e18ac23b47558fca31c446e8e2d1c8a1d5426488ee8eab391c1cd83991c660c7c3aa88c49c8f02ac4334e45865e219a721c3d1190138ce63b8d6907a235aa717c4eb120632361a98ed3191931c671783650cde31c2717c5230a22146428f890d1c5a132425e88ef0b1e240c31d85810c6636da716c3d311de1e643f24dfb835a3a9a256c4ad16a9379615e832506e60c3a64ec8e3089623c2622c15f0c5a12723ccc39b073243ca23ec2350419027e00f8019013d0f4e3cc8de507a611f46228c9c9bcb0e6423e839b1af5369e29a8fa8993b0e6c1cc8c9d1c5e0fac7154c9d87b20f4c71b4799993a0e6c1cc8e471cba390c1178dfb0f3237946d38e330bc6390c30186051c5a3eec72247998732397472183c90a3214442c78e5d07961e6472f83991c860e6c3028e328f33397464e8e470732390c11783cb1bd208d43cc8dfb21ae422436b50d784ba0822847c25d211d369e86b90ff1b4d435e72e83cf073235fa72ec39b1b19391e1cd8e471b1937ee6ff83cb1bf5391e1e485190a221654723479987360e643cc8d349c8f0e64721ce431c6a0f3c72e4e4387aa0f2c7214c298a3230a2716ce610796391a64ed0d7193907d601f81f4994b35fc6c683d118fd32761cd83991c5a327465283cb195538b61cd839922120f5c1f18e2ca2130e6c1cc8e3507a23932872c5110a320e6c1cc90e48a4b13a4292447d87364424622847ca1db0f3c6cd4c458736362c6d290ed07a20f2428c85110b2a163c80386051b3e31f46ac8d9d046a08bc2998d351a9200fc0358c451f5144261ef83cb1b19441e1cd8399220e35ec1ea8d80a20f0f2c1f08d8ea1ff0f2487ec5190a22163a86bd0d707360e6464cd0fd19320f4c64d50fd87be0f3465150d787ce435a87dc2bd06ce451287ac1d703b21bc2879c0ad081d439620790e50819209e25a8826a1e30e6c1cc91c8a1db0e646be50eb8ea6240a874c4251b0543960578590a1c7112c48487eb095202b441350d787360e647f1c3ed07b638aa7d2c52f07d23e92724c5351c910bf617e8fe2a1ab142c28a85c2a19f0f2429f8598833301c40cc50c780b6431a3f9c05f00621fca866c5310b05431e0188183011d424e02e90791e2a346a0eac42303a9346e299909288fb431c6d38d9907aa363223dc47b1a3611fc6ca447b88fa11ec69050cb8cea3692863d0c71b360f646c550c787d60f4c6c740938796024c59a50c38a622d82151c56707ae0a8a860ca830b0229da85fc05314a2437285dc4051d993d1e0888f46a16f0ff4766509d80ba4272858d0b107513f1e2ad85f71f8d42ce0cf80b8969301bc5a44349850a0d22858cf150afd42ae0328fd0a12700e484950a980be00bc0c3808ea14b3eb40474f899d863e2284fc7331fa13e2629783e91f113e962bf8fa50d253f1e2c18fc70afd42762f483a0a127109c1d442138506018c109508f8ace2d04845ce9d041141961b290649f53097477f409d80c60a0c04e4eb980e2011411380b69cc71534747409d8ab6027272cc5cb1dd5395e19b831283eb14ec0fa4e4984ba3ae2623c2e5188d390603780431f5138ce7208e571c660f7c72c4e419c8239241e58e629c830ecc1e98e40a1133a6c7be508580da02d283cc02d011941ce018808c8eb708d45a3452b884e00e4295875a9c8339041e68e56973f2e7c73c4985930a111c4c541f583ea0eb2837c44d12fd41ae25a84f6a0cb19c43314e8f89723a3a7c3cb571f0e1bea82fc365071719c41c54b97972e0e0a82cc2ad183941461b085a0a09f1c4c8274f999f320dfa827c4b109ed3e667cc871c8b0f161c304504389ee19f46465037863e3a5279dc2451e764502818c4a709e53fde1ad81b89fdb01dc39a4fe99fee10fa7cec71f07053e5e23b847507f23a925bfc32f16fd19e6032867896cb00c45b24c61865e3182086c03b0219117e1ad91a0858f0b1c22f4f5d869e00ac2d3834304f93ba60188d349d3f468c81b4c2f807e42ea1f2cc2f07c938261b391288e830f2c3a04c3f82be41420c0c391030122361ae888c855f2ddc1574c298a221652157d03b055d2ee61ab8bb8855f0abc08c8105023630a415e8327175e0dac32d8b47187d30a681d8c289bdf3ba42794dd78926141a614c2af023604640828b77175e196c61480f69b5712d47ce4d5b9bde38246eb4ce986ba06ea663c01b002203da60cc1dd1fd92ee65fe81ba971b04fc7f44b8189c6138450142af97020aba1dfc12f03410abe3f383bf055e2e3421f90350c12196c2df832717720a7c7cb4bb987360774182857b171e46625c6c325055d2da65e28f74855f1f9c15784a3077e0dac21f90350c120e6c32d85bf16ee306420982bd171a08fc10e91990c3618b430c4b2f8f1610fa3c3c5bf0c110abe81d82ae8c8b180c21f449989d61262157cb2f1d3e0aba283c07d078d0abe5c083bf165e2ddc157845718fe35bc6cc85071b4e0fbc48e864503063d72283c3bf087e18142b68e8517710abe21f83bd203a0f242f18c7f19d236646d58059055e))) (q (q (ReplayFast.packedGroup 6 0x39643e548818eba13da2f2c3730bc921be25a8846909f33c46ed8e108f4f0dd43d34827813e0e6c21f47f99c522fa23e9c0ed04ed1dd604f839b1816465a303cf070031179619290a28a5713ac250451f8c6617ea26bcf171da110e6085829e881b0d942d0430587360e642c680b10821082e25a81b2829303ec8cb40f3896a13ca00cc815036603cc0a4820b1d4e0de43e98ed30a32007c1ce809f1fd203ec1cd843b09d600640118c29060a0f4c266917d22ce03da182c8e9094e465a105c439193905260a48d9d0a3e144446285c28293082c079809f0b4e0c145c58148860b19bc303420b8b4e027c105866f0c15082e07990fc829321f447185ab11e103ce28f8511073600641cc80230792052446285c309ae10441828d350416089c05780f3081a1dd42f28e3719ae14ac7004775813e336c702825f0ff117962f287ea881b027c1cd83991c9e39ac71c8e651bd63fe4701430587360e6426b88c50292027c00c8023060a103471b8e670eea223c44085cb084e21bc66b843f021603ca3bac25d1c01103618288c50292027c20687751c091fe604f83991c7600640118881109e109c05780f319b51dd612e85f3111d1036182839b0732135c20888c50292027c2f2888f04c209746688f67087d0c161cc851f0a2223142e181491c7214ec26b8e65013e39ac1cd8e4f07920c1473684d70a3e144446285c30292399404f8e6b06ca0e641cd840d07920064011846d1cf6380c07b90c919b10c16325863d1c4636ec1828e030eea37aa26bc8c5029220540d984d707320e6c2078a531a6a147c28885c30792027c28c801900462ffc2c880af01e630644138e7f0ff2148e130825b1c05135e26b8019004603cc46281490f26148a3e3c5ab222d148e00c802301e6147c28885c3013e1f643e387bd0fd6037c73f44d7918a135c00c802301ee148a60cc09f073238d472f8dff1cc214ac66a47f9896a1fe2295c5330a5505261cd809f087e3ea40a480fb1832128c40a81b306f2135c76991969f530e6c04f843f01f6306425188150366208c8cb45238816046a0a4c39b013e10fc40a81b30a3e1464288852302913a9e04f866f0c1930661cd88150366027c28f85190a22148c21f8c1902932fdc61d81489833027c1ce839b087e2f941cc840f079220540d98027003e0064011810b015e30643cc8fb6902b149404fc8150366140440a81b30cda027a719c3231771205671988150b8a19ac3d8871320d63a9a719ce331cfa208a769c8c5111138ce40a85c51dd526161968eb4902b17147198ed311c60f4c33584a30f6237bc3698985104613ac1b888f50df6070c40a4ed39c6617141cd84e1088e19ac6f787b109461b4c38981cd039603ec0af8bcb206223a2719ced30b8a0e6c1ce8399073e19ac3d886d3039a03ec21e84eb0f3237bc2708e3310451e66251879910393b4e04f85c50736007c1ce80230fb213842ed866b0f621c4c087843d09d640c43ee4e2d86be38b2753c81509c23baa171c25d05c539762118421199139168c18e2f88da45c2686c59117f930566be8ff11b3923fe05681188873113422388fe813f027c27481b3182a128c2e2843909ae208c6f744d78a3e14441b8912122e2170c23686668873146428f85e1013e13a40d9843909ae008c5fb8d0d06e21e541258da50cea0dd417b8eb4813f146428f85e107360e7421e810b013e3a9a37bc35d0ded303e1cd8399181d30562e2851f0a32178460a8e2f1dea06cc1cd839d073219ac3d886d30e26391427084f309ea2fdc207810b21c613ac21e4e4587360e641cf81cb02be1264719c8f50df62de440a4e2f9dea06cc1e988f10cd61ec4389889b11c5305677a81b30b8a208c60a90e51a1b2fdc2e288231dd52fde5fb87ea982b3bd40d983d311e2238c2258eea870b0d8c1c24c0f881e2ffe28c851107360e6420680b10b212ff61cd839908212fde22587d8908f138c4234b8ba20e0e6c1cc8d7d21da362a4c2cdfb1045243e27183571de124364c2844b20dd240e2368db091f719f41bf48dd9fae1d7a468c0df1999222627088d0908f13c475f845e9047138c270883e903b12d4253881c8fcb44847224755846a16520d9c1b30fc919861b785bf0cc106ce4118889108e06cc46e875517fd23be1b791149113208c4238c0f036623741ab8019004e008c00f8c1509ca219e5fe81b8904745c44118889230611b41e988ef21e2219a462c3730c8522ae2be8658911337ec44488ab0e2922266fd8889104619bc46e875517fe0dc428f85190a22148c1bf8355171603b42df8bf70ccd22ae743912d11f52226411866f11ba38bc462487f86e60e12411c87f108e222446e9167104643ac43f884709d637ea444c87f108e222428f85190a22148c1aa8d0d0fc9222600c80270046007c3f2887f108e240c60a8363121e44843c9888901a616ac37988ab121a3cc2481c7e510fe211c28f85190a22148c4818d0da2422e2a481c87f108e147c28882570cea391247dc4eb120521fe48788fb0fca06cc46e8357181e147c28c8511004e007c00c85230046343415582ad1156219c5c580ab182a13940dc86c50e2e0dfc18f821910fe2312686c1b311ba0d5c6078027003e006401183810e2e1b140dc84e5182923ee0d988dd06ae2ffc1bf87170d8a06cc46e8357181e06e427288fa8367) (ReplayFast.packedGroup 6 0x111c30c8def04d63c4469a862f0c6217340b081e70e061d2260ccf5b0e29305e25a867c981f0734619866a910b221415388a69077138c270883a956b03ec08a487386a60d5443948bb9076204422f88ba91cb163c11e4819903212dc4724809895e12ac40448799fb22ad443c4c0d8f9e1f0c15687e89817222c4368897055a22ba445cc0b10ee0aac4454c0b854e0aa446f4bff86e62ffa427c5c5109e0a1c1428cee89f7131427d4bff9796005c010801d03be07841b2835101ee02a25decbbd04ba2f025fec1df03c20d846d6901b06a11fe63fc8ca497ef02ac7ec4be797ce2fdc68983e31a1d2fde1e883d71a212f9e6348c67079631aa5f1c6f122fd2f6e1ad8f0297b3097465f437b86aa0c8c1bd4bcb835a0dc47584bc990e61fdc09a882a973706b45cd426184be34e412d8d5e84bf098412f8d2e97370dcc1b18eb0854b0ddc15240a7814e07e411c4b8b8c5641ea5c4c2191db51dbe3b781ca970b0a9c7564b798c562e245d74b7189ce3d6a5a6cbcb087e057c2e28bec967f0d4c81b4b37839a19ac07d85c510950df6153837c895312a40b2826a966b12a42794b3186461b2e89686cb0f39299e1de8498860b092c765829b1d5e0c1413b486786ae219a360c1910d820dfa529c37917911f361f187cc921300c402e8b31042d024e69b8da91afe352c6c680931b3123d63d48f5891e300cc1f190b091d30314024801891c70f9c85e48d78c56307c5d748cb8ae219942cf838c916f018c7b6434d8c420d323f8c17d0fe122ce7cd8f1d21ed22962cf85730a4d00b602c802d01111b362738fea89e31b34278489f87ae024200cc0191d21223e00c90388b4b00642d2488980323e4243ec0191ef5050e00c814290c300647ca45dd80321772425c019182d20fe00c8b70906f00645c2478f80321e3a1f2c01907c90d3600c834c8bab00642ea414180320502419c019233118a600c862882a300640a84827803244fa3a2c0190e89208e00c8e9e903b0064799481580323bca1c6c0190719149e00c852680530064014480d87c62cd2403c04707fa0ec2401c04f20b911f6022847c8fff2cfc86f47f999320f9c7f147f38cda391489747f18062016c04747dd80323f645f347d180e208bc7df47cd969a3c5483c47bd845642ca3dcc29d17b60a6a3d2c3d70fe51dd6142856100ba426c83947418a1618ea295c31d1735149622a84b908e114661e1919288e70d2c1a082ea873f096c59b439d9b8e34d2074c01901d21e921cdc39913560c7c4d4439986420c8c53343058032152c606420b802a3d7a0a5cb0f15f63234591401f8296451200cc019003d008e0af9192803318b4011801907360e7c0b9852a83670d4c821409f865241fa011c023003f007c88740238c6620540d9802311d212c43ba88150366138447a402786363142011c09f073610fc07d8bef013e008c1ce8be500320c144304023804620540d9801907320e7c5bc8822804720540d98019181e128c3ba401f813e0e6c6054019804e1ee400c801f096a1fc200fc0190946007c0ac8472803f0064276881d0046082c00f801909460e6c401835306fe149438a401f8fa2006600c801f0a32222427945198f72006400f88330a3237ea00fc7b9003e1ef46fd874109d61f723a0cc8d0e821f3228cc75d1d1613ac28c47eb81ea40ec33a47d1803212d440347b98032007c3e887b90f9712d43ccc3230cfb138c279867d0f391d060ac8c708a230d4c28845259d163a1c0e58c450cd1146600c88070df6235a288c31d06fd0f4e8cb8eef050e37ba0bcc3e3079631ea013c8150365007e00f8019102a06cc01388cb101a12d419188e309c213cc3b4871f06fe1e741aa8837224221f2013c01f102a0f4c266809f07360e745f1401f902a007c0d980271046027c1ce882701f62f943cc9196804f1e4c0888826803f0e6c1cc801f1b12365c6448033013e36fc1e48ef6803f007c40a8027004600640d982af0ce9009e00c839b073235a46b58c771af200cc02f86750bc610446b686051ae610843a04023804600641918321116d008e00c8807063e200a00fc019013e007c19b8023004e149415781b2804f006400f80f5066d008e00f85190a22343200fc01f0792027c1cd83991b7e36246cb87eb1911007e01190f10032009c00f87cb02f212fc33a47cb8f9608b45fe47cb873631bc5fe83c9013e0e6c1cc82330f9635146398d471a9a1fae0198ef68f97027c1cd87cb0fd631ec642904518e91fae04f839b006241cc3488e9b1f16364c7b68d568f97027c1cd8d2f1a764114699402387360e64207401980320d842d080228c0f03ec3fc40238f96008c40a81b309ea1d7474386070ffe45043f547ff8f96008c40a81b30d3200623f5ce8b07360e743ff91950df613ac45240238046006440a81b309c61384890883e8c0f1fac0118607003220540d984e32242212a3f5c607102a06cc3e58019013e0e6c27a8eeb0eba3a2c74381cd039619a407d815f0c5a3cf44598287232624242418d568f9700640118607102a06cc04f839b073a10ec21f84eb01f644843e5884b121207342718e8b0fb31d7481847cb902a06cc22580230736027c21f810b01f6227c087cbd90399008e40a81b30fb213843038bf70032007c01187cb0d32043a3e5c81503661f64270860717ee1fac00c809f1e7a)) (q (ReplayFast.packedGroup 6 0x3a6c6d382151b761414752908719952e2e01b8d95086e1dd46de487b90f636bc1f68da290f700dc6ca83fb0ada00c42358dd71a1234840ff817d0d2621ec3708dbd1f1a369c2ff8dba94ff0f8c6d1403794fe00dc64383d71b4500de53f80371b0e2d261e58da2806f26b401b4a7f876629fa01bcdb70a622d2401b8c8700622e067e38da2806f2d2401b8da2969336dc1ea8da2966f00c4348808c8f8b41246c34037806e1f146db41efa0322d8201bcdcd19d601b401b8ccb0082405c08886d7185e361c2048ea520a636ec11b85351b4e09746bb803b03de34241698b2d88de370201bd0451b7a07546c3840920ce00dc2b48da7216a36ec6e085ff2159064e0c98a7f9eee3652535c49d08f629d20c9c21100e6415405a82371aee0c540c990711a11065603981e304220c2c1fe8db7016e02d42988771047606540338d208eff17b42aa83ef0efe016c45bc3031a411c9e11382731aca353c7b388b719d516be3258d76874b10842f583e10a5e0e942cd87270f0616ba52bc64f1aed0b86202840b1b0e321c21085330066017c17048fd86e2199a003c033000e41b4349808e91f7047c0bf816891bf01148464859835e209c7ae4305904a0dfa14dc37723460ddc125829b043e0dbc1828827035e316a182c36f06ee092c7ae8edd0609212618f82768ddb0de42708b8106e239f44d788490cce2ebc30e839b066e29ac25a83530a221dbc38c871d02c61a24389865909ee39ec097846f08da1b0470a83ef0dd921262708b811cfa26bc46f8a7f0b7e16ec42c88490e29216652b835506fe144418d8a6b057a304a424c4e1170239f44d788591d163a1c37d8a7b08aa19a4424862d058a2cb246fc4e11702250c73e89af035a216446f8a5701da18940e08a6b0a2214ac38a8a7b1d0e3d1420f815111cb30ac8c548df8bc613845c084ed04ae416438a8e8b1d0e073407d90d510b2237c3138621102a167c425912d14f5237e1b8866306f219d2291c52319a1234e1538bb6918f2ef401548af897a2e2a295c3530a55227601e83ac9127010c5a446cd89721b323e8c40b0fa106661158198911f0f54855447d8a8a11f2167c359059d0bde1bb82f6909713ac425488b842230fa43cc369111d169641f85a490ef00dc877414f8666053a424c4eb166d20b622a84bb14cd20ae25881b2904b314438a47e9a2220e0e763875c84ef23ec27941e184ee0dbc62281e084ef0dbc64c41e183be07840448f2c84eb0e0c13a836f1b5909d61c1827704ea169c01581df03c216fc3f442778706077c0ed827706de0e0a3f4c08906a11f4e1b687d287070e0c42647e197b20dfa3dcc1dd03be0ddc3dc43838706144c0ee81df0fc235e477d8d4310f20f248038d75050a21b41bb829c8fc3077c3e187e10fcb0ddc79447e1864e2ffc43b8873070621b41bf87c98e2a16467458e870a430734143866a87070c6c1c187f717ee1f0a1c1c32317fe21da087c03718ae3bfa078c35506ae20aa044c0890f6e03c408788530cea3bd41c188050ea63d5c46943838a36144c0ee81db0156132c472410f81e21484087831b06ee1f24428410f821e0e0c38a8e871d16354c29080f10b2235644578851039a19ac07d85eb023208dc6ae459183ba303a290c281021e03c4290851b03ba17843038d610b9621a45cb831b0f91043e044833d0f6e03c4290851b03ba077c0f081db0fca0a0444585910bc2448413b860701a6043c3f082ab0636212447e8bf71c1213944128bdb118d043e08788de8fcb1edc6068089067a1edc07885210a261f948b891210b86199c8c086748fcb02243db80f103be07843f2831b06ee302c2c8882d113a2fdc70484e50ffa2f6c44947e5867a1edc0ee81df03b61f941ab837f0e2a3a2c74387e901a609dc6078c0a8fd31f3c1bb889c8fcb0ddc41647e1855621243e788fc8b23214c43482ab10a10a9629c8908811303c415280891ace16443e4837703ba3544290851b002e00942f08dbf064e31c4142815d11261ff409a8d0a8f9f13945dc408981e205ec28d851303ba076c6a88d3f1ace1644055823d1912163c02e803101120f2443d86911b7e405c7c18d968b23146c28988690b2236e42fb8da48f6f0dcc3db47c98a36144c77d8fd9015e163a3dbcbfd17fd0a9607885210a261f92078c7b70f761f843e7835701e21fa41c087151d163a1c61581cd228203ec15287c88fc31edc3f48b9b0fc2104c1b98c670b8a3bac22587d498cf0d940ee81df18ce172c14e87c8973719c41b281df03c22f4c8b147b797361f3c3f48bcb06e232940e187b6994b0c8c1bb87c9193b0aac74c9140993316fc6d64c7786de391a5cfc357173d23d61de88f4897f12fc77a4c0d86ee225a400c323063e2002078c017004203c460642a583ba077c1524c0d83be076c63b8c0d06de09da63bc1df03b60d9413b8bfe98e7339c6a4828b1b3d31c641685cb109131a61ab84e50371319e0ef81e1179e0d4227ec4c709f9311680d8dac97130c9c5c44c3383ba077c6059149181930a63168f5897b31c547458e87181d2d8e19381e103b60dac17648cd84c2332412fc25f17b232f23dacd511b72359c6c48da516b633b2381c25b16c518c61bf87190d1207740ed84b50d823c9c32c41d183a2076c3da8877100a22d446c8897096a1d4c4698f452322106446688c909c2) (q (ReplayFast.packedGroup 6 0x35dc43d83dd0ab2110c85441ed81f234f402b8ceb005a36dc0f68dbd0f3e08946bb864b0447370c0ffc65b1b8107b60168db7032b342401780f91a7a2f442aa85ed032a1a5c3be8da307de3bdc2c18d950a5a43746e082251aee193c2348dae832b00b46db8d091b460fbc0ff80911a42061c1818d7681f3015c675802d1b6e342401d80370a62353c0ca8c87054636ec0f6877b0dc2043407c8dc11aee0d346d1877f1b7907b66db82b1190e36dc111843703d90a8e64380371a9e36dc01d81e30be6369c36f86e10d2e1dec11190cd0fe215546908f711b79088e1f78da2832b36dc29881950db61b843c1877b044636ec2f9825d05460ac66ca90c31b450a8e6dd84371b7a166c2d842238a6215246d18b61100e36520cad0d30eae412c6654057805a36dc02b8d3d0a6206541118c8707fa36546d1888f1ede2d82111c1950792015c69e80371a9e00b46db8d090076431415186930d2e36ec370877d021a37041a681ed9b7a15542f690cc832b015c69e80371a9e00b46db8d09007607b414082871b7a088c6dd85f31b4e1b843bd81950546321a0cac02d1b6e3c646bb82b11b2a1dcc0ca42b18ab243341ec82b0854700b46db80571a7a342401d8da70dbe1a5c2f980371a9e43140ff8c2707e234846ca85d11b5d088e02b8d3d006e353c0168db71a1200ec0f682871b7a15d414085491d4a332c86986df0d2e0ec400880470446321c12081ff116d07b60f68dbb1d4a332c1cf82998bee368a0f6c5f30313369c12e8a7280af00b46db8d0900ae000401a802f1996321c0c4855100a62f441138071217e2d1c82d8d951b7615d46de855f1d9a1e341e4909e80af1544029802d1b6e2f4402b8c8703da089c03890bf20b636542ba80651b7a3b341e48fd108a21cc46658789168e157c6dd41ed80ae321c0168db70313353c7cd86eb0e6642dc6ca888f1b45015e2a88053005a36dc6848057030e05f46bb8d210606353c7cd86eb0d2e15fc1e483b080af2f444598d4f1d9a015c6ca90dd07f20894070ca571b5d015e76683c921ee1a4478080591fa100b6684805719d635940c48d95005a353c01b85351a7900b61858c87005e01648488535009a34f4665825b018200b408082810d3e08b46bb82c716a61b6487b402d818200bc35186a50d3a1b8434a80e103da04d401641899b46015c67580651aca150c68482d10ad2062414c82a31a9e00dc3aa8d3c8547150c15142999a12015c675806503120b442b48c87023200bc1eb8f8b1a9e0edc1fd8d77058e42a414c891d0d2614140d086e1060d0fee11690a0860f2f4418343b780ae04646438d0907f636ba0c4c3b317a20f242048405190e36bc0178f8b0312353c04586930d221b8478083b7076a141423d830780f60c0c85c8d77210634f2168c057205d0a8e117909485330f5c78540579a120a6403a806d00f201dc6908c871b2a353c36e8d3d1aca00bc08f817d00ae00441838daf054635dc11990a118aa15a41648dbd02761ba47b642a38546368a14cc2991a7a0b4485d8dae85a30a6469e853505a2365229ac05321210b4614c8d3d135a321c5e890b91a9e34240c4802f00ba0f6c7bc42999b46342436e8d4f0a6a0a646d78f8f190e1c041168d77058e11a46848d7705a2321c0f18dc105e22dac48c805f03423d846ca42999a121b746a7853505320fec643822f008e02da1fdc4a301060fb40c48941123a08b40d542998946342429a8d6500760f2420483fb190e36540c4805f113e3bdc72486931b7a36ec370879f053217fc1168e771aee245c49282a916a514d66b2856f03ba00ec29a8daf0dce0f2420483fb190e36540c4805f1dee39245b58dbd1b7637042cf88148dcf14d46d78d650dce321c117810b1fd91b9e01d808307da062408d80911d4a1a4c6dd86e11b4d14d66b284051f1e321c08d804d1d4a42446dd8d950a6a09743d246dd806e35922c9c11f0db90b1e0c581871b5e11ac68442b19b5e11a40cac64b1b81064e2308434806f00dc6ca8775190e064c6c3830b1b6e368c2fb82b119d610dc6de8285032a04441cf8cca832b064c6c38775190e00dc6ca82b119d610dc6de8da3061636dc02383fd00e6078c1088593032a0fac6d742b18eea321c01b8d950326361c1858db71b4617dc1fe82831f360e7c3738ccb0dfe3a94158825d1b75064e6d182c719d600dc6ca8785058e33ac3ba8c87006e36542b085ef11e207546658041022241346db8403032523c62f782c719d600dc6ca8775190e0f241f083df1b6e36bc2b68dd71a42019c1d0825704b63d9c665487b886e36523c2c4371b790b1e3ba8c8710f6332c0208063050600dc6ca80731b462d6c6db856d080623c43c282090dae1b6c35086ff02020ac405f85e30bea36ec13a853f215a229416380288f0b00dc6ca8775190e100c2b6825d0f0a36ea478c0371b2a1dd4643840300e615b46d1806301f636f47f485ef083a0e8412b825d1b7614fc2e186051b8521ee29d825b0182043c2118da28eeb21ec6c38a7f166e36dc43d8d870a7601746d1877511e2215c6de842104ae3ec46dd4b3790f6361c29d803107d22e0243dc05d006e365443d8db7166e3db47cd8dbd171710dc6754b3780621b9474d86e1166e434c6d383c919963a946dd487b8062017401b8d9507f621ec5c58ceb0506431434986910dc2) (ReplayFast.packedGroup 6 0x35dc0038d4f215e02da034d0251b7501966de805f00ae35dc0038d4f00ba00bc69e90af1a123f3c3488e9b00c9017e0038d4f016e017c69080571aee001c6a7805d005a361c01990af046634240be8d65011e1a4c3488ec31d36402c43a8dc11b7a311c8128ccb212636ea02fc0571aee36bc0038d4f1ec2365402f802f1a7a15141198d6510ea36f42b490250b2a36ec1708da280bf36bc7b08d95000e127c6a74057800e353c02e802d1b0e00cc034805f0dd61a5c3998a8b011e36bc0c18d211ec2015a034c02d14fe361a02fc0071a9e00b46c3803300d233ac02f8d211676359202fc0071a9e01740168d87006601a402f8d95011a1a443508ceb005e34f47b0807d1b5e01dc68487ff0a0a1d646b2407783b6001c6a7804f024a00a405f8d6505060402034c05f1b2a001c6a784371b7a019643a8d6480bf001c7be8d4e80933b0c02440579e563652024c02d0f8900be02b8007805a361c003822f190e29fc0168d87000e08a469e802f009234240168d87000e08bc6438033045a35dc6b282291a7a077486290c719d6348447480f91b4501260168d87000e08bc643822d1aee08a469e8da307c6183a018c07f20b9001e0248031190e00b46c380071a1200f45e88da307c6017c6bb860f1a7a01a403b879f1fda41746de806500963bdc08d8d9512260ffc0d540699b4600c402f8d77190e001c684802d1b0e0f8c3078d3d0a8a01245e88ceb023201644a08913035606841ff8b5f1b2a298402585e316ce332a02fc031190e0c0c690805b005a361c1f18049000e342401e808b0d263b0c8058dc100be332c62390491a79017e0168ee31b0d01260188c87000e34240c3817d116e35da018cbd120ea34f401880491aca33ac6658da3005a361c21180c10a76096c08740498062332c5e890751a7a01c439a879f1aca36f46d1825b005a361c2f780051b2a3fec2018c4f1f6900c60168d8717a241d469e853b00e21cd41bb80071a120104018879f052604441f29055200a02cc6ca83c9081605ac6d78d2100d2017a018cceb008201c439a8377000e368c02480311b2a100c804882280633484030802d1b0e2f4483a8d3d0a7601c40038d0907660f2c02f8daf08161ef401880b880bf11ec0c0403197a241d469e80071a1215bc0d2803108163d946e04049808200b46c38bd120ea34f403880071a120c0c6bb90f91b2a0f2c8384031805a361c1e58316800f001c23c8031190e1f447fd8daf14f211ea018cda3005a361c01983e30062348402d80491a7a42bc86c8d771b82060c29b808b0d263b0c1d48421084636ec28e8cca8093368c0188d2100b600b46c383e3006615bc04686931d8620346dd85b31b8500c66d1856f03ba00b46c38bd1024a0c0c03d81551aee200c1408d3d006236547b08daf0316012467588e91aca09fc6654049805a361c1f1803300b21f340478ccb0d2201243508fb9005100c65e8807b100634f40168d871b460f8c019805f011a00be8368692800f00b46c380070e6a1a7c0388d95190e0f440184007805a361c00390af1a7a14ec01f83031a4200bc64381990792100c6ca806920ae0ed2017cda3005a361c00390af1a7a14ec1818d2117a2016c1f1802f19d60a4c6b282fd10ee215c6658257018a01240df80f6805f00b46c38da307c6020c07d802f0232251401883bd1b2900be6d180fb005a361c1f1808303d9001e0168d87005e321c00381951b460f8c0f6c11912810656003802f190e3fb46d18065805a361c1f18bf8800f00bc6438d7703ba00b46c38bd1079201946ca83ff00fe36bc6d18803031634f40ca8d6503aa332c47188e90d223484358805b000e05a20cac02d1b0e14ec643818b19d6016484c4065805e0f24018cc8700be00b46c380331f5a0232017c1dd00e2010c39a8281005e390409288930792100c01481031b2a02fc6758065006100be038873505020ddc5e890751a7a010c0ee802d1b0e348418982c3005202fc01783c90806368c6ca8069006233ac0628d6501f3075466540319f460ed2017c04300e21f446d7802d1b0e02e40178d95189e3fea017c3b3079a127453a402d8062321c0178db7005a3e3c6a7402d9aca00b40178db70062321c20480f91c82348401b8d3d215e222c6bb40f9805e36dc0188c8701c308d405bcd65006e34f2018c02d005e36dc23580311a7a42bc6d78d7708de014e3268dc0806300b4028802f1b6e00c48488d94806300b42358daf07b6017c1d9803100a6348423d81852149014e36e8d4f005a11ac6d783031aee014c59640578dba353a029c53900622d9416990e0805f00b42378dc1005e19246d7402f88d600b66b281951b2a00b46db8da30bee0f540168db701c211a46e0852d032a36542ac858301f234f42a8802f01c2101c02b8ceb00da014c684877b0ef21ab40f6820d017202dc7ee82c902f604446908ccb023e00d409d41ed805e03e469e819503da3652070c02d1b6e00bc6d780f91a7a0384118819281c303846db41ed844e405c6a74195805e03e485b8d3c832719246e0402f80ae33ac0168db71a122f44643802f032a07b46ca822507e2064c6d74225990e353c02e8db7011a1a4474d83490f0907b664381951a9e00b46db8d09005e0f747c54195805a36dc0f681951b7907b60f68dbb005a36dc07c8d3d00ae33ac684879f044a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f2c1bb831b00ca020c8b8812f0f26078401087951ece1fcc05781d11d4a21cc034860100be015c31f86c080d307743da401780ba009473e9171025e1e4c0f085e303ba005c00e82370b1a02d43f9811100d218142ff918319da359c6a88dbf053e187403186070ac2017c15940698fe616345bb8e7d22e204bc1b881e10f6e077447e86650c3a11b4301829f00be22d440288c9112e236419084b31bc101965bb8e7d22e204bc3db8371179607840d681dd03be076c11c823d05f60bfc2c6837700ca23f4332861d08da11bc233866d0c06074402f8435093a1fe40498b4311d501965bb917106e207840d680210c0a1e548c18e4502321fcc23381d1086a359c6d8849d1686221202fc05700be21b44538355064618c202fc1dd00be2fa202bc1dd0ffa1fdc1538be8804b1edc034807700f6009442181e101e21fb4191837f0e3a1c4c25a883b09e5009603d805d00d201dc1ab806507021c5c36281e1002e009403e815d19fa2f24756805680fb01946b38baf0cb62d8a032c1db04ea231c03e836b1d620224032808b082a204460b88f6811707740ed831b0fce08ea03ec80104ea0d5c1bf84150e2e1b1402b407b80ba01a4418807711b2138c40281dd096a1f0427988b50eba0c9c01c4077802e00840f080f700ee007405481e1002e00940ed80891d6230cc1b58d67197e057432e8261179233f203bc66d00c901a602e851b0a2607740ed832f04762fdc7aa87bb03b6078462187c304be01940348605199101a606980df22fa1f52032c1e1002e076c0108d671a7e09d412d80f71999017e153827480bb01743db885280bb017c02e827480bf1efc02f81dd07021c547458e87039a303c334866b01f6214431685c5109e172c434866d10c640d43768eef225a128c258885d1eb2215202fc1df03b60d541ab884d0fa620a202ec2a70f72214202dce5d1985016660a8e5d21d1015e45d88f68093057c608403d89963bd201cce8b1d0e072c89c8668806f115425c849a806707ec2ec402f8c6644b42578f4e805b1904000400780c2030433f4001800e36dc0168d8700020f846d140019aca0004643802d1b0e00cc01c877d0d2e4314675877b1d8600dc6a781dd005e001c6db852f1b4610447898437011a02446658dbd00b61dfc6908d7711d2012201cc0071b6e0a640038db7005a361c7e48dbd0002321c019852f0b0615646ca90d100b22e2a01bc0071b6e0004643802d1b0e00cc7d240019b4600046dd8d650072353c01b8d3d000e36dc2ad802d1b0e17dc5ae8b5b199633ac1398f668003001c6db80391a9e156c6b2802d1b0e14bc2f98583013a1dec3bc8ceb1d86405c6ca8da31df200043b887848073359401780071b6e00b46c38bd100e200e42a985591b2a10046d18daf00ae00f46dd842105c634f4113905b0a9e064a01ec0071b6e00bc01c85591b2a10046d780071b6e192411140399aca001c6db8299005a361c0038db71836001c6db802d1b0e00e401e803f1996342469e822721b22d1c6e08dbb0b5e2f4413882951b7a368c0038db7005a0e946c34049830e3422017c02f190e00b46c380071b6e3e246b2877b0d2600b46c3802f190e00cc0038db70a5e3f248628dbd19d610dc0248d94805f00b46c380071b6e14bc02e8d951aca00bc3bd804996c2368a017c02d1b0e017c0178d4f00e201247df8d09007a001c2b18db680bf001c6db802f1a9e36bc02f822b14ad017e6b28daf00ae001c6db805d14d641dc52b405d805e353c3c5805d0926012434f805f1a7a011475c88df02160a6c04f820680bf01740178d4f00e201247df8d090d3e1e2c2498d6500be332c02087bd1aee41fc85340499aca00bc6a780071b6e00b46c38227045634f46bb8da30bee01243a1844f0842192c6e181ff1b75017e0168d8703aa368a02ecdaf00ba00bc6a7822b1aee001c3278db680bb35946d78057005e353c3c58071189e02e202bc0071b6e00b46c38041008a332c3818d3c80a70b0c8b6402f9aca00bc6ca8da3000e36dc0168d870a5e07ba017c6dd1a7a35940038db70ab600b46c3805d19d610dc0178dbd00a617b402b405d805a361c0038db716b6368a017c6dd1a7a00bc6dd8d65000e36dc2ad802d1b0e10dc6de85ed1f921de474d872700af332c5ae8da2805f1b7469e804503b6001c6db855b005a361c297802f0b061dec3bc8ec31d36346c6658d651f361adc6758d21022223a477e8d090e4236ba029c0071b6e00b46c38faf0222368c6b28b5b19d500be0038db70be63592003c0071a9e02dc017805d00ae321c0168d870a8a011483e8d9500a636bc205805f1a1201940cf8231017216546e0806d0ad2402c6758f731b79019602b8c8700a636bc1a280070629017e02b8c8700a636bc1a28007215e0c52029c05f1a1242bc029405f9b46015c643805d20fa365401780071a9e00b46c38f2b0e5e3b0c1d38421084636ec3ad8cca80a735dc02e90d900a500be0168d87005e36bc1ef8da280bb015c643800701c2353a017c05d005e34f40038057190e0d1418a405d800e353c05b8057190e08dc0168d870a8a425c5a48d9480af001c6a7802d1b0e015c6bb805d07a20f9c6ca8daf1aca00dc69e85451679017602b8d77005a361c0038d4f00be01dc684807b1a7a08cc032805d0ffe14cc034407b80ba14ec3ff407780ae) (ReplayFast.packedGroup 6 0x64e1b481ad058e25e40c98c1d052e25520c9c3690e2a3a2c74381cd0cd603ec2e2918d057a18940ac8192858f19bc16342b3a03a0aca163c32520410ace13581dd0c310a8e46e889a852724d400482810fb6096c4bc835707021c5438b8e8b0d8a072c0e68293130e31a406d811f000d0a4e81484e5130d096e1928c3684630ab44a28f2112a9088e195894483c31b3c3d5866903960776316815f0bc9050e7fa8fbc801b02ac08a400b816a02dc24b400982860784271800d001600241cb8395233a088c78887ab0d9e077412d817b0cd608c40e681cb0cd2057c316829302d20dcc1968bb506261ad445f82b50d4a0d6c388828902010a4e1cb839503c2050c8ce87ab0cd218b436781cb02be19ac27181cd01f61714788825f89460a4a12dc25f028607842718397072a3c44258880b233a1d7c818825b1035097e0f0814309c60e5c1ca84b51e21096e251825a83bb07740f0814309c60e5c1ca919d1e22128c36787ab0cd608c40e681cb0cd2171446a80fb02be18b414941dd83c2050c2718397072a467478887170f560d5c0ee422586ca024a111c14303c2138c1cb839509a107fe11186c883c308940ff88db0286097c41082070e2a0784159429588aa3d3212fc22503fe236c0a1825f06360a5212fc22504be219214ac3570ede1e740af87151d0e19a4896862d1896240212fc2250286097c45481e1028608940ff88db06ae0e5c1ca870f0e1a134438a87b10daa14841c0425f843208940ff88db02860d5c18887e1057a0a520ffc22506ca07fc2d0882083ff050c11281e1028608941cb839505661c340ff86c30f62057c5ab825f1185078627288f88387116c5c7418d883a16e473a4143828608940e1818d1201070e1128143108a0784151418d844a050c4228371035a0634251919f1e7e070c41084b711da3d1427583bd083e448c0bb802485670e5c1ca870e83b70db407681c68287050c159818d094612c425388351082076c22a817309310ace0a1818d096a1fba158c82520b10a4e26a8b6c84ff150429f88fc83a30f1424c41439cfa063413f818d096212d440584550946204c27081430f56074213fc4b5094e39f440d4231872e0e54882823084b71eac0f7c6690cd618b42e281ee83a330a4334418d84fe07440c6829311e5063613f825b031a0a4c1b187d7201a1e4c8cf8f3f01ca0ac4012418d856609fc12d82c705a204bc0d682931026115413a88bd063a144438a87191d0e1afc334818d0c5a057c2758f450942107c1e2805e85c306b47a2918b083e017a168c27f119e0a4e2708292858f45c412d42b39cfa096a13fc25b03a20894480827f058e208419183210566236a163c27f044a459c13a829511b50ace74288c284ff089415988db035a0dc413a88c306a609fc3b7837f1862057c38a85c51d163a1c0e686691e8a03ec316841d0a3219d4049427f844a0acc46d82c70e321afc38a8e8b039a03ec168839122e211b413f42d1844a0a645d0812f10420644041822502321f8a163c22506fe3c341aa88c32076221a159d00d044a0acc2358d6f06562192159c225072221941958d68856305dc1c8839309d60f14891846b1af50a8e73e88208533070460f88fc84eb056446b81c084b708944228275044a0a4c42241d184b60744112827510890a5618f88c283a339f40e882251042096c270881285270e5c1ca8f1084ff11bc6bf427589c220f2138c32b070909862c0865084bf2f142f2425b872e0e4c1ca86330e9908ee3168036844f19c427f42258476089c1128f5711e508ee80f822711c100de2738036846307fc114c47f0cd1089e1138ef4844b12ac11242278946131c25c822703a208a48a789068453407c77a84a3097208a41c8839303a2239c224858107e61cdc7458e87039a072c3358669228203ec0af85c50c5a228c6a0885e8453128c26384b9044f089440d41d183a20e3c37d4225872e0e4c319874f2259088e39f842c840f0c8c3ce41ff872e0e5426886d5039507ee0e6910f0da618b43d88c2b03df0ef47d08be483db056474741e1872612bc0a08397072a12bc382874b03a1077e74586d30e2a1ec40eec37f0c8e19a20edc3bd108107561de8b4c8283050475e87ad225907461cb839302ca121a0dfc35f1e4906960fd85890481067e30e8658832b12d48114193975e18ac5c3418b857a44ec179832721cd061e122835517c506061bb8219053a1f841a5831b0621057602f847682ab0aac4874151857a0bba0a1c395072e1c120a0c4cf0c661212087c3711e8503e603c877680b73ffc291405980b2016a078c13d016503a61b88b8281c3089c46f4017802e216205fc01711d102de00b88a4816b005c46540b3802e03a200cc017003102a600b8878813f005c2d2409d802e2222049c01710f9024600b8142811f005c430408d802e1772045c0171095022600b883e80fb005c3c7407b802e175203bc017028101a600b883280cb005c314405f802e054202ec017104d015e00b88148077005c1c64029802e149a012c017005100860338f7e803b00ec2c94017804a005c0448bca802f0174012801d17961e4c03283771e8e0784012805d1cfa019400b8efb17960bfc1b881df035a0bec02b917111fa11bc23681dd00423f7c3ca80af10123b8440c405786e2077c0d68e7d16ee1edc77d82fb0002)) (q (ReplayFast.packedGroup 6 0x37ba17bc3bd20660ef42758bab0f5212ba0b6c16d09390b4675a824b06c20bec16882f705fa3dd421b87a68a4315ac7d04505877a40cc282451d8bda367a27dc07506c213ec43f451b83f22f7a28bc4731d55144e6e4846f0ccd126e037807322451266275849909360f0c31b809e8a130d2c12783130c6e00a2178c1f705e11416275843f0f5205d62508639095d014e0ba8052881313ac21f843d1f4210748ad423f847e102411c45038cb611da27fc3e7168913ee195807489ab07e476a44d19e82132c73285ed1cd5132e2f485f31ccd12be2d185e0893b130c53344978896396203ac0752076125c82384bb08f5125e03a903b08aa13b433a849708f50d261a4869a881315142c74075a322102403a841312d224bc26787c109e6246c3ae8405897a0a5203ac409082601d422a849d09d616fc1b786670c4e1884279809f0ed20f0c38f84050c72313c250815f1e1a12ba03ac49d0b7e0dbc33386270c42027c1e184a309d6448c204809f07860224275808b099601d406644cf896225d2265c36f0b7e176c63b8eaf087e012c79b44af923212cc135449da08e127224fc0471b91127622a847b0976125e1de8d9707923d64533830d1eee3542243c41d083e015c03b8474831b063402b8666890b10bc244447b921a3692233c46708f60f3c721447b9b1e0fa463d44679af636041ee8c7888b7015c14c445186da39ea221c7a9094110b60bb81750049108e25a891e881311540d684ed05ca3d1420e8057078638bc1fe4407857a0c62202c9751e1a25aa1d5c6390c6e0eaa201c45b0c3505c621a84a082db05c40b644018b7e3aba1ffc2c31e590ff62758499231e125a1fdc4f507ef0a543ae41ef897607ba172d18311fa16fc33a40bd8c8616fc3378661068e09e488180bd05ca31220b6c16d0049007e1b6801e85e311cc89382f087e707dc755827b0cb62e4a1f2c66f1f010f6672285028773013c10743b7a2f60ee447e43b586460c7c4ed43a99d66088441b43a79d160d4c18e8e96874b109c1fb439f8f962912183c1e503ce0c1a1cbc169072b0bd40074393a2e219d425a890323050e4627184e114890e3e5d78aea871b17042dc8028868b0d6c0dd433597462a8a077c36d01dd0c1e1838334849309241a241818bb60602004c1f71d05001e0048006801f0024007434d80121a121a4c0090ced0d160048746866b00243a8433180121db218bc0090a110c2e004876a860f002434142ef801219ea173c5810cad0b461ba836104960be475a405980b2305215dcba315990ace580845f14990a4e5d1875c851f0c94138cc510eb909968b880bf0f25096e1b9827084630aac111ce81228107a630e88aa832b0c8c0ca4193864609da0aac4f5029b1da438f8f0c8287112c0aa40dd8326258c11880dd131e45043d887b30e261c7c0a18987113626340a6897907020d4c4b78ea10dfa24820a6c6711acd050e0c9896301ba263c8a087b30e3e08c449a81431e1225e20a1c19312c603744c791410f621c4c3d7868b0462261c44d898d0a2e19c427d85a705a1037606e8231226216fc4c6825b12f2050c47e898709c205344b78353063e3bbc5cb8c31096203ec2e289810c4e18842db809e829b40ec06e41438012096c4bc80dd22622634118819312c61f6c49a841306ae2e7c77783810e2a1c5c74586c5039607340dd811f01fe03f401a814281bb0024118819312c61f6c4aa8245044625e41aa8c1d0e2a1c5c7458e870e161bd40e581cd0cd219ac8a0812101fe03f42ae86170b9a263c147837103d205344c6866d0cca261c2d388d304ca03740f385bc829b08c40c9896312aa088c4bc8355183a1c5474581cb051e25140af898709c23bbc251901d096205341978ec1130107a600487db05761bbc341874903d209942d68986851f24d45c289868447064c4b18955048a08c4111898f2282172c3d587af17da0a3c37c815f01f60a34108896312aa0dcc6f2896f1e6a0ad418c876717d1088e889898d130e1384111875d09e6407419a894484470a4c0c9896322262634159837312aa25bc1ac82450e160ad41118ba88567261c2708ea105650a4e4c3866f12aa0bbc49a42318326258c118895505520a9c4c7897904b73a244a24231846225bc0c989630b221c5412d8f0d12f1096e0c989630b221d744a28f07131e0d846e58671131a226c4c342318326258c118895505520a9c4c78bf312f108c60c989632076263c15585cb128a25e45f6815f06620af41b98beb0bca2d5410e8fb28327064c118895504b60c1c4b7823112aa0d6461d830a84630c1c173820d131e08c41ba829320be2632106c3710b7e31dc47e8eaf0096153c790820c84b7263c156825b12f10c2e4bc8945063e08643f04307928a0c0e15e8327062108c6118897885cf24d412d897905ce25544c382ff882a2ce418d8c510d850bbe00988d085cf3c844a242e39d163a1c76241938326096c4bc896f06a60e0438a8e870cd6171474581cd01f646344a242d18bfa2602149c37504963c5c4c3875d1135096e691894483270a4c0d6836903262634750892106ee0af414b8f8506a22554121825104b625e437e832306aa1c5438b8b9718621dbc74386f501f617140af86690c5a3acc110821f013a019404885a705e6078c61c425b8ce20b9a0c9c29304b6064c163c4ed1765) (ReplayFast.packedGroup 6 0x9bc279445386ca048e2708e5909e61d7474584791bde17ec28981cb039a0f0c0308453083208140918f1088a73d1401585e91781081627084f30ebe1cf420c841d1e22015c30a866708a6169c3548fe5085507ee0fd89d2805301741c6827d04f6093c40e820500510bf6749900683f713dc3ae8e871d16289c42381cb0cd20774563403b80160d940fd866f05fa128c22a86651eb216d405a803b0b0a1832024ce871d1613ac8ca81cb009219a2289c4f50eba3a2c27591950bf6072c024c4d90091008e6f785fb0b8a18b427a875d1d160f0407d80230395102649c8b3912b107ee1de82fd0946102407d84a303f50bf627082fc899722c4495448f88962492201c0510a2502de24780b6880317d426543b780960eda00fc333003d06fe1b981be869b0dbc200431785a203720f4c24b0aad00c6528803082ab0ddc5c440878a6e227203acad3089a2b7a005c00b232207a40aa8075010e06b41b8845b1e8a0b4461241378b8a03ec81a88ac810f0c8c25a85510f32288404380fb039a2e5c74582a70e2a284c288903b1455021e25a87991072115419184eb00fa022c5098355054e40540c3876f18622e5c38a8719056a04840b185c50b9e173407e8e87115a1afc21f84410cd212441e1841d0c5e100c01480690a522ebc18b8a2b069a04dc043819081170dbc2df866680fb1884313808a80eb002c0aa81e9232227344f584b1123e01d422d899e80eb138c1ab83d2801701d40f491910a76055448684eb09da158c0d6837108aa01f461686751d26123c8c191550b86002c23681da8ac712d42b187cb1491158e2268ad3147a0aac3d145518f9628f229dc9eb089a27d217bc5cb032909565d582f70ae223d20f4c075088e05542a8856304aa0c8c25a84e1032613cc1aa81e90a762a220f4c323096a13cc3b0868903260d5c27681950a7617140f48a1e8ac7154427080750896111c0aa825515b212d4257c3230a7613ca12ac55109c212ba067c0cf04a9154627080750896111c0aa85632322272c48e857f0946116c14a899d0e2a1544786903b13ad15fe2af83d306ae26722b1d19113dd0b3e30686090b4e196c1678f2f1bb20874034453b8eba1da42c88f9c832712d40c9425f8f561b3c3af86690cd6072c0e684f30c5a17140af80fb04bd05560aa8563232225dc29d845b86e206b4616845b00fb0dc48c5807d05c1157e2af8dee8a7714ec51a444389d6110a29dc4e313c62c1425986191bde465c13587c10c5a171407d815f0a762ba22b1c075088e13ac2b182d112ea253c1de81ef0d862ce44978371170640f43ca456389c201d422385632322278425a81950abf157c8cb456380ea055422384e12322278451984b5032a1f0430c919704d61714573862d01f6057c29dc2bd16da146420e8065013a3cbc03444af896a0bf20f7ce8703dd0bf68cb8def01f612ba0cac4b51bdd06361b580650cc5055603a8155162211348c88b0482ab01d40aa84470896138458584b504d6465c0af80fb0a0905564f1844b13d101d60ca82fd031a055403a84e104ea12d40d98ac080eb05540ca82fd031a13d41e087610ed203ec35f871f0a22158c25a83230a760d54542807501da070409785758322020c08a456384ea06520aac19505fa06344e684e102aa09d44e34195831a06542a4c4e309c228820cac479031a0bf42b184f50eba1d7c3b48e8b0d8a1c7c0e58511032a286c29d83550a92282a2b1c9cd0ff6265c27084f507821d743af87691d161b1438f81cb1cf240a43ce811f00c223ec01a80d707290bf60c68acb09c213d43ae8e8b0396057c2fd862d1dd617141e080fb05fa28741fac1ad232614641e28f45185a015c20f829980be0a6217ec9c909c213d43af86c50ec61cec3b086890eba3a2c0e582fd167221bc543903b15790bf60b0815f09c217ec3168eeb0b8a0f0407d919307660ef456484b315a2225427686750b020fd40be8183010e1964003861d036e460c50e419586ae39e40bf837e831b063417e8195096a164444041e98b7e0b940f4860885fb063417e84e309c228d425a84f70eba3a2c74381cd0cd625dc2afc0fb0b8a0b8217ec4f504df1d742c88d58845737546fa822b045a0bf408a826f0c11116e2eb809300ae180447e42e1835a30b421f82e10786116a045c089011514c60d6853080a7014c059418d8abe063427184e1133e09d44ec855b1e1906362af815509ea1d7474581cb02be1da438f9015078203ec2b18575137216fc1b78eeb0bf613ac2e2862d0a3240d40c6457589ea1d743b4871f202a0af481d8591134e243c1938b991329158e2af84f50ed21c7c27686751e1a03d472c89de8abf11e44f184e11dd617ec27a83c10b8a1d743af80fb01fe3a2c5b681cb08321c1430a812302d21ae4229455b8e2a1c747458713039613dc0af84b1105a27aa2acc11f000d003e357800e8aab0a1c7754551937a2e144f5454f8cea14c68aa91830a8e14c22a4d03b058d14ee25a83231f310df61aa837c8a6b1c7c3714533822e046c08480b88a6330b42e1452f9316172c4b0452781220702291c371233e07147768f44816f3a4c05b449d835a3d12168c075093a13ec27582d089f700ac5958f5c88af464422b449d893a3c1c03a44af8b8a2eaa239c045008611cc5fa449d89f6252449e894306c3138424b42fb8b96))) (q (q (ReplayFast.packedGroup 6 0x2c1b1844d0886138c204828f09e5110e0348452881301a43e0919115e10d8e25a8a4909c61f04279828f15f909d61408d23096a13dc3ae875f1d1631445d186c503960734192816104ea28ac45c8a9709c633a406c800684eb21bc5014205855a3ab20b8c35506a62532087c099023101ee02f807b020e460c47e860109e103a64ca9059133501a603484e1021e0814168848f09ea05c41688eeb06e21e4c07485c508121e52102c10f00d2002c102875d1d0e19ac2e28363088e112c13a89ee86c7043c1b184ed21950d8e08780690886123c034810f0886138427a875d0852138427a875d1d16072c3af86c51d0e0f04168806906c6002a221c2050eba002c3af86c506ea3c5c1258e871d1607340e5805306c7138414083631672348c4c943638cd218b40af87f5132a17944dc83451fee04e40998006840b138400584f5113613cc22384a313de042c0ea410f80d20fec168800b021e111c8c8891c821f138427a8eeb0b8a043c0b8c75f0d8a245459c89108103196c6d0406988861d74034808109da05c433a81ef08f505c604082050eba0b44743866b0b8a3a2c0e680fb06c605c2204c0c916d908163af86c50eba3a1c745806901020b44005828108f2102422581cb039a19ac334815f02c6058407d85c50c5a115c28c8b6d06ca0812087c377021d0bde1bb8f2480d3020403484e108ae13ca034c54f00d2002a138cbd31fa6048a034c75d1d0e19ac2e286690c5a3a2c0e5815f039a03ec759822106ee09c478b82f704a601a22a7cc3b00150a767d885c304a60a7229bc157028a040c0838024833f067c47e452f801613b4290c1ad02160a6c2a74513a2aa43540c6418b835a0dc41bb82bd06a209447c28221043e02740328527012216ec0c544f186ee0a7c8cd821f00bd132e076834c80a70ddc7458e871e2e303c1a08251043e017c02981c680f7017c3138621020e087c03d829e8967144424dca0d20b228c2040c00b010213b41fd867508861d7422fce8b1d0e03d4762812288871384079442384961f92161c2c30051107608584eb22a6071608b8119083e07121fdc00b070f042c2ed8119022e09d48c6918b0613010405c42f99d0e3a2c1bb8f170cd2303c129862d044201a603281c300d22eba17bc75d1d0e3a2c762833683a3042c6674123866e0e6c6bc40818016048c2708375070a0c6c22a823d201a087c0bb8107025e07441e284a3010213cc0418ee484eb042c5d5423d86c63aec79f80b2831f0d8c75d8f3f0166087c0838bf0824709d40c7800b06ea08f41a08d23096a2824225812284eb063c13a800a85c3042c14d427586ea138413a875d0ebe3a2c7438f170d8a072c334834104962d5c59c815f0c5a179454e844b096a048a13ac4e109e613d48c88274847b138478b875d113613cc259841c831f002c0c78375044b042c2ed919b03f7045c08c81c5808203da0c7c375049645e20bac44b0f8d05c661e8794819f112c4b340b5877a07340e580fb02be10fc05a844280eb2ce406f8c0880af028c11e4049888e2542011cf45185a033a005c02300ae258402b8023123e015c011800b131645043d8871323222434835400b8016008c02b807509c624cc1b2866f17e619948c1842312da16d430e8321044a18e42758299232201247ba897f0d761d743cd815f031e13dc1f7865880eb008c02b891f0046015c03a84b50a5e37ba03ac02300ae01d421184f3019710a43ae40758016015c01189330f822fcc4b640578046015c06581710a92464414c807507f6012444041718046002c0658057139a46445698075096617ec27b851309e218b43af815f0d8a1794560845f05322882065c0570046032c4fa914123221ec44f5853b209d032e06584e300ae008c00581712282172c3d88bed0da61c4c0af81cd01f641ac2268453035a13ac22a829902ea0b820b8c4e309d6292422a8365035a44840e2900d16ee467c14c84b5185a3cfc072812f15fa0124816802506421aec08481770322128404183090101032e02b8023019627d48a08e590f6214ec369871303f5032e02b802300160bdc25a861904d618b40af85e515fa1f042af8a4880af002c33784eb06ca23bc8b4866308aa169c2da805700fa00ac31c817101960dcc17c838688a7464451e41fb839a072c27980fb02be07ea20ed191148507ee2518c3482931a7c024403b9ab2367c1428d488047002c011866f06ca00ec25186650cc6169c2da85bb0c4208940158f4501120f0c290860c8077002c011866f007607ec223841d0cde13846f785c50c1618342da82250ade0524427441d93960dcc7168ec9157e1f0450f41fb8016008c27b875d0cde31347a2841d044a0f0c024402380761384011827503f50fee25a84b1139509d6223844b096a27ba0fdc4a307f5008e01d81fb121a13dc3ae802304ea10a614c804884eb13dc3af86c505a21022011c03b03f6243416884e11cb209d427080230533127420f81ad185a0f0c1e28057053109d600984cb198907ee01d84e1001613cc3ae8e8b03f6111c22589ef0c32072c2af862d02be290c2f287c115ed07ee27084f30ebe1cf4275803b00160d940fd81ad2242403424e8275185a100c0a28793083202cc06983b7078a10a421585a711fa11b402b849b1a6e36342a98c7f0ff200fc78541fb89c2002c22981fb04df) (ReplayFast.packedGroup 6 0x1e743e7871501b63a2c0ee426584ca0fec15e913d049e2d5410e806487f70c6c13282bd1c110cd6790833512250f9638a839f9d163a1c0e5912d0cd2057c1c9c23b01b90e3e14c86cc866b108c4da842322420bc64d78501203e00ca16fc36f0cce2ebc62442bb8bde36d210ac2df189101ae1b785c10a82199a019c033057611242c08d9b05e215bc2b685530ad615a46a48d8b000200ec03582150dd618cc39242f186de163c85685c10ccd0aee4f0899d13960ace1ab823080670b84159891d0b02366c2cb8033200e3c7a019c36f0b8200ca159c44912390a86125837707fd099613289c884e33a2c74381cb225a19a40af823b13f1067e3fa8281033d099618f89c684c71d9402f9133004907763fd819f839615640e6419583ba067c0ca84ed0725065613281dd033e01a400584ed0cea03d40ca84e304e228d20cacb35032a3afc131426583ba01a4005839f161907763a981dd00d2002c12d8a7a83bb1d4c034800b072207745224251991a25b20cfc251001601a43a98371096a2ddc57c82650a220c741a987150e2e1c646188e8b1d0e1a242e281cd0cd203ec1598adb054215f40cf8f630cb10ace2789170854303745bb85c501f60a84558862d15f216440c3824505160ad41678a7a833f15f4302819e854316fc0768609022a11f413d4275a0762ac20cac4a9032a2be2132c37107ca2c32128c0690016094413284e3072209c481d8385173909c66468a2a84cb01a4005826509522912132c7cb04a1098e20e8a3484a31d4c005806907222914586800b00d2077625a87c10c3209ac0ee8af8847b2a7c59c8a3284570d540f2c44b055a3bc20c9c2ab1431058619382f0818f031c17b4155864225a2079c25105ed01a627084a9047a0794034800b02aa03cc11581e500d2002c15e836902c2098c1bb81ad1f0a0de427686750a2503ce27080f302aa09c425a84e10c3237bc31685c50326062c1bb829f04ca101a0c9ca8d06aa064a138c4e1202a36ac2574263951a4164571416189c2405424b8ab882ab098c25a84e10c3213cc316875f0d8a05840aa8a0516722962131c4e101e640543e58a14847b079403484e1001612a406e91212076138425a84f31bde1d742e28e8704c608f478f87cb1445098e8a087cb149908f63e58a048457138438e871309e6226c81340f38e3a1c4c07941e580d2138400584a903ca037427087cb032628b41aa912115310516076836d02890796270819586a6064a065c94f167224ba034c0690195058e00580dc82c32a3459c8a228197138400584a901b901a60658069001613840b084a9089613842fd889b1cb20f04775862d0eba2b3407d85c51d16072c0af8d4114dd05862548b148197032c034800b02c6226c3ae8e8b1d0e065427091210952226c3af873d0eba3a1c745844b09c239644508a8d039a19a40e585ab00c218b40af81610bca1e4c1db8ac301a610ac20d81010d460bbc0f28d3482c74484270800b02c6409c279875d1d163a1c0cacc0f043e08f20b1c4e100161e4c06984a9120a2ae45719027048a1864135919709e637bc316815f02c2058c07e875f0b9a173c14385e50dea2c041ac8f3504c6185c18340cb801601a427084a909c206540658b150546112c44d8e5915460aec3ae4195896a1384279875f0d8a1d747438e8b06ca072c334815f0c5a1794159844b1cb206546918f31174609c450241959586211c51141458eca071c0a2818f00be2074068418f8212026408a4069801601a40ca818f096a09d427084f30eba3a1c7458335181e095c10c8c5103160cda0cac4e10016231425a84f30ebe1d74743806909522b348cb85910cd219ac07d82890b8a0a2c21f9035032a2a8c005822b15d605643128baf0c563e5a115c3710c5a2b340d683211e6a0ad4537822b059e111c2c68b06832b03b427084f30eba3a1c8cb866b01f6171408a843f1ff61e1a087c109021d01a603484e100160e3c065837509c212d40ca919706ca19bc2e280fb053e0a84110825301250e3e03484e1001630ec25a84f30eba1d7c3628b3909c212a419a427589c212a2138c4e116ae2ce41928a98819712a451b406989c2002c03484b50ea613cc3ae8e87146e288c8cb866b0cde0d9407d85c51b96300c42740698016138425a84f30ebe1b1459c87c10ea601a454c8bf3154501a62df8f07071d002e0348271123e0fec1388069001627d406589e302160a6c13a89bf0ab64162138c44305a209c40d6852288bf10a438a445780a61c52229c0d30a4d110e06584430a5e09c2221c00b04e201ee8b8879301ca01ea138c27100d224cc3e580cb04e201a44bb441d96ae2ba2204c44d16090e161aa8357142509c6065838509da19d4005806904e2102438a875d01e6138c51a80f50965102600580cb09da0e1433a845e84e30ddc1258f2104e10e161c2841d00150be67438e8b181e314417c9186870b002c1b1c34d18ee16fc07580318216176c21f8fe700620a7a065c0cb00d20d8c4cf825b135d0d8e03480cb0016153c407828109c609d434c84f5078226fc3ae875f06ba3a2c36281b90376072c01a855884eb01a48c8853a8197153c13a8363096a0e1406584f6870b4644486436380160dd40858275070a45c418d84b5025e0464041819100a61aea147c1910106046213ac00b00d209d42a784b500d2)) (q (ReplayFast.packedGroup 6 0x292a089c2c906e239ec3c983b701e2026c089831f06fa1c5474388e482270a9c1a9831f049900a60148b0f164e00cc0898ab32242291c1ab823105c22b72089c35504622b741758a7c81df03b41b681c7027a03bc3a2811301a204fe0848024818f0af40a94029805229c40148033018e029c0148033162e2b3c063867522821ebc34586f90f561b142e59121147213941b7813f16123d44132413f865e02ac09f811906720d6c07d829104222bb209fc10f0236034c02e81bd02d60efa063c13f159e39f41388b17154a16ac055867500560ddc197821918c2469411c8545053a337c663804b004a083c76c80c6827f2a9458b85ab1cfa28e4138835d0de500a60198029150604fc170821a866b042c47f421b843604fa126ce951501086e890841c827f2a0c73e8423140d00a60198029014e04fc55d8e7d05fe293a09fc2810cea39f46b3813f055a110c18f8303153507a655b86f7149500a601980ab03d2448422983570052242c572822303c60acc6348b0301a604bc126402981560cd4221831b063e2b141f9821b043a00a2229ca4f066a28920f4ce7d03d1110e1ab879d0e2e43d41ff4423840a296a20eca0706ae08c453143ff86ae13943ce8bb90ede219c38a80db023e3a2c1fdc00703990bae19787e506960c4209fca1720b20b8c38a4029865e0dbc0fb82bd16aa0bac311813f00510fce01c913d0e2a3c3456243358b960aac1189141193a0ce41ab83530f5e0c6c51786f918be44f20f4c1e905f22aec1348a4e85f32f0c11841e9951e09a451240a7843231840f4832f014d0bd604a8024814f041c08180a700490bce5da8ac485e32ed451742e9865e3382126c1f70666145a068c24d01a10b7607a8b0284e32a9406f8a3883af075c0ec870a84d309a4567820515c909a637b8b85162d099e02e906102350986896863309561eb4344826084cb11242c085f8847745041a9831f0475091e0849184847714d43d942238d861b142c88ba4833f1e7443387151d163a1c074d12d04c9024e1a08092806703a48a7803281d3067c07441e781be300459c41618f92079a074c9f30066248c0b080e913ce132c1a689a301a60acc3618e8b0d1e0a6a0c5cb7b0cd105864e180e902c2268c59c86c31d0e0be4611416193ce270c1aa816113ba0c0c0c58b950fc105864f38c8d1e1a115c4fb40e993a203a44e185bf13ce207c0b089a303c627740f385910d8626cc5df82b283cf0d5c6af8d590702109438b86c50565078e272831f191a3c343e788670e2a036c06b8e8b04c905860ed80ed11fa04bc13d861d03c60ba44ee8353063e3c3475482dc81d327444f382a71d5a058480a4033806603a40cfc3651e0a26ca074c033124600cc4f980e9033d07761568d66833f27ec4f3819f138627ec4f382e113a20aac6b3419f855a416475681618e2a268c7438429184503a6019867481530af41794033a2be00cc05489c501d2274c4f4901504e21c52074c0a913d209c438a8f0d13be0c0c4da40a981d202a44dd89c913c616ac88b8ef5089213144f040a981d202a44e689bf023b058480a40a981d204744db80a9055607744ca40a981d2047448a89b70f26039464e80a9063e169c5d789b88153172c64e8bed063e13740af89a71372112405489bd012e086c0848b4e823b03a408e8355055a3ab41188996823b03a41aa82ad0b561e4c06988d307021c5438d8e870d1644b42fe89cf097e272a074c0e9123603a44f189bb023a266c59c86c31d163a1c08581cb0cd619a40af85c50c5a35044d5411d93561e4c072917116b2017a074c0e9023a26fc82c87151d163a1c0e5912d0cd2057c11d89f0823b0474111811d033e0f940f3419f8b56416438a87171d163a1c37a81cb039a19ac334815f01f6171431683771d66350410f8f1718a2466c121833708a609a208ec37122e21e4c072811d055a269c0cf87151e1a26e45ac8090833f3a2c74381cb039a19ac334815f01f61714316819e823b047482c81e79e1a26e418189a6823b034c0d682810e2a1c5c7458e870dea072c0e6912d0cd619a40af806101f617142e385c90c5a18bc0cf85ab04d2099c0eb8243048e040435186a706620bd40f38169023a02cc5ac82f71351067e6a089a681d3067c4df82ad01d2067c1c289bf055a0e0438a8e8709d2042c33585c5038a1102159c4e5205103a61f280e8833f0acc1568995134e067c78683031371067e1ab87150e2e3a2c362819e856703a438a87170e363a2c74386c50d1644b41598357033d0ace4ca89a10b5607bc2fe899c833f139459c8c69037600d40cf40e99e1203a2111c2ad122900ce0198223136909960e581cd023e03fc1cb4223844600cc890891284470bc4019c335006627d411191211249088e4f489d3134a1394492850106ae088c1c0837f1e1a164418d89df0d8640ac1f942238e2a1c5c74586c5039a46248144033866a00cc4e682232242247a111c9e30556267c0eec3570445058644c871480670cd428081dd0066448448d403383ba00cc4cd84e513920dbc8a0891b0f561ec405786c50da6073407d811501a606dc1a2812f02c227520eec1dd2242245c64e831b063e2de448c41dd83ba245c159891083bb00cc05781dd0636099415585cb228208c43d7833906ae0d4c37c828d13320846108913c83bb32744cb84e510ce) (q (ReplayFast.packedGroup 6 0x1dc5878023029e28e40b2817b16721b0c74586fb162601d41c38ace80eb01dc0a7805314722c3c59c86c306ba09145d785a70b2201d20b2c165006501de03b8165976a014a03bc03300ee053c1aa819f02ee2e541bf87170d8a05920bbc32302ed067e56e8a25064610520a7cb7700a504762ed843880ef008c029803306aa0b2412282a701ea2ebc2d386010c0a01dc0f18d611aba1c5438b85cf0b9a14b438590f50c260c2c3cb861e81370dac5d84077854e0dea029c053081a01dc029817b154a026c559407780a6008c03b811d0cde440c536411d80ee2bb4029817b01362bea03bc053081a047403b8acf00a60ddc0118e7d0449047618f807700a639f40bd811d013605dc53e407780a639f40a7831f14e202ac18d824702363e4c07d80c501ee01dc025804d0356068412084c902be3d8458481cf17ce1b3c1658f34829f014c73e814f14e20cbc055819f048e3e4c8be810501ee01dc02581ab0342090411c84c91ec20c345848e1f1c4e0f5c64b419f8c5a18cc6278b12829f0df438a817b080a053a0b4d16f0f39053e04d82a7167e2c8a08ecacf029e2b72029c023118a05a408e81c500a62a6c1a989c3063a067a0e2c355023a014c5ca819f866e0c1208ec11d02d3014c538411d823a014c5ca8168823b014c19b8b950046067c22d811c833f0d541bf87151d0e3a2c01c81cd0cd61a7c07d85c5087d05de10c8bc30fc1014e01181d11ba6014c0b4c169154a2bb44f38a39026a05dc0c38b39161d061e36186c71d1607bc35f81cd161203ec25b828e82ef2bb451c81350da22c4a0b4c03302d205dc5478a25082a2b720bbc177153628bc1538dce82ef3c3438b86c502ee285c09a8c69156505de78687151d160a9c5e08f45083e1a3c0fd416982d22b146468ae082d304741538169111a052a08eca9b191a2ada029cdd30046014c4f3875308b62c4a029c0230066014c5628c8d08b62b82029c0230ea6014c22d8ab680a71d4c153835506fa061c5cb8c310e2a0ad42e2828b1d0e19a4316845b01f60df438b82a7048a2bfc167843f0b1a1e2c0f984cd1ab5008e0118a83004604740298b16812702bc08c4023804610340bd80288047008c049811d1d0a2a92049c9c3012604745528d2314b5024e54d8a8f0b96047455283650ea60c848a08bed156e1eb43d787b102be1a2434586d3039a03ec2828aad0b0212dc32c861d0cce2acc2d3826480a70d94782402381263a1404980530046348c0198a7d03ba16ac015810b038a3d120b2ca7d1672281a011c09300a600cc0b2837306ca05dc7828a7d06b216ac015802306a20ad479d8a2509ca2ce419082d90d861b2414a870b0d1612ec12c85fd15ad05de57d8ac50dee28ba0b2c1d90b962fb40b281e91645014e049825b22e21e4c01980e5033e077453e85ab00be14dc029821f02ee1e4414f85c504ca20b453b41e39ac6196c6af41dd8ea62a020cfc0930f260394019917104b6017c0cf817714c6067c154882d0b2e43046ae419f833e07663a98ae0833f172c5f681651501024e5d9811d03b2067c51c867502462f4c0ee87e5185a042c2ef809283bb09a458741d993ce1d4c589411d83b2047459341d9823a2acc1568a52838f12ac17341c38c46070a0dec31f14d906a612290150d0e30e20b4ca2f0352292a08ec3790cea05a416e83790052047414081bd11061d4c19183ff156e148450b41bd823a0de433a81690052081482c87151d161bec0de8521145e0c0c50341bd86ee2bfc525836b057a06f208ec3790cea05a407a8ac5023a2a6a0dec1ad1f0a144a0b4c379005206940b4837706a60de4014831d0cea0dfc38b8707037a06b41b891552306188486a861d0a8e20dc15a8f4a837b293c0ee8a1683530e9c37d416986f200a40b481a589ca2f6a0b4c379005214ac1bc8169144a067c570416986a60de40b4819f05f2293a0cfc6750a6105a61188b2881e300a404d80f102d200cc179835706de16fc11182b301a609f481d835704460acc06d80d701a6067c57f8a6d0c6602ac55a910e83472dbc12786230fb9067e1a3834b02e61394460819f063629b418780ab034a08742844169a24240ec51740f1806600a404d816901e105ae0458627093105a6272835306de16fc18f87cf06fe219c3b780d301ae036c38a813304fa3a2c12181cd0e1601840ec82ef0d6632340b440f1a24203c450341538c5a313a078c0ab065e03c40b984bd035103c619780ab22420c7c5258633225a1eb4344808b0c3a194c32a857d094612ac0d58a4108de105a04dc0330052026c078815305fe2a6c1818a5a82a703c4140815311060c7c1ff415381e204f618f841481e303c417880f1059204f45258173140e02ac1978219234a068411c8589077104f618f8633225a1eb4503868901562dfc8d28a410afa3b5a078c3711cf61e4c0788095020e046204dc09b0066053c562836b057a0ca4750813d14c5053e547831f1cfa1054512411380ee068a04dc0330136044c5c28a9b06d60af41ab84e50446296c0dd80ab029e034c08a80fb0212041488780250c662e3455b413da2fa3e4c08283888227044c44181e282270a9c18f888c813700cc089803305e23a841b88e7b0f260edc078809b14d9044e1648113142e0dc473d8793076e03c404d8a5a8227044c1538353063e0df474a8715080a) (ReplayFast.packedGroup 6 0x8ae279875f0ed21b1438f828b02de3c340d1c0f303462a720b7c16f04550a2e27987690e3e1d7c362826b232e05ec82c827d9e1a003a13ac4bd038908a66468a2283a305ec8cb826b09e601843af87690d8a1c7c82c800f06a605bc7778e7920520aac09c8133018221ac0e841bb991a28520a4c3530eba1da4745871f039605241c0400f80c203cc24d88711cf240a401a811f0276030400741a99d163a1c11481ca81ab0d5c2719015054e088c38a8b9f03763a2c74381d7027204cc06a81cb039a19a423f80ff072a3ef2091c2a7024610940d4422b81e628c4515822b141909c6188834b0aad09a63ae87691d161c7c0e58c1d0293057c0a4416f86a63bbc279826b0ed2057c38f814982920ba40b789fc84cb115425e84871e8909664b68c8d12ed093e646894e849b24b4646892e8493284c51082a7167d068e82c8b3915f905260a481a282474054343812283fb12c4279416fa0b22822081c333057a0864630816f03fa00940818b74809313d40ea8048831b45542da818c844b041c551421d89c60ab482c8b9f0e2a1c5c74586c5039607346748061023e036406a813b02021a8435541f387f6072a079cbb500d1032e0d880f28143032c4bb406980d20b24050807f032b0b24050806909f60a5a0b0c0011a3a120c6c54069801605846d581f3032a0b240508bf300d22ddc253800b13e20bfc4d0416196ee0582034c06913c9086e1bb821f080d083e110840683e73a141634161832a064c27981950eba1d7c74386c5225a002c0f881611341073e27186ed13fd064e27184e1133d05de0228fc081e30d7427181b8814300240ca810709c613845bb899e80d306ac4f140099d0a002201cc0a105e900260bb82c702d607cc0048bb500d22ddc4d08b8520762702004c177058e07cc10784e101ba3a8451b81930eba1d7c74586c5039a2ce407d8aa301e2002434f83290071064e06e84f30326073c07a420f80d227920f9c17701ba0b1c0b58b0d04ea07cc5228357072207c41538eef096203d40e78b1883e73a840f8c19513e107be2588a3283d3396422581e3870a08c20eec19513c907660bd8194838b115427583bd015a103c1d7816d083e041421e41bd889610220bbc8af001505ae0b581dd20a205da0b5c1c5157a07740ec88912242286c271835702d6129c818919704d61d7c0b386c5037606f40dc416b838a07740bb8ac3097a11540b98ac103c605ac56341e382ee12f41fb889a83bb07140ee8a1b150a138c08381c502ee2b0c25e8ac116720a5436141dd9cfa05da0ecc1c512b5033e067896083a30d240f841cf815a0aba063c1f7018d07165da8176836b129c5664177836a05da0dec035000d06d60ca8b77132e138c083800b139d06ae27081068347282c1568a268343277c0348afc833f041c4ed4193894e3fca0baca3b141e05d451a418789c6041a0c1c48f123d05de0ca89c682cb12c433e4161967227020a5c0a302350526153819282470d541538c06820f0e0c81840c3832a244205ecd9d07ae364204ccd9d1b660f846c14029814a0264012402380523a14011407f85360a5c08380168047008c07a8028804719d4014903b004500c631e8000805300a417080228053008c0188373005219bc76f402980620dcc0119121005202f457d8ac5160628bc3a985cb09ca2bfc5f6866b02be1eac3d687af0f621b1439c86890d161b4c0e680fb0a0a2bd425b858108920994536832b00fe18b432b817f03060e940db407f89d60dbc7ba8313062a0f0c03f82c5058502f6014832100464484014812306b604d40618b2715ba02f48a085cb0f561eb43d88bed0d8a1afc369815f036a073441680d301f62c6c25b85748187008c0189121024600a4272825702962d5c3618e871d160dcc0e5866b039a19a40af862d01860ad45d4831906560522061c55d16ae1b1c384868d026a0d6c16c82db0676074c29c8611018616741448248829713945ab86c31d0e3a2c37d8ae122822ca2091c02900460dbc5238a4f144a1d4c2e58a4b22822fb43d687af0f62057c344868b0da6073407d8505148212dc2c082650cb2169c79140bd8da22c8a018c02300620d8c0188023005205ec1b7829b0206041c33a801702460a8402e84d500490236085808d053d014e2b6843e809f170431388fc806300a40bd8dd300622bb4587805314720d6c09a84e51f0e06e40c38b128063008c05e85bf0052013c018814b145e2bec0b08206829700a4011814b0f9214420a5c17b1ba6354c03b8336809f008c2df80ed03820b9413d804f00ee4202018c03115b902f601480bd162e2b3c5768b0f22821eac36280531ed628e205ec17b1ba602f40a58c9d15ba110c512414b964e2c0c0d28a4e817b05ec6e980bd193a2b140ec845f1e1902f65818f0d191a1c542148b28806328940d28ac48053008c014836f006602f40118029207600c2078c43f0116174c2eb8064801316fc00480ab0666068c2564031804600a42df80f118ee0d34025803081e30594538802302ca00cc89081bd01e2291c0b4815302950596011802900ef16fc0a7808b0c4e01da0a7c621011501de04f80890b0d00a6011836f005216840194075815a046a029d1210047014c0118bf300ea2a94029816506462acc5bb8a17040e1f3c38a80d31d161a3c08b407580a601d45f9802280eb))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc0d18353063e028413b8a4d096209d4521416782de0d4c0b3822b046228820b3c2e100190406030848102ce18d4382841b02021a8c340833105de1bc41d181eb059a14f20b7c17114622924270816f020e00220b8c17103020d840b5418182e2138422583c101f60a6c0064171976a28aa0b7c07f001901d603a810f00b9059600581dc829b0d2c10a4143830600ca09ec00b03e104ee0ec819280130b2400440d181ce0342090c5971b1d047e5f78a2c80b7016c69a400d881a003208ecaf102d60d8457b41158706094406cc4e120610286253884880930d5480a83d303521c5200dc3e31951003673e800d01f6006c02480a118a61b0a024c00d01f60124271801b039a1b3c36283c101e22ce42238225232208f2024c01b125e036400dc01b001a03ec0e684e3232e0d5c0ef401b801a03ec079801b039a3a2c38a80491251006e00680fb003501261aa837f063e24b200dc1cd1d161c54079810b00363c34506401ba02a3c340b5400d801a006c02484e301421b0c3628e870ebe13cc25184cf225a075406e40d5820e0372024c01b001a24ba00dc01b09c6003407980d5129a053427984a312a6012412780dc81ab0454006801b01e6047c1ab84e301aa047459c8fa70302250a08fc4e312da2ce408ec6c30d8a3a2c743875f04be072c33484f308fe037208ac01b001a0d5c08a89590462252c08e893a822b05ec079811501aa3c3c1568949023b0cbc13840d586ae138c7778b9f070203540e8411586ae25cc118821c8037003449980f302e2006c2238931049a037426181d48037104c27a81e30eba24ac1718926801b0034079801b01b2138c0788115044a12f422a81c507fa2a7c1e183c504ca111c2588c40822b138c1ae8b390d861b147458e8703ae1d7c12f81cd039619a433584f3036a03fc07e855d05121734143847f0e16079c57582b7023903c60838b0d097a071414a8b050eba07f206cca3509c2041c51b84bd038a0a540f7872a801f03f42ae85cd060d003600d800f001a02b426481c501b213840788357023e088c08a411f82d604f46468a8c81e313240e280f301e2047c0dd8a0c823f13841aa82a7048a40547788eef0e2a048c7458e8703a6072c0e6806101fa19a4335870b0aba11fc2e681210c2e0c1c51640d9899207141e485e302f603cc1c2814309c605941e980d9094e2ac206cc4e3054e40544878b9f0e2a1c5c2278e8b0d8a1d0c0e590290d5a047c06c80d5027505960b58c8d15b5050e0b28a2a801b006c0a1816f039e2e141ab84e1044640a4069800d03c6111c52a41cf82d604f45448447105504f609e816a82df13840b781cf06a607a415390151de23bbc38a84a7088e128c14a8a3e83d3073c1a984e11422111c0f1c3c10aaa3bc20e7c4e101e628a4506844706aa0a9c778416f89c2287c22385fb0c5a313c078414381e60e140b784e302860f4c0ba80d5202505d62588af0828705ac0a18ad282df03cc5098a211456405438a8e870cd218b462781658492291208ec2b9060d006e00788ff023a176c0fd843f0036107c2bd8fe882870c7c0b240f1845205aa007c00f01e228ec5538b1109c62ce4362875f09e613d425181e881e3050c007816f01e205d45508361150d05d625184e305462b2c72c81bd038a073a078c4e305f603c4543416f82ea2872078c4e309e60bec07840b7a06a02dc3d44143801e050c271816f0946078c5538b1116721b143af84f503d3111c58581c5094e2c520f1c16f0286003c25184e303c62a84225889b0bf61d747458295039611fc55141e389c60a0415180f109ea06f48c881cf894e2c32078c75d1d16072c3af86c509c60d740788ce901b2073a0b7c00f0286138c279875f0d8a1d7414080f303c605bc54941e38ebe1b143ae8e8b09c60a041ae80f119d200d40e581cf823e05220b9c4d309b6023a0b7c35b068a3fdc09c813302933a2c0eb81f28287003c51d8a3511361d7474581cb02be0ba44ff400f82de003c0a1814902e62a441ab84e3044640a4069800d14b905ce0b7800f0286052407984a302e62b7c59c86c31d163a1c14a81cb0cd211fc5714173970a035457e4149944e286480a87151d16072c74384a3052a19a423f8a4c8287003c0b784a3029205cc25384b1039e2aa40a18a8882e705bc007814906ae138c25182ad040a243c22684a702e609541188ada82e707a4569414981e60524506823b1415052682c871506aa128c2538231052a288a007c16f001e05240f184a7157205cc1748a5c83c7129c2518269096207140f1426985fe2c920f1c2ff16390526007816f09462864524826909c213d42238a43038a129c526400f82de05ec0a484e303c6003c0f184a3094e12c40e78aa90457053444d41cf815a071455884e31136073c3af400f81e62a5c225889b07821d743af87691d161b1438f800f0395078e1ab84e3050205ec10e82ad20b22e7c0e8c7150e2e04e40998e8b0d8a072c0e6902921ea001a0a4c0f303a2284c50681491135074625190590e3a1c4c44d84a7148a071480141cf8d8a0456815811482df073c0e8816f09c6068e2708a4882df05bc279867d0ebe1da4362871f063e068a0e8c1d109c2078c2a441d182f6465c0b784f304d607443af8769040a1b1438f827c839f08ac27184e11492284c82c87151d16072c0af82e9039d) (ReplayFast.packedGroup 6 0xd9c06340f38646008c00440f18f523ce481a40ef993e32b41e58ca681db0f8c1e88de681d3100426885ef0bee39c2073c33f17c100ce1bb8639041d001e003803281b7001c33c40d9800e1f7a06bc00712c903560038990819f001c4c440c3800e2c7a060c007161102d60038956815b001c55940a7800e2902050c007126d027e00389468117001c4914089800e2c9a03fc007130501f6003807f13be2c0c3a9807c80ff001c88d8b0280fb3d5c580407b8c5602b203bc0c502223b9a03ac073078d01263c5803588621222011c0070045009e003911b0045003e003897b12ae0a9c4b2400d800e25c418f897a8017001c4b8400992f6001e0798009001601242718107000d002e00581d9001d002e004800d0016129c0b1400d8016129c003400b8012002c271835b09e61d7c36283451fee00d409984f30eba009c14081488017003400580c2801b009c0068049130a003401384e30e461d7c362834501a60d343ae824b06de0ddc27686750cc61994310838d04423a32024c027001a2614003824d00170764004800b001e459c276800d000e3b1c3ae87eb01b225b2005c0090592009c00580dd0092083400680768093002c06e804922ce050c3f4404980160374646897d12ee112c3f44007801a001c18b4027801201ec024802700ea01dc03dc00b01b901de0ec81ab123d01d60069167062e40ec03a84e104b101d60068107062d009e079802680d3127406e40498826041a013c00b01ba009c06787e8804f009c0ec892506c2247a013c0270092459c209404980160352013c00b01ba04544be897706c22572005c00b05a20032007c19512310026013800f000e002c0ec8009027a27e444d875d1d163a1c6078219136100260038009004e0764691810709c226ba013c00f000e01f400780070016041c31984a70282443c1d980fb00021d9c21f400f800e0764007800b001219bc1b28dcb1361003e00380090cde0dcc764808a8013001c0ec800f000e01a400581d90012276464689f0801300240038069001607642708049033e1384003800b03b20d4c01389f9113607943ae8ba31381009e1a984e1004e13843ec40278352009c13b4049801201ec270800700d2002c0ec819f000e002c0ec81ab01ae2682004c09f000e01a40ec800900fe01244e689d9047627d2024c00700fa01a40ec84e100ea0d8402481a1138a0d4c07681db01a2078c223805f031e27ba03ac4e1000e01f40ec816b0ff6274c1a9844b113607941e08ef11dd617ec3ae875f0ec617a42e385c90bda3a2c0d481cb020209da004c00703b20024007c9e303560592004c09f000e01a400581d90012273c4ed813d102e0d4c27081e3088e27b40a289c1202a091409187151d163a1c38581cb039a19a433582b9056e01840074009800e01a40ec8009191a2762004c09f000e002c0ec84e10012012403b8075011101de27680ed0b7e0b940ed827b00ee4362004c00700160764004816a813f001c034800b03b2027c4f289a113b6035c09e409f800e022e09d8106811301a40b58049137101fe4f189c906c227a203ec00b03b2273c4fc8361027901d664689c08013273c64689c8800f01f419a800d20a201fc03e8075001a13b433a800702d60224004808b04ea2baa045c4e306ae0f4c11881df16020dbc05a400780fe0224003807d0116027c1b0807509c603c204fc2751629022e8c88acc800f01d41ad817b1e1a0c7c0c087150e2e1dbc36280068113061c03a407f80fa00342df814f0116189c04f808917f501f6006905100fa0284073807f001a01d41258377014e2e8c5ee80c10e2a088410f844b002e436c5828f0d15e101fe006807500fe036a073c00d20a2028403e807509c6041c00480db09c6041c004811d06b6039c72c82310379039e5648ad3063e110a06dcb0b15ee035c58e40c189c6135a050c0a1096201d4271800d052613ca056c475080611c2050c0e900fa01d4271817b096213cc3ae875f1d0e1b141359197225a0024003816b01ce0bec57740079d0e3a2c271835b068a3fdc0eb80c1006a04cc003407d801a0d8c0069051015a01d400684e3020e002403e807714d101f600684e3020e0284251807d063e035c0b48153163101f6583807708aa022c0b883fd00fa0d3c21a40d789c6041c1ab831f1e1a2ee4433876f1bee09dc38a80d701b604cc0308fbd03ae0e52056c00d06c602b4074d0510019039e0b584e306ae078c1e98447094a00240ba40ad815a12c40b5807509c613cc083875d001216443d1840515d502b603a84b101430d6c271817b09e61d743af8e8b1d0e1b141a28ff7006a04cc0e681cb21ea0304003c0e9000d01d600680ef02de0034056811b01d6039c03a816d11fe03ec0508bef14890286270816f001a0284056811b01d6039c03a816d021e0d8c47f80fb023e414451b912d0f621b4c0e4815f0225047e0c1919702ce047a0c1c35303030c7c6fb41138992044a0b7c00d014205bc03b8a0082df0034050816f00ee280a0b7c00d01420d8c0b7844709c2003425884ef0eba147c74386690c5a41446278a3682df111c0b7844709c212c413741718b7e0b7a0b7c16b200206ca050c00d20a2028209fc0d1027d05b622e816c82cf129c00440a1801a3b3c0508a3b02de059c50e416f801a28d4149889a82cf0d8451a40a182ce)) (q (ReplayFast.packedGroup 6 0x2cfc06e814f22e1013e0278765035a03740348455053230b4275841f085a12841d582628137003412d809e810311dc0ae885a804f35ac6b683d51ae1007e040801f004e0302040d15f019d01fe09a811e80f702046ce4027804e2c1201bc4c7000d007e03d807f128201fc01b895f193a08c411d896b06460d5c1aa82bd000e026c00f8950806f3c841bb83030432036401b87151d163a1c74681cb0cd20d2c5ea40d986360c7c1588a9480ff01ec03f80d901be03d45548145063e29541818a9481eb0b8406fc07b00fe0d5c11880d90bc62b4c544814506360c8c18f8a5f000e2afc05582bd03ee2dbc101817481b3036403d90590e2a3a1c8968e8b00fe08140678b1909d2073409b866a81b301ec82c87151d0e44b403f8205019e12e458c407f819e01fc0b740c389fa001a03fc0cf013645c403f84b91dea033a03fd12100f60de40ac80c306aa41645ce87150e2e2c6474580fc80f701ec8a780ce80f7033c03d89ef0ea6457203dc0cf223a2c84646813a806f0dfc78683551529009e03f803722be01ec01382c90186448404d911b000e1d4c0d28b06804f00dc03f915f00f6009c5738b070ea602865da8006804f00dc03f80f50136457c03d85010cda009c5da800716620c8c0a28b20804f026c1ab80270142001a03dc4e708aa12e445686c30e2a036403d80df013603d68908b771529037e1038c690f3a001c097831b169501ee54f8ae706de01ea06cc4b908aa139c456871508f23c3406c40c3953e2a546468aaa80ff030c03f916b000e041c3a980dc818701fc01b839f0e2a030c1cf86c312a225ac4ba8941029204bc0ac8c690135030e7868974806f00dc03f8023006f03d438b86cf0f56030c04d84e501be03fc0e5815f225a19a4316803722be2c1c7868e33202a2bcc0038ad5020629d207fc0f50d9e072c0af87ab225a03fa061c0f50d9e1eac061810081ff0e4c33440f58d8a2ce404d80ff1d161c5409c8b771cfa001c099875301ea008a0a9d15f004504e609c807e829f055c034829909d6107c2168b68827303fc3628b3901361b4c3d8912d0cd20374316838e82670d54751837e81ff03f43628b39013603fc03f810181fe072c0af8e7d000e1bec06e84e709720a6489140ff8396057c01187f316ee39f403e89ef06420d6437d8b2109ce12e401b82270c5a062c58540fd8d8a2ce404d80c30f661c7c82c80cf1cfa001c3a980f5a2be03667ab8b06819f008c03f40c38396057c0e680fb228219ac334912d0b8a18b406783f50185033e01b8ad5165e3aca053c33f067a395a050cb9d15e5026e05380cf0ce228cc04d80d9145232347868a3f0e2a130405040d98136029c067866d148619c4519832914020c0c50f91410462172c15587af06720d5449886f9051a284405582108137029c067866d148619c4519899d0646327450f809b0e2a3a2c74381cd039619ac33480fb02be17143168d411401026e05380cf0cda290c3388a330646327450f85110135033e05380cf146645ac4ce80d90ea628fa06cd101014d033e07a80a7145232348808a3e81432dc4053409b94520c0c50040619cc60ec2006c00d00c20d946e5809e801b028404d80dd001a1b2c004409b801a002405083570ede057c0b4862d00c203d400584eb1ed2054c04540618136028407f806100161fac06b810100110186050809b001a00241ab837f0e2e1b1438a8e871d16036407f80d7225a072c0e6806101fa04cc63480ce81ff028404d800d00120d5c058c37f0e2a0b8c04f409b8136035c691809e8137028404d800b0cde060c8a085cb0f561eb43d88bd717da1b1434486d301fe03f40af814f0df6022c1968139025e064c03f84c9034e02c404f41938c66098416a81c6827345043d586c506b604e20a7c0a106b603640998139829e06e2099c139026604d41cb409b813619bc06a409b8142178c15e832505020dcc2e581e117da1bd40af830f062615e45d7809b06022f3a04dc32506be0af45d780f50c5606fc176824304da02d41ae82a90135063e0318e9b02c9061e190807c8307008c06a418186ca199a0bfc2370b2d05ee6cf8d9307ae32120bac241228608e20b8c50f0e8105be88d800682db008c1ba905e82d7382c2f38e0c82cf011408d41658ac23f520b1ce5b1ca60f847184153826a0c74433814f89ca033a0a4c32721f502a631580a8828b327422140a986ce02a20a1cd1f0286320a063caaf018d050e0be8d0682831314766413d8a9a199a08ec11d1499047e19086d08113022409e811f000e1d4c25c8b24827b3bd4044413b976a01f208fc08901aa047488e8b24823b1d4c08ac027000d035608e892501aa45ac08e8925022a03544be8353023e24e418f8c8d0ede05a406e815f0c5a139c7b4411f823a39f4492411d822a047c08e897d063a04ec36880dc8277035425c80d509ce04744be811518323c32091c3770751047608e80dd022a0c84368811f825e04d48b88938823b041c06a411580fa04544be80d50ce203d208ac949022a256403e82bd064e18ac5aa4115822a24e403e89490606259c5c2898a822b01f431580d500fa3a84492875303da0372089c001021f18cc06e41078ce24402079cd291c4205fc68a40c797222ccc0be8ba6801b03cc045800d16ee0024050809f06360c0c06b80c7020302d45c280ce818f) (ReplayFast.packedGroup 6 0x30e05e8c8280ff150403f80c320ca0022061c02300fe02ce2a0906480ff01a42c5800d00fe25dc2a1853f0a8201ac81f895312da0ab459f852501b901fe29f858b001a150403f80b3000a199c550834105521f9456540b3855a0014056407f8a7e150c274858b001a1504059903f04fe2ba451a84fd000e01fc2928b0c8167150c274858b01860c8c6a98d55046e02f463a40838776159c647809b1bc5017e8a780b3162a1e4c072917100be448455c8b7700fa0d640848082816719c41ec40838232020c08b8b7709d23bd427e84a3076a001c360812f0ede30c473d815f0b8a0cfc831843f00e602ca076c0bd1b0103ae04d80bd1ca103a603e85ab15d1035e06b8e531962026c71e403f9a6a3ba401f8c9a81af035c71880a91941035e05e80d681cf02c463e406187f211ac03083c6819f033c63e40e19cbe393c6eb8d2a813302640708d810126363a070c0b7014a35ea04ccd8b1afa02646cd40df80f200f206dc33d1f3d036671f8e55013632ca067cd9b019e35f206bcca9012632c2056c0ad01ae001a056d11b0159035e3a98ab11eae02b202ac05501a9034e023806081a305c4807401f87ce007a067c3e9003d030625b801e817b0f8c00f40b787c2007a042c085003d02d61f6801e81630f7400f40af87b6007a054c3d7003d02961ea801e81370f4400f4099879e007a04ac3cd003d024e1e5801e81170fc400f406387de007a02ec3eb003d01562c0801e80a7180c17e405180c60592027c3df003d010e07484d102d613442f585f11c1d00f62b68035806a0f1a014c32302a9009e19189768037028c04b8024802f011c045400f830a13fc6934005800a03ac0a5800501d6006c00780232296457c1cd8201002d006e007831b000a008c075914b22be11cc1cd400f800a03ac00780430235003e00280eb001e011c08d400f80460dbc00280eb2262457c8a5801b04f6039c02a80a5001e0cdc0bb865b0a01006e0758166801f007c2cb800e802f005c02880a8802f056c02a400f9ad235b41f08d70801b112400f4005801e045c09f8023001e3d7404d84e922be034489091311dea140408d84a30106006c32d8029025e006409481270336137c21a800708660034002831b03221af4362804f002e02d401e40178162009c00b85eb0bee3582027c40b02fd001608d8257009e33046b48d6d1aa635ac6ba85ef0009013e77a819b000e0424027901f1f7e2d540c3404f9dea0424274804f1ea63efa027c0af003e009c05890cf0629009e06085f70a39003601184e9001e3d7409f80290252137c219843502363bd40cd85010036196c04d91310fa213140a3801f03320384013800d073a0b4c05b807c807b022408e8c690da22c52014c0230a02017400dc023001e046c77a809b226209ec014801b046a165a014c11b0816006e02c80890036357c6ce85f71b65006e05f80bc801f008c2748f53001d005e6c58d4900761112007c02300523bd4084801702220dbc00786670136006c01cc4630869006e00f802306de1994333913104ae002c027806b200e42b42b7801b02f6356463e909d1a9100a6014802306de003c33380d11dea0464029803d223a025401c80ab032e0534078812c80a7008c014800f013613a489091310126014c7a98007003e165c04c40538126001c08c802900460dbc00786650136448489880af003e014c04cc0cf017a0262029c023226201ac02940cf8afa026405f80cf1a060f8467f40cf80fa04d47ab811c818335541f08d58817f17c42f98d58817b36046ae8d9b0bea1084044409386de003c5d6408f9ad6338c6b680db1aa500a6011836f001e4604333400fa242169c2e0802b0052024c047800f00ee008c898901f00a6008c2748ef5203e1e0400f809b017a10bc2c08d811b1e0f2c6cd40bd803e02de2c080b19aba0aec6cd400f811e196c011809304e6169c01585c1013644c480f800e813f10d408c400f84ae007c08c813f017e04a421a800f0016163c2b7855318de027c00dc1790035027e69a8539013e378c0768c8e813f242410b908b1935024e01185010046017689884e90136170432d805c80a7401c029858e80bb169c01584770126136409f805c812b0254396402980461404058813f0052008c89885c10136196c23b84d9013d02c6014809b011e196c049c45908ed023e280802280bb023c05b4029804644c404d85c104e6169c01580c1000e02f4097808901a613a48af80d122420dbc77a85010946196c08e84e5036e1b24363873f0d7e033c041807714f20644014801f0f021064058842b07c20f2c049805d012e01cc0904093857e061a014c31b012600a41cd812705d9033e09784e5036e1b2439f802b09d2046409f812909be10d420c80b1085605e47a9801e818300f477a819d033605d408c8597027e3f0c00540bd8136008c05ac5250cb64402058c4e503fe06da04fc173016d026e1b78023203e022e6e4813d076101a60118008809f02f4077401b98f20f5c6bd400f8036003c65083d71c79006e729801b1c61003e1e583d1196100360b1800d07960f3c734400d9c7a0f54725400b8822119c00f400980122ddc0064009801a003c04d8009001639f4045852b009d003e04d80090016003473e808b063a0d4c05880b50136003c04d80090016003473e808b063a035c1be87151d0e))) (q (q (ReplayFast.packedGroup 6 0x26c01a806d093e032c00480d31a3901b601a806d015a0262036c03500da317404c406d806a01b421f800f013101b601a809b00da165c0058089017501b6004803501360244036854b03f201dc0058599001e036421d8fdb021d01de044908480db197412b80df013601b47d5845100ee00d404880991daa003c06640df801200d400580030ade154c63780230cb6035c60280d5807e3d2469a40d3809e31f46be846b1a0605f401b4035806a019c004856d0aee169c03d40358136169c01a80d280f701ec0188d9a81a70024001805580aa366a01ac02b006a034c08c4035821200d2069c00d00e9032e0198dc8815b1814033800280d73fec07c811880b309ec02c88cd015901a6043806a80c3018403440c181a601a201bc03700d102ce78d8068815f050403440ab8a0201a2050d14f00d102767ab806881373bd403440959ea601a2048c4f900d102262638068810f13a403440858cda01a2041c67300d101fe338806880d713f40344067800a4352032cd5f017e357202fc0330015016e2628068801b12e40344009801a0022001c5970006163a029c77700223f2a019c04700b5009e051805a80271a7c7f6843e801b003406a4009802625b402f8379002625b4004802701410026019893306ae00241f2837e8067004c4b680091d42001c0d6832300661c541bf835512a644c414b80d5193a2582019c01312da3a8400382bd0ea603741b481ad1d163a1c0e581cd0cd219ac0af80fb0c5a17140e1805301960bdc10d82530066048c048806517760272029ce870cd61714334862d1d16073407d81cb02be004c4b680091d42001c191875301ba258464e851901aa19b40c640138012004c029897680270dcc009405f9d0a25da02dc04d0235014e1f28f0c80270d941c58008801f1e84803800380d2140429f80031b3a003c00185450a8614fc2a085891a6a017c13f806b00b640fc009806700a635b2033c07f00ce35b203fc0e91525019e191811480b7016c02c80ac80bf162405985410a7e060433a405385a63682024c04f1af900be0448cae804702ac6474021804637e200fce131c36026c64a401d832e082c77e400f80a608b411b80030a8a150c29f858b1a6a00fc00e807f1b4e1b5c74d801f001e019c651400f8b16150c0018237045a014c2a28d35001e008400e854101ae00fc29f807f1b4e1b5c74d801f0dbe1ca404d8d130092021a00fcde31efa38aa00ec00f004215140018d35046e150c2a08f61003e326c71e8d11003a349a00fc00f076600842518545000634d429f85410b16142c00f802f1cda038400e8d16805f000c2a282370a8600fc69a80530a5200ba00fc00f0042151400182371a6a014c29f8541195a32c4635825d05ae01240fa400f8a8a000c11b8543007e34d4029822d0a7e162c294800f003e32b4017cda70dbe1ca402483ac803f003c017801f1bd2397c6d386d71d3621d47308437042633da007c02f1c6a38e464d8de31b4e097436b86df1d361a5c43a8e3b086e33d45a090f70aca38fc24a800e805f00bc71a8c9b015e38aa017c02f003e026c726402f9946025465540218a8a000c11b8543007e34d4029822d0a7e162c294819d00be001c03f8da70dbe1ca401784cd08f2020c1d680210011020e03f8da70dae3c0464d8e2b010a020a017c05f0a8a000c69a8053046e150c01f858b0a7e01fc6d386d71d3608b40178c211936378c715887516fa022467a84e908661e02017c545000634d402982370a8600fc2c5853f00fe369c36f87290a5200bc1d6407f80fe38e2055cde30136379a044c0eb1c75017e2c5819d0156022402f40ab891a3f12044c003178d017e00182370a86014c116853f0b12162c06f805f18e60a7c08c8d9d011203542f48e3a811308dc08c804912c1017e2178780803b05f400e405380063562024c0210a8614fc13f806b00260162017c0030042162c11b853f00fe109c02f806b04fe004a016c02d1946323c8348cae805b026c07588751bcd008e649809b1bf900860118049005e08b411b80030a7e162c0108237195a01fc00f802c8043142c287863b04fe00142a184270b5616a401080d919ba331c3bb40218a8214fc333865f0a8a150c04485e900a634d42b2850b0a52074c10486d71d36008418586111a5a141c06b40539bda014c08580da811334bc0e982090dae3754294856506161844703407f9c9e026c656406781363df4647405f98c6026c669404f98fa026c6c5402f865616241978007064e01f418d857d009e017c0178b1480bf060c0d2811d0ea6017a027c1830093150c2a08524807b0a140c4402d979a08dc01e8e5e8007150c29f85410b12162c285807f01120354001804f084202f40498bcd1b2200b411b8cb5007b0464123803c805b060c06a84210126364401685251ff500b65e680bd009e32d411f80490231000e2c58543005a000c11b80ee8007162c2a1802d000608bc077400380fe162404485450a7e150c01680030a8614fc02c40039b06351406a8239022235546bd8d3119ca159c14180e300060622016c07f0b12162c06a85450a8614fc2a080f10156028c04b8237045e001c09880c11b0a3fec6bf8f61092200b470b8df31bba3714692825d00ce12141d08e1881e3162403f80d50232162c2c485410a8601fc0c1852501f103be63c80a91af5) (ReplayFast.packedGroup 5 0x1bc03b846908c211ac76680331f960ec401c84df019201ec0388061002e0216088802880c3020c030407196ee3f3407b4061800e0cdc1cc8060802f022402d80ab003201dc08c8033017201c41d8806f1d9a00e403d850d087e142c2f080db002d01fe286850b02da178203dc46100b600d404f407780de016c055808900f601dc08880b900e601fc322859680ff02e4039809880ef016c006807680f701bc02d800d008201de03b806b00f303bc04980bd18f501de02d802880df016c04485330066046c02280ab0032016200fc3370732007a030c0331f960ec40b880011ae2029431e8e1c80bb0444059405380e6121479c4051866e0e6c6fa4037806e320c0548d9c806f364401b8051018632b2028c037017a367201bcd83010e017401b8bcd00a23d145e680531cca137c05a84611cdd0146766805d006e10c4217809d0f16014c73280b51cde11a42358dd119f639c46f88e731a32014474e810c80bb00dc64f8cb70a860ec4008809d0eed00de0308c9f006e32d402e8cac806f01bc249846b028600da037c78b19222f34766846b191631b42348461010e10d465d84df18ca043421786d7031e32e2030c06300c201bc03b80790f163b34235846908c2345c0be806301160ecc5e68deb1a6a39b40708435021a15cc67c86d71cd63a6c5a8407980de124c235814280ef018c0458e5e80df018c04580371cbd01860318e38806b01cc023803480bf0244055405780e24042027c569000500e60d68343069e04c413c8cc68053001408d8119018a00a4235846508da002c03c808080530034044811b02320314002917101ee331c02f804b078e00a43c5850b0a2a15dc02b80a10072054c10585c3207e029c33340359ffa0182016c0331f9500ae6d98d9d014a3642014c0c7000d009622c8434802b005413340198b4e026c0488035010a013c6e4802900ce02b40158dd7001601bc016841f004a04948b88019083e10cc00281fa803300d40428029015a013c6e4809b00ce375c00580910b4e00ac016841f09b210fc00c8502805b065c26f848b02563ada014c04f1b92021401a809b00123bf40148f61019d00a6027803501363bf404280091b92002c0078c5d0006165c2b7825700fe196c06b8021005a1b9437080d5046607dc00f8029006d00b6011802f005a21d464d404f810a00d404d804f0196019c0568dd70131013e04280350136169c004804f1ec2125403d404f813602140048089009e127c05d80990a7e166462e80030ade05fc32e8fef0a35013e6c58c7d009e02c46be8d9b015e11a462e80030ade34d46d082570aa60a946a4406d924e2cc449f4035810a)) (q (ReplayFast.packedGroup 4 0x34464080b7019d004e006800b021d004605580110106003400580dd012211ac2308089000e01b40d681c108a2137c0268eec8023016c00580090b2e0152007cc81014a31ea005c089001a016c0558019002e002c035878b001e10dc08580430c1200ec532400f8232045c03983088017016c005859700620262005c03100b602ac00c80890016046c299804500b1002e0188011001e0174005400f80b602ac02f8011001e10ea008c0ab010600c400b805b0032022400380330022007c62c833707320144088804100ae34d47098e231bbe33cc8478e1a8023003402d803301a202ac00780c909b200c400b80190582004c00880150082012c0408037004200bc69a85411eca09742b7808d105e008a009cb770156003c06485e3003203dc01c8d3516e619140098111006e008401f802f007a008a01cc0c916ee03dc12b80ab001e00642a285950ade19140888037004200bc011909d18f900ce018805b013100c600b805b01560064044800700be0034234846108d63b340198fcb076214cc01c84df019201c40308083066e0e640b88e25006235c2030c05b0156006404480330a6611a42358ecd00be11841d8803909be03240388fcb002e001c0308119087e3f7403f83370732023c079406180b6021200bc05b0156006402f8089001a) (q (ReplayFast.packedGroup 3 0x2e00080990022000405586050016004c08d400b8156002c007c001001d002e0888644800300b400080098052026a000c0a1013611ac01680c1006a002c00480990002009c044800708d637240158015023a005c03e81351a0a34040528d02802f11ac234832702a1005605f80650bea366a005c09908d645c2004c08901320374005801d008e421400483b102c2143c7f0843e802708d402c40118002026a006c0870129002e006800a801f01e4024400d801e02a40318d8e8017362c0738d9a8003002c006811300020044044805b001602ec00680d1019e018c07640018022022402d800b0176003463c80130002) (ReplayFast.packedGroup 2 0x1013a03740348753000d000600680110002002405180970016006c0d78025013a01d4002800303f5002e004809b0002021c0d88105083e014c22040098012000404e806a80071e4c1b880e522a1000600580130006019c0278011000210fc007823502220162009c0010131)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31256 : (runProg 6 (evenMask 217) (s31256,get4 s31256 0) p31256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s31256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4070,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,(R Z5078 u20 20),Z926,Z926⟩,⟨Z1853,(R Z6446 u64 64),Z1853,Z1853⟩,⟨Z2868,(R (R Z7661 u88 88) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z139,(R Z4336 u102 102),Z139,Z139⟩,⟨Z1148,(R Z5403 u20 20),Z1148,Z1148⟩,⟨Z2205,(R (R Z6787 u16 16) u80 80),Z2205,Z2205⟩,Z3323⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4675,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u91 Z1393 91),Z5639,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R Z7193 u16 16) u80 80),(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,Z3550⟩,⟨⟨Z569,(R Z4862 u8 8),Z569,Z569⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z6130,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u60 Z2645 60),(R (R Z7447 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4103,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z980 91),(R Z5106 u102 102),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1936,(R Z6538 u104 104),Z1936,Z1936⟩,⟨(R u126 (R u106 Z2978 106) 126),(R Z7706 u104 104),(R u126 (R u106 Z2978 106) 126),(R u126 (R u106 Z2978 106) 126)⟩⟩,⟨⟨Z178,Z4397,Z178,Z178⟩,⟨(R Z1198 u88 88),(R Z5455 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2241,Z6845,Z2241,Z2241⟩,Z3382⟩,⟨⟨(R u1 Z420 1),(R Z4745 u8 8),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1429 60),Z5775,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2517 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3620⟩,⟨⟨(R Z612 u80 80),Z4915,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1712,Z6210,Z1712,Z1712⟩,⟨(R u113 Z2714 113),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4167,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1041 u88 88),Z5152,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6602 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u60 Z3056 60),(R (R Z7747 u64 64) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4449,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R Z5512 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2275,(R (R Z6935 u16 16) u80 80),Z2275,Z2275⟩,Z3437⟩,⟨⟨(R u106 Z489 106),(R (R Z4789 u8 8) u20 20),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u93 Z1486 93),(R Z5998 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2550 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3689⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4960,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u103 Z1798 103),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u126 Z2778 126),(R (R Z7486 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩,(R (R Z3988 u8 8) u20 20)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4292 u20 20),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,(R (R Z5331 u20 20) u102 102),Z1114,Z1114⟩,⟨(R u106 Z2164 106),(R Z6698 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7799 u104 104),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4555 u102 102),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1344,Z5572,Z1344,Z1344⟩,⟨(R u45 Z2331 45),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3496⟩,⟨⟨(R u15 Z513 15),(R (R Z4817 u8 8) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u93 Z1528 93),Z6062,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2588 49),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3760⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5002,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,Z6378,Z1830,Z1830⟩,⟨(R Z2835 u127 127),Z7581,(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R Z4030 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4082,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z931,(R Z5084 u20 20),Z931,Z931⟩,⟨Z1860,(R Z6466 u88 88),Z1860,Z1860⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7669 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z4352,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1164,Z5421,Z1164,Z1164⟩,⟨Z2217,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2217,Z2217⟩,Z3333⟩,⟨⟨(R u103 Z333 103),Z4680,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u91 Z1401 91),Z5712,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u49 Z2505 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3566⟩,⟨⟨Z580,(R (R Z4871 u8 8) u102 102),Z580,Z580⟩,⟨(R Z1655 u80 80),Z6146,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2667,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2667,Z2667⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4126 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1019,Z5117,Z1019,Z1019⟩,⟨Z1946,Z6554,Z1946,Z1946⟩,⟨(R u126 Z2990 126),Z7714,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z183,Z4403,Z183,Z183⟩,⟨Z1205,(R Z5464 u102 102),Z1205,Z1205⟩,⟨Z2249,Z6853,Z2249,Z2249⟩,Z3390⟩,⟨⟨(R u65 Z441 65),(R Z4753 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1442 91),Z5853,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2522,(R Z7371 u104 104),Z2522,Z2522⟩,Z3639⟩,⟨⟨(R Z616 u80 80),(R Z4939 u20 20),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1735,Z6238,Z1735,Z1735⟩,⟨Z2737,(R (R Z7469 u16 16) u80 80),Z2737,Z2737⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4174,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1065,(R Z5161 u102 102),Z1065,Z1065⟩,⟨Z2042,(R Z6618 u104 104),Z2042,Z2042⟩,⟨(R u60 Z3066 60),(R Z7753 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4514,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,Z5532,Z1307,Z1307⟩,⟨(R u106 Z2283 106),(R (R Z6941 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3455⟩,⟨⟨Z496,(R (R Z4795 u8 8) u20 20),Z496,Z496⟩,⟨(R u93 Z1491 93),Z6014,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2554 113),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3706⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4968,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1818,(R (R Z6322 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u63 Z2792 63),Z7524,(R u63 Z2792 63),(R u63 Z2792 63)⟩,(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4298 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1119,(R Z5342 u20 20),Z1119,Z1119⟩,⟨(R u106 Z2176 106),Z6755,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R Z7805 u104 104),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z284,Z4568,Z284,Z284⟩,⟨Z1353,(R Z5599 u102 102),Z1353,Z1353⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7075 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3503⟩,⟨⟨(R Z536 u27 27),(R Z4827 u8 8),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1532 93),Z6078,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2602 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3764⟩,⟨⟨Z902,Z5008,Z902,Z902⟩,⟨Z1834,Z6394,Z1834,Z1834⟩,⟨Z2844,(R Z7605 u104 104),Z2844,Z2844⟩,(R Z4034 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4086 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z5092,Z936,Z936⟩,⟨(R Z1867 u104 104),Z6494,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2895 49),(R (R Z7684 u64 64) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4369,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1174 u31 31),Z5427,(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨Z2223,Z6813,Z2223,Z2223⟩,Z3351⟩,⟨⟨Z380,(R Z4733 u8 8),Z380,Z380⟩,⟨(R u91 Z1408 91),(R Z5721 u102 102),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u113 Z2509 113),(R Z7249 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3596⟩,⟨⟨(R Z591 u16 16),(R Z4894 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6174 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2676 u124 124),(R (R Z7456 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4146,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,Z5123,Z1029,Z1029⟩,⟨(R u103 Z2016 103),(R Z6570 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7738,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z187,Z4407,Z187,Z187⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5475 u102 102),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u60 Z2259 60),(R Z6860 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3422⟩,⟨⟨Z460,(R Z4758 u8 8),Z460,Z460⟩,⟨Z1450,Z5966,Z1450,Z1450⟩,⟨(R u49 Z2526 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3645⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4946 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1761 u102 102),Z6258,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2756 u62 62),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4258 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R Z5313 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6638,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7772 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z244,(R Z4520 u102 102),Z244,Z244⟩,⟨Z1321,Z5538,Z1321,Z1321⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R Z6974 u88 88) u104 104),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,Z3463⟩,⟨⟨(R u106 Z500 106),(R Z4803 u8 8),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6030,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2558 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3733⟩,⟨⟨Z830,Z4974,Z830,Z830⟩,⟨Z1822,(R (R Z6342 u16 16) u80 80),Z1822,Z1822⟩,⟨(R Z2810 u39 39),Z7552,(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4317,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,(R Z5368 u20 20),Z1138,Z1138⟩,⟨(R (R u106 Z2183 106) u110 110),Z6770,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u126 Z3306 126),Z7833,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z295 u102 102),Z4576,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1357,(R Z5608 u102 102),Z1357,Z1357⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7117 u64 64) u88 88),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3521⟩,⟨⟨Z547,(R Z4833 u8 8),Z547,Z547⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6094,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2612 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3771⟩,⟨⟨(R Z906 u20 20),(R Z5023 u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1838,Z6414,Z1838,Z1838⟩,⟨Z2852,Z7618,Z2852,Z2852⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4098,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),Z5098,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1871,Z6518,Z1871,Z1871⟩,⟨(R u113 Z2921 113),Z7693,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z174,Z4382,Z174,Z174⟩,⟨Z1193,Z5437,Z1193,Z1193⟩,⟨Z2237,Z6839,Z2237,Z2237⟩,Z3359⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4738 u8 8),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1412 91),(R Z5755 u102 102),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u113 Z2513 113),Z7278,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3616⟩,⟨⟨Z605,Z4908,Z605,Z605⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6194,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2680 u124 124),(R (R (R Z7461 u16 16) u80 80) u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4153 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1036 u88 88),Z5143,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z2023 103),Z6586,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u91 Z3045 91),(R Z7743 u104 104),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z191,(R Z4433 u102 102),Z191,Z191⟩,⟨(R u29 Z1261 29),Z5495,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2269 106),Z6874,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3430⟩,⟨⟨Z476,(R Z4764 u8 8),Z476,Z476⟩,⟨(R u29 Z1470 29),(R Z5982 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2531 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3654⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4953,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1789,Z6278,Z1789,Z1789⟩,⟨(R u126 Z2769 126),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4278 u20 20) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,(R Z5321 u20 20),Z1096,Z1096⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6658,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7781 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z264,Z4534,Z264,Z264⟩,⟨Z1328,Z5547,Z1328,Z1328⟩,⟨(R u109 Z2322 109),(R Z7011 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3489⟩,⟨⟨(R u106 Z504 106),(R Z4809 u8 8),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1505 29),Z6046,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2578 49),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3741⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4982 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1826,Z6358,Z1826,Z1826⟩,⟨Z2820,(R Z7575 u88 88),Z2820,Z2820⟩,(R (R Z4016 u8 8) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4330,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1143 u88 88),(R Z5378 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2189,(R (R Z6783 u16 16) u80 80),Z2189,Z2189⟩,Z3318⟩,⟨⟨(R Z299 u102 102),(R Z4603 u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u91 Z1389 91),(R Z5619 u102 102),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2467,(R Z7147 u104 104),Z2467,Z2467⟩,Z3540⟩,⟨⟨(R Z560 u79 79),(R Z4853 u8 8),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1606,Z6114,Z1606,Z1606⟩,⟨(R u113 Z2616 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3793⟩,⟨⟨Z921,Z5043,Z921,Z921⟩,⟨Z1846,Z6430,Z1846,Z1846⟩,⟨(R Z2861 u64 64),(R (R Z7644 u88 88) u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4072,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z927,(R (R Z5079 u20 20) u102 102),Z927,Z927⟩,⟨Z1854,(R Z6454 u88 88),Z1854,Z1854⟩,⟨Z2871,(R (R Z7662 u88 88) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z141,Z4349,Z141,Z141⟩,⟨Z1154,(R Z5408 u20 20),Z1154,Z1154⟩,⟨Z2209,(R (R Z6788 u16 16) u80 80),Z2209,Z2209⟩,Z3325⟩,⟨⟨Z329,Z4676,Z329,Z329⟩,⟨(R u91 Z1394 91),Z5643,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,Z3559⟩,⟨⟨Z573,(R Z4863 u8 8),Z573,Z573⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z6134,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R Z2651 u20 20),(R (R Z7448 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4104,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,Z5109,Z985,Z985⟩,⟨Z1937,Z6542,Z1937,Z1937⟩,⟨(R u126 Z2979 126),(R Z7707 u104 104),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z179,Z4399,Z179,Z179⟩,⟨(R Z1199 u88 88),Z5458,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2242,(R Z6848 u104 104),Z2242,Z2242⟩,Z3384⟩,⟨⟨(R u1 Z421 1),(R Z4746 u8 8),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u60 Z1432 60),(R Z5802 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2518 113),Z7323,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3632⟩,⟨⟨(R Z613 u80 80),Z4916,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1731,Z6218,Z1731,Z1731⟩,⟨(R u113 Z2719 113),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4170,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,Z5153,Z1042,Z1042⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6606 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u60 Z3060 60),Z7748,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u1 Z206 1),Z4451,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5515,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2277,(R (R Z6936 u16 16) u80 80),Z2277,Z2277⟩,Z3451⟩,⟨⟨Z491,(R (R (R Z4790 u8 8) u20 20) u102 102),Z491,Z491⟩,⟨(R u93 Z1487 93),Z6002,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2551 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3690⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4961,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u103 Z1808 103),(R (R Z6310 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2783 u102 102),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4294 u20 20),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1116,(R Z5335 u20 20),Z1116,Z1116⟩,⟨(R u106 Z2165 106),(R Z6723 u104 104),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R Z7802 u64 64) u104 104),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4556 u102 102),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1347,Z5573,Z1347,Z1347⟩,⟨(R u45 Z2333 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3498⟩,⟨⟨(R u15 Z517 15),(R Z4820 u8 8),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u93 Z1529 93),Z6066,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2589 49),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3761⟩,⟨⟨Z883,(R Z5003 u102 102),Z883,Z883⟩,⟨Z1831,Z6382,Z1831,Z1831⟩,⟨Z2840,(R Z7589 u104 104),Z2840,Z2840⟩,(R Z4031 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4083,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z932,Z5088,Z932,Z932⟩,⟨Z1864,(R Z6470 u88 88),Z1864,Z1864⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7673 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z163 u8 8),Z4354,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1167,(R Z5422 u102 102),Z1167,Z1167⟩,⟨Z2219,Z6801,Z2219,Z2219⟩,Z3335⟩,⟨⟨(R u103 Z336 103),Z4693,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u91 Z1404 91),Z5713,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u113 Z2506 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3589⟩,⟨⟨Z585,(R (R Z4872 u8 8) u102 102),Z585,Z585⟩,⟨(R (R Z1656 u80 80) u88 88),Z6154,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2670,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2670,Z2670⟩,Z3823⟩⟩,⟨⟨⟨Z35,Z4130,Z35,Z35⟩,⟨Z1023,(R Z5118 u102 102),Z1023,Z1023⟩,⟨Z1948,Z6558,Z1948,Z1948⟩,⟨(R u126 (R u106 Z2991 106) 126),(R Z7733 u104 104),(R u126 (R u106 Z2991 106) 126),(R u126 (R u106 Z2991 106) 126)⟩⟩,⟨⟨Z184,Z4404,Z184,Z184⟩,⟨Z1210,Z5467,Z1210,Z1210⟩,⟨(R u60 Z2250 60),(R Z6856 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3412⟩,⟨⟨(R u65 Z447 65),(R Z4754 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1444 91),Z5954,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u49 Z2523 49),(R Z7372 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩,⟨⟨(R Z617 u80 80),(R Z4941 u20 20),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1736 u42 42),Z6242,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2750,(R (R Z7470 u16 16) u80 80),Z2750,Z2750⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4176,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z5178,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2044,(R Z6622 u104 104),Z2044,Z2044⟩,⟨(R u60 Z3067 60),Z7756,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4516,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1310,(R Z5533 u102 102),Z1310,Z1310⟩,⟨Z2286,(R (R Z6944 u16 16) u80 80),Z2286,Z2286⟩,Z3456⟩,⟨⟨Z497,(R Z4799 u8 8),Z497,Z497⟩,⟨(R u93 Z1493 93),Z6018,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2555 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3718⟩,⟨⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),Z4969,(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1819,(R (R Z6326 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u63 Z2796 63),Z7525,(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4313,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1121,(R (R Z5343 u20 20) u102 102),Z1121,Z1121⟩,⟨(R u106 Z2177 106),(R Z6756 u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R Z7808 u104 104),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z285,Z4570,Z285,Z285⟩,⟨Z1354,Z5602,Z1354,Z1354⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7080 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3505⟩,⟨⟨(R u91 Z541 91),(R Z4828 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6082,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2603 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3765⟩,⟨⟨Z903,(R Z5012 u102 102),Z903,Z903⟩,⟨Z1835,(R Z6398 u64 64),Z1835,Z1835⟩,⟨Z2846,(R Z7607 u104 104),Z2846,Z2846⟩,(R Z4036 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4087 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z957 u20 20) u27 27),(R Z5093 u102 102),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1868,Z6498,Z1868,Z1868⟩,⟨(R u49 Z2902 49),(R Z7689 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4370,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1186,Z5432,Z1186,Z1186⟩,⟨Z2224,(R (R Z6821 u88 88) u104 104),Z2224,Z2224⟩,Z3352⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4735 u8 8) u20 20),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1409 91),Z5738,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u113 Z2510 113),(R Z7257 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩,⟨⟨Z593,(R Z4905 u20 20),Z593,Z593⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6178,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2677,(R (R Z7457 u16 16) u80 80),Z2677,Z2677⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4148,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,Z5138,Z1030,Z1030⟩,⟨(R u103 Z2019 103),Z6574,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7740 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z188,Z4408,Z188,Z188⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5476 u102 102),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2260,(R Z6861 u104 104),Z2260,Z2260⟩,Z3424⟩,⟨⟨Z465,(R (R Z4759 u8 8) u102 102),Z465,Z465⟩,⟨Z1453,(R (R Z5970 u16 16) u80 80),Z1453,Z1453⟩,⟨(R u49 Z2528 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3649⟩,⟨⟨Z671,(R Z4947 u20 20),Z671,Z671⟩,⟨Z1765,(R Z6262 u104 104),Z1765,Z1765⟩,⟨Z2757,(R (R Z7474 u16 16) u80 80),Z2757,Z2757⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4270 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R Z5314 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2107 u42 42),Z6646,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7773 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z247,Z4530,Z247,Z247⟩,⟨Z1322,(R Z5542 u102 102),Z1322,Z1322⟩,⟨(R u109 Z2318 109),(R Z7001 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3465⟩,⟨⟨(R u106 Z501 106),(R (R Z4804 u8 8) u102 102),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u29 Z1501 29),Z6034,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2575,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2575,Z2575⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4975,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1823,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1823,Z1823⟩,⟨(R u103 Z2816 103),Z7553,(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4318,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,(R (R Z5373 u20 20) u102 102),Z1140,Z1140⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6780 u16 16) u80 80),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z3310,Z7834,Z3310,Z3310⟩⟩,⟨⟨(R Z296 u102 102),(R Z4599 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1358,Z5611,Z1358,Z1358⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7120 u104 104),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3527⟩,⟨⟨(R u91 Z548 91),(R Z4834 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z6098 u64 64),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2613 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3773⟩,⟨⟨(R Z907 u20 20),(R Z5024 u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1839,(R Z6418 u104 104),Z1839,Z1839⟩,⟨Z2853,(R Z7633 u88 88),Z2853,Z2853⟩,(R Z4060 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4099,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z970 91),Z5102,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u45 Z1880 45),Z6522,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2942 u125 125),(R Z7697 u104 104),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z175,Z4384,Z175,Z175⟩,⟨(R Z1195 u88 88),Z5438,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2238,(R Z6840 u104 104),Z2238,Z2238⟩,Z3372⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4740 u8 8),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1413,(R Z5756 u102 102),Z1413,Z1413⟩,⟨(R u113 Z2514 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3617⟩,⟨⟨Z606,Z4910,Z606,Z606⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6198,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2682 49),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4154 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1037 u88 88),Z5144,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6590,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7744 u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z192,(R Z4434 u102 102),Z192,Z192⟩,⟨(R Z1278 u27 27),Z5499,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u106 Z2270 106),Z6875,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3432⟩,⟨⟨(R Z483 u42 42),(R (R Z4784 u8 8) u20 20),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5986,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u49 Z2532 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3656⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4955,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R Z1791 u39 39),Z6286,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u126 Z2771 126),(R (R Z7481 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩,(R Z3978 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4280 u20 20) u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1107,(R Z5322 u20 20),Z1107,Z1107⟩,⟨(R u109 Z2121 109),Z6662,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z3195 126),Z7784,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z265,Z4535,Z265,Z265⟩,⟨Z1330,(R Z5553 u102 102),Z1330,Z1330⟩,⟨(R u109 Z2324 109),(R Z7012 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3491⟩,⟨⟨(R u106 Z505 106),(R Z4813 u8 8),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1506 29),Z6050,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2579 49),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4985,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1827,Z6362,Z1827,Z1827⟩,⟨(R u103 Z2823 103),(R (R Z7577 u64 64) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R Z4025 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4331,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),(R (R Z5384 u20 20) u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2197,(R (R Z6784 u16 16) u80 80),Z2197,Z2197⟩,Z3319⟩,⟨⟨Z300,(R Z4604 u102 102),Z300,Z300⟩,⟨(R u91 Z1390 91),(R Z5620 u102 102),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2482 u104 104) u110 110),Z7158,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,Z3545⟩,⟨⟨Z565,(R Z4854 u8 8),Z565,Z565⟩,⟨(R (R Z1627 u16 16) u31 31),Z6118,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u113 Z2617 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3794⟩,⟨⟨Z922,Z5047,Z922,Z922⟩,⟨Z1847,Z6434,Z1847,Z1847⟩,⟨(R Z2864 u64 64),(R Z7645 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4078,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z928,(R Z5082 u20 20),Z928,Z928⟩,⟨Z1858,(R Z6458 u88 88),Z1858,Z1858⟩,⟨Z2877,(R (R Z7663 u88 88) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z150,Z4350,Z150,Z150⟩,⟨Z1155,Z5418,Z1155,Z1155⟩,⟨(R Z2210 u47 47),(R (R Z6789 u16 16) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3327⟩,⟨⟨(R u103 Z330 103),Z4677,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u91 Z1395 91),(R Z5708 u102 102),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u49 Z2490 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3560⟩,⟨⟨Z574,(R Z4864 u8 8),Z574,Z574⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6138 u104 104),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2660,(R (R Z7450 u16 16) u80 80),Z2660,Z2660⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4106,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1017,Z5110,Z1017,Z1017⟩,⟨Z1940,Z6546,Z1940,Z1940⟩,⟨(R u106 Z2982 106),(R Z7709 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z180,Z4400,Z180,Z180⟩,⟨Z1200,Z5459,Z1200,Z1200⟩,⟨Z2247,Z6849,Z2247,Z2247⟩,Z3385⟩,⟨⟨(R u65 Z434 65),(R Z4747 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1440 91),(R Z5803 u102 102),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u113 Z2519 113),Z7343,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3633⟩,⟨⟨(R Z614 u80 80),Z4917,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1733 u42 42),(R Z6230 u64 64),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2731 u125 125),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4171,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),(R Z5159 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2029 103),(R Z6610 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u60 Z3061 60),Z7749,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4452,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5516,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u106 Z2279 106),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3452⟩,⟨⟨(R u106 Z492 106),(R (R Z4793 u8 8) u20 20),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1489 93),Z6006,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2552 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3691⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4962,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u103 Z1809 103),(R (R Z6314 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2787,Z7512,Z2787,Z2787⟩,(R Z3991 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4295 u20 20),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1117,(R Z5336 u20 20),Z1117,Z1117⟩,⟨(R u106 Z2166 106),Z6743,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R Z7803 u104 104),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨Z275,Z4566,Z275,Z275⟩,⟨Z1348,Z5577,Z1348,Z1348⟩,⟨(R u45 Z2338 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3500⟩,⟨⟨(R u15 Z519 15),(R Z4821 u8 8),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6070 u104 104),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2590 49),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3762⟩,⟨⟨Z900,Z5006,Z900,Z900⟩,⟨Z1832,Z6386,Z1832,Z1832⟩,⟨Z2841,Z7590,Z2841,Z2841⟩,(R Z4032 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4084,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z933,Z5089,Z933,Z933⟩,⟨(R Z1865 u104 104),(R Z6474 u88 88),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7674 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4355,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1170 u31 31),Z5425,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2220,Z6809,Z2220,Z2220⟩,Z3337⟩,⟨⟨(R u103 Z345 103),Z4694,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u91 Z1406 91),(R Z5719 u102 102),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u113 Z2507 113),Z7244,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3591⟩,⟨⟨(R Z588 u16 16),(R Z4889 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6162,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2673,(R (R Z7454 u16 16) u80 80),Z2673,Z2673⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4134,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1024,Z5121,Z1024,Z1024⟩,⟨Z1949,Z6562,Z1949,Z1949⟩,⟨Z2999,Z7734,Z2999,Z2999⟩⟩,⟨⟨Z185,Z4405,Z185,Z185⟩,⟨Z1216,Z5468,Z1216,Z1216⟩,⟨Z2251,(R Z6858 u104 104),Z2251,Z2251⟩,Z3413⟩,⟨⟨Z455,(R Z4755 u8 8),Z455,Z455⟩,⟨(R u91 Z1445 91),Z5958,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u49 Z2524 49),(R Z7374 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4942 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1737 u42 42),(R Z6246 u88 88),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2753,(R (R Z7471 u16 16) u80 80),Z2753,Z2753⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4254 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),Z5179,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2047,(R (R Z6626 u64 64) u104 104),Z2047,Z2047⟩,⟨(R u60 Z3068 60),(R Z7769 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4518 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1311,Z5536,Z1311,Z1311⟩,⟨(R Z2293 u124 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3460⟩,⟨⟨(R u106 Z498 106),(R Z4800 u8 8),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u93 Z1494 93),Z6022,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2556 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3719⟩,⟨⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R Z4970 u102 102),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨Z1820,(R (R Z6330 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u63 Z2802 63),Z7532,(R u63 Z2802 63),(R u63 Z2802 63)⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4314,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,(R Z5347 u20 20),Z1128,Z1128⟩,⟨(R u106 Z2178 106),Z6759,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u126 Z3304 126),(R Z7809 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z287,Z4571,Z287,Z287⟩,⟨Z1355,Z5603,Z1355,Z1355⟩,⟨Z2435,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2435,Z2435⟩,Z3506⟩,⟨⟨Z542,(R (R Z4829 u8 8) u102 102),Z542,Z542⟩,⟨(R u93 Z1534 93),Z6086,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2604 113),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3767⟩,⟨⟨(R Z904 u20 20),Z5015,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1836,(R Z6402 u88 88),Z1836,Z1836⟩,⟨Z2847,(R Z7608 u104 104),Z2847,Z2847⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4088 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z959 u20 20),Z5096,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1869 u104 104),(R Z6502 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2907 49),Z7690,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z172,Z4377,Z172,Z172⟩,⟨Z1187,Z5433,Z1187,Z1187⟩,⟨Z2235,(R Z6831 u104 104),Z2235,Z2235⟩,Z3353⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4736 u8 8),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u91 Z1410 91),Z5739,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u113 Z2511 113),(R Z7266 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3614⟩,⟨⟨Z599,Z4906,Z599,Z599⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6182,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2678 u124 124),(R (R Z7459 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4151,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,(R Z5139 u102 102),Z1031,Z1031⟩,⟨(R u103 Z2021 103),Z6578,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u63 Z3011 63),(R Z7741 u104 104),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z189,Z4426,Z189,Z189⟩,⟨Z1254,(R Z5477 u102 102),Z1254,Z1254⟩,⟨(R u60 Z2261 60),Z6864,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3425⟩,⟨⟨Z471,(R Z4762 u8 8),Z471,Z471⟩,⟨Z1456,Z5974,Z1456,Z1456⟩,⟨(R u49 Z2529 49),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3651⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4948 u20 20),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R Z1787 u39 39),Z6266,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u126 Z2762 126),(R (R Z7475 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3931⟩⟩,⟨⟨⟨Z87,(R Z4274 u20 20),Z87,Z87⟩,⟨Z1091,(R Z5317 u20 20),Z1091,Z1091⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6650 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7774 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z255,Z4531,Z255,Z255⟩,⟨Z1323,Z5545,Z1323,Z1323⟩,⟨(R u109 Z2319 109),(R Z7009 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3467⟩,⟨⟨Z502,(R Z4807 u8 8),Z502,Z502⟩,⟨(R u29 Z1502 29),Z6038,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2576 49),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3737⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4980,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1824,Z6350,Z1824,Z1824⟩,⟨Z2817,(R (R Z7570 u88 88) u104 104),Z2817,Z2817⟩,(R (R Z4014 u8 8) u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4319,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1141,(R Z5376 u20 20),Z1141,Z1141⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R Z297 u102 102),(R Z4600 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1359,Z5612,Z1359,Z1359⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z7129 u104 104),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3528⟩,⟨⟨(R u91 Z554 91),(R Z4849 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1581 93),Z6106,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2614 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3774⟩,⟨⟨Z908,(R Z5025 u102 102),Z908,Z908⟩,⟨Z1843,Z6422,Z1843,Z1843⟩,⟨Z2856,(R (R Z7635 u88 88) u104 104),Z2856,Z2856⟩,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),Z5104,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6530 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2946,Z7702,Z2946,Z2946⟩⟩,⟨⟨Z176,(R Z4386 u102 102),Z176,Z176⟩,⟨(R Z1196 u88 88),Z5439,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2239,Z6841,Z2239,Z2239⟩,Z3373⟩,⟨⟨Z406,(R Z4741 u8 8),Z406,Z406⟩,⟨Z1425,(R Z5757 u102 102),Z1425,Z1425⟩,⟨(R u113 Z2515 113),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3618⟩,⟨⟨Z607,Z4911,Z607,Z607⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6202 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2694 49),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4155 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1038 u88 88),(R Z5148 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6594,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u60 Z3054 60),(R Z7745 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z193,(R Z4435 u102 102),Z193,Z193⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5510,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u106 Z2272 106),(R (R Z6932 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3433⟩,⟨⟨Z486,(R (R Z4785 u8 8) u20 20),Z486,Z486⟩,⟨(R u93 Z1484 93),Z5990,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2548,(R (R Z7409 u16 16) u80 80),Z2548,Z2548⟩,Z3672⟩,⟨⟨(R Z696 u13 13),Z4956,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u103 Z1796 103),(R (R Z6294 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2773,(R (R Z7484 u16 16) u80 80),Z2773,Z2773⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4290 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1108,(R Z5323 u20 20),Z1108,Z1108⟩,⟨(R u109 Z2122 109),Z6674,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 Z3199 126),(R Z7797 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z266,Z4536,Z266,Z266⟩,⟨Z1333,(R Z5554 u102 102),Z1333,Z1333⟩,⟨(R u109 Z2326 109),(R Z7014 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3493⟩,⟨⟨Z506,(R Z4815 u8 8),Z506,Z506⟩,⟨(R u29 Z1508 29),(R Z6054 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2586 49),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4986,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,Z6366,Z1828,Z1828⟩,⟨(R u103 Z2829 103),Z7578,(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4332,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1145 u88 88),(R (R Z5385 u20 20) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2198,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2198,Z2198⟩,Z3320⟩,⟨⟨(R u15 Z314 15),(R Z4606 u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u91 Z1391 91),(R Z5621 u102 102),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,Z3546⟩,⟨⟨Z567,(R Z4855 u8 8),Z567,Z567⟩,⟨(R (R Z1628 u31 31) u64 64),(R Z6122 u88 88),(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨Z2628,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2628,Z2628⟩,Z3799⟩,⟨⟨Z923,(R Z5073 u20 20),Z923,Z923⟩,⟨Z1848,Z6438,Z1848,Z1848⟩,⟨(R Z2866 u64 64),(R (R Z7652 u88 88) u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4080,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z930,(R Z5083 u20 20),Z930,Z930⟩,⟨Z1859,(R (R Z6462 u88 88) u104 104),Z1859,Z1859⟩,⟨(R Z2887 u104 104),(R (R Z7664 u88 88) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z156,Z4351,Z156,Z156⟩,⟨Z1158,Z5420,Z1158,Z1158⟩,⟨(R Z2211 u47 47),(R (R Z6791 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3328⟩,⟨⟨Z332,Z4679,Z332,Z332⟩,⟨(R u91 Z1396 91),Z5711,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u49 Z2491 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3564⟩,⟨⟨Z579,(R (R Z4870 u8 8) u102 102),Z579,Z579⟩,⟨(R Z1654 u88 88),Z6142,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2661,(R (R Z7451 u16 16) u80 80),Z2661,Z2661⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,Z5111,Z1018,Z1018⟩,⟨Z1943,Z6550,Z1943,Z1943⟩,⟨(R u126 (R u106 Z2989 106) 126),(R Z7710 u104 104),(R u126 (R u106 Z2989 106) 126),(R u126 (R u106 Z2989 106) 126)⟩⟩,⟨⟨Z181,Z4402,Z181,Z181⟩,⟨Z1203,Z5460,Z1203,Z1203⟩,⟨(R u60 Z2248 60),Z6851,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3386⟩,⟨⟨(R u65 Z440 65),(R (R Z4752 u8 8) u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1441 91),(R Z5807 u102 102),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u113 Z2521 113),(R Z7354 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3635⟩,⟨⟨Z615,(R Z4937 u20 20),Z615,Z615⟩,⟨(R Z1734 u42 42),(R (R Z6234 u16 16) u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2734,(R (R Z7468 u16 16) u80 80),Z2734,Z2734⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4172,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1050 29),(R Z5160 u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2041,(R Z6614 u104 104),Z2041,Z2041⟩,⟨(R u60 Z3062 60),Z7750,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4454,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1299 93),Z5517,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2281 106),(R (R Z6939 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3454⟩,⟨⟨(R u106 Z495 106),(R (R Z4794 u8 8) u20 20),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1490 93),Z6010,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2553 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3703⟩,⟨⟨(R Z722 u110 110),Z4966,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1815,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1815,Z1815⟩,⟨(R u63 Z2789 63),Z7522,(R u63 Z2789 63),(R u63 Z2789 63)⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4296 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1118,(R Z5341 u20 20),Z1118,Z1118⟩,⟨(R u106 Z2172 106),Z6754,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R Z7804 u104 104),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨Z276,Z4567,Z276,Z276⟩,⟨Z1349,Z5598,Z1349,Z1349⟩,⟨(R u109 Z2409 109),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3501⟩,⟨⟨(R u15 Z525 15),(R Z4822 u8 8),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1531 93),Z6074,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2591 49),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3763⟩,⟨⟨Z901,Z5007,Z901,Z901⟩,⟨Z1833,Z6390,Z1833,Z1833⟩,⟨Z2843,(R Z7597 u104 104),Z2843,Z2843⟩,(R Z4033 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4085 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,Z5091,Z934,Z934⟩,⟨(R Z1866 u104 104),(R Z6478 u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2893,(R Z7678 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z165 u20 20),Z4356,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1172 u31 31),Z5426,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2222,(R Z6810 u104 104),Z2222,Z2222⟩,Z3339⟩,⟨⟨(R Z347 u79 79),Z4696,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u91 Z1407 91),(R Z5720 u102 102),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u113 Z2508 113),Z7248,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3595⟩,⟨⟨(R Z590 u16 16),(R Z4890 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6170,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2675 u124 124),(R (R Z7455 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4136,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,Z5122,Z1025,Z1025⟩,⟨(R u103 Z2015 103),(R Z6566 u64 64),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7735,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z186,Z4406,Z186,Z186⟩,⟨(R (R Z1222 u8 8) u20 20),Z5469,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u60 Z2252 60),(R Z6859 u104 104),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3417⟩,⟨⟨Z459,(R Z4757 u8 8),Z459,Z459⟩,⟨(R u91 Z1447 91),Z5962,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u49 Z2525 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3644⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4943 u20 20) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u106 Z1753 106),Z6254,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2755 u62 62),(R (R Z7472 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4256 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z5183,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6630,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u60 Z3072 60),(R Z7771 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4519 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1316,Z5537,Z1316,Z1316⟩,⟨(R u45 Z2298 45),(R Z6951 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3462⟩,⟨⟨Z499,(R Z4802 u8 8),Z499,Z499⟩,⟨(R u93 Z1496 93),(R Z6026 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2557 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3722⟩,⟨⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),Z4973,(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨Z1821,(R (R Z6334 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u63 Z2805 63),Z7533,(R u63 Z2805 63),(R u63 Z2805 63)⟩,(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4316,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,(R Z5367 u20 20),Z1131,Z1131⟩,⟨(R u106 Z2182 106),Z6766,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u126 Z3305 126),Z7818,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z290,Z4572,Z290,Z290⟩,⟨Z1356,Z5604,Z1356,Z1356⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7106 u64 64),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3519⟩,⟨⟨(R u91 Z546 91),(R Z4832 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6090,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2605 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3769⟩,⟨⟨(R Z905 u20 20),Z5017,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1837,Z6410,Z1837,Z1837⟩,⟨Z2850,Z7614,Z2850,Z2850⟩,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4097,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z960 u20 20) u27 27),Z5097,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R Z1870 u104 104),Z6506,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2908 49),Z7692,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z173,Z4378,Z173,Z173⟩,⟨Z1192,(R Z5434 u102 102),Z1192,Z1192⟩,⟨Z2236,Z6837,Z2236,Z2236⟩,Z3357⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4737 u8 8),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1411 91),Z5743,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u113 Z2512 113),(R Z7267 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3615⟩,⟨⟨Z600,Z4907,Z600,Z600⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6190,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2679 u124 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4152,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1035,Z5142,Z1035,Z1035⟩,⟨(R u103 Z2022 103),Z6582,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u91 Z3041 91),(R Z7742 u104 104),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z190,Z4428,Z190,Z190⟩,⟨(R u29 Z1260 29),Z5494,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u60 Z2262 60),Z6869,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3427⟩,⟨⟨Z473,(R Z4763 u8 8),Z473,Z473⟩,⟨(R Z1465 u124 124),Z5978,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2530 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3652⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4952,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R Z1788 u39 39),Z6270,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2764,(R (R Z7477 u16 16) u80 80),Z2764,Z2764⟩,(R Z3974 u8 8)⟩⟩,⟨⟨⟨Z88,(R Z4276 u20 20),Z88,Z88⟩,⟨Z1095,(R (R Z5318 u20 20) u102 102),Z1095,Z1095⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6654,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7775 u64 64) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z256,Z4532,Z256,Z256⟩,⟨Z1327,Z5546,Z1327,Z1327⟩,⟨(R u109 Z2321 109),(R Z7010 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3488⟩,⟨⟨(R u106 Z503 106),(R Z4808 u8 8),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1503 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2577 49),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4981,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1825,(R Z6354 u88 88),Z1825,Z1825⟩,⟨(R u103 Z2819 103),(R Z7571 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R (R Z4015 u8 8) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),(R Z5377 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6782 u16 16) u80 80),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3317⟩,⟨⟨(R Z298 u102 102),(R Z4602 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1388 91),Z5613,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7145 u104 104),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3531⟩,⟨⟨(R u91 Z558 91),(R (R Z4850 u8 8) u102 102),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z6110 u16 16) u80 80),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2615 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3780⟩,⟨⟨Z920,Z5042,Z920,Z920⟩,⟨Z1844,Z6426,Z1844,Z1844⟩,⟨Z2859,(R Z7636 u88 88),Z2859,Z2859⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4101,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z5105,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6534,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2971 u42 42) u62 62),Z7703,(R (R Z2971 u42 42) u62 62),(R (R Z2971 u42 42) u62 62)⟩⟩,⟨⟨Z177,(R Z4388 u102 102),Z177,Z177⟩,⟨(R Z1197 u88 88),Z5454,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2240,Z6843,Z2240,Z2240⟩,Z3375⟩,⟨⟨(R u1 Z408 1),(R (R Z4742 u8 8) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1426 60),Z5774,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2516 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3619⟩,⟨⟨Z611,(R Z4912 u102 102),Z611,Z611⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6206,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2708 113),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4156 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1040 u88 88),Z5151,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6598 u64 64),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u60 Z3055 60),(R Z7746 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z194,Z4447,Z194,Z194⟩,⟨(R u93 Z1286 93),Z5511,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2273,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2273,Z2273⟩,Z3434⟩,⟨⟨Z488,(R (R Z4788 u8 8) u20 20),Z488,Z488⟩,⟨(R u93 Z1485 93),Z5994,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3675⟩,⟨⟨Z714,(R Z4957 u102 102),Z714,Z714⟩,⟨(R u103 Z1797 103),(R (R Z6298 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u126 Z2775 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩,(R (R Z3986 u8 8) u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4291 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,(R Z5330 u20 20),Z1111,Z1111⟩,⟨(R u109 Z2128 109),Z6694,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z7798 u104 104),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨Z267,Z4538,Z267,Z267⟩,⟨Z1342,(R Z5555 u102 102),Z1342,Z1342⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),(R Z7030 u64 64),(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,Z3495⟩,⟨⟨Z512,(R Z4816 u8 8),Z512,Z512⟩,⟨(R u93 Z1527 93),Z6058,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4987,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1829,Z6374,Z1829,Z1829⟩,⟨(R u103 Z2832 103),(R Z7580 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z4029 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4334 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),(R (R Z5386 u20 20) u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2199,(R (R Z6786 u16 16) u80 80),Z2199,Z2199⟩,Z3321⟩,⟨⟨(R u15 Z317 15),(R Z4608 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u91 Z1392 91),Z5638,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7192 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3547⟩,⟨⟨Z568,(R (R Z4859 u8 8) u102 102),Z568,Z568⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z6126,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u60 Z2633 60),(R (R Z7446 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3800⟩,⟨⟨Z925,(R Z5077 u20 20),Z925,Z925⟩,⟨Z1852,Z6442,Z1852,Z1852⟩,⟨Z2867,(R (R Z7660 u88 88) u104 104),Z2867,Z2867⟩,Z4068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31256 ok31256)
