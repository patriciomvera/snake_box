import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s36642 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 9003074035555431710734) (lf 57349)) (node (lf 8412526040113757855906) (lf 79170072281104) (lf 1153055658985029712) (lf 8412526040113757855906)) (node (lf 5167980549) (lf 1008905279020580916) (lf 5167980549) (lf 5167980549)) (node (lf 1990887) (lf 127553751547952) (lf 1990887) (lf 1990887))) (node (node (lf 40134926082057) (lf 3506557) (lf 11140464678) (lf 40134926082057)) (node (lf 26941055131661) (lf 123151745351704) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028331806735) (lf 123159664394326) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 1130538762373087342) (lf 16040943819) (lf 16040943819))) (node (node (lf 783705509597364358) (lf 963862690173468712) (lf 6789149506826970382372) (lf 783705509597364358)) (node (lf 31339638464533) (lf 6420241649148895789096) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 1107970729880502284) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974963) (lf 828737101985349640) (lf 974963) (lf 974963))) (node (node (lf 10671546503) (lf 13691805772) (lf 1062963868517138480) (lf 10671546503)) (node (lf 1548467) (lf 918828887084433452) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 11141341222) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 1153012773467504652) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3211601) (lf 738671705970737172) (lf 1597587)) (node (lf 11745419399) (lf 963857187447488536) (lf 1153055660864077932) (lf 11745419399)) (node (lf 1035945575395639430) (lf 8265060184905422045248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 1071957876786708536) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 107212047974416) (lf 15972810800) (lf 5033287691)) (node (lf 1062944631225090188) (lf 14362001432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412305) (lf 85221278351368) (lf 53331750412305) (lf 53331750412305)) (node (lf 1067481769849749676) (lf 8559928836122088685576) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10035389090457605750796) (lf 13087637548) (lf 1153030367264423972) (lf 10035389090457605750796)) (node (lf 134702591025301) (lf 7527082322370501181480) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 972862741193359374) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7047159865) (lf 9002902895471056437256) (lf 7047159865) (lf 7047159865))) (node (node (lf 10330573011789929414664) (lf 16912769148) (lf 7969930289725995352120) (lf 10330573011789929414664)) (node (lf 4362575925) (lf 117659287601196) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 16846323828) (lf 16980353237) (lf 16980353237)) (node (lf 3424537) (lf 9002983962463372509196) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 8560226080294565445652) (lf 10000375941)) (node (lf 57727649128485) (lf 94563234840600) (lf 57727649128485) (lf 57727649128485)) (node (lf 5973286921) (lf 1135019264605519944) (lf 5973286921) (lf 5973286921)) (node (lf 7986864231) (lf 1130538759688732742) (lf 7986864231) (lf 7986864231))) (node (node (lf 81000834017446539126980612) (lf 116559171977240) (lf 130855172161606) (lf 81000834017446539126980612)) (node (lf 855780147877691534) (lf 783713201815928862) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 1107970729612066824) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 90169080578056) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 954862087988478004) (lf 1153022670817132582) (lf 14161191059)) (node (lf 16577405079) (lf 8265060171711282511912) (lf 16577405079) (lf 16577405079)) (node (lf 53332287332377) (lf 1130504671472320532) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445872513900345131228) (lf 8781713103371979554824) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1288081174635470870) (lf 6346436645261274316816) (lf 1153051259327840312) (lf 1288081174635470870)) (node (lf 1564735) (lf 963865983540854830) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 1098968479434702884) (lf 14967038111) (lf 14967038111)) (node (lf 3227941) (lf 129751902421006) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 936831191234248726) (lf 10134560903)) (node (lf 128104447385737) (lf 918833285130780696) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 116561923440716) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 1071975468972752984) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789811215) (lf 107212987547678) (lf 17181638744) (lf 43432789811215)) (node (lf 91880723694654925561987088) (lf 10603790366) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 134705007239381) (lf 137998104920076) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852433461) (lf 7305649318299359805448) (lf 7852433461) (lf 7852433461))) (node (node (lf 98966046916740) (lf 1135014321366990912) (lf 1153052357631524902) (lf 98966046916740)) (node (lf 3825639449) (lf 7822203208151649861676) (lf 3825639449) (lf 3825639449)) (node (lf 761931) (lf 738675561106538518) (lf 761931) (lf 761931)) (node (lf 3162371) (lf 91268860657676) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 7084333429808762830864) (lf 9003074066341757288518) (lf 1400995)) (node (lf 1441187619047702584) (lf 123156980039726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976714764496) (lf 1130531060959739942) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506479) (lf 7674674275065304383502) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 8707538824106122330132) (lf 1138821)) (node (lf 1368103) (lf 9664315408) (lf 1153049062452035672) (lf 1368103)) (node (lf 1459221260487163908) (lf 116560312827956) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1925315) (lf 134150821412912) (lf 1925315) (lf 1925315))) (node (node (lf 79791760605869319544422404) (lf 3408255) (lf 118758396592166) (lf 79791760605869319544422404)) (node (lf 59926672416781) (lf 1008918473160097816) (lf 59926672416781) (lf 59926672416781)) (node (lf 61029271330887) (lf 698134917183275016) (lf 61029271330887) (lf 61029271330887)) (node (lf 68726792233005) (lf 140754334679156) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187857) (lf 1134999476013858856) (lf 1153012775078117412) (lf 1187857)) (node (lf 93089501971846011145191444) (lf 7822194198753371848744) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748167) (lf 698140415144149006) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 1044909887320358920) (lf 16577880279) (lf 16577880279))) (node (node (lf 963857191810515078) (lf 117653516173347) (lf 1044953867785797680) (lf 963857191810515078)) (node (lf 1564851) (lf 918828887218683948) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 12349300792) (lf 8389402717) (lf 8389402717)) (node (lf 3326217) (lf 1098955282677366796) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 828743699055116308) (lf 1409359877)) (node (lf 26940786663461) (lf 810740295393411096) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047028807) (lf 1008911876090347584) (lf 7047028807) (lf 7047028807)) (node (lf 15906709733) (lf 936857584546742342) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 1008913528579162128) (lf 108863999754296) (lf 11476787339)) (node (lf 1433647) (lf 16912449560) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 891797947497889800) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 81372987424776) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 864786796906020910) (lf 1153049058962374692) (lf 114908697059469)) (node (lf 9002857885867424759972) (lf 9297969753449839362088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1107970730014720014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 8707800026287440527368) (lf 2072827) (lf 2072827))) (node (node (lf 10330573028832560971784) (lf 774698303697911824) (lf 9002947957855609290808) (lf 10330573028832560971784)) (node (lf 4094074925) (lf 138550008840236) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 2097403) (lf 6510338135) (lf 6510338135)) (node (lf 3440925) (lf 1153051256375050252) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3539297) (lf 1153049057888632852) (lf 1105927)) (node (lf 31339370061833) (lf 11543085080) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874249) (lf 1008922871206674504) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 1130522267685158992) (lf 7986798631) (lf 7986798631))) (node (node (lf 95117487743109) (lf 1335320) (lf 118761215164496) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 810734799580200990) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 698136016963354636) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 108860778528776) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677893651) (lf 12080021539) (lf 7969930279830390702118) (lf 1677893651)) (node (lf 855785096216887446) (lf 11274928168) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510288969) (lf 1130517865612050452) (lf 6510288969) (lf 6510288969)) (node (lf 9335178535360133824700) (lf 1153052355618258952) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 855771350710796430) (lf 7527028265980833103888) (lf 7969930297422576746566) (lf 855771350710796430)) (node (lf 4228243487) (lf 112161863598126) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348696) (lf 140748495478820) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162407) (lf 6125057700878335901710) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 91270471270436) (lf 11208351879)) (node (lf 1044928033423917192) (lf 1135006070465789976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724082829) (lf 138552156323916) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638249700) (lf 1130533264412213352) (lf 15638249700) (lf 15638249700))) (node (node (lf 43433863667727) (lf 1134996726899245086) (lf 135255500439656) (lf 43433863667727)) (node (lf 1466419) (lf 963857187447881758) (lf 1466419) (lf 1466419)) (node (lf 990910679573217428) (lf 1130512367516958732) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 134706483601589) (lf 8781388844198808289288) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 954862087049461892) (lf 10939383880) (lf 1044936275599491120) (lf 954862087049461892)) (node (lf 3825541145) (lf 9297942734051098345516) (lf 3825541145) (lf 3825541145)) (node (lf 1810643) (lf 828747553654112278) (lf 1810643) (lf 1810643)) (node (lf 3227907) (lf 114358605185036) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414894044227608610) (lf 7822203192758487072784) (lf 1153055658313941062) (lf 88255274414894044227608610)) (node (lf 141300197744825) (lf 8265006135112823734324) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214430691536) (lf 1130537658029604902) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3391797) (lf 1153022669206519822) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 114359142055956) (lf 1138823)) (node (lf 10847144904496058220550) (lf 138548129792016) (lf 9003083083436616695896) (lf 10847144904496058220550)) (node (lf 56630151028807) (lf 123157382692916) (lf 56630151028807) (lf 56630151028807)) (node (lf 8929278100447367282850) (lf 891813891691561016) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454789) (lf 3539327) (lf 135251071254566) (lf 92918464454789)) (node (lf 90673421184014633310388236) (lf 117653516173336) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100949364644900102929465358) (lf 698139315229851656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639757) (lf 7674476113383164837896) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175854089) (lf 864785697394393132) (lf 1071946878650023972) (lf 26939175854089)) (node (lf 101716973740197) (lf 7084333443002902364200) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 747682759824424974) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913369) (lf 140746615554056) (lf 7986913369) (lf 7986913369))) (node (node (lf 31337759301641) (lf 1135023665269669972) (lf 1099008059235991600) (lf 31337759301641)) (node (lf 1466539) (lf 963864884029276204) (lf 1466539) (lf 1466539)) (node (lf 761941) (lf 16846028880) (lf 761941) (lf 761941)) (node (lf 3375377) (lf 7969885229540465754124) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 140747420860436) (lf 2483134469)) (node (lf 31339370061863) (lf 963862685005709336) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120453641) (lf 8265105220901695832128) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 1044943975603830854) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 89620801110040) (lf 130854232637496) (lf 1155085)) (node (lf 61026184060943) (lf 92369580261406) (lf 61026184060943) (lf 61026184060943)) (node (lf 15034097868) (lf 1130522262853320712) (lf 15034097868) (lf 15034097868)) (node (lf 7449731119) (lf 7674512142180183867400) (lf 7449731119) (lf 7449731119))) (node (node (lf 936828446616682632) (lf 107214061289518) (lf 972868784883105830) (lf 936828446616682632)) (node (lf 9002857885867424645268) (lf 918826688061177896) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348809) (lf 16845537300) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436585663037500) (lf 1153035862943596552) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 156134677839884) (lf 79170071887888) (lf 8707836081472738623544) (lf 156134677839884)) (node (lf 8389107757) (lf 8264952088618760306734) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 828752501791981604) (lf 6376054863) (lf 6376054863)) (node (lf 3359007) (lf 90169483231246) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 108861718052886) (lf 4764803079)) (node (lf 101716168335525) (lf 918829986595848216) (lf 101716168335525) (lf 101716168335525)) (node (lf 12175328513094859710474) (lf 1135024762163740744) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 15638257863) (lf 1071971070926241872) (lf 15638257863) (lf 15638257863))) (node (node (lf 774698310208405636) (lf 756694358199435294) (lf 134154378182736) (lf 774698310208405636)) (node (lf 26941189365777) (lf 7527136360068471586846) (lf 26941189365777) (lf 26941189365777)) (node (lf 7852466261) (lf 1130485979237498892) (lf 7852466261) (lf 7852466261)) (node (lf 8389566579) (lf 129751499767816) (lf 8389566579) (lf 8389566579))) (node (node (lf 3556974613) (lf 1135014320561684532) (lf 9002947947960004640806) (lf 3556974613)) (node (lf 1107989974287171734) (lf 117659019165736) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123709622509781) (lf 1130531059751780372) (lf 123709622509781) (lf 123709622509781)) (node (lf 1720439936224313406) (lf 1152999579327774732) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 8191210140077751713934) (lf 6641602564839673528336) (lf 9002947965552190685254) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 11677581358) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179345) (lf 1130504672680280102) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309863) (lf 7674593210272011567118) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 114360215797796) (lf 13356032135)) (node (lf 3154485291) (lf 954868679756480536) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472298815690) (lf 1135024762163740750) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15638249640) (lf 1108013062084804712) (lf 15638249640) (lf 15638249640))) (node (node (lf 96216999387275) (lf 783718705078321192) (lf 135255768875116) (lf 96216999387275)) (node (lf 16308936883) (lf 8265096195010743402526) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269854716052) (lf 1130522263121756172) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 134705544077493) (lf 6789149491433807593480) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 17044108140551) (lf 123158389325896) (lf 972886377069330480) (lf 17044108140551)) (node (lf 106115288703145) (lf 8264952087519248678956) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827027) (lf 1130517865746268182) (lf 1827027) (lf 1827027)) (node (lf 3326211) (lf 130851279847436) (lf 3326211) (lf 3326211))) (node (node (lf 99517413531813) (lf 810727102596153360) (lf 9002983999846767853648) (lf 99517413531813)) (node (lf 1153027620231151800) (lf 954862082686779444) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876647) (lf 140754334040102) (lf 876647) (lf 876647)) (node (lf 3506491) (lf 8707800029585975410702) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 130851816718356) (lf 1204363)) (node (lf 127005338443943) (lf 864777994168942616) (lf 1153055660595642472) (lf 127005338443943)) (node (lf 127008023044231) (lf 963875879145504832) (lf 127008023044231) (lf 127008023044231)) (node (lf 860261) (lf 1130522266074546232) (lf 860261) (lf 860261))) (node (node (lf 92368171745412) (lf 783715955024183312) (lf 13959299120) (lf 92368171745412)) (node (lf 130303739125901) (lf 963886874261880856) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412365) (lf 738675560167014408) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307497500845) (lf 78074452492296) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361882121) (lf 963864884028997667) (lf 9002839860469435924516) (lf 44531361882121)) (node (lf 103916265447573) (lf 8264925063722461151272) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 891797947900542990) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986683961) (lf 7674737322161552801800) (lf 7986683961) (lf 7986683961))) (node (node (lf 48929945329673) (lf 15033720928) (lf 140753863868464) (lf 48929945329673)) (node (lf 2056363) (lf 8265096202707324796972) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 16846225512) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 8707800028486463782924) (lf 3162391) (lf 3162391)))) (node (node (node (lf 303109) (lf 3440987) (lf 8781478922788425629716) (lf 303109)) (node (lf 57728185999399) (lf 810742494416699416) (lf 57728185999399) (lf 57728185999399)) (node (lf 5973352521) (lf 9298167925027583557696) (lf 5973352521) (lf 5973352521)) (node (lf 7449944167) (lf 1130534361642156102) (lf 7449944167) (lf 7449944167))) (node (node (lf 5167521805) (lf 105557411520536) (lf 114362497499206) (lf 5167521805)) (node (lf 91277957943850287122169870) (lf 94568603549726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 1071941932593037320) (lf 1728595) (lf 1728595)) (node (lf 131407344877742) (lf 82472499068936) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 1135014320159031342) (lf 140748628820006) (lf 1204243)) (node (lf 12819308711) (lf 1008898681950765096) (lf 12819308711) (lf 12819308711)) (node (lf 48934106505241) (lf 1130494775867523092) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224719085) (lf 9076770936559321677832) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1279072875734794252) (lf 6641539514444890226704) (lf 8707908139066776682552) (lf 1279072875734794252)) (node (lf 16980123837) (lf 7896071250339426730030) (lf 16980123837) (lf 16980123837)) (node (lf 6375989279) (lf 1130531060825522212) (lf 6375989279) (lf 6375989279)) (node (lf 3490079) (lf 108861181181966) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3309929) (lf 135249997512726) (lf 2617434119)) (node (lf 128105521160359) (lf 11677319192) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 954875276826361932) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 1107999867945271376) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891447050372) (lf 864780749256523806) (lf 129756868477016) (lf 918828891447050372)) (node (lf 35737416605737) (lf 105563719991326) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632852) (lf 1130493675819008012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566565) (lf 17180983304) (lf 8389566565) (lf 8389566565))) (node (node (lf 5704687637) (lf 1008911880586788928) (lf 8707836071577133973542) (lf 5704687637)) (node (lf 35737953542169) (lf 138549740404776) (lf 35737953542169) (lf 35737953542169)) (node (lf 15034163414) (lf 1130537656821645332) (lf 15034163414) (lf 15034163414)) (node (lf 141304157438144) (lf 8707529812508821061644) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 352291) (lf 774698305979777040) (lf 8781623065464292442182) (lf 352291)) (node (lf 12819226783) (lf 9298113871936450363438) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474265) (lf 1130517866820010022) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457325) (lf 891790796242944014) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40133315338245) (lf 3391869) (lf 130852890460196) (lf 40133315338245)) (node (lf 11745452171) (lf 1135012667535654936) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472298815628) (lf 117661971955796) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 7449960523) (lf 1130537662727225452) (lf 7449960523) (lf 7449960523))) (node (node (lf 96217938911371) (lf 918826693899681832) (lf 135256305746036) (lf 96217938911371)) (node (lf 31339638579221) (lf 9298122870339612098590) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254295) (lf 1130533258238197772) (lf 65426915254295) (lf 65426915254295)) (node (lf 1103514964915290292) (lf 8560036922513145774088) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10256777031044682629126) (lf 1008918477656555596) (lf 1098987168514752560) (lf 10256777031044682629126)) (node (lf 516147) (lf 7527136367765052981292) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 1098963531296833558) (lf 1728715) (lf 1728715)) (node (lf 3482023) (lf 6789140486433576091660) (lf 3482023) (lf 3482023))) (node (node (lf 99517413499013) (lf 7527136352371890192400) (lf 8781713142954398154832) (lf 99517413499013)) (node (lf 1630403) (lf 1135006070465953844) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 138001997414448) (lf 1990885) (lf 1990885)) (node (lf 3440961) (lf 8560262105793049591822) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 9076870019049658892302) (lf 90119)) (node (lf 8412490009117514285188) (lf 1008885487811231760) (lf 8781695132953935151192) (lf 8412490009117514285188)) (node (lf 1459221260487196744) (lf 12080234548) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 1892547) (lf 138004279394352) (lf 1892547) (lf 1892547))) (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 101166210285606) (lf 79790579942186610048679940)) (node (lf 24741897609229) (lf 589848) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 9298167937122211463254) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 140753461534830) (lf 15772246187) (lf 15772246187))) (node (node (lf 783713206245908618) (lf 1008898686447255592) (lf 7969741127546529169444) (lf 783713206245908618)) (node (lf 64325255864357) (lf 774711499716657192) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 1130538755796418572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974951) (lf 891787497708060680) (lf 974951) (lf 974951))) (node (node (lf 118208171532423) (lf 1135019267223158860) (lf 1071971067906097200) (lf 118208171532423)) (node (lf 1548459) (lf 94563235069996) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 16845684774) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211529) (lf 828739301008605196) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 8707601874500905631764) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 1008893184392282136) (lf 1153056760912593012) (lf 15503581351)) (node (lf 1035945575395639430) (lf 112163071557696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 958565) (lf 1130534360702631992) (lf 958565) (lf 958565))) (node (node (lf 9597722763) (lf 918823943845543952) (lf 16375513136) (lf 9597722763)) (node (lf 1062952877763674252) (lf 1135024762163740696) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395977) (lf 137997836484616) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135037413930401964) (lf 8707502788712033533960) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10035389090457605750792) (lf 1135001675037114412) (lf 8560262117887677497380) (lf 10035389090457605750792)) (node (lf 134702859460757) (lf 7822230227550390878248) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061571222) (lf 1044920335231418382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338862694456) (lf 1153030365385375752) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10330573028832560988180) (lf 16913031292) (lf 8560226100085774745656) (lf 10330573028832560988180)) (node (lf 4362575917) (lf 9298122878036193493036) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 16510050422) (lf 16980353229) (lf 16980353229)) (node (lf 3490073) (lf 8707908114877520871436) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 8707800032884510294036) (lf 11074117765)) (node (lf 31338833158153) (lf 954857684640038936) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047028745) (lf 117653516173384) (lf 7047028745) (lf 7047028745)) (node (lf 7449927751) (lf 140750777180230) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 116561319460888) (lf 134153707094086) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 7895990176750040891422) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 1130538755527983112) (lf 16309199059) (lf 16309199059)) (node (lf 7986896979) (lf 91268592222216) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161207443) (lf 963869287243235380) (lf 7674737338654227218470) (lf 14161207443)) (node (lf 16577355927) (lf 112161460944936) (lf 16577355927) (lf 16577355927)) (node (lf 5973385289) (lf 891797948303196180) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131196) (lf 9003074032256896827400) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1288081174635470862) (lf 6420223621556246741008) (lf 9076897063737167347768) (lf 1288081174635470862)) (node (lf 4362592303) (lf 1008901980485648430) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130537657895387172) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 130851414065166) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208302727) (lf 3162479) (lf 7674674279463350894614) (lf 11208302727)) (node (lf 128105521160329) (lf 963869282075574296) (lf 128105521160329) (lf 128105521160329)) (node (lf 7315496973) (lf 8265105227498765598796) (lf 7315496973) (lf 7315496973)) (node (lf 1908841) (lf 1130534362850115672) (lf 1908841) (lf 1908841))) (node (node (lf 43433863553039) (lf 954852741804097566) (lf 129757942218856) (lf 43433863553039)) (node (lf 11215841098488869093392) (lf 1134993975838048286) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237781) (lf 828747552983023628) (lf 121510599237781) (lf 121510599237781)) (node (lf 68727329169461) (lf 7969732104954111623176) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 116558232961156) (lf 112155286896675) (lf 891813885987192880) (lf 116558232961156)) (node (lf 35737953443865) (lf 7895990184446622285868) (lf 35737953443865) (lf 35737953443865)) (node (lf 680011) (lf 747682760361295894) (lf 680011) (lf 680011)) (node (lf 3187075) (lf 9395634188) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 783705504831881232) (lf 1153051260267364422) (lf 1466531)) (node (lf 1441187619047702576) (lf 9298167915131978907694) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214564942040) (lf 1130533259983028262) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178801) (lf 8707691943194918322190) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 90169885884436) (lf 1204357)) (node (lf 10846892702916925472774) (lf 116557896908816) (lf 8781713147352444665944) (lf 10846892702916925472774)) (node (lf 1459221260487196676) (lf 8265105214304626065460) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1925283) (lf 138005084799024) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605869320014209030) (lf 3441023) (lf 127554489745446) (lf 79791760605869320014209030)) (node (lf 59926403915789) (lf 13690830872) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232104501263) (lf 1130480481410842632) (lf 52232104501263) (lf 52232104501263)) (node (lf 13429788191944845590572) (lf 140753998405750) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9346855575561) (lf 783720904101576748) (lf 828752495148138532) (lf 9346855575561)) (node (lf 93091568025198314593337380) (lf 7895981175048344272936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748119) (lf 10403037198) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 1062924286098276360) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 1597518) (lf 1062968266563715120) (lf 13745439023113)) (node (lf 1564843) (lf 7822338316140471222316) (lf 1564843) (lf 1564843)) (node (lf 794717) (lf 13288824902) (lf 794717) (lf 794717)) (node (lf 3195149) (lf 140746883989516) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 1062930883168043028) (lf 2483101701)) (node (lf 31338833174565) (lf 864783491727163416) (lf 31338833174565) (lf 31338833174565)) (node (lf 4899528713) (lf 12885540928) (lf 4899528713) (lf 4899528713)) (node (lf 16443580645) (lf 1130517868967493702) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 9663963152) (lf 114361557975096) (lf 13624270987)) (node (lf 26941189349415) (lf 7084306415907579953182) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396576851988690042896) (lf 1130512367248523272) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7449960527) (lf 6051198663690790535176) (lf 7449960527) (lf 7449960527))) (node (node (lf 114908697059465) (lf 107214061240366) (lf 1153051257985663012) (lf 114908697059465)) (node (lf 9002857885867424759956) (lf 864783492666884136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 698140415546802196) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 8781587002582412951560) (lf 2056435) (lf 2056435))) (node (node (lf 1302683) (lf 783705503086870544) (lf 9076734934150581715000) (lf 1302683)) (node (lf 499765) (lf 810743595270570030) (lf 499765) (lf 499765)) (node (lf 6510338127) (lf 747687708499165220) (lf 6510338127) (lf 6510338127)) (node (lf 3473693) (lf 9003083041655174840332) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1153055654958497812) (lf 1006706695)) (node (lf 57728186064937) (lf 1135001672419213336) (lf 57728186064937) (lf 57728186064937)) (node (lf 57730333745161) (lf 14227767368) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 1044949473161969744) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787525) (lf 1597464) (lf 127557308317776) (lf 112709673787525)) (node (lf 8781505959233624260750) (lf 7896017198347805163550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 698139315498287116) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 114358336749576) (lf 16577880275) (lf 16577880275))) (node (node (lf 3556941843) (lf 12080930868) (lf 8560226090190170095654) (lf 3556941843)) (node (lf 1107989974287270054) (lf 1134999473396236328) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332287234073) (lf 972862741596012564) (lf 53332287234073) (lf 53332287234073)) (node (lf 210014640652382) (lf 78074720927756) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 999886538786652302) (lf 756683907470262288) (lf 8560226107782356140102) (lf 999886538786652302)) (node (lf 516143) (lf 954858784151945262) (lf 516143) (lf 516143)) (node (lf 1585320401457348688) (lf 91269867372582) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211559) (lf 8560027918612425900046) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 11006246948) (lf 13355835527)) (node (lf 1044936279962468488) (lf 105557948629016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886871693) (lf 14227767374) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108541542568) (lf 1071984265065775208) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81604190059559036492267526) (lf 1135014319085289502) (lf 17181769832) (lf 81604190059559036492267526)) (node (lf 3557187603) (lf 1008893184392675358) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834406036) (lf 936833944040112140) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 9002749773083725561864) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 116560313360516) (lf 13086867528) (lf 1062950674377408560) (lf 116560313360516)) (node (lf 12953526453) (lf 7527082324569524437036) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 891797948437413910) (lf 1810635) (lf 1810635)) (node (lf 3252619) (lf 118756651761676) (lf 3252619) (lf 3252619))) (node (node (lf 88255274378863047984037892) (lf 95667175669776) (lf 8560262142076933308496) (lf 88255274378863047984037892)) (node (lf 141300197728441) (lf 105565196386356) (lf 141300197728441) (lf 141300197728441)) (node (lf 843877) (lf 1107976778201088038) (lf 843877) (lf 843877)) (node (lf 3424565) (lf 7674737325460087685134) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 118757188632596) (lf 1204359)) (node (lf 10847144907794593103878) (lf 774706000279355416) (lf 9076897081329353392216) (lf 10847144907794593103878)) (node (lf 12027736546106405347334) (lf 9298167918430513791028) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1876069) (lf 1130512370469748792) (lf 1876069) (lf 1876069))) (node (node (lf 756683911430455428) (lf 878288798419763216) (lf 17181229094) (lf 756683911430455428)) (node (lf 90673421238059478307651596) (lf 123151745400856) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644899552838074382) (lf 1130484879457419272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639725) (lf 8559919828922833928200) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361898505) (lf 94568939323436) (lf 1098968476816900132) (lf 44531361898505)) (node (lf 134702591025331) (lf 783718698971414568) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415303) (lf 1130494775464869902) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913337) (lf 7674674271766769500168) (lf 7986913337) (lf 7986913337))) (node (node (lf 48929945346057) (lf 1135024764781297750) (lf 140753326932016) (lf 48929945346057)) (node (lf 1466523) (lf 1008900880974069804) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 14496784472) (lf 8389369933) (lf 8389369933)) (node (lf 3408145) (lf 9002902897670079692812) (lf 3408145) (lf 3408145)))) (node (node (node (lf 106501) (lf 3424599) (lf 7305739396888977145876) (lf 106501)) (node (lf 26940786663433) (lf 1008898681950502936) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745223) (lf 117660629778496) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 1130531063107223622) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020005387) (lf 94568939094040) (lf 134152767569976) (lf 3020005387)) (node (lf 61026049777679) (lf 6641602572536254922782) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027423888) (lf 1044920334828765192) (lf 14027423888) (lf 14027423888)) (node (lf 13503516619794991923246) (lf 8559955857719852957704) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 114358941237388) (lf 11678277678) (lf 1044926379994775590) (lf 114358941237388)) (node (lf 12416606375) (lf 92364211814440) (lf 12416606375) (lf 12416606375)) (node (lf 6510288983) (lf 738675560972320788) (lf 6510288983) (lf 6510288983)) (node (lf 1711436585662906428) (lf 8560262102494514708488) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 156136825323532) (lf 9663873040) (lf 8781623057767711047736) (lf 156136825323532)) (node (lf 1024061) (lf 98967723868206) (lf 1024061) (lf 1024061)) (node (lf 778327) (lf 891802896575283236) (lf 778327) (lf 778327)) (node (lf 3408159) (lf 91268994875406) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543626759) (lf 3178857) (lf 114359276273686) (lf 1543626759)) (node (lf 92919941079177) (lf 95662746484760) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772262603) (lf 15033172040) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 1130534362313244752) (lf 15638257831) (lf 15638257831))) (node (node (lf 918813498284261508) (lf 774708756708950046) (lf 135253889826896) (lf 918813498284261508)) (node (lf 35737416622121) (lf 864777995108745246) (lf 35737416622121) (lf 35737416622121)) (node (lf 5973385237) (lf 10403020812) (lf 5973385237) (lf 5973385237)) (node (lf 7852679221) (lf 130851011411976) (lf 7852679221) (lf 7852679221))) (node (node (lf 5704458261) (lf 107215269199936) (lf 9076734924254977064998) (lf 5704458261)) (node (lf 1107989973884518550) (lf 9298122875837170237480) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123159866687700) (lf 1130533258775068692) (lf 123159866687700) (lf 123159866687700)) (node (lf 141304224555201) (lf 81373255860236) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1335331) (lf 7084324422609508073488) (lf 1153035867104346182) (lf 1335331)) (node (lf 12953575583) (lf 1135002771931119662) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490649) (lf 891803996086911014) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326247) (lf 7969741115451901263886) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 118758262374436) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 963875879145439256) (lf 11745468587) (lf 11745468587)) (node (lf 990906280989769868) (lf 15033172046) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15638233256) (lf 1130538761970434152) (lf 15638233256) (lf 15638233256))) (node (node (lf 87420906365063) (lf 810740302842593320) (lf 17181802604) (lf 87420906365063)) (node (lf 1466515) (lf 116558836432926) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 1044920335097200652) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980628) (lf 7305658325498614562824) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 47830836387863) (lf 1335368) (lf 1044943972181000240) (lf 47830836387863)) (node (lf 105565532881064) (lf 98967589650476) (lf 105565532881064) (lf 105565532881064)) (node (lf 1827019) (lf 1044920335768289302) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 134149814779916) (lf 3350935) (lf 3350935))) (node (node (lf 95119098552453) (lf 810727102998806544) (lf 9076770976141740277840) (lf 95119098552453)) (node (lf 140750441922748) (lf 963869282075738164) (lf 140750441922748) (lf 140750441922748)) (node (lf 13060808272824844976162) (lf 101165472088112) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3350935) (lf 8781587005880947834894) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3359055) (lf 134150351650836) (lf 1335435)) (node (lf 11342766215) (lf 86866250678296) (lf 1153056760107286632) (lf 11342766215)) (node (lf 126458200121538) (lf 1008911876090298432) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047258149) (lf 1044936279022436408) (lf 7047258149) (lf 7047258149))) (node (node (lf 92368641532038) (lf 878297594512916496) (lf 14496235568) (lf 92368641532038)) (node (lf 130303739076749) (lf 1008922871206674456) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523155985) (lf 1130493675550572552) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127393965) (lf 6051171642093026263048) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44533509398541) (lf 1008900885470511148) (lf 1153022670682914852) (lf 44533509398541)) (node (lf 134702859493557) (lf 95668786282536) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116164759) (lf 1130512367651176462) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852597337) (lf 7969885227341442498568) (lf 7852597337) (lf 7852597337))) (node (node (lf 48932092846101) (lf 15033983072) (lf 7674737348549831868472) (lf 48932092846101)) (node (lf 2056347) (lf 116559775957036) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 15838961772) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 1153035863212032012) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 9002839851673342902292) (lf 9463472261)) (node (lf 57727112241161) (lf 864785690750451736) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047094345) (lf 138551351017536) (lf 7047094345) (lf 7047094345)) (node (lf 7986815079) (lf 1098987171132375110) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217707533) (lf 105564055535640) (lf 118760544075846) (lf 42334217707533)) (node (lf 131403384971431) (lf 7084333437505344225310) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 1130534357481406472) (lf 5839167571) (lf 5839167571)) (node (lf 16040935598) (lf 6124994647185017716744) (lf 16040935598) (lf 16040935598))) (node (node (lf 1543675923) (lf 864790095440904244) (lf 7674674288259443916838) (lf 1543675923)) (node (lf 16577454265) (lf 11274879016) (lf 16577454265) (lf 16577454265)) (node (lf 5973401625) (lf 85222083657748) (lf 5973401625) (lf 5973401625)) (node (lf 141304224719037) (lf 1153040260990173192) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1302559) (lf 7084261372214724771856) (lf 9003056044246666379320) (lf 1302559)) (node (lf 12685058221) (lf 8265006131814288850990) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 1062939682415673380) (lf 778271) (lf 778271)) (node (lf 3522847) (lf 114358739402766) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3342697) (lf 17181098006) (lf 4764917767)) (node (lf 128104447402121) (lf 1135002771930857496) (lf 128104447402121) (lf 128104447402121)) (node (lf 5167996941) (lf 13690847308) (lf 5167996941) (lf 5167996941)) (node (lf 16577781959) (lf 1130538760359821392) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891648401540) (lf 107212987498526) (lf 130856380121176) (lf 918828891648401540)) (node (lf 26941055115281) (lf 86866653675550) (lf 26941055115281) (lf 26941055115281)) (node (lf 134704738771155) (lf 747682759690207244) (lf 134704738771155) (lf 134704738771155)) (node (lf 8389566549) (lf 6125057697579801018376) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980840614172431630340) (lf 1008913531800387648) (lf 8781623047872106397734) (lf 83418980840614172431630340)) (node (lf 4362543157) (lf 6641611587432091074604) (lf 4362543157) (lf 4362543157)) (node (lf 15034163412) (lf 1130538756333289492) (lf 15034163412) (lf 15034163412)) (node (lf 141304157438144) (lf 9002677717688710758412) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 417827) (lf 7822194185559232315408) (lf 1153040265150922822) (lf 417827)) (node (lf 1581121) (lf 8265105211006091182126) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 972868789379727398) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359023) (lf 936826793187737614) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 134151425392676) (lf 22541666230281)) (node (lf 15772016811) (lf 5235081240) (lf 15772016811) (lf 15772016811)) (node (lf 52232238784583) (lf 123159530176596) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040960235) (lf 1099009161364930670) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 918841537642201128) (lf 17181868148) (lf 96217938911367)) (node (lf 64325255864371) (lf 123155906297886) (lf 64325255864371) (lf 64325255864371)) (node (lf 47834326425623) (lf 1071941932861472780) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298262528114529304756) (lf 8707610875103090622472) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671546515) (lf 1008918479804039244) (lf 140750776483888) (lf 10671546515)) (node (lf 417835) (lf 7896071249239915102252) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 1130537656955863062) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 9002749775282748817420) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 864770298527350800) (lf 9003074071839315427408) (lf 125906229502117)) (node (lf 1663171) (lf 918833285265195060) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 114359611818032) (lf 1876163) (lf 1876163)) (node (lf 3473729) (lf 8707836058382994440206) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3195205) (lf 1153052356020912142) (lf 9518673074317735018500)) (node (lf 8412526037914533249156) (lf 9664266256) (lf 9003056061838852423768) (lf 8412526037914533249156)) (node (lf 1459212463857270788) (lf 1135006070466002996) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1892515) (lf 138004547862576) (lf 1892515) (lf 1892515))) (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 108862791794726) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 138546787188760) (lf 26941055082509) (lf 26941055082509)) (node (lf 43435743043599) (lf 138552827412566) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 140754334629998) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908614) (lf 11275624488) (lf 8560036937906308562980) (lf 783713206245908614)) (node (lf 64325255864341) (lf 7527046293573482151976) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 140747891376140) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974935) (lf 936823494652854280) (lf 974935) (lf 974935))) (node (node (lf 14429708439) (lf 1135019269370642508) (lf 1098992666072973360) (lf 14429708439)) (node (lf 1548443) (lf 11543314476) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 1269808) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 936825693676109836) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3293523) (lf 6789149498030877360148) (lf 1089541)) (node (lf 8486285992611741450374) (lf 10603446296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 954868679756595264) (lf 5436416071) (lf 5436416071)) (node (lf 7852564517) (lf 1130537659237564472) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 918841536031588368) (lf 16509747248) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 15033171992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388905489) (lf 828747552714588168) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298226494919463764140) (lf 8781289765007005958152) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10035389090457605734408) (lf 1135014320024813612) (lf 8707836070477622345764) (lf 10035389090457605734408)) (node (lf 134702322458773) (lf 8264952085320225423400) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 1071941932995690510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693418338057388088) (lf 7969930263337716285448) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 84628054252196339615170568) (lf 711647907975200784) (lf 8707800052675719594040) (lf 84628054252196339615170568)) (node (lf 532541) (lf 123156845821996) (lf 532541) (lf 532541)) (node (lf 1135030266232471756) (lf 16846340214) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3375389) (lf 9003056020057410568204) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 9076734914359372414996) (lf 11074183301)) (node (lf 57728185999397) (lf 963864884028997656) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333810761) (lf 639048) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 140754334302278) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787531) (lf 123156241842200) (lf 135253218738246) (lf 112709673787531)) (node (lf 1071952929991475342) (lf 8264925058224903012382) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 140747891343368) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 9127198728) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 1008905283517022260) (lf 7969885243834116915238) (lf 7748434236364146507923)) (node (lf 16577454231) (lf 9298077839840896450600) (lf 16577454231) (lf 16577454231)) (node (lf 48933972287513) (lf 1130512368053829652) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445872513900345000124) (lf 1153051256106614792) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551960982613777367054) (lf 6641584550441164013584) (lf 1153055657374416952) (lf 10551960982613777367054)) (node (lf 4362592287) (lf 11677532206) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 1107975678689460260) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309861) (lf 135249460641806) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 8707800033984021921814) (lf 13355786375)) (node (lf 828755251310133384) (lf 1008905279020367896) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939109294114947084) (lf 117661435084876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047028777) (lf 1130537661385048152) (lf 7047028777) (lf 7047028777))) (node (node (lf 43432789794827) (lf 10940039198) (lf 130857453863016) (lf 43432789794827)) (node (lf 11215908654132681310224) (lf 8265060166213724373022) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 134704738771093) (lf 1130504670935449612) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576213) (lf 8560027915313891016712) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116560313360530) (lf 112161125400648) (lf 936849882931986480) (lf 116560313360530)) (node (lf 4362543145) (lf 8264925065921484406828) (lf 4362543145) (lf 4362543145)) (node (lf 1558297154291384394) (lf 1130494776001740822) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3195139) (lf 101164465455116) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 7527055287578597376016) (lf 9076870049835984470086) (lf 1351717)) (node (lf 1441187619047669808) (lf 138550143057966) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1153045214564942032) (lf 1071947981182058534) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211569) (lf 8781478919489890746382) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 9932505108) (lf 1335429)) (node (lf 10847144907794660253730) (lf 117657408552976) (lf 9003074076237361938520) (lf 10847144907794660253730)) (node (lf 1630279) (lf 117659824472116) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 138005219033136) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605869320014209028) (lf 3473791) (lf 129753513033766) (lf 79791760605869320014209028)) (node (lf 90671650296583557193433100) (lf 1135019264605519896) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61028197523471) (lf 698136016694919176) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429720636300764741676) (lf 140754334695542) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 26939175854093) (lf 810742501865848876) (lf 1044925280483147812) (lf 26939175854093)) (node (lf 93091568025198314593337364) (lf 8264916056523206393896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881991) (lf 16845488142) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805928259798) (lf 1071931485487235080) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 31337759301653) (lf 138551552344142) (lf 1071975465952673840) (lf 31337759301653)) (node (lf 1564827) (lf 7896125292435443646508) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 16845946950) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 8707691942095406694412) (lf 3244301) (lf 3244301)))) (node (node (node (lf 73733) (lf 3539285) (lf 1071938082557001748) (lf 73733)) (node (lf 22542605918217) (lf 92363808899096) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852103) (lf 8265096213702441074752) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 972886381565771846) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624500363) (lf 10939924496) (lf 118759604551736) (lf 13624500363)) (node (lf 26941189316623) (lf 756691603649003550) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632368042000) (lf 936833943771676680) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7449927759) (lf 6124985639985762959368) (lf 7449927759) (lf 7449927759))) (node (node (lf 114908697043081) (lf 918829992434565166) (lf 828753594659766310) (lf 114908697043081)) (node (lf 9002839869819446395028) (lf 8265006128515753967656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401685) (lf 1130485979774369812) (lf 5973401685) (lf 5973401685)) (node (lf 2056427) (lf 9002947931467330224136) (lf 2056427) (lf 2056427))) (node (node (lf 1269907) (lf 864770297587499024) (lf 1153035866164822072) (lf 1269907)) (node (lf 8389107765) (lf 7822230230848925761582) (lf 8389107765) (lf 8389107765)) (node (lf 794719) (lf 1130494776941264932) (lf 794719) (lf 794719)) (node (lf 3490077) (lf 7674512145478718750734) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3228003) (lf 1153056754470141972) (lf 1543577607)) (node (lf 57727649128457) (lf 864786790262095896) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 1135023662652096584) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 1130531063778312272) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552868493) (lf 138549404860440) (lf 129756331606096) (lf 112711552868493)) (node (lf 26941189365801) (lf 8264952079822667284510) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 1130484879725854732) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 118756383326216) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704425491) (lf 13087703092) (lf 8707800042780114944038) (lf 5704425491)) (node (lf 1107989974287270038) (lf 116559507521576) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510288921) (lf 1130522263658627092) (lf 6510288921) (lf 6510288921)) (node (lf 210014640521278) (lf 6789041407241773760524) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 999903581552459926) (lf 92368640737296) (lf 8707800060372300988486) (lf 999903581552459926)) (node (lf 516127) (lf 963865983540903982) (lf 516127) (lf 516127)) (node (lf 1585320401457315920) (lf 137999849750566) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227943) (lf 8781388847497343172622) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 101166076067876) (lf 11208417415)) (node (lf 1044936279962452104) (lf 918839882200645656) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 121510062301325) (lf 1008923970718318670) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108541542568) (lf 1130534363923857512) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81605370723237347941498886) (lf 774711505823563816) (lf 130857722298476) (lf 81605370723237347941498886)) (node (lf 1482931) (lf 10603839518) (lf 1482931) (lf 1482931)) (node (lf 1098997070630109332) (lf 1130517865075179532) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139104664461493) (lf 1153011673687425032) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 116561319460936) (lf 140749836845104) (lf 1237015)) (node (lf 12416622761) (lf 810742496161595436) (lf 12416622761) (lf 12416622761)) (node (lf 2056413) (lf 1130512368188047382) (lf 2056413) (lf 2056413)) (node (lf 3260675) (lf 127552744914956) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414891845003001860) (lf 9297942718657935556624) (lf 8707836094666878156880) (lf 88255274414891845003001860)) (node (lf 106115624304824) (lf 918833285130944564) (lf 106115624304824) (lf 106115624304824)) (node (lf 876645) (lf 1130538757541249062) (lf 876645) (lf 876645)) (node (lf 3359035) (lf 7969885230639977381902) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 127553281785876) (lf 1335431)) (node (lf 11745435815) (lf 783713199668314136) (lf 9003074085033454960744) (lf 11745435815)) (node (lf 12027736550504451858438) (lf 138550545711156) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7315726437) (lf 936849887965347896) (lf 7315726437) (lf 7315726437))) (node (node (lf 79174032212100) (lf 756694357259911184) (lf 12348489776) (lf 79174032212100)) (node (lf 90673421238059478307602444) (lf 639000) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 10402988040) (lf 1712209) (lf 1712209)) (node (lf 130307900154029) (lf 8707493781512778776584) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44533509398543) (lf 107213927022636) (lf 8560118002699601379364) (lf 44533509398543)) (node (lf 134702322573477) (lf 7527055300772736909352) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441649815) (lf 85221681004558) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986815065) (lf 8560117987306438590472) (lf 7986815065) (lf 7986815065))) (node (node (lf 48932092846103) (lf 1135024766928781398) (lf 1108016358136594480) (lf 48932092846103)) (node (lf 2056371) (lf 11543363628) (lf 2056371) (lf 2056371)) (node (lf 761933) (lf 16846094424) (lf 761933) (lf 761933)) (node (lf 3457297) (lf 1153030365653811212) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 7674674278363839266836) (lf 2483200005)) (node (lf 57727649128487) (lf 11274616856) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933166964745) (lf 9298122889031309770816) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099008067021611172) (lf 1130533262130511942) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 5167489035) (lf 95660598911000) (lf 135252279214136) (lf 5167489035)) (node (lf 91276186993368266130636814) (lf 7084324430306089467934) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123159329734800) (lf 1130531058946473992) (lf 123159329734800) (lf 123159329734800)) (node (lf 16040935654) (lf 8707529810309797806088) (lf 16040935654) (lf 16040935654))) (node (node (lf 114358941237384) (lf 13087653934) (lf 1071947978161651750) (lf 114358941237384)) (node (lf 12416606359) (lf 954855485617012776) (lf 12416606359) (lf 12416606359)) (node (lf 53332287348761) (lf 1130493676355878932) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436585126035516) (lf 8707836055084459556872) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 156136825651220) (lf 1134986279256260624) (lf 9002983986652628320312) (lf 156136825651220)) (node (lf 12953559221) (lf 864786790799114286) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 1130512369127571492) (lf 6376054815) (lf 6376054815)) (node (lf 3440927) (lf 9529851918) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 118757322850326) (lf 2617368583)) (node (lf 128104447402149) (lf 963865983540641816) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980235) (lf 1135030259721961544) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 1098992668690514000) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046280383705464964) (lf 878297595452440606) (lf 17181573200) (lf 7527046280383705464964)) (node (lf 26941189333009) (lf 7896071241543333707806) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327403610133) (lf 16845471756) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329415253) (lf 134149546344456) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46732801155093) (lf 918839888039215168) (lf 1153035864956862502) (lf 46732801155093)) (node (lf 1515577) (lf 123156577386536) (lf 1515577) (lf 1515577)) (node (lf 123159866687700) (lf 1071941933398343700) (lf 123159866687700) (lf 123159866687700)) (node (lf 17249042656) (lf 666609713886167052) (lf 17249042656) (lf 17249042656))) (node (node (lf 303139) (lf 774698305577123856) (lf 8560262136579375169606) (lf 303139)) (node (lf 1564847) (lf 8265096203806836424750) (lf 1564847) (lf 1564847)) (node (lf 141302345490641) (lf 1130512369261789222) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375405) (lf 8560036925811680657422) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122313) (lf 3219847) (lf 127554355527716) (lf 1122313)) (node (lf 11611234443) (lf 1008911876090232856) (lf 11611234443) (lf 11611234443)) (node (lf 1062963875027697804) (lf 1135030259721961550) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1925227) (lf 140754334580840) (lf 1925227) (lf 1925227))) (node (node (lf 96216999387271) (lf 864783498371137576) (lf 135255903092846) (lf 96216999387271)) (node (lf 1990835) (lf 8265105202209998159902) (lf 1990835) (lf 1990835)) (node (lf 65426915254343) (lf 1130531059214909452) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980596) (lf 7674593206973476683784) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47830836371475) (lf 1597512) (lf 1062958370958917680) (lf 47830836371475)) (node (lf 516157) (lf 9297969755648862617644) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 1130531059885998102) (lf 2056415) (lf 2056415)) (node (lf 3416479) (lf 135249326424076) (lf 3416479) (lf 3416479))) (node (node (lf 125905692598437) (lf 98965710602256) (lf 9003056057440805912656) (lf 125905692598437)) (node (lf 140750441922744) (lf 1008905279020531764) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892581) (lf 138001057775664) (lf 1892581) (lf 1892581)) (node (lf 3375425) (lf 9002947934765865107470) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 135249863294996) (lf 1597579)) (node (lf 15503532199) (lf 918821190502694936) (lf 9003083094431732973676) (lf 15503532199)) (node (lf 117661100425350) (lf 12885491776) (lf 117661100425350) (lf 117661100425350)) (node (lf 7852630117) (lf 1130531062167699512) (lf 7852630117) (lf 7852630117))) (node (node (lf 92368641532036) (lf 864780748316999696) (lf 15570108464) (lf 92368641532036)) (node (lf 846771849111306380) (lf 14227767320) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 747682759421771784) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135037413930598604) (lf 6124958618387998687240) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44533509398537) (lf 1008913530458210348) (lf 7969885242734605287460) (lf 44533509398537)) (node (lf 101716973625493) (lf 7084360464600666636328) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 936833944174329870) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852597305) (lf 8560181037701221892104) (lf 7852597305) (lf 7852597305))) (node (node (lf 48932092846089) (lf 1135030262339436640) (lf 8707755016679445807160) (lf 48932092846089)) (node (lf 9224227824150015983770) (lf 9298113870836938735660) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 15973179502) (lf 16980386013) (lf 16980386013)) (node (lf 3277079) (lf 8560262104693537964044) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 7674737328758622568468) (lf 10000343173)) (node (lf 31339370061861) (lf 94562832187416) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436416009) (lf 112155421147208) (lf 5436416009) (lf 5436416009)) (node (lf 7047274567) (lf 1130537660177088582) (lf 7047274567) (lf 7047274567))) (node (node (lf 5167489029) (lf 13086818328) (lf 127556637229126) (lf 5167489029)) (node (lf 131404458746023) (lf 783713201413275678) (lf 131404458746023) (lf 131404458746023)) (node (lf 7718232147) (lf 1098963530357309448) (lf 7718232147) (lf 7718232147)) (node (lf 16040902830) (lf 7305586267904576503816) (lf 16040902830) (lf 16040902830))) (node (node (lf 3422724115) (lf 107214463893556) (lf 8560118003799113007142) (lf 3422724115)) (node (lf 12416508055) (lf 1134999473396187176) (lf 12416508055) (lf 12416508055)) (node (lf 53332287332425) (lf 137998641790996) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224653533) (lf 9076842994153359736840) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1288063580368977934) (lf 711647910793822224) (lf 9076843020541638803512) (lf 1288063580368977934)) (node (lf 16980091061) (lf 105564793733166) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 1130533259848810532) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 118756785979406) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3195245) (lf 7305658333195195957270) (lf 4765048839)) (node (lf 101716168319113) (lf 864790088797028376) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315529805) (lf 1135019264605536332) (lf 7315529805) (lf 7315529805)) (node (lf 16577781927) (lf 1044953871208480856) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 918823944785068062) (lf 134154915053656) (lf 1171471)) (node (lf 35737416605713) (lf 954849988058873886) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307530389) (lf 1130494775330652172) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566517) (lf 738665108900970504) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283283) (lf 12886237248) (lf 1153049059096592422) (lf 117110136283283)) (node (lf 31339638497305) (lf 7084333445201925619756) (lf 31339638497305) (lf 31339638497305)) (node (lf 778333) (lf 140754333892628) (lf 778333) (lf 778333)) (node (lf 17248813248) (lf 7969669056758351577100) (lf 17248813248) (lf 17248813248))) (node (node (lf 1351843) (lf 94567664025616) (lf 1153049061244076102) (lf 1351843)) (node (lf 11806208975238779568176) (lf 117659421818926) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345441489) (lf 1130522264866586662) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408175) (lf 972855590743572494) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 135250937036836) (lf 40133852274697)) (node (lf 8633859947400709554314) (lf 116553870278680) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028331806791) (lf 9298167936022699835476) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726091) (lf 1130537662861443182) (lf 15906726091) (lf 15906726091))) (node (node (lf 6420178585566483398790) (lf 92369916117032) (lf 17181884534) (lf 6420178585566483398790)) (node (lf 29140480991253) (lf 9298167906335885885470) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 1098963530625744908) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041811574325428) (lf 9002758780282980319240) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118208171532435) (lf 13690830883) (lf 972891874627551280) (lf 118208171532435)) (node (lf 1414164371881738282) (lf 8265006130714777223212) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1728667) (lf 11007123492) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 1153011673955860492) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565637) (lf 105562780467216) (lf 9076870055333542608976) (lf 125905692565637)) (node (lf 1728707) (lf 8265060178308352278580) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 138002668585008) (lf 1876131) (lf 1876131)) (node (lf 3506497) (lf 8781623034677966864398) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1106053) (lf 3227973) (lf 82473304375316) (lf 1106053)) (node (lf 8412526040113556504708) (lf 112159850332176) (lf 9076843038133824847960) (lf 8412526040113556504708)) (node (lf 1459221259950292996) (lf 8265096207105371308084) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1990891) (lf 130852286480432) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 114360350015526) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 112155421147160) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197556239) (lf 138553498501216) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792429613) (lf 1130538762775740532) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 783713206178758790) (lf 13087604776) (lf 9002758795676143108132) (lf 783713206178758790)) (node (lf 64324987297813) (lf 774711500119310376) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038389123694614) (lf 698139315632504846) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 972852292208689160) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429642887) (lf 116559171977294) (lf 1107999865461932080) (lf 14429642887)) (node (lf 2056381) (lf 1135001672419442732) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 2056240) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 972854491231944716) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3342675) (lf 7674593213570546450452) (lf 872488965)) (node (lf 1384489) (lf 1134993975837704216) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 963875879145553984) (lf 5973286983) (lf 5973286983)) (node (lf 827429) (lf 140754334187576) (lf 827429) (lf 827429))) (node (node (lf 13624254603) (lf 107212048023568) (lf 2097200) (lf 13624254603)) (node (lf 1062952877763625100) (lf 1135030259721961496) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395921) (lf 1130504670667014152) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135037413527748780) (lf 9002650693891923230728) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 79724190736521) (lf 810743601377476654) (lf 8707908128071660404772) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 98967321215016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 1130534357884059662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693417238545760312) (lf 8560226073697495678984) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10330573028832560988168) (lf 756683904919994384) (lf 8781587028970692018232) (lf 10330573028832560988168)) (node (lf 8389140541) (lf 9298167914032467279916) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 2097307) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 9003074034455920082956) (lf 3391773) (lf 3391773)))) (node (node (node (lf 738671712145571973) (lf 3514795) (lf 9002983966861419020308) (lf 738671712145571973)) (node (lf 57727112224777) (lf 1008900880973791256) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852041) (lf 138546787237960) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 972891879123910736) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835723) (lf 286744) (lf 17181491270) (lf 112711552835723)) (node (lf 1071961176664260750) (lf 95668115193886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 140754333794312) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 101164197019656) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 1008913530995081268) (lf 8560181054193896308774) (lf 1220629)) (node (lf 16577257623) (lf 1008898681950814248) (lf 16577257623) (lf 16577257623)) (node (lf 5973385241) (lf 936833944576983060) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513899808129212) (lf 9003083039456151584776) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 105014031999119) (lf 756683907067609104) (lf 1153056756886061112) (lf 105014031999119)) (node (lf 532543) (lf 8265060175009817395246) (lf 532543) (lf 532543)) (node (lf 12986944728738600517712) (lf 1130538757407031332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326245) (lf 17181032462) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134610055) (lf 3309935) (lf 9002947939163911618582) (lf 10134610055)) (node (lf 1044936279962468516) (lf 12080021528) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306155323595) (lf 123158993305676) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282128667113555558440) (lf 1130538760896692312) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43432789794823) (lf 13087522846) (lf 134155988795496) (lf 43432789794823)) (node (lf 11215908654132547092496) (lf 112160789856286) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1098999269854716114) (lf 891797947766325260) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104664576181) (lf 8707601867903835865096) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954862087049461892) (lf 112163272884296) (lf 972878680487821360) (lf 954862087049461892)) (node (lf 4362543129) (lf 95669054717996) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 85222217875478) (lf 1827037) (lf 1827037)) (node (lf 3219847) (lf 108861046964236) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 783705505234534416) (lf 1153052359779008582) (lf 29140078370853)) (node (lf 1441187618913452080) (lf 864790089333997620) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1153045214564909264) (lf 1098969578946330662) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244337) (lf 9002839848374808018958) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 101165002326036) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 123154966773776) (lf 1153051261475323992) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 9298122882434240004148) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 17181138992) (lf 1990819) (lf 1990819))) (node (node (lf 92918464454791) (lf 3506559) (lf 130853024677926) (lf 92918464454791)) (node (lf 90673421238059478307651620) (lf 116553870327832) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100948774286038799349235726) (lf 1130481580922486792) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788191944442740780) (lf 76974940848136) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 44531361898509) (lf 878300894926897196) (lf 1062939679261065252) (lf 44531361898509)) (node (lf 93091568025198314593222676) (lf 94569274638376) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804653084887) (lf 738675560569667598) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986913385) (lf 1098953083654111240) (lf 7986913385) (lf 7986913385))) (node (node (lf 48929945346069) (lf 14228414548) (lf 1062977062656868400) (lf 48929945346069)) (node (lf 2056383) (lf 112161729380396) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 13959913552) (lf 8389369941) (lf 8389369941)) (node (lf 3244303) (lf 7674737324360576057356) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1098959680723877908) (lf 1409392645)) (node (lf 57727112241189) (lf 954855485616750616) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 116561118134336) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 1130522267014070342) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 1134996725959720976) (lf 127555697705016) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 8264898036627138740254) (lf 61026184060967) (lf 61026184060967)) (node (lf 123709085556881) (lf 1130517864806744072) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449927727) (lf 7305577260705321746440) (lf 7449927727) (lf 7449927727))) (node (node (lf 79724123619464) (lf 95668451000366) (lf 936839987327270950) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 105564391079976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603545) (lf 10403086356) (lf 48934106603545) (lf 48934106603545)) (node (lf 2072701) (lf 9076734907762302648328) (lf 2072701) (lf 2072701))) (node (node (lf 1269899) (lf 918813493921251344) (lf 8560262128882793775160) (lf 1269899)) (node (lf 499757) (lf 7896017207143898185774) (lf 499757) (lf 499757)) (node (lf 6510338079) (lf 90170355744804) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 7674521152677973508110) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 101165136543766) (lf 2617319431)) (node (lf 57728185999369) (lf 95662343831576) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302231115) (lf 14362001480) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 1130533262801600592) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835717) (lf 138551552344088) (lf 130855843250256) (lf 112711552835717)) (node (lf 35737416622125) (lf 98966650126366) (lf 35737416622125) (lf 35737416622125)) (node (lf 7852433491) (lf 698140415009931276) (lf 7852433491) (lf 7852433491)) (node (lf 2007157) (lf 127552476479496) (lf 2007157) (lf 2007157))) (node (node (lf 1677893637) (lf 1135006073083625524) (lf 8781587019075087368230) (lf 1677893637)) (node (lf 1107986675349635222) (lf 9298113868637915480104) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 5973286937) (lf 1044920335634071572) (lf 5973286937) (lf 5973286937)) (node (lf 210014103650366) (lf 9002650696090946486284) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 999903581552459918) (lf 6420241635954756255760) (lf 8781587036667273412678) (lf 999903581552459918)) (node (lf 1581247) (lf 1008901980485697582) (lf 1581247) (lf 1581247)) (node (lf 1585320401323098192) (lf 828753601303609382) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260711) (lf 1153011674090078222) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 108862657576996) (lf 13355901063)) (node (lf 1400875) (lf 105558351282200) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 14362001486) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108541542568) (lf 1130537662458789992) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 87420906365067) (lf 878296496611885096) (lf 134156257230956) (lf 87420906365067)) (node (lf 12148170899) (lf 1134993975838097438) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 972862741059141644) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664330421) (lf 747672308155727880) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 17044108140563) (lf 117660831105096) (lf 936857579513495600) (lf 17044108140563)) (node (lf 12953526441) (lf 7896017206044386557996) (lf 12953526441) (lf 12953526441)) (node (lf 1810587) (lf 936833944711200790) (lf 1810587) (lf 1810587)) (node (lf 3293443) (lf 129751768203276) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414894044026257412) (lf 7084360451406527102992) (lf 8781623070961850581072) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 98961281581108) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 827427) (lf 140748629696550) (lf 827427) (lf 827427)) (node (lf 3391803) (lf 7969930266636251168782) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 129752305074196) (lf 1597575)) (node (lf 96218610196615) (lf 810734797835190296) (lf 9076897090125446414440) (lf 96218610196615)) (node (lf 12027736550504854511622) (lf 105558351347776) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7852597349) (lf 1130517868027969592) (lf 7852597349) (lf 7852597349))) (node (node (lf 756683911430455428) (lf 774708755769425936) (lf 13288128560) (lf 756683911430455428)) (node (lf 95119232770189) (lf 138546787237912) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 16845438984) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590573) (lf 9002641686692668473352) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175837705) (lf 918828892922937388) (lf 8707691955289546227748) (lf 26939175837705)) (node (lf 103916265447589) (lf 783718699374067752) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 828747553117241358) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815033) (lf 1153022668803866632) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759285257) (lf 15033172003) (lf 140753461166128) (lf 31337759285257)) (node (lf 1400987) (lf 1135001672419491884) (lf 1400987) (lf 1400987)) (node (lf 1024093) (lf 15570526312) (lf 1024093) (lf 1024093)) (node (lf 3277077) (lf 7969930265536739541004) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3391835) (lf 8560117993903508357140) (lf 172037)) (node (lf 31338833174537) (lf 1134999473395925016) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 123158187999296) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 1071965573368102982) (lf 1892455) (lf 1892455))) (node (node (lf 3020038157) (lf 98966985670680) (lf 17181376568) (lf 3020038157)) (node (lf 91277957943850287122169894) (lf 8264916051025648255006) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15034097808) (lf 1130533257969762312) (lf 15034097808) (lf 15034097808)) (node (lf 131407344877742) (lf 8781316786604770230280) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114358941221000) (lf 1135002774548742190) (lf 1098969576328527910) (lf 114358941221000)) (node (lf 16577405107) (lf 963862685005971496) (lf 16577405107) (lf 16577405107)) (node (lf 5973401673) (lf 747682760227078164) (lf 5973401673) (lf 5973401673)) (node (lf 14020088509751603462204) (lf 8781623031379431981064) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 156136825651212) (lf 6198817656675055681552) (lf 9076770962947600744504) (lf 156136825651212)) (node (lf 12953559213) (lf 864786791201767470) (lf 12953559213) (lf 12953559213)) (node (lf 778319) (lf 1044925283906158628) (lf 778319) (lf 778319)) (node (lf 3473695) (lf 101164599672846) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764852231) (lf 3228009) (lf 130851950936086) (lf 4764852231)) (node (lf 101716168335497) (lf 1008901980485435416) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053954476615417994) (lf 16912449608) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 1130537660848177232) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401546) (lf 810737553727979550) (lf 127557845188696) (lf 918828891648401546)) (node (lf 35737416622097) (lf 8265006123018195828766) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852433429) (lf 738675560435449868) (lf 7852433429) (lf 7852433429)) (node (lf 64329148440629) (lf 135249057988616) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3556941829) (lf 963875884313002048) (lf 8560262118987189125158) (lf 3556941829)) (node (lf 35737953542185) (lf 9298167911833444024360) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564376788) (lf 1098963531162615828) (lf 14564376788) (lf 14564376788)) (node (lf 17249042624) (lf 7969660049559096819724) (lf 17249042624) (lf 17249042624))) (node (node (lf 319523) (lf 7527046280379342618640) (lf 8707836089169320017990) (lf 319523)) (node (lf 1564831) (lf 116559910174766) (lf 1564831) (lf 1564831)) (node (lf 123709890961617) (lf 936839992360697894) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391789) (lf 1153012773601722382) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40133852209159) (lf 3375485) (lf 129753378816036) (lf 40133852209159)) (node (lf 15772000427) (lf 12885426200) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097464460) (lf 16912449614) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449976939) (lf 1130534364192292972) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938927759) (lf 107213658587176) (lf 17181818990) (lf 96217938927759)) (node (lf 1482805) (lf 117658348077086) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1062934733606715404) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513849524) (lf 7969741112153366380552) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10256777027746147745798) (lf 138551552344136) (lf 1071965570347876400) (lf 10256777027746147745798)) (node (lf 499755) (lf 864785691287486508) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 1071941933532561430) (lf 1826971) (lf 1826971)) (node (lf 3449251) (lf 17181016076) (lf 3449251) (lf 3449251))) (node (node (lf 99517145063557) (lf 864770298124697616) (lf 9076843033735778336848) (lf 99517145063557)) (node (lf 140750441906360) (lf 12080185396) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925349) (lf 108862053597232) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 1153035863346249742) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 17181081620) (lf 1335443)) (node (lf 127004935774343) (lf 86866653331480) (lf 1153052362329145452) (lf 127004935774343)) (node (lf 126457193447558) (lf 918839882334961728) (lf 126457193447558) (lf 126457193447558)) (node (lf 893029) (lf 1130533261190987832) (lf 893029) (lf 893029))) (node (node (lf 1006739467) (lf 89619861930000) (lf 15838576688) (lf 1006739467)) (node (lf 1062952877763674276) (lf 1008923970718318616) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523123217) (lf 1130494775062216712) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135037413930598572) (lf 639585917098639368) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10035244958226898321416) (lf 11544059948) (lf 9002902910864219226148) (lf 10035244958226898321416)) (node (lf 134702591025317) (lf 810740296735686696) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 1130517865209397262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852466233) (lf 8707754990291166740488) (lf 7852466233) (lf 7852466233))) (node (node (lf 10330428896601853558792) (lf 1135030264486920288) (lf 1153030368606601272) (lf 10330428896601853558792)) (node (lf 1548349) (lf 8265105209906579554348) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 16846274670) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 8707836057283482812428) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 8560181044298291658772) (lf 11074084997)) (node (lf 26940786647049) (lf 918828887084204056) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047159881) (lf 13690830920) (lf 7047159881) (lf 7047159881)) (node (lf 7047274535) (lf 1107994370387132486) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167751181) (lf 112163272884248) (lf 129755660517446) (lf 5167751181)) (node (lf 131403384938639) (lf 7527055295275178770462) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470512451469814947858) (lf 1130537656016338952) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 131407344877742) (lf 8707538817509052563464) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 918841538447507508) (lf 8707691956389057855526) (lf 10134659219)) (node (lf 16577405095) (lf 7822338313941447966760) (lf 16577405095) (lf 16577405095)) (node (lf 6510288981) (lf 828747553519894548) (lf 6510288981) (lf 6510288981)) (node (lf 141304224653501) (lf 1153049057083326472) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1288081172555022350) (lf 86871082516496) (lf 1153049060304551992) (lf 1288081172555022350)) (node (lf 16980091053) (lf 95662746697774) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 1071946881670430756) (lf 15101321375) (lf 15101321375)) (node (lf 3195173) (lf 127552879132686) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 7674593214670058078230) (lf 9597689991)) (node (lf 128105521160357) (lf 98960878764056) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436448781) (lf 8265096220299510841420) (lf 5436448781) (lf 5436448781)) (node (lf 15503777959) (lf 1130531064315183192) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 89620801503262) (lf 135254426697816) (lf 25840603766799)) (node (lf 35737416572945) (lf 963857187447832606) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470319253) (lf 85221546786828) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852564533) (lf 6789140484234552836104) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136283269) (lf 1135012670153392192) (lf 1153051258119880742) (lf 117110136283269)) (node (lf 3825639465) (lf 783720897994670124) (lf 3825639465) (lf 3825639465)) (node (lf 761939) (lf 10403102742) (lf 761939) (lf 761939)) (node (lf 141304157438144) (lf 90169349013516) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1368227) (lf 6641611572038928285712) (lf 8781713137456840015942) (lf 1368227)) (node (lf 11806208975238779568176) (lf 9298122879135705120814) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9445746397716005191888) (lf 1044926383417786406) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457327) (lf 140747018207246) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 17181212708) (lf 40134926016521)) (node (lf 1417261) (lf 117653516124184) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 138552693194836) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726059) (lf 1108016360619688046) (lf 15906726059) (lf 15906726059))) (node (node (lf 711647915559436422) (lf 954855490918711336) (lf 747687701318516772) (lf 711647915559436422)) (node (lf 64324987412501) (lf 138549069316126) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 1130537656284774412) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 1153012773199069192) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 13691543628) (lf 1044949469739221040) (lf 14429642899)) (node (lf 1564861) (lf 105564659515436) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 16845668388) (lf 2056395) (lf 2056395)) (node (lf 3383707) (lf 9002758782482003574796) (lf 3383707) (lf 3383707))) (node (node (lf 6641602578041397330052) (lf 918813493921644560) (lf 1153052360450097232) (lf 6641602578041397330052)) (node (lf 5704884297) (lf 112162266251316) (lf 5704884297) (lf 5704884297)) (node (lf 1925351) (lf 138003205521456) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 8781713106670514438158) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p36642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c706532b84e60b02415c87110551b2e308872b0d96160a994c1d70f920842993c64d0cd521e60ea92bb03dd0f7e1e183de8eeb21e43ba932590861722991ca350cca2a0a437c87d0e461dde3bb886ea64321cc406531fa63e4c84845822920e94c86120823520d14c7e835909d045e420298ec56f0b0211ca0f5c1d503d54c6e0308094a6330b0435c4217842e1ae2398c3ad0e614c5e3268668a61f1cac98753158c3210ec20353138f1a1f02988c27307394c3e3638582a61b0c0430d803503d94c2e985811b021a3eea985cf4b022a3da2984c6ef0e89036e09f816281af035c00480daa6034c042e452f1879203a40e146eb87864bc2372c6eb0dca1842983c7050e954c161d886890e694c0e2e5930187c61d9e42288470ff907360d581cc8e8f172426a81b487ef168c3a3416b8e521d143a386c50c5e18420b2c165001605aa1fac1dd007e18cc18f825d040902761fb837f07e9026e04e800701351d9600287670ec94bfe3408456884701bc21152fd8b964bee3a787a1a46e210228ec8710f41108e1fc851d0cb6108a97cc2550cd94bd6028811725ea425a97bc61b03d54bd608b804f00924bd2971c3f925c54bd696a908085eb0bd41ce52f385da0d2a978c3a707c5468e97891a123461c548d552f1a5e247ac38c91f6a5e31c8438b91f2a5df00640c4441d87f21072976c4c10b054bae139829c90c721cc4314d279a4e34942c152e9a5ce2152404c83f10114b9e43a87be883b145420e52e58ca24b72971c51508411f1e022832502cd1dce3b987c6815f06bc05752e1815603fa96fc3f908394b761fc841ea5b7197c16152d587f24b52969c1211a291eee0f980228efb1eec2e5877d10911ec696987b0a5b31aa416352558ef21eda40ed25510394b5e33d86b4a5ab197c20f52d3910e2102968c273058d4b3e2cf84e8a59b0fe421152cb87f2197c211478d90d61e3240dc88710351e5e432879690bf21ac42f52c98d8a1bca963c7290e8d4b1643a8804905f221c41752c38f4e210a3bcc77910391f5e43d87d6a583491c42152bf905e221c43b52bd8eee20ca95dc809107e1f1295cc5a308ed4ade1db868ea56b1fac43887a88fbf09cc939477f900a21d442a4121835606bc07f4105895e12540828121140a31145e280e30b6e0f2c358874f110a22343bf87790fea21dc3ef881d0922158495a8c1d05ae0ae41bb83e2a56b1d4c62b92b117ee4ace1da836b07d94ac636e83ad0e654abe33d869ea55b0d541f652ab8fd621c443e52a98caa1ad2953c27305854a9632786688ef718ac37a86010cd119ce2a38c4a8ce319c42fa8672824304843a98105095e17742ea859b0ef54a5e30086070d694a362fa85f70d6949c6913888092e706dc39a80b10d0a1a3a3dcc64d0ce11dee5028c4518ae16dc1d98973251a2b841e681c30f621ee43bf877b10ee223c92f927d0e9a2fdc1b5928a92e70ecc2cb81ab039a073c07c927112e621dc43e88810efe1ddc3bd88850fd61eb40db81b5016202dc5c283b704e60a741f681e506aa4a945fb86dd02a20c2c94b83790e994a960a3831f09e22a0c0a98c4a92e70ecc4ba897324be49f436786db17ee312c9518023028604fc27552a382be13c2950c74d253f48dc43b529d91124a6e923927ca5330edc1f6527d875649f294bc705030a29fa94ac35307220b2a949c1e103c60e72090cc1d020a12bc1d2812125064a3c1398c45167616dc1e3927517ee0d6c1f087f50efe22143a786a9250f0854161476ba5260f82090c59b0baa177425781050eae4a1c851873b0e72281409080b1016e2e14347c273054504866c2872908b212547b184690b061b1c84f861f1b0a1cbc39481210d1e2e1442f8273053e1dac1ce8633100e0c5437c84cd080504861d28a05016e0f1c1f187fb0ef21e5409080dd24964a32949d22d0e9d4a463e4887310054a1e3679281251e4a1c38d909aa51f281416e8b84a50f4a1c84e528d940a31140708ae0a5171c4c38890aca51311542c152878d9e1ca484d871f0e224254852864f0ce219a412c85f70c521ad43a4928587060b0a941c2df14094a0639483bf0d361d2293fc7110e1e435a93ec5970dba1cca93dd26307c149e63fb87a790f61e9a93bd26307bd49d61dd827303e249cc237829ea4e707c41dd829ca4e303ec0e7526f828607323f4c87b0fd149b61fd83fd0b05227e450889f004549ae25d8502a4d306d439981470d9e13aa933c2ed04e60eec1ce52658b2e06d2931d2470fed498650080e91379497e2cb8732a4bb18ac334525b8f7a1af643987c8820b12bc50283d702091aee35d85ff0d7904161e08c4515c203842dc81c30f721dec4478104a4b30b5c1f1410587821d3c35883d51789040e08180110209495e44883df0fff1df43ff484b8b6e1d3a3b1c763109617ca92ac8691119494e3a782b9111a494643487dea49f16ec3a747db910e1f6a926c13f0045492e0d581cea4931304275524790f621e2922c3e32487070c920c7f5247f221c3d8523d838648ee4479239908e1ee291bc887110948d61f68381069548ce1b883b507d948c61dd829ea45f0f8c916c885110e1fd2915c3c3074a0b3c1f180b70ffa48a60db92278ef61eb23c9c7a710f61e4a1f3c5ab0b950f961f3837507c948962c583a50369173e2d783c5038117362e7855d0b99) (ReplayFast.packedGroup 6 0x4f22422c70f235d20fe0ea92f6907b1ca4984483b8b664c1a41bc59f254507a60ea81e883df07540f741ed83aa07b2109c1d70425082e0eb820a841f075c107420d83ae0832400c43f281d1ebe40087ae902f211c40b47f3908e21123d1c8470f451dc63f987708f131fcc3c447ef907e1fba228c83f08a11dbe41f876e902720fc409481990d220623cac8690f291fae43887ea8fe321ec3f8476d90f61db2412c8871049208e43588228f1721d43c5476190e61d822f9c8510be520d642785f2904f21342f9456590761592412c8350ac9205e41e85648fe320dc2b244bf904e12fa3f7c825097d114640b845086fb1fc41be476d8fde0df2002c76d00091da63b480048ec31d84002476f8ede00123b8c77100094e9e39c862f274d50d6325805d08fe104aa19c65708354f8e02b93e2a71b15449c653b780ba4eda198c3f90661130e39584c2a6870ff49a151c380ba470a97fc3fb25fd0fde39483f6a5e316e4978530d848a4c32a18c3d125311076037841ca5c701bc9714145835a0512366c72b0d9909f60f0827c844b077c112445787f6115a103c1dd040d08160ee820484030774100420383ba080a3a2c7290e891d0e39487428e831ca43a044cb87fa132a0ffc1dd03fd072e0d581ca83a306ac0e841c9835607223a4c7290e91497e1d9925ea503168c940542f80ae01747e4542d87220e2c1a5542b8046180c11245ed8982147a153c5ed0d650a861508383054d503e01b940ea85300640685337846a4cdaa13c065284b195c96e435187f2144c1a854238cf61a729a0c3d524cd1eb63d6837d108e1fc215ec1df26820aec15e941aa8430bdc0b347d38fe61f4aa0fc24b0ccd507611c9408a8370ccc1ce54198c1e181438654178caa1c3299bc1d7055e4cdaa0ad3350ccd4bf62d692fc906715944198502a827024ca08c00902014eb69d68666a717196c9c5540f8c324e7aa06c0712595502e0eb82b3041d08460eb8210a813075c31f8210a80f0ef41ce53b383ae4f8c15993b2a80b042c04353c18c5e4f02a01c4f708294eae0eb93aa90731594419c83310e220e2a00c63f27694ffe03592cca7fb186431c8666a7f7045c04353f98cba1c329fbc67b0e721a7242dc78910b6199a9fac85b0f114fce3e985f30fe621429e8c06f27a14fc626e8582a7df167c27553ed8ca2107e1fc8065083d217643a885ca7d70a2430f846327a91f3e028818b02761f3a9f4c7c905c54f9e15482e28f9f13fc3e793b6a653075c99453e5807a02623f6c8870fda0df29dac1d704664ed2345c6770d150236314808ca7c7190c246841289e300f404a44ed89da15a427853e1876e0a729efc413102303b43c78810a7bb193c3355329841e0b943e4d3290f914f6e1c182c0a7b319bc2fc870ca7af0f3c1a4838107d91e664398798a7ab19dc34653d3864205929e8c65125c54f3e301860500454f3619a839ca7970aa408053c9a73a4edc288c51110254eee0eb804f2775023633d86a08117022c000808ca78f00b420453c58c9a1ae29d4d3a90e7209cc93986a6a7874e9434e53c18d8a1ce437953398f4e1eca402d33910094efe0168526a77b075c9ddc64904214ee6362870ca76f075c3258210a76b0ab410753b39026144410753b18082036a406c80d032221cc3c08088a75f4b144074511907e1f42285c5110a16160a9d6d32110a54eae157820ea7531ce49d3c69f274b181c37945278c46134420445258a4a15c429353a380e24b529d0c4c10a454e7e2698408a73b191c27f84148f0f20fc3c3442180c202621a8c65b00ca10821a7c34f07120d429cdc03b024e4dca9ccc62b0cdd4c360ea930c90cb075c43240eb83ae0ab410780eb272f1f343c7c86b0f1d4e56003818890cb18fc02c821088370fe420d47cf82ee1f3c3cec8650f394e4e131809a866301ac20f432d86620e0419653918e9a4e3e91d81c0a71b16642de85e0a717144c20d5389a712403c0cc90aca713065c0ce9012a70f077402181fe94bb0f142d793008dfb0da41b28a5c832b065480990ad031a41520cac6fd201e065480346fd8336063c82746f7827e0582353c6fd0bf21bda351c6a70bee1a8a3ecc8690fb14e1633d86b6a707028c06841cf870a0dfc2df81cea7030cec19b839ca6ff0f541a4537d8c1e008a9bdc13f03114de62fa85f70d6d216e3f9885aa6ef4ddc7d0871d1f394dde390871f1f494dd605180fca6e7028c06a53718e521d62937c1ab24de160a9b7c3d125a117a61c5829e8bcf17a42b385e6a6db17d435b536b853e0a9c13a80d2a6d31c341a38520a6cf0d04290536587a21ada9b1c5bf0bc14d8605180d2a6bf06bc06944c389861b329aec0a301fd4d6e0f08275004539563878e54a66701449995359a46605829abc64d0d694d561e883eca6a70aa435c5213802a18428e1c64b082546de8e1871d0e3646da8e1d1c30e42484a9a8c6570d694d3e02e8414a69b013c02e8f20a6970bb41ce51af8e261c448d75349870a0e5c14e534783be19643085147809e01448a353458d7a1e029a1c1430a16132a9a0c2570cb2018c112533f8cb21ad299ec2a90d754cee04387bf8f7e4ce643a87828fcf21ac3f353378cce083c99ac6bd10a54ca643987e2910b4ca44428086a667104c0439331901a22164398780905322144438828a65f004c00c80fea65b)) (q (ReplayFast.packedGroup 6 0x4a409594bf086a30fc6348bff0dba2a2c2a7836123693a961e68fa0886b03743bd86a31d4a10d4a8885b9017e2ea45b9927d079a21dc91f92371f4307143a68e9782da1bfc1a644359fce3eac3448b8516e61b747d08e97086a3e4a7d5cc151f562aa27f3cf8d1f3e1c7c7d34ea58ef61a8c7528bf716e6305405f868914ce153c7cf4ea58d463a94a888fe701ee1aec05f8b8517523ffea8c8a490dba153c9084fe7817e2ae2752cfab1d4a03dc5124ea58d762a547528aa89f570d847b24ea58dba3e9c7d586892a3111363bd84af0d461254984844d016204b428d8f4d0d763a945638aed15722b3c57f86b10d121b7490e4ea59d4a3f9635d8bb316e6305460180e90d621a247ff4f4d842a0b02752c6bb1d4a2e545e88c770d121b748c8921d05624002752c6bb0b72113c7a68c5717ca54543588ffd08823a927a6c593256221dc43f8825103212e423284e70d122e141ff8b9a8a372b9c62d8c6917fe16e493e83cd10ee48dc3a786a90d620b1c5e4444d8ef604bc12d809106920d2c16086f70c9e13b433485f90e1a146c2c1844d1fca3d345738c5b179231a45ff8a8b01d20d8436e8fe69fcb1aec5ca8ab92a2e54645b98a4906c23f927a6d5212a4a3054a8a8aa9017e0d847a655258d12164c982952390fe206405f8464aa432b841ff8af2aa3f0dbc338551d987e19945a1551b961e19945c255198d622d9aa8bcb6701d22e52a8acc7701d22f92a89c62d040154465ca80bf18b53e8e05f86891f4541760748b1a9de701bc96f4ebd8f2a1eda75dd05d1d7a017402d8eba9d7b417477980591d794176026804f00a241724d5c627294126964d889ab01d22692a87c62d2a1b00fc101550b847a5282a84c04b0222020aa83c197293e1efc045524d80ce4932a82c64b041d501e37c86f305da501aa81d4a1022e4cea3e3c4e50f8d54060a08160a9ff00ac08b933b29c553f615f8185020d4bd604492f5011553ee30d8666a9f301aca1254f7826e2722a29c4d728a5159624887790ac9221e0348886a9eb181c37c54f38d7a0842a78c06f0a4553be0218202a9db1fd41f154d1808a534299ac627266953ae2e0924aa9d3011431983250409539e54a8499154953962ee812f0969538e30d94a0a9c318f421b802b29bf186c42d54dd805a0222a6dc6070bee1be2a6cc61b0c725204a505405804e012ca02485b90b6021a286c50d0a12160a3cbc79703d9535e30c94d2a75b18e423e93aca9ab189c20381eb08b209fc9b954d38812101c2c684bb08ca20642b253ab8c8a4eaaa68c25f0c5a533e18e8204a99b191442654c586065312a65c06f25c9532622c94c78c4e101aa5ec645004e042ca5e54c58c4a07b2a1ec6272879530e3218027023211f499954c185da0d32a5fc65106611e5e3cb815aa97b0acca5dc08729734d1410754b7844e19c2a5ac6510cdd52ce329866ea963197c1125331a6620212a57c063013152b60959411012952ae2178666a95310949d454a788be2cc2a52c7990f794eb69d68412a947520c20353cb80be049c05193caa94300c414281eaa93f00dc18081eca93b00fc1308420a937016410854998a2a5102a4bc6330409525617683d50699524e2fa92dca9230eec347548f819a11d2a46c235055a2c4aa45c3d1246552069739480a91315c42f054878072189c9cf830110161dcc0f6548580ba192c9d55483a58a520642a8666a8ff090421f947d8c4e07ac95d8408a8f708941029341040551e61db83ed07160a8aa1cc03f03fd1f0e97381ec8f2f1e5c3e154218072186c3338855258a4b9c20381eb08b209fc9cd5335807210240f684cd284115ae31f933488f318fc11d820e88eb11d42b58478a547192c02e82af08fa4a8a9e5c64b00ba1af49e5820e910f0afc4435403a8724ed29f8c3d7069919fe31e885510a64b1499093150936104a271c4e327e10a6602d9402814b0a6433f80a4a8ef0f3c1f754758066117c2558821103e4b14990943a9023015c9f182b1102151ce1768326a8e309ec308546f8e0a2a42a36c2b113cd51ae2ff869c814b029413e54698a9a14cc5505467a88e4ed2a32c57109d1518e326945ea8c3117498a545f8c5219aa3a0c59d0e81507602c941ca8bb0f441f8545b8b3213a29d4c05527514cd699a9416a8b3166c2385457807604caa2ac15d02894ed601993b4a8a7188c20454518c3221aaa27c2ad041d1da612d809881db1da407652f7855a4bdaa26c3d303914f6632793d8a35f193c9dc478fa35e4454880823522151da63c78768a8974ebc20a544989d215e423954479046201aa22c5bf0395510e04f8764a883019496f487580ca21d26dacdb31b6a160a94ac3d5252950fe3b787d0a87b117c203543b880e17ac20954398efe503a99ad335281d50dea078619006e21549628408a83f18f4209541780aa0ab431f820ea81f186433354018a224eda9e4c6290cd14ed622f9314a767015c32582ad25474a8c8e153a9a86a192c15692a2a72f4a3498b5369a52e505a99bc3d7261316fc92553078c9a4b5a97bc0ed272e083a951c8150fa6083a8d7d1af221a08c488251af8472092c87f48878cb2089243dc797000921d632892cc90e718bc9d447478b161d1a438c65d26d103ae02a80ea90d718fc99b48698c2a507a428c6432765213e0259400909b013c9da484780ba) (q (ReplayFast.packedGroup 6 0x564610a834eab1f0414259558d87aa562e10a9589a85a0b0aa95c74d1ffe0d6ca9555878e0a5592ac2c6b10571560e916874cab031b743708c4caaeb1674aba557f8dc60c32abec4c9028955ee1dc92c6aaf30ee43a983f2a49f0f3492755778752079c1af830eaa53051ca9454f58ea61d14963862f29ea1a82abac753258d55ce1e783ecaae30c8437a4fe5876a3f92437c70510de497aab7d23b03894b6606e92d8aadb18c410047e1a4721f82ab3d56724e206e228dc5990a350c2e1bd830a8e631b74398556b8caa1adaab4c2010c6618c43a455678d12164c39b53058b264c12232c44f08c9559625d852d0a05558e2ab95618b7a1792aafc3c72a7316cca9c555d8e0a556e1e3874caab3220c8c8555786de0fb2414c4bb0a5a1c1426c88290e9955562da92372aa70f34a9c52a18b6a0f3438292a123215546257859b0bc1552e064954aaa9f07c4193554d8ca619a2aa5c0c3004555260f88264aa8f0bb41955277a4ee1ccaaa2c6ff02da0d3a10dc21b0691550e9318734aa8313140a2553f845a44caa9ec22101ea0b02a9dc12d054520b63d7882caa731c143a65537853a54d63188204aa6707c4a9795318e720a7aa97c1f1065154b61db8fe48a431304290552b8dc21c8aa94c6cf0655549e05e85e6aa4b113c248552387661cd2a90c0690045547602f8106aa3704cc09b829d00be546612e8672aa2f033415155158b1e4ac292ad255092154461dc8fe49d670f647595501879a48f43a6547d8cb6106a9bbc0b10d0a0a8a991c6b10e9d4ace0ac904aa43b05440da52158bfe19a2908d24725612d267f390f6903b2d243588b1a8d071d3c40e8490815b0a8c056868308ad483e1c8829ea367163c36d8732a3231b6c92f504797ae0ffc5e25019a53e1cca800c7231fff1ddc445481789761d4440b888e9fcf31143588bc49fcb0f441f94fab87a20b1a26dc4db0b053e8620785049eb715c4273451b8b7a146a7abc15903713ace07b93089d2b16642f1451b8aa2178a21ac0f7058d02f625783cf086a3d6405e85dd07e602741dc836f0a3519ce01f80988a3743ac7ad8e94817b0f3c05e93091eb210d425784950ce61d4c75983ed07060edc28d86a31eae3e84856836906c22c9c5678f4d1fc93d5e7ab8fa19f422aa27d3c65b083d3e862c98a67152a2924958844f0d12548a759c4af086a02f43398753079e4c247ac836f1d663e847ab86a314ce2a2c51a8aa92646292436e81e70d1248548938fa58c6608027d0cfa11eae299c5548a9524fa16e41e68877246e1d3c35486b126de29627abc54f187e315c2c98f569f4328942a78ae09d6712bc21a80bd0ce60dbc3a98f591d663d6c86b4f9d90fa1ddc3934f5baa3a4c8c2c98f570cca3a945934f5797ee3a961d692b102a2220491381b49d2b3a9462b4673879e4c247ac83f3013a0e0c1db83b906de3d5c2f185990ce63a527abd3090b7a3d5c74ac6a31d663a5428d4eb398ae2d6433290d69d2b482490786892a353a4e22b8582889b1e9c3cf40bd9eb210d41e784af092a04a4095844d1f4217743a985db0baa3a541db83ed06de3acc74980bd1f3a3e947d38f5b21ae13b47d5815307fe411c36d8c569f57312c3328b4c9eb73e9413f8165099a139c7d184c1098a0a740b0827304ee001c35d869d25be17d41128fab1eb631145fb8c571fce2f127adc6bb1eb619945a48b5916363f9e36e86b124213eae8ab91231e6646248ea8229085651f27d3ca6715524c8c36e92049f4b3d5c33984c109cd3e7615182a1072e0e64054827708ae160c7d184ed1f3a19ce3398a830a862a72339c54f0ce53e8e02295009f3b118c86c4f579eae2a0c29b8aa09eaf14ec2a78c4e9d673acc15182a1015209dc319839708ae4c3c37a4eb38c5e1bd4303869c9d273a4c3428eb315062fdc0a88f569d673d6c7ab814702a23acc55486dd1f493a4e151868f054202a413b84571d253d6e5938a67010219942a78f329eaf16541d581b90f561ebc40c888308ca49f42278c769d270e641cb926d01523d5c079926f26b601147498a8317ee315c0a886dd1eb53d5e35d81070026001c0b08e93150631145fb8bc502a21ac480c4e939d663a4c2208f9c9d674c8c332854f164e05447ab4e95895e10d4094812b089a3e842ed87530bba3d6474a836f04d609b410a8fa30d463e9c7598f650d76544405f8ba91ffe2dca7d3d377017e2dcc1b08a489f471a9c31982070dea011436384e89eb30f3c9594e959f421d4c3518e949d672e1462b80bf0d123e3274acfa31eb23e9c74a8eb29f4f2cec1af8bf69f473acc1d78e9517093e861e783f3013a0e7c1da83b707720d541b786a31eb316547598e9516762fdc5c28c570dba05440f380bf03724ad41874eb394922aa49918fa29d2b3a540408b27161e2d6436e81510a9e02fc3448f9f1f4e3d6427286a69d2b3b3ca8d80bf1d2a1a24752c66516b111360958435079e12bc61f844d07e602741da83b706de2ffc5c78a8b168654740f3815101023b94759877b808a07fa226c4af187e04ac21a85dd0ea631a42cb844d06de2a2c5a1951d0a9e0204799444d98b616dc06e83cf07da0e041da8bff256221dc91f92371d4a2b9c07b8a8b0d762f242a783610d6246ca21ac3cf095e547c04e83ed0bba1d4c2ed85d50ce20e041c18385070e0ed41db877b089a) (ReplayFast.packedGroup 6 0x1aa406e856499df33bc6c295f51d0633f2730cd85192a093466086631cc2009c08b95c12c462cec96a82689cc336141268cef19ae186c0158e612c1a3a0e084812127ed39866c2824d284a33ec4e386390212199c9fa961a9af3361464a824d198257d4b0b8e6119de586467e8cd70c3600acb0d878710b2199c31b863b1d0635e2730cd85192a3984b1085810ade06bc0d68e6108e657d431881dd192a361412683f90046587433d86a103e62ceab0ec5810ade39842398d85192a585c660961d08be30fab0ed61f1c8d39866c28c952c2e3304b1296231afa58747305625804e09340d781ab0c7a014499994ff20e2530c23f8dbf1a1e52ec08382bf1b55588e12686630b0215dc2b7857d1b6a53fca6c804f0096013471b8dd31a3235ac443833d04d95886b0b824d0b0215bc23980272c4238a4ae0c63d2b8158860ee8027035a06bc9da845f2806202c4b38b310c7a1e2401181f725ea01145f681511a85398612694ff29b2013c0258e611bb657bc690561f87f2009c126962110aa216496287872c3e4ed4afe960b1add58869fe940f0c6e18ec7418e7eac3f06b40d781dd004601149da8d46ac3b093414294e329fe1f04025804d0fce0b8c154960b2bb23422b0dc087009a586a67ec24d2c320fe40d681af03ba18c40118025008a332c67e95fd2c37582c6674cfd8f061e1c962885928a64ff4a078cfd19f618ec31f867b1a02336c3629346ac33339c31e8051005a36eab0bc11d022e33aab0ac11719a5583666b8ce729c30144a705571810e01446c549c7824236141cb8385071a0e4c16393f7138e278caee865f25964b8c289834d04a20dbc14e89f7059e27529fbc111022e33229e9c13702414f0602e886a9023027c086848d10214d4e32a92d69d07144c9664e3f8482538a6bcc24d1a023714a7f94d9009e012c73f8deb2bde34a2660c52b1b0a57d4390871b0e2a33041268d78998315bc2be8ca5197a3314660862f27821b1439c957109d135e6afa8d850e423a0c6bc92c510aa38fca074e439c86196432a8dea9c8739fc32e8de49c7f3614afa87211d0635e4962885527fa00b438a871b0a5615bc2be86370c7a18fc72184e727a615dc2be8e3f1ba61b144384e43abea4f4c7214e83805a1c5438d86190f061e1c962885908124ff42968e830c6e18f431f802d0c3210242668e4307f24fda741c78710b24ff401686190f064b1420484cd1d061e0499094fd26a6390a741ce7f1d064f0473d53538cae19ec1fc878710b24ff43c086bd0f064b1430c93f7009e4d4c10754fd80a210529e9c52b0aee15f40d792cd27a637ac2918e7f1a0253f4a028d28a7a7108c96b8cfb2c1a35da6bcc24d005a186440084090a4e13346c49615022e021c6bc804f1bce4f4c69b4d799af2585666593d319f935e697a81932c2a0cf40b283211af1585619e8d2aac2706b40228162a7ef00b49df8407081211642668e8b9d164b5c73d4e8b8c5e584c73f93f71d15584e31786c527823a0c6f796118cf64d1a721ce3f1c864f0471d560f845e36bab06c19325e94cc69ce818b2661582e0d681ab0a2a0622b04c1f90539581e027804d1b960cf46b35605844e093c1238df3299e36ba9bec1ad035e18349be5603846e067404453cf835a06bc9e75601872e0e340d781ab0c9a194c1618106abff06b40d58188abeb57d46c249d78236117c4eb55f5abea366aafec04d0316020aafdc09f021a03029ccc5dd07e52e2e6c584291b2d28fe51f8b6b8122275c08d8d8e947f2dac5c0803f004a2c1451f815102a6102c40587730cca07bc6db4b6b807e00f45b5864d2bf64e625b5c3850ade0e4c2be832f09de2dac0ac8b8aabf700f401f83850726098c51f832702a22daaafad5f519a557e602881af0356041c15f8cdb0466192ca5d55f5870a0e5c15182892be957de19e8e10abeb16042b7847708c62e3aaf9c5dd096157c64028086abdf06bc0d582bf020d57b61c9857d067e57b2430c8611012101aaf6d5bf0d9957ae97387e4abd3065c0c58db1067a3582af3c5af06ed5796aec812eab8b06bc0d595c4abc70ac408682e2abc3041c69355df8a260d32ae0c0511b77021c9fa940e99ef36ecae08cf69b770a141448dbaabbb577415882ad1bc957762c085770ade15f468895db855e349aaecc1af0356041aaeac1ad035e5752a5dc1af0356041c09082a9021252eaaebd345010d575610181dd0bf6008aae1c6032b85574e302860b0d6957461e283e0ab9f11742318ceaab9b5734114823f193957366d582331931572eae58241046a36aaae5cdb70452377aae4c12b0241571e30285fd0cd1571609580fcab87182435a54818482520441f55c1850e335a41ec5a1077a20f2adfc31f040156f605f81b6ab7707840ef82c0ab73162c90e55b782fa060c01142c9864a0b22adac3fb08e156ce37386ed0c2156ae13880e32b5556c61eb85c1030a0732ad7c6010bea1be2ad6c58b2b3956ae16883cb0d62494aad4c3d703020722ad3c58b2b3a4b0c2e455a5894216acad1c58b2b3a568696185caab3f15e42b9852286ef070c14ac7b10b910a4614a8377052156761d780b7036d472e793842b2395566e10a82c4ab33037409955978cfa115aacac08f0269564e25d852f09b155be1e6956ea5574aac18742c98c66081a162c2c907160b12aa9c5b52aa5)))) (q (q (ReplayFast.packedGroup 6 0x56fca298e3a9b6325f471094532b7e39ea2f7c5810aee15bc2be8db51b6201442f7833d067e35849ce8dc48bdf0144ae685ee97db1d843c18d85050a009c30395f508b657944b1862904922fb470d94c305921d9698b8dbe8bdf36aca1a864b2976343a164d4c3258a09fc01385810ade11cc04684070bde188c73d82c90eca355270dd2c5050a09fc6d984070bde188c71d82c91a861d96059876497db361412486072c2e116caf289630b0215bc028804f1ba636cc12a847329ed1d866c2828504fe181cb0b845b2bca258c3b08051009e01346e98db31ad60954aea833d008a38446a18249032e022a3b0cd85050a009c303961708b657944b18087010a08cc12487611ba636cc708833d29a235ac0c58d428ec3361412486072c2e2fb4255881f2642104c321876097db3614124847d0ec33614142827f08b6181caf289632bea16042b78473011a1d844becdbf1c4253446aa4761804e02cc0a98149080a200c4be876092c716040d6856f035e33cc6598e4b1c62009cb0b843100a2117c5f682851b6e0774239896312ce02cc01180451a9e1d943c18087010a08cc124818b1bbe4c4c70d4765a58a1d940a6840497db33cc6598e4b1c62585c22f80510862009c2c081ad0ade06bcaf68db703ba11cc5c08967004601140fc8d4f17da05440ac80852bff201420255ed88be01442188027035e06ac11f94c3010e540c73587830bd61e2cafd8d232976041c15f8ddeabcb116c9728d96a87b10f4a1e89c69a970a74351419d9a96067469f55d988e61a82ae0c087268a4eaaa85c0272a16375c6d589ab287b4aeca1e550b804e013c04387830f024b9c35e93ab135636faa72cdd71b56117ca71c28517014fde09789c28c0f116c3038d96a7eb06b4022831d02c14e661248e1aa6270cf46b94607abea0e5c1c286290c0e0a7433493cf03e619c28a3ccdb1bca374c4088d10997b0b0caec4b758ca632f2303cd850c0e58543e795f50c520e5c1c68b752a9a0b0a741c42b1b152dd63e795f50c0e18a46c291472bca57641c2838d16ea278c74192f98ca219a2741c385071a3a0c9cc84b6a5ef097c3385147abb236140978cc593d627f4652c2cf13b92dd6aee8653044a09641f648738c864cca33ac23f049236c2336c629242a1a82303c7cf19723224afa86291b0a0e5c0d6838d035e451c34f86a30cea182430585ff00462dd43038c9d05861914aec8c8d013e043402a866d25ee089c11895cd2b7e3292336c48d25ca32a2303cd850f9e57d43148c89228e1a8c34f86750bfe06bc0d6860b0c12008c5ba92f90cda06bc0d695f50c521a7c30586090046181c12a8047198a21cc0af86f4a5f3116401982252bb2095412c8c8d1932329404f810d050a189ca858bada62603025baccb9072e0e345d68b75191a0b1c15893f496eb1164a5f8ca90c862dd465ec2590cd92dd65ba825525f12dd66528cbd0c4600cc1c2839319320ca40ea82850606542c5ba87bd0f8a1d8c40486d508154fd665e83850726089412a825919323294194828506062d6a5d6ccbd0c4632e41cb8385071a15bc1c9857d193a0b0c15795d9191a01549fb804527ea3244277832b175a32929fbcc9d19325734a50925b27554fd612f866ca28f32e43148397071a15bc2be914725b6327416182af27ea097cadf94d1197a324427784d717ad4fd631492db193a0abc6628739194a07742b7857d197a4be49fa804503ee32442778bad89ae0c145d653f5835a06bc49a8022a5f30e141c995132baa011419552db8ca64be28a3ccb92792326431b86530ca23274ae68ca9055e01744d58e61a4b6083a3e7ce610f9d3a0e21584411c5935e6015802719ad271e11f89aa8f9f57d43e7845b1b0a33cc6598027022e35e44e38db71356189c3e287871d06540ca02804f1a4657bc6ef4e838856509471849c7996635e431889c725ae18dc32b8659228e377c043878129763a0a164c04505913a0e35e884d1a4535e633d8227046608fc1248ddf1b6e386c0ef86590c625754af6800f0c211f3eafa845b1b0a0e5c1c2829d1af239846798631138e045c01394251c62014496b8637279e195432c80451ce2377c6a782330f9e021c6b987812bfe4c8427994fc9cc34c1cafa4d7988b657d49838cb2938f50944e393171965271e21593171c61116e22d89c7284a33062218cc099df110c21d8cac938f116c22189c708b636146448cb919320a1412094e30f821f9caf18c8d0aca33062148ca8938f116c6c28397071a110c65c84291952159464682c70562271c1138235296232724e3c1af035a07741fc8023008a324458d81f71766054452c4565872e0e340d781ab020e4b6c198445b9b0a330464a824d1cc233bc013811708b6271c2b28051010e1e1c42c93fd1b39271e22d8c951b0a33041268d93072e0e340d781ab138e4b7432f82c3020e04ba690cd551aee04ec0c5817699fb012c0268d2125c634222b2c117004e093471b93fd0c32215442c92c50f0e102497a8087099a013c02696131ba635ac6a181972bed116e6608e6108b632546c28cef022e009cafa824d284a4b5c31b86591ba6013ca5d80871a321e0435e884e88b732546c28cc11af239846778117049a009c31e933300a2021c3c0932129fa16c43c192c5092a186420484070b1a12ec22c845b0aca364ca728da68acb) (ReplayFast.packedGroup 6 0x4ff442a92c525ce10240f6930d099a0bdc665803d02d117be6c280c105c21d84001822704ae094c1128385072e0a742c0856f08e64b5441085ef08b610ec40f45ef8b02361406082e10ade077c239876100060e141cb8253053a089c12b822525aa046cafa8913012217bc4ec48219c6236dc735847d050a117c5c4422599d639447258e1520e2536421f84291c8e38a41a887171cb1000e6c78d8501820b843b0882103be0e5c0d6838d035e06ac4b1803f279e008c11282c701fe04241fc800292c7361406082e10ec220841cb8385053a4b542c0856f08e617bc5c48b0708be335c1208cf28bdf17bc22f8b81084a10ec7184913835a06bc01185fb0c121a82410c27f11f620843e748fb807e5752410c821087623be67982851b6d208641092d508b52086206881f19ae33cc2f782411665207e08d828508be36dc6df946717d91f3e675828520e11d8617086530182096ca2f95f48007363c6698d8b1b3a11f422f80028c0f35f411e8d8885c30b8432382e10c0e53e46c5445b8b0215dc2b7857d19ce0a146da42e1872e116c6c78d852bea0e34160876105c2577424b87850f1638fc3e2880927691e2e69182ad1bbd1e166d582ad1a1d125e33d93c485c336143b0838d072e0b04303838508b60a74170860512160a1496e8db285c3363c6c2876102360e341cb82c10c0e0e1422d829d018206b40d7878505c2008c24b95cb0f160a1421d8db68f17273c0488b00892f16042bb856f0afa125c972878a8f0b363c6c2876102360e341cb82c10c0e0e1422d829d018216040d6856f035e11cc17080230f9e1e123c5c78b1ba51f3eae585810aee15bc2be92e529ca1e2e1148db48f0b1d940488b128ec30e341cb82c10c0e116c6c780c11b0a339c66d8cc919ae08a408a82ad092e19d69e792dc892f16042b784730cea27944f3849713c519d60488b171626125c58a460788b6363c0608d85072e06b41c681af0c0e19d4160876119b6332466b8229022a11fc1568b17125e279c04880228ec30e5c33a8581070a116c14e8d8f1b0a15bc212847308be538c08d8dab285e343c325847f013e0ab49ef46758c0e0e141cb845b053a363c0608d850b0215bc669867508e61094ae5811b0ec21d9404894a68ecb27fc05f89d48ec306b40d7802312260a146be4675abea18a4b0086688c8f0e5c1c68cbc8c0f0e141cb845b053a57d42c0856f0bf61824aec445b9b1e06bc0d685810ade11cc0ee80c1007e008c1708cd3035e06b40ee803f0046117c212896685c30fe46c542c9835a06bc47688ef00450a9e14e86a0818336141cb838d035e06ac30395e5018232b471496170f9e394415382c31bae041c15781311a3a12344f342a78c0e030465695e51c5201440168d852c2e33ac22d8963054e0b24838842b0c4e540a164cd850c0e116caf289630ca61f3c1cb838d04aa08949e982c6854f014411f824920e23854a68833d067e351c6b78e5908564cc2060c2a7005a03046c295e50592125c22f8ce705c217be3238ce685930a9caf282c919ce10c46c286072c2e57d422d89630bde18dc32192d719f517be0289333082608cc11f8249102a336c66b8ce30f12534419e80851996062c66742c988be0302153c0c108be3222060d5f51b0a116c30395e512c60b246449307054d000e2128033095651d441080030f160302153cca9084a00cc08d81af035632e423e864310222fb46468821103e041c962886305520a9c20342c9887a361430396172bea116caf289630c520b2467385ef044e08cca598cda8c8f11f467d45ef80a2361401680870f061e149628823080e2fb42f58cfb26660b8623f95f919910b266c28027287a0b246c2860708b657944b195f50b020e5c1c285770ade15f4170829d1b6a17bcae68675067a0cfc6b085291b8a13fc98e8b8c8bdf18a4a61876485c30b240138d850c0e585cafa845b2bca258c31485810ade11cc2f78647044e095412f8dd31c22013c04387830f021e143c586bd0fce57ec9d582e08c8f2cc411994b31ba517be2c086070ade11cc16480271b0a585c22d95e512c601442f7880f102a4b143c587892bf6021c04282270466092461e847d080a13340a9961312fa34dc4438d068bdf01442c086070ade11cc16480271b0a585c22d95e512c657d42f78249010e530c3c187850f161f9cafd864705c309540ee81ad035e2c8433d864d011a1ae40f981f10552008c49f835b05c1191e2c086070ade11ccafa8d8508b657944b18629139204c4b00866a8bdf014401385ef0ec2191c47d943b08fa11fca318b218b020e5c2bb838d0ade15f40d781ab05865782323d4d100a2202c3c48087010a08cc59081ad035634dc0c58d63068206246f584f30c8e53f2590c5ef11f718a4a59476180a2009c3b082331b9e23ec3c18821010a2c84403878d2bf6345c4438e2117db11f42554b21835a06ac20384050bd61334a7e961309e634fc0c4818b1ad123ee962878b080e57ec2f58d170826221c23e8e208ec306bc0d681dd010e2c1447d878300464b1402281f9080a34fc0ac8b208bdf0144113825504be373ca1a864b2976345a164c0271b0a181cb0b95f508b657944b186290b0215bc13f82850ec21e0c3c08785258a4c844118bed0bde11cc0468db1044e097c7088051059136c6aea80451b6212ac23e8e111a86)) (q (ReplayFast.packedGroup 6 0x35bc42794cd1cd535be6ef93fd1bc91e2e0428443005a35cc6ef878b1add36c62218d229adf27fc3c093f52bfa353a5c4cd1d1bae22941568b88914b50146694607914a380466f800300d634540388dcb0092021422194bd0c0e381a452c003071a01ac1cb80710582030403a80850c0e57749fb4607871a000c035839700e20b041128d9a89ff195c35c40859b36089ca5b86070eca36c447d800300e2089ca5b86071b6223ec0018d6f0eca01a403683970aee0e342be8085049a38c46b98d231be6229419f82c71cd614a473882b109fd37ce718848d1b9e39aa042d4b70c0e1d941138db111f6000c034806d1bee3454042848d1c0e373e32c92d69b6336c470082471b5d36c6126823f1b6d181e3038c94914b19eca5b8227072615f43b28d6f067a0214126823f1b6e18c447d8003002e001c9a38205063e0cfc3664085a96e35bc11388a51ace37dc7009607048e18f46d784130c6223ec40a80030182337c3c48007004e0214b02818b1a7535be6b7824f049a37ca6b7d3991c0135a68a38dca91f7010c47d4cebab9a372c6d7822d194132666758c99196533ae6758ddf045a36da675c23b048e36aa64ccc9d045e3262646cceb1c9523ee318829b0405181e6b48d8100c632341138d85000623ec3034d69991a36241188d849ac311bc9af4d3f8242345e093800299df00ec04c48fb853623ea675c4251c6132366468ce3800e00ec0014cd7870a15bc35186a10c5e1d1265ec1ad035e18243058022991b32341138ccb00c619c465e4ccb844e026227fc4ff179932f6ae58e012c1e372a646cc8d044e18c4101829b044e0e5c1c2951b01353236646812d0006018c11386710f913236113809a99130aa464447978c4a0c1c3cb4c898d7a083a61ec25f29692fb611982ad032254245c4d34504152dae05b890a9643496c0f54b17872e0e140d780d301ae010c14f4b1580820342584c12d160f00ec04b4b03835a06bc0ef807100452ab63138039267607aa51fc22d010d27fe35e820a93cb08b4224863f29bd27662dd81c293af001c08349d1a88e101a4e5c6150476199a4e4c069020d26de6778dba92fb37ec72893ab1bad258e2cb952292a737ec23e8df6922749041f048a59c0210dc6fb489f96662c4c0748aac90f71f3c240847f1c6d208e03894b09043165c39a481f890233ea3e7c5810aee15bc2be8d1d1a4e11f468c47c99b0a365c11a8d808ecb1d946e5824d1bbd1d96119823b1c011d860d589b70b020e5c2bb838d0ade15f416389cb138603a468a8d1d1a4e577423e80711a3112ae71f95eb05c50a9e15793e92755056e43d815a844b195c9c240c180063614669810d022e342c02f8c94800757d40608225070a0e5c001829d03e64f3c0fa81dd26fa0a9c34a861107f209845c58974800757d40608003044a36140d6838d035e12ac0ee8631007e094c130820700460fe43b092331716254c16e89148ec30fe40d681af0ec22e2c44f4761872e0e340958d0b05822e2c6c082ad178912ae6c280c10006089411382a719a611640198d7d050a26ac3e0878d2bf612aa2f7c0390c4e17bc4d544abab92342a170c3ed19890a9e06082a70006089404884b285930b24214843f1c590b261648e30854f06b40d782a70bf617f401142a7abea03041128397035a0e140d782e1004618242558261054d12ae0d781ad05c2008c30495f50d42334c0d781ad05c2008c9e795f50182000c11282271b0a0e5c1c2827f053a094c3b08397071a12ac1fc8e311bbe0e5c1c682c31cd657141578d23091a24c23b0c3f9072e0e343b082c32b8a577449584291ba6346471b94170f92578a3b0d3cf072e0e34255d5c905824e12170d5f5072e0e140ee860b054d08962558385072e0304170803f053a08943388d850ec2334c1428e3f0f821f9c5818b8b284a15946ce95e31a151d8601f8d7c89570304170803f044a36141208d7c85c3026406042c9884e3972112c6711b2d000e06095f505c2000c11282c91c96096ca3142c981820b840ef82251b0a06b40d784ab059200fc01183f91c5210a447b824b1c2a0cfc1fa8e551cb10b261128d85000612ac06095f50cf616042b78473072e0e142be829d0f9e41c412082c9160a00f458183ff0d422c2431784ee8957030417081df044a33acafa80030cf616042b784731b0a0e5c0d68385035e095c129829d0f9e12ac01185fb0d4112ae8388e15070a0e4c01e80911a8e0c9c5b5830101722742112c5810ade030417081df08e636141cb81ad070a06bc669811b044a089c12d8253053a12ac1fc802301221d9421d8db7050a275a255c4ab1b6e38c422f8033050a189c0f584250bdf4aec20344ab8b0215dc2b7857d08764ed4a01880b0c7a1dcc71f8db4844b089421d81af035a0b840ef84ab00463614001888719a6046c2c0856f08e6117c09988a4895717bc6c2822505c20304001888719a6046c01f845f276a201c40588230ee612ac71f8d0f08fe36ca2f7cd85044a0b8406081df19a606b40d783f9004600fc9da880b0ee638fc6be4225abea0b842c0856f0182077c239800328c6221c6c28cd3072e06b41c281af08be08941fc8023007e00f414e8db71a9e0a143138a3e844b348c718842508fe30f2001c0c105c236140d687610006089c12b8253044a17bc66b8cf319f6338c01c861b0876) (q (ReplayFast.packedGroup 6 0x104006802d090602143c388591022221402789e4910b1e1c42c8783258a0fe40428d9b1ade34dc33d865728a6503c6f3863b0c5e37ac3628610902336ac30c87bf8c7e199a303c45b005a181c442848307f22c0c04288110f7d22166cd81af0212047406888a52576254a408c4590f064b1498a460789060fe4581802d08b602140d780d926be09fc0848607107e1f143c387bf810e19fe0278d808c0f4d7c0848d9b035e036414d83f9160602146d5804f0c7e36ea241c45b1b36120c33d8607005a02146cd81af191220443df810901a635840688ccf04fe0a6c405867f20e11efe4088c89110a1efa667c45910991efe0428d9b035e38a42378d610252036468c827f0536012c6d980870f7e20fa408cc89010a047440887832ae1204608e80b1010a366c2c085770ade15f40d792c525ce4c5422c80d904fe0a6c41f88111b6932266cd867b010a001c0208cd7191211640658ccf258a213266bc0430082001c042827f0192333c973883f1af9333e66781ad03561e0c4078087011204446c5863d082a13cc09081891a0e062c6844ccf835e06ac028804f0096374c68c82bf01f9322602180410162021406b810919121e0c0438051009e01346a18db31ba635ac30c95072bed32269628d9b1022350ca298e3b0c5e1a82408c08500a218f404393330f021e1c4084607810a366c0d78df700a2181c01680870f064b1497388a512a6036402086191a761024a2984cd1c124e9c66b495388b211bc98a8dfa914b02146cd827f053620fc6d7460780a200b408480851b3606bc30380d31ac2034422c8dfb04fe0a6c98a8daf101619fe3b9883e8c0f042431e80b1010a010c30c8daf0c0e035c13f883f0f7a1f14990880908261054203844f0b62126ca6b46078c7a02146cd846f1bf619fca07448388b6366c3038109114a37dc703805112a6009424149539c0e35844a98c44890718f405880851b36010c30c8daf275a37ec23780d704fe20fc3de87c52642202424148a58212366c2c085770ade15f4088811d114a32246938e511ac2001c0904c898c7a01440588085005a4ff442a8853258a4c84241c413082a122424194d6914b02146cd8e371c5211bc6b080d7004a010c13f8db327fa4ba441f460788b60214303802d110a38dc9fe861910aa216496287870812021c04584cd009a35ac19e8e11032e4ec46a1488581620214028863d2666021c3c187810f0e4b14408d32110b2204420a485184fe0362408c5b10c7a1864a558407089e534a30bc1290241181e22d8085072e0e341618607009e18fc30b8df71c0e214468a8811005a4cca423c29b01b120460d589530252040a30bc6071b3a013ca28460788b601d40428d9b035e374c6f2805129c236ac31888fb0536010c135820701b20c7c2378de71bae185c9d6445b810a000c06080490c0e116c03488111b62211c66d8027010e1e1c42c8d6e908f0214001845b00d220443038db1108e00b40018049010a18fc0608884908f000c02480c11c0233cc6ef8e6b004e5702408c6071b62116c6cd867b0006019c03486070092030404288471022339c6e98d6b004e021c3c086bd10c9204604280c100060124303845b00d2019c6cd867b108e22949a98810914b021401380870f021af499088a51ac64cf423c48a5810a4e749db86a91b36390c96b48479c6233cc6ef8d73004e192c42380871ce21e04644956a902333cc6678cdb1a0210dc423445b8c0e116c7188d191bee02146738d9b088650143c086bd282e374c6e78ce71a3238dc2218085280a1e1c42c93fc88b7116c3038003009203040428811086e18f469188a5004e021c99987830f021e1c962932110b235dc6db93fd1a4936de0368d090d5236da6bbc00300da366c2468db71b9e35da6dbc049273a08247218d9b0c62001c00b83930afa1864203840908b213346f98db704a2081418f833f0d9a584473f4df39c86366c38e8e8a9b6f4b5c71048a58c7a10dc0428cc9114a1e0c3c092c52642104c20a8485091611fc01694d69a4700b400184370092030404280870f021af469193b71a21348e21b80030092030404280870f021af41c683970582348c9db8dca9a47021421b94170d76451a426c619080d20460018049018202147008cf31a46009c21580870f021af44088d7300da377c325884c902338046918cf30006181c03a816d102201ca6bcc2a92709204621588111cd61964477d2d71b35116e3038003009203040428397071a35e46d880870f064b9c22d88ef04420b0222dce311bee116c41f8db291df000c477807504d2087c0608049010a35e43038db1010e1e049908db71be6538467d4df3a70a366a6dbc003018201240428d790c0e36c4043878325ce38046db89ab19e536c621584431c6133ee68793e31b7d2c06246933291df02140608075025e2732303c075000601c43038269071a01ac1cb82c1009202146cd822511de377c6d58dcb1602336a477c003009223bc7038e6b1b7e33ec580c44329fd23be6bc9349000601240608cdf0fa21e1c0438db105662c046f9844311dd37ce2218e0099bf19149d5820f0f170acc68a4607871a000c035839700e20b040378049018201d40428d9b0c0e09ac112878b1c0e372c68a8e0119be110ca5e478b810a1e2c6f98d251a4651446884df3914a1e043c386bd10b2) (ReplayFast.packedGroup 6 0x327421292a2833b06ac08189e710f61f3c2468e28826304c40ce8e82842f04246b080c0833b366c2b2819c8263366c0ce862925f2366c0ce8483026200b42098d85010a0e4c00180c10092021c3c086bd0f1615dc209856f0b0215f46cd819d090604c41c98ce71b0a00b4060808500060124043878325ce271c6da87810d7a18a410b8e3719be4b6c6e94393810a366c0d7846f1ac204a406c81091a320a6c02583931b6504c620981311b150e4e01580870f064b140d7884f155904c60988483010a0fe4581876107260484084867f07f22c0c0d781ad00460774244802d010e1e0c96294bb0bd6101c22c80d904fe2ab46be439387f2120c5818393009e012c6884393871a0fe42418b03072e0b046c281af035a1d8401181dd197a04c40ce8651010a1ae41c94489835e36ac244881115591d86098819d1b360fe42418b031b0a02141cb838d035e0124035879905821d84aee83930536036422c802d010e1e0c3c092c50d7a1014203881f099a17ac9d3820f1bdd207e01684070bd6188c1078de68ec319449c243938f320e4c0d78dbf00562ab4043827f0f06036496294c8872706bc1c9827f01b2116424493ab0fa21e1c0168086891336ac01595f1298d0e4e1538aad1b5504c62098d850906366c0ce8075010a0e5c1c680030182005c244931d0ec22c0c0358393058204c49a4808d2bba542c4f3881f19911d8604284831b0a104c00180c1091201246cd819d00ea339c01380870f021af43b0878b80d2374c9d593071c6d1d860608397071a346409882171c6e21ec163946c8727120c0018017033a01d4581806f00d604c43b08393071a0d223b0c003018202146cd825f28c61d82244c049002e38a4581806b1711104e0168051090602146cd81af110a23bc209846f1ac204a406c810904fe0a6c043878126422ab467d441391de2214028840d1b0a120c0ce80851b361e2c43984890f32021c3c0932119f6104c3e7887b27c63942209c051010a021c3c192c5035e104c427c27f29920362244cd9b10e602c404281ab00d24d74084884f00a20214043878126421e0c9628e5120e2190ca63862726661054227848929a521ce12a88fa8f1701441cb838d03560b0c3c581030212021c3c086bd10e51e2e452840d0f324ccc3e7887b0f16375a3ccc11d0f3123be0ce864d11dd279600b9212842f193433d8397071a4c64a31864d0cf6085c00148a58c86192c6f248859b3606749838051010a030404387810d7a361431488852a9a10346b495dd2a09221602880c1010e1e0435e800300d221ce6ce93ab1b01214620392bb03d5204622c88508907120c6c246478c862042209c7830f024b9c99084130bd6190c0f58dbe8907366c0ce86470905213e6ce878588fa21ca323c6532791120e3c284831b3606740429307000e374c21580251bca191c3218d111023044458047858906366c0ce80850f0a185c9838209004a001c323878b1a3234749518d248f17013c1048111010e1e0435e9321275625f4a1a8e368c2f001c00186290c2d1e1600380030c521e1430bc46f279217fc35080c90c2d1e16215843d1c51185e23784b28c0f189ca4f45658ca24f22241c00725ca06760ce84431b2d116e0ee8043004506766cb802d0c0e120c22d80851b360e5c1c681af033a1594003804900d60b0430b846f044a358406c810904fe0a6c0438aad1b5e1e1445246179bf620446eb4565833a181c241845b1b36159430b8dd7009e1e2a30bc397071a089430b82c08f1718fc3c548119a3a0444aeb884e8f1702146cd8397071a0894a5d82c08acb067430c860709060fe422d8075010a0e5c1c682c31022372c6fd8e07009e221402182690aca1e2c58948859b3611bc04281ad035e358401180d90212077413f8aad1b5d204644295dd1022012c45289b78222021a452c7810f0e1af442c84791add20466888811009e21aa442c07501ba04844088109025218e46eb804f136d0676303848307f2116c0388b03008206740848d85022222140908d06910b229408483f91606010c32f80710c3202140888811110a18e442a8859286e4b9c3c384d313ca02240908cfc914b01c4a124799822234720cec45b09060fe458180430082197c30c80851b3606743cc93fd25ae35523ccc08509060fe4581845b0082010c30c819d00e2181c45287830f024b143cc8801284a01c41fc8b030086010403a8397071a3224163882304da0cf432f8cfd00e24ff469084f32595322606e8884914b0fe45818041008618640ce865f00e2021c045804b033233f4af78885a7fa20462c085770ade15f469386171ca1181e241845b010a00b430380070082010c4088885114a57bc30c819d27fa503c6df8d550c76541c73f833f1c410676003885510b24b1497387870812021c045804d13ca34ac19e960b033927964a995e8914b001c4428043008212541fc8075010a366c4f2931508b204d406b827f19121e0c3c392e710b220fc9fe940f1a6618eca2988a49913021c0258d0a93cb202c962878910aa021ca07804b009a18ec68483471a51254e0aa81ec914b36fc6e28dc10cf61b143179346910b06ac084811d02264d7468a48118c0e001c4088109023a044c969481188b6181c0208007005a120c0428811010e022c027804d1a6e358cb0581991bb5204622d86070086))))) (q (q (q (ReplayFast.packedGroup 6 0x16440da537d83e20a829bbc49b18e509be193839d03ca09bc146535f9cb22ab29a9c3bd2a654d2672c8810a68f02dc7b1533b8eba42da99ac1f7064d4cce0fb832ca6632e945568c7aa64731d43fa923f1b754c761d283dca62b0e9440853138b6e4c8a730c0591cc14c2e3328724a60f0f146dd52f584f20e72974cd7711213a5e5c48e9703814b6e2b4857908ed4b663d382dd0ac54b560f2832c9c13078c70452d3a49e4b644ec52618b2e498290ecd8724394b2e2cb80b124c31cd4922d271109d48766c29340a427491c3d383bb0b2e2c0c427873507224dda907c75b214d46de39682770739375e2dd8dd69bd70e9c6f583e2a36b017c04b45638fee0f8a283c5b52489123e247840f0ac6141a8a3cd63156d3d366b18b64891f127c207848e9d170ba43f64e838792070a710c597076639fc0da40fb81f6388273fd27124bd39ee3ec87aa9ce3492c0518dc49cd72c0c3d94e5d8de60cb272cd27907c5395692083e29ca30f141b3891312d1392e1b283671465391e00e80fe9c8756dc0e64e3b86ce295a71bc4551b8938c616b8be09c5b0e441c183971bed38a61c883830651388607c80228d9b0bc43664e1b86c6425270ac3290656011410147a38f461ff2708c99913361842704c2ef0045381e3fb87a71ac53806367832e9bf70b7c16e8b0c9bef4a4ca38839c9be70b5c16e8b649bdf010c9c14deb8fee491c4284de785ba358c6f2d27907c9377e9858f632132043c7da4ddb82323d8a6ebc0df0385317e4088c5e9aab35541974dd3873a4a4c13b86109b630eec6d84dcb9b962f3c0708ac49b9f20445a04dcb81be038c5754dc5839a492c03381009b830b7c16b8b189b7f12d486a427d815209f26ddc0e10b72070a6dbc2dd174936d60fc82a09b67369c9a04db1853e0c46188839c9b5f0eec16b8dab17c207c469f4dab85be2d52375c2d70dd536061b390b688cb126c2324d778ffe0f826b9c3c5038535be3fb8d6b8f4e20426b4c3d70739359e1dd81f1113e0cba6b1c5972b3935861768d169aab0e441524d4385da4fc269fc273053d34ee11f95028f3310a43cc4bed809e2fb24e5c63f139534ce02796029a5700e4a3f4d29885e4eb2693c63d2955329621d94028ad710ec2b545818c4a1602646c2d71949085e10b8c8c9a4b03d4aca4d238b6e56aa690c5bb2a0134761d5921c9a33009c97a4d17877654ba68ac24729c1344601b939e9a1f0154a274cad875e32b25c4c5bb1711213e1d9884e961301945844d098072531a683c05d2a09340631995be99fb11049df4cfb806e514a679c06126f5339e11a941699c70fe49c54cdf80b64e7266dc3d32611335e2468643056219dc3594ccfa36e1c3c38b871523691f3e31887ce99930ee4aba4cbd84c2543a65cc3cd247e48dc2dd8b8903821bfc0b6852286170c2c1464cad8b2a56f2654c59507c249e4ade4c898b160eac2a685c9258656e25c4c3cd0e992c0e1d985970f4e491c0da952924bd2c0610a937e95b716cc1e387052b0625f2560c3a305ba0f72556c5912b3920462ca881093cf16b42e449c7908217224e1c5a90b1617224bec36707c9048e0e18ebd0245056e04f802f02b525a62da8173038123be2e487a10e9922961ea8f4c913f0e441c0888583e20a7a43dc2c3058e028ca9048738776483c1944851874e46ca427c597036d207e34d83f6902302e40db47cf80860a6c1034799805a186431e879901121e0c3c092c52642102429694fc8f3318f401686190a8e14eca25840888f3013c23c478ba58a4b9c99a47618072189c204445b835a06bc22d467f8c5e4f0a33ac7390c2f17743aa45eb99a6042c6854581860e07b22bbc2f70d4d1226a0a820e8827019c083439380be345a170cd93084e362a0cec62705c10216244808500ca338c33a4131819a1a72042c131192a104c671819d010a085c6c58d8f072611fc69f8d0a872706b40d7896912d6008a10bc43b085238a2042c19d082602141cb838d0356018c02f82c1042e0e4c7148d19022a10ec2bb439380be342c0428413033a085c1c68063072e017c1608ce31b3606bc0d58429113e15dc04780c1022a0344069839304fe1164838861905c115de44f808f24c2278a10bc38d00c60e5c02f82c1035637dc6fd8d15085e11fc44f8bbf15b6023c06f8a00833b338c209819d1b360e5c1c685eb042e000c031805f058216042bb8d848b03017c685457780c62e2c6c0948d055a023c4f14413833a365a1c9c1af05360342170c03910a106766cd86292a9a366c31493171b3618a40988085072e0e3416184130726122402f95dd033a0b842bb80c1072e0e144e789c304c20a72170c0c1070a0e3413f8671011e098c170419d8726001c24481af033a09fc2bb80d0833b366c1c98007010a04c43148413009212242f5805f033a15de0478670833b02142bb8d9b035e034414d819c8aef16042bb856f0afa37947288e372952349a0ced5dd072e0e34161819d0c2e120c3de86bd275625f408a8d108c2f41c408a8d0e8bd704b46b0448982623252241c0390c4e07aa1c9c0850262366c31484130006120c01d86170725120e6cd86290905104e1cb838d058632846fb8dcb114a104c001803b09074f3c33444139bee017470381ab00be018468a8cdf1ace123415987d11582204c20b817314a50e4e6548cad1972) (ReplayFast.packedGroup 6 0x48f692783cd0b7648f2a46c0ff2b7506060c0817b0045514e0fb8e28a77f0104021832ca66b0e4413c80d100824cd29bace7f16ad498e5aa82db174909be137836b24c54bb62cf92eca6d7002404a535f9d9e3b0c1178ec0a63b001c08052638eba2a241379263214d4b56583803b00220342931cd6106e21aba915c4c90b0548761d183e2837b48fc3ed81bd056a05b47dbc20906913d363da8ebd8a3a068a6c4cd89174d25ee36781472b2525e64bc897b0045385670a94ef064d39ee2dd83cd1cf53a5e5d382d117c539ee91f92371d2d38561938633065537ce1eb834a9b13348c63a421b87ae086a6b4c2ed1ad11abe6f986af1775360619486311c291d4644787509acf0f346dd47e19d7a047a357c2d705a22df2137c6af077a09bc5448be11b961f82616c88f247225a25ead23717112a4e0c294668d5f09bc5448c2d21fe2a4c6f98bd515122e9c13886af0fb64e6463a4c2d8b2e2a4c5ea922b15262f545448df307860e945cc8d670fe92f565448df3074a2f8c7a68bcf8f4e1fdc5ccc3c707c52bc66dd8bce95272a2417b8a9318722eec5be83b3016e48746b14a9395122f846e583b504de1f869b580b704e20bb43f046af875e1e943ea81b10d5e0a323f0c3af06520cac0f281470fc1288e1b4807b03511f8673d81b08d5f051c96a42b984e20ebc3f6876d0f4a1ecc6b193be84df1abc37783bd0e521f8454482f702122f545cc80b705a2288c54983c305da0ae498e8d891eca3edc6c087f727060f5c3eb804104dd0ae654980b7075e2bc415c8aac95e30d9c54d4a93816e0ebc53a8c2d0572317a511cbd505a2037c0718c29144656c45498adb18d9288e5118af124f225f290ed48d05712e665448bd516fa2e641d28df30786291c1f1927918bd2f565dd8b6517aa0e946f983c726bd36be93183e29b033d947db9375000e4e0a357c7e10d9e2a24a29921d1b5e02dc1d782f70572358c5538c390eb2360215cc3cb04e20b443d287ab0fb61e543ec82b9056a047c149828d0d5e013c1168621005607b4a7987bc9b5f2a2436787e1243a514c0718daea8a72df45d38b65074a37cc1e183e32827498c92f53e998524e661e580e32b094e2e2cf8470a6fb054ca09533186d2069a6d7ce7f18e9359e91b931317251f861da93e90fc2359c3778a8907962bec6d787a52661359e9b586ef17aa2ab43d2923f158a0f346b3536b95122e923f0c3b527d21f82735d227111d372e1688ba48fc30ed4367936b0796372c17683cf1cd60b441388e7f15fa52ac6eb82090fc139fe73f8d629cd72a245d38e6b273139ee73d828ca6d71b3c544921ca2670914899526b8f5e514a3c9c0b70f2548765f18e7f1e991f863f082b4a1ff02dc5d34ef19de23b6c1228ef89c7715ec2b684e89c631e946e0c3cb1b5f48fc6eb4d679b9627626b0cd6105a20b545864d6196320b6c5b24a89a4d63d6471d926b1ac2359c3428dc1077609cc0f8829d016252ec6d7928115121eac40c8c670b2a4e2a6b0d26b1eb238eca5d926b1c6236bc9408d611b8138ee3ae883c9ac32a243d387f707ca0d546b04d67821237046d7926b250207c41dd8d6726d64df26d7d26b0e5238ec87f8dae9c7749ac6d7869b1eb230dc7188e3a9b5f49ac1dd8dc103e234fc90e8daea97b49e41f04dafa97636bc71dd26b0dde0e9454487a70fee0f941f183c31c7552ee7ac8c36a6d701049b5521d903e44367ac875c9c971d74963444d889a06a262fc59124392a261d28a890b22317a6e0cdc124d61ca472590ff8d0a02149a04dab9b5630da725cdc104e6392c93583d51b6137067ac875d1eb237048534edd9dba4434a9f8f089dbb3b7411d824721fd1a0e2db868295130e9462f81b51022054c544546d8b220e9490ec1530369392e7ac926b0e520424a5d94bd28da4d0490e8d89192a09247258b2ca8db09cca36805f00c60b02a5ec3d529750c561c88315053d52ee7ac8dc1212a52d67258b2d06d229d26e0cdc1165a0b545dd45e98bd20fba6d8c729077636c414f856f063e1d2276ecedd045e3bba0fcc3bb03f24fc21f8c3d307e152c61dd86ed0d2e1d0aa55c5bb079a0bb41a5946727231bfc0b69390a95302e40d9549f85aa2f82a23c3b3102149ae9359447186d52360718c28a8ff1c14690547587664992a23c3cf24d6511c61b538f879a16ec9c7924ea8db0eec583946ca8e310a478c53df879a4f7aa36d6090125519e1768348a8c701f42a781a6a4c30ecc930545391061cdaa28c1cd00ce492aa27d0811f6a0acc8505447877650f63aa83f2994f50ec653824b196950ee6518df5049e380aa1ac6f3065150be16a8b54a82f0e4414e5415807602529e2d3c51dfd504e1d992650f5e55623c9c84f0f26047aa02c3cb2a71500e3588c72a7ef017ca0953f58e9a2c0c44452138766484a9f8c03b05394f7e13982c1254e037435493df13b121ce0fd8872a7d30f4c1f653e3807a0cb29efd23b249d086e0c0821aa5970d9c84a526b87b64b2a297c52f24d54f4e9898c74a79305b41a944618b26118439a53c59dda08bc79f52cba41e38c46d58daf190e09cc9398685074e4b2a9e1cdbb168d4efe6eb8afc9c03051c70053b5874a0f8a9d6c391065d4e7e1d38732a73b4dc46d45399956e375c5b2426f874609ba578cab7155a2bc29c5c46518e54e163ae90a6a6ff)) (q (ReplayFast.packedGroup 6 0xf2c13794ef10ee48dc5c946d38da621da5c9d31315d529d65c9875d17260a341378a75077e207c5fe8bb117762f1c1d58d6f168d2ff65c9828d14ea0f2c1df881f04de30845f48bfd24cb0b5c631c3a5269130861e583bf103e0eac61082d707c61fd43fb92370f4e2044a0295b118c530861d583bf103e308440887a5246e5014ad88c3094eb2e4c1378a7517622eec5f18c39874a541a53aca7505ae0f2c13783a507c61fd491b8c39280a56c46054c3994ea0f2c16b83a507c61fdc3fa92372626491c93e8c7494eb09bc5f48c3924fa165c44092271a3a29d287fc7a7285d3a96a1792712a2936261d98d889d2f0d64a5e8d1c98034c4c6004d89911222446bbcd891aed372e0ee81df04cd2e4e5c98b548923113c24d84909b6f05649994d61a8062f82691c03b01a52e4e14683d316fb0edcaab42ff90ee1e941d5926505fe497a5b8c3d3076e0fca5b2c5971d492d1e1e3949695e31fd452bd2372a710a36146875d14ad2b0625a8f6894af0a346db90a6948f0d6c56b42b981ba3482146cb5505720a341dc87dd87a2555a36fc465168d0a361468ba48da748fc57843ef879e0dbc1f7428d851a372c5f0428d84de30441468be08d5f1b4c36f85f287bb1944308428d84e20f741e5828d0f66375c57d43dd84de291c35787dd16e22d945be83ab07862e4c52b950b07b9295e3fa923707864c4a3eeca470fba2eec1378bb106b60f1c1378bb1016e0ebc56087f70f4e06c40a88a568fbb1f741378d228fbb291c35783cb0fba09c414687f7075e35823eeca470d5e09c41e5828d0fba4fa26b0c35b07b90a3605b828c96330f5ca754a47948e2e9255bc5a10df1291e13780b7148e2c9458c8d6104e20f2c14687dd2731291e15c83b907a6555a146c3af0f4e1f5c146876c85734dd45238ab727ea43fc15c934715f90ae65d3826f18262bf45f18e97079209c41d78dd705721ecc3d387d7051b06c417e828ca9bf085494a543f80ba50fc683534787aa08541b793472472223c5c4924f0dfe1aa4ac4534786de0f342dd895b038203740b6934711492ade52394df156e09bc5b883b329ca0f14a8254e5948e537c55b826f16e24dd45be83cf06de543ca7194e4aa1f537c5b28a47156e09bc5b8929b0f664bc45c954df948e358ca5594dea68f0e445804a47948e4d1c9fad0ff27ea2e9a75ecebd0f514fd661c83c705ba0ebc1378c13243a1fdc3d381b102a22a9a9a3ca4704de0ecc9fa8be916e20b749a3550b86b62df29fac3b327ea541e1e39505a5361fdca4bc35b07c136261d99496948f4dd4523826f18260eac87f83d306de36245f18215246a1bfc5538c7502a216dc0d887a5246e5412523d375148e0dbc1e9826f1ac61e9491b93771a462ec410a92350dfe541c6004d239a463002a83c5b72a0b1d2c354950385860e0c1f65235842a0f4c91a4a4784de2dc42cb92b11102489c5235375a6ea2c329ccd399168d4f0e1e693c2aa030bcc1ce54ff84e61a3c14f804329ef18b410254efa4fa2b32a72c87724f94ce6427933912b5538e91f92371cf60e4496954e184e625cc44487b325a51e4e16d8792a9bf09bc5b88acd1ac60f343d2923f1b763002a6cc7af11064ac2a6bc62d0541534e3428474a9571ebc441927ca93f4a6c3d954978f4e491c932830524bd514e0ac957e948f165c523537596ae09bc59286dd26e950be1d5859102b206d29fad37716f925ce1d985970f4e491c4b952d3879a4b4a523cd1d1ac6291a9c2c03d02c14dde36e8e7ea67717d437a53358f521fac1845333a56a0c32991c00b0026024a935c597076649ac42752d585460a7c58ac043292d2a26a17949f163109be544826f06d64c8a48dc57308e509be7ac875d12360ef413782ed02122a2439483d5162a3ddc5448f5925aa4cec1b38aa49bf7011406d4b15a66603446fd81af16294cce0218041064d4c8e6db9384a5eb0f641f652d5816e2df2965c1131d892f565ea87f4962b4bd458a4e15800e058a58acb151c29483e16382c300d24d728a3d37718cd386e008800701a937ee99a80d1035e0e72624c5bb079a07024ecc3bd0dde16843a4495b879a276248dc95b12362a246244bcf82be4b3a4adc36b123524762cf84770af213ba48dc91b29a630e45538a89174e0b74965491ba9a6246c8a394d3123639fc3678d630f4a48dc1378bcf185216dc4ac895b05da0f64544920f042a2c041a5817b0dfe1d2c354959b0586514c07d491b9512291c2cb826f179e2a245c985b729a62df41e383a71236247417683d91bf60854580834b02f61bfcaad93f511120e0c3d39247114a06d492f80fb028e1b3c9994dfb96fa37ec70d8b0c979f2f3c7ac8c39154e2bf45448ba705ba0e8c1e2836726460f72907ca7525aa2cb25e7ca891eb22f3c624c36d1bf6483a5e7cf5915122f3c6248ab715ae451e16e920e989309bc1ea8c48979f3d6413783d505da2a246fd94ab156e2b5c8a383b1179d52aea558e7b29ad4b5603d8dfb25a952ae5be83a7078a0f8c73d87f498930854a554a819502153c2a38c4895032a6c2a18a80a68f381c5cc52d59d8a042496a9346a9af1e946b154d384de53361da9354a9871a246334125824a120408f4db79b6e30da6fdcdfb29862df2a64c6a901ba0b12a63c62f0d3d530e16d8b2ca97707840ef82c29f0745ac885828b1f05) (q (ReplayFast.packedGroup 6 0x21ce3158872a5f716b497d85c8a2b710ec79951318a9a4e627e9d1311fa63ff41578fdca263456c9e99130aaeb0ebc0db55719cd64892ab5c011000e0362a15c1df28555566a5e81b6aa7f49c49825533878a25a2036c06d26f53a0e06f8e82aa5f004400380d0aa53197c3084ef18b5e1e943d3923f1086070c08a85ca89c33bc42708e99023a3eeaa91c247045a452aa90d0cb2132093476553bfa3aa4efc799551b877a1d22a87c5ad2ab5542e1c4837f0651541e2d683c7260554162318f68a9df05040b1549f83ba527aa1dc3c725f9329e653943aa9cb156427454e388c6259a13ec27d1ad1448e2629122a9c33b1484e823b2101130e17884c29ad306ac6b44ca9875e32a2653cca70492093470e54c3874a06da8eac44308564752a4fc1e1053d523622193bf88523c6a5ccc3a717314dce9df9372a8ab1a140424f99850e0a147cc53a58c5e4e9435252cba482487218ac3bb0629376e47682dd11e923be2d688ee8237046c6ed510187920a52485c1dd22011df62d7877d037d22660fb8046912f242c44c82cf112d242e16e82d712152ad66568ab48197032c011512385de515288ac6312a191ba61e283e289c33bc408881151d95130e37484c289b7138426d4dd38776374a882c7a7036d44060ef82649e2b1e9c6564119807a0cba085c1191e2a042c7b44edf8a9a3b7a085c10b1d953c5608781131d1d390e0328e4282333eec7a581191d313bc67da92cb21310a562d7829503813b7e299853f15310c5e01f91b486230c5c18842399e2a08e476f822f048e3bc211ccf15049e08e47784edf9dbe08ec8804f15a20a3c5411582431de13c5689e822d1e29441688a9105046e3b92881d123220608bc1238ef6a2073b8c11d9102a247448c799822d22ad50d62a685491459046e08d8f69022e3b2a08dc11b023a3a3aa11c39107060cba6edd0991bb63b12a01c60109954fd6115906aa7e7019409a45538a2a154a9f4c2b1055a423a8adc2b1055a456a9e9c2b323194f0e30085f50de54ed60ee81e3276936be1d38daf273d4ed630785fd286949ee42883a724f54e8629f8a2e8f6316bc1e285cb0f62070a06ac0a3007603529ccc53314890dde2d783c506ed4e463f985cca5a748dc91f827307aa4b4a93cccad24f2487292bc3c724ae54e215bc2cd04e20ada410c4b90a510c261d987a7248e213c41080b10611291e3708a46a6eb14ec0b98f4d12d14d262608cb8a66b4a7c39a4333873a0ccc16052598c661bd2369d2590da6304a92cc6dd24b103f61bd80fd0c214c760338188a28f002498e4fff8d921be27abc009000e03fa721c03f012503f64f2801d01f912462db80e3092136ae1d585911ead30867ff872495d7170472140f984de03e46084a89876e0f44a7040f9a28e03e440f8109184103e607c8a891b5630dc5758c869513451c07c90a72a5a2a22999c22f1e4d375e1e58dd6a55f17049d0529b87aa538a931cb5503ce2e927d2cfa52ada4e1c3bd891ca4b31b6c603514781f2498c853513983ce41aa87dc2b3227103e611380f89f6f0e841864f3983ae4fcc10646258c4a07aa365c65b0d9538de35390fa9b9f1c1479c4db78ae638da39bc27107521db2248c6b109210eb61d68736985b0f3461695389b130f5410a83cd0b762c049c8834a9adf4abc33d936c98fb321ca618ba4903f0efc40f4c2986b2379468e4c21896a451c86a4c0180360054a464bfd877e0e72596c3ab2a092bae94d87f706b60f9256bc15920352abe318869c948f0eac6db942e86f7006c00a80fc856b0dec1748fb705691f762cf84ee8da71b8463e43098d0a0a82146c3ab02a24cd468e40f9851a1b4c139826f01f22c941d587dd06122abc36f8dcf0f4a48fc9e1430984de2c941d5828d04e61b7c6e78a3306c2054418446df877e1a6c96a928086131ca41ec83bf04e606ac1ce82e907561eac3d488190fd60c3418486cf03ca4a0414f829d16821a1405885950dbd1f7607c8b5704de2c941d587dd2a0e2cb23eec28d17621b4a07cc6d3051a1f7407c826f0ed62fa43548acd15ae0eac1e38a4707c21fd491b874f0b6e2baa5f4c21507aa4f7a3b5c21507aa4a9a3a1c3c70ed503e6369828d0fba1d0c1df875b133203e408490a71eee046c5f1c4b721a9266613988a481f31f74369828d0e860e041df875b01f21f3c1ec8109042a4a9cae195b126d20d4c0c080cf007612d45f447cf87b2181430586b529751d0e14686d304e61d0c14e81f303ba1f743ae8be28e8706ac36983d9051a09cc4cc8729073a4a4c3ee826f0eba1d0c34987cf07b208545f192a700761ad4326826897d3429c76c811d21a926663ee87590da60a344cc83d9042a4a9c9468be303e6033ca118d3e97c709cc5f183d904e6085445282f3254e570c07d4be387b206ac6d4839c978f36243a747dd8da61f741464ab7a47e48dc96947dd876e1f723a1cd3f0e864b1c0fa86c9156d2eee2d985b718d92ec63aa952c8da71b4c5aa4a7587422d1a369cbe10da60a3413783cb14ea375c91f87f517622eec5f482d727692eee1d58dd72472223c91f87f5262649646144bb1877e2e4a53aca7515f52e4e1e795568da729d41378b9317622f8c562927d079a1b4a5c9cb93079609bc5668dd72472223c6004b9387962e4c57e8dd72472223c9e94b9387962e4ca4f8dd69727) (ReplayFast.packedGroup 6 0x19cc0318061002e0e3c396872b072a07746cc862d0c22193c1a9537183ae50fa98cc40524b300fc03280989ab70abc58d4cb187f21cb42bf839b0aea0e3c2b6839503ba496427f86cb196201bc1a94cb19ab6110c0ee925909fe10fc339872d07f215d42b6857f07361b2c658838f072a10741a94673880a19ca92ccd5b087e110c647c6330c6217d430c8331292601240388065193e32c465b8cbf191e18fc98c8cbb0cee0acc2f99633198517ce0eb86c10be637fe3e982129ab736641eec1dd0c5a0f723dfd5df2819101620287bf04a209540ee84ff0c66356a6bac04d032253726adcd992c5a3682202c4051b1934b6016946089ff1cb439583f92a51101620284ff0f7e0944b0c8cc6880b10343df825509fe34b44e88404901b0e1c1c785dd07da4dc2202c7bf04aa34b439684050c6e190c73682150d7d10163df825504a234b470e8051044e10143198e6f0e261c7c0168e731cbe4fe4279851729fa20346ba44058f7e09541288d2d1c3a014420682270e5615d42bd802d080a39bc3898e7327f213cca7e88150f1202244388517032235d2202c02d0f7e09541288e1d044e1cb4395872924b21bcc0f88325099a35440cb80890f064b14af584051cd211643524d2d8f7e09446ff96350f7e094469696191d1134b602887bf044e1cac39486332c6e0c9469694dd0f064b1437984cd281134b60cb81911a5a0d1c38b8d5aac6f1cac3949258ac6b1efc128962ca7f31cac9fc562d8e3a37fa6f6d62d1bba58bc6f496330e1e37b2b19c72b2c6558b61fc872d0afe0e6c2ba856d03ba1c546f686cb0c661c6c6f447bf8f7e360ab15c42919f51efe27f962b0f7e58b466356338cb6144c386562d8e520dbc3ab54098c32110c9e347bfa8121af4429962d044e186422187beac63394c71594f91a3d5026b16804f044e5022b17c72b0e5258ba738ce71023558be18f9258a6331cb41cc838f0cae53e498c562dac56097c6cc54018e561c342799400ac5758ac27f826aac570e3c1ca96290c9e0d2ab14c62d0cd155be5c485bb2add589e3829401a8024d3a1eec72d0e560fe41ee56258e561ca437956238ca209aa6ffd6191c4d185e39486171bfd586e2318406a9bb110ca6e5619870e0e3c740c72907da1d5a27fc25304ba13fc7404e8d887e10ec7244e81872a0e3c1a44dd19cb61c5c70b4d3d9c4e1c5c74644ff9ba213fc7408d3cac2f10ec2148e2aa5934b2421f8e2ea59310cc6ca4e8188523632706c6330de534f61308d9889ff098427f8d3d1c1a38ca69ec4ff04c2089c69e86bd04a64edc6f04e0d84c2094c27f8e03044e34f435e8de11bea39b4322820d855e083227fc25d04a60e3c1ca834904a613fc6e8961889ff089c69e86bd09fe08441298d829ba30e541c7825304ba108c1a544ff89fe108c1298e0c89ff094c12e84ff1ba2585c02e87171c8138366c6805d1b053746709805d1ba137d6396935089ff094c1138d3d0d7a13fc1068d8289ff089c129825d1a7a37d439682a91c1a37b415784ff1d01383612e94991bff1c5c38a8e189beb1af46e68df50e2e38343908dff06a24edc6fc4d3d84ba098439488032c36380c6fa871d1c1618cc38b8e0d0e4237fc9648619099a102427280371a79586e1308253044e0974429961b1b3158862fa870cac37586c434c72d10d24ff49a88e2290d30fe4396857f0e560e6c2ba856d03ba21a436586110cae4ff4b0fc7171d0121a6318863310d218fc38e8de890d321a4b0ec71d1cf1586ea0796198c7a18fc6ea56178e2e37b24e8ce33085632d2256c45d0c3e274425656158c9608a46879613a4b6120aadcc3b92b71583e0318257012d583614381eaac17004422b560780c600fc1298096ac0b175c286560394221a2450344898c7e1222b00d35f048e08ec83455fd8b760f2c97886b10ea348e43a855f982a63af462f55ab878e1624ad555f78a7e16144f35303878a16bc98155f5876e25caaf7c0e109421ec23a3c7f70ffa1e9c92387f30e8e497aaf6c5bf07a60732af5c02d0c3e102243cc62710f12c5618f8b14abd357a4af58f228f9b343cafd878d0f9957ae22091daabd3109c2158f3aabcb017415353fb80be0252013c02704664fea51fc02b147d57860278233010d4d3e325934e90c3118c019886127d55766321876283df00e40f74e599cb24892aebc59f08ed498e9318c10abab166427355cb97361a2463055c9ab82571650284a3140d570625484a7187d14f654e8aa50a7a2a0a900c59f09cd21e643c840aa35b41c49008303235938560098e148bd30edc2f455bf819a0a8295dd2bb081556f60d992c30b8d56ee2a685cc95d70f4c57554b3a0d641d41198629296641a2adcc7530e8949262cc8551249135561dd81f11aa956de2cb85c52582497aa69c8430f4e491c42789630162534aad5c3a713ce23bc4218849248e1ffc9cf871307c1566e2e1875cab2b194420d55938b9a1d9c5a354978742525aac4c5c32b0b1d7440f55838b5214cc2e4557f875606d20e2c3cd038914163828504aab30f2c477523586de48d2a54c59529511e6602887988ad708d42b54bbb8b5a2eea989c3cb2625160601a8580aa570eacadc54f5872e02143428385054553562ce94f4a97700e4a6a487ba97621ea185c3a9061527fe02989fe905316cc41453d3878e54aa9ccc3a52ab1)))) (q (q (ReplayFast.packedGroup 6 0x42409495e1010e0b1c02588231a25205602d8d8c862f016c3658e35080a2054655911504fe23ec6748033287e38cc6fc86730936116442688070f1a57ec68d812b062d205620288fb19d200cca1f8e331bf219cc396824d022e20549fe8e3909364cfc22c8dd5109a201640295e0902b186420288fb19d200cc339885510b24b143c384091a32021c266804d1ada054c6fd8d448d9719cc202872d0e5607741fc83dd0d9639a447d863119ea13fc3088e030066378431b86571cda0abc4069259196920361198117009e52e4af046cb8d964e8c6c3877f846a360a365c673080a2cea109c05b1c560f74726821300b638ac1ee8e4d07f21cb42bf839b0aea15b40ee86330d9658bc6e842139cae059e387871b1cb658cc724405b91ee1cb4109935704261dfc22e845f00b6325c24d8e6902ce1afa3bfc05b0d6f325c35b46bf8e5a0e641c786b50d761964160416782ce101444386bf008620346e6824d0efe327a406c04302ce101411d823519461dfe02f8127012d1afe670823519b9084e109805b192e126c73b845d0d6f19cc61f421388fa19cc622416780b6325c202821310ae1afc31682130c3e059c01b805b0ce610143bf9625099a1024b1788031016385c99087890d6e32bc01f842127ba35c466f8e5a8d6f014435b477f828e15b42bd84ef1cae135c5a646bf8426059c01b814700b6325c33984050ada15ec40a863309de21c431e86bf101a395a35fd4610efe1afa438ce4d1cde117426b8b3e902b084c02d8c97080a205442b8e4c902b084c02d8c97080a205442bc45d1685205631e816700b619cc39587291029084e02d8c970e5a1ca41098aaf1c9d2056a1b84cd09ae1bcc72b4213842639d40b38147042638ec3398405166a134c26b8e648427016c64b8213093621c4734449b8e5a1ca455742138c7a32940b38213093618f43398cf9101b135ca1b449b8e561ca4706421382ce051c02d8c970ce610142b6857b09de084c24d855116622ce424c8b32893719cc202849b0e0a2cda24dc6330e5a1ca434e8e69235e43c2109c4cd0c7a50da0b3c05b192e19cc20288f7294e23dc20281670426016c64b8673167a126a35fc63d281d126e20294e9102a331c26686730e5a2034a67831d0bea18c43bd8e6904fe3814693885510a6215c96293210fce102420180011a52507c73b849b27ce1afa406c40529d233e440a8d1111f62032688ce1f0e3a39a267cc4051cf223ec67f4cc78c32188c7374815899a1014a748cc71a22205467c88fb0c4639e2688d4d10c5a10141c78395293a4f741a64cf98ce6101440a88fb196e3814028802d278e0474af84cc78ce6101459ec45d1661084e10988f780b6364232ec0332c35084e0b3805b192e1cb4394821308ba1974316869d10e318b433984050e5a1cac0ee8e0511ee1844329864d1bc64a8c73b48158c5a1cb4394869d19f1197622f845d080a53a432e880d080a53a447d8e1f2c3a39a2406cce519fe1c7467a465d880a53a43398729299e0c743188b1f1cf1084e202805b192e19cc598416780b635240b38c970ce610145984167880a117422f8d5311f6333202dc05b0a5639d402d852b0af615b42738815042619cc20287990cba2cd426884d3197e059c6ac465d9a22205214cc71b1019084ea1f821300b614ac339856d0e5215ec73a84e71cde560438f84d10e222fc470e8e73063a2cf2109c21300b614ac206872b0aea15ec38d87151cea32fc743823b10e237a2109c05b0a5639d4a1f8d9900b614ac2bd856d09ce19cc31e86190cba331c14c8d7b1a220cf41098de89a231974406805a998f19cc40792c51a2235640b3880d8e4238920b3c405299e0c740b3863129ba1dea32ec71b00b7016c32e8815101a1c7470c480d902a197402d8cc700b62032663c71d1c4d2056a1f8d988053014401486b7832e022232ed4930c2f32c46d4405b9a9a58bc02d8cb11d11084e11a8e0a80b7185c6d28d4d287e19cc396872b1962331c59e863d0cba1c342798517067e016c02e8213269e1adc40a82a91bfd016e69c8d6519f6016ca25465d9a9a32c432e8df10caa3534339943f1962331c59e82139a9a58bc65882131aba1f2a109c05d1a9a18f465886731aa2084a6aed2c51ab93546a9d8e84967b354467d88030d7a4c846ee86370cba19546f08e6d00ba2cf48e14ddd8e561c34279833f269e3782663d43f0ce61014a67831d0ef617d4318833f1bba331c65a8de1280208cc7014ddda9ba026a663ccc71be208eca004d4d8c2e50fc2068673080a1cac2ba857b1cbe399c31e962f1cca37746a694cf0bea4d9c3864ddd881a1cac2bd857510e2377402e8cfb10061af499091c3269e13cc9b48e63167b1ac41094b1f967a2cd43718b1e82cf00fc18e932302cd524e7328e758c66524a69ec86119e9185eb0c8d3d0c2e1c3c658962c8c2f185cb0c4d3da87e39d437f95df2c5e34f26aece892c563572a67c045299d58b6b178e64ac3350fc72f8cb11ce9185e37f86171a79577e73a870f1d114eee11b93baa9271014395872929d2524a681d0f108c6340aa9dc6b1188954a61578b12a9bb0e641c3953aa92738ec3794e4599623912339c673287f10143384cb18bba1ca43aa4c97880a15fc2b6847311f611c2339cd99196219cc21bcd8d086e325a9fcc48d17a119ce6588d8d0852) (q (ReplayFast.packedGroup 6 0x10ce1fc896b086642f255ed25b29892abe23d896b13970fe4212843b217925c61fc8425218d25be0a9901292d7180c2fd866892cf110ca384947877607c49d6927292570bb41dd954e920f54fc65648f7908617323b6c1d903b61db246dd237262522a64308d8f1b22200486a487185da0dac58148158a9a232a402c6030c1a1c32400c5d90ba649b23dfc3c707c11c6e454826f128d16961d984618f4e491c230884e89ab262c24c898088f720544b888010b2e16944b6847b09aa210c40285cb092a1c6c4b3849912d511ee40083f9217611ec42187a7248e23dc42789630b3e538a23dc81512e2165c2e685c908f625aa2d2c81512e220042cb872f099a21c46ca8d931142210c2e685c9092a169c3df85a524d922863d3924728ea135c92f4871902a14fc4b84815900220544b686db100220544b6872f0bf6183492f8881244e51d437984d321b920561fe8599102a13a442bc6cf028e388240ac3fd2ba920061d9800f003a14ac4008967102a21c445080d3017220443d387af1086220c4e1896312e2215c2ee85d90ba6573c66a926c90af341422e88571f3521c640a887112da13cc39786030bf61834379870d0db61c1487c487190e220542cc88bd11ee2224616940511b63acc49548f787fa1e9c923947524be051c36784ee90e32054434c4f30ab12056295880112ce20542cb896f10d225c42e488430f4e491c427846312c52056438896f10d22052438c5b112d521a62a888bd26fa25b2430c5dd1b4e215a400c8010f7e218446d81ab10ae2052430c5b912d51efe3df859b102b25c4402c5ab12d520062cb8801092a205442b89710b9256dc40288430b3e1e9c4b684d728e9215e2ee85d10bae36a49364815892a15bc40289710bba369a402c59707fa1724adb88430d9e1e9ca3a814709ae13bc4b648018b2e1efc2cd897129a617223dfc3fb2b6a11cc3c4c6850162498238dc3fb07fa167c273938b08e61b3c34280b124d5135692387a724be51d4367814709aa13b44b646cb89ae102a35bc619088620149e343398672506a339c5f50bfe1a822f8cd0f0be21a3232ecb2302a628a230ac06327c9112602581130892021a2f7c04d0056064412180888a4f426c76681111f7913fe22f85ee885f187c32e442d885a435c864842f217513e63328ab089eb13d482884f9218913d627b84f520b1111626984d120350416310810488671c74861442d885a432c21990b8885b111421690bc893716642f04405813a0fb41dc875487bb186c1208d26862f19ec9b6869c85cb2d543328c52849300e420442138b3a56e2082c287047a07aa045c1050bc501c60278233054d016e40a83dd1b32077440a824909fe18cc20288230552084c1ee807100ea016c24a8c970ce61ca422e808b1c162cc4653833f2659022e696880b0f12201c3f3845d005a093408e82e5168a022c25682998a9a56aa124c05b042619cc038881507ba092469692c510aa272c6e6824d1bda21a2124ce031bc200b430f845d023a201420342138d962052038c81500b6125464b80712632126c65b41d18d62316a038c05b08ba016c24a86b680b7016c339840504260c5c3428071049207447198cb50c3e361c5848d3d0a4d0746202862d07ba32ac65e932729ba074471c424980e2084c18b805b0ce6101414c8e330c3e18b412494d12c5e351471e8cfb100619ac31b864d0c9e194c71c8e411baa19dc36081d70ec5092602d8e131c8a38bc124864f0e323902124c05b1c2618b4202872d0e560774308890700b609246fc429980e20a641ee8e031bea39b4339840507320e3c9d18de1058654a214cc3dd1c0608cc9d18de080e301c414c872d102a149c9a88cba8a4f509c6cf42998426016c33982990a4e58bc7228e3d0ada15ec71784e709a2312a293c05b0ce61014709824f16750a660388213053258bc6fa8e7d1d0a32c438d8e62891308ec0278488853301c414c8df5071e0e54711852725c61efc1a445278cb6587a14cc3f900e2084c396872b03ba149c31b86110c660a6470c871d2925149e3318075194e0c5c30a86732906198c03a8ca7062e1854339872d0cce21643c3852726a2398a293c673005a33f440085271a66215c6d0407180e2361a42bc40503ba18cca7488f68a4f101470c8e25100253a46a041d1807e1aa43398405073215d41c79607236a025c6ea8d1b059601841598bbf13c607440708abc80e3205498c8213102a0c5c30a8673080a2184038885719162c5465f8527258a21549fe877f0e1e0cfc66145278ce6101467d8c93299e323c293870f0002330c435833f193d215e339861510c21a14202824d27fa215496295eb099a215c58a8da10ce633ec6988673080a1ca418e8b1e90af19cc2028399070e0a8c6808cff19f6333418e877a80e3084c18b86730c2a218440a8663080a329c9fe885510a6216496286bd0f0e01c46458ce5005a35d44268cd110ae0aa4157882319b9215e18b868503ba11e466e84ff068e10743198d0319e21c4467f40718ce6198c65393fd10a6218c10988150c720c5c33b840507320e3c038885710e21aca42bc2a9055e208c64f4071880a19cc10993fd005a1aa440a88590f0e215c1cc838f155e208c32f8071241e56c49664aaf8d520e641c782c3103923de27f8d3890e31aa435893a305862c4a42bc399071e) (ReplayFast.packedGroup 6 0x6d4058814709de32f42d6860907f624f439c8caa8c130c142c583af036a051c49c852b195a243c65388be8bf71dd424a8217133617342958c8a860b162c30485fb0d3e0c1449288cf0f1a1e9c45ec8432b751e366569575130a02c41fd45c7842e22f42e3878d12d922f610b878d1179171e10b899b0b161dd424a85ad1186171c42187a70f1a24544b4c3af18bd226e1b594c090c30f344b4478fa78a08b4123915c84571e3c115823d048208a489e422b9b2608ac89942c787a6570c07b82c7289a0b141c1833d07d920062468fba8eeb25d44b589ca8c1b15342e4460385160a148c0456787961ac40718682886f1dd439a443380b641c41438dfc842f570c30485fb07f2322c2b387530bb2174c2ee82170d3e10cc4c08d9b24da38d473b8e4f08fa262a10bc217076e322c2b385dd0ba617643a9860d0d0a02149368017001e025430185fb07f219a421b89768c1b37342198b170c1a49b210bc3b71916159c2e985d90ea618242fd8dcd019a1a74306880103560e3410b83ec8c1b0e6469642178ace0fa43a986090bf6322c2ec85d31b9a033434e85dd2b860fe43068d19254e20045ba821712ed183664585670bba005c007801d020e04d41b780988acf21842cd859d0b3217ec30686f31916159c44d8dd5876e37461e783f2913718242fd86a51302226c910486190c226561e7957890c3322c43095c30c0618342f285bd0b7e1c344ca48a7891a238449880df114d20e611f822904823be2297c8390a5d373600b800324da0e1c1cc805b0539364e896822f22d1364605c8d7b878e35c61b39398857b0edc15e4d6d8b164bea661c3b5198535962d68c88994f329ca954c938a82324a6a0cd411e45357630c80390482528a6a9c0dd247911ee07b847a9aa34cd49274d4d87060cf41604d498f4e55d26a2c45f08ba3dba38bc7171a8a486c38991be9a8b1c3c38e91c68e2f47149118717243135062148f3e930326044d143fb87f6575a69ec3c307c534e6a8290cc9a6344144214d2d80b60a7a487c6090bf61a844ec890e857b2d1415e943093a3054ca544437886e2742694d5a11959346e1d78289036d346602d8399070e0a7a674c58b19d1344ea9992412ba1272e4e583f91a2342e421490ca9a0b162c1d293029a07317c0a9844c9a030b6490e478d8ab61e3267fc76707c133e624c85ca927b22f449e893f8a9a33a2461c54d0a7e230a487c93f195a243a67ad211108533c62d585af11c133a62e392c32a5533960a881a299c348fc7414cdd80b651ea668c1b50f4e1fdc3df482d8dc2406a26cd42f105a1362666c545010206a2663c35f20d911162229012968f0f1c5a34cc386d651da47bc3b511ed0cae1de832a997b0ff437785a109dd254636d8950968f0e845788b4699471d7407c499f8e0a4a745c4498da226441c1198eea92c30fec34d80cd257125461d3927692730ff4475c5a109d1227e44f8d169137226c4758ca291ef0bb41b5832a91d714ac2cc85a10b3e15b42b783fb09c60c144678985133e23dc65e85cd1082210c424923f0f4e1ffca95895111d64d0449c48eb87760c14661896116e223ac978898c99870e941e183e106aa551a65ec99f0932263265bc2ed06d60f3c1a448f7860a261430485fb001e007406c86a5124a02fc6568fa90f4e117447b4ca39946135c4b68cab87f2431c4b5842921d5329e96185cc994700840078163203d226e6d48da724d9224e44988a725e2226a64bc4a70b95324e0a995bc8f431e842e24995860a263447589950e0a434c87a84811a41323e13082048bd704842f58c9499171e344ba498193021a244904977860a25da629c3d329d52efe23786a0968b0f449954b43802e391a59fc45908151e363c68427087e0fe44b590bc963f1884b0648a9887e45ca3c6cb1f0f1a25ac454478d92d61e3259ec28709052cce14396148f1b2c7c214878d163e3fe4ae18b3324051e3600780170f1a2cd60958094966712344c54b318c8a526a58fc3f921752c4e8b88429231125c621490d69153109421491ea8f1b0fe43c6896b114311048ea4879807221e23c6c3f90c0617ec3c6948d0cd23cca3c6c5fb0c060fe4213878c900f10fc78e478d887e19a478e471ba17610ac766447b87b2492a219c59b2b690b861fc82e0860b0fe423d830505c31c6c21982e11b161094454471b87f23634214896b1b3110ce21983fb07fa1c6c3c685d30bb2160a3c6c3f912d610b238dc3fb07fa17542ed858288670fe48638971084e22a4870430588f62abc4b58017086610ac213842921963b3c58990af0f1a02c4096884f09e21e9c3d790151086220c2e6925f060a1c6a3c6c47b086610a44b5842b1d9e005c007809508f625ac21984291eda1cbc30485fb213a1e3413f82890d3e438a3c6c47b086610a4557896b08563b3c865812b1f7e42743978f6d163e00cc21386090c0617ec30695fb0f1a201c45088430b9a3842450d2471142497c311840a963f18242fd845908c61a748714b13802e003c04a8099025a04ac12e8257213a3db47df9075211620161429614886711ec557896b07f2005c00790b9217a110c30c8ec9086642a404a8099025a04ac113825d04ae425c7b38fb920de4214673925b294110ce23d83f912d642f421f90bb1b1a2e2c39785fb07f6183421986f309b61c5c862850f1009))) (q (ReplayFast.packedGroup 6 0xc5e3bf8399071e0b0c18b444b9962112c6ca4471809e28fa0cec471130a361c2198df5033a0e641c782c30efe016c64f82691ab632ea0cec1670866361c1cc838f1bea0b0c239806512ea016c6c18cd51afe34340ce896c88e70194a56447188e236a40b38cb1259111c66c3843308e236346c18d8708661dfcb1344718efe36946c186191b1a50049e086551b3d10ce6d48167067e32c4201cda50e2a36521cac36f1045059e0b38d86862f360ca948d9e833b15fc2ba856d0af60ab4aed4167930a3664201805b0e5a1ca423890710072189c120819d1ca618e418b816727fa357442a8459258a4b9c352824903da18bc26695811cad059e02d9071048206747298317071e0e54b0b8e8d088658cc657806502ce38fc676803b0132095ca20851506a5059e02d90710c4e00e4396872b0e521f1440481671cae18bc37986a5099a2cfa18bc05b20e2090401c8399070e09fc14e883f0f824b9c3f3885527fa585c2218caf0076019421980951bb2042415782e2833b016c838872d0e5211cc6578443033a09fc3518d6f298e11641548e571a12200c35e84790aed0676221805b20e200e43968729033a20fc22c87bd062e1a7435e82a90c5e11e472b85778e1e28aa239c61500b60e642bf83870ada1ca423944718806016c1cc857f070e15b439484710aee1854239c4731a95185630a86bf0076049c04a461580be1afa2bbcd9f0c2a18e421d86190e5a1ca41208d5d29f6116442a885325ce120c13f86a50c5e368401c92e703da4b1412481d50e5225dc36b8c470d561d8a238c985080610ec39684710aee18d499f8cba8c6b016c64d82410072186439687290c724ff46ae885508b24b149738249090607b413f86a50c5e1b8465f45778aee185602d8d7e8aef04744c284711a2a4e8c6c644718876016c13484711b5a090459d4471887608d459d4433801e00ec1ca857b03be095c30a80632c1e10840a2954a880715b42bf8471130a016c2bb84030c6a18ec219891720e2395c4cd81672c2d245e219845d087630fa219c05b07320e1c14f84328c77003c2b6857f08e2016c1cc8387053e1cb439586370c2218ec6dc8e4d050e117448b463b83be18ec31f89cb1bb211744b24403930a15dc2b6857f08e2016c1cc8387053e268c201863b0c7e272c515845d17020a1c6e3833f1b5928ae72d833f1bb1272e21d96171d1a58cc72d49a380b60e641c3829f130a10ce6dc8e4d050e11745c744038c3e15b42bf847100b60e641c3829f080610a421d9617088641c42198caf0072090441f80650f7a1f0435e885f1346118c676939b0076347c04c8d0f04ae37624d1c433160a4f5412b96311a1e3762201c61f00b6266c838845d17020a2466c8403044e093411a8c9b1b5a018c677440380b61ca433394a310aa00dc9628d3508060c8426686a69337187c01c8287290115de02d87291c9e36f473480390c4e090421d899b1346503c42a92c525ce09240f684cd0aed268e31d863f21e20cfc6f1499b801e39a402d872d0e5618d473c899b0c6e18fc30881df1bc5266e02d8dbd0c4e00e4a078855258a4b9c124898b8dc207b24c2cda90e52547c3ab498198de1ac45ee497780724b1497382490dc607b24bac12d282925b608684aa92d700f498d43e789420f9a4b0c3c5074a162c0db87a71de2158a4a6c3591a2524f6260855109cd06ce0a981b28f77003c151829f01461eea49cc3b3017e559a49ac39107060c9a255c241050a12aa148c1e70521032e00780c5019524c68278ec70316403a492c92514560d6c514492586c20d9c58e465d82a21972490c00f0c62584222dc00f08b6000a043c02d2bfe021a48ac00b2729243e25184991889239e473846308ba3e5a473d1ed08be3e7a470d4e111c23b3c119908a91c3093411a8ec291ab4c4c91d92f0919f0e84ac948cb86ca0b7c1f248c385ba4872453c58b13ce210491b955c91370bb473d489381722b02400d0cf100242e240ac54d06ce0ff62c583fc8f7f0d5416345fb81ee0f6496845c787420d641f0443587b210d21bbc37714ba0ac497d44d58b8211ea170c43d084a3b22007c975001e0b844cd400f8b8625d4007875d19550ff64f3830590921ffc163c3a50f7d085e2b685750bc9005e06e85fa801f0ff416388e7079a085c4cd85af001e0c14ae185cb108248fc91b81c301ba4dbc00b8934801f003c182821709aa266a163c00f060a085c4cd82c709ab13544b08aaf13450b1e0078217133616b42c585cb108248dc00b82c712690fe63aa8b70803b0dd40db4017a626262a007c3052b860fe400b801d0b8e03fc007936f1a16362c4538d9c8b8f06ac007c2171336003c18285c70e522054449858b2ab24d0449a45c7842e1d546618892801f003c10b899b19e2162c465854d0b8e17223c6c3cf1135003e3c6800f0dfe0f4c449802186d64bca007c3d3060a0edc0108017001e0074aab942a917f15346534893842e266c4658d6512991e3618283b7042e570c1e882730c121e340d583f307da1d5439483388f1b570c1828b4326dd1dd67ef90fb232d18261e892a68bf74fa4a2745c7908248fc91b83052b86005c00e80ff26de224c2e388e11bae24c22e3cd67262623521fec2170b16266a1fdc5ad192d0c1649082171336162c2e38775092a0c142fd88430f4e16841fe83af2aea) (q (ReplayFast.packedGroup 6 0x357448588c09adf40847aa828b205535760a9815112811e464ae879111593006499891f059e2572459c3cf11652636354877505620abc7eb48b3923e3d642fe88b30e52182c34f898d0bfa183c39486f5180239e24c6c5fd0c1e1ca437a81dd1802370c1438e0a916722cc0f081e307720e7448f8d83010922ce2fe860f131a22cc1da83eb0dea35bc60088c9209605444a548b39aba22cc0f081e3073a360e0ee8d7f9afa0a1c6c24d5d9eb217f430786f51afe35746b7c00d003e05824c6c91f07da26340ee81df0456089c30285fd0cd5263645985fd0c1e07741cf83b51342362c47985970dea35bc93e898d1b05362eae38dca9b07360c14582892225360e7bd82871f113576685901a9a5b34b468fc6dd1a3d26360589229110108fe4c6823f226e08b47874d5b90723b72686c0f7058122ce04288b32525335688b916b050a3e32459c8b3121b089c30285fd03be0774335931e91670ed4006801f19aa243447693591ab622ca66ac3b5001a007c686935919aa49844668d5b129d335630585fd03ba33526adc60b0bfa054434f90169a1b0ed41cf88f31212165c68687af11061b741d64d0d9212165c30585fd03ba06dc66ac69f1a95334e0f081e3076e527ca2a839c9803252c36e89a0924f1a6c1df949e847f08fc1148efc9217056445b471b83be005400f81e31be6062221bc4370e35225e2df8015003651140e683d902011f86b00935f211608b483a479185ba247a1bdc5b502e62b02191c323085610f481e43239d5e1094758430187563a5a0dec58b1289025e084860b0bfa00340f181dd0036357468683010d9e025c19483bd076a03447af8f650d3e3dbc6ad811f850e3d8a04bcd0d06460dec0f181df0696357404b8075121a047cad89418823f047c0848c00823f235c0f189271b0609c41e482d1023e06f43c8437b8646025c03a83010d9e34346ae81dd079e0f5c1ea950b1276235c6c18927121a0b743f08dd686470c046868d5d021200340ee801b01a23d7c1818f64812f025c686890a8603357418083cf07ae0f54084837b03be003400d80d11ec23d2c44b8f628603362c6868097044e357408485fd03be00340f0860f03c6077400d834b0692034466a8f5f1ec2334c7b29407060213947a986070f7a1af49db84231ecd0c066ae8109001a006c6c580d119a6078430785fd19aa34340f181df06920e74a038f6503ba3d7c7b583231ea60c040cd88b711661bbc73f88cc86470c8c37b4d8b9aba0424006801b01a23dca6c1c8d701be249a44bc897055a24a2686c109001a006c6ae809706da0dbc0688d0c9aff243436e89229a2b22dc36e88cc9a1b003400f81611ea6342c68681511b1a22ea686cd8d1275342e48681511165025e48f8d5d03c2078c04b8d8319aa334c68588f5079e0e741dc83b51b15342e6ae8d831b19025e04b82db1a1a345204bc109012e35746c18cd319aa35fc30285fd0c1e078c47883d50efe342c1dc88f51b1b0b747b14d0b9afe23c41ea8d5d1b0633541aa8d8d06d6342c47a4d8d9aba360c6c5c8f3121217f430786f50dba3dca6c1c109001a006c068409785b6025a6bfcd5d0212003400d82d101a23d8a6b7c8f30dba24226aec0b7123d356e45983671221352e69a9077050a427a69ac28b051241aa698c8cd129e0d644af4d2d929e1b844c84d1f8db6250204bc1df210207748358227001a005411680971d8934560ef81dd20da420c11490949a1b077c0ee93f521010b2e1ea82ca9a17006c00a800d021203440ef81dd1eca3d7c7b08cd306da4a4c04983bd1d1e08b44848de711d933c65028ced895212745044cd9842a4bca668d60313b932fe1ba8d30997b26cc2508a949977170ca738a8a996357d44214caf84de280a655c011000e034a64fc3d32af1244e48981c09937165405c9398992f16fc1184c8f87860b3c93c4c8b878a0b5c72a8e82988f05cc29a829497030f6407b81c896eb32e43fa43df859e0f7a5b8c53513852db61e3836716b754e491682c6968757b44d18cda967f0e9caa183e296430e9405b92d92ae9248613992d105821a3c490829c963b0e946684b05828e1e9ca3a47a383521e8c1f04aeb878e0e842cb8e9695830f14559cf4d03812abe3d3924724d129761d28367147f52f462f4a2b878e23ba26cc59102b213624e5c02b045a013c5908210846708cc9d549b7806610224d1c0a30082003a4c2c2dd1bca56724bbc15106b237940d8495380aa4eaa124c035258a4b9c4a9824892db012c4db496580d64b7a089d0d31f8a044c76b45858b0a172248bc877110248fc91381c302b751d40ad884e8bdb16f42f642318b3612bc2f2420d8c8208c4106467d8cfa029c22b400f801e493243dc00f15d5208e0078dd28f17003c7044181801e060207dc00f01f51dfe0078df68dcb003c71646d7801e21ea35fc00f2b651a96007954a8d3b003c9ad463b801e1b920b5c00f02d5184600786108047003c0114635a5ba17fc22b46158c2a3ff423f91d88c2b11f42408fec8aef1d5407c4473825646d2225c03f191d10de22084271d9110ce2c485ad086d100e0998094870f2d6c5b680e915650c5e09f803d0f15067660a8b730d122ffa0b3c38f1b52059c1c38e8082cf059c4c28d9882cf059c4c28da900b6361c219819d00ea09a4225831719621cb435a86550805) (ReplayFast.packedGroup 6 0x401415691608557498449b4169934207840ee801b876e0a74058949f0d0a498200ac01b123e07840ee88ad293e0a84918839f077e02c40b480151182257a00ac16901620c6c46982d7078622bc06680151a6202c40ef81dd109e1e943d7888324be0bec18187ed055641a2457c8af0b2e0d6c9cc48d3918224da456c01b123e25741a48685010a07840f188d711a624cc16b88ac91af1ca45fe48d382620e7c1dd816912660f0c4d085971d2e2322460c59729b2213a458c1e103c61ca41df949f0d0a02141a4839c90cb0e843f0401b8c1618140ef81e107aa1ad41614015801a005400f801b27320a642c589788fc3374cae846f383be078416182c10d52354a158c95b0562493a35cc6b121ed04c630585fd03c2077414e8131293d19ae0188bad03d50fa6867845d21d90d261eb83d50c16181435a81df002a006c0838933002f005c3f042a580b24eac43290e4853316549cc40ff8c0a17f40ef81dd01fe0a94113866b05320fa411542a58e52043c07f83e91b16241214cc729021f334c45940ff87723742069c1e10e5203fc06983d903c606ac1ce83bf012d034e1a488b101a6258447240d3869222c408482a501a607840ee80b1017202dc087829911b9043e1d283c50b5e34141f1810f24850d26152895c8533234c1df834881ff042415280ff01a6182c302801500360a6408086b92b0a0424006801b01a21bca14cc8b102120a94069829912ba162c1d29506916303fc302860f0bfa182c70848a38b162c8244bc3d119a51f867d98fc3055e3ed23c8c3ab10211bd66ed82df05b62442337c4cb1d2517ae1b3835b116d034e006801b1162034c3c842cb874a25da152c66f112d03fe37a866f02121ca400681e1002a078c07f8753079e0ee41ce83ef012617aa07fc0150036042407f95d3059622c40f081dd012e0efc152869b0fc10b2e0ef81e105951f8600a801b021203fc4518f4b01721f844aa48a3aba604240ef88a301723d847b882b3126522c60f081dd112e1e441df829c912f07840ee83b9053a22ca3f0c3c7074a0f8c3fa923f246e2d6c46f8dd7125d1bd633781090e5207840f181ab112e1bd43f0839d038e377a3f0c1090b7e006c1bf87cf1b891bd6ae986f50bba077c84990f70fc20abc3e789328fc31bd43dfc5dd214d1bd633781090b3a16fc2f187532ba6078400a81dd00361f3c08081cf053a1e44379c1df1ec6513c5b5466f8212003400d80d101a7249c06943498d360a9214cc4a712fd074e18d899c82d324ec0b484cd063625144a781d31a2a0c6c4a28299129d074e2c581d31c42371c43b8881110648fc3f987ff2b06250c1a488d7078a16bc6d681c30b9e014c09d89168693077c0f183d7030a1efc1a44169863605a44a2894f128214fcad54169803e00340b48d2d0bfa183c37d8ad706b60e944c883c71b790c6e006801f0cde0c6c2a881630dea242c2a88d2d0bfa183c379901a8deb1bd4337831b0aa223a42fe860f0de6007c006816303c607744c7832e8deb19bc18d855111d20d5446683c70fc10c6e18d88b111821bd41ed81dd13260dfc1e38c01125923a62fe800d003e183c0ee81631cb9238e1eb8a928deb22c433785fd001a007c30786f4918322c433785fd001a007c30788c10deb1bd40b092491a5a3772460c8b106363782458c31b0cde078c0ee88cd078e0d9c45888c1276a0c9c2cc84c1028e238c1d281e103ba0f843fb87a71bb206c2471c3c70b7a0e9449183e119521fd43fb89830f4e06c405b88af095e3672460c66f063623341b388b1078e0e940ef81e306fe0f843fa9467069648dc0c286ff171223a2458c8cd0bfa003400f860f0dea05844a7924902a234b481d431b86aa19bc2fe800d003e183c68f866f06aa0e946f3831b119a22c41e295d124f636f43fb88c10d9e2c123f0ca3f13210c6e1e3866f130e0e941aa83e10fea379c37f85bd11c6130465c88e90fc20c6418d924891c70e941f087f5247e28fc2fe81df001a007c30781e303ba058c37988e3065e31241bf93c89bcf56c43374de3830a4aba4c3c66f13420f1c1aa83a507c236f43fb86cf0f4e491ca3a8147249246441d283e10fea48dc4c385b72ab536663678d98931f0c6418d924911924df44c74d1f8dea05849248d1f121626442c88b1c9b3b4d8c65c88e8960b1e9c6ce492d8b2e0e941f18b051b5d228e49688dd01be228a6f0c3bb1325347e68f8ddd921638826ecc0b1053933661b68cd89803077c0f08c012ba60b0a582c6cf0fee2c141964b5ba62624ca4c9c1e303ba215e1948857064d1f861e383a503c607742cb8dbd1c022c7238dc5bf03990a0e3fa87f70fda1e9c14195748cdf183c302870d03be19bc1aa871b069d19be1e3866f16b6264a337c3c70c1e181438683a50bfa077c00681e303ba165c6ec8dbd163a1b3c36e814712860cb4197836d06fe24041a984210cde1f826ecc3c716b5374e3fa8dcda47e48dc6dc4dcba582560a24dc49b0b323d6a69ac7a72a55047e6a58f6f1a6a047c7af4d2b850a34aa6e3c589273d370e9a487f49b7b504c1f04a3f874a28fa6dcc95b2992493a2c2c53f0b09177e2de85510bbd36b62d7854d1b4316242e44d9da8ea36660a3924886f714ec1bd4d958a8e57e26c9c2b3056244ba6c6c1df03c20f646864d838b5a1d3a6aec0b7036115062a085849217)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x404484731eea3294869408d804e43a430c805510d60842000c06501aa41f401490f1214a00fc01390e90c7e1864a7c90f510d64ff4000885329461af422c894d1eea329459a90d28053035483e803f004e43a431f86190cce215442992c50d7a10bc7ba8029218a022412e90a5216a339ca0e8fc520b2049c98d4089804e43a47218b09024e434c852856b1f8900a601390e90c7e18643338855258a10bc7ba885312ce4292013c671004e3b5c01484ff212100c61318670804f00a48488089216a009c21590c5214a00ac83e862d1879009e04490b500524244013803120fa18b412f90a504664c9c87a40278052424424b87d10f0e1f2c96280292122022485a94d104be407467d90f9162a3dd401390a4811300a4848804f005a08dc018907d020a02343e587d1258a1e1c4098d330112437c0cb8191203a416409f93d10f8e431487c934f2386188c2d88407278e113c2c684cf0a5d04160168029212210ac22090c521be4f44a5f810520b1023604690c50486532c82c4243811a43140149091005a52fc082d0a517da3f12046c029212208dc9db403188e200a63298671044e096c12a82591dae41f485290b5005a00a42158441218a437c9e894bf20b23f140c895090f064b9ca628960805300a480e867104aa41f4313825b1dae00b412c90b5214a089c0ef8243218a01440188f7508f21e0c96292e71a120414241846d08b243c413f90d30c3602343c290f488f300b44b685ef08f111b6338825520fa189c852825b1dae090c862805100623dd40168259216a089c082848321e209fc237808d129e43d43238fc4848719c412d8ed7005a096485a90a504aa41f411382430f064b149738761020a120ca6284cd21e209fc2b290f8848719c412d8ed7005a4294113896d08d900a6338825b1dae00b412c90b5214a095483e8227032e090c3e287872a123f1401494bf218900a621580288487090c303461ba1a63b5c08e90a48acb4e9c87e44ff84c2125e06a907c88f341644d18fc488e303548484317a7464242112c2610ce107ae09d879681ab4294015c02b1dae08947e281eb21a604ac06a41eb844a3f140f590c5062e53e487a4317844a3f140158ed70452191418b84ff1eea00ec093942112be43a218bc1eb218a00ac76b806508760c5a06ac2251f8a00e40158ed703d6431411494bf284e43a487a80d5107e1ef497386bd10aa0a949fe9059087e526486f40d584fe0a1c14290f11eea11bc06a422580563b5c01c81eb218a019411290d30ad60c5e97290e8844b00ac76b82251eea01540f590c50452509c09690f527561f2c9738b1f090643c413f846f01ad089602a802b1dae07ac862822913561ef435e93ab0423509c87a402b83d64314015822521d21944238844121be4b8ca5f90591f8a0c5c1088f7488e3089487486270056013c0f590c500623dd418b846da97e3f12112c627009e07ac862863f0886266c238886b21e20aa411290f4862f0ab40f590c504520c5c58f90f108e211b48744471845218fc22184790d7a186a236c1eb0aca431218bc2ad009e368c6d287bd0f8a1af43c393ab041e25b487a8637088210f486f90d3127a106c286960508da12c2108c2ad045226ac4ff87bc83d707ac108842b1dad08460f589790c96017411480390c4e10948698317272642d410887cb25ce528458f8483298a3dd4878827f21f211bc339925c8423083c687949b05523f1482c805f28224c6a0f5c97903d63b5c40290d3062e08a44aa8211272642d20f5c9790c960174015847121a607ac7ba8031022e20343108953055243c424b90f488e300ac4bc864b00ba08a4951811d21ea11c432687830f024b9c35e8b1f041e35e487841eb805608a4313897f0f021ef4401896d03d634247e2827f08b2253a4bfc64b00ba1af49d5820f267a43d24bcd0e90852192c02e822929e6186e30d88530ccd259e35e93cb19ce3f12402c22927523f144028f7500764f2c09387bd100652ea4b0d25d21f1201611484fe862f04b40958f75100a3f12108c211203a181ca4387bd0f8a437c9908809269e1d8427984cd0aad0846325805d062e1f2c108495fa63625569c989548a4b149427a8b3692ab08241a7495388e24d14119494f8252035a4a6c22704a60a6c85290912736254c7e249458e42437a4a0c721216924f6053846925fd24e609d818d02ed24de01f94ae926706b435294f4925f0f1c2d68bc692430f5413982c104421ca41df89210d4a06b4a804921877e1ca41ea827329ea0bd4490492d822a2e62493c58b12470f142d7854d0b920a5442187a712460e944564923831a48922e7c3a50fea1fdc91f87a70b9e063c0da46038c063e12282c5b30a09247e6bf8084922f0e844a641b38b2206ca488c59512711b2e01b86ca920b093c6ba48e98876259a013c04f004d177e2cc85de8467013c11945ed8aa217b2472c3b728b900861e780208cfb166449e41ef8c4e07ba0e2c5bb03890e661c5839888d711ac33e444b8c5a112a199c3d506650ad61bc82b4891f16c424748df87725352439c3b328a500c60188d3a8dcb18a4439431180b60c421ccc3990dc9233e2a488ce91bb53a415048d3aaaa2102460c3c5118522be26284e8915b33fc2e44169877e1a6ca8b4015923e07840f18015076e527c342808502d20d2446b42fb931a) (ReplayFast.packedGroup 6 0x4034685813d1a964e6408681bc827b1ca439f813c83c303fc6c2872903a503fe39481dd002a247c07f81d3877a04f61a4929281ff17ac006801f02c2252c00a81dd021a0a1407f900a821b0e941f087f70f4e4e640d8858b02a22312082c01b012e034c3ac81dd214e41fc00a8285050e49840e988cd0b1635c207fc1511191006e00d809701a625642c588bb03be15342d688ef19121724382893b1082255c1b695b1020a2362069c95d001a007c0ee831b0e5222c41a48c0120d6361485392930e760ef48518161201a242c183924912862b6c45b409781a622cc04b83c7113a0f341e588d91b1a24a2069c01b078e034c1e683cb11b21f3c49440d387822df200dc0ff11ea006c44a80d312120f1c086401b81fe23d400d8d8d11e20f0c1d2810d121222c44768407191e09c490e88f90fea1fdc91b87ed0f4e04f42c58591120623fc257938d2a72240209ec1dd01fe006c458840720d6429c47681e3036e06d46a5814705fa1cfc39c832f11e5043607f88f500360774397859706360c2448188ed080e4874835810d0fee0a2c6a440ff9166006c1e9810f04fe00546c3401b803604f407f88f4827b234409e8283002904f646883a5078a077c1f187f5247e48dc6dc88f111aa23f200dc90911a207840ee84151206162c09e801b11e904f61e2830911da04f4141c2cf11e20f54379413d874e0f142d781dd20d636bc1f193011cb20a0c3a385cf006a04f43cb4309874e077413f801507c60c243fb4415882a24240f081dd0037006c4594415863623d2203c8ed11ea1bd416788951b1a23c21eec1e103ba4f8445943178a9a4c02152c8db0fe9095604f866a849f351469c42498f1e4f14884823b2251090e2d78c8a846f16241f34105a46e48fc2dd8105038108461b2895084071c1400041f5881e3b220bac85110ee48dcaaf4113a032554a086c589167d0416aa28b8881db13042a8852281d707d469f40d58b461d22044c7052a7214ec610405784d600fc133402ba75e337a013c053013e03b2000d0a50056009c874800108863b5c21490c500ca0352015c02721d200042218ed70876434c21490c5284e43d4032843f21be015c85a90a500561f2c42e871d21fa43e433a90f127d625d47ba402b804e43a400084431dae10a4862802b20fa429401f942700ca10fc86f80890a2a4164152909104a60262044c02721d200042218ed708525104862402b8002009c874843b21a610a486284431dae01944ba8f75214a009c874800108863b5c21490c5284e43d430c802a80af009c874800108863b5c21d90d308524314a1390f500ca18644ba90a51eea546483e802ba94200ac14287c121221f9c32f95e306623f12021c04326c100060008ed7004e43a430c8057258a502426680eb218a0224082811321f205d4878842f1eea080c33388590f0e043485a8721120a437c87e90590bba154a086c0eb218a041401390e902ea43c4086907d13364292086c0eb218a041401390e90c32000476b811321f2015c962817521e210bc7ba82030cce21643c39409099a00b418f95af0219080e01390e9044e093c12390b5162a41f20bac11321f2009c87480011dae00b402b92c5109a1164a0484cd011a43f2089c089004e43a40008ed700ae4b14a0484cd19fa437c87e85dd0ab5043619890a512da3f12082c027020a43a2044c08921f9041631f83168113000476b802721d200b402b92c5109a434c22f8f7528c243c404484592812186408690f50c72199c42c878708923f14051810520fa010c4234105a5ce009c874861903da1b8487c87390209022601390e9044e0222086c00101d64314a7c8113026a2812075d0a5004e43a40008ed7005a015c962884d08b250242668619049a1e6486f80eb1a4e434caf990fc81d718f4429932129fa13cc2ab408d8e7219fa044c24711f641f202bd0a510aa203c3c180011dae00b401390e90c3209349fe896d21ea3f14a7c90c50f32014431e8d2721be105486984f30ab2177487e4001804e43a430c800121220224862863d01d602340868175101e215469393fd21a643d444390fd1f8a177402b8869082905d6000909100c604349f2901d006e03ac01390e90c32217496292e7081233ec26690f902ea42d41fa8a2d049241f20bac063004e43a430c8da3261a41f487e803f0c66080c66e827f0cb24f0c87a872f0e721a2c878410d811a00048488089218a03ac852802721d218f4129907d133643c412b90b50e3a43e487e8739020a21541ee867521a5041696292e71a121d842418459099a09fc9d2408d804e43a4000909121be023412b8940811b429486f808d01d60224210852481d7009c87480eb20fa090485240eb80024244031803f199503561208ccb007e41f2046c02721d200ec01e803f1eea407483e84d31a550226000831680530bccabe4001804e43a400082352149000606a907d004e43a430c802921e218c48528001218a4f0487a867b0112434c0468fc501d63dd414d8bbe81d71864673805d0c7e1f4440984150f964b149d9848509160ab4019809f021a26dc426937101d6163429684bb02ea20ca046c02721d2035483e90a50002431404490d3007e11cc095825d096e42d487e85dd1289022601390e90c7e18646938853194a259c7ba400181aa41f4852803f004e43a431f808d1f8a)) (q (ReplayFast.packedGroup 6 0x90e0d5876b04861e2616f8b5084870f1c2cb8c29074e0f8c6d787f70d9e1e9ca3a8147181a0eec9a082ed04850bd639582f48f030f5455b475b85be2bdc5f48b508e8f31bc6dd8af68e6f165c6c846eb85ba381c5cc42a5854a1baa346c68d0deb217c41345c781522f744c086bb0b8d199e9898c6e8b8f283416b90a081532a840548c32846f50a40c440a9846e02a42e38af70c8e1cda2e7cb651595171e66d80dd035628340b38c4f0e6e01f49a0948b17421e4c5a842ab87a20edc13993cd286102a650682370152040c4c086bb05562bda054c1ab0b7e0f4c66d8dc501521aec4c08d9f08da1cda1d6c58f0dc60eb2149c27105a20a4a18bc19320b50aae7e180df01c22f32141c5971a3908de11b85c68487016c197423795420a0c6428a0d048606ac3ad86671b520c5c1ec8781046e0aac42187a72a564d04606431798662f7416b8589076616b41e38316846f0ecc2c48b7b17222bac250823716de541c42082df246e2c2ca8786ff19b10a0e14185c78b8e320a248c5cf0921171e5068a9f04de2d9460545538b562a42141c2830b8e28342a98a912b4a08dc6588a448aa70a0c2e38243141a16241e981ab0aa612843c785ad0a9a0edc37a45538aa61e241db87468f131e3cad28b6516dd154e1da855304e65334188829f0f120a722a9c78f0b56569411b9131108656dc3d386cf0aa651d23c7cb910b5a1d8239bcb6518190a0e2e38a0d0e6e29542e385890506283239bc7810b5a16243338ba1076e1cdc2e5887110850a0e1418a908f07129c63247378b1216b42e588430f4e1bcea958c0c8ccf16b43c142ab8b120aaa2e3ca0d1546171c33385ad0b16181c49f8c0e8ccf128463845c7941a2f7c638841589421052121ca0d0de6090c54f8c3115ea09bc60583c50b8e1fd491f8dbb18d9090e39b82430b12283457b95ef1522090c57b87370b5a2834333878f1b59199e2c486670b951e3e4208849247e1ffc496895a8e6f1bcc619424395f21bcc5068243186a1cdc5d183a504e60f145f483d516a62adc16f94ec8e6f30d41e288a284871cdc3c78a0d0b12090c5dc8dd7247e210411b8c2684870e9caf7824317991e3e39b8a0d15aa2b0c37587fd0fe608dc5744737941a2be461a8bdf0b5e1c8e1d28c8a8de72834379872319062bd45448c83173e09bc9bb8c0a8e471cdc5ed46f592e64c92379ca0d0e461bd4379478585b644e23c1d5a30f0312a462746f58dea2a8c2d78a89148a568c2548a7e8deb0f4437a82730b5e162c55b87678a9a271a37ac5af0dea1d862a695a68e8f25cc45e473392e6210a391ca0d0de61ccc551872314a91cce50686f30e661bcc5ef88d518e11bce2d686f31441191e1b586468de73d64379473b8d521822091c0df079201ec16a81228e6f2bd446a8c6c8e6716246d68841108648fc91b92471bae31245c492b102da1bfc3c68bae8e473704420823715211bd65d186f51b5a1c861b5871da536210237acba316de162467a8dac8de72be4565854d0b1217aa366c5470db63e748c8406d8f1a01b401046bf87ae0c6c05193088d4b16b424c844f25e203a435892548d170eec0f882ed10ad15562aa90e08cff4e44440467b86ce22b233ac3c707464c4c167922e8b0b46cc96085848cd71264358943a8ccf1d9c17e465f8fea210443b83e11b421c7c6e34659878a0b3c96592f085ff0bfc39b4647876a0bb458186188c7f0bb41b68d888c37312430d895a8c7b165c3d288771a36258a31dc7532a59186e36e805316ca49f471088810276055c9138177109e510c3cd46198f6622245c48c490c231bfc0b6878c8c1f0f3c1b5889a8c17167c06594488c0f0daca6646058ad6492a249c0dd0925180e26386cc8bfb0f0c93245ef8e221cca2f5ccf50b91173e3bc888d262515ae2b380ef0045159e07995a88acb16246e592b08ac31c141b087228abf12bc9b14553828e23da297c753103d1496927848112b5148e2ce87530bc5022e2cd808b0bc1140692387a728ea366492f40ed8b7a03b227fc6ef250113660b3858289a7019404a448b828e122a267c7f514e9125e37084d889171bbc924448586ce0b1a23cc3c506ce244a239c3a72ba111c603d835d035111b61da934a88bf117c07180df15d9117e5e880e1158d0a5e14b831088931534537442f888610ac8ee4421a47e48dc158432b85da0caa20ac2830ac2159a203c1eb25861e421fdc55f0aba1c1428043dda15e10a485443c18b3a1d221a4cf990c050c6e2df810503990c261ea836f2b150bf61e383a72b5616241f087190e3e4064a8742ab8b5a172a141c3cb0942094e35892fc83d7161c1fd41e38ebe43520f0ccaf17e9077e07b82c483bb07740a8815914f9077652f815317e1074e1568055041506f60938b068303094c49b400d801a24820b5c00d126504f600689a2826300345a1410f801a1eea065c00d0195003e006800e821b003443d4105801a060207dc00d01f503fe00686be81fb003435240d3801a18ea04bc00d02d500d6006861080470034011401f80b24ef2006c90d0019006e01a81ea802b0f2c929400d8c1618142fe81df0c1e003445983dd076e09fc45880b1293e1a1400a8d87021e225c1e9813126ca03f4a2782aa801b006c04b80d3020a1ca407f8d85001a074c2f5400d81fe429c6c288b1001a007c0ee81e102c2) (q (ReplayFast.packedGroup 6 0x19ac50f48f184ea09dc22b48b78b5a34a2458c2cf149112d62c383058b5a172c1b3830484a729bc5268a6d0b0e0f2c12943df807a04ba168c3a307bd0af607e82a284d70f2c35887a10e9d08a65de82d116fd078e64682dd16cd0256133826b007e0252049c1e3012654b40f180930c0e078c04983d104e60af41db85c32b621d54394943106de1b7c25a95c52132363c19983391eae421c45882291399203604288f129e911b6328851e830f0edc176846d236e1a740c3880d298119fe66792048127024c33f46a582ca407a049c8b7057a078c2e188fb0eaa23fc9fb809318a600ec01f82a10d361a9247fc8b7057a27342e1867119e212dca9048fb857a22dc47d89cc91fb15346b648fb8ce2026c470467f857a19fa352c9bf13d628243528a06916f078c3c4c3b717251dd632489ca8d6f00b435b42bd83c60af4a9688b685f70bec3ba47098e121c2c3c446399c7e18e41578e6091f316aca9248f58d3a0a7220bc64b082d23ce92d8b1e857b078c45b82730b860af4a188f5906de1b7c3aa42bd83c622dca18836f1eb256c447985c30eaa12d439482bd1eae4d84458404384e60edc021473d8e7a1a4c74942bda6de0af427048f3810a0304478c685162d23b61108b448f130cdc3c448eb898223aa46ec54d27410a5e31494d68127018c04942299b1e08a411a9071219618b414b820491b71a6c46e928091b304447fa48b78b8612dc0f188d902060f4c2e088b7013639c246cc8b70136170c25b84e0917700640b048b783c60edc45b83ed07a6040c2e184b7112a22ea0f9c1f327e1234626088cd0a420252467c275015d21ae39c886a919b00f4274452180c2019429048c983e20cb2462d3a3118900a60bf8028918b588c45ec26b2c52099245dc45f1f7522de1b781e28a7b153429e4043a56e010c14f48b383223aa2458c273076e54dc95b48ada7123aa4763819b1d99228e2fa946a913725c485d453d8b8614f244bc5890b0e2a32071c0df01c6287a34ac2f50d291f4691f8c488f1346dc01a41eb913643aa0f1c1eb13fa566c0f585c30f12207c3e881e28f13566c2e181eb0f1236fa41fc5c911b621023e8c4a118551e663cc87d115a51e6607080e3157507ae0f5959b0cff170c6788be287cf0e941b38d0285af1bc490041eb83d61e6416b84ff112d0b5e0f587990b861d7441e883e83d707ac250858b07ce210c16b879907760e942e1875d21aa12d493a881f2a0e0b7c4b98b5885af0e942c581eb07ce21243ff82d710861e9c98a84a10b861d745e4881f114619fc5f248a385fa2f620f5c58b0b861d740f5881f18d614fc4f38843248e214463b41eb874a162c0f588431ad6316a44ec55b21910b5e16b8d3c8cff464429f867e8f331e642c5889d13ee27bc4fd849d0b56172c42187a72a5626b244ec79919e21e642c5889d0b5e0f142e588490ffe525c2c585af0f6203741e289f113e615241d280e9115a277c1b28273114a271244ec799113a56c446789bc913b1e64ad889b8913710a486347d181be2eda3ccc5c3096e22543cc44c7877e15a426387450fa24b1a44bc8950b86078e25b81e2912b12846768c44910f06b4915487ba7464522438c3c5292d21ae15182a1008a1a72434c6490c4e272a42cc63304d1215e16b8a588d031a0442ac0ab08ad214e16b8ac6909b061c0bf8022907f570441f48479c520a7241fc75f1b7d20ce1b282d307c9204e2ad90e0901f0bb41a94699945655644f046958d321a5401a480d8e161c244f2480591d2472a217c42f1a8107ae0f583e718b51fee00c84c91d251f4634b86f88f9f153429f8a8e8f770bcc46b47958716514434e47898942129c60f449189222a523c1d31315291d1e506878f0152207c3c4883d0b861d1c2c58783154231e42d68c928f1f0494054875319023d643c4caa11aca3032196c9352a620cb23c1c0b918c91e060f8927305421ce471447478f063202391ce7b108104965068c33024a2bdc1e28c6f0e8e16e491f87f5074a1c8c3c783e28e470e9457b83c507c61c8c5f48788824b30cc3dd80a9141a31bc1e385b70f021e3c5d083a3016e487433a87f50ff62f741eb92370f2a2a843a7955b12ee049437f8c0d00f633645a8478198de16dc0d58729077e4a0434d86cf074a1e043778c0d06b629d43a187f713021fa41ec8273073a0ba47db815115411e060d58c790f9e1e043c483d904e603ac69f839d03e23ffa3e7caa106ce3794a3647278dc21c9a3ddca0d1866319405c85951af62a823cec379148d155676f855482ef05dc002c79d00091e6e1e388a28f331d7486a472397ba1c8c57b47978d2e1a4c01a479387aa4a1a3c7c78f17411e263c48c328deb1ab435586f48f1f0b74619478197ba0b5c61944cf9ace48fc267476f875606da121c0d704863dda3adc66717b91bd637a93d48e6f4a7ca8a45cf8ede20d22e3ce31288d090e05c80b7171902a60548c848473026c11c40a99542171c12180a9141a1cdc70385ce8e6f116448c83c7090a1fd43fb9237248e258c92f8b910c3a16dc3a7955b0d561ab49ea86c10de9173e16e897c8b8f090c0548a0d078e165c59087371719090e50680a90b8e090c506875b074e165c1e3827307c62cfc3fa87f70d0a1e9ca6180b129221e042e7424384861aa41d38c6f078e16dc575874f0e86303444483552425) (ReplayFast.packedGroup 6 0x17244208843246e1e9c3358cad13a511c60028515048604942c385ad0a6a170c2e48841246e210c3d3939d08e219ac0d585351a3a0f5c38289ef24ce1a62238c5870b5a049429a85c910861e9c42092370c1a19ac4dd41ef890611c40f74333879e0ccc20242438a2a090c2c386f3094e2dc44208843246e1e9c68e89f50c0e1c82379c2430de6161c3b085ad0a6a181c67489f48ec316b429a85c5108248dc390432b828e1bbc1954721a80a27aa379c5ad0a6a161c2e28841246e210c3d3866a84870014121466b9022197e1ba9538848728343c786cb0485145632f866b0de616a429a85870b92210c3d381ab18563474656851517d62dfc5de93410aea11ea38ec34104051bce2c385a90a6a172442187a7108248dc0d58d1d195a1bcc23d8b811eb215d41558b728de73d64340d4051765197e002865f186519ae00285870cd630cc3068ad88cd7197c2c3860d0cd6161c3068f591201197e2a68587000a16b42e488430f4e3d6437945158b0e1452147c271059a0a3a306c3cd188d17be29d85c18e0a5562002c0050e390bf63fa863d243908a61d383c70b5a56ac17e865f0fee48dc92385ef2a1d001640a8681000a024c11489f916f2569460f40058b821a041148721079a1a042e1875d0b5a0014114858b0c1a2104424923f246e1ffc0e181c117121d3c06e816d0dfe1aa4a6f8909292a0d541638c228c1b16bc3064721902a2b42340c6810e3b08a45454681800a1a0411484d50b5a024c5038761171d1a0600282290e3a2b9c340854d0b5a162c64485c90e422fea38ec2290e3a2b9a3c6c1470dde23da38ec54d0b9a210491f923718922e240b6871d0dfe1e3238ec8bf17fd186e93e8877247e186a340c58b079a153412984812bcd0a3e0f3828e845308a4ae4868104521c72340c2290d02161c45b468181262772308c6810c22115a114c2290b83170423d80048453224c1148a2491272414114889310861e9c44a49058452224c42092d3000922566568a48912716bc2c3881b9976172a148c2db05211d2e55c868915fd1ad610a88a5058a09ec35a942c8e3b024c2e180d711251bf61ea934a8cd71264576461184f60b0a224c0f101ea008a114c2290e96184422488430f4e2ad41b3890c8c230014114874b0c2221243ff88430f4e1c741aa8cad058e2dfa224c5ad0b0e19aa114c0050e96170c9ce875d0452369c9a089090b0e1dac4cc86a901ba16b4224866b91fe1722224c8411086206c3d38895120908a62e1875d0b864e746d39341045242dc37e8be9124908a61b98215121616bc2c385c9045219ac224490d8a9a16b42c385c910861e9c1fe8ab492173734420490986e642dc49286fd86ba1bf235ac70b0d691d2e002874b0b5a181c6448ace8f5b41ec38790748e971d2c00247a18b5e32223a5c3d10b0e18444208843247e48dc55b87a718922e241398d1d195a05b437f878d16e518462d785870c19152e2a485c48a2b126413544b18b5a1e843a544a38f5a5672002c0051792162c1e58c5b0d624bf41298cba88c31ac424e92fc800b001428a84b109322f4c52985ad0b0e153423040058a2a12c400284990b0e128cad885ad152e2bbc2a68c89220255643088c04821b03bc08644a38932128c2a585ad0b0e118623085c88a7f153429f8a42913b1ac457645158a2a12c400295b11139240645f8ace913b170c3aa89008a2b242444e80050a2a242625880050b5e161c2e58841247e0f240e0816d25e2210c923923717121bfc63b92b10f1a300a28ac1bb0a292416564952b143d23fe2a4854d143523e647c8d931fb60abc7e848fba132433c15790868d6f423c35b8ed28be728bc0ac8a288a97153453d44b18b0e12c42f9889d07964bf47f386b10a962a5244ec54d0a92293a2f9c4a30a9a2a0a28ac8ff14b107f607e879705460a8413b869d03fa00d2258c0050e52170c48784b1113a168426085150be623ec47fc5cd108248dc91f8ac7194e31245c48611176523ee2e68841246e4c4c47f83cf06d623ea28ac6bb03560f4c2e0858318a6073486490cf015614547f384571a2217dc90a489d921e170c44e490386c23392480ca25117e330c56748ff994e300a47dc5cd108248dc47d45f38be62a5442085ab045120064008bd091f74c4c5768ca71cf60bb460148f9a306453c1568ff28be748dc3c18a58898f130426342298b0e33e202cc0590be5078e114810903c5225624c88f88e8f2254678431b87ae0c6a365c0930e8d06f602f81bc8c47188c36548b5844e52ca41fc3c5122517ce32485f28f63037400a4377874a0dda33dc3c3078a2b1a05ac589016919ae2c38922816b0e9c2a6867a800b001440a80b4800b32ec00244b58b4a2222230c3b308c2210a182c5ab0a9a20fa129c54d25f502d60028c23093230aa002c58b09e6094c33584b5078a00142d785cb1082210c424923f0f4e1ffc18281c0800b0f142d78a51116a161c2e587b11082210c424923f0f4e1ffc0e0922529860b1c09d8053127200bc05a8004896b19ac12995b1157e12d450a466b84a62ef2182c3a5244a0634ae842538b1619ac18282528cd756c4335858715a2235460f466b8cd616b42e58841247e4bc4615466bab6216b42e58841246e4c4c569425384a656c433588fb0b0e235454348fb84a656c433587b101d22a52335ca1d0b0e)))) (q (q (ReplayFast.packedGroup 6 0x14cc25dc5a9114d124e2d1869b0c05124601d9382889f560c52b884087bf1624114432d8b8651a42ac90e086531bdc17ac04107bd0bc67458e7a85df54543718159255508ee11d8fc8843f087c21c843f116d0a3603392ef0825064e809900703263aa210fd15b1e49036e866843b21c5034e00489d6801f034c1df80db0d364a0410f95bf02d20e2c007831f07d9003e06980db043e05a413a838b077e033434d868f0b46358435d95bf25020bbca3c83f5025e003c14695b125b65392007c045001e4ae42b981cc85df034c06d816904ea4a0434d95bf0c660efc066868f1ac21aec08482ef099a0bc41fa812f1392041c003820504be428435b90e485e3034c06d821f02d20e2c1df83ec85df034c06d83bf019a1a6c3478d610d760a362ad8a8121b5087e069958501b504360868c52843b03246da41a5877e07c41b88781065a032410e82ef034908761b89353071648ca0d2c16313b21bbc3c08d1701fa0bc40478797043e552206dc1a51eb2036a0f2c729001a4d0407a816a81b72a943ae81a5107a034c06d94b5186e0f1c48440db9b4e20f4a5882ed077e09fc394822703e20db483f947306521b9c24187bd0d7a036c1c58823043a50b4327826681b7089c1df829f053a1e5c0648637043a036c2489092834b034c0d281e503fb03dc00641e5923e06941e880d304e60aa41df8729001a03d40b585a505ea07f411181e527be1bf20f2caa501a6247c0d283d104e6003407a816b11ae0ba41df85a501fa0a740f282f503fa088c9ef8ae506c2165414641a597c2304455280d3123e12ecad883bf17260f3c1f6835502a22eec35d83cb18ce32045aa8c730b2a1c14a02853b0b1a022422786b11112222c446852d18f61fc428e87790d9e16843a48697125209340d2816d09f6124c0e44929a05a4654a67833f222208bc89a40ad8b061cf4056492191e2160a48fcc37154a0f1c63387ed1821240618f8404916b168448047e1878e2972158c8890f660ac23d6c4b525b912365ea82c686670544807427b819611d2110c3d70ace0724490813281a71f8461b8f590fc230dc1dc893526aa24cc5aa822101a62bec5c0833d12524c7a110cb5518222e94ab485a1123e31ea069cc730b6e1f8461b893507724d54499926316aa2a946088ba50e5235f448f8c7b0442037419980d305761ee498f422182a20f341b083a9038634843d987b50f4e1fa428e81b12aee1c446a5870f116a06a2069d0791afa0ee43948fb106660b14246827b0442088c19f906f01a6000497287ac926b24cc9318b55174a2f84166827118e61aec2db86b1002a444406e892c92671f8448c8c36925b4e1ca1c812e92531ee40efc33d03bd1c9e2a38726924714dc7d0492182f6032a136c26d04ca1bb4aa6491f8dc20564a1792b52aed24661dc8b928de705cc29d86f28fc324643f080f7154a2c645b68c808fc32bec1e38919174a0f6c55287e10c7e1d74a5a883d121328fc63d47e195f62a941d18c1106b20f6c3ae8909042a1f8248ccba517c219d4639481784f64aa2301c3bd1c9505de3738602829b05340bb47118e2255da1bdc36706f51bf656286fd15991fb62ca83008a5b1c14800940489d71ce46c044bb95f62f8446a8c72892f16841d583bf2afe06dc0a380b109d61ce434741db897614b424b41d983b2076c3f640e381c6294c0708a148b2716cc3829565257e46ca2c6c44f0d6216343828816857b16743a985e48307164c6a8417da612073ca22838b030605f415e48b1916229da2b1c3b3155d10861e387a50f4e10842b14913853609a2487cf5727f5243610a88e28f771eec20d432fa5d2556a021c043154904f6176832e8087010c4ca813c92171d4ca88413d827a29dc1e38a4915161654647927919522c8452c82d906b626cc51a8a671d6618fc512490594ce20ce31f8a34827b241409e8a5914ee28d44868832827b24140218a7714b20f0c1df83a5121622fc51285bf121a0f8453a83d706aa299c98481cd0f0204f4464490d8fea48dc3c1490b94b21aec35c8a9481ff087407f4905920a010c4068a8b14ee26cc1df83c704e61ca464d835b0dfa299a482ceb3120a29dc5128a3506ca0b1c96987f4920b3acc5f48a248e2b000493f90dd0e2a439a480c3bf0e92276496a48f7877e1a5c3158748916f47ac2208f2690974b7419893f28f77259425a45a584e60f543dd44b58cae4e8c1624491a936416a021caa5151612d40218aa9120e29220adc0e11529010e545815b155226cca2380b90f4a498491f86850b4a289466d8043092116964d98a891bae29620adca8b155202f40ad8a590d762a5498986b111121694867415b9d662a24512413b8276056a341c35508e512462488a58896b2a2c53b8aa9154a0f1c4838a49096a26cc98a85fd18c61e9452c82df246e28d43b586a910962a5225aca77078e2aa445b8a2507ae3acc9848a59152a037422793130d6212d434148b79552241c5248a77116e296445fc8d5152922de9698be90fea28d41b28472912705b407646f38de634723b0c2430ec220546114761848616b46448f5917fd1c8622f89ea8de7054475e469983c63312335c36d28cd15561b594728a2b01ec99844a78b861552128c2512a6911c61b089ee864f0bb41b681f1064e25ec68b4243902a11c42c380050a2a090c09285350b5a) (ReplayFast.packedGroup 6 0x162c05a88ff0b5e429c17b80df015e3b64028804b21aa04d4692844701ba057c891815d02da407c0df8199247e28f431e8a848097089c26680af092a012c06e80f50efa057c0b6912280973b6408484591f8e012c220808680a319c4250943480570bdc06f80c51fca429c196827d015e02d42e18813005604e40288d2502fe057a09cc02b018a0cb42e180b504fa0bdc06f8fe5102613046d4859f21c2429c6d380af055204ac0968fc71eee027c0288227011e057c09c912302ba107428b850b203e431c2618453005e4dc427790930de2086401a40518ce243ac02882350482424c0c0907e80a32ac451a8927165d00ae062832d0b8609f417b80df1026438401580f500a204dc065817f82fe448a028c2f701be09f4062832d21c2170c05a8813005603d406e8ed9099a429c057810908b21254126822702be448c20e90c700a210ac043424d8b9a210491f867121d609344ad8ab080573b642cf84cd1b4e36a41e48135025e43cc23492ed0a161434287905b218e00b430f8001085600ac20440c58b864432057c27901e2115406280ae82bf032c011815f012222622a4d31f2a1a23822a0d32f263909f62e18f590eba09f2253d3bf1142109c4034119807e0462237c18d11650c560a98c6a83ef07dc9f141b5875e162c0da430590861e9c18240b5862a02d4279832c862b170c18a875c879304d4237812e862b0dac17b80df076a4bd205acf59062a129c2a080b50791150617b84d501bd14fe13983bb2c1102d62d58c33078e02d2253c31505ee037c26a81688793309c40a8a90862b56c409242f189822f3a13ec5c3096e1d1c86a41a581c6269206fc0df04fa024a0b4c5c30eba05a20c3c7a70c31037e00a809301be2bdc2c583c928d2579c0748c6e82d320f4253414d908657da06fc14d0a82037c049800502d216240c3852b11aa1f3c260859f0a9a1e0c2b18888830f16242d785c90c1e21020b4c00505e205a429f84ff0a9505a6178854901d231dc00280cd29ea0f24394881f25021a6c0b481a511b61bb418a858b2b7e08741c58295063e05b4abe818685e3163407482f10a7e14ac00285870a96222426086ef0b161e9c9f78147036a0ebc5ca42f18b1a03a42c585af0b9221041e48b9504e20ebc1e7836b05e116361e485af038648e444785870a9114fe2a6853e8b0f15343c1454b91aa1f3a2a4c3c90b16579a06fc093002a170c0818747096e3eec07480df141115060498015144a15341e5858b113a4bea29fc8d5152d13ae46a8c168977017c04c43c38266547409b43778ec22a820a6c14d01260f0c1bb8927093b152454143778792162c1bb43c3829a024c1e1854d14ed0f0e2c583c92bce03a4615414d802a2bdc00a814d15b20f7c57f414d802a024c002814d09fe2b641e18a2514ba2bca0a6c2cf15b205343fe87f311fe1734570849d15d902d655080b51909128612690ea859f2b641678ab8829b0f0c90e83e506ce284a09dc8d32b05014e029813b036902ce1d79575016606d4017814c81272ecc00a809314b22b1c2d7854d079e0bb41b5858b0e461722049c0150125066e2c3844e81272ef4563892714b1005600a819b01262ecc1958bbd076a0f4c2e1943d14b20f4c91985c30b4e12842a68b6717ae2c6c1b484ba89430f4c91983b513b220f4176836b09d50fbe1db83ee812700545d9853f002a024c195c76114b1024e52c80930656150442186cb076a128427f82ed06d62c0c5f244a190861e9c42092372a720dd462f8bd686570cac04983b5139e28342c58b71075e210c176836b0f4e2c0c4b481b513da1e344f4432b81260ed42a08841108648dc3d384a10b1656b45b182ed06d654e4581837516d20cac0da454196e22f72250c841108648dc3d395ad16c22d8c32f8c5e8127024c2a689eb0942173442187a72b5a2d9a29fc01503362ef2121ca6704862ffa27dc601267512a65b98bff260a305200ac01518064c4c44787f30b16152c5fb447fa28e4fea182c89515150b36ad38a48856f1ac4615427d8b1609f200ac4a90b16066c27d8541060a29dc2d59313111e1fcc40d83d324664c4c44787f3111a494444592bd0d620f2c2d585c30b4e14fc51a8a49059a0adc1388015041211fcad88cb728d22a840b685048a7f0f4c91985c50b1a3b7c29f88dd18a609c416687b08b1b14ac377858d106e15ac62994688b4f4a0434d89012b7d150627d819b060a150453b454b8b5612742a5454187a60ed42e1943c860b162c18244fb952a162c2f783cb04a656c44c044bb875e25a4afc87a702da210c0e685a70a8112a6254841507961ac447e89b289532a542a685ad0b16172425485ad2b4e2822254c841172a48dca0286ca8927187434643f78952568a0cdc3f703362eca1fbc3db0b861d740cd86bb0d72300a13ec5330b81066e0cd827d000a1d841fb84bb14a90fde2a6853314a909f613e84fb102a295213ec3db0b8609f424986b684fb0f6c2e1875d0d6e1ca41de83f70d2209f458c46b78b1620541148a5a8c0748dc17e458da24605740a193ee83370f6c2e1819b0eba20f42c680050ec23b7c2c595590e0a2a822c6c19b07b6170c3ae881f102a15ce2b98a488337162c114819a8aa716a42a9419b874a0f0c5548c770d62066a2b9c6751529066e2c585ad25f61d0c6c1819b2ae112862508bd089f7)) (q (ReplayFast.packedGroup 6 0x14137410599aa0a1c1448f78814316cc1e3859705fa241c91f92371892256c5c4924f0e0e13f441280a1090e06fa07dc59b0abd03e60028c1081bf14dc985401d803a230206ac0d50cfe333c8dd8719242d03563678845199e481c38f91bc818f087c221843d116d02be0578b4f0dba2c8a057c6db0dc22ca2043c737171100ae00280f8804f0014651401d8fea48fc983400b8d6231da002c02b003a002c0028027010e1cbc26a80c71819021e0028027003a002c04384d51702305460683b90e3a4d52043c0af001620545f5402780162b3c05780d50b16002c002860d004e2a244a48b73010e300a013c0af0b5a162c00e813b0212002c00282a9182a077c5b983af1806057c0da8c5f036e053c0a480270ecd035600580af159e002c4938bea815f002c533408787620f342d6854d1b5a094c2c288ef052a579c21988410d5a1aac380816f090e1a1c41a87ef1049007600585ad015e00745b983f717ed007600e80d50d96021c06f40d5803a1624005822917d500760058c15001600742a68a66803b02bc00e85ad0016569c5b9401d815e03541dc85ad0b160014365801d0d3614cc382868f0b9223bc0588cbe803b162c00587612b06298442180b90f4e007422740d580160354057824301f62dcc36595890a6a29a207dc79b17d5035600585ad015e569c1218b732b123052057c00b13e9021e29885351505002e005854d093a002e05780050552002c08485ad0b160eac2e4884110861e9c3b7942f2afe055c0a580272a56491c2e180872562289a057c00b0276168c00282a9021216b42c583ab0b92210442187a70ede50bcabf81570296009c058952b015e170c51280d501ee135423d8a99170204bc2b88559119a0412013d237247e0f344ad8c49249e2e240ec8026810f135404340c78b8613cc043c7550659002e00580c7010d037e00286cb076e1ccc4e140c78b16031c2c5800507aa16b42e48841108648dc3d3952b0ede26d405880b70172292c54686cb093220ec111873a818f16b42f54087800a002c2d6858b0b92210c3d3952b010e0f1c1fe8a2b08a24bec1aa83570dfe1aa4ac68a36810f162c2d685c910861e9ca95924700164ac453c400b8b5a002c2c585c910861e9ca9589b3080e16b41668005010e2a2a005c5ad018e162c2e4884310921e9c3ff952b01be002c25140df8b1616b42e488430f4e55fc3b7952b10921ffc3f983ab135226b41e383fd243a0be4140837c818f56243b080c7080e2a2a063c7611365021e1dc8086812706ac1ea8273076e4adc1ce80cf018e0bcc07d88ed0045021e1398b930dbd0056948840a80170f1c4618a75147100162d6800b14b200142d6800b8126322400a400581be0014043817f0b5a1e0c444888f0f4e1fcc2c58093027600542e585c9092a14acabf814700160434a34417f8796162c4d886b1197a4bf2043c093010e0052002c00501bf105454a400581be0f7c06f80050ae6562455440df94de162c0bf8a6a800b0f2c09d800503362832049c50f01be024c6b28a1481bf143c06f8acf0a4a0f2c28784611b0634d44444525944a143e28780930b5e322452c850f81be22fc46a87a11805066e3b0819b135d13ae91c888f2a71130e4f588d5141112fe16e8ab8810f021c54e44b193660b7452444a3ab4e28ea24cc273076e4adca7a86948693194c1a7427184e2128a195c0610311072696f8ef300d6072217fd44125be0a3e035812e84d71a6ca4740d58aca03520efc0cd0d360efc34740d58a66077c2c583ab01a9088633a8a4883bf2d1c53b40d583be2aa41dc813b1726088451a835f14b2501429688890d9e1f5c94080d514921a14147422181ee08820efc5a9092a171442092370f06077c1dc8aa883bf20ec3548a591702077c9aa41fd911248dc17f413b800a1d84550813b0ec228940fe832b04d507f63b08a2500561d841358a670ec229dc0028761154207f43b08a8b0b1600143b0958310861e9c656849883fb17ec35481fd069112665a38a448693162c3b0943b069212644978a8c869324bc54b432b8b161d841a48b8107a2170c20280050ec22a84a34870509621aa40ef426b8b160cac3b08349000a51a41e580050ec2154c2e28841246e09aca37874c894302c4a3c4461913a2b1a22acc7f02b23052228c3ab108635dc42442b7856e2ef2223c6bb169103962d084e6804f009c24380e701ca20943b884fd0d8612fa177c3ab05dd10262d8892287930d84393400b800e002a1bbc5b32b0d0d2665d80428677032429f430b835a169206fc2f701bd0c16394873c85e30cec38442d787762322167c1ad0ff5002e005860a8277162c09d427d869241c213cc2db20d509367358b8884330d7c0f382db06150796221824710b506fe33c86b308a2219a0c0c4eb176905fe1e5846082d3311446a8bc482bf1e943d3923f246e210c29285ca82bb0b3c563414d91962cea09cc65b27fd03168d2828722c902d650486b113d5021ea1787a70299014691f81c303b2014a015c02b05ee037c13e85c303ca181c3ac8607273a36ca025c223101d00ae015804b0ec2225c02883052b0501460028376809700ac0028f5902d100ae062832d04fa0bdc06f80af005614ac29e859f05e2130416b804b00a2023c0af815d09d1014633894350132018c2a4404b84fa00ac062853d107a) (q (ReplayFast.packedGroup 6 0x5543708359078a0e842dd8a7527a62acc3fb87f90f461c0c0b887e90eee00b418783c90c4e07920a5c533029628342de809713fa06f4260855103bd052e04b89fd122e06f204bc097141a06f41b083cd02a24dd204bc1bd0a661d4c04b851b1415025e1e7836102a20eac29982130ea616741dc82f7099a50bc5238d9529b656bc3d482e902da025c28e834d06de27340a58a04837b0ac41e685bb0a660e940de89cd06ca123441f86ff0e0a05b450680ed141629744d941bd8986277407c82ed037a28441d2836d0c7e345c49589eb0dde051c210937f1415130e07c84eb09862732275c3a5079a16ec299836505b23404246883f24ae1fdc37f816d141a1e9c0768a0b18be26ca261c63f09850ac607c8f5913f906f60de864713f906f61e283b309d60ac41f187f70f4e1fd491f85971156141c50685b52a6606f40e08deb00a5141e1d983e30fee14cc2808deb141513ae1e28b2c8563165c1d980f905621e9c923884f28ea497c39a80b10512051c367868513ba52446aa89eb05a62732158c0f90f660f143fb82c706aa13ac0e0816d11120ac43a689eb0dfe5252275c5b9141112b607e829689532e0407b83d3001e1d542028d4d07e51226007875483f7177486341bd878a141a0d6c53d21e5065e37f85511bc504ee27595328243572c5ce40cfa6464e12065c53b0ac103064988eb9032e401a034c74b15cd00960128385172500960d6838503560f440348109089203d41c9802500060fb402080cb0252010c0608189019e0dac19e84a90cba15bc2be84e90aa212b2067c085192207246a340c19a5e32540c58d5e80d30e141e883ed010a1a141cb81ad070a03741e880c1101a53d414f80cf037a2c5422d86d700d201ac09081fb162a02c499380850d0a15bc1c287490356238409d4121a9ea033c0428685072e0e1414f81ad0afa0aa4a7f820502c212a43ee8613024219742f941219a6e353c6488cc1091103060428685035a0dac090800700d2017ca9781ff02c233ac06089c1134e27140a88cf71add12a667584a9000e116a256c67105ca365a254cceb29ee1d946598c9d046a3282250c48f08130d9c26a4281863e0dca13dc00f0ebd090e28785310a6a186c07c4223a18e10ac76c404781fa011c011421f8702505a0fac35725e20df20e4c43d095906de5b68a5880970f54385804a81f303e41118acf012630541298c9f17d5024e1d98243181a088c56780f904a62facaf6816d0126164c60440938486303438280f904462b3caf6816d0766299c29d809317fe06dc10f89f5120e20445b987a90a3a1e2428a8b26836f024c1218c0d0e0a299c29d872f106220bc923886d095206dc3928789164e19945fb41b7876e088c56783d32559024e07c8223159e336caf680670b2e0ecc1218c0d02f6024c1aa81c910621e9c92389630d0a09ec4fa959d036e12845b941c981f2088c5678bf70e0a57b40b684091805024e07c8223159e2fdc1218c0d0e0a57b40b68a670126147495e821f28c627d2049c0f904462b3caf6817b02ce2fdc66d806707a6165c1218c0d14ce21f43d489630d0a09ec4fa959d00fa2dcc049847f180607240fa425394ce090c129427b895e09ea121c2232b622b3a111c2430445094e5b68c0c8487090c1298c0d185a299a121c0f9050227d405e82430aa63052121c72f079a15345b990a7048618f452b8c0c8a9b37542ac8c1501f20a044fa80bd0a9a037409980b1109e1e9491b825315121a04606455981f20a044fa80bd0aa7242c15e8c03176616f4afe87051819153607c828113ea256c91c888f0f66491c3d3827f017a252442780b11a42258c927925f0c821a1433b861d0d82209c42f824f27a900160028d60801f00140074043800a010a2a5c0050aed078600281e085cb001417244ad800a12b22a4c00524c514fe00286d28a7b001463e4535800a265a299c005141d14c60028c868a5b001454d4525800a3202287c00515f513f60028c1a89ab001461b44a3800a299224ec005180d12660028c12891f0014552447b800a2a9a228c005174d113e0028ba4886700145194415800a2c92203c00516190ff60028b5687ef00145a043df800a2d521d8c00516710e8e0028c7486fb00146394357800a2f8219dc00518cd0cb60028c7a862f001457e42f9800a3152179c00514050b360028bf4852b00145e1428194ce0f346018dbb0f661e9c140814702a6302414a8243000a30442a888ea852b0f346018dbb0f6a4af43db877901c230340b98705091e2fda140c005182251d4a548c1517fe1d4c40f8b7304df0ebc6ae4253800a30443a98243800a3054608822918124df45334229879a16ec28088890f662e240e086ff1125088e1148223181108a65f583c514ba299a111cbeb078e088c5678229181a54e444792392a66299a114c00504462b3c608855109822fdc6018a67000a30442de8beb06ce153c46a8cb9215a2ecc3fa83732ba22fa41d18b7284472fac11195b11819088e5b68a66843f001460880bd271a3034af6816d180610245fb41df96ea21c20dfc6ef01c906d61b989250cba403a078c0f1109a4da20cdd041085240f2014c1650052155a0bfced9062e43820afc0a3024e348a0abc7f70909053e00480070676041a0a5c3691999052634e9272806b1cac396803482772ac499c8b58821b) (ReplayFast.packedGroup 6 0x22049c692270506044c51241ad848206c436e8043035a0ac20d8c0f71d660f44abc80df067e1bfc57f82b901e100d61e8865526d24a3494b9561006a0fac3bf40f18582205c162405781be0f4410a836f17264f5c1c188a5250e03c4946931700ad06b60a8891081ef12a47ac800f01ee13cc12140f781ee3d6424781ad0b2e143c07c86f30a4906b61aa819d8912027207bc00f01ee0ff41b7821501be1bfc1e88b9327ae0e0c0b688a51a1a0374ab7831681ef3d64007849901be1bfc1e8819d07060edc22881e7035a0e8c2db8cc7067e03dc16082c3062e037435483cd0ea2256a0d6c19d076e089c0078f590932037ca89877b287223841a3833f08f60d74498419d844e003c7ac849901be0f441f6847b067e0d0419b815117020c5c0ce805b035a23843e49311287106b631693dc833b089c24c83ab0dfe4c7c327945f29fe11446a5824d0361037e06f800f035a14c206fcf5907a255e406f819d00021c14642419d817a4e343538165155203e40a8901b03071b8463f40df9eb2060c1b7819d01be2d9407c420381f22ac40f38ab881bf010c257938d1d660d541018a29142e298c382955311161ddc06f8a5e8407010c257938d0b2e0ecc759820302272a8436e811284074e341018a2083ff167400741ad830606747ac836f0e5e1d540ff872f035a152483f41adaada3e940d641ff8e5e2ec20cec72f1eb2059435381ff048a067429f824b05761272125cf590e5e14fc353816502a6412a07bc3d501ee513419e8d0c833b07fc7ac819d04950aee0a8904a84971cbc71b419d83fe1cbc7ac952d04961a8c36e819d21e509160ff8f5900860914125c4af0b36558c2f342458e5e1a9c0b2853f09464acc29641ff830605661f58f590e5e1a9c0b2859706aa0f54154810901f21b74958887d11021fac91381ff05de21cc0ac8dab05d240bc6ac8d57073a12ac14282730d9a29220ffc283153907160ff9387007e04da0c1c18326aa0e0c7d580dd07aa0e041a6816d086a0ee4a1883091eb20904122824b07fa0c5c22885bb079a07143d992390fd2223c1af8b8908f605443888ab2849705b405e8aff16b207141af9239111e554c642938d02ca115480742458482060c9aa83831f5603741ea8381069a05b421a943106121b7493e887710fa48fc3f581c515722ac4abb8151144909067ac80f8847b04147c141838576101c1ea8f5926aa0e041dc834b069a085415f8183047a0ca4120848f048a024c24c424586ba0cca120c3fd082a2d94219423d895e04d4677813283073d641ea935507020d2c15f83b7042a24b41dc839f0d521a8c1208183048a1ee411e42458d524d541c083b9076e0f541208eb3069a05b49c7806883070f541a5821503060ac4587868916b1060e75983d5069608541588b5903062ac2120c3d526aa0e041a58215076e0ee429983f6847b090411e910f0496449a11ec245047a463a299cf5907aa4d541c0834b057e0edc10a83b90d4619c4496853d0a6609068b591b90482445a299c3690085101e1ea953c87ef0ff4203890707ed0aee15d942c8a531914a05450782a203e227ccf9108c6475a275cc1d0bfa2f12261c5d70a1508e61138238859b0b3436e82f889170db449543f9801e0fe2210c7551985091e0b28373206d08ee377813c845f296454a88d5144908b61178ea11faa08b47e5422f84763a741178e9a8477091c11d43c9a0ba13e21d0d0712a464ccc77a4397a1ca3b4c9f690c0872b15a4a44437b86ce2aac58888d5165504f61dd813c8677167447b41b582ca06d2172c8e9067506669be8c3a832719c4172418f8326063c0c5819920a9063e766818f1d7108462c7821086b305d463c433b900a10f42128f1c865f15aca224327872e2482180c59b12365542172c2e521d50ac61588157184607441da9572856307440ab836b184507460ab8c2300860cec158816d2bda2b9c0b98c650b7a0f3c0e88c690b3a1d4c109957b0c5e0c042a888df0df218ec26386c50d9214a41a9839506990c0619d815718460ac40b680432bda2b9c0b98c6503a231a42de852283a3074407c42b181f2055c611833b06021d4c158430181f2010c19d830115ce0f340a883ab18921ecc3d38c5f18c2146c632836126e90c0607c833b02ae308c64f82b198d207465b2804282af055c634833b03a216f40218367078e121451f87f518c248dc2a8832715ce0ac4aad855d06022c7424580f88563065c19d415783a2010c19d937d18c214040ab41d198ca2db4021413b82760f1c021833b16da319452e855118c104ee19d813b15ce3acc5e481d10d7630fc021854f21b504ee158813b064f010c5b684851b86319209dc33b078e010c2de813b18c90ac663087e1008506de4cf861a82eb05d40db8c2d153906de1d281750b6a076c07c83270e0a06f41588365106606da193c15306f50ac61d2817503cb394438295fd152905d60ba81e516da28920f2cb6d09e6010c2ab80fa82eb003c19681750a61077e1dd83268297003c298409783be14cc04b89bf0296284464f89fd16da26ca0efc097137e56c450641bd878e0cba0a5c1bd029627f40ef8a0b26fa26ca0efc5330a3626cc5b68a0c837b052c397875682973d6407c86dd13660d8404b89bf2b62283429d886e812f26cc0de809716ca284204bc1bd012e27f40a58a0b0a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea428e882f246e022c295814b0a3602a42828cc30e0a16cc5fc89f10002140c28a8347097a497c4b1883b280a424c36c86770c863ce20a5d5b10aad022e01385bf011602f425940cb804e1ea428e814b2956053410986cf0eee1e9491b8c9f0196055caa98a7e82af052c01387a90a3a52ac0a6877704261b3c64f80cb0f4a48fc4308c4e8197286c0658ade829b009c5428c510a76240c0b681732bda2b8a0a5c7af1106009c0a5875324fa315a0a5c2f7032602ee28d802681431d4c013409f8b7a052a028c15700a202ec1e3809f0142275450085b70c061d3204fc09f0143055c02883c70b2e2c845c2409f813e1bfc0ab805101760f1c01383db13aa28044de85b70cb2278c2cb82fd014248fc91b812512b631243a785bd01ba121c0b686a9252a20949d18820813f02ec04f8a01017601444ea8675029a278a04fc15700a2027c5c182a516be05361ec80270b7e02ec1ed81cd0e0a0614092409f8dd6055a028c05118ae05a40a68253013e2cec0c0c36d0d15027e1d3805101760f1c013928306ca232c1089257013e1fda0b4cc3902af014462b414d8176025a028c3a500a202ec5028ae10b76322c5e28c450176281400e9307170a48fc5f487f5029901460d5816900a202ec1e38b85251e49e40ab40518e5202ec1ed8a0502ae13ac9a0805082d30f1c0b48c450302312c52e8a82830316dc01383db017613fc5fb835b168e06040de416982d202ec1e3802707b628145c28c450b6e230c3fa92372a721d340c0c197024905a605d83c7140a2e146258591164104ee2a892ce8177009c0c084af008606fc5708027030212bc09d80bb18ae241c0b48b8517d24b4c59d87f506c611ca05dc1bf15c2009c0c084af02760f1c05d8a5d189506fead88027030212bc0df40bb8176009a0c0c0270302315c5418b6d189e16f42ce83c714ba121462587f50aa2130465c936315c106061d3872f078e009c1ed8a830eae0d9c0aa927b189e177c6254171a09641343879048817702ec4ca818108b207740b88c1883bb02ec4ca818108b206fe0218b6d189d06062de84c10aa232e43fa8181037e11642428042837f06fc5f341818aa213042de8cb90fea1e940ee887116ee165424b818083bb146c22c8c4f02e330b4021416f8b760f3491f923718921d34aa9816d0dfe03b409240bb8b763c5444487b30fee05bc0ee81e105e629d474184fd052a02ec2d093470772078417b82f304fe0ec4ab48784817716ec1798e83052a02ec0f082f702e20b3443e887f1b721fac3ec821504320ec20eec16f001e241c17c416f9e2a1ecc44484590b2a02fc65687af11064c140ee8c4902da16ec1e695530e9a1bfc0768c5102de30646bd804282df05bc9788c4283bb32b43d587d9017e3c543d98c4902da22242dd83cd2aa61d3492786ff0d5203b40548125141a18646648e8317e61a145e0829106122cda0b8c2f903c21a24398416f806a1d4c28d8bc0813f313c625850118ad01461d288110f4e1fdc53a8252805f0e9c1e383e10fea48dc92785bb247e35cc41f87f7248e1e9c93d94750b2e258c92f8b2d109e1874368802f091a01440b8816f013e1c0c33b85ce83a34b7c00880130cdd07160c78042818324c423780c083630654021419b833610ec212903e819f033c4548b128327077435241558b661c141b381bc82971544045410d83ba51d45fc40f79d66009a078c10d012d033e2068427162502e61da8554812750bc93883ac805703c407c4027812603e4013850f0056135405c8097099e0df205cc14b004e143c01584d5078a024c59680f88057024c07c802b0296009c28780f7038a49f2015c097004e143c0d88357004e143c04980f900564a6c9a3854b0f4a0f7c1dc942f0f220d7c19681d10b4202e422782730dbd02e613f82db03ce55a4885402787ae00ac2028027012602e426a814b01f22bac24740b98126052c07c80352b620fe41ab80051776113c1e581fd0e9d024e247810d012e003c0c9407b86c203e2013c027012d00ae015848f00f607d426a407b891e00ac26a807b012e052c1d3800f0a1e0d546898193048501ee013802b86d60dbc07c848f07be024c04b802b0a9601ec0aa832d02a2033c16a82db06ae113c05c82730e7222d2067cec5019e4032049c00f0125064e049875f081242dc1b6819283eb56c45b68524812714c40fa8421012507d65b28530838b21dc91f81f482ab025c08680f902aa025c08680f9091e151c51190ff0f3d06c646a837c81731d4c00783b925020ac40d88685012e043407c85950f2202e43d5881908ca0df20d8c00f012e043407c87490b4205440b2882d0659021e0438042835b3efc21d8fba8307433c86084311da5044e75c90530862414206fc16509c63a5202bc5f92c4100d602b8034810f0594456403587a203dc01a9431017a0904abc8eb301be3d640e2808702b2044c36e8ba916b2079c663415989f64ee2089c11315622d444cf8b5882270d7c88c820303ce2ea44cf8ba0810f02f437f938d0d4e03c4043835f2165021e5588b4d010e2d62078c6dd030500d606f83d1067e00d41db92a7168a4da4946802505e100d607b824107a255e401a8ba924fa22049138283149100d607b8241075206c40d6859b01be0cdc19f80f7017a090475983d101e2009401a82c307060fcc2cb927d02b2) (ReplayFast.packedGroup 6 0x1cc1c5827511e20c9c05284db261e4d0c09781cd020e01ac111407383fe0efc01f800f0bba4b1c34280850d2612bc2e8872902be0b3c0be812908d603f42619605067201ca0bec1ff077e00fc00785dd258e1a1404286930ba212bc394829d025e0c7c26388550b05057e028815f053a0bfc97b842e82bf1a14042846b049904f600780bd007d044e00992df2bd1036e216805081a70904089403f84d6003c06981ff0562067c01f813d034e036c07b85bf0d76179439c824f07d2057c15b817502fa260206dc00f01a609ac0cf813d034e00fc15881ff077e1ca42ab85bd2ac21ce412780db011e03f41678277110a536a06dc2b1049e057c0648051008619c404c81e101b606b403280631c2a0f740cb819b171606fc140831526824c7c1e441a783fe003c3a99562827b034c135819f001e01d40ff93630bc2179c2de8753027a060c021403f833e09ac00781ff042600fc2f085bd034e010c0fa82450889069e00781ff007e17842de9363033e034c135821300ea04f6679804303ea151c82a83e703d500fe0ff83bf0e921a140428745033e09ac069800f0ba600fc01e816329de07f201fc1a7001e0efc0ff87450ba6067c069826b0e921a4c10987290d0a021411d80510086077409e82b9007e508c0fc41dd83c2141c1b981dd048d08ee0288091011e010c2ab82cf01fa008c09989470156141c286819a834f07fc1df87490d2e1d1413580d3021209fc9f680310ce24c5c11382d704b608ec021419f84d6034c00781ff077e067c0d387490e8a126c1528671044a064c048808f01fa23d20d3c0d304d6067c9f681ff11ee010c084827f0dde069c27280310ce219a4113825b0c9a08ee283807b204a40e481495e52065069e135819f01a61bbc225800f271a46bc9f68043056201d40ff83bf26c6179c1ca84e90e72051c679829f034e09cc27a86bb13020fa20cfc00f271a034c0ff83bf00860ac41468753033e1d24149805128820a9414181ff077e1d24069813d057200fc11d413d853604f215cc133128e12ea152c00f0ba61a14042872909ba138c182846b052b02ac099429383fe003c069804305620a343a9819f072a139a0cfc00f271a165403a81ff0d9e1bbc07c850700f60eac14993632afe1ea428e87eb033e0c340f583790fd90a4e27280512882066a146c00f271a034c0ff83bf0e8a179c41e84e500a25104141c5070335094ea7a8671044a0244047829d0d3a23c4167824d89b6155a125c16529de0c9c939424386c600341bd41c7a9ea07fc1df87290032131405641a7856203e403d8595089a55fa0c1c1f50a8e25ba089c2b713021184a9987b50a3a14ec1b381a681e701ec02140d381a607fc06388f725f2034c077c43700a1034e09a80d301ea04dc18580fc81a709ac00781ff0e52034c2a88965021a23dc33485ff01e6019c14685bf01de071c09b845724de03f2079c1ff021a23dc00780d30cd217fc135872901e605ac08985bf01de073409b8457071203f42719540822701440218551022503ce00780d300a209ac021855101e6044e35d81830226090623081731301034e135824101a6090c1258413020e01ac021816300a20c8c08982e103163b2a125c0c3026d09160a981f48487006400981068483003c077813701920c6a10cc00f0ea60272102c0c925d6034a0fec0190609031e063805083eb30bc5b68c7883d72b640b98c3283c30da40f041e786b230ba0f0c367165d06fe02180510ce206fa0eec43b206906fe0df819701b506fe283843b2021065e865845d0561064e26284ee81e307fc2ce80f0827f15e426488cf0045035601f8065027e03540f88098827f177420140d5883e17d401f820504ba1804a20806527da3e9c0c9813f0bea180437d80d48327166426080ed0dee13a209fc3bf007e08140c987390df20a8c07688eb027e1a720c9c25d01a9061e0f5805082d3103c028415987aa540a0abc70514190536217805081030204028410d85ca0142074c4a700a1032e1ff8050813f4384045c54f00a3014460e8f5901f2022c04f947502a22a0a04fc027013e327c62b409f804e265404f40b9875e02dcace82930aba33843ea409f9506022c04f828318ad027e04f8ae10116009c0868bf9019627c401a8bab17de03a405c40cb813e022c5fc810d15c2009c5f780e101733484382822917e5027e57080b9013e191c542409f95c202e404f808b079e0dac3239299189a25a45c340b9804e242c05c409f95c2330c1b583cf0c8e009c3a980cb013e3102065c0270ea6022c6569299170d027e0138753150a30b404f8c508117009c04580cb193e2b82065c0cb0f4a48fc0a68035030e27c46b38bee829b022c05cc0270ea6111a045c08b017205345708a8301961e9491f87a7004e2184114861917e505360458a8301961e9c05c937d15ba18645f840b98116032c3d38bf90c322b8a045c08b004e2a0c05c938d18ae4df462540b9804e1e9491b8c4f280a02e47598bc481731e944178027189e57b40b683770172166462540b9804e1e945418c4f0e0a57b40b6853b105e16cc28184b900020d1c1a08057246e50140b3808b0b7e0f4c66d81ab26c6160c0a5814d1b6e114ca18869f08ea04c46f787dd017205620a6c3d319b602ac3088bc48117009c05e958f004e02f43d280cb150657b40b687af1106)) (q (ReplayFast.packedGroup 6 0x431a0e3c1c7217a050486b41cd8cee01620e4c16102d242ea0e3c19b029242ea0e2cfbd02823ee20dfd441217506c60609204835b046455841a78b661c140de4051888201420cfc44300a1066e21f805080ff01fc028407980f201420cbc4a500a1065624f8050831f150c0284183887a01420bec43b00a105ae200805080ef01dc02841638a7201420b0c53700a1053e2158050829310a40284141884e014209fc42500a104f62088050823319940284113895e0c0207ec14f1ead03c601681c881cb049c24840d580aa14a2069c0f12a3502ce2c880b280a70ecc02940cf8d360c12064d4412b2a031a061c9150ded030621c8050815b1514028407d850e188415682e30fca1f8c42e86bd0be1018603e8050808f12c453b404585361a8201fc36708e100361df8729001e07fc01f84af027a0114096812b001a5104032841f0b7a17fc16780470bc60354150821f053a1ce413a83270d3a008c28c803d02320dcc0d84047801e00fc022800d083e17d4300944100ca04b4a7a84af03fe0efc39485dd0a1a15443a288f10df207e49398098801b1ca41df81ff001e00fc022800d0bba1d149638693095e174409682530bba061a011c091011e008a006c03f008a04ac0079337008a003c01f84af00a2010c006808f0ce202b2006c03f008a0034030804719e600f409680990182448c0a440c1801e00fc2578045001a0184021804719e601449c284c501ca030401880ac818302b48d7825b069d02b62a7889a80c30efc0ff800f007e01842ea8745001a011402384af025a01d409e80510086059419292eb0d76034c86d842721810186022800d007a003c0ff85e302c600fc022812d29ea003c25781ff077e1ca400c81410159011e022800d007a00fc096800f095e07fc39485bd008e38541258098808f003c01f804503fe16f42f183bf095e04b4290867d038e21aa006c00f007e12bc09e80510086011c2a7800d0d760adc86d4047801e00fc2578043008a0efc095812d00a2011c2a780fc808f030c007803f008a07fc06085bd008e0efc257812b025a0144394800d00c200c406780c90122023c12e813f064e0a72006c03f008a04ac00640c3801e00fc2578043008a0efc095812d00a2151406180fd80a24c241c5829d044a226a061c00f007e0114257804300a21514030803111350186007803f095e010c02281ff018216f409694f502561ca40ca806101fa024409f80c30a3e0d0c1a288d681fb003c01f84af00860114095813d00a2090c33883dc81932d341698bd68183003c01f84af0182010a061c32702861a72060c047027a060a023c00f007e0114257812b025a07fc02384ed115e23ac39c82a1008601cc1fa819480e7018499b8188808f51942f14045808a011c03993a31de651f41a7407380e603ba052c4490589021e456804280e70114023800f007e12bc0ff83bf0e5217742e892c70e8a1a14349808501fa160c26d930f2686132c0a080c100850116023800f007e12bc0ff83bf0e5216f402285dd0aa24b1c3a280430d0a1a4c04282cf01fa130c06087c702c603240d3829d07161c6a022c00f0b7a011c01f84af03fe0efc394804509820394193819f0dde01cc462817d25a901ce028851f254a129a022c1ff001e00fc25785bd00a21ca4022801900260b3c44385f70bfe18d433484a6808b003c2de81ff0bc6011c007803f095e0efc0218087115a058c0648045043a1ce44234047801e00fc25781ff077e1ca402387490e8a1a1434986970baa021407e858300e6177425780a502261754028804302c2058c06180c9034e0a741c5819b03990586028819b031d044ea018196814b05040a181c480e7003c01f83bf03fe011c3a285d50e921a140428729095e1a4c07e85830bba131403984ed0186029414e40c3863a3e8a052c0c902c20db49c086710e2901ce0ff83bf008e1d24007803f0e8a19f413980a505fe17740774047801e00fc0ff83bf00e6011c0cf816b0dde030c2ea85bf0b7a014427481a7022605820d3c045040a0bd2061c047033e05ac3778073001e00fc25781ff0e5213a406186850d2602142c18457001222ea061c04703fe01cc0cf816b001e00fc25783bf0e520c9c27486ef00a222d4151829f04be030c06484a7035a069c96f41ad835a17fc20c82cf004506b696e81a7802605820cfc00f007e12bc0ff83bf0e521a5c31992c7053e1754193416b801e00fc257807302d616f40cb95af0642067c077419780a219a420d84a682d707fc007803f095e011c0398729064e05ac2c185e3001e00fc25783bf0e720a8c14f80c3063e536c22b416b801e00fc25781ff0e520c9c1df8051071a05aca7a80850d0a0a7c6d88b1504be56bc37c82c908361b14a784047808e01cc0774047808e00fc00786c700e604f425793a3034e1be40cb8372834f130426f819f9de607120cbc1ff11ee2162023c03f001e07fc1df81970d8e15f42b8807300a212bc39486ef06260c8418f86ed053e0e2c13a82771046122c33884a703a2106416780468337146421b41978ae201cc00781ff02fb1ce42f1415f97ba2db45de4073801e00fc25781ff077e1ca42ee85d1258e1a143498697010a03f426d930f00e61be4139831f053a04a400640fd88d6115c055812e80e707fc1df803f001e17749638685010a12bc2e880510e52) (q (ReplayFast.packedGroup 6 0x30cc0448ad881ef03e4013862b0cfa56c461780f58cf61fb2078c36d01f2009c12c83550c5603dc078867d185e219457940f1804e096431585f50bf2079c3868599272e0f5407b82c50f2603d41c8835326f6064c0c4407da23e053c7754013804e032c0b5845904c60d54316862b0bee17d40b3807d08c6039408a80bd25ca106ca6580110026001c33e8457065e30bc57983c504de03c483985dd1b925812137d09b0bba383cb0240f1844e03c208ac331026903c60848287163e1f043f3829905cd0396045801c80fb1164131862900fa0144768407d8c52366c0b380270bee17d442592e50836004422b960521b100ee31485f5092a00ec1588197012e1174137403b8c52125403e8097032a11d4316862b0bea184c1138183027e00ec08a80f101ca0a4420f90be8523060c76840f1a0de107c1988e9a81cb02c422c8039050e2cf45ca87c52502202463b840b248a464201dc13f030618a424a807d08ea18b431585f501ca00ec83540e58306107c762403ba2f23c0c131825b00764c6c8b1830301f2542c335407d8c52125423a84590c5a17d408495bf0522212c11380f1027e3b24837909704b60394842807d1f710a4631485f5092a09be425813f217d02261e6808884d712bc1e14251817217740e342438392090c0be8ece848f053c0c191ce8487060c121421b843647440a78f2c84773b640a790c684633d140a791e2845f01440a791d6844300e4838421b8306091a108c6bb056e30ac0b491e48393090c76541b7a3da4734971906482eb3b3c0cd8ecc82b7435409f90c68277012c083410fa1d605f486a40fb996e108c01040b9817205f409f90bc81cf45ec0a78f10817342e40a490ca81673cc40a791d2803b007454a80b914ee009c02180b3192e03dc3ab8a59001a0882059c0b914ee0f1c00e8043074a02cc5508b472abe069c07c888911220d541b282ed0ffe28d410d83e3008e0a040879213155102ce04b80e7152a16dc05c8a77078e00740d588c7004e010c22c818501f61fd43fb9237248e556c3a793130dfe190438086ab14b203b40598a9d155250bc556872901f24d0452440fb817229dc1d28097078e0b1c53a88cb07c60d5407c8a35121a0a02073ca950b6e007405c8a770f4a1e9c91b87f72ab6557c98982c711961bfc5508a5906aa28d40c295908167497c4b18d630925007600e8a49152a289409d84f30b7202e453b88c7004e08bc07d87f50fee48fc91b87a71892256caad816d01ce1bfc07680b3153903ee05c8a77078a340453a8904803b007454a8a25017229dc00680971ace08bc91f8be90fea232c51a401d952a289409d80b914ee2aa41d3822f01f6025c6b3801d247e29243fa8be904d61ba207dcaa9004e03ec52480b914ee0f140138229153a3a9407c863f146a0b64108413b952a2a840b480b914ee058409d81750aae056c85d89651f7904ee54a8aa102d204ec38290c728fa000209dcaa1017229dc51283c500862d1caaf822f0eae03e4448863f09fe1ffc51a8d01149102e601380b9036e177409d8251144904ee09d8aa10172009c38280012bda108c0db85dd152a4da40b4823b2182025c35880f714b106de09d8aa1004e2a540db8a2519b625940e441b782762a840dd947f045e00d40ad40b9804e06dc51282312a4e2a5404b82831ace29243d980b70f4e1f5c4278aad15522a741098cc90dde1a1407c80b9052229649a38a34846306dc512802704621744128ca9502762a8438280012bfa338c52c823b006a025a118c1b7144a009c0218231012e0a0c5248a95016e14ac09d8aa11ace1ecc3da87a7257a55d40b483fa836f04ec55080270086166c2df95ed0bc62a5420e8169218d04ee01385bd008606dc11895b10276025c1418a25028e2924128826e836f06dcad88a24836f009c3a98aa9118e06dc146c64701f104ee09d8a9d004e16442de80430462025cad88a2505062924ace82518f4a48fc0ad895a82771304021813b004d00961e88273076e4dbc304920f004a3d5c347829d06220942141c043103e0a0c6d38da9144a2aa446381b7268203e2141c103034a3f1a0adca2502b6025a140c09710ae29da087c99904e61a6c1df830b021d09de0a78f0684eb0dfc9ed427195e20f8a0acc36f042a0562017c367005d09ae51a82df14ed0476855811d1d8d094e56c82df1561093e0a08f22849b066c79f424ba51642cc38c90dc843f029c10f4243833e432a11bc2370485091e790813f1e59091608e88d884873b3c0a48ec8847706540b490b8822f3b3408b8f6a846f067c0a790bc844730bc16f8b4c843f11a422b421d8182014478241ff83fe19c4131820580a2050478141ff8ce21944835822704c609640288eef0072189ca5f8e9f0cd217dc314862b1e163c3c0ea93511e1907560ea864501aa19dc3e587d30d5e1f0a033c1030202019caf641fd891212da0fcd44112ca04d20e8d0d502fa04fc0e890ea832342c4769819120ad07d62e884da83872dfc5b68ba081f7070c1e681f5165a03ea0e1c1f901f2010c1e685bb019a12bc0fe9599038507f63d9923f24261fd434141f994ee07d60dd8035045d03ee0068a7924fa3a9443b8a71246e03ec2a88a732aa6501450c80f7149903ee021800d14f222e407d81b7143107ae48a952f046d07861d7827083bb0db471441d1ab2a) (ReplayFast.packedGroup 6 0x4b9c4c5840a802b184c0288ee71df63d0c01c84d10816200c35e81d280270124002825904c618b411380131d823b0c59e925b03a5004e02680150c5a004c0c9907e80270014016804d044e2cf43de87c50d7a20240248015000a096411381d321261774009404d809200dc00282590c5a17dc0268051022241cc844828700e24d4486d404d800a098c316862b0c26089c7608ecd1daa134401c818b1679012601b94bf009201447de80370106012403e94bf000a09643168fb11f660a1c038804c810752fc3148fc0809b00dc02494bf000a18b4671818926f23f34801828710d1012601b94bf000a0964131862d0c5218ac2fa8613044e3a7474d8ea31d4e00e459e87bd0f8a1af440492dd0022012420593ab09a20624026407d806e52fc1318e99005a014400a8037297e0014131862d0c52089c7d88fc10a4e2cf43e28809002617747e3403780fa00dc0a7801503f6009a03ec037029e0144002825904c618b431482270112451488e8b3d0f7a1af4119939723b100de00282630c5a18a43158613044e00dc7708f211e3e00e459e87c5101201f478d84d101cd01f6131862d006e3b8400282270c523c7c59e87c5101200e400a80130bba3c8a009c0150c26004a01bc015000a0964131862d0c52184c1138141006e01f477b8edb1df600e459e87c51012004c1318259002a177477f40138ab6133425b8013081500de40187bd006e00543168613044e0044041803903da102c17b84cd02c9020e1318ee3004e1774776407d844e18b4131800500ba050435e8d0727560aa49bc8ee9009b00e400a800504c618a4309822726f23cdc7a08b3d0f8a2024008840b099a156c2ee8f48806f001412c82630c5a18a43158227010600dc026807d1e423bf47a18b1f269a1ef435e8d0727560aa49bc8f4681073abc7568eab1d6a017401c8b1f0f7a1af468393ab05524de475b404d8106135c00a800504c618b43148ee11e3e0c1c143804d10f1020e26b8037000a0964131862d0c26089c008840b1006202c35e87730b023b6c02e8d0727560aa49bc8ee8809b116400984b28037017420b4015800a0964131803b0c5a18a411390710442006c07a8b1f0f7a1af4075803b04c6034400a801b0c56086c0a7903d09ae0454013401b81a2103400a852b0c5a00ec83886290c5617d411380d7009a47ec0db801b2085013601d825901a24f4406b804d002a18b41109071000a18ac3098227163e0a1c3e28787101206e404181c3081613342ab8513039a135c08541cda04e1dd482241c38026025a026c04f009a417a0dcc5f50c260184088804308b2102c1988fad09ae091206bc0d1002a18b401d826320e20014314862b1e523cb47588287060e135c008887881a318b401d8263044241c400282590c5218ac309822701ae03447948f25163e13440c5c7c51012039e20580118022009a068c0d100a245248f68b1f0f7a1af411991ef29f2074c7f740d181a201440a791c881a33c640a08f24802b039c00a80d0822b18b401d9071044e001413182210c5203d458f87c51012184c008840a81a318b401d9071044e001413182210c5203d458f87bd0d7a010c002825904c600ec11380eb0076001412c822700ee0454119824726f20aa4105401581ce18b401d8263044241c400282590c52089c23a80152762034200ac4590c26133400a811503161f2c119824726f20aa468391cd25762c7a0c5d2c508150056309801501d5034612c80e704c63aec314862d007608848388005044e03440c58f2911e603aa0c5cebb00c2045407a814f050e0a9c9cb91ce822b053c8a140eb9e323bd40788d0705524de2068c62908ea156ca2c80a701ce18b401d8263044241c400282590c26089c0688109291e059417b837103da22c43de87c50d7a1e1c0418f191a0e3bd2068c041000a18a4068816506e20c64075828081cf4f442fa959525ba338c01380ed1c29001601d80052131006e26b818b00350016002862d03fe426a002c19301ce06249bc94bf022a00148cb41938bba07f20c4d4bf04b24e5c16240e784c606242ee80e68313098c25b848901cd05ae13b9170822b1efc9e88259007618a43158613230246148308ce3230e4e5c89788f9039a460a085c18b20cd035e796805123e10046009845904b2098c01d862d0c52089c259907101ae09fc68c880d09061ef435e810b022a00449cb80f0802317dc2fa959525ba16f400884570a1a178208ac5f70bea08748be8f05029e45bcaca92dd2c161432085c03b04c6096400980d706760a5c22c84b30bea166465592dd02a2116400984b30c56098c2fa829719564b7410d82270c5a00ec838827f09061ef435e82590c5203c49bc80eb077600aa078c0f11e323bd4a428f2a81e3053c12382332285035e31684590966032c314862b0bea045423180f119920f0406b837f07064a347c282c30d3103c623184590966334408580d701e10546782814f22dd042e19892dd1c36042a08ad1811e5203d4aca833125ba19f47f88e1b022209f44ed40f78bb6136207ad1cd029e3ca2078ce91029e3e3a05fcecb029e42e2044c22f1e3e050479a401386de004c065801d06da03e401383550cc617d42fc80f101ee1c340af80890ace0f5c38d817b0b2a0eac0a884ad038602fc0dc87a50f4e48dc3fb866705a21c14108408981ea)))) (q (q (ReplayFast.packedGroup 6 0x47ec3169071044e00e4a6287bd0d7a45348e6805d1a0e00cc9d5801480274a3400f862d0076002c83880050c5617d430982270026107c19894cb044200dc016804f1fe62cc47d7402da276454477a80512292338c016404f81aa3cac8d393bb00a247f467191ee806f1f2c97381ed006e46a489d8f13234e3f8483180510cee0acc02c91a119c646aa01bc30321a1004e316803b20e20014314862b044e00dc3e592e7002500de01d8227006744bc9db916e803f18b401d800b20e20014314862b0bea184c132841f003e04249468033055211fc47c4033844e004c3de86bd006644ec683919a80670424113828700261f0442f87bd10c61af40198d0723a2473c18180d527d64f547f580f91f1e116444f9372806704248a89143229e0c0c66b8fd101f207dc9fd402d8e26454a00fc2270c5618a401d8005001618b4838828700261f043f3928d11f60b8a00ac2a926f247e2007c03b0016003c12d93a30165003e00580050076089c00740138072120c06294c5230a0a1c8fd4011a336053c789400f8c5a41c4315861322aa46b401c81ed0f7a1af42fa939723fe03547fb8331276e474a005c00b012e003c2fa8011083e002c31686290c26089c095812d002600548358489095e1774021811f003e022c7c3846304a900560098005002a086405e8754802b004c008812d052e023c095800f0bea107c12d862d0c5218ac13d84af0bba00dc021811f0562005406983c104ea4e5c0ae83cd038a4fa41c387ed16b9005615885dd00d2010c23180cb024219f42768ba126f6058c0b98f5c80270044095800f0bea107c12d80050c5a027400984a122da00b48cf40138022001409682970256003c2fa841f04b6002c316862b0c26089c2578013002a00cc8358f8b1fbe118c1458254806700b402791091efa3f3c3258463051200cc3e6404f86060a1c0f482b1172a1ef4231813d0d7a3e046878f50805b450488d8b331fd1005615884631f29004e15884631efe3d3c7c98f8916663dea007c5f50022107c00580050c5218ac007801323c2050490685dd2441004e31480050016004412d85f5083e003c00a802d013a17740099397016a482c0a091de805b096c002862d0c5212bc095812d013a013c02140158c5618a431680050016004412d85f5083e003c02f80d30e820cec2ee801500ce1a64257812b025a03cc016405f8c52001400580110bea107c007805f233a05048d885dd2381017e314801104b61d5c02f915f23260aa41579379243d019e8ba81412315017e314862d0022096c2fa841f044e457c8f1912b00fa341a027c5dd023e427c045912523ae3fecb0a9158805b44fc8ce911722d63f8c0829614801f025c007819d0ebe12848e04011804e00442ee805f0105004600880828017002c016804f2126017e9d1823a809f00b4005825b212500b60058109096e17d42ee802d04b6107c8448141210900b62ee802d21120144761402d8bba00469d180ee8017002c03380110c52042425984b70b36013c104862b005a017c00a8100805b042425b85dd0bea0cc407740118016042425b85dd002217d401680711d3201447de4071883e007a016c62b0c52042425b800b006e00b40338209002900b60338109096e002c2ee8011000a18b42fa8613044e4de43cc807101aa1f2c973807920d600b41ad803903d9020e00285f5117901e620f88c480e3020c20f94cb00f1019e08484b700161774008820909660014314862b0026019c01b8070810745dc0a0918c80e318a408480050412004c033807080f306440714071800a18b42fa8265083e117c00f40678b36019c027c0ab014611da005c5f500e20cc49cb8109096e18a431587410022075c2598459000a18b43098227009e466403c82311e2e3d247768f230cee00e4a6287bd0f8a1af4aec88090016341a03cd06b00be45b4181803903da1f1427888090c4640c2027c07500f208c4027814f23d1013e309804f03ae053c8f3919f2242191433b94c50f7a1f1435e87631012083c005c40b0daa002a038c011044e01c203ec039157901c69cb86290c5618b4309906b1fbe464c8cc919700720752026c051049d01260a791da805b458c0a09166803f3f740a08fd880230824002862d0c5218ac008802d041209947e38109096e12cc2cd805f003e16fc2f1897509e224740a5402d8bea00143168265083e042425b85dd005a071201bccdb039e0f043ab402d800a18b4132810908fe04240028629096e18ac0098014803f4d749708476802b4e5c3ab83c106fe4a12009c3d107da4e5c942401184120ab40088005021212dc314862b00261d0494682ad01ba08243168629058a2d9c5f286e50bd203e461c8bbc80270ab406e8005021212dc31585dd0496000402b86b516321c82008c0dd021212dc008928d0589004613f80dd02121c8466d81e2800b0014314801304b24232002c62b0c52004c87782270c2618ac314862d04c600dc00994cb002209640028049002a0134016801f0816200c35e8d0f0c9201f200fc629006e004ca6585f525ba133426b801f1c2a402200fc4d7099a089c309862b0c5218b413180370026532c0088259000a01242fa92dd002a013400f80711c2a408a00fc7bd0d7a007c03ed0f119c64362038c02d0c26262a026cee71d7e3d0c79a803919c643c400f87cb258a) (q (ReplayFast.packedGroup 6 0x1c8a4403980c61da201bc00302fa00da016c00300ba02ca013c00301ae042c0fc40078ca6004a001c003272e000c013802d01d60ac401c8193000e01ca01cc00300724e5c0e34039800e000a013c00301d6022496b4007805a01c2001c0030072001c020800f8326061a003c02d00d1000e07582b1005a17fc01f80d10202064c0418167001e4e8c17f80670a120b3c0018007004e029442a82fb208d003e075808900720ac4016807d001e05242318f66810700b401f80fb05fe03ac0c9808900720ac4039c07d0292431a022c193029900fe01f93a3008300e40e3403f807e0074020812b0089010601c81fc807f00e401f812b03f900fe162801d005a00fc02082ff01ea196c0728bd1017a2ef400e85ff005a03ac085841900061304076816d02ce160c1b384570012070c0a385b7158204bc5634041858a03ac82382b0807f022c01c8661058a2f440758089056200b43858bdd02d213e201cc0eb0026022432980bd005a00fc0958041003a0b141128031007201160458fd28083004c329803f02560b140758089017a00b40188193044a007417d803985422ef45b383670479001e08080d10012001c22b8003004d00b601c8101025a042c0209595019600b2020c0390196040402040398072034406a812d008a00b4037c6510025011606880d5008304b40228051033e482201cc039043e17fc0208193002604b4875804d833e3b62020c21f0bfe04b4020801301d1010610f85ff0bee03ac09680a70c6a106c037959f254a07f201cc039025a00fe009865101de064c11d4039807215f42bd812d0252007401f82370a1a4e8ca1987bb002e02f40af403f825a07f201cc027010a1a14013803901c60e140d7812d025203ac01f800d02c655ac06c804109d2021c02680130ce20db4ad7404d88b6028c07493a3284a1eb413495cd2bba2c6a01fc0bd0ead00e601381931b4d009e01385830c2e038a00ac15d03a100460b386850072064c0698105010607cc008808903da0214971810d0192160c285814300e500460418039083a07cc0418039263601340c9810d272e19b400986710ca609fc2ff88a3044e028439c821b02a203c43e592e7011a005412f81f10236004401f804283e7020c01c819303e602240f692e3017107ce0418039083a00e40c9804d017e026c05c8629254a19b400986530062228c39f942d03e501ce039856b065504be1eb817b0c0903de855817d215d033e868817d21cd0236110862520e1020e046804d010600e40c980bf017218a495280130ca600c41a740c988d60a54acb408d83da020c01c81930171020e01c819301ee00e46718193011a1e3ca2095950e0a020a046c039009a064c04680650832004c0e4408d80721424026810503264b9496e88a30ce6363c0e4936b019d00e601c80a11146004c04680c9083e031a064c4b3011a00e405088a300261a8c425841f025e07ea046c0390142228c00980db017a00e405088a30026082a01cc039002607fc32880b280730324046820f0072013410880c71f4e07d2108c03909650326107803909660322107c039041712cc06d4039811207b401c841f039900e60f6808901d20cc401c4205922a4c6a0bac19302ea1c140b0920682eb064c0ba41ff83da12ca097c3312746244c09740a3814646240288f0883f708140ff8671032607ec7674205832607fc3388175833e05d20ffc671032612cc044841f038d07f60ba819f03f7014486b41f7a3d645f47f78ce7229107d60248043011647cc38791ea83db022400941e9821603d446840c9822203220f3c45f012d075e05b8b7e832b065404b41d5816a06bc94441d38216004c01d846c836313040e14049809205f40d840b3816642ec09f90c8806f00dc8c440f78112212a013c0f7004d073e1358026839b094401341c583ea009a0e1d45b004d06e6297802680e701cc013416f82de009a06fc0df004d06de64f8026833b558401341138226009a0cbc229004d064615e8026831718ec01341898d7e009a0b5c523004d058e1e0802681db03b4013415d8bbe009a0a7c5ed004d04c609880268297085c013413dabda009a090c213004d047e66d8026822b332401340bd817a009a088d38d004d042e2de8026820b174c01341018ba2009a07dc551004d03d62cc802681e716fc01340eb895e009a073c5e7004d038e2f1802681af178401340d58bb6009a069c5d9004d03462eb80268197175401340c58b3a009a05ac59b004d02ce06081412171028e0cd819f1e0d0226339800d114500ce38280328107020c797817d1e79020e0cf818323ed01f687184631ed901e60138575073615fc2bd856d0c2e03dc2f140718cae01a696e806780ca0a3a02fc20502d50176328884a80b314ec82a404f80d64b82026c00b012d01268fa819b23e101161268f3a800b001401d83490cd100ee3388005254900e696e812f0eae0034ab540378182066c8bf40338b660f1c917955a805b01340248f3a803f503407d40158c620112009c671000a19a2007d0e3029242fa005c19705610016002803b0c5a18a4315800b20e2003c009825b2746086c008830301f2034ca8592330ead004e316803b001641c400286290c5617d41138013234a47ec8a68039298a1ef435e8015083e0cc47f8928d009d0056002803b001618a400991a50c56) (ReplayFast.packedGroup 6 0x712011c0fb0361005e03c814a8013000c013810b001202a41dc83cf0f1e0fca004c003012e00a40118009004e0dbc0858095002d00a638e80238012032c04e8026802f0404065817f00390026085801d01e6005c0b98009020a008c01e80008047000c085801d01e64da401181030482079c7e14023804e330ca96809d01e62ae4085802700ae0dbc5588203040209e2004c017003a05cc0798aed02161c140009369003a005c0b6853b2192436c0048481217604e47de40178006042c07980230a8213840018027021603cc2a080170f1200b2011c02300b20072013c003004e00a2016c1eb1bbd00a6001800d0216049438280f300024da456c807f04a612fc3b58852804f042c0928c2d0039008e082905a80330ef439481dd1ad1005e00193230655005691b83c70b6e1d3c0ec86f4801b000c04b400988fa415c27b90da800f00ac80d40038112028c0b3800701a600240478091002e005400181f9109614249e78583001a008c0558040801b000c00380a3002e212c2ff81f9083a059c069801500320b3c013800d0eae033409e8035039d009e00380890006005c0fc884b003217d42848009011e4e8c20e92e50122009c13382070f16051419280f7001202240478017000e4b941a8800300021c4c067402780120db40038003002e07e407d8028802f009c09f8027005a005c0018137006200dc004826100ea00ec00080130ca6014402493970cc6089c83783971ece0a14b09820c804f005c01680130ca64e5c0048227000604dc024805111f642e47b482611a0e00e48384017805a4e5c00986530006009c09382c5002e200401680130012000c013865300a2049c02e8055272e005c01880490c6e00741138109006e0d9c9944041814e04ca004c671003a001c02680a301a6000c0b3806300ce00fc00a81cd008201942849259024e0e4c04c92dd0b064e8c00485f50bfe18d498f84750d0a012c0c880810119012e0e692dd0082001c001806300ce00fc0418107009606d2041c0072b62019a040c191027a03f434f404d8006090a00ac00702160054041403d8e0a2bda002c01d000a02cc051804d20b6026c01e808104ae026c1138187284e01944ba90eb2126429c83f90f70c723dda01ec00501460134052803d09a6061a052c0a520b5001602680a30136098c00240b38166010c05a819d03a102ce051804d20b6056c0878065272613c4052d0b7031a407a051c0a3000601bc08740a38006056a040c25d0135013602690eb00de08ea02ecfbb027e3ee2007c0b9001e071a022c1c700ce02e40c9836f0139006e9db851100350046a5b801d00ba0044040811901163cca008c05d002252dc022810c812b019c04a405d844e19c4113805d002202e204ac007013501ae1d983a518750176001809a809f141c00e4011a74601bc113801124b22382008c06f2746089c05180bd19c61074027805d013608e400880a507ae040c11681a5023202046ad8ee480bb142420e8ce3044e042c9d1822b06e60044ad8838f03aa0104198806b0275013e03780a3017a142420e8227021604f402780031096059c020841903aa00d4083404f817a107409e806f01464e8c05a82270136326405f83a100ba1434027822d1dba20e405981a502320252059c3d1016502fe9d18193049102f61138007013602ba059d3a3096a0b14160928d073102be03781fc814b0f5400840a3844e019c00e94412746022c881409581023b92029c12100a5024e0b280af0cba406a046c0f916b2024c5a640898006009e013806f0485014e015823e805f014c5488989184e31c40178ae880a702340448a1f00a62a5a046ca6f185a2b4a044c367185a069c1d38aee810f000c259408581f607a2034c4c103a601a2041c557000d014e2cb83b30b6a1c141e6899f2542554c6908889111e1e9c3b6923900a6070203fc3c7074a09c2013c027017d01f62cb859518b901ce1d98d0280e3026c0328875281a0252034c0fb03f9019e01f855680c7107405c405d830605f465a403f807e03ec02e80630002055c030807f0e0a28c2031c03f013603ec9ec8ce3046d017601f809b0ce23b3c0be81c903263b62028d087027e4212024c003213204fc84b403f800603ec0fc803e8083000c09a813300ca33ba01fc0030ce202e2013c13f004d00560018014806f04fc854402d800602e2013c1831d91005608280148023203c1b94007805a039400180c7000e009c0088fee804f000c0638007004e004609380e702260042013c17d1ff10046008805c800f014400180db007e07e4003820901ba000c02880db0cae0b140208037055a009c08880c5278601245eb86db17c900fe0018051007e107c06d405d91ce0ac2028c01300820394003820901ba194432682c51fa618545e8404181ca001c10480dd000645f4156804100a2194432691c9058a4fe48f7405180260106003800301ca00fc06d841f0006082406e81f70f964b9c8be91eb046a0ab432b865b058a2c6c8d1825d20e22cf401391ed016a022201fc0dd007d00e63e592e71355001e06e8007007203040018041033605048a593ed2285010606080511de900e6001803f00724e8c06d40398006515c01c40078006001c43d800702fa01049d191568083037400393ed007f000c09a4007807e000c06d813f000e451201fc00301b6))) (q (ReplayFast.packedGroup 6 0x14018800b000a022c00181310182047c4b2805e800b002c00281310006064c03240058016003c0b280f5000a06ac08f83d3002e002402480bb015600fc02e923526d20562002c00f0022030c0024011801e02ec0b2400f8022002c1da809f00ce0dc41f8800f007601b2007c00b003e003a008c00100160ed4001806100220c841f880130ce206b4767401380220c84192809f01f6000c13680032786004c0a6841d0009004604f800b0022005401d80130ca6008200ac0350e2d00460058121013e03ec030800306aa0dc43388f3f00c2022c08c8b5900e62d32003c001018a2bb2001c00700220214001805500160dbc03893d700aa002c12d80448023015400589190002001c5798001000e4df457f4007801606dc09e801105ee02340038055001604f41b7808d00460f4c5c980710702003c01d825b0695001e3538507000d004602a800b07a648cc07c400d80363b62005c00b001a00541b38011003231fc5cd859700fd00661b3859128da1ebc441885100fe2ea200ac00d00160664617401180220d9c00a804f004d00561b3827f00220034035800b0032009463f80bd0b2e0f943fa87f70f4e491c02b8963273e1b4436c801518d50096a36854702a61ebc041888310a22d6200cc00d00161f840c08c7e80230034035800b0f3e14743d387f918be1214617400d8002002c012802915b230bc2c88153005e1e7c3d3800d1a3a317c15880f906ea4a0436786e7105200440488019165d00be0148025001630bc0a985470b22020c597802f11161ea40d98d1d016203e43ef8c2b26262ef2017c0010052002c61781530a8e020c597802515b21644415802f03be024400cc1f103560efc1eb82ed030a19ac00c91b701fd00be00087eb001600a461781530a8e009413f807b01f206a40d183ab148e076c370807705d60c3c0bc94a5014900a6014804f06ce12143fc851d004d00a6012800b0fc20d9c1df8485078e1fd403c923705624a0434d86e700222d340f88d3f17ae4c4c63540258002002c01483a506ce009407c87e115e62e6c03f855d0b2a2db40de82b118f21bfc0c281771a8600441b68b4c804b0d9c0128b9b0f3a2972014c00b185e031c0a981b30f521474013800b185e054c2a380c703661ea428e8083165e1e9441787db246e16441aa807b05da00a40488377280a05b45808bbc8053000456c83d716fe238c58c8185042a03745de80a307960ad40594027811600ba012c051009a0b2a005c00b074a009407d8030804b0554048400b8002022c030800b01222b640128c2b02d2009c0c98037218d009e0488169018a009ca2090b8804f03140308eca804b022c030800b012201840458c2b02d206fc0488c2b02d23c6ca3e8dce8003009c00e8001004a0314045806100350096013801d0002012c0dd80c5011602bc0124027803a0184000804b03763b640578fc6804b3ef40c98fba80373b2c0c98ecc801703d407d809b1d9900060008c77001600745b2828c800300040058121022a028405480891b4e021c23380268003006c0008c6b0052009402c402f80c206a2014ca4126fa2e5a012c7af110631dc1d991b318d5006e00580a1000a05b400d87d10f49006e0008c490f6a147463580ad00b22902005c0010016006c03489750072064c002841d0475006e0008b95185601440268f628017002c0888040801700040488c2b074a3944023803280030004021800b07b60f141d2836700f229741f08c59016e1fd2005c01b037616ec01286bb005e028487b80010142010c00583ef17a2023c014402f856e00f2012c01b031630aa00dc001008601f4615801b07a209cc5448ab70f4a181c68e8c04803731dc15880a717a10006012802f0002006c04a80fb0083007461583c514ba31aa00dc001005e13cc0338c2b074a39440f28be914a50006012802f000230ac1e2801b001e025405a804128fa51040ba401b985600c46358a5d003900060128671007601bc00986530002022c0b0818f012a053c5474001800242ec84482270e0a006a017c0250372007463b8c2d26fa032c04a4025903e31dc40f8025003a0ecc2dd81bb26fa00bc0cb8005184a05b423c4025903e06ec04088e5004a4a5c0088a8907de2d2a040c1bb0172207c0408bd3185a4df45e68197179502060dd80b90b76020491c888f01924df4aa9875b0197065c63540c9903e31da056c06102a602b40d0400d93a20032001c003040902160018084818f075c0064071800601c2062c0030329002e005800c804b000c01240c1822e003205fc11d001902f6111800c8173000c14140478006011a05bc00302dd0186030800c8013002406f40b383c20032057c003121d02a60048190814f171c00640a583de0032051c1e30019026e001800911a102660048794812f000c8a3409580061e3a048c0030249023e091800c811b000c4b54089801205aa041ca2300190206741800c80ff261400640799936003203ac0031bdd01a6001952e80cb046c00640638012514202ec0030012371202ccaad0019015e408800c80ab000c04d4051816e0032026c2dd0019012e070800c8093002407140418012035a01ec003001a040c35d87991f8500de0048036807302bc0774031800600c201bc9651de6072a01ac517000900c60428068805b03a40c9810c80530aa440e40278c2e) (q (ReplayFast.packedGroup 3 0xdbc01f800e800b0014001800b115a02740c9806101f20d8405f8f008003002c0028003000206dc08f800900260044456809d032601940c48075001a001c1328215012d0046009800b000206dc00486a72b620f3c031813d00060dbc19e834100221a9c00280030402544c2fa8015009e05c200ad2cd0059004e004800b000206dc1e7813d02f6047c0d583b70f120fb419e83350026016c1ce82ab012e0262009c6a70016000c008c0530125001e1b48006801b1a9c01590b2800f1a9c049400180022bcc0a9800500060184754400580c2022c0028003000e0032007c08b00c23b32002c00500133d64005400582ca) (ReplayFast.packedGroup 0 0xe800b1eb2001400180010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36642 : (runProg 6 (evenMask 217) (s36642,get4 s36642 0) p36642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h34 h56 h60 h63 h64 h76 h78 h80 h88 h91 h98 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36642 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,Z7164,(R u1 Z3 1)⟩,⟨Z931,(R (R Z4860 u100 100) u103 103),(R Z7816 u64 64),Z931⟩,⟨(R u34 Z1725 34),(R Z5627 u103 103),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u113 Z2512 113),(R Z6470 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z161,Z3878,(R (R (R Z7411 u16 16) u80 80) u88 88),Z161⟩,⟨Z1098,(R (R Z5016 u76 76) u100 100),Z1098,Z1098⟩,⟨Z1987,(R (R Z5853 u56 56) u120 120),Z1987,Z1987⟩,⟨(R u113 Z2719 113),Z6696,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4290,Z7490,(R Z349 u103 103)⟩,⟨Z1321,Z5313,Z1321,Z1321⟩,⟨Z2210,Z6094,Z2210,Z2210⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6818 u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4608 u56 56) u120 120),(R Z7662 u88 88),(R u91 Z555 91)⟩,⟨(R u93 Z1485 93),(R Z5464 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,(R Z6970 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R Z7203 u88 88),(R u65 Z32 65)⟩,⟨(R u91 Z979 91),(R Z4931 u76 76),(R Z7847 u64 64),(R u91 Z979 91)⟩,⟨(R Z1815 u100 100),Z5720,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2529 49),Z6518,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4012 u100 100),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u1 Z207 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z5043 u56 56) u76 76) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2039,(R Z5982 u88 88),Z2039,Z2039⟩,⟨(R Z2783 u120 120),Z6742,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4356 u56 56) u120 120),(R Z7538 u64 64),(R Z377 u16 16)⟩,⟨Z1349,Z5343,Z1349,Z1349⟩,⟨Z2237,Z6142,Z2237,Z2237⟩,⟨(R u60 Z3072 60),Z6853,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4714 u56 56) u120 120),Z7705,(R Z587 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3434,Z7019,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,Z7266,(R u65 Z66 65)⟩,⟨Z1002,(R (R Z4958 u76 76) u103 103),Z1002,Z1002⟩,⟨(R u34 Z1833 34),(R Z5759 u100 100),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2586 49),Z6596,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z270,(R Z4094 u76 76),(R (R Z7457 u16 16) u80 80),Z270⟩,⟨(R Z1195 u88 88),(R Z5227 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),Z6022,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4442,(R Z7587 u64 64),(R u65 Z441 65)⟩,⟨(R u91 Z1396 91),Z5385,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2255,Z6192,Z2255,Z2255⟩,⟨Z3205,Z6874,Z3205,Z3205⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4784,(R Z7726 u64 64),(R (R Z747 u13 13) u16 16)⟩,⟨Z1553,(R Z5545 u100 100),Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6390,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3491,(R (R Z7077 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R Z7335 u88 88),(R u65 Z116 65)⟩,⟨Z1031,(R Z4982 u76 76),Z1031,Z1031⟩,⟨Z1940,(R (R Z5798 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2626,Z6638,Z2626,Z2626⟩⟩,⟨⟨Z309,(R Z4224 u103 103),(R (R (R Z7473 u16 16) u64 64) u80 80),Z309⟩,⟨Z1222,(R (R (R Z5273 u56 56) u100 100) u120 120),Z1222,Z1222⟩,⟨Z2174,(R Z6056 u88 88),Z2174,Z2174⟩,⟨(R u60 Z2962 60),Z6797,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4548,(R Z7629 u64 64),(R (R Z506 u76 76) u78 78)⟩,⟨(R u60 Z1429 60),Z5424,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2299 45),Z6238,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3317,(R (R Z6933 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4815,Z7788,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5577 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2483 u80 80),Z6428,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3542,Z7120,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z7183,(R u65 Z20 65)⟩,⟨Z936,(R (R (R Z4879 u56 56) u103 103) u120 120),(R Z7822 u64 64),Z936⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z5634 u56 56) u120 120),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2516 113),(R Z6482 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z165,Z3882,(R (R Z7416 u16 16) u80 80),Z165⟩,⟨Z1111,(R Z5024 u76 76),Z1111,Z1111⟩,⟨Z1994,Z5954,Z1994,Z1994⟩,⟨Z2754,(R Z6708 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z353,Z4306,(R Z7500 u64 64),Z353⟩,⟨Z1328,Z5320,Z1328,Z1328⟩,⟨Z2217,Z6106,Z2217,Z2217⟩,⟨(R u91 Z3041 91),(R Z6823 u88 88),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4625 u103 103),(R Z7667 u88 88),(R Z560 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5473 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3359,(R Z6979 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R Z7227 u88 88),(R u1 Z37 1)⟩,⟨Z990,(R Z4939 u76 76),Z990,Z990⟩,⟨(R u34 Z1821 34),(R Z5727 u103 103),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2549 113),Z6570,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4032,(R (R Z7435 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1148,(R (R (R Z5052 u56 56) u76 76) u120 120),Z1148,Z1148⟩,⟨Z2048,Z5994,Z2048,Z2048⟩,⟨Z2787,(R (R Z6749 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z383,Z4378,(R Z7556 u64 64),Z383⟩,⟨Z1355,Z5350,Z1355,Z1355⟩,⟨Z2241,Z6162,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6858,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4736 u76 76),Z7709,(R Z591 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5504 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3454,(R Z7030 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z7282 u64 64),Z88⟩,⟨Z1006,(R (R (R Z4962 u56 56) u76 76) u120 120),Z1006,Z1006⟩,⟨Z1837,(R Z5769 u100 100),Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z6604,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z285,(R (R (R Z4106 u56 56) u76 76) u120 120),(R (R Z7461 u16 16) u80 80),Z285⟩,⟨(R Z1199 u88 88),(R Z5239 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z6030,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z460 14),(R (R Z4453 u56 56) u120 120),Z7605,(R u14 Z460 14)⟩,⟨(R u91 Z1407 91),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u60 Z2259 60),Z6204,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3209,(R Z6880 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R Z771 u80 80),Z4790,Z7769,(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5555 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6398 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3498,Z7082,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R (R Z7398 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z1038 u88 88),(R Z4989 u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1954,(R (R Z5812 u56 56) u120 120),Z1954,Z1954⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6656,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z320,Z4246,(R (R Z7477 u16 16) u80 80),Z320⟩,⟨Z1254,(R Z5286 u103 103),Z1254,Z1254⟩,⟨(R Z2184 u98 98),Z6068,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2982,Z6802,Z2982,Z2982⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4558 u100 100) u103 103),(R Z7637 u88 88),(R Z510 u78 78)⟩,⟨(R u60 Z1433 60),Z5429,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2314 109),Z6250,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3321,(R (R Z6938 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z905,Z4819,(R Z7795 u64 64),Z905⟩,⟨Z1639,Z5603,Z1639,Z1639⟩,⟨(R Z2487 u80 80),Z6440,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3564,(R Z7127 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R (R Z7194 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z960 u27 27),(R (R Z4899 u56 56) u120 120),Z7827,(R Z960 u27 27)⟩,⟨Z1771,(R (R Z5643 u56 56) u120 120),Z1771,Z1771⟩,⟨(R u113 Z2521 113),Z6498,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z179,Z3886,(R (R Z7421 u16 16) u80 80),Z179⟩,⟨Z1118,(R (R Z5030 u76 76) u103 103),Z1118,Z1118⟩,⟨Z2001,Z5962,Z2001,Z2001⟩,⟨Z2768,Z6723,Z2768,Z2768⟩⟩,⟨⟨Z359,Z4326,(R Z7508 u88 88),Z359⟩,⟨Z1335,Z5329,Z1335,Z1335⟩,⟨Z2222,Z6118,Z2222,Z2222⟩,⟨(R u60 Z3055 60),(R (R Z6828 u64 64) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z573,Z4666,(R Z7679 u88 88),Z573⟩,⟨(R u93 Z1493 93),(R Z5482 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6320 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3392,Z7002,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R (R Z7237 u64 64) u88 88),(R u1 Z41 1)⟩,⟨Z994,(R Z4946 u76 76),Z994,Z994⟩,⟨Z1825,Z5738,Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z6578,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,(R Z4054 u76 76),(R (R Z7440 u16 16) u80 80),Z247⟩,⟨Z1158,(R (R Z5204 u56 56) u120 120),Z1158,Z1158⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6004,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u63 Z2807 63),Z6756,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4392 u103 103),(R Z7571 u88 88),(R Z402 u88 88)⟩,⟨Z1359,(R Z5373 u100 100),Z1359,Z1359⟩,⟨Z2247,(R (R Z6176 u16 16) u80 80),Z2247,Z2247⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6862 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4743 u76 76) u103 103),Z7713,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1509 29),Z5516,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2393 45),Z6358,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3460,(R (R Z7068 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R (R Z7298 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1017,(R Z4970 u76 76),Z1017,Z1017⟩,⟨(R Z1894 u33 33),(R Z5777 u100 100),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u113 Z2604 113),Z6614,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4190,(R (R Z7465 u16 16) u80 80),(R Z294 u78 78)⟩,⟨Z1204,Z5259,Z1204,Z1204⟩,⟨(R u34 Z2150 34),Z6040,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u60 Z2947 60),(R (R Z6788 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u14 Z471 14),Z4464,Z7609,(R u14 Z471 14)⟩,⟨(R u91 Z1411 91),(R (R Z5404 u56 56) u120 120),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2269,Z6212,Z2269,Z2269⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6900 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z776,Z4800,Z7773,Z776⟩,⟨(R u93 Z1581 93),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2466,Z6408,Z2466,Z2466⟩,⟨Z3505,Z7099,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R (R Z7403 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),(R Z5005 u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1971 u98 98),(R Z5826 u103 103),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6666,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z329,Z4258,(R (R Z7481 u16 16) u80 80),Z329⟩,⟨(R u93 Z1287 93),Z5293,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2188 u98 98),Z6076,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2992,Z6807,Z2992,Z2992⟩⟩,⟨⟨Z517,(R Z4572 u100 100),(R Z7653 u88 88),Z517⟩,⟨Z1450,Z5438,Z1450,Z1450⟩,⟨(R u109 Z2318 109),Z6264,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3327,(R (R Z6942 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z920,(R Z4828 u100 100),Z7800,Z920⟩,⟨(R Z1655 u80 80),(R Z5610 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2495 49),(R Z6448 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3595,Z7147,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R (R Z7198 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z969,(R Z4926 u76 76),(R Z7841 u64 64),Z969⟩,⟨Z1811,(R Z5711 u100 100),Z1811,Z1811⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6508,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3994,(R (R (R Z7426 u16 16) u80 80) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1131,(R Z5036 u76 76),Z1131,Z1131⟩,⟨Z2032,Z5974,Z2032,Z2032⟩,⟨Z2779,(R (R Z6733 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z366,Z4345,Z7519,Z366⟩,⟨Z1345,Z5335,Z1345,Z1345⟩,⟨Z2230,Z6134,Z2230,Z2230⟩,⟨(R u60 Z3062 60),Z6848,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z580,(R (R Z4694 u56 56) u120 120),(R (R Z7686 u64 64) u88 88),Z580⟩,⟨(R u93 Z1497 93),Z5489,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3422,Z7011,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3737,Z7244,(R u34 (R u1 Z45 1) 34)⟩,⟨Z998,(R Z4953 u76 76),Z998,Z998⟩,⟨(R u34 Z1829 34),Z5745,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u49 Z2576 49),Z6588,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4077 u76 76),(R (R Z7453 u16 16) u80 80),(R u14 Z262 14)⟩,⟨Z1172,(R (R Z5218 u56 56) u120 120),Z1172,Z1172⟩,⟨Z2083,Z6014,Z2083,Z2083⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6764 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z4416,(R (R Z7577 u64 64) u88 88),Z406⟩,⟨(R u91 Z1391 91),(R Z5377 u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2251,Z6184,Z2251,Z2251⟩,⟨Z3195,Z6867,Z3195,Z3195⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4771,Z7718,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1530 93),Z5536,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2397 45),Z6380,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3465,(R (R Z7073 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3799,(R (R Z7305 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1024,(R (R (R Z4975 u56 56) u76 76) u120 120),Z1024,Z1024⟩,⟨Z1924,(R Z5789 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2614 113),Z6622,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4210,(R (R Z7469 u16 16) u80 80),(R Z298 u78 78)⟩,⟨Z1212,(R (R Z5264 u56 56) u120 120),Z1212,Z1212⟩,⟨Z2159,Z6048,Z2159,Z2159⟩,⟨(R u60 Z2957 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u14 Z478 14),Z4534,Z7613,(R u14 Z478 14)⟩,⟨Z1425,(R (R Z5413 u56 56) u120 120),Z1425,Z1425⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6224,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6912,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4805 u103 103),Z7778,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),Z5570,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2473,Z6420,Z2473,Z2473⟩,⟨Z3531,(R Z7109 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z154,Z3874,(R (R Z7407 u16 16) u80 80),Z154⟩,⟨(R u93 Z1082 93),(R Z5010 u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1976 u98 98),(R (R Z5839 u56 56) u120 120),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u49 Z2693 49),Z6680,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z340,Z4278,(R (R Z7486 u16 16) u80 80),Z340⟩,⟨Z1310,Z5301,Z1310,Z1310⟩,⟨Z2199,Z6084,Z2199,Z2199⟩,⟨(R Z2996 u124 124),Z6812,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z538 u27 27),Z4602,(R Z7657 u88 88),(R Z538 u27 27)⟩,⟨(R u29 Z1473 29),Z5455,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z6282,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3335,Z6948,Z3335,Z3335⟩⟩,⟨⟨Z926,Z4850,Z7808,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5615 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6460 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3616,Z7152,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,Z7168,(R u1 Z8 1)⟩,⟨Z932,(R Z4863 u100 100),Z7819,Z932⟩,⟨(R u34 (R Z1733 u33 33) 34),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u113 Z2513 113),(R Z6472 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z162,Z3879,(R (R Z7412 u16 16) u80 80),Z162⟩,⟨Z1101,(R (R (R (R Z5017 u56 56) u76 76) u100 100) u120 120),Z1101,Z1101⟩,⟨Z1989,Z5855,Z1989,Z1989⟩,⟨(R u113 Z2726 113),(R Z6698 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4294,Z7494,(R Z350 u103 103)⟩,⟨Z1322,(R Z5317 u100 100),Z1322,Z1322⟩,⟨Z2212,Z6096,Z2212,Z2212⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z6820 u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z556,Z4614,(R Z7663 u88 88),Z556⟩,⟨(R u93 Z1486 93),(R (R Z5465 u100 100) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3352,(R Z6971 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,Z7210,(R u65 Z34 65)⟩,⟨(R u91 Z980 91),(R Z4932 u76 76),(R Z7852 u64 64),(R u91 Z980 91)⟩,⟨(R Z1817 u103 103),(R (R Z5721 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6520,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4014,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z221 65)⟩,⟨(R Z1145 u88 88),(R Z5045 u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2041,(R Z5984 u88 88),Z2041,Z2041⟩,⟨(R Z2784 u120 120),Z6743,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4362,Z7546,(R Z378 u16 16)⟩,⟨Z1352,Z5345,Z1352,Z1352⟩,⟨Z2238,Z6146,Z2238,Z2238⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6855 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4716 u56 56) u120 120),Z7706,(R Z588 u16 16)⟩,⟨(R u29 Z1502 29),Z5497,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3437,Z7022,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,Z7267,(R u65 Z67 65)⟩,⟨Z1003,(R Z4959 u76 76),Z1003,Z1003⟩,⟨(R u34 Z1834 34),(R (R Z5762 u100 100) u103 103),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2587 49),(R Z6598 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,(R Z4096 u76 76),(R (R Z7458 u16 16) u80 80),Z276⟩,⟨(R Z1196 u88 88),Z5229,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),Z6024,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2907 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4446,Z7597,(R u65 Z447 65)⟩,⟨(R u91 Z1402 91),(R (R Z5386 u56 56) u120 120),(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u60 Z2256 60),Z6198,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3206,Z6875,Z3206,Z3206⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4785,Z7730,(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),(R Z5546 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6392,Z2435,Z2435⟩,⟨Z3493,(R (R Z7078 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,Z7345,(R u65 Z117 65)⟩,⟨Z1035,(R Z4985 u76 76),Z1035,Z1035⟩,⟨(R u34 Z1943 34),Z5802,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2628,Z6640,Z2628,Z2628⟩⟩,⟨⟨Z310,Z4226,(R (R Z7474 u16 16) u80 80),Z310⟩,⟨(R Z1224 u56 56),(R Z5275 u100 100),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2175,Z6058,Z2175,Z2175⟩,⟨Z2965,Z6799,Z2965,Z2965⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4553 u100 100),(R Z7634 u88 88),(R (R Z507 u76 76) u78 78)⟩,⟨Z1430,Z5425,Z1430,Z1430⟩,⟨(R u45 Z2306 45),Z6242,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3318,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4816 u100 100),(R Z7790 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5579,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2484 u80 80),Z6432,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3545,Z7123,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R (R Z7188 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z957 u27 27),(R (R Z4885 u56 56) u120 120),Z7823,(R Z957 u27 27)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5638,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2517 113),(R Z6484 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z166,Z3883,(R (R Z7417 u16 16) u80 80),Z166⟩,⟨Z1114,(R (R (R Z5025 u56 56) u76 76) u120 120),Z1114,Z1114⟩,⟨Z1995,Z5956,Z1995,Z1995⟩,⟨(R Z2756 u56 56),(R Z6710 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z354,Z4314,(R Z7501 u88 88),Z354⟩,⟨Z1329,Z5321,Z1329,Z1329⟩,⟨Z2219,(R (R Z6110 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u91 Z3045 91),(R Z6824 u88 88),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z567,(R (R (R Z4636 u56 56) u103 103) u120 120),(R Z7668 u88 88),Z567⟩,⟨(R u93 Z1490 93),Z5474,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6314 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3373,(R (R Z6981 u64 64) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R Z7233 u88 88),(R u1 Z38 1)⟩,⟨Z991,(R Z4941 u76 76),Z991,Z991⟩,⟨(R u34 Z1822 34),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2550 113),Z6572,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4033 u56 56) u120 120),(R (R Z7436 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1149,Z5197,Z1149,Z1149⟩,⟨(R Z2053 u56 56),Z5996,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u63 Z2801 63),Z6750,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z386,(R Z4384 u100 100),(R Z7560 u64 64),Z386⟩,⟨Z1356,(R Z5365 u103 103),Z1356,Z1356⟩,⟨Z2242,Z6170,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6859,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4737 u76 76),Z7710,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5511 u100 100),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2384 45),Z6350,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3455,Z7031,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R Z7291 u64 64),(R u1 Z89 1)⟩,⟨Z1007,(R Z4964 u76 76),Z1007,Z1007⟩,⟨Z1838,(R (R (R Z5770 u56 56) u100 100) u120 120),Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z6606,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z286,(R (R (R Z4108 u56 56) u76 76) u120 120),(R (R Z7462 u16 16) u80 80),Z286⟩,⟨Z1200,Z5241,Z1200,Z1200⟩,⟨Z2133,Z6034,Z2133,Z2133⟩,⟨(R u113 Z2933 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4454 u56 56) u120 120),Z7606,(R u14 Z465 14)⟩,⟨(R u91 Z1408 91),(R Z5395 u103 103),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2260,Z6206,Z2260,Z2260⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6886 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4791 u103 103),Z7770,(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5559 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6402 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3500,Z7089,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z127 65)⟩,⟨(R Z1040 u88 88),(R (R Z5002 u76 76) u100 100),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1960,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1960,Z1960⟩,⟨(R (R Z2676 u120 120) u124 124),Z6658,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z321,Z4248,(R (R (R Z7478 u16 16) u64 64) u80 80),Z321⟩,⟨(R u29 Z1260 29),(R Z5287 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2185,Z6070,Z2185,Z2185⟩,⟨Z2989,Z6803,Z2989,Z2989⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4560 u100 100) u103 103),(R Z7638 u88 88),(R (R Z511 u76 76) u78 78)⟩,⟨(R u91 Z1440 91),Z5434,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2315 109),Z6258,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3322,(R (R Z6939 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z906,(R (R Z4822 u56 56) u120 120),Z7797,Z906⟩,⟨Z1645,(R (R Z5604 u56 56) u120 120),Z1645,Z1645⟩,⟨(R u49 Z2490 49),Z6442,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3566,Z7137,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R (R Z7195 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z962 u27 27),(R Z4922 u76 76),Z7830,(R Z962 u27 27)⟩,⟨(R Z1788 u33 33),Z5645,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2522,Z6500,Z2522,Z2522⟩⟩,⟨⟨(R Z188 u76 76),Z3984,(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z188 u76 76)⟩,⟨Z1119,(R (R Z5031 u76 76) u103 103),Z1119,Z1119⟩,⟨Z2003,Z5964,Z2003,Z2003⟩,⟨Z2769,Z6725,Z2769,Z2769⟩⟩,⟨⟨Z360,(R Z4330 u100 100),(R Z7509 u88 88),Z360⟩,⟨Z1337,(R Z5330 u100 100),Z1337,Z1337⟩,⟨Z2223,Z6120,Z2223,Z2223⟩,⟨(R u60 Z3056 60),Z6831,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z574,Z4686,(R (R Z7681 u64 64) u88 88),Z574⟩,⟨(R u93 Z1494 93),(R Z5483 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3393,Z7006,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3719,Z7239,(R u34 (R u1 Z42 1) 34)⟩,⟨Z995,(R Z4947 u76 76),Z995,Z995⟩,⟨Z1826,(R (R Z5739 u56 56) u120 120),Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z6580,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4062 u76 76),(R (R Z7441 u16 16) u80 80),(R u14 Z255 14)⟩,⟨Z1167,Z5209,Z1167,Z1167⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6006,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R Z2810 u56 56),Z6758,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4406 u56 56) u120 120),(R Z7572 u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u91 Z1388 91),(R (R Z5374 u100 100) u103 103),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u60 Z2248 60),Z6178,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6863,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R (R Z4747 u56 56) u76 76) u120 120),Z7714,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5517 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6366,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3462,(R (R Z7069 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3793,(R (R Z7299 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1018,(R (R Z4971 u76 76) u103 103),Z1018,Z1018⟩,⟨(R u109 Z1905 109),(R (R (R Z5779 u56 56) u100 100) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z6616,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4194,(R (R Z7466 u16 16) u80 80),(R Z295 u78 78)⟩,⟨Z1206,(R Z5260 u103 103),Z1206,Z1206⟩,⟨(R u34 Z2151 34),(R (R Z6042 u16 16) u80 80),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u60 Z2950 60),(R (R Z6789 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4516 u100 100),Z7610,(R u14 Z472 14)⟩,⟨(R u91 Z1412 91),Z5406,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6216,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3306,(R (R Z6902 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z830,Z4802,(R Z7775 u64 64),Z830⟩,⟨(R u93 Z1582 93),(R Z5564 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2467,Z6414,Z2467,Z2467⟩,⟨Z3506,Z7100,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3866,(R (R Z7404 u16 16) u80 80),Z139⟩,⟨(R u93 Z1070 93),(R Z5006 u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1972 u98 98),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6668,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z331,Z4262,(R (R (R Z7482 u16 16) u64 64) u80 80),Z331⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R Z5294 u56 56) u120 120),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,⟨(R Z2993 u124 124),Z6809,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z519,(R (R (R Z4574 u56 56) u100 100) u120 120),(R Z7654 u88 88),Z519⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z5439 u56 56) u120 120),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2319 109),Z6270,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3328,(R (R Z6943 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z921,(R Z4830 u103 103),Z7801,Z921⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5611 u100 100),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R Z6450 u88 88),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3613,Z7148,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3680,(R (R Z7199 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u91 Z970 91),(R (R Z4927 u76 76) u100 100),(R Z7842 u64 64),(R u91 Z970 91)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5712 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2526 49),Z6510,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3996,(R (R (R Z7427 u16 16) u80 80) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1140,(R Z5037 u76 76),Z1140,Z1140⟩,⟨Z2034,Z5976,Z2034,Z2034⟩,⟨Z2780,Z6734,Z2780,Z2780⟩⟩,⟨⟨Z369,Z4350,(R Z7521 u64 64),Z369⟩,⟨Z1346,(R (R Z5336 u56 56) u120 120),Z1346,Z1346⟩,⟨Z2231,Z6136,Z2231,Z2231⟩,⟨(R u60 Z3066 60),Z6849,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z581,(R (R Z4696 u56 56) u120 120),Z7697,Z581⟩,⟨(R u93 Z1498 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3424,(R Z7015 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,Z7245,(R u65 Z62 65)⟩,⟨Z999,(R Z4955 u76 76),Z999,Z999⟩,⟨(R u34 Z1830 34),(R (R Z5748 u56 56) u120 120),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u49 Z2577 49),Z6590,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z263,(R Z4078 u76 76),(R (R Z7454 u16 16) u80 80),Z263⟩,⟨Z1187,Z5224,Z1187,Z1187⟩,⟨(R u45 Z2084 45),Z6016,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6766,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4426,Z7580,(R u1 Z408 1)⟩,⟨(R u91 Z1393 91),(R (R (R Z5378 u56 56) u100 100) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u60 Z2252 60),(R Z6186 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3197,(R Z6868 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z724,Z4773,Z7720,Z724⟩,⟨(R u93 Z1531 93),Z5537,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6382,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3467,(R (R Z7074 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3800,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨Z1025,(R Z4977 u76 76),Z1025,Z1025⟩,⟨(R u34 Z1931 34),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2615 113),Z6624,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4216 u100 100),(R (R Z7470 u16 16) u80 80),(R Z299 u78 78)⟩,⟨Z1213,(R (R Z5269 u100 100) u103 103),Z1213,Z1213⟩,⟨Z2165,Z6050,Z2165,Z2165⟩,⟨(R u60 Z2958 60),Z6793,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z483,Z4536,Z7614,Z483⟩,⟨(R u60 Z1426 60),Z5418,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z6228,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R (R Z3314 u120 120) u127 127),Z6914,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4806,(R Z7781 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,Z5572,Z1606,Z1606⟩,⟨Z2475,Z6422,Z2475,Z2475⟩,⟨Z3536,(R Z7110 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z3875,(R (R Z7408 u16 16) u80 80),Z158⟩,⟨(R u93 Z1083 93),(R (R (R Z5013 u76 76) u100 100) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1982,(R (R Z5843 u56 56) u120 120),Z1982,Z1982⟩,⟨(R u113 Z2708 113),Z6690,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,Z4280,(R (R (R Z7487 u16 16) u64 64) u80 80),Z343⟩,⟨Z1311,(R (R Z5303 u56 56) u120 120),Z1311,Z1311⟩,⟨Z2204,Z6086,Z2204,Z2204⟩,⟨Z2997,Z6813,Z2997,Z2997⟩⟩,⟨⟨(R u91 Z550 91),Z4604,(R (R Z7659 u64 64) u88 88),(R u91 Z550 91)⟩,⟨(R u29 Z1477 29),Z5458,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z6284,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,Z6956,Z3337,Z3337⟩⟩,⟨⟨Z927,(R Z4851 u103 103),Z7809,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5617 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6462 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3617,Z7153,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3633,(R Z7169 u64 64),(R (R u1 Z18 1) u33 33)⟩,⟨Z933,(R (R (R Z4864 u56 56) u100 100) u120 120),Z7820,Z933⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z5630 u103 103),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2514 113),(R Z6476 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z163,Z3880,(R (R Z7414 u16 16) u80 80),Z163⟩,⟨Z1107,(R (R Z5019 u76 76) u100 100),Z1107,Z1107⟩,⟨Z1990,(R (R Z5858 u56 56) u120 120),Z1990,Z1990⟩,⟨Z2734,(R Z6700 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4298 u56 56) u120 120),Z7495,(R Z351 u103 103)⟩,⟨Z1323,Z5318,Z1323,Z1323⟩,⟨Z2214,(R Z6098 u64 64),Z2214,Z2214⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6821 u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u91 Z557 91),Z4616,(R Z7664 u88 88),(R u91 Z557 91)⟩,⟨(R u93 Z1487 93),(R (R (R Z5469 u56 56) u100 100) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3353,(R Z6974 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3704,Z7216,Z35⟩,⟨Z985,(R (R (R Z4933 u56 56) u76 76) u120 120),Z985,Z985⟩,⟨(R u34 Z1819 34),(R Z5725 u103 103),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2531 49),Z6524,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4016,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z226 65)⟩,⟨Z1146,(R (R (R Z5047 u56 56) u76 76) u120 120),Z1146,Z1146⟩,⟨Z2043,Z5986,Z2043,Z2043⟩,⟨Z2785,Z6744,Z2785,Z2785⟩⟩,⟨⟨(R Z379 u16 16),Z4364,Z7547,(R Z379 u16 16)⟩,⟨Z1353,Z5347,Z1353,Z1353⟩,⟨Z2239,Z6154,Z2239,Z2239⟩,⟨(R (R u60 Z3077 60) u64 64),Z6856,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z589,(R Z4734 u76 76),Z7707,Z589⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5499 u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R Z2381 u78 78),(R (R Z6344 u16 16) u80 80),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3451,Z7024,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,Z7270,(R u65 Z69 65)⟩,⟨Z1004,(R Z4960 u76 76),Z1004,Z1004⟩,⟨Z1835,(R (R (R (R Z5764 u56 56) u100 100) u103 103) u120 120),Z1835,Z1835⟩,⟨(R u49 Z2588 49),(R Z6600 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z277,(R Z4102 u76 76),(R (R Z7459 u16 16) u80 80),Z277⟩,⟨(R Z1197 u88 88),Z5230,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6026 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z455,Z4450,Z7598,Z455⟩,⟨(R u91 Z1405 91),Z5388,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨Z2257,Z6200,Z2257,Z2257⟩,⟨Z3207,(R Z6877 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z750 u13 13),Z4786,(R Z7731 u64 64),(R Z750 u13 13)⟩,⟨(R u29 Z1556 29),(R (R (R Z5547 u56 56) u100 100) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2456 u64 64),Z6394,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3495,(R (R Z7080 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,Z7372,(R u65 Z118 65)⟩,⟨(R Z1036 u88 88),(R Z4986 u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1948,(R (R Z5803 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u60 Z2648 60),Z6644,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z315,(R (R Z4238 u56 56) u120 120),(R (R Z7475 u16 16) u80 80),Z315⟩,⟨(R Z1226 u56 56),Z5280,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2178,Z6060,Z2178,Z2178⟩,⟨Z2978,Z6800,Z2978,Z2978⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4554 u100 100),(R Z7635 u88 88),(R (R Z508 u76 76) u78 78)⟩,⟨(R u60 Z1431 60),Z5426,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6244,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3319,(R (R Z6935 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z883,Z4817,Z7792,Z883⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5582 u56 56) u120 120),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R Z2485 u80 80),Z6434,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3546,Z7124,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z22 65)⟩,⟨(R Z958 u27 27),(R (R Z4890 u56 56) u120 120),Z7824,(R Z958 u27 27)⟩,⟨Z1765,(R (R Z5639 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2518 113),(R Z6488 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z167,Z3884,(R (R Z7418 u16 16) u80 80),Z167⟩,⟨Z1116,(R Z5027 u76 76),Z1116,Z1116⟩,⟨Z1996,Z5958,Z1996,Z1996⟩,⟨(R Z2757 u56 56),(R Z6712 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z356,Z4318,(R Z7506 u88 88),Z356⟩,⟨Z1330,Z5322,Z1330,Z1330⟩,⟨Z2220,(R (R Z6112 u16 16) u80 80),Z2220,Z2220⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6825 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z568,(R Z4644 u103 103),(R Z7669 u88 88),Z568⟩,⟨(R u93 Z1491 93),Z5475,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3375,Z6987,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3715,(R Z7234 u88 88),(R u34 (R u1 Z39 1) 34)⟩,⟨Z992,(R (R Z4942 u76 76) u100 100),Z992,Z992⟩,⟨Z1823,Z5733,Z1823,Z1823⟩,⟨(R u113 Z2552 113),Z6574,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4034 u56 56) u120 120),(R (R Z7437 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1154,(R Z5198 u100 100),Z1154,Z1154⟩,⟨(R Z2056 u56 56),Z5998,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u63 Z2804 63),Z6751,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z392,Z4386,(R Z7567 u88 88),Z392⟩,⟨Z1357,Z5368,Z1357,Z1357⟩,⟨(R u60 Z2245 60),Z6172,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6860,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4740 u76 76),(R Z7711 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),Z5514,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6352,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3456,Z7045,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,(R Z7292 u64 64),(R u1 Z90 1)⟩,⟨Z1008,(R Z4968 u76 76),Z1008,Z1008⟩,⟨Z1871,(R Z5772 u100 100),Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z6608,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z289,(R Z4114 u76 76),(R (R Z7463 u16 16) u80 80),Z289⟩,⟨Z1202,Z5242,Z1202,Z1202⟩,⟨Z2136,Z6036,Z2136,Z2136⟩,⟨Z2942,(R (R Z6786 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4456 u56 56) u120 120),Z7607,(R u14 Z466 14)⟩,⟨(R u91 Z1409 91),(R (R Z5399 u56 56) u120 120),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u60 Z2261 60),Z6208,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6890,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4795 u56 56) u120 120),Z7771,(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5560 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6404 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3501,Z7091,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R (R Z7400 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z1041 u88 88),(R Z5003 u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1965,(R Z5823 u103 103),Z1965,Z1965⟩,⟨(R (R Z2677 u100 100) u120 120),Z6660,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z323,Z4254,(R (R Z7479 u16 16) u80 80),Z323⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R Z2186 u98 98),Z6072,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2990,(R Z6805 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z512,(R Z4564 u100 100),(R (R Z7642 u64 64) u88 88),Z512⟩,⟨(R u91 Z1441 91),(R Z5435 u103 103),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2316 109),Z6260,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3323,(R (R Z6940 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z907,Z4824,Z7798,Z907⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5608 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),Z6444,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3589,Z7138,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R (R Z7196 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u91 Z967 91),(R Z4923 u76 76),Z7834,(R u91 Z967 91)⟩,⟨(R Z1789 u33 33),(R (R Z5648 u56 56) u120 120),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2523 49),Z6502,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3986,(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1121,(R (R (R (R Z5032 u56 56) u76 76) u103 103) u120 120),Z1121,Z1121⟩,⟨Z2030,(R (R Z5970 u16 16) u80 80),Z2030,Z2030⟩,⟨Z2770,Z6726,Z2770,Z2770⟩⟩,⟨⟨Z363,(R Z4332 u100 100),Z7516,Z363⟩,⟨Z1342,Z5331,Z1342,Z1342⟩,⟨Z2224,(R Z6122 u88 88),Z2224,Z2224⟩,⟨(R u60 Z3060 60),Z6833,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z575,Z4688,(R Z7683 u88 88),Z575⟩,⟨(R u93 Z1495 93),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6324 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3395,(R Z7008 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,Z7240,(R u1 Z43 1)⟩,⟨Z996,(R (R (R Z4948 u56 56) u76 76) u120 120),Z996,Z996⟩,⟨Z1827,Z5741,Z1827,Z1827⟩,⟨(R Z2574 u98 98),Z6584,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R u14 Z256 14),(R Z4065 u76 76),(R (R Z7442 u16 16) u80 80),(R u14 Z256 14)⟩,⟨Z1169,Z5211,Z1169,Z1169⟩,⟨(R (R Z2080 u103 103) u120 120),Z6008,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6759,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4408 u56 56) u120 120),(R Z7574 u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u91 Z1389 91),(R Z5375 u100 100),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2249,Z6180,Z2249,Z2249⟩,⟨(R (R Z3182 u61 61) u64 64),Z6864,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4749 u76 76),Z7715,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),(R Z5532 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6368,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3463,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R (R Z7300 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1019,(R Z4973 u76 76),Z1019,Z1019⟩,⟨(R u109 Z1906 109),(R Z5781 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z6618,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z296,Z4200,(R (R (R Z7467 u16 16) u64 64) u80 80),Z296⟩,⟨Z1207,Z5262,Z1207,Z1207⟩,⟨Z2152,(R (R Z6044 u16 16) u80 80),Z2152,Z2152⟩,⟨Z2952,(R (R Z6790 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z475,Z4518,(R Z7611 u64 64),Z475⟩,⟨Z1413,(R (R Z5408 u56 56) u120 120),Z1413,Z1413⟩,⟨(R (R Z2291 u76 76) u124 124),Z6218,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z6905 u88 88),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4803 u100 100),Z7776,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5567,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2469,Z6416,Z2469,Z2469⟩,⟨Z3527,Z7101,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R (R Z7405 u16 16) u80 80),Z141⟩,⟨(R u93 Z1076 93),(R Z5007 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1973 u98 98),(R Z5830 u103 103),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2681,(R Z6672 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z332,Z4270,(R (R Z7484 u16 16) u80 80),Z332⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5298,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2197,Z6080,Z2197,Z2197⟩,⟨(R Z2994 u124 124),Z6810,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z525,(R (R (R Z4576 u56 56) u100 100) u120 120),(R Z7655 u88 88),Z525⟩,⟨(R u29 Z1468 29),Z5441,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),Z6272,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3331,(R (R Z6944 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z922,(R (R Z4834 u56 56) u120 120),Z7805,Z922⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5612 u100 100),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),(R Z6452 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3614,Z7149,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R (R Z7200 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u91 Z971 91),(R Z4928 u76 76),Z7843,(R u91 Z971 91)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5713 u56 56) u100 100) u120 120),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2527 49),Z6512,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4006,(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1142 u88 88),(R (R (R Z5038 u56 56) u76 76) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2035,Z5978,Z2035,Z2035⟩,⟨(R Z2781 u120 120),Z6735,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z372,Z4352,Z7532,Z372⟩,⟨Z1347,Z5341,Z1347,Z1347⟩,⟨Z2235,Z6138,Z2235,Z2235⟩,⟨(R u60 Z3067 60),Z6850,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z585,Z4702,Z7700,Z585⟩,⟨(R u93 Z1499 93),Z5492,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3427,Z7016,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,Z7257,(R u65 Z63 65)⟩,⟨Z1000,(R (R Z4956 u76 76) u100 100),Z1000,Z1000⟩,⟨(R u34 Z1831 34),(R (R Z5753 u100 100) u103 103),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u49 Z2578 49),Z6592,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4084 u76 76) u100 100),(R (R Z7455 u16 16) u80 80),(R u14 Z265 14)⟩,⟨Z1192,(R Z5225 u100 100),Z1192,Z1192⟩,⟨(R u45 Z2095 45),Z6018,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6770,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4432 u100 100),Z7582,(R u1 Z414 1)⟩,⟨(R u91 Z1394 91),(R Z5380 u100 100),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2253,(R Z6188 u88 88),Z2253,Z2253⟩,⟨Z3198,Z6872,Z3198,Z3198⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4774 u100 100),Z7721,(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),Z6384,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3488,(R (R Z7075 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,Z7323,(R u1 Z104 1)⟩,⟨Z1029,(R Z4980 u76 76),Z1029,Z1029⟩,⟨(R u34 Z1936 34),(R Z5794 u103 103),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u113 Z2616 113),Z6630,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z4218,(R (R Z7471 u16 16) u80 80),Z300⟩,⟨Z1215,(R Z5270 u100 100),Z1215,Z1215⟩,⟨Z2166,Z6052,Z2166,Z2166⟩,⟨(R u60 Z2959 60),(R Z6794 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z495,(R (R Z4538 u56 56) u120 120),(R Z7622 u64 64),Z495⟩,⟨Z1427,Z5420,Z1427,Z1427⟩,⟨(R u45 Z2297 45),(R Z6232 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6925,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4809 u56 56) u120 120),(R Z7786 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1627 u16 16),(R (R Z5573 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2478,Z6424,Z2478,Z2478⟩,⟨Z3538,(R Z7111 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z159,Z3876,(R (R Z7409 u16 16) u80 80),Z159⟩,⟨Z1091,(R (R Z5014 u76 76) u100 100),Z1091,Z1091⟩,⟨Z1983,Z5845,Z1983,Z1983⟩,⟨(R u113 Z2713 113),Z6692,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z347,(R Z4282 u103 103),(R (R (R Z7488 u16 16) u64 64) u80 80),Z347⟩,⟨Z1315,Z5305,Z1315,Z1315⟩,⟨Z2205,Z6090,Z2205,Z2205⟩,⟨(R Z2998 u124 124),Z6815,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z551,(R (R Z4605 u56 56) u120 120),(R Z7660 u88 88),Z551⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5459,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2324 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,(R Z6958 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z928,(R (R Z4855 u56 56) u120 120),Z7813,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5620,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6464 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3618,Z7154,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R (R Z7173 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z934,(R (R Z4872 u56 56) u120 120),Z7821,Z934⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5633,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u113 Z2515 113),(R Z6478 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z164,Z3881,(R (R Z7415 u16 16) u80 80),Z164⟩,⟨Z1108,(R (R Z5021 u76 76) u103 103),Z1108,Z1108⟩,⟨Z1993,(R (R Z5864 u56 56) u120 120),Z1993,Z1993⟩,⟨Z2752,Z6704,Z2752,Z2752⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4300 u56 56) u120 120),Z7498,(R Z352 u103 103)⟩,⟨Z1327,(R Z5319 u103 103),Z1327,Z1327⟩,⟨Z2215,Z6102,Z2215,Z2215⟩,⟨(R u63 Z3016 63),(R Z6822 u88 88),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4622 u103 103),(R Z7665 u88 88),(R u91 Z558 91)⟩,⟨(R u93 Z1488 93),(R Z5471 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3357,(R Z6975 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,Z7219,(R u1 Z36 1)⟩,⟨Z989,(R Z4935 u76 76),Z989,Z989⟩,⟨(R u34 Z1820 34),(R Z5726 u103 103),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 (R u34 Z2532 34) 49),(R Z6532 u64 64),(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4020 u103 103),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z227 65)⟩,⟨(R Z1147 u88 88),(R Z5049 u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2045,Z5988,Z2045,Z2045⟩,⟨(R Z2786 u120 120),Z6745,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z380,Z4370,Z7552,Z380⟩,⟨Z1354,(R (R Z5348 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2240,Z6156,Z2240,Z2240⟩,⟨(R (R u60 Z3078 60) u64 64),Z6857,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4735 u76 76),Z7708,(R Z590 u16 16)⟩,⟨(R u29 Z1504 29),Z5501,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2382,Z2382⟩,⟨Z3452,Z7028,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3763,Z7275,(R Z87 u98 98)⟩,⟨Z1005,(R Z4961 u76 76),Z1005,Z1005⟩,⟨Z1836,(R (R Z5766 u100 100) u103 103),Z1836,Z1836⟩,⟨(R u49 Z2589 49),Z6602,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z283,(R (R (R Z4105 u56 56) u76 76) u120 120),(R (R (R Z7460 u16 16) u64 64) u80 80),Z283⟩,⟨(R Z1198 u88 88),(R (R Z5231 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6028 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z459,Z4452,Z7599,Z459⟩,⟨(R u91 Z1406 91),(R Z5392 u103 103),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u60 Z2258 60),Z6202,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3208,Z6878,Z3208,Z3208⟩⟩,⟨⟨Z767,(R Z4789 u100 100),(R Z7732 u64 64),Z767⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5554,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2457 u16 16),Z6396,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3496,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3824,Z7374,(R u65 Z125 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z4987 u56 56) u76 76) u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1953,(R (R Z5807 u56 56) u120 120),Z1953,Z1953⟩,⟨(R Z2651 u56 56),Z6648,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z318,(R (R Z4240 u56 56) u120 120),(R (R Z7476 u16 16) u80 80),Z318⟩,⟨(R Z1227 u56 56),(R (R Z5281 u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z2183 u98 98),Z6066,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2979,Z6801,Z2979,Z2979⟩⟩,⟨⟨(R Z509 u76 76),(R Z4556 u100 100),(R Z7636 u88 88),(R Z509 u76 76)⟩,⟨(R u60 Z1432 60),(R (R Z5427 u56 56) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2313 109),(R Z6246 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3320,(R (R Z6937 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z894,(R Z4818 u103 103),(R Z7793 u64 64),Z894⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5598 u100 100),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R Z2486 u80 80),Z6438,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3547,Z7125,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R (R Z7191 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z959,(R (R Z4894 u56 56) u120 120),(R Z7826 u64 64),Z959⟩,⟨Z1770,Z5641,Z1770,Z1770⟩,⟨(R u113 Z2519 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z173,Z3885,(R (R Z7419 u16 16) u80 80),Z173⟩,⟨Z1117,(R (R Z5029 u76 76) u103 103),Z1117,Z1117⟩,⟨Z1999,Z5960,Z1999,Z1999⟩,⟨(R Z2760 u56 56),(R (R Z6716 u16 16) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z357,Z4320,(R Z7507 u88 88),Z357⟩,⟨Z1333,(R (R Z5323 u56 56) u120 120),Z1333,Z1333⟩,⟨Z2221,Z6114,Z2221,Z2221⟩,⟨(R u60 Z3054 60),(R Z6826 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z569,(R (R Z4658 u56 56) u120 120),(R Z7673 u88 88),Z569⟩,⟨(R u93 Z1492 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3385,Z7001,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z7235 u88 88),(R u1 Z40 1)⟩,⟨Z993,(R Z4945 u76 76),Z993,Z993⟩,⟨Z1824,(R (R Z5734 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z6576,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z244,Z4042,(R (R Z7438 u16 16) u80 80),Z244⟩,⟨Z1155,Z5203,Z1155,Z1155⟩,⟨Z2071,Z6000,Z2071,Z2071⟩,⟨(R u63 Z2805 63),Z6755,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4390 u103 103),(R Z7570 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1358,(R (R Z5369 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2246,(R (R Z6174 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3158,Z6861,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4742 u76 76),Z7712,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5515,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2386 45),(R Z6354 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3458,Z7060,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R (R Z7296 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1009,(R (R Z4969 u76 76) u100 100),Z1009,Z1009⟩,⟨(R u45 Z1873 45),(R (R (R Z5775 u56 56) u100 100) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2603 113),Z6612,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z292,(R Z4116 u76 76),(R (R Z7464 u16 16) u80 80),Z292⟩,⟨Z1203,(R (R Z5243 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u34 Z2144 34),Z6038,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2946,(R (R Z6787 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z470 14),Z4462,Z7608,(R u14 Z470 14)⟩,⟨(R u91 Z1410 91),Z5401,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u60 Z2262 60),Z6210,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6898,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4799,Z7772,(R Z774 u80 80)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5561 u103 103),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6406,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3503,(R Z7094 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R (R Z7402 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1042,(R (R Z5004 u76 76) u103 103),Z1042,Z1042⟩,⟨Z1966,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1966,Z1966⟩,⟨(R (R Z2678 u100 100) u124 124),Z6664,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z328,Z4256,(R (R Z7480 u16 16) u80 80),Z328⟩,⟨(R u93 Z1286 93),(R Z5290 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2187 u98 98),Z6074,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2991,(R Z6806 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z513,(R Z4568 u100 100),(R Z7652 u88 88),Z513⟩,⟨(R u91 Z1444 91),Z5437,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2317 109),Z6262,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3325,(R (R Z6941 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z908,Z4827,Z7799,Z908⟩,⟨(R Z1654 u88 88),(R (R Z5609 u100 100) u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2494 49),(R Z6446 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3591,Z7145,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,(R (R Z7197 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z968,(R Z4924 u76 76),Z7840,Z968⟩,⟨(R Z1791 u33 33),(R (R Z5709 u100 100) u103 103),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2524 49),Z6504,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3990,(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z190 u100 100)⟩,⟨Z1127,(R (R Z5034 u76 76) u103 103),Z1127,Z1127⟩,⟨Z2031,(R (R Z5972 u16 16) u80 80),Z2031,Z2031⟩,⟨Z2778,Z6728,Z2778,Z2778⟩⟩,⟨⟨Z365,Z4334,Z7517,Z365⟩,⟨Z1344,(R Z5332 u103 103),Z1344,Z1344⟩,⟨Z2225,Z6126,Z2225,Z2225⟩,⟨(R u60 Z3061 60),(R Z6838 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z579,(R (R Z4693 u56 56) u120 120),(R (R Z7684 u64 64) u88 88),Z579⟩,⟨(R u93 Z1496 93),(R Z5486 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6326 u16 16) u80 80),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3417,Z7009,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3735,Z7242,(R u34 (R u1 Z44 1) 34)⟩,⟨Z997,(R Z4950 u76 76),Z997,Z997⟩,⟨Z1828,(R (R Z5743 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2575,Z6586,Z2575,Z2575⟩⟩,⟨⟨(R u14 Z261 14),(R Z4070 u76 76),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u14 Z261 14)⟩,⟨Z1170,Z5217,Z1170,Z1170⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6012,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6760,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4414,(R Z7575 u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u91 Z1390 91),(R Z5376 u100 100),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u60 Z2250 60),Z6182,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3183 u61 61),Z6865,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4768,Z7716,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),(R Z5534 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6378,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3464,(R (R Z7071 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3795,(R (R Z7303 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1023,(R Z4974 u76 76),Z1023,Z1023⟩,⟨(R Z1920 u103 103),(R (R (R Z5784 u56 56) u100 100) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),Z6620,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4202,(R (R Z7468 u16 16) u80 80),(R Z297 u78 78)⟩,⟨Z1209,Z5263,Z1209,Z1209⟩,⟨(R u34 Z2156 34),Z6046,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2956,(R (R Z6791 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨(R u14 Z476 14),Z4530,Z7612,(R u14 Z476 14)⟩,⟨Z1424,Z5410,Z1424,Z1424⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6222,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6910,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4804,Z7777,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5568 u56 56) u120 120),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2472,Z6418,Z2472,Z2472⟩,⟨Z3528,(R Z7106 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z150,Z3873,(R (R Z7406 u16 16) u80 80),Z150⟩,⟨(R u93 Z1077 93),(R (R (R Z5008 u56 56) u76 76) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1975 u98 98),(R (R (R Z5833 u56 56) u103 103) u120 120),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u49 Z2682 49),Z6676,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z334,(R Z4276 u100 100),(R (R (R Z7485 u16 16) u64 64) u80 80),Z334⟩,⟨Z1307,(R (R Z5299 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2198,Z6082,Z2198,Z2198⟩,⟨(R Z2995 u124 124),Z6811,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z536 u27 27),(R Z4584 u100 100),(R Z7656 u88 88),(R Z536 u27 27)⟩,⟨(R u29 Z1470 29),(R Z5454 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z6278,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3333,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z923,(R Z4849 u100 100),Z7806,Z923⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5613 u56 56) u100 100) u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R Z6458 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3615,(R Z7151 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z972,(R (R Z4929 u76 76) u103 103),(R Z7845 u64 64),Z972⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5717 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6516,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4010 u100 100),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z195 1)⟩,⟨(R Z1143 u88 88),(R Z5042 u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2037,Z5980,Z2037,Z2037⟩,⟨(R Z2782 u120 120),(R Z6736 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4354 u56 56) u120 120),Z7536,(R Z374 u16 16)⟩,⟨Z1348,(R Z5342 u100 100),Z1348,Z1348⟩,⟨Z2236,Z6140,Z2236,Z2236⟩,⟨(R u60 Z3068 60),Z6851,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4704,(R Z7704 u64 64),(R Z586 u16 16)⟩,⟨Z1500,Z5494,Z1500,Z1500⟩,⟨(R u109 Z2360 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3433,Z7017,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z7259,(R u65 Z64 65)⟩,⟨Z1001,(R Z4957 u76 76),Z1001,Z1001⟩,⟨(R u34 Z1832 34),(R (R (R Z5757 u56 56) u100 100) u120 120),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2579 49),Z6594,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4088 u76 76),(R (R Z7456 u16 16) u80 80),(R u14 Z267 14)⟩,⟨Z1193,Z5226,Z1193,Z1193⟩,⟨(R Z2107 u33 33),Z6020,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6774,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4436,Z7583,(R u65 Z434 65)⟩,⟨(R u91 Z1395 91),Z5383,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u60 Z2254 60),Z6190,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3199,(R Z6873 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4780 u56 56) u120 120),(R Z7722 u64 64),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5543 u100 100) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z6386,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3489,(R (R Z7076 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,Z7324,(R u65 Z115 65)⟩,⟨Z1030,(R (R Z4981 u76 76) u100 100),Z1030,Z1030⟩,⟨(R u34 Z1937 34),Z5797,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2617 113),Z6632,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,(R Z4222 u103 103),(R (R Z7472 u16 16) u80 80),Z308⟩,⟨Z1218,(R Z5271 u100 100),Z1218,Z1218⟩,⟨Z2172,(R Z6054 u88 88),Z2172,Z2172⟩,⟨(R u60 Z2961 60),Z6795,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z505,Z4546,(R Z7626 u64 64),Z505⟩,⟨(R u60 Z1428 60),(R Z5421 u100 100),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2298 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z6932 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4813,Z7787,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1628 u64 64),Z5575,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2482,Z6426,Z2482,Z2482⟩,⟨Z3540,(R (R Z7117 u64 64) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z160,Z3877,(R (R (R Z7410 u16 16) u64 64) u80 80),Z160⟩,⟨Z1095,(R (R Z5015 u76 76) u100 100),Z1095,Z1095⟩,⟨Z1984,(R (R Z5848 u56 56) u120 120),Z1984,Z1984⟩,⟨(R u113 Z2714 113),Z6694,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4286,(R Z7489 u88 88),(R Z348 u103 103)⟩,⟨Z1317,(R (R Z5308 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2209,Z6092,Z2209,Z2209⟩,⟨Z2999,(R Z6817 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4606 u56 56) u120 120),(R Z7661 u88 88),(R u91 Z554 91)⟩,⟨(R u93 Z1484 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3341,Z6968,Z3341,Z3341⟩⟩,⟨⟨Z930,(R Z4859 u100 100),(R Z7814 u64 64),Z930⟩,⟨(R u34 Z1723 34),(R (R Z5621 u56 56) u120 120),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2511 113),(R Z6468 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3619,Z7163,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36642 ok36642)
