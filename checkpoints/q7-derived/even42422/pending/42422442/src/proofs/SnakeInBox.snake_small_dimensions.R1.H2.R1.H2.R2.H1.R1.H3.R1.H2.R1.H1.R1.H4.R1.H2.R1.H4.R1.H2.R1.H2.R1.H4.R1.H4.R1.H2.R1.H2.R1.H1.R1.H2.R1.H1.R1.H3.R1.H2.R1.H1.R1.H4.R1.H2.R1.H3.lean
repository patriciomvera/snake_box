import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s29905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810737552788455440) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 1630405) (lf 963886874261880910) (lf 1630405) (lf 1630405)) (node (lf 1908841) (lf 9002749773083725561864) (lf 1908841) (lf 1908841))) (node (node (lf 79790579942186610048679940) (lf 13087604776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1044936279962452104) (lf 7084360459103108497438) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 46734814781461) (lf 882790748645785614) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461493) (lf 9002839851673342902292) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 81605370723237347941498886) (lf 954868685058244672) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 1134999473396236328) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509721) (lf 16510050422) (lf 123709622509721) (lf 123709622509721)) (node (lf 3514795) (lf 130857722298476) (lf 3514795) (lf 3514795))) (node (node (lf 118208171548823) (lf 7084324422609508073488) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 7896161322331974303790) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348696) (lf 1130522267014070342) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3342663) (lf 1153056759033544792) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 1134986279256612880) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 10201186328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 101164465455116) (lf 7315497005) (lf 7315497005))) (node (node (lf 11342520453) (lf 864785697394393132) (lf 11342520453) (lf 11342520453)) (node (lf 130303739076749) (lf 9298023791147809767454) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117540287063797563540) (lf 828747553519894548) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913385) (lf 8560181045397803286550) (lf 7986913385) (lf 7986913385))) (node (node (lf 1140973581) (lf 1135019264605519939) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 112161729380396) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056413) (lf 1107975678689460260) (lf 2056413) (lf 2056413)) (node (lf 3408153) (lf 8560118002699601379364) (lf 3408153) (lf 3408153))) (node (node (lf 48932092846103) (lf 7527082309176361648144) (lf 48932092846103) (lf 48932092846103)) (node (lf 16980091053) (lf 9298023803242437673012) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 1071975468972752984) (lf 1876131) (lf 1876131)) (lf 3211609))) (node (node (node (lf 13221568645) (lf 918841536568459288) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 1134990677303214104) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871693) (lf 1130538755527983112) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449731119) (lf 118756785979406) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957195) (lf 107214061289518) (lf 1140957195) (lf 1140957195)) (node (lf 131403384971407) (lf 7895981175048344272936) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748119) (lf 10403102742) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436585662906428) (lf 134151559610406) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 7748434236364146507923) (lf 6420151563962208682000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638497305) (lf 9298077842039919706156) (lf 31339638497305) (lf 31339638497305)) (node (lf 794717) (lf 1130538757541249062) (lf 794717) (lf 794717)) (node (lf 3227941) (lf 9003056034351061729318) (lf 3227941) (lf 3227941))) (node (node (lf 828746454143238280) (lf 918813494055895056) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115624304824) (lf 116561923440716) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564549) (lf 1130534364192292972) (lf 7852564549) (lf 7852564549)) (lf 3408241))) (node (node (node (lf 2617434119) (lf 918821190502998046) (lf 2617434119) (lf 2617434119)) (node (lf 7046766601) (lf 6641602572536254922782) (lf 7046766601) (lf 7046766601)) (node (lf 1679505) (lf 1044920335097200652) (lf 1679505) (lf 1679505)) (node (lf 16577896691) (lf 9076770939857856561166) (lf 16577896691) (lf 16577896691))) (node (node (lf 774698310208405636) (lf 639011) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3020234769) (lf 9297969753449839362088) (lf 3020234769) (lf 3020234769)) (node (lf 1777753) (lf 12349300792) (lf 1777753) (lf 1777753)) (node (lf 17249042624) (lf 17181474884) (lf 17249042624) (lf 17249042624))) (node (node (lf 117110136316053) (lf 7822131135164449013776) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564861) (lf 116559910174766) (lf 1564861) (lf 1564861)) (node (lf 6510338127) (lf 1130512371275055172) (lf 6510338127) (lf 6510338127)) (node (lf 3350935) (lf 9076897063737167347768) (lf 3350935) (lf 3350935))) (node (node (lf 1288081174635470862) (lf 7895918115857467949080) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 11953940561512599404548) (lf 7896125303430559924288) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927751) (lf 81372987424776) (lf 7449927751) (lf 7449927751)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 864780748316999696) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 95667712540696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1908935) (lf 1135030259721961550) (lf 1908935) (lf 1908935)) (node (lf 128108541542568) (lf 8707610875103090622472) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9740061028098951421958) (lf 918841537642201128) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11745452171) (lf 105563719991326) (lf 11745452171) (lf 11745452171)) (node (lf 102762089264516544363790356) (lf 1062934733740933134) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513980596) (lf 108861718052886) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 96216999387271) (lf 1135012670153392192) (lf 96216999387271) (lf 96216999387271)) (node (lf 93089501971846011145191444) (lf 7084333445201925619756) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564368537) (lf 747687708499165220) (lf 14564368537) (lf 14564368537)) (node (lf 3227913) (lf 135255903092846) (lf 3227913) (lf 3227913))) (node (node (lf 711652314142883974) (lf 8264916043329066860560) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8389140541) (lf 105565196386356) (lf 8389140541) (lf 8389140541)) (node (lf 15101321433) (lf 1130533262130511942) (lf 15101321433) (lf 15101321433)) (node (lf 3490125) (lf 1153055660595642472) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409359877) (lf 878294296514854936) (lf 1409359877) (lf 1409359877)) (node (lf 10847144904496058220550) (lf 7527136356769936703512) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772246155) (lf 891797947497889800) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590605) (lf 129751768203276) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11342651529) (lf 954857689941966892) (lf 11342651529) (lf 11342651529)) (node (lf 1062944631225090188) (lf 963857187447881758) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834291348) (lf 891797948303196180) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986815033) (lf 101166076067876) (lf 7986815033) (lf 7986815033))) (node (node (lf 79724190736521) (lf 117660831105102) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460757) (lf 123156845821996) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056415) (lf 1130504672680280102) (lf 2056415) (lf 2056415)) (node (lf 3440925) (lf 9076770951952484466724) (lf 3440925) (lf 3440925))) (node (node (lf 48932092846089) (lf 105562780467216) (lf 48932092846089) (lf 48932092846089)) (node (lf 532543) (lf 954862082686828596) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 1130538760896692312) (lf 1892515) (lf 1892515)) (lf 3473755))) (node (node (node (lf 11074183301) (lf 963853888912908312) (lf 11074183301) (lf 11074183301)) (node (lf 7046766631) (lf 9298122867041077215256) (lf 7046766631) (lf 7046766631)) (node (lf 15906480269) (lf 698139315498287116) (lf 15906480269) (lf 15906480269)) (node (lf 131407344877742) (lf 135249460641806) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5167521805) (lf 1135014320159031342) (lf 5167521805) (lf 5167521805)) (node (lf 1071952929991475342) (lf 95668786282536) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164807) (lf 882790749182656534) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224653533) (lf 108863999754296) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5704425491) (lf 7526956208386795044880) (lf 5704425491) (lf 5704425491)) (node (lf 4362543129) (lf 1135001672419491884) (lf 4362543129) (lf 4362543129)) (node (lf 8389369933) (lf 891813891691561016) (lf 8389369933) (lf 8389369933)) (node (lf 3211559) (lf 1153052357631524902) (lf 3211559) (lf 3211559))) (node (node (lf 972878684850667656) (lf 1008885487811280912) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140750441906360) (lf 14227767374) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443580645) (lf 1108016360619688046) (lf 16443580645) (lf 16443580645)) (lf 3449251))) (node (node (node (lf 10134560903) (lf 954852741804097566) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402149) (lf 774706002561171486) (lf 128104447402149) (lf 128104447402149)) (node (lf 1728595) (lf 1071941932861472780) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 9076870019049658892302) (lf 16577880243) (lf 16577880243))) (node (node (lf 918828891447050372) (lf 14362894422) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 368657) (lf 117659019165736) (lf 368657) (lf 368657)) (node (lf 6510288983) (lf 13288824902) (lf 6510288983) (lf 6510288983)) (node (lf 141304157438144) (lf 135253218738246) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 954862087250813074) (lf 6420223621556246741008) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2056381) (lf 864786791201767470) (lf 2056381) (lf 2056381)) (node (lf 778327) (lf 1130531062973005892) (lf 778327) (lf 778327)) (node (lf 3522881) (lf 9076870049835984470086) (lf 3522881) (lf 3522881))) (node (node (lf 999886538786652302) (lf 92369177608216) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14295801989) (lf 963875879145553984) (lf 14295801989) (lf 14295801989)) (node (lf 6912794663) (lf 90169080578056) (lf 6912794663) (lf 6912794663)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 918841536031588368) (lf 1138823) (lf 1138823)) (node (lf 125905692598437) (lf 7895990173451506008088) (lf 125905692598437) (lf 125905692598437)) (node (lf 1908933) (lf 698136016694919176) (lf 1908933) (lf 1908933)) (node (lf 15906726059) (lf 9003056017858387312648) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731907719) (lf 1134999476013858856) (lf 9731907719) (lf 9731907719)) (node (lf 3020201997) (lf 117658348077086) (lf 3020201997) (lf 3020201997)) (node (lf 134704470319253) (lf 1107970730014720014) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023543) (lf 135249997512726) (lf 2023543) (lf 2023543))) (node (node (lf 6420178585566483398790) (lf 112155421147203) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973740197) (lf 7084360466799689891884) (lf 101716973740197) (lf 101716973740197)) (node (lf 761931) (lf 891802896575283236) (lf 761931) (lf 761931)) (node (lf 3195149) (lf 17181884534) (lf 3195149) (lf 3195149))) (node (node (lf 963857191877664902) (lf 7084333429808762830864) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 499757) (lf 117659824472116) (lf 499757) (lf 499757)) (node (lf 17248821465) (lf 1130537660177088582) (lf 17248821465) (lf 17248821465)) (node (lf 3457359) (lf 1153056760912593012) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483134469) (lf 783709901133471768) (lf 2483134469) (lf 2483134469)) (node (lf 783718705347707014) (lf 8265006119719660945432) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 51132458639373) (lf 1044920334828765192) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135037413930598572) (lf 17181016076) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9597722763) (lf 810743601377476654) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 8265105202209998159902) (lf 1433647) (lf 1433647)) (node (lf 65426915254295) (lf 1044920335634071572) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852466233) (lf 134151425392676) (lf 7852466233) (lf 7852466233))) (node (node (lf 79724123619464) (lf 963886874261880899) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 7822284272944942678060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728667) (lf 972868789379727398) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 9076870031144286797860) (lf 3359007) (lf 3359007))) (node (node (lf 84122774184073) (lf 117657408552976) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 8265105214304626065460) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 1071984265065775208) (lf 1990851) (lf 1990851)) (lf 3408225))) (node (node (node (lf 1105927) (lf 878296495940796446) (lf 1105927) (lf 1105927)) (node (lf 3825541157) (lf 6641584558137745408030) (lf 3825541157) (lf 3825541157)) (node (lf 61028197556239) (lf 738675560435449868) (lf 61028197556239) (lf 61028197556239)) (node (lf 131407344877742) (lf 7969822180245194080270) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 81000834017446539126980612) (lf 918841538447507508) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 385069) (lf 7822203205952626606120) (lf 385069) (lf 385069)) (node (lf 135804653068439) (lf 1130531059885998102) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445872513899808129212) (lf 130854232637496) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5704425477) (lf 6198817656675055681552) (lf 5704425477) (lf 5704425477)) (node (lf 101716973658265) (lf 8265105209906579554348) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101305037) (lf 1130531062167699512) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 9076770962947600744504) (lf 3326247) (lf 3326247))) (node (node (lf 1269899) (lf 6346391613663047041048) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 117661971955796) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1130538762775740532) (lf 15906676933) (lf 15906676933)) (lf 3375485))) (node (node (node (lf 11208351879) (lf 1135014319085289502) (lf 11208351879) (lf 11208351879)) (node (lf 101716168319113) (lf 6641611579735509680158) (lf 101716168319113) (lf 101716168319113)) (node (lf 16309199059) (lf 1130538755796418572) (lf 16309199059) (lf 16309199059)) (node (lf 8389566579) (lf 90169885884436) (lf 8389566579) (lf 8389566579))) (node (node (lf 43432789811215) (lf 16912769148) (lf 43432789811215) (lf 43432789811215)) (node (lf 532497) (lf 864783492666884136) (lf 532497) (lf 532497)) (node (lf 53332287332377) (lf 15570526312) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 130856380121176) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 7527028265980833103888) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 9298023799943902789678) (lf 2056383) (lf 2056383)) (node (lf 778271) (lf 1130534361507938372) (lf 778271) (lf 778271)) (node (lf 3227973) (lf 9076843038133824847960) (lf 3227973) (lf 3227973))) (node (node (lf 303139) (lf 8264898033328603856920) (lf 303139) (lf 303139)) (node (lf 47834057990151) (lf 8265096213702441074752) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 127552476479496) (lf 15638257831) (lf 15638257831)) (lf 878285499884830736)))) (node (node (node (node (lf 1204363) (lf 954870333050617872) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 7527082313574408159256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1908953) (lf 16845438984) (lf 1908953) (lf 1908953)) (node (lf 1941613) (lf 78074720927756) (lf 1941613) (lf 1941613))) (node (node (lf 84122371432581) (lf 810742501865848876) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119232770189) (lf 864777995108745246) (lf 95119232770189) (lf 95119232770189)) (node (lf 134705007206597) (lf 10403086356) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577872102) (lf 9076536757075279380502) (lf 16577872102) (lf 16577872102))) (node (node (lf 783713206245908614) (lf 963882483530252364) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702322573461) (lf 7896017206044386557996) (lf 134702322573461) (lf 134702322573461)) (node (lf 1558297154291384394) (lf 1130531060825522212) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3457297) (lf 8707610890496253411364) (lf 3457297) (lf 3457297))) (node (node (lf 31337759301653) (lf 8264925050528321617936) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559213) (lf 864790089736650804) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 140754334302278) (lf 1892581) (lf 1892581)) (lf 3539285))) (node (node (node (lf 4630814725) (lf 10939990040) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 8265060162915189489688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285601153036) (lf 1130534357481406472) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1135037413527748780) (lf 1153040261258608652) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13624270987) (lf 864786796906020910) (lf 13624270987) (lf 13624270987)) (node (lf 7449468943) (lf 94569274638376) (lf 7449468943) (lf 7449468943)) (node (lf 103367511432038939215151174) (lf 1098963531162615828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072827) (lf 118758396592166) (lf 2072827) (lf 2072827))) (node (node (lf 14161191059) (lf 1135024766928781398) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 918828887218683948) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 1062940781927301158) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 8560181054193896308774) (lf 3490079) (lf 3490079))) (node (node (lf 119309428007063) (lf 864770298527350800) (lf 119309428007063) (lf 119309428007063)) (node (lf 1581121) (lf 117660629778496) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1108013062084804712) (lf 7047258181) (lf 7047258181)) (lf 3539297))) (node (node (node (lf 4764803079) (lf 10940039198) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999397) (lf 756691604051656734) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322848423038629232654) (lf 1130511268005314572) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 893033) (lf 9076626824669780443150) (lf 893033) (lf 893033))) (node (node (lf 95117487743109) (lf 1135006073083625524) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362461201) (lf 7527082322370501181480) (lf 4362461201) (lf 4362461201)) (node (lf 9076798002144061571222) (lf 11007123492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640521278) (lf 118760409858116) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117108257235091) (lf 86871082516496) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565532782744) (lf 7822230230848925761582) (lf 105565532782744) (lf 105565532782744)) (node (lf 16980353229) (lf 1130537659237564472) (lf 16980353229) (lf 16980353229)) (node (lf 3506485) (lf 9076843020541638803512) (lf 3506485) (lf 3506485))) (node (node (lf 156136825651212) (lf 7084261376612771282968) (lf 156136825651212) (lf 156136825651212)) (node (lf 1663171) (lf 138552827412566) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 76974940848136) (lf 15369543845) (lf 15369543845)) (lf 3473789))) (node (node (node (lf 13356032135) (lf 878297596123529256) (lf 13356032135) (lf 13356032135)) (node (lf 828755251310133384) (lf 7822203200455068467230) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8929188018558074372242) (lf 10403037198) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 130851816718356) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 25840603750407) (lf 105558351282211) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308936883) (lf 8265060171711282511912) (lf 16308936883) (lf 16308936883)) (node (lf 123709622509781) (lf 15973179502) (lf 123709622509781) (lf 123709622509781)) (node (lf 3350935) (lf 130857453863016) (lf 3350935) (lf 3350935))) (node (node (lf 10256777027746147745798) (lf 9297915697060171284496) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1400987) (lf 954858784151945262) (lf 1400987) (lf 1400987)) (node (lf 123160269340830) (lf 1130538759554515012) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162439) (lf 9076870059731589120088) (lf 3162439) (lf 3162439))) (node (node (lf 1351843) (lf 94568200896536) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 9298167925027583557696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 135249057988616) (lf 16577781959) (lf 16577781959)) (lf 878294295977984016))))) (node (node (node (node (node (lf 90117) (lf 878300893047848976) (lf 90117) (lf 90117)) (node (lf 29140078370853) (lf 7895981166252251250712) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564253893) (lf 1135023662652096590) (lf 14564253893) (lf 14564253893)) (node (lf 860201) (lf 1153011673687425032) (lf 860201) (lf 860201))) (node (node (lf 9739988966106397196292) (lf 864783498371137576) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745468587) (lf 810734799580200990) (lf 11745468587) (lf 11745468587)) (node (lf 64327403610181) (lf 891797947900542990) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664330421) (lf 9002983966861419020308) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87420906365067) (lf 954870336271843392) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864357) (lf 9298113868637915480104) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384921) (lf 16846340214) (lf 14564384921) (lf 14564384921)) (node (lf 3547567) (lf 134156257230956) (lf 3547567) (lf 3547567))) (node (node (lf 118207768879239) (lf 7527046280379342618640) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575925) (lf 8265105211006091182126) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818524) (lf 1044943975603830854) (lf 193520556818524) (lf 193520556818524)) (node (lf 3375437) (lf 8781713156148537688168) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7158066364012550996100) (lf 1135014318145765392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 828747552714588168) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 107761535320076) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 92919001391241) (lf 918828892922937388) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304812884109) (lf 7896125284738862252062) (lf 130304812884109) (lf 130304812884109)) (node (lf 9003002018649834406036) (lf 1130504671472320532) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913369) (lf 8560262110191096102934) (lf 7986913369) (lf 7986913369))) (node (node (lf 1140973577) (lf 1135019269370642508) (lf 1140973577) (lf 1140973577)) (node (lf 134702591025317) (lf 11543363628) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810587) (lf 1130538757407031332) (lf 1810587) (lf 1810587)) (node (lf 3424537) (lf 8707691955289546227748) (lf 3424537) (lf 3424537))) (node (node (lf 31337759285257) (lf 810727102998806544) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 7822338320538517733428) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1130534362850115672) (lf 1925351) (lf 1925351)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 107212584894488) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 7896161310237346398232) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906480325) (lf 140747891343368) (lf 15906480325) (lf 15906480325)) (node (lf 7449927759) (lf 129751902421006) (lf 7449927759) (lf 7449927759))) (node (node (lf 3020005387) (lf 954870335063883822) (lf 3020005387) (lf 3020005387)) (node (lf 131403384938639) (lf 8264916056523206393896) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881943) (lf 16845553686) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436585126035516) (lf 135251071254566) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1220629) (lf 6641512492847125954576) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 954857684640317484) (lf 3825639465) (lf 3825639465)) (node (lf 6241820749) (lf 140748629696550) (lf 6241820749) (lf 6241820749)) (node (lf 3309861) (lf 1153049059096592422) (lf 3309861) (lf 3309861))) (node (node (lf 972861642219094152) (lf 8265060158517142978576) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1153027620231151800) (lf 117661435084876) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 1130537662727225452) (lf 7852564517) (lf 7852564517)) (lf 3482023))) (node (node (node (lf 4764917767) (lf 918841536971112478) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999369) (lf 94568603549726) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101173905) (lf 1130531059214909452) (lf 15101173905) (lf 15101173905)) (node (lf 16443662547) (lf 8781695092272004923406) (lf 16443662547) (lf 16443662547))) (node (node (lf 918813498284261508) (lf 1597518) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 368681) (lf 105564391079976) (lf 368681) (lf 368681)) (node (lf 53332287348821) (lf 16845832248) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304157438144) (lf 118760544075846) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 117110136283269) (lf 8264852992934283558928) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548467) (lf 117659421818926) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 972885282054144068) (lf 794719) (lf 794719)) (node (lf 3375425) (lf 9076870048736472842308) (lf 3375425) (lf 3375425))) (node (node (lf 105014031999119) (lf 8264852997332330070040) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940565910645915652) (lf 8265060184905422045248) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927719) (lf 82472499068936) (lf 7449927719) (lf 7449927719)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 864770297789153296) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 7084333434206809341976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630345) (lf 8265105231896812109908) (lf 1630345) (lf 1630345)) (node (lf 7449976939) (lf 9002758780282980319240) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740061028098951421956) (lf 954870334661230632) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 15772016811) (lf 112160789856286) (lf 15772016811) (lf 15772016811)) (node (lf 102762974726248130400632852) (lf 1071941932995690510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513849524) (lf 118757322850326) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 96217938927759) (lf 1135012667535679552) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593337380) (lf 7822203208151649861676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272217) (lf 1130494776941264932) (lf 15101272217) (lf 15101272217)) (node (lf 3293449) (lf 17181818990) (lf 3293449) (lf 3293449))) (node (node (lf 7895918115861830975622) (lf 9297933711458680799248) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074925) (lf 112162266251316) (lf 4094074925) (lf 4094074925)) (node (lf 17248821471) (lf 1071965573368102982) (lf 17248821471) (lf 17248821471)) (node (lf 3539277) (lf 1153056760107286632) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2483101701) (lf 774702701744513048) (lf 2483101701) (lf 2483101701)) (node (lf 96218610196615) (lf 864774696573861912) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053954476615417994) (lf 1130512367248523272) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590573) (lf 130851279847436) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6198790635083801870468) (lf 954870334929666092) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062952877763674252) (lf 1008893184392675358) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761367) (lf 1130512368053829652) (lf 1761367) (lf 1761367)) (node (lf 7986683961) (lf 118758262374436) (lf 7986683961) (lf 7986683961))) (node (node (lf 9731956877) (lf 123158389325902) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 138550008840236) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 882796796832153638) (lf 1826971) (lf 1826971)) (node (lf 3473693) (lf 8707908128071660404772) (lf 3473693) (lf 3473693))) (node (node (lf 10330573028832560988180) (lf 112159850332176) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228243487) (lf 963869282075787316) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 140754334449752) (lf 1990891) (lf 1990891)) (lf 3539291))) (node (node (node (lf 13221666949) (lf 1134996726496591896) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 9298167903037351002136) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886822541) (lf 698140415009931276) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 17181032462) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3020005381) (lf 12080930868) (lf 3020005381) (lf 3020005381)) (node (lf 1071961176664260750) (lf 7084333443002902364200) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211661586583) (lf 1130511268676403222) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527069) (lf 118759604551736) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3556974613) (lf 684626313432203280) (lf 3556974613) (lf 3556974613)) (node (lf 3825541145) (lf 7896161321232462676012) (lf 3825541145) (lf 3825541145)) (node (lf 761933) (lf 1130512370469748792) (lf 761933) (lf 761933)) (node (lf 3227943) (lf 8560262128882793775160) (lf 3227943) (lf 3227943))) (node (node (lf 972878684850651272) (lf 1134986279256702992) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1597507) (lf 14362001486) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 1130538762373087342) (lf 15638241477) (lf 15638241477)) (lf 3539321))) (node (node (node (lf 11208302727) (lf 954870333990141982) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335497) (lf 7822194193255813709854) (lf 101716168335497) (lf 101716168335497)) (node (lf 5839167571) (lf 1098963530625744908) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 1153052356020912142) (lf 16309182643) (lf 16309182643))) (node (node (lf 918828891648401540) (lf 15033720928) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362412049) (lf 123156577386536) (lf 4362412049) (lf 4362412049)) (node (lf 53332287348761) (lf 16845946950) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 17181491270) (lf 3162371) (lf 3162371))) (node (node (lf 7822230218758660702340) (lf 6641584550441164013584) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564851) (lf 7822284274044454305838) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 1062957274601717828) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 8707908156658962727000) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459926) (lf 7084306412609045069848) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289221) (lf 1008911876090347584) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 91268592222216) (lf 16040927463) (lf 16040927463)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 79170072240144) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 9297942723055982067736) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613961) (lf 698139315229851656) (lf 1613961) (lf 1613961)) (node (lf 16040943819) (lf 1153049057083326472) (lf 16040943819) (lf 16040943819))) (node (node (lf 92919001325703) (lf 783720904101576748) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315234853) (lf 123155906297886) (lf 7315234853) (lf 7315234853)) (node (lf 134704738771141) (lf 140747891392526) (lf 134704738771141) (lf 134704738771141)) (node (lf 974935) (lf 17181098006) (lf 974935) (lf 974935))) (node (node (lf 711647915559436422) (lf 112163272900684) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101716973740181) (lf 7527082324569524437036) (lf 101716973740181) (lf 101716973740181)) (node (lf 778323) (lf 1130512369127571492) (lf 778323) (lf 778323)) (node (lf 3244301) (lf 6789149506826970382372) (lf 3244301) (lf 3244301))) (node (node (lf 963857191810515078) (lf 7527055287578597376016) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107757) (lf 123157382692916) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942040) (lf 1107994370387132486) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342675))) (node (node (node (lf 4630618117) (lf 878297595049787416) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583082487970) (lf 9298023787849274884120) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 59928551661581) (lf 1130531058946473992) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 9002749775282748817420) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11476770955) (lf 878300895061114926) (lf 11476770955) (lf 11476770955)) (node (lf 3154468903) (lf 9298167906335885885470) (lf 3154468903) (lf 3154468903)) (node (lf 65426781003847) (lf 1130531059751780372) (lf 65426781003847) (lf 65426781003847)) (node (lf 7047159865) (lf 135250937036836) (lf 7047159865) (lf 7047159865))) (node (node (lf 1543675923) (lf 963886881576763476) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 7896071249239915102252) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 1130522264866586662) (lf 2056395) (lf 2056395)) (node (lf 3408159) (lf 1153055656032239652) (lf 3408159) (lf 3408159))) (node (node (lf 101715094462613) (lf 123154966773776) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575583) (lf 112163071557696) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 1130534363923857512) (lf 1990819) (lf 1990819)) (lf 3440993))) (node (node (node (lf 1006706695) (lf 783715955963707422) (lf 1006706695) (lf 1006706695)) (node (lf 2751766537) (lf 92369580261406) (lf 2751766537) (lf 2751766537)) (node (lf 52232104501263) (lf 747682759690207244) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449976937) (lf 8560117990604973473806) (lf 7449976937) (lf 7449976937))) (node (node (lf 95117487743115) (lf 954862087988478004) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362461225) (lf 7895990182247599030312) (lf 4362461225) (lf 4362461225)) (node (lf 135804116066455) (lf 1071941933532561430) (lf 135804116066455) (lf 135804116066455)) (node (lf 9335178535360133824700) (lf 134152767569976) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5704687637) (lf 6346391609265000529936) (lf 5704687637) (lf 5704687637)) (node (lf 106115288604825) (lf 9298167914032467279916) (lf 106115288604825) (lf 106115288604825)) (node (lf 16980386013) (lf 1130533261190987832) (lf 16980386013) (lf 16980386013)) (node (lf 3244337) (lf 8707908139066776682552) (lf 3244337) (lf 3244337))) (node (node (lf 156134677839884) (lf 6420178589958019465240) (lf 156134677839884) (lf 156134677839884)) (node (lf 680003) (lf 123159530176596) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 140754334679156) (lf 15906676901) (lf 15906676901)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 774711505823563816) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160357) (lf 95668115193886) (lf 128105521160357) (lf 128105521160357)) (node (lf 14295916691) (lf 140747891376140) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 101165002326036) (lf 8389566549) (lf 8389566549))) (node (node (lf 43433863553039) (lf 16913031292) (lf 43433863553039) (lf 43433863553039)) (node (lf 11215908652483279650832) (lf 8265006128515753967656) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 5973385241) (lf 16846225512) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 134154915053656) (lf 3227907) (lf 3227907))) (node (node (lf 47830836387863) (lf 756683907470262288) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466539) (lf 918829986730311726) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 1098986071620747332) (lf 15101321431) (lf 15101321431)) (node (lf 3260741) (lf 1153049062452035672) (lf 3260741) (lf 3260741))) (node (node (lf 319523) (lf 9297915701458217795608) (lf 319523) (lf 319523)) (node (lf 12027664488512300269574) (lf 9298113881832055013440) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577847527) (lf 129751499767816) (lf 16577847527) (lf 16577847527)) (lf 711647910458277904)))) (node (node (node (node (lf 1335435) (lf 963877532305375248) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 810731501045317656) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1777801) (lf 738675560167014408) (lf 1777801) (lf 1777801)) (node (lf 68726792478765) (lf 81373255860236) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731907717) (lf 878300894926897196) (lf 9731907717) (lf 9731907717)) (node (lf 130303739125925) (lf 7822284265248361283614) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510330671253) (lf 16845537300) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577872086) (lf 7305658333195195957270) (lf 16577872086) (lf 16577872086))) (node (node (lf 783713206178758790) (lf 1008918477656555596) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447589) (lf 8264952087519248678956) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827037) (lf 1062939682415673380) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 9002758795676143108132) (lf 3277077) (lf 3277077))) (node (node (lf 48929945346069) (lf 9297942718657935556624) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980123837) (lf 7822284277342989189172) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 1044953871208480856) (lf 1925349) (lf 1925349)) (lf 3359063))) (node (node (node (lf 9463472261) (lf 13087473688) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 9298077831044803428376) (lf 1384489) (lf 1384489)) (node (lf 13758980293) (lf 1098963530357309448) (lf 13758980293) (lf 13758980293)) (node (lf 1957999) (lf 8707908114877520871436) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 918829992434565166) (lf 13624500363) (lf 13624500363)) (node (lf 61026049777679) (lf 7084324435803647606824) (lf 61026049777679) (lf 61026049777679)) (node (lf 103366625961301253300994070) (lf 1130537656821645332) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056435) (lf 127554489745446) (lf 2056435) (lf 2056435))) (node (node (lf 12013723795) (lf 5829855753602429288464) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 7822338316140471222316) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321749) (lf 1071947981182058534) (lf 6510321749) (lf 6510321749)) (node (lf 3522847) (lf 9076689888258703278118) (lf 3522847) (lf 3522847))) (node (node (lf 101715094446217) (lf 7822284257551779889168) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047702584) (lf 123158187999296) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 1130538761970434152) (lf 7047258149) (lf 7047258149)) (lf 3162467))) (node (node (node (lf 1543626759) (lf 13087522846) (lf 1543626759) (lf 1543626759)) (node (lf 57727112224777) (lf 7822176178857304195102) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879339945998) (lf 891797947766325260) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 202317522370664) (lf 8560262105793049591822) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 112709673787525) (lf 12886237248) (lf 112709673787525) (lf 112709673787525)) (node (lf 532527) (lf 810740297138339880) (lf 532527) (lf 532527)) (node (lf 9076770979996205891734) (lf 16845668388) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014103650366) (lf 129755526299716) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 117110136283283) (lf 7084261372214724771856) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 105564793733166) (lf 516157) (lf 516157)) (node (lf 1135030266232471756) (lf 1130538758749208632) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3522869) (lf 8781713129760258621496) (lf 3522869) (lf 3522869))) (node (node (lf 1279072875734794252) (lf 7526983234382605828120) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1728707) (lf 138553498501216) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 78074452492296) (lf 1892455) (lf 1892455)) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 810740302842593320) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468516) (lf 7895990176750040891422) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1744981) (lf 738675560569667598) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 134150351650836) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 43432789794823) (lf 105564055650368) (lf 43432789794823) (lf 43432789794823)) (node (lf 1089970077883973778) (lf 9298077839840896450600) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14564384981) (lf 16846274670) (lf 14564384981) (lf 14564384981)) (node (lf 3416479) (lf 134155988795496) (lf 3416479) (lf 3416479))) (node (node (lf 87421443301523) (lf 6420241635954756255760) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056363) (lf 963865983540903982) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 140750642962500) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 1153052360986968152) (lf 3211591) (lf 3211591))) (node (node (lf 1368227) (lf 7084324427007554584600) (lf 1368227) (lf 1368227)) (node (lf 15503909063) (lf 954875276826361932) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 17180983304) (lf 16577781927) (lf 16577781927)) (lf 774708755769425936))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9663963152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 9297933715856727310360) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277897) (lf 1008923970718318670) (lf 13356277897) (lf 13356277897)) (node (lf 15638257833) (lf 7305658325498614562824) (lf 15638257833) (lf 15638257833))) (node (node (lf 9740061023700435124228) (lf 878307491728326696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11611234443) (lf 7822230222052832739358) (lf 11611234443) (lf 11611234443)) (node (lf 48933972254741) (lf 972862741193359374) (lf 48933972254741) (lf 48933972254741)) (node (lf 134705544077493) (lf 1153055654958497812) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 96216999387275) (lf 1008911880586788928) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864341) (lf 6641611587432091074604) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272277) (lf 2097307) (lf 15101272277) (lf 15101272277)) (node (lf 3178761) (lf 135255768875116) (lf 3178761) (lf 3178761))) (node (node (lf 118208171532435) (lf 774698305979777040) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 9298122879135705120814) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818520) (lf 1130531063107223622) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391821) (lf 9076870068527682142312) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1089541) (lf 734173610880778264) (lf 1089541) (lf 1089541)) (node (lf 10847144907794660253730) (lf 123155503644696) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15772262603) (lf 1130504670667014152) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 118756651761676) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268844169) (lf 918841537910636588) (lf 10268844169) (lf 10268844169)) (node (lf 846771849111306380) (lf 9298077834343338311710) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9002984002601856041108) (lf 882790749048438804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913337) (lf 9076843001849941131286) (lf 7986913337) (lf 7986913337))) (node (node (lf 1140957193) (lf 116561319460942) (lf 1140957193) (lf 1140957193)) (node (lf 134702591025301) (lf 116559775957036) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827027) (lf 140748495478820) (lf 1827027) (lf 1827027)) (node (lf 3375389) (lf 7969885242734605287460) (lf 3375389) (lf 3375389))) (node (node (lf 48929945329673) (lf 7822230214356251344912) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592303) (lf 7896125296833490157620) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1098997066737025112) (lf 1990887) (lf 1990887)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 954852741401444376) (lf 11074117765) (lf 11074117765)) (node (lf 3825541159) (lf 9298113859841822457880) (lf 3825541159) (lf 3825541159)) (node (lf 13758931085) (lf 140754333794312) (lf 13758931085) (lf 13758931085)) (node (lf 7449731119) (lf 130851414065166) (lf 7449731119) (lf 7449731119))) (node (node (lf 5167489035) (lf 1008901980485435427) (lf 5167489035) (lf 5167489035)) (node (lf 855780147877691534) (lf 9297933724652820332584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 738675561106538518) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088509751603462204) (lf 17181229094) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1677893651) (lf 83572547584016) (lf 1677893651) (lf 1677893651)) (node (lf 3825639449) (lf 963864884029276204) (lf 3825639449) (lf 3825639449)) (node (lf 8389369941) (lf 140754334040102) (lf 8389369941) (lf 8389369941)) (node (lf 3326245) (lf 9003083055948826001446) (lf 3326245) (lf 3326245))) (node (node (lf 972878684850667668) (lf 9298077826646756917264) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140750441922748) (lf 123158993305676) (lf 140750441922748) (lf 140750441922748)) (node (lf 6778560549) (lf 1099009161364930670) (lf 6778560549) (lf 6778560549)) (lf 3252619))) (node (node (node (lf 4765048839) (lf 86866653634590) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335525) (lf 7084324430306089467934) (lf 101716168335525) (lf 101716168335525)) (node (lf 1843345) (lf 1062934733606715404) (lf 1843345) (lf 1843345)) (node (lf 16443662515) (lf 9076842997451894620174) (lf 16443662515) (lf 16443662515))) (node (node (lf 7527046280383705464964) (lf 14228414548) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362444817) (lf 112161460944936) (lf 4362444817) (lf 4362444817)) (node (lf 5973401685) (lf 13154607172) (lf 5973401685) (lf 5973401685)) (node (lf 141304157438144) (lf 127556637229126) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 810731505810817156) (lf 9297870661063897497616) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548459) (lf 123156980039726) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 1130522266879852612) (lf 6510338079) (lf 6510338079)) (node (lf 3408193) (lf 8560262136579375169606) (lf 3408193) (lf 3408193))) (node (node (lf 122606218043535) (lf 6346436649659320827928) (lf 122606218043535) (lf 122606218043535)) (node (lf 97926681115943859833552900) (lf 9298077853035035983936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 6124994647185017716744) (lf 7986798663) (lf 7986798663)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 878307490117713936) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 7527055291976643887128) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638143175) (lf 9298167937122211463254) (lf 15638143175) (lf 15638143175)) (node (lf 16040960235) (lf 1153012773199069192) (lf 16040960235) (lf 16040960235))) (node (node (lf 84122371432583) (lf 963877533915988008) (lf 84122371432583) (lf 84122371432583)) (node (lf 15771984011) (lf 10603839518) (lf 15771984011) (lf 15771984011)) (node (lf 134704470319301) (lf 1130534357884059662) (lf 134704470319301) (lf 134704470319301)) (node (lf 1103514964915290292) (lf 127553416003606) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 96217938911371) (lf 1135014321366990912) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 8264925065921484406828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008925627905638552) (lf 828752501791981604) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3326217) (lf 135256305746036) (lf 3326217) (lf 3326217))) (node (node (lf 963857191877664914) (lf 6641611572038928285712) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 499765) (lf 12080234548) (lf 499765) (lf 499765)) (node (lf 15101305049) (lf 1130534361642156102) (lf 15101305049) (lf 15101305049)) (node (lf 3359055) (lf 1153052362329145452) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630585349) (lf 774708756306296856) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 7822284261949826400280) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 972862740790706184) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 134149814779916) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1006739467) (lf 1135001675037114412) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 1134993975838097438) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426915254343) (lf 972862741596012564) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852597337) (lf 127554355527716) (lf 7852597337) (lf 7852597337))) (node (node (lf 9731956873) (lf 138546787237955) (lf 9731956873) (lf 9731956873)) (node (lf 6936804533563976614036) (lf 7527136367765052981292) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728715) (lf 891803996086911014) (lf 1728715) (lf 1728715)) (node (lf 3490077) (lf 9003056033251550101540) (lf 3490077) (lf 3490077))) (node (node (lf 10330573028832560988168) (lf 9664315408) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516143) (lf 1135006070466002996) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1062977065811017832) (lf 1925315) (lf 1925315)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 1135014318682636312) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 6346436652957855711262) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854107422429315212) (lf 10403020812) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040935598) (lf 6125057700878335901710) (lf 16040935598) (lf 16040935598))) (node (node (lf 5167489029) (lf 864790095440904244) (lf 5167489029) (lf 5167489029)) (node (lf 1071961176664227982) (lf 7527055300772736909352) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164759) (lf 891797948437413910) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345131196) (lf 127555697705016) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5704458261) (lf 7822104113566684741648) (lf 5704458261) (lf 5704458261)) (node (lf 106115288703145) (lf 8265096202707324796972) (lf 106115288703145) (lf 106115288703145)) (node (lf 1024093) (lf 1130522266074546232) (lf 1024093) (lf 1024093)) (node (lf 3260711) (lf 8707836081472738623544) (lf 3260711) (lf 3260711))) (node (node (lf 1302683) (lf 9298113855443775946768) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 15033172046) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 140753461534830) (lf 15638241445) (lf 15638241445)) (lf 3187075))) (node (node (node (lf 13355786375) (lf 1134996726899245086) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160359) (lf 7895981169550786134046) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438002440724053245970) (lf 1130537656284774412) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 9076897040647423164430) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (node (lf 532521) (lf 138549740404776) (lf 532521) (lf 532521)) (node (lf 5973401625) (lf 14496784472) (lf 5973401625) (lf 5973401625)) (node (lf 3187075) (lf 127557845188696) (lf 3187075) (lf 3187075))) (node (node (lf 954862087049461892) (lf 92368640737296) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 7896071250339426730030) (lf 1564843) (lf 1564843)) (node (lf 778319) (lf 1130533261996294212) (lf 778319) (lf 778319)) (node (lf 3178821) (lf 8781695132953935151192) (lf 3178821) (lf 3178821))) (node (node (lf 999903581552459918) (lf 756688305516773400) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670172895966150788) (lf 1135012667535769664) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 101164197019656) (lf 16577798375) (lf 16577798375)) (lf 112163272884259)))) (node (node (node (node (lf 1335431) (lf 107212048023568) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 98966247473176) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638143173) (lf 698140414741495816) (lf 15638143173) (lf 15638143173)) (node (lf 15772246187) (lf 9003083039456151584776) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268778631) (lf 878297596391964716) (lf 10268778631) (lf 10268778631)) (node (lf 7315234829) (lf 138549069316126) (lf 7315234829) (lf 7315234829)) (node (lf 119311307415701) (lf 698140415546802196) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 7305649325995941199894) (lf 7986798679) (lf 7986798679))) (node (node (lf 783705509597364358) (lf 954875282128011340) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025331) (lf 810742496161595436) (lf 134702591025331) (lf 134702591025331)) (node (lf 778315) (lf 972867689868099620) (lf 778315) (lf 778315)) (node (lf 3162383) (lf 7969741127546529169444) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 783705505234534416) (lf 1253401) (lf 1253401)) (node (lf 1024061) (lf 138550545711156) (lf 1024061) (lf 1024061)) (node (lf 843877) (lf 1130538759688732742) (lf 843877) (lf 843877)) (lf 3391829))) (node (node (node (lf 2483200005) (lf 810737553325326360) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 918817892102406168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124504285601153092) (lf 1062934733338279944) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135037413930401964) (lf 8707691942095406694412) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13624254603) (lf 11678277678) (lf 13624254603) (lf 13624254603)) (node (lf 3154436111) (lf 6420241649148895789096) (lf 3154436111) (lf 3154436111)) (node (lf 65426781003799) (lf 1071941933398343700) (lf 65426781003799) (lf 65426781003799)) (node (lf 1693418338057388088) (lf 17181212708) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10134659219) (lf 1008922877850550356) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 8265006130714777223212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 1044926383417786406) (lf 1663131) (lf 1663131)) (node (lf 3440927) (lf 8560118003799113007142) (lf 3440927) (lf 3440927))) (node (node (lf 119307280507029) (lf 138548129792016) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819226783) (lf 12885540928) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 1099005862830047336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490145))) (node (node (node (lf 1543577607) (lf 878297595452440606) (lf 1543577607) (lf 1543577607)) (node (lf 7046766629) (lf 7084306415907579953182) (lf 7046766629) (lf 7046766629)) (node (lf 61028197523471) (lf 828747552983023628) (lf 61028197523471) (lf 61028197523471)) (node (lf 909421) (lf 8781478919489890746382) (lf 909421) (lf 909421))) (node (node (lf 112709673787531) (lf 963877534721294388) (lf 112709673787531) (lf 112709673787531)) (node (lf 3154452497) (lf 8264925063722461151272) (lf 3154452497) (lf 3154452497)) (node (lf 9076798002144061571270) (lf 1098963531296833558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640652382) (lf 135252279214136) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 83418980840614172431630340) (lf 6420178585559972954128) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532881048) (lf 7084360467899201519662) (lf 105565532881048) (lf 105565532881048)) (node (lf 14832804045) (lf 1071957876786708536) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 8781695115361749106744) (lf 3391797) (lf 3391797))) (node (node (lf 156136825323532) (lf 6641539518842936737816) (lf 156136825323532) (lf 156136825323532)) (node (lf 1614019) (lf 138552693194836) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 140753998405750) (lf 16443547845) (lf 16443547845)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 878296496611885096) (lf 11208417415) (lf 11208417415)) (node (lf 128104447385737) (lf 7084333437505344225310) (lf 128104447385737) (lf 128104447385737)) (node (lf 16309215443) (lf 698139315632504846) (lf 16309215443) (lf 16309215443)) (node (lf 8389566517) (lf 118757188632596) (lf 8389566517) (lf 8389566517))) (node (node (lf 25840603750411) (lf 918839882200670272) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 7822338313941447966760) (lf 1466419) (lf 1466419)) (node (lf 6510288921) (lf 15838961772) (lf 6510288921) (lf 6510288921)) (node (lf 3260675) (lf 135254426697816) (lf 3260675) (lf 3260675))) (node (node (lf 47830433718279) (lf 7822176171160722800656) (lf 47830433718279) (lf 47830433718279)) (node (lf 1466523) (lf 7822338317239982850094) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 1130537660042870852) (lf 15101321375) (lf 15101321375)) (node (lf 3293509) (lf 8781713147352444665944) (lf 3293509) (lf 3293509))) (node (node (lf 352291) (lf 6420241640352802766872) (lf 352291) (lf 352291)) (node (lf 12027736546106338197510) (lf 8265105220901695832128) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911047) (lf 130851011411976) (lf 16040911047) (lf 16040911047)) (lf 878288798419763216)))) (node (node (node (node (lf 1597579) (lf 1008913528579162128) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 105563317338136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1908873) (lf 1130493675550572552) (lf 1908873) (lf 1908873)) (node (lf 8389501005) (lf 8707529812508821061644) (lf 8389501005) (lf 8389501005))) (node (node (lf 92919001325701) (lf 11543085091) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739125901) (lf 7896071241543333707806) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704470204565) (lf 738675560972320788) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259798) (lf 9076545764274534137878) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1187857) (lf 1008918479804039244) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 9297969755648862617644) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810643) (lf 1071946881670430756) (lf 1810643) (lf 1810643)) (node (lf 3211543) (lf 9076545771971115532324) (lf 3211543) (lf 3211543))) (node (node (lf 31337759301641) (lf 98965710602256) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 7896071253637961613364) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 1130531064315183192) (lf 1990885) (lf 1990885)) (lf 3408215))) (node (node (node (lf 10000343173) (lf 864780748853870616) (lf 10000343173) (lf 10000343173)) (node (lf 2751782949) (lf 954846689524039704) (lf 2751782949) (lf 2751782949)) (node (lf 15906480331) (lf 1130537656016338952) (lf 15906480331) (lf 15906480331)) (node (lf 909391) (lf 9003074034455920082956) (lf 909391) (lf 909391))) (node (node (lf 7453250302387237781643) (lf 918841538044854318) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 7527046293573482151976) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 1130538756333289492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 129753513033766) (lf 2056427) (lf 2056427))) (node (node (lf 14161207443) (lf 6198790635077291409424) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542169) (lf 7896125292435443646508) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321741) (lf 1098969578946330662) (lf 6510321741) (lf 6510321741)) (node (lf 3178789) (lf 8560262118987189125158) (lf 3178789) (lf 3178789))) (node (node (lf 119309428007061) (lf 8265006115321614434320) (lf 119309428007061) (lf 119309428007061)) (node (lf 141300197744825) (lf 138551351017536) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693637) (lf 140754334580840) (lf 7315693637) (lf 7315693637)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 864780749256523806) (lf 2617368583) (lf 2617368583)) (node (lf 3825541129) (lf 8264898036627138740254) (lf 3825541129) (lf 3825541129)) (node (lf 12322920488879339913230) (lf 1130512367516958732) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986913395) (lf 8781623034677966864398) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552868493) (lf 13087801408) (lf 112711552868493) (lf 112711552868493)) (node (lf 385041) (lf 7822230227550390878248) (lf 385041) (lf 385041)) (node (lf 9076798002144061472918) (lf 11141341222) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224555201) (lf 130855037943876) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 99516071190661) (lf 7526983229984559317008) (lf 99516071190661) (lf 99516071190661)) (node (lf 516147) (lf 112161863598126) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 140754334187576) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 9003074058645175894072) (lf 3359035) (lf 3359035))) (node (node (lf 1302559) (lf 711652309242986520) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 918839882334961728) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 6051171642093026263048) (lf 7047274567) (lf 7047274567)) (lf 3539325))) (node (node (node (lf 1122313) (lf 11274616867) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 9297942726354516951070) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933972369477) (lf 747682759824424974) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664576181) (lf 135249863294996) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 43433863667727) (lf 105558351306816) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 954855485617061928) (lf 1482805) (lf 1482805)) (node (lf 119311441764505) (lf 16375832692) (lf 119311441764505) (lf 119311441764505)) (node (lf 3449251) (lf 135255500439656) (lf 3449251) (lf 3449251))) (node (node (lf 118207768879251) (lf 6641602564839673528336) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056347) (lf 1008901980485697582) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348696) (lf 140754334285892) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227975) (lf 9076897081329353392216) (lf 3227975) (lf 3227975))) (node (node (lf 1400995) (lf 7527046284777389129752) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 9298113888429124780108) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 7969732104954111623176) (lf 15503777959) (lf 15503777959)) (lf 878296495001272336))))) (node (node (node (node (node (lf 1106053) (lf 10939924496) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 6641611576436974796824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1777863) (lf 1135024762163740750) (lf 1777863) (lf 1777863)) (node (lf 15638241449) (lf 7969741112153366380552) (lf 15638241449) (lf 15638241449))) (node (node (lf 9740061028098481635332) (lf 918826693899681832) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15772000427) (lf 9297969747952281223198) (lf 15772000427) (lf 15772000427)) (node (lf 64327135043605) (lf 1044920335231418382) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980628) (lf 101165136543766) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 87420906365063) (lf 1008913531800387648) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987297813) (lf 95669054717996) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622493337) (lf 2097403) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211529) (lf 17181802604) (lf 3211529) (lf 3211529))) (node (node (lf 118208171532423) (lf 7822194185559232315408) (lf 118208171532423) (lf 118208171532423)) (node (lf 532541) (lf 9298167915131978907694) (lf 532541) (lf 532541)) (node (lf 193520556802136) (lf 1062958374113345606) (lf 193520556802136) (lf 193520556802136)) (node (lf 3457357) (lf 9076897090125446414440) (lf 3457357) (lf 3457357)))) (node (node (node (lf 872488965) (lf 756694357796782104) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 138548666662936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 882790748243132424) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 127552744914956) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11342585993) (lf 107213927071788) (lf 11342585993) (lf 11342585993)) (node (lf 1062952877763674276) (lf 954849988058923038) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002017000365523092) (lf 1130511268542185492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986815065) (lf 91270471270436) (lf 7986815065) (lf 7986815065))) (node (node (lf 1224988445433233416) (lf 117653516173379) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702859460773) (lf 117659287601196) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827019) (lf 828753601303609382) (lf 1827019) (lf 1827019)) (node (lf 3391773) (lf 9076689887159191650340) (lf 3391773) (lf 3391773))) (node (node (lf 48932092846101) (lf 9297969740255699828752) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592287) (lf 9298077846437966217268) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 1130537661385048152) (lf 1892547) (lf 1892547)) (lf 3440987))) (node (node (node (lf 13221601413) (lf 954870333587488792) (lf 13221601413) (lf 13221601413)) (node (lf 2751782921) (lf 8265105198911463276568) (lf 2751782921) (lf 2751782921)) (node (lf 15906611405) (lf 698136016963354636) (lf 15906611405) (lf 15906611405)) (node (lf 16040935654) (lf 134149948997646) (lf 16040935654) (lf 16040935654))) (node (node (lf 3020038157) (lf 1135002774548742190) (lf 3020038157) (lf 3020038157)) (node (lf 1071961176664260774) (lf 6641611585233067819048) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415255) (lf 747682760361295894) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224719085) (lf 107764488110136) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3556941843) (lf 7084234350616960499728) (lf 3556941843) (lf 3556941843)) (node (lf 4362543145) (lf 1008900880974069804) (lf 4362543145) (lf 4362543145)) (node (lf 761941) (lf 882806692436803640) (lf 761941) (lf 761941)) (node (lf 3162407) (lf 9076870032243798425638) (lf 3162407) (lf 3162407))) (node (node (lf 7969822186296669536392) (lf 954842291477528592) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140750441922744) (lf 138552156323916) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906709733) (lf 1130537662861443182) (lf 15906709733) (lf 15906709733)) (lf 3424633))) (node (node (node (lf 9597689991) (lf 107212987547678) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 7527046288075924013086) (lf 92919941079177) (lf 92919941079177)) (node (lf 15034056848) (lf 1130533258238197772) (lf 15034056848) (lf 15034056848)) (node (lf 16577880275) (lf 9003083042754686468110) (lf 16577880275) (lf 16577880275))) (node (node (lf 918828891648401546) (lf 14362632278) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 532525) (lf 116559507521576) (lf 532525) (lf 532525)) (node (lf 48934106603545) (lf 16845930564) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248813248) (lf 130855172161606) (lf 17248813248) (lf 17248813248))) (node (node (lf 954846693886673028) (lf 6346436645261274316816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1548443) (lf 7527136368864564609070) (lf 1548443) (lf 1548443)) (node (lf 6376054863) (lf 1044942876092203076) (lf 6376054863) (lf 6376054863)) (node (lf 3506497) (lf 9076843028238220197958) (lf 3506497) (lf 3506497))) (node (node (lf 855771350710796430) (lf 6641584554839210524696) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14295867589) (lf 954868679756595264) (lf 14295867589) (lf 14295867589)) (node (lf 7986798631) (lf 7305586267904576503816) (lf 7986798631) (lf 7986798631)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 918813493921603600) (lf 1597573) (lf 1597573)) (node (lf 95119098552453) (lf 783709903281045528) (lf 95119098552453) (lf 95119098552453)) (node (lf 1777861) (lf 698134917183275016) (lf 1777861) (lf 1777861)) (node (lf 15906726091) (lf 8707691939896383438856) (lf 15906726091) (lf 15906726091))) (node (node (lf 92918464454791) (lf 1008913530189774888) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417261) (lf 116558836432926) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 1098963530759962638) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041811574325428) (lf 130851950936086) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 96217938911367) (lf 112161125417036) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593222676) (lf 98967589650476) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778333) (lf 882795697320525860) (lf 778333) (lf 778333)) (node (lf 3178765) (lf 17181868148) (lf 3178765) (lf 3178765))) (node (node (lf 963853893275631750) (lf 95667175669776) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107765) (lf 116560312827956) (lf 8389107765) (lf 8389107765)) (node (lf 17248821469) (lf 1098987171132375110) (lf 17248821469) (lf 17248821469)) (node (lf 3408207) (lf 9076897093423981297774) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1409392645) (lf 878296495538143256) (lf 1409392645) (lf 1409392645)) (node (lf 127004935774343) (lf 7896071238244798824472) (lf 127004935774343) (lf 127004935774343)) (node (lf 42336231399437) (lf 1130522262853320712) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930598604) (lf 135249326424076) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5033271307) (lf 1135014320024813612) (lf 5033271307) (lf 5033271307)) (node (lf 1062952877763625100) (lf 9298113863140357341214) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48934106488855) (lf 1130522263658627092) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852597305) (lf 129753378816036) (lf 7852597305) (lf 7852597305))) (node (node (lf 9731940489) (lf 138551552344142) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759972) (lf 864785691690139692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056403) (lf 1130512369261789222) (lf 2056403) (lf 2056403)) (node (lf 3522845) (lf 1153049058962374692) (lf 3522845) (lf 3522845))) (node (node (lf 10330573028832560971784) (lf 116557896908816) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516127) (lf 9298113875234985246772) (lf 516127) (lf 516127)) (node (lf 1925283) (lf 1130533264412213352) (lf 1925283) (lf 1925283)) (lf 3375457))) (node (node (node (lf 7231862348606289805445) (lf 774708756708950046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 6420223629252828135454) (lf 57727112241161) (lf 57727112241161)) (node (lf 43435743043599) (lf 16845471756) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040902830) (lf 1153012773601722382) (lf 16040902830) (lf 16040902830))) (node (node (lf 5167751181) (lf 878307492533633076) (lf 5167751181) (lf 5167751181)) (node (lf 4362461229) (lf 783718699374067752) (lf 4362461229) (lf 4362461229)) (node (lf 135804653068487) (lf 1044920335768289302) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345000124) (lf 129754720993336) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3556941829) (lf 9297843639466133225488) (lf 3556941829) (lf 3556941829)) (node (lf 106115288703129) (lf 9298113870836938735660) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 1044936279022436408) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 9002983986652628320312) (lf 3309863) (lf 3309863))) (node (node (lf 1269907) (lf 6198817661073102192664) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 16912449614) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 140754334629998) (lf 16443613413) (lf 16443613413)) (lf 3219847))) (node (node (node (lf 10134610055) (lf 1134993975838007326) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402121) (lf 9297933719155262193694) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430150867) (lf 1107970729880502284) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 82473304375316) (lf 2007157) (lf 2007157))) (node (node (lf 25840603766799) (lf 15033983072) (lf 25840603766799) (lf 25840603766799)) (node (lf 335889) (lf 7527136365566029725736) (lf 335889) (lf 335889)) (node (lf 6510288981) (lf 16846094424) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 129756868477016) (lf 3195139) (lf 3195139))) (node (node (lf 954862087250813060) (lf 7084306408210998558736) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564827) (lf 8265006131814288850990) (lf 1564827) (lf 1564827)) (node (lf 6375989279) (lf 1071964473856475204) (lf 6375989279) (lf 6375989279)) (node (lf 3195205) (lf 9003056061838852423768) (lf 3195205) (lf 3195205))) (node (node (lf 8191210140077751713934) (lf 7822176175558769311768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 7896161332227578953792) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 118756383326216) (lf 15638257863) (lf 15638257863)) (lf 734170311808974864)))) (node (node (node (node (lf 1597575) (lf 954852740864573456) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 7084360455804573614104) (lf 125906229502117) (lf 125906229502117)) (node (lf 15637979273) (lf 10402988040) (lf 15637979273) (lf 15637979273)) (node (lf 9224444023324234301610) (lf 9076870015751124008968) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11342520455) (lf 810742494416699427) (lf 11342520455) (lf 11342520455)) (node (lf 59926403915789) (lf 7527136360068471586846) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704738771093) (lf 1130485979774369812) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805928259798) (lf 7969732112650693017622) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 783713206245908618) (lf 954875284275494988) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702322573477) (lf 7822230229749414133804) (lf 134702322573477) (lf 134702322573477)) (node (lf 680011) (lf 1044925283906158628) (lf 680011) (lf 680011)) (node (lf 3244303) (lf 8560036937906308562980) (lf 3244303) (lf 3244303))) (node (node (lf 13745439023113) (lf 7822203192758487072784) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 7527136372163099492404) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 140750777180230) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424597))) (node (node (node (lf 4630683653) (lf 878300893584719896) (lf 4630683653) (lf 4630683653)) (node (lf 1035920284480454790) (lf 7896125281440327368728) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249052438445024641036) (lf 1071941932593037320) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9298226494919463764140) (lf 8707836057283482812428) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11476787339) (lf 13087653934) (lf 11476787339) (lf 11476787339)) (node (lf 7449468967) (lf 6641602578033813061672) (lf 7449468967) (lf 7449468967)) (node (lf 65426780905495) (lf 1130534358286712852) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693417238545760312) (lf 101166210285606) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12013707411) (lf 1135023665269669972) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 9298023798844391161900) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956932425629850) (lf 1130531060959739942) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473695) (lf 8707691956389057855526) (lf 3473695) (lf 3473695))) (node (node (lf 101715094462601) (lf 7527136352371890192400) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565935485086) (lf 116561118134336) (lf 105565935485086) (lf 105565935485086)) (node (lf 7852597349) (lf 1130537662458789992) (lf 7852597349) (lf 7852597349)) (lf 3514795))) (node (node (node (lf 2617319431) (lf 810737553727979550) (lf 2617319431) (lf 2617319431)) (node (lf 31338833158153) (lf 7527028273677414498334) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920488879339946054) (lf 882790748511567884) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 909417) (lf 9002839848374808018958) (lf 909417) (lf 909417))) (node (node (lf 112711552835723) (lf 1008913530995081268) (lf 112711552835723) (lf 112711552835723)) (node (lf 385065) (lf 98967321215016) (lf 385065) (lf 385065)) (node (lf 8191327264458147414166) (lf 1130537656955863062) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640652350) (lf 17181376568) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 99516071190675) (lf 6641539514444890226704) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716906541208) (lf 810743595673223214) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980353237) (lf 1130534360702631992) (lf 16980353237) (lf 16980353237)) (node (lf 3424565) (lf 9003056044246666379320) (lf 3424565) (lf 3424565))) (node (node (lf 156136825651220) (lf 86871619387416) (lf 156136825651220) (lf 156136825651220)) (node (lf 1630403) (lf 123159664394326) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 140754334695542) (lf 16443547813) (lf 16443547813)) (lf 3441021))) (node (node (node (lf 13355901063) (lf 783718705078321192) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 783713201815928862) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430134419) (lf 698140415144149006) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 129752305074196) (lf 7852433461) (lf 7852433461))) (node (node (lf 43432789794827) (lf 918841539252813888) (lf 43432789794827) (lf 43432789794827)) (node (lf 12148170899) (lf 7896125290236420390952) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438565912) (lf 16846258284) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326211) (lf 17181638744) (lf 3326211) (lf 3326211))) (node (node (lf 47830836371475) (lf 7895963147455695224848) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056371) (lf 7896125293534955274286) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 1107993270875504708) (lf 14967038111) (lf 14967038111)) (node (lf 3342661) (lf 9003074076237361938520) (lf 3342661) (lf 3342661))) (node (node (lf 417827) (lf 6641602569237720039448) (lf 417827) (lf 417827)) (node (lf 12027736550504384708614) (lf 9298122889031309770816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 134149546344456) (lf 16040911015) (lf 16040911015)) (lf 756694357259911184)))) (node (node (node (node (lf 1335443) (lf 1134996725959720976) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 112160387203096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044953874094915720) (lf 747682759421771784) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 8389500973) (lf 90169349013516) (lf 8389500973) (lf 8389500973))) (node (node (lf 10268778629) (lf 11544059948) (lf 10268778629) (lf 10268778629)) (node (lf 130304812884133) (lf 8265006123018195828766) (lf 130304812884133) (lf 130304812884133)) (node (lf 9003002018649834406084) (lf 747682760227078164) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577773782) (lf 9076626829067826954262) (lf 16577773782) (lf 16577773782))) (node (node (lf 9346855575561) (lf 1135019267223158860) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859493557) (lf 105564659515436) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810635) (lf 1098968479434702884) (lf 1810635) (lf 1810635)) (node (lf 3277079) (lf 1153012775078117412) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346057) (lf 7084360451406527102992) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091061) (lf 8265006135112823734324) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 1130533263338471512) (lf 1876163) (lf 1876163)) (lf 3424599))) (node (node (node (lf 11074084997) (lf 878307490654584856) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 963853888912998424) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758980237) (lf 1107970729612066824) (lf 13758980237) (lf 13758980237)) (node (lf 909359) (lf 91268994875406) (lf 909359) (lf 909359))) (node (node (lf 1155085) (lf 95668451000366) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 7822194198753371848744) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215052822) (lf 140754333892628) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 130853024677926) (lf 2072701) (lf 2072701))) (node (node (lf 14161436819) (lf 6346364587667236257808) (lf 14161436819) (lf 14161436819)) (node (lf 4362543157) (lf 8265060173910305767468) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 1107976778201088038) (lf 8389402717) (lf 8389402717)) (node (lf 3195173) (lf 8707908129171172032550) (lf 3195173) (lf 3195173))) (node (node (lf 119309428007049) (lf 9298023783451228373008) (lf 119309428007049) (lf 119309428007049)) (node (lf 141300197728441) (lf 13690847308) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 1071986464089030764) (lf 7315693605) (lf 7315693605)) (lf 3375473))) (node (node (node (lf 4764852231) (lf 918823944785068062) (lf 4764852231) (lf 4764852231)) (node (lf 7046897705) (lf 6420241643651337650206) (lf 7046897705) (lf 7046897705)) (node (lf 1843405) (lf 972862741059141644) (lf 1843405) (lf 1843405)) (node (lf 7986896979) (lf 9002983963562884136974) (lf 7986896979) (lf 7986896979))) (node (node (lf 112711552835717) (lf 13691543628) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362444841) (lf 7896017203845363302440) (lf 4362444841) (lf 4362444841)) (node (lf 9076798001593970114710) (lf 16845684774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249042656) (lf 135253084520516) (lf 17249042656) (lf 17249042656))) (node (node (lf 117108257235077) (lf 711647911196475408) (lf 117108257235077) (lf 117108257235077)) (node (lf 1414164371881738282) (lf 11677581358) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6510338135) (lf 891820488761327684) (lf 6510338135) (lf 6510338135)) (node (lf 3391803) (lf 9076870042139403075640) (lf 3391803) (lf 3391803))) (node (node (lf 1288081174635470870) (lf 7822131139562495524888) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 11953868503918561476612) (lf 7822338327135587500096) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274535) (lf 6124958618387998687240) (lf 7047274535) (lf 7047274535)) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 11275624488) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936279962468488) (lf 98966650126366) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158341) (lf 828747553117241358) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 17181081620) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 81604190059559036492267526) (lf 107215269249088) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864371) (lf 1008898681950814248) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101272279) (lf 16846323828) (lf 15101272279) (lf 15101272279)) (node (lf 3482023) (lf 17181769832) (lf 3482023) (lf 3482023))) (node (node (lf 87421443301511) (lf 94567664025616) (lf 87421443301511) (lf 87421443301511)) (node (lf 9224227824150015983770) (lf 1135002771931119662) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348696) (lf 972886381565771846) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293511) (lf 1153055659521900632) (lf 3293511) (lf 3293511))) (node (node (lf 1466531) (lf 774702704026288152) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 9298167931624653324364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 8707601867903835865096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 878297594512916496))))))
set_option maxRecDepth 524288 in
private def p29905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1de63bc819d0f9a1c1404350e7a0561dea261c7ad0e9d130626184c10a6d439615b8226a1c718c4870c5ab0d0d13761e685c109060f8a26dc4db0a4a137286fc4fd21bb11bc26c50db8cc217542da50d9890a0f8a86bc5e5096e0fda3e2c0870e171eb4385474d83e61d323a5c74b0e2f1f1438b47bd8016001c0c4474d8bbe0184114471f82f21d3419bc7bd0e3d0cce19b8363066540a603c9028a1ab06042bb84d8a1a7434c5d083931621434e1c48383070a2c720c8c1911ce606947654191834606a473a418d8322004c0c650d1a1a2434c75682571d99434e12d82631d5143466f88ded04b237a2867cf0f1d6a0c1c73f434186820cec50e468f8d1e39d476581991d151a3e3478e73034239ba347c1a703363a1a345c13502c918e6347859d0d1518d631c859b0c69433620d8592a19719d433b8bf2a193176411050c7891e14da862c60d0c91430e05880e0a183198434450bf8cc2175434442978f0a1f543c7420783e200c414b820681cb02c4072469f8d721b8a34dc69b0b4a1a7a85ec62d0dbd3f4e0e68fd30a6d08e60fd85fb047142ee1d8903ca1730db415350b7854e0abc14280e2a16b02c407150b383a2038a858c0b1022542be0fe82850045424602c9090a15b3e741a98164a1570ec41e04f7d8562192a7b0c5e907eb0f3c1fa4f519ec21abc3568f509ec33d843598f7ca15317d432350a7879e01941fb50a58372062a7a5c6a50d463d2a851c36706f20a92850c04b02cd427e0fd85f70b693ce602b80591e7142763a38704a13709c415250998562193284bd097134e19cc4d250978cea19dc4e65095810a1cfe39f90938f9e1c1a3a9c7c50ea542461e783f5211f0214846c7790f9a1c12845c0130032044a844c28305891e5e3e48796a10f16d435d86670a6d1f4e2f586088f8f07c4810820a8df71f4c37d87b10b011bf637e87c687c30f341f050858f9a1de2841d0831d7608f4756508384aa0924753508183e2081a83fc93d069225ba83ec2c50c9541ee115864a8cc71aec3315079862a0dfa680cd0119da1a9c6785077879a16e41f047418e261d02331c6630a6d41d634186cea0e704d40b35071884614f421b40eb830215dc0f740e781ce0024075506f875603f40f0506d8cfe19ec2da506b8d261b5239ac3930c461b0a378c7b50f6e1d9a0f5c1cd03d512f625e90230e691b462ac86d082df1ae436786d10cc2173c2da416982d2002c0b743c983f200fc2eb832304e2087a1e3c3c906c20f1a377c0050de21bba1ffc07707fd41a62c190678db641967d087ae8e471f2439143ff87ae134c2fc83fea0c707ec1368236893316ec103448d891a126429b50618be208da732c5c90c11396e09a818e9ca7394c7328e610d663962729ce531cb61aa47284e538d561a9c729505f87aa07e40268022a0bb11bc29b505b85060a92646cc8d191614da3bac7ad0ee941663e7873e8d3b198434e5057826e0dfa82ac1350e8b0124195816a8df31be43a240bd83a202f2829c0b90225410e2fa85fd058d1cee10780228e071cec2c187030f711cc68218730a0a318ec165504f8dfe1cda7ddc7af0b051e467dd8790a09b1834323504b8bf608da824c1fb0471411e09d8188a08b04d40c450438fc21eba820c15902be008a81fc5ab0d1140f614182caa0771554250503987ae0ffa81bd0250b0540d61eb85fd07fd40ce0fd85fd04711c4e3e28712a0630e6c1e2478d8fc21e3238dc7bd0e3540be33086868eb71c0c3ad502d8d721b42815c7cf0edd40a62fe82368f371f843cd50278e4e1ec237fc6ff0f2140967d587b0a0471bf43cf50218eea1eb43a1501f8ab2113280ec3991fd11e863b787cf0f41406e3ab87c90e5140661418fd6a02f07340e88112a02b19d41c786c0a0270ce41e050118eae1f243eb500f8be6191a806c283058d402e2cc8698a013402435686af1d95402676686b11dd9401e7698ef30d663bea802c5a50b56191a801c5990b36191a800c2f506153ffe2b68fb49ffb1c043ed4ffb83b21b0c05f86191fd11f7e2f986988f7f1f7c3f087be9f8b0e447e24ff99f421f427fbc7e31f563f7a7fac56d0c7a1b527f9c39907813f7e1c68fde9fe30e647f7c35307813e6e1a78f9a9fdb07f40ff837e9fd715b41d4863d1fcf3f9c1dd4fe985060aaa7f3c72d0db53f9635286a31d953f8e35c83a10c5a1b4a7f0c6a30d423bb27efc54d0cea1b027eecfbf07753f6e3b287278faa1c9a7ecc39d050608347eb8449054d3f5e1068fd5873a0a920f6c10f03d93f4e09e81ea8eab1f543aa4fd187b20f6c29b4fcf89ca11ac2454fcd88d612f27e5c3eb00453f261888fc29f8f075c36081430cde128a7e2c54d0c3e1b0a7e1c283073a0dfa7e0c54d03ad3efe7d587649f7b153436047bb82c2072a3b4c73d0e8f1f343a3464f81fa3e92326c64d0b46193a08cc0f11f49045e08b801102311bb638187688b2f1bb43dd85969f771f0c3f34fb98c7e3ede2b886da9f6b18f436d4fb382c207127d8c13500453ebe0e681ec9f5b11bc2514fab8faa1f4a7d4c7631f4f1f843984fa58ade18f41d786db03c23e8e3f487398f6e1ce27d0c7e10fbd3e7e05f82aa9f3b0d347cdc39707813e661ce82a68e5b1f7c3f087628e031c043964f978ac2160a7cac541070e075a7c9c565074e077a2c3c0a9039516162c3850f0b09) (ReplayFast.packedGroup 6 0x461c0929094a3b704dc17d51d980e23a623a2c4970e89475e0158125212a46d28eac125000145768ae8706a3a700b40d4911ba2361372898c02922621dbc86c50ff890e43fa8e8c45b0f271bfc3c947cf80e21f3a8e7c5ab0d19473638287470f6d472e022821ca3931d3c3858084a38f094c2e1830701021cfc1045199809246628e2c5771f5d470e2e687d2a383172413687d2a37f09a410f46658cca0bea8dec04302d946ee03a90faa37301242eb832b043d46de2c8813108cd46d62dd9186a367176402683eca3631d941dd51af805a021a8d6c5ab0b361a32899c02700a644ca8d5c135064205aa8d4c2652051469e0d48000a34b111485a51a38b72467a8d0c5c507c24204216828f01c9467e1f183e10a8611ac8cec4390f0e1e4a8cdc26920c143962f190e4a33309cc2e691978642087a8cac5e30f6946461819190a32717141f051918b8608228c7c4250c2d45ce2429172a31b021484e8226a317009c08f918980a6445484680828e1f1bac38780d0a203019c09480b12201461e01882912101461601b830104111e8e3cb87a2a307175c10f518182c23eb28bfc17d028145f60359060a2f7173410e517987623e7237cc7770df208228bbc48507c545d612a91738b8a4204810d02107c545c62ec821ea2df0e641e0916d86da0aaa8b5c5d9043945a603481b70155459e01f8218a2cb177c1278226a2c7015c1279130a2c300640c751018bd201943a39101044d3a6616185f720911f3e16187ce9d2f3a5c2578e98a1db018c876515f8966160437a87b0a217017c88a82b92215457681583e0a2b70a2c2da51598d2628fa8abc49d07d93c9e2d1862e9d2b3c9c74a515587660f128a9c5250941454680187d2a29f17ac8a6c5c70c11452e192849ea2930ec41e151478bea40e289bc54f09411eb630687aca25b056c0a050ff8b820f8a877c2b5044d1bce37981008e970ad43a54f298766079a74cc4b71e513a5e74b84ad1d313c8605a80e29e27268c19f89b88fab1f5479082491e251bce38b86f2a1b7439c1fb4f27895e12c479350d78aea07a283ac0ad0ddd41ae21380bc9a2734446898536a0130d0c53f500780ba0ad42ef82268987130c87847518ea23d827a5d005226d3c5e2ba8fae8fc317ac826474b82021d2c11347518f021d4411347d584be091478b47cf8bee08d23e6c71b0009198e7e886628f9317ec34c42bb8bc20aea3e1d009200d1ede029912c8f6b015c87747ad87aa436a3d5c06521fd1ea61e790d68f4f1a847a5449983e212623d2c6b920e91dae2b4906a841707c4105420583e20812104c1f104110f7e1e683de87cb0f341f243f7879e0fda113c1f3044d08960f9822483db0ed40f643f3879e0fca1fcc3cf07f11cbe3b5872e8f131edc3da47618f6e1e2237bc7610ded1c363b0870c8eff1eb43bf47878f861e1a38cc7c30e311d5e3e487568deb1f5437a435f8faa0d7a3c2c7d50f091d7e3f0875e8e231f3c38846eb8f9a1baa28cc7ab0a311e8e3d385188f271ea428c475f8f46146237ac7a50a3111b63c9846c86bf1d7c1af40058dea0012379c6f300091bae37580048def1bdc00250e38d8e173c871511580be4452878c06521e143260fc90c8840f16fc1034f6180ca3d82075c1cd01d51b4635c86d0a0df15bc8374ff387623fca0a0c1cf028119b635d866c846b07ec11a423383f608ca215c3d9085508860fc8220843f07e410f421b83f2086a10ec1f9043908c60fd823087db0f541f646178d7a185a367c6b90d9d1b3635c86cc85f707fc17d447987b611e210cc1f9043107a60e681e883df07340f741e7839a079a369c6b90da53ef61ca8fbca28b01d4825506380ea418a819c07920653f8e2ac8fe2a28711bc26a42af82f6008a154c2a906ca0aba8a0c143038944fe01b90d8a27b0064070513b8c1a18ba11bc1fb0bee08da3a8c7610ea144e628e84d4a26f17cc34b50698ac641a289ac0ab00120452897c1fb0bf608ca825c1fb20951e563ea8794a1b30f342dc90d8a1db0f3c89746638cc614dc09e8478a06b01e481a50c7827214da24dc49b218d0f8e1e683e2845307cc11442bb83e6445415d90eca267047c04250f78b9e43da898c029034a021a897c4af07ed43960f990e48f3f14643cf87c90f4d44b62ef90eea25702d429b512980e640e2893c1250109449633091238bf61a5a890c60f0a6d447e0259072a23b1834363862ea2371dbc04344cfa13a0202264c4cf09911c563e687148e3f01640cb8133096e1c7c878475d8fc21d741af5119873a0cd2877c1f3048e43ba88bc5c7011144562f0845507e9444e3308698a05307ec814506183f64182254c03d01551296252851d095143ae03290eaa22317243e9510f8bd201941e784ed21e2130c1fb510d87ea442e080877d8e2e1df2884c5ed0c11441e296852709a943ae87584c3011707cc0455105864a05a2881c5a70b52008a880c2b1022943fe1e790d721e2130e261877e8993132429b50fd80b243aa87dc1fb046d179e0f980570117179c11440898c1a18ca000c0890002022a87cc3cd005a0f8a72dc1b31cb5192e2f5864aa1c3438431750f78cc21b1c34350f58e4e1cca849c28b06fd1dbe849876ea1e700b426e50f183e617a411450638be2418a877c2b5044d43b63bf84c3044d43ae1e785e5095a0fda874c4ab0d35)) (q (ReplayFast.packedGroup 6 0x322464f8ca51942015c2de834522ba0202644c5230a62054c0a58b3b13fa142425048bd8a4614d422683670a621b4c25388bd16262d0459d867902a632e245ec4331a8e35cc65283050c3a2c723a9c0251a12015c11d81251a72104468785bd07c21dbc042471185e6049414a807d10a20d9c1bc82ab0e224b2c4b3911106ce148c3698ac50c3a118455e4711a3862142179c851025a0d9c1bc82ab19121c448e185eb046a0ac412e8339024a0a541b38375117a1c248888753065e0bcc19f8ab68e23214413487111ad707440e68d1b8586046a388cc89024a0a54096802518f602b468d87070e22034469cc4330822343a68dc05304ba00940424c89991209a41368d0c991321442f58c890b9a1822644cd0d2096348420c91c11a2a1a8c68f4c6586ea14c4825821b0cd930d62b2928e917b049401285350a56148c298808523aa01640d48d13081a3452428c65519f104b61b383790556073c0e892d3025a07e482f92d50046214445e82951a3522f62918535089a0de41b78c651b7e30d41638d39056e033c45e4c3584d2195c6d6485199ea0d9c1bc82ab0a4614d40e881cf025a417c22681f900460804969836f25820b1c428412da5a60d9c1bc82ab039e0dbc0e892d9257a4b3464482cb058e07ec011812d186a346e32a8c68986b0f542198ce4825b4af46328d1b019203343fe92c71b5a04b46b582531869322695e81cf03a2073495f92df10a236fc68d82b7057200c469c8c8903f60444011811d0b4e4b1c11a8dad047635aa428d2bf03a2073408d81cf03a24b740fd802307aa214296fd2bf03a2073463482b90236311a95ed2df257a319296cd2d306ce0de41558535039e0dbc29181d1089a0f5401181fb058e4b6c96e92bf25be4b6463252df85220a5468d52dda5ba0ae415a8d3aa5bb14d429585230a6231f415b8c8ca5b707440e6811aa5b3314c6238c51056a0a4c95f52d5839e074496a52d783a2073408d9017056204748c652d5843a07e42cf8022a5a7073c0e892d10046361e2d38d86a5a316a42d78646a59f0e9c1dd52cd839e074445188a5004521460e688a7114a214407e8c810866311a965d2cb047a094c60f52cb9a12091c60d52c9a59209541248d08a593345c11e8d34a58b04b480b4d878b5a191a6b5c3d51ad61714148803307ae361c43a826f258a30d2963c7fd07ae361c12a849910ea1d0c053870b186a016404252c580b24772960c59f07aa4b0414a88a50866343c10e8269258719646b352c198a20874134865918c14afe0e781d1112a224c01152bd852631423d2c557073e1e9210dc32304354aee115822d20714ae606781d8a56f17442e7849ea56b1af43098536a56707f40fd82c4a56315049094187830a061c01152af8ac6150437a52ad88de13ec25052ab86564a12954c28905954a9e29e87ca8cfb19f434085b4a54b41942c052a38b4a166434652a18a824a2a94fc577030207a294ec577030207aa94dc54125164a668138580a52f158494ac54125164a4e8138582a5231cc42c2528f83c24a363988580a5170e4406381d8a5130ecc37352878c1e10aa808c46b09ce122a187d011061d4a162eb8220859b08ac13c42c9859a0db416452558ad64952941c46b0ebd4a062a1919ca4df154c937414188ee050293fc3b11fdd49f61cd902ca4f70e6c36e83c4a4f301c41184fb7875e3eda3adc6df078d1ade3ad86b6a4ef3e847dcc3ab1f710e2e1c5820306860c3a93ac5d3043948ce0a19232a4e70ec47cd52718dba1b3c81691cf8b9e473c319526f8dba40b2936c5490d8549ae1928688a4d301d482251db8cd2476a933c397240941460769050a4cb01d411851f98a9e47e2931c5f30c91498629d84ef0af91cd62a487348f97108c21c475b8eb61f2a922c5692489497e349925d87521b6292dc7dd2411496610682f70659495e2b58fa124ab0ebc922524f81b2493a929cfa11f6b15bc1d78fb4a4a318fc36d524f81a6008a926c20d04f11d863b084348f7f1efc32d524b884618f422d524980e20b2a923c12f05551e663978798a48b1a4c36c5243854a174c10f524186a6024c0e4523f872a153430c86c2a47b083491c923b8d8e0a9a91cc20d065d48de1cc9204a46b11bc26b52338cde0cc2918c5730a02164a917c42308b548b62a4861d24570e54361522980e2008a39bc59d0e6d489e06e82aaa44b151480a5223864a18e2910c0772089487e1cd9204a3fb0ed48fe521d89d2161290dc79108ad48662b684232421485e05f86190555485632286daa427052c0eb52118db61e4422d520f8c2a10aa906c14303ad42e685c83c0a417151433986c08a2b145421c52098ce63ef2903cff90d8148161d883c4a3f315cc8fc5203a3e610da900c38b0a86033c8ffc15303b547f60858f16a3f70d4c1e351f989f2164a8fbc10b059547d62f88232a3e71e1c39551f1814604c23b0c7610fb547be37e86b69d370e3c80a814b0fb61c040eb4e05885614da6f3c7d90f0e10e2390c7270e4137962e786890e6f16ac31742198092086238cc5cd0435018e38c873680c33a6c030806500c63792030ce9b1c0a01846f34e9b80aa015c02c8e9aa3db015c2f48087211a0fda8f5c5c5230d47a62e691e7807e08728f2c251230d478e0298123010147860d191850e7e00027d8c06f1f61477e2f48226a3bb) (ReplayFast.packedGroup 6 0xba431984610ffd452e1b383750e324b540248330982b17c488e4225986e171c8a5822522ba306c8a58291182a46d46214c158a5614c4136904b2376106461f8c1509b230b42588ac0a36b308c3638c3b08321ac46164225983630dc60f92cb056e178c8f5873d0e8e08928a5cc1b0bb617c42f78c1f259630a415b806523d61da4113508f8e861dd41f04301a2960c0279cc02b004e3142632c25323d50c0604d83010e2231846188027024a30c4632904d0bb617d42fb8f391a6a021438292d7211d43ae02492aaa11f1d1c3da8c8698cb183411d824704a6097469a8d171a9e07ec2fb85d325aa319400785b48603026c388837906ce0a94875914b18c20c0411d8247046e34d2180c60d06020494013900f1b3618346dc871f2152360a38fc059211e43f2180c125004e101c6c18059209a176c45e85f30bee01246dc8d351962091c38f8085199e1c141809085095644128aec23b0c11452e3f0809aa1d71c4404d836706f20a9461884090bd6174c8758c1f223b09a430450eb985217ac2e98609083230b411d90eb1baa30fa886c6571add1c46388865719f13a6608d81309b5b195c6d04d7780a6101c64248518cae362a388c7111d3235dc60b8851024a009c04d82611b5a101c82685db0bee34b402b92d7010a47346414dad9d3207440e7905f0c0236b2852cd63080e357a6bbcc170e223a644288125004e07440e7905f04c2177402c80850e0a421488284ab221a358c0e781cd1e9635dc35487a91a8e4294664510d982e1c4474c8851024a098401385dd212201640428705210a44142b38707205616e41f183e10a8611ac216842f221a33b48db8d04a21b18ec07691d090a307440e7905f04c2026c30c8c5f18ae00b432b8c69080e44344288c5b0bba0164885d08f220921460168407221a214462d4e99982e0984388809b0c320de41b382a50cae3a6462f8c5118d200ac2038c5b0bba016488680850e0a421488288511a43315c2e88d2090a301642ee8261212202142b3870710a240ac623844f23453a6660b82610e22442c74c805923ae3362885c40722163452886c11d202e43da74cc2610a6a14ac29185311a26475c32b805700a6362c6968e991905442e13091d70cae015c0298da11a6235ac6425103824a313287bc123024a311a7e5c0ad024211548854dd58be641326e6c05f2219328612a91b48e23026c1bc81cf06ce07446508711184e174482f82a50cae30dc30686ad1876310c36386309b5b026c6c9c41f1a7f17d48264d3d89c206540d481a51a8e32940248cb89a73012c3454d2188860222388c26109c2026c1bc81cf06ce074435986ad0d4e34e482f82a51a421c446358d1f23ae195c02b80531b8a34f474c8c8e9a4309846378d2123ae195c02b80531b9234fc6b58c908e2307440e7905f07aa098438890f718e634948eb865700ae36b2388c1d1039e417c130849d1b2631cc6928dcd0e2246d26c9c6c71b2537360e781cd032a067c0d281891929364e2e883d5039e074431886350b5e3f2a69cc5230a62351c6b98d7b1a7235da650c4e101360f7435986ad0d4e364c1308ca09b27148c2988c231876310c61f8d398b9e43dc33086c724d61282650c09b0d4e1ab4359802d1b9a440c3b68747210a195c69c8dd51942364c02c910509da021a6c9cd931b1d444688885f70be634fa888cdc90bf634ea650cca10bea17e46e44dd580ae089c16e80849a73026c6e686570d4e1ab41ee84e10a4614c42ed85dd0bbe34e424f8ca11b27364c69686610f9134e604d8ca11a71373601686a70d5a16e4383902b07c6195c2728dcd0bb617742ef802d0b720f8c23d8d3907ae37526e6c657005a16e4383902b07c611ec6e68705210a44148888d389b9b37246e690f71b8944462fa860d07ae195c38287470e0e40ac2dc8dd500ae3df67be8226a20b01641fb4ca1994234fc6e48c6f1d3244cc6484ca187fe41346348ca119a5440e130802d0b720f7489f83e309ba11ec670914b024a475404281952206015c69e9105193d440e8a58125010a01648ea819f032a073c0e881fb2222099488e8ca9009e440a88ec1cd2239452e6248c6b064a05a40ca81b3010e01546255111839a04948ea8085032a067c02c9111223b49a40b4832519a944468148ca8a2070f5c0114dd5805a43cc1f083e3085a11ec6dfcdbf209a37126dfc5cf1b5a372488e8dd49b5b173c33090f71b9a350c6cbc60d213d34e66c98d9721ee363a68dc3d507ae107a65cc1cf0a4614c40b3914b02c932860cf91d4956f016412b8ab69913092c55bc1a9010d22f60e781d122050c060e781cd03250bce3888206825b0c0455b409b99ea04b41b38379055614d4291853105e622f46448ca1008200f422684a1013632e420e92c299730a542198b3b130632e409092c518e932e62428cec99430bcc60b4c8985e6106c60b48bd981e196420e8c6085e70bcc626485180b207440e6811b0586314c12385e925ad0bce17987538cb233c2388c7430e164752179c2f304a616fc8c387430e162144096802503a2073420491dd2266016402b8c831a3634b2179c125052a04b4012836706f20aac29a81cf0a4614c40e882f30e2208ec3a9905f009217341098273089a22f464484331a8e34ac65281a300ae02043828747011635dc330868d08321282644c23b1626))) (q (q (ReplayFast.packedGroup 6 0x106c20e840b00d6135c65c84a1193e09246b38cb11b0635fc6cd4c9f8a62148c250852b02e2135c6988d2d1a56327c6bfc4af090a066c5214d4f8562353a6bdc059005a021484887070e0a114c227902b210a467c8824d6381da04c26a7c747044d26864be80cf1341351e1bc836703a2038c0738045054d350e0e781d103f601e40114d3d8b8a00e4693d09521013436120808499db15c40f047f79b16334c69d87f71b4131e62a6922a9827091c6a14c0f848e34ea447cfa90775222e2a686c2910f33c41248cdc910b091c1308d3490ef097469347cd8f9a0552414c5f521891fde0cf84af23d9086e04d8c4d0242049463c8067182d026e04d821b189a04843fb409b8436104c04d80a701420de40e7836703a220a401181f9054a304c3fd48298436102c20d8413013602a4053823b06f20d9c3f88c4d19d233b443b82a51052033c3fe48778476099c8878cdc905333646848ce48fef4b1463c409b9a1a086c1bc8367013607e40fd82a5259221cc3fb8291258a07ec629836f2566311c15a88768fef07e462880cf018e221c23087f68137086c04d803d004a34f44148c4d19ca326465087430eea436420d8cec905300fc66c409b9a7a073c0e880230136092445e90fb19b9026e2cf821b0136303c10f88850ff216b42cf85230a62106c2308465014a18bc44788291a0a33b436384f1093e222a442c21b06de047405582f11109303e1bc8367054a303c62680cf018e222423087f89a7b33c4686c41d0435342601982910b8a423c8404cad8cae31a2647c03f25a930fe66c825119c1304e6098c4c986f14d429585230a62316c1488d12985b342415a8c7a8c9718343254c299a124b248038d16984f25c4067896698270a4466c4c1186f20dbc64748859f362212607c1cf03a221cc43a802295a30d4413c4ac78b8e1d062f886088e23021484e90e4899f015c26790e4860304c44b4421b8e22086c678422584ba353a10dc30101360de41b3836f0b8e086c1528225181e30dc3a084091852182413482c71f964b6c6084741986e07440e7905f06f20dbc2f885ef0bda22f460f82c700920adc20c8c13187e30a4613852b0a4614c461684d5094212142568b80844b10643a090f706f20c041b782cb03a2073c1b3821b054a417c4cc85350a56148c2988ac70bb617c42f792dd1a4a32b41238225159e18f46464ac78e8243dc1bc830106de0b2c0e881cf06ce086c152905f133207e42918531081232b411a92dd1a1a008c10a8049094234941238057158e0214568870502a61d1c65a919518e934966298d3b1a5a3f2c63e4d0da5ba21e446082471a7634b422a8c7c995b0c043a090f706f20dbc16581d1039e0d9c10d82a503f2083c134802325ba04c43ff4c8f858e4b6a4ccc027005a315a3a0c36706f2086c152809b0b8e0c043a0474b8be21d2a3a0c1d106f20dbc0e6811b182a0b1a10dc3010822086c4cc874098770d9c1b783c093330de41b7845f08c230ec16590f7133225ee4bd82db05a226024ccd0f706f20dbc165836713324b742f8823504da0f02611d03f0c6126660e6899912aa306e4ca8b598a822c2e7cb92530f5d1d0604d84110436171c1808379039e0dbc291853103a218cc2d685af0b46008c3a08b0b0832182424f826d04e60b1c02792db21ee4b745ac834d06a605a25acd2db026225ee4bd82e713212c2e3a0841104362d6411d914b16152d6604d874103a2073c2e386330b5a16bc01180250822086c180837906de2d6460a8049058e106420492db21ee32b461187070e0a40ac8428c8f183634f46b14c8f9b1e371488a8c8e9847021461180591a9132b60008707205632b462b8c1b18d532b66568c1b1ade357c8c58c80995b363c6e2918b191d306e87f90f319592d6604d852306ce1d040e881cf0b8e18cc2d685af00460094208821b06ea14c4027832f0832127c0b4819508322d646288d0f1a2a347c8ea876f21e52d66881841908122d64611870720b246446b991eb18d51d060e881cf0136171c31985ad0b5e008c01285a30c6a104410d830106f20dbc0e686c7083210243a092db058e30543a58b0b16b2044c08e8c2318363492611c085000201640d48d7e983731cc383905918ca35ea5accb0b18aa35246a38d0d00b217148ee4b0b84a60974686474b84da18223a0c131083214ac04d86350d8e148c2c98466844b014c8e487b484370c0461b8c0f0136171c1bc81cf06de074411286310c6a16b42d785a300462c2c3a08c1f058e178c96d8c11015a048402e8b590e9608ec12292cb0436308a5acc455081230a23a0c3010136171c60782250c6a18c42d18c2706f20dbc3a08c3b05951d062168033046a4b6c134826d1822306c61180ad02420a442e291e50e820342585cc3706f20dbc5858c3b18220b2c15c8b589877118480b4b5998760d9c1ba823504d209b460d8c23065e0a441818b049617309c61d85c1186e0de41b78c1f058e0adc96d8c11024201745858c1f18364b2c8c3876921c92c2e61d8c270a4614c40248c13094e121c2308996844b309c61b85c706f20dbc2918531044a305460f82c7056e2d64139821b233230ec60984a7090e2c2c1718ad096b3171c60a8c1f056e310c3638c2303f2309c29185311876452c8da80490426304c2538487060a2d628dac5c7039e074401192bf0b5a) (ReplayFast.packedGroup 6 0x3444042873f0931062e67a860d031611243d4418b808a010c0038101051e03640c59059093233620c5c7b5039e0734383877b010a021c091819519d217741fb84ab202e062c63a819718ed1ed60e881cd00b2015c0298d2d19060b0c08847a9808a010c02380bf02020734073811d0f521c1c042800100b201540ca87bd19991ea60808cf520b21ea46528d0f0b76082431983070b9e35ca3d4d02b19ea1d3465490ff1b1e173c319474d820201642ee808521221c14842874d07ed091603d8245023a33d429a852b0a4614c40918657191a335438ac007202d091603d871510a202fc0808cf503a201642ee9091010a1c1c382902b20b242141fb86570f521d346b78245089612643d6c28f01d11d362b385b90e9a0f823d4c567017e011c0228d6f1a3a16e48c9874d8846467a388c44903a21c4409580e28e2b33d4012802d0056195c122c1d11ade091468e471183a232041228c7a87eb04ac80b4245889605de15080e880f7026c03d807102ee21dc080809b00f601c40bb824507ea009c65643f58136014408085df0436021438283018e8e08a2122c09b00a2086c6308d351b62009c388417780f633d4306809b00de01c4609805104360404122817718b634b46668027010a1c143a3874c82ef040410d809b00a2304c03d807100de33d43068245060237540bb43018202009c04287050e8e42141808cc721324592180c1010f5243c431d8cf522224132122cd8318c234d466780270bd21eac0428db90e0a353c93141779896314c3d58c6e80f7304c03d8d831906040462d8cf522661c143a390071a5a303c428407b82ee304c04d80510436040403d85dd060201d41228027010a424438387052056421438a83f50cae322a1fac07518ee18ec1fa4715813601d467a845507ea303c66943f58bba01441fb84ab044633d43d490ed22220fd438a904d1b411c56111911119ea103c8268d6e87eb088c8888cf50ba6001c00b83750a6216e41f083e3085a11ec38a83f504ca087c19187ad0cda365c6e447ad9e96332238ad11119ea1abc6df43f5a09a3552122c5dd0202311c62582450e0e1c14815908507ea0fdc876844f08a6317c20789992346315a180c5dd013601440808cf506f20dbc16283011332009c6238c530f6e0aec3a78c690efe183420783f724c6317c2568c6e86030dbc1bc82c50136014410d810119ea14d429585230a6202143828747060231f48728c8d0e2a32442f990c48e2b0214382874701150c0604d80510436040404287050e8e0dbc1bc82c50202401c3268d2480f7026c028821b020231846438027010a1c143a3807b199e01d469a85e90f6901ee6438c610136304c03e817100f63f2c6d885f703e3413467a41779826026c028821b02020de41b781cd21463ce404287070e0a416484287ad079e0c0415882c5059601d411587151a2e31846438ccf03e2477414880ad0dde1654526817707ed1c561e7821b013601440808f39010a1c1438a9085214617741fb8c3718f6314466280ad01fe05dc43e86ea986f086c04d80510b7604042ee8cf523ae311c6bd8d208f5b360c61b84991a210c0604d830100fa09f4117821b00a2040479c80850e0a42143d68d0119c2475c6564d01a18a33d23d6c09b00fa09f41178075043601440808f3919ea021438290850e0e416400a8d1718c2321c66791eb23ba3f2c3d48d670b8636c46dc87ad1b69338663d91151a39327e22a9090860301f410d81010602428c10d807d02620b444b34c1386de026c039837900f20b1467a88290202304c6458657190d304e12287050e8e21dc3db91951b6121de69a86571a7509168998c4c844b40dc361410199ea08ec43b8225110a0914443809b00f208ec43b8225048a221c04d888500e201d41bc852b06de14c41308d83199e321c609810119920b2c6d884df1b720ae46cd4c139b0611546d88c0f8bee4132122c26104a6345a112c245182d0406306887704760dd429888850bee08948dd826104a6360c6438ccf1a2e016409185d3110e026c6308017000e009c056909f043e0c841918cb10cda065c89782b102021c5c3848082844b0984112487790ee091411d8d1f110e305c04d807500ee01bc8a78c0f193e304c1238d2c993f091c63e4c13813601bc1b7807506f20b1410d845525ba04c44ca4877848a305c43b82471a02331a43bc41919c217c468f823b0b8e221c04d8007043e091460b88770646466429885ef0b4645ec29184a318263ea41a78d7f1fc646cc1238c9e9f53070c1ac4d7f8dbe117c3174c13848a305c67085f1182521de1238876910f01144434d1f848a4b2c680c5f119c3171c8ae4cc986f20dbc89792492095325631e8bca991f174468a804b191e110c1f64c8f893a30fe3568d1e958f06c405548878ba60a8410e4245848a337403588870476026c6478c3e848b221c1228ce0910f08ec64a81bf1992221c8258ac71a01335622490b2917b04a404d48879992325411d8887013e22f48a64cc9812a325611d837906de148c2988d7f1f52019c035806d00d20b146638c77199a092411e82b5199e33148a791990792334c20b8c9519aa129c22a8cc9090e2de27d4cd7f039e07340c48cc0991f0a846474d7f9afe3716003803b0135366e25b8b7a9aff35fc0978091013535fe2098171047614ac29185310156)) (q (ReplayFast.packedGroup 6 0xe6c9374c6b84ea47a2634c04d219131861d78fa71f423182632c3b3253931862b88c5103be1a440b884d898bf14f42c14c5b8a964ae262bc54b07763f6c95c4c558a820e3427a8581204e4ac2629c5710fa23e9c7d081e105723eda628c3af0db1312e1ca854d0e4e3eac0eb92331f7915162a2814d072a075a624c547251521de2a58876988f158c2c04c3f8f5e160261bc55f185b15042c044bd897a077a3e6c0ad005e1f32614c56b02e6077a60ac5650b0641a43d7863b1f4e42ec07681e09827160483286d88a33108c2a1851898230dcc1b1820d054d266616382cb016248a24bbc389241522f62a681d88da318b43684877819207623fbc4b30de91f1602282a104411ed62e78d968f5b00b42dc85dd0f5a021c3838705205642141f184e522091eb62ee802d0b7213cc27690db07c5199609b86648f53015c8b247518096455a3a6c0390b8a0f8a24ec069026a06c40c744159bbe08f46ee4079839e074403c43f58b9e4382183c6c70317164436f412f860e0822028c63d16bd00060008051182d04061a982788123019c45e405180a2371467a8091020101466e28cf500a20406097809a80a337140c5810119ea14ac298806d00d6025c04a806700d2135c028836f06f20b140e68969127a25444bb8173198e0ad463b42238b8a00e411142bb81ba18ba0c5c41b031509160328244846b019415d4223a1fe0c1c37c41f18bd201943a38f7c825f04bc66a418b8002305a0bbc0390b8a4202028c11d19aa086a000c001081233d4000818b02ee10440f881011abe088c04d821b00a202143828747046a14ac0f885230a6a14c467a8001031610446af822318b605dc10d810101360144042870720b2319468987050e8e171c1fa8d8b21ca30546964223820233d40e8844919aa04ac074811d19060a840298d1100560214383902b03a234f41119192846b01c469690e50fc2362a0f8c18b0002073c0f88027005208d44cc8f39189210548cc8c5f18aa12740b6832b0e991276000823503e2009c0148c491332105462f8f392332315424e874d8d6231aa11ac1f10056336467a818b03e200b40e882a10e9a03a20bbc02b005a074420889991a1e11240bb41f180b2062c000810119ea074411a81f10822112466a812b01d2047414782a1010a1c148428ce11a7a320488a8d6e83e300042f581f0846b33d400087e104690fd62f5860d06f20dbc83e914f0bd6183483d809a846b0164080821b010a1c148428747013633d400085c707ea08d42f880750ea216542f08c6923ba4474670475180b20214382908521220fdc3a88cd3095e10646d0475188aa31dc20c84af19090fd602c821b010a1c148428747013601c403783f507ee1d448728cc7083212bc6984751813601c403783ef08321fda1fac5e10bd234ea11ac3ef1a4a4b748ef4223885a1eb20c5c007013601140218047004a0004080837906de062c11185f10ea20fd4165823504da1ed402c87c50f52068c43b80870f6e1c148428ce090ef35bc640812323111ea6003809b0086009465a87a918ea178464f47c59aaa31fc388c5e10e211ede04481a30f8a1d0a3dacd5f195234446418d490b8a048c8f043f5800e0fd404d47518002088c2f881f08447088c0c58cf5000204043f080071a5a009469d8c110bc231f4388c123193d088e0c580070002040467a822300ae1c443f08c1125ba1d44382874721ca089c2f48d8a8ea3001c04d8043004a021404381230f520694642471188320002122c5e90ea1062e2048000811317148c2407b82a605344a1407983f20114011400199e201ec03e8cf503160f5c0008025005a00ac0148d4308020912000c18b00f633d400080790e2221dc03c8cf508920f5c1f781011a8635ac0238043008a32046528d0f00a6048c8528085034a1c1c8e39059011235ca388c07b031600041eb87111a86011c886471180f6062c00080790202100469587b500ae3204091808525ba1eda03cccf508920404003805100f201cc859811d0802021469591cd190100060c5807b020233d41bc836f03a20004388800700a201cc162844910523354074811d051e0a840428d3d185a1eda388c001031601ec67a871110ef0de41b7882907ea0b12388c00100f604043da92dd0e22014c3db8851824602123dbc7050e8e459443b47b581da1c42000c18b00f600043da807902461c423dac3d71a86011402180791ad61ea408e810119ea112420380e7051e048c63d917319091ea60918c74800301ec0c583d71a86010c2fe8cf50002195c8268cb4800304040c583d71a8601ec0228cf500021c1c8159059089243fc89f87a9020233d42038d151b4a022624c85cf051e02223d4c4071b59000603c80850002014c0d28d771ad61c4632b85350a56148c29883f5191909166878ca50ba6221c1508221064209fa0c5c07b048a062c012802d005600a4388474d88963392388ccf503a2112407482a11a1e32742e883ed081e127461f8d14831733d40c58711023a3352388c18b017e040467a81d10f52016404287072056416422480e90f6a0a3c24c874d0e211ed60808059010a1c143a3870720b240ac67a860d017e148c29881d101d20a3c15084990e9a30a468781fb0bee0f542e883ed081e18bc647906d09451ea60808cf503a2112466a812b01d2320c14782a100a6) (ReplayFast.packedGroup 6 0x3fee1ca854d0e4e3eac7fd4dad875e36b2937c03d02c949b68a58ffd198d49ae33a8be2a4d319cc5f152638b321a2292dc13b05f545c639381d6809b01348b852538b921a2280dd01b06194946005801301552bce2a6839515e622f2924c2ab054e48f60229182a473102c26b51bf808a010c196518b876a0f0259ac63d0ada1a4c7d086d4887310e459a843923160d348df523387523ffa915c00702cd427e6c3909ea4530b2c16380712161485e2b883af03bd48563a082c6a4270e7c34185570da533b61d78ceca4230fac0b1903aa3db0f9c8f4c555089a14b425351e58b921a1c2d286089acf359c5dd518ba31647861cb90aaa3bf18d47834b3585e20ba459a51dd8c7603b416451d789f611bc8e8c3e7207547360fe81fb058d472e2e98630a1271af484951c988de13ec8e3c55507ce127a8e1c7c90591470611b80750589344e35d8d12a37f0bbc1748ac2846f0b2c11b82c4a0bb155482e4de99be237ac1218de8a36f001c08a4c0b89e6302a8dac7272515468e330900b0d0d467e23784fb0945247623b85369237246c48e8022a32b464c8e5832ca3270cb42eb8330897b15ac27384bc80d709ec140806b209146461d78ce0a31f00f40b3518b85ba10e41748b0c8e731fa439c8c28a2b7456c197518780de06228abc5f12091447603380aa9f7f3efc7de50e187663eba86cc14d21c13d3e1a581ac9b0717e434c4beb8e021fa25f1cd8319892dbe1d98f9a95e71cbc88e49058a5e1484250475b875a3e9c6884517a1b237b475b824f1d9910e6178875b15e6186421c8fe322ae24145f1854b0192145c88891870f2f1b9c3d2451797d61caa21cc75b15e618b430c86830cde24148ab82f114622fc48c38be309e6151c88880c90e561ca43c387970872145c2454af3873a2bcc1068ca916dd241e7ed83ba920b2bcc10691570eb60bc41a88907120a462c64682f91e9e18ac31285b501521814140518ba2ae0bc4482890715e60d44106875b1e9e189433e8b6f045a181413d4b6fa2ae0bc45b74f4f9e9e1d6c1ce86d122ae1b9a7a7caf3023a0d44106839d1e9d461e8c38a308e431b9c81641af8e4206ba8bac54722e9423e886803b211d461e0a68bf0a30b15b490851778a8e0e1c8bac14d03ad2bce8ab82f105de2bca8b9c373062e0a9a4f8c9f115e60d2c5185157873a1d6c8ab834d07820d341ce836b06da48f41e3516b8d720e7466982a70a460c8c3695011829a40428b2c3ed2366011c152515d87660f0a340c39d0d0218ac366515b86d60f0a8abc2ef15d542de2f690b70d31444606481d48eb70bc4888875b07622eea8a5c39510ed1d6e178875b16dd44be1ca8fc08eb744bc3ad44bd88d612f289ac63d1e1544ce3498bd69a3f2a4c5e68d1f1f4944be1a68e139c262d92888d111224b0bc45dd4da5872a369288ec7dd0d8944560f5806f1f5d44461ce910f8dbe0f12886c03b0155440e343832ea1ff01a40c44e1385aa2baa706c37305492dbe16e8b6e992702a413c4c739c263832621cc931886047c63950ef8bda1a62870c3951f821cbc92d50dba1b6095c1258ea6a1b737ac11f8de8a1b34364126824b1be1436675d82631bd543267778ef10ca63bb285bc59d0c11429603391349f470eac7d150a380d2063a6d0c3951b41425603590faa11f00440714fa38c7e34447d18fb6a0fb15a46484fc3876a3f0a7e6c4e71f9941ee8979033046201d426d4e139c06090c709506586b23b5a82fc3890d81414634f8d06a07f1a446285037817e3f5a803c20d05513f2e1cf923c9f933f440b74fa9a1ea33827bec6e71dad3d463418cd49e9f42dc608815d06593ce61c388769bbf147426b4ddd8ada48526e4c06700de070a6e2cccd0fd536fe81484da9b73060c1fe84da9b6b1474296844c9b6307fc6954dad9f6e41446764da58a9a1b0c7fe88bc9b433eac393839d0a9a312c45e86c306e6485a6cdc6bd050e0dfa688c5711a210abe0bf82ae9b1f073c17b8fc29b1715341ca8d8303ad34ee0878d3a9b073ff47de4d7b90ee2f126bbcfaf0162343a6b9c687066135be34383329ad703243c387ca9acf0d245124d5f868e2baa6aac33318ea12924f8c347069227c26a7c01d022535260c381ea9a430dcc1b283791a41350e1b98365065d34ee08680229a6b07ac7e9818e9a6328945eb8173152519b617c866c9a5b187c59f4d2b85ee008a5f5c7870f962faa692c2c71a2a0b2a690cfed22b60dfa68fcbcd01e22a4a68ec3a71525345e1d28b649a2b01c487d4d1385f20dfa688c0ef03c132b6656833499a70e746694d0f83d63ebc03781149a03011c1f64cf18cce16d2674c283073a00047e482a499c303c42b781e099ab0f9c28484a499a70a9c188c31106fd333e143918e999b1bb41dd4cc99f7a050c33784a4998f18749364cc58a9a4a2a65acfc50a9a3ff49454cad86e60ab2654c283054d329612991dc899f091c2674c8980ae322264fc25523ad327601c917499230eb4928412f8b8604ba647c38d242532361ce9238991700dc8bb405d80ba43ba236c3d308d9316e1c88c5a98a315c462848bd872a22f2643c0392325321603291de990700dc87f4c81898e449263fc5cd237d31f6124900698f70ecc78b4c779ea21a8435486a71e9d07b60e681ec8f8b174c3e24665863219923a8c5d50ea131d6026916a98df)))) (q (q (q (ReplayFast.packedGroup 6 0x34329ccc057048e0212853c5e9214d4e5e7548eb7048237b2105c03904154e562718c36a6d31554226522ba6d24972707c54f093d147e296851f093d38262b992349bff48ac6ff8e0f047e3822915d22b04ae092c78c522b9e46090479b47c78aaa127a1f2c7c707c927b6009922a939f273c4f681191279456e1cb915aa72718845625299a53207529c8c49f0a4a164a9c7c4f50b0935261d98d48a71b1b743674fad8a9e13e47d64cad873a083465652b78a9a15f48128fbca2434adc31786bd22414e2e8979389a1ea077a614cc8f21ea30a29c3c389188e304c3d887b91f561bb482f86a5077519fe2bd86e68c5318a433f86d2a59b0e0c96653858af64e0e37386d0a703157c2748580a6ff0e340eb537d875a304a888c54b22213d460b08f508f5b01643d64ab780562ada9aec38726b94bf62b192fc9bbb0eb46ee412f806a04ba3a5c5c90e954ac61c692b0a4e30de4000861906ce0aaa60ac3af182947362a99270a34300e48d04999a39a2662112c53f04494dee1f4912d00454dc61c39370a6f30eb442a4c53874a314a833c56320ce1602947c4f5251d4dde1c881d8a6eb0e8c1bf535d87224d729b9cc5b163d4dc648381d8a2ff055c8bf4ffd8baa0fb27cfcffd0e69312e62588bd06e63e7a9b7c011000e03829b6c5fd0b6938662b292929bb71ec42c14dd99bb2376c0928e189a03112c6804617a28a1352146c28d0c2d4dae1cf86d2a6d34cdc3f453678ac649729b2cac505ca25e29b1c36b06c20cba09cc13902cd4cbe0fc932ea6c30ea483440b7816e0dfa9afc3731a494d761ca8b36a25b11cc8964c578722315a9adc3db0b62169c34c84d4a6b30f6c2d885a70d32137a9abc0bf268f0e1c0ec532f83fa0a9a5bac53d0a762dd2526d32f149a0bac9a34a4d949a25429aac619000145fe23b917ea6a717242e6832e97df4d4c51684eb17dd4d4e27884e3145d4d468d9832ea2e70ec48194f15873a45ca33ec39f0cfa1b4a609c5631825381e4bc893d21b225d26fecf151c0e08f46fe4f1584a6091c78a534f870e4b3a9a6c17114854c261a8816126114d0e0fc9342a697316c53240db81b6008a896c2f7225945fe17b917ea6932d9c43b8990a68f254c16f932ea68b1c9c0ec534383f609e29a0c72718b534062e88d00a67f00f419a528d95120d1c5294dd9824604846ec431b89ea0c6a521c565251a077a18dc4e909de290a188c31b06214cf658f929b13514cee26381eaa673060428184d6949b0b945264d2b9fda34ac1bf4ebf85720ad475f53378f12160a99ac5a50b321a1a881c1f903fe440a4efc4f509de277a568c20d15a1440e2d985a1220525de4bb83891fb94cce2b281e0a66315941d385830e620782997ca5514ca0b844ad4c8584923212995c4f526554cb644781e0a65713bc516528f89d2280a8c9c565074e4a3a6b9c3310cc2464c6b953298f1216121c2c3850712262a8b0c01122c14c9e009800702d94b962ab906d0d9d222e1ca87271f5622f444580bf25c94c0633b9300a64b32447fc8cc6a647152c64753219ff21b0a98fc725191d44ee337913aa63b1ea484e9162a637175c34447b7805a1eda39fc0870e7e420298cc34d05f508862e98220a6234c448c351b7801246da98bc009000e044a98ad25121454c4e01f80aaa6230064009811099e33f446788536a5bb0bec1bf46698cd20bea362c56d01e61b128ffc38d0a8e47fa95cc557093d35262bb8d489c270e641d892b88613449496e8309246e384a688c3ad1a21413e827922ea61f0e2436150878bf2421a362c645245d0e3e1c786c4a277050c1864739875e1ce49224d2da00644ea5ffcd2d17fe18845a94d2d8c3a34b2368c3a10da14c3613282a4a617083c96253098a12161a983c3a106fd4c162aa83e708994c0e2e9862ea6030e3480d92aaa5ff006400981148d9b186436652ed8b361a22972c619055149b61ca926ca5b3010c0b252c581be0a92809c66b08ee0bea7edcfdb25c53f9e1d0862d24923f8a366d2490d9936b65c9833f177535ee1d48fe69a3f121464e4309861244923acc0190016038a394c01901c50c261848d1e86173e9c7d08dac861310e45c9843925ba4bb4972830b071a35ec21c92dd25da4b941cc81cd07620a0c35c837f06160bd41cc927f0e521d5c3958787258a0e345e28a250192052c18482011952186496c430b873207341d882830d720dfc17a862d1fc63fa4654866f017e08045c9839924fe0e3418587590e02074c0a58a2486170e341d8901306154bf62b4856d18094b9621c8b93073249fc97252fb8dbe48da97cc38325c54bde27e84a2a5eb4aac7fe9224a5e30e5497852f3867a241c64752f18fc61fac182c30519994bbe0fc81fb04f54bb616e8b64a037054c80d52eb8c7e18f45be52e98076038a7f7c3b31fdd4b9e1d9839907894b965ed8a251d37153474d52e387524b32970c76325bf3e8492252dd85d22ca296dc3551ef94b2613d92c904fd4b665e28bcd25af152c3e552d58bde16d289ec043227a46f2969c3ad16c94b3619f83ba860b0e5418252c9807e4a12963c04321854b161a28a249847173c6114d6b9ad61f62961c2831fd24b061538045257f173410f52b985063fec3f187331b594ace39787dd20293f062e486090b4a1a22182c7271f563f041828fbca5570e342a3815303ad) (ReplayFast.packedGroup 6 0x317602c80290346021a3e4cc5d098730e4683418b8316340c35d8699098630e42fd8d45098643a461c87c90d3612ac853877b2056322a3e4c08b064206f41ab44c38316022c35d8d651b5243a46d384c3195e402c64244c38d761f246998c8309861db20b5c03f064206ec928816a98bb369c62cc5d718b9062e6388c5903161a8461c8c808317062c6384c5989ba36f43488c5921d2375a645cdd31afa320c65f4c858092465a640d0e91b4d31c626e8d9d187236f20c5c6910316375a62ccdbd0d42374a61ec63d1251137620c8c3d0b9a137462e8c591aca369c6388caf23321a946a64c718bca0164641876d210a1a4c1fb4c5989ba1a8c61e84dd08321a442e68c5d0d5643f43bd902b1aea356462c9199090a32ea62cc02d27360f7c640842d18b1223644682ef1035137620c8c3d0b9a022c62e8c85005a13748848f051b52374444390f318e21d043bb81251a821c349cc4c85a1de35e226ec5cd0116442430c84190b9a30f404586090bd6195426e4c819b86367c3518f0498bb022c35d86b92372317226ec08b1ae2368c6e08dcb005a16f487e877b205613746458dc7237232da61ec41d187931b61bd8369248d30f62e6808b18da30f430484190bda30bc3518c4098db173404586bb0d7246e420c8c5d920a1a1a62cc6bd0d7218ba622cd99187316443e2c6b90dbd16de3508dc6892707e42e692d48117124c045826504d207e434f85d719e616dc67f47ada7861de66ac86ad1a99124e2498cea8d3f1af435d83d726d9124e2498c85011609949dd8c44892f0da41b8859107821a7a249c08b04d2124c35d84970bb6179434c8dba892f022c13482650926354402c823b092e175c2ec8db71ad21a94358802d1b76367461c84ab098e44143bc8cd0892f022c13482650926354402c86bb092e35a43d68db70d4a1f246dd47ad805a022c13482651aa208ec35e86bb0d724c6c343820d065611ec65981a3010e1c1c815939b07be36bc2168636892f022c13482651aa21aec35c8d570bf64f146dd44938116125c6ab85fb09261abc35986a91b524ec46e844938116125c6ab85fb04ca124c6ad4497811609949e68c5d0116099424b87ad2776374a3d6c059011608ec35d86b90bae1f1419587ad235e1c1c815868708f64f223d6c7ad034606746578c9719021aa465e47c58d761ae498d449798ba35d43e281950352068c0ce8d65194e332c24b90548f8b31746ba85dd00b208ec3e28c6d22091f163c0870d010e475432c802918b235b4653832b0f8931b6255808b1872403a62ec08b04ca16da61cc6bb224516de35793cc87f301248d5408b8116337a122c6bb1b05022e64283f9048a022c61e86a118821aec32b87df1871022e874808a87f3022c8748245278219643a7870b00ae449c35e86b907f21a8463685b71b850fe612293c107f2015c32c874f0e16449c3bf90a709561a6c35e86b91e0a31c42dbc2a123950fe69e0874f0e161d248158245011608ec62e83f921d216dc02b93cb005a0f8c8d786570cb213cc6d18d811a7e367a9e5cd750d5a35929e4c5b921f10fe635d86b907f210046c886ad1b01317620793c10e9e1c2c3a4902b00ae091435e86b9080e35848938659005a41dc62e8d89085a174c1508636a783091411d80570bbe08a2874c6bb0d720fe22f3c7050987421487490a687f30c8c98d4245811609cc679408b8116321413f408b8c0a07e42e692d501164f3435e86bb1aae16d41228d61005a08ec35d86991a5e36542f3874f0e16322420c8d80848b4f2c122823b07f24eec6a243f98d260fe2122c23b1a82361c1228dca87f3130c853408ba79232140fc8c330b9a4b5461593c1184217a4032823b06f60dc42f685eb18820b1c61c808b056e1d3c9df877f095618f41fc53c18d7a1aec9e085b4a7971aec34c53c198421af49e593c0a5ab1af435d83d725a94f0e35986af1b4d4ec62ec86bb0d724f0a249c6b90d424ec46ac849326694f369dd8d5c83171ae40c593b0848b18f412253cb86f60dc431d82b7058e22da9e4cc850c0209fa9e3c43307c14f1635286ab1b6e36749e1c4930d0d4f063238c38a77f1a4c5b153bd8d2623a29ddc36927730dc435c93b787821b82877c6bb21dd4ed626b869a9baf35743548dd6a75b4ebc9d68d4ca7671af485453b18d521a9c6a64c8584ea099c1388c8519e53d2e2cc86969aaf1af435d81f907aa17642da4c85990a354e35e8d530cae42a46ab4d5387ae1af429986bb06fa14a429081f91aa6421c2da85f51e95403e3548d789e97195c3548dca9b9f195c6e04d538ba6175c32c86af1b85321635e8dcf0c9a0ac46a98c85201e4ec2642c6af0cb232146c48d910d6636041838d98990b32143a7877f214e12ac35786590d661aa47a58f051b52375c1838dd09aa71af435c8659200635746bf8d52a7631aa46a053af8d661a9c6ad53ad8d5236a26e7c6571aae19643578dc11b8e1acc6d183071b9d091615b82448b6f16e42db8d748ed3117c8d9405d8bd208f402e876902ed4e361cd938ca723153c9c853ab8c3a08929d4c6210c3e27129d3cde904b6093c7535387875214fc9c353a589de14ec62353a38c7e41a29d0c3930c3e08929cfc3991ff54e762ba83b303d54e6e01685bd07c50f962e283e48e7f0a4c129873ea47b0c8c91e5127804e091c8934d0d8056)) (q (ReplayFast.packedGroup 6 0x9d613a821e823f119422f88e9023e205425f85530d72120a08fc6b5083a12fc35c845f0902005c375811f202e310a08fc5ad0b4e191c35c84810aa6005c1ec83db003a14dc2ba81130f3637d4715811f1c891e6e31e879b1225120600b800f090242cc45248e9802e003c859809a914b405c446d0f7182d12fe2d685a70c8e02bc497863d097e2232406c57309a91ad623286b50b5a167c22f88a50c5e203447b890d0c3a33d447f85ad0b4e191c31e8f8d1b821202406c45f05e220344088823102a0e2466387d11f4248ca452c6b508ca23a431e88a491d323fc1788814914b16b42d386470d7222367858cf909011e6e0648e308d6b1ad43cd83c6903b03c48c2479b8d6a1e6c1e0836f06e212023cdc36706d2120235ac3d700420f5420f84650d6a1e6c563857326b51e6e9ce881d0d361e6c47448898bce3a2a3cdc81d1076216c9de81731d211ad61a9834f036e06ec35a881d0d36220400b85a721f6167c007821f07ae1e6c44684e511123a5c792488984aa08f479e481d87ae0f6c3f6c57309ad1e6e17788188ee30ecc8e247618c8e0b22389c3b121111bf600b8d4e8dd7003c00e80e28d6b0f541ed91368d2b0a44579467185860452329c3b525390f9601c83e48c370f541ed92b88b2f245c27888408ab70ed47d744bf8b5a169c323863d19f5120e2d685a70c8e11941eb801707b20f6c00e84810a6e3bac785857508aa044c725448187b20f6c2c5858f0a6d0fc60a68e7487973e7c62d435f83ea07dc1af41759f423772068c54d0ec231e2057c0af02ea034449a92f5103a12fc1ca854d0d7e16b42cf8021002e003c00e84611236156c495862f0846331c30e87d10fb633d467b87011fa244bc2ae818b89021d7a0bac58d08ca062c22f80d102ea245a0c5c5b10d7e03442cf8687097e120c3398ef282eb49b440c40d181a214146364145876a07aa068c8ef015f153406080d1015e12fc1ea87b10e4e3eac640912f117a3ef463c8143017e19bc30c91e908c2206465a861b05e2240a068c4bf01a21ec43938fab117a10cc63c40d18a9a03062c285830aba15942af856107ae0f6c433892909ea1a52057c54d0b2e1fb425f854d07960f543d787b10f661e343cd87271f56320439186fd225e22f47de8c79122e050c01b80bf031619bc2e0861919161db43b884e10a1213ec38990150ce2210448c88d1028a157c060891307e222940688cad015a02bc444845908b61d7c1a5865309661ad2060d12f028a22f405f81430fda0f2c66280c1114a1bac656812502ea3d3c44448c38192480a34ad3391085165e2c1855d0b2d16e633992b6897f12fc2dc86bf0dbd186e2a6861b0b0a160c27785611249186e1ca87b11f56482c455939f05ba230a2cbc3d707b616142c1921d09ea159448c88412672218a25fc5b907aa162c2c78ce719ca3f421f8c0c30c361bac2cb817507e21a5425f48d787520eea40ec81d0872235a499c4e91265322e3938fab199244ba640c7271f5644bc2438fbc98db0f541ed854f18da1284638c66f0286362a636c3d507b6383a2c6c5911a0a16442c4858d1a0e3f42631c61918b302fc6d24483890612146c545b987aa3b8226ec5b909ba43e239fc5bf0e7d18463068611059531162cc85a30c65310656e814d13cd309602a8c24985701640158d26984b00ac0ce8257010d2b1e0db90a28ed337bc0918e408c170e4c30f853f0d8516f62e786c72181062e2de818a8bcf179c74484b11dd1179e25784ad1d21022e2df808a892f0f1c1e0839b0dbd124e2a9938c81170a4c12890808067022c019804d0c1646e41918493080210442098d5706d20dc435c85e7276e125a2f3cca31aa230946a593af0bf634a42f39162892f1acc6de44938ed2117c045860b092600cc02683231aae10446ce84971b3e4eb42f986531b451da624986b91855182e249808b0066176429086b90a5e182c64284a30ed22b1c615c6df1b552b1e04580330926182c2ec8c850a4214bc2518769082233cc35c86ad0ef31b7c6e9460b892600cc208860b0ef23542305c0330822124c56384930c152b1e35783211b4d1f266208c2f095a30aa305c60b1b6d1a7e0d48cee8cbb36dc6a8860b8d623672249c40f006507ce1ca8fdd18f105ae3558dba80671a7c019816b0116124c6b08d85079a16f42e687c9233243a46558d9119061db430485db0bd617b42f88d8d1b2a34bc305865d03e6165a3e4c16b1a9631146c087c90bda1aac6ca47c982d600cc35e86550c8e3632249c4930d3e4ecc6d9865500651dbe0348ac68d3f1964019c16b0066362435c849708be1b7c6cc44dd8ede4e62019c08b0d7a1aec0fc83d7092613746b48daf110e174c631869f0b6a00cc69b85db0bea36cc15b85b7081630ca2dbc247024a015c8c644dd8d7a42a426e45338492337a26ec3d70d7a14cc1be85290a4207e46e786570ba6421c6a98dcb21d216da24bc6bd0d724c0a0c5c033278d05ae0c584e118b231c40c584e12796062c270852f0a42127c63884dd07de022c24b841f007e05ac35685dd0d7232ec89f876d210a374c36f90ed08ca45a466b4497892e31c2190c6ad0641125e24b818b06431acc6ac416b81163214190816b0ba631b410c44978d5a062e0c587c918e2125c3578d4c892f31c43e4818b1902062c24b4c818d5e3572638c4dd19e5) (ReplayFast.packedGroup 6 0x205425586e71b0e0f5c1ea8f0b1dc23bac6fd85e1005a016488287810e1a020c1a5808484c71ffc08e83d707aa1c7c131841e8e3f169c2cf84190c123bdc11d871e902b005c7be48119022005c1a48345119d204600b883f067e20da131c01708ca1fd46c383d707aa10643738eff1e163b847758dfb1dae098c01688148f6f095c3db47f58fea0f5c1ea85a70b3e1824408841e902b01642f0811d07aa02143838705205642141fb84ab0a1a3b8423d93c91dfd1fd63fa88118ffe361c78584191007195c77f47ff8ffe119447747ff802e19fa3fac23b1a3609b4139811f023a200c00b87ff0fea20fa401c0170dcd1ffe1eb83d51dc23bac7628dfb1d6a01941738d3c8feb005c08f88ef09ea00763738ef6802f120c2c688ef0fea322c2c187af1f42007400b80af10e2324460a88c8802f120c2c688ef0fea322c2c187af0f1a3e8400b801d1b0e24343ff88631922215485d80ed2496219a3ffc4830b1a23bc3fa8c8b0b061ebc3ff84830b1a23bc60a801c8fff3e8467d8cea8feb16344778563076600741cc83c10fea1ae42a085830f5e1ec47d0872719221ffc1a9834d100620ca3ffc0170b1a23bc2b185410b061ebc7d08c911b0e169c2cf86091a66230443c863d0c063be23fac58d003a1b7c97340178b1a23bc00b87f5102214f400e8d870ac6160c3d78fa10f1a32443ff90bb01da492c40a47f5802e1fd42c688ef0a82073405788230d7215647e885630aee160c40a881b166a1eba3fac58d002e20544778b590fe91fe61ad81d8802f1fe441d858d11de005c27a88b7109b1614417c7af1f421bf62b18c90802f00746c385a7002e1ff437e81cd21f600741418d8721760ec41cc80c1105e1ae41bf46fd9b0e007437e90ba90070ec400e83990782361c3fe8283004216c498c826d0ea60dfa3fcc01d1b0e1fe440187fc8ff31fe400e83990b1a23bc7f78541109a215458588c0909b16344778843875a4e8a417c021001e16c417d8fd7182218b485a4803803a0e646c385a710060ec4141927f1a49200e2d3801720911ff61d8900c8ff30b7417788788b5b0e6493f44838b1a150447743d98ac6160a060c0af11e500762c688ef0ff200742d683d90a8203043d887272562120c40187fd0722075c8ba814312562062241c58d11de1fe400e85ad0a8203043d887270f5e3e841ec928b2562226c2a08483114e22ac7ff892b06b648322d6c82f0fe24a5c42143d98b1a23bc43a801d803a163447787f907b2150406087af0f623e8439385ad105e4ac444d892b0286229c0eb884186b63ffa2d6c58d11de150400e87f901821ec4393846107b215041c881d7028623fc2708c5b11a2335c42040c18b1a030447743d98a8216b42cf8631015e22bc42683d90e4e1bae3d8938e87b3316c9bb8923017e0f622cbc63d0ed50076230801c890745d41ad83911ffe229a219c39122e900763fc858d11de10cc2cb800f003a03a401081670b5a167c31984831cee38a447480cf1155120e24184f10c4222aa241c621105d10ce2c688ef10b6158c1d9800f003a03a42d6859f0c6615043fc857f0f621c9c4358433090620bc62d8840890718f424144338042003c0b38d8707aa38ac76e8e7908661baa241c5411226249445380cf090521ae6c38f011dde14342bb8ccb19f5216e2c688ef0a8221ac3d78fa111c60ebc42d48e39ffe238a651c3b3092d21ae2c193a50aca21aa499cc730482096c7a142359de23b8c72082351d7122568da87b08fab1f541288255047a3cd2440c4ef126521d62b18ca28ff3169c2cf88810c12003c10e8d41002e43ec841887505d21fe2440cd27110235042c688ef0746150444a93a30ffd22061a9888107811bee80a84e90df522061cd8880994715040579293194522562b185830f5e1ec47d087272542324444a4d279a9a349a6a7c30b1f7535361cd927e9a97159494d4d45a77a304a6a0cd4111032204693cd2723f5350644080a3002e003c00e839b24fe3fbc2308d409103169c00b90fb0b3e1824007821d210622026a0c0e91d3134ce6c385a702163ca48dd82c89a5f13d42c04d298ac64a6a693c58d0dbd340e1d6864501e6461265ec37b197916362c6811e99f718fc31e88c08f3f1e7c7e64cf980660a92675cfb726f21b6a459c54120cd1fde3fb8456906722cc4194ce58ac6315266bc79b256133461cc8fee8ab7042c2ad4ccb82163eba664d3211f6d0f661ec83d526d11d4e3a98000997f4d143d84cbd80660a9a65bc365215532ce05f81d491a316b42cf863324262342657c391052a0762656c03306f60da4153471f87ae0f547888dfb1dc23bac016871e99570e246634ca7815e2132464c0af119106be8ba814d035d1bc637883ba9947208c95088ae992f4d043d8484789ea13bc42348d191a2316c44d48b3a56222ca645c5610aca219a640c555094d31b62118de698870f5c2bb818126b12bce2a386771f9d2b1e0eb8727126b1d9446b47998cee39ea245d2ab0f32122a497c34d078d24a61d4892892570f541ed86830aae129a494c38325c24b8a48cc6931fee314248bcf1b048e3802486c3d907aa18b406e901e920715dc99c48ff87aa0f6c47bc557094123a6375814d019e20ba3cdd0270b091bae48b814d10811ad61d690668a3348bc3c68724897f436c9cb4483829a4a62240c72f0a31))) (q (q (ReplayFast.packedGroup 6 0x3400f81bb02c909ee0808899083a07ec0fc827a913322640fc81fb0faa08ec675c5a90b42182266dc1f919d6236248bc61f0c42247a44cc101071e187c448841d25dd21ce14a82931c6504061c7889919b60f1c1cb8101122e21ca675c14b19d521ce2d081fb0b6607e4344887b10e60a4c799491783f607e46998d210526380c1238f1e82031684006801f0b6607e408090ad0d12245c69982931d69245e0fc8f33122e3a12675c2931ce1336e44c83c4922f0a4c6934899871e07f40ff889906fe22641e081f903f64b2c2d0800d003e16cc66c829310e63e7408090ad1a661a246938e7a91330efc44c81f903f612fa458cceb0cea336a44cc3bf2686224430f887290f7352448b481b82160b121c7c0011fda0e3c34ac23b0b5216840fd81f90c12420a1c7c3970b4216cc0fc838f103621ec44888730d1219d434a481b872e22642d781fb001a07f42d981f900364bbc6ac9253103603840948ecf1d5e3af478182c51c860c0c15a88b091330e5c006801f077e42b46ae88d91132356c6d246958d2a3ac26aec5a10b661a240fc90ce871f0e5c0fd800d003e07e41c7889910e609e408090ad1aba20b21c7c39703f6003400f81f9071e09e408090ad1ab636944258d5d11b1356e2d785a103f2356a6aec5af0b42052c3188e76871f0e5c1c0887b112215346ae872f0fba19d41c74d5d912215342d785a103f207646adc6311a1904060fd81f9020135662d7881b0b6607e47148ecf1d5e3434929889906063c0a6abc00d002a006c070809a9aa707f40ff8399265e4d541bf4801903e19d44004d4d8c5a0e849974d4984a608f4705483582a620d26a2d3a71a8337a475d82411d5934f605193429a7715a492e888b0fc534e674b8e951e4934de30f88d89a67226433a88ac9a5720d433a884a9a4f22640a5882c9a4321ec33a88909a37187c4254d0d852a0a447574cfb9096236419e890899d7236433b893699b719cc4694cd7813a083c13c4ccb8d0646022f7c5ef225132fe65f8f4d0d463d7265fc6a50d563dda4c1d3a9130618744c545b989de16e2653c35b197d322e16588710589311e9cf87b084f709ec3ea88729887004400380e298830ecc93d488f911e077a61ec267212930862a580c926e1305676a8ecb0d4e3b325f7c3b51e2d146628c8876974f05cc2758a42966b0ed408581e6958f17248174731a3221cc47cb4a3188ee061426c499987520d24396d2450e5a0d2a49cd39d11ae31ea03cc283058a3fa403c82a492570e1c5634925894634e424f49238aea07b2489c3a9070615349794823806632f466d882304aa33ca486c5751e2e003c0f548ff8e4e3eac7e348f39f4e41ba477c387069212f648391748917151c0a9848a853f05cc25e429b85360a7c1bf48e98bd24414846939891c7027c04a802291bb091c872467180e219c246bc0b10086003a3dac5f3205a18340b746378f6a183433d863690a3014c42848d598fa42748f148d18a7616023e6d12f0f9a22f2467c5732285039609580e49193011c68083ed0baa1b4a460c60f016a10aa007c00f1f6122de0078d48915f003c9bd467d801e19f2455c00f1b61229e0078d2a9137003c97242af801e0aba440c00f1a7521e60078d2090eb003c4cc4871801e365a3dac00f0f69061e007818690d7003c8204867801e493a431c00f215d216e007906c82df003c0b745b5801e16d2011c00f004508a62ef805704ae08a402b85bb04ae00ac3a4874f20b21c2c1048345010d09d601f827487c70f8494083e290ab05d43e848478086468241fc5290a5e09149da483b8d76148435c852f0d1218e42ea84a0906f2c5c0678ba2906720cc30f861d162520ce5d386211639208e35e86b90b8e18ba40dc5c70c61205602b8d0c902300cc12a826118391fc612a823d1a6d19461618650804f0adc01385b68e7700cc66d461b847a094c61045d38c7a18fc5bd458d870e150470c81d8890711bc27c849e87b705340ea411f801e0aac15380b10e75036e1b983650659035600780d501b503060a58c40803b2fbc00e4079801e174c6cb4021801e01e404d40039b9a000c848401d97e22fd42738a30802f005c6f882471d75005e13082491bd5003e24188150b1a23bc0108c8b0b061ebc7d093670f721bb400786ab0695003e2c6800f002e0072007c8150b1a23bc0108c8b0b061ebc7d09361001e140c2c688ef102a0084645925f187902be25b8ee28043003c01080af11de141c08f40af815e23cc40a80c10a82008462387b10e4e3e540a1800f0a1223fa1ebc54104c7311c3d78fa124bd03062708021039a20541c380af09d2030435c85570c3623fc7e88683028615dc46a8fdb1f29030600783d707b6240c49c40218b1a23bc2a0800f188620541d488811a89003e007858d11dd003e00b8263001e16143d887270182008441f859f1f2a20440a1892a804315ec00b92b10fe21e5c467400f89c2003c27a8ca6801f008400788ff0c361a0c0b2481989ea1fc61a4859f8a82167a131c54104c6211c40a8387188e1ec439382f10fe245d440c4815802e23723ffc10b076a40f23fac383067a0eea38fc3b523ed16c68c982b920cd169e2bb855a8b3f311c1eac7b90dda0d2e1c388d684c7163400b86e704c6029c6c385a70b3e18244018f0a84c7098c00b84650fea04742d385b10d2e) (ReplayFast.packedGroup 6 0x118a00ac00d002a007c00d9371099e150448d4463922e07f40fc88f110fe0e846a68d3d06a20a9446f8d3b10d1046e0fc81fd071e1fc40fd86bf111607c440b873306c20b14076891702350e3e178880685770bc440f42b799b64b3a0f8c5af0b4207f40fc82a505764cba08dc859266623aa040c69506c2215c42580810fe2046c42983a306c207f40fc838f1a9a0a9405f82db056d046e2d785a910961fc4324885703f607f40fc88b90ff63afc722838f02560a92040c84b10ae020408d84630dcd046e42583610d2a213c08d885303f616bc2d48647059203b40f883a306c207ec0fe81f9070e133c62b83bb017e1d8c1528fa71f422092429c27b10fd07c642f8fa5121d046e2d785a90c8e07ec00a801b023607c441ccebf107107c642b81fd03f222fc0f888531f6e0e3c3f18d4d054a4cbc3c288bb017e186496b4869817e133a427c85710ba23ec2d785a903f6191c1db82c901da3e9213dc33904f5209644c884e856f133c45d408183f63b1442585af0b5202043f886491e160adc0f844cf8a964dc2040c84b10ae21a413d833901020d543d2882511b5020634a884b0aa202020f8c63d117d02060ca85af0b5207ec0fc8ec51d6a21a4051827d1bf6015c0158081099e1c1478581f108123baa434c5af0b5216843048eff0cae191c78548578b5216840fd81f910ae21a411d860911460ef43ea48698d7221a442b884b077a09ec43f48a38d7221a66a9810090af487c2d785a90c923c2c31f88b49097154440347038aca1c0c6884551823a154420b48458762354a41cce3f056e3912416c38d10ed14ce1928354882f003400d882d0a66105a3fdc63f117115462a887fa905b07f40fc87fb082e0e8415247fb83fa07e41cd82a50201154608e800d00360384299cd4d01c5147e0dc835886531d8c7d09366863b003400f88e7102e0ca427c8167063a14cc27c88b10b4216cc3438e7a863b147c40b88e7065213e441c85a10b661a1c00f800d02ce07fc0fc831d0669147e40b88e7065213e441c833910960ea43fd43298a3e0ca42a8882d0772346c1b08d2090731684006801f0b6607e40b38d6e905b0ca440b88e70b42003400f85b310591546194881711ce1684006801f0b661544416c68902ca3eb44588d328aa30ca428f8d368653147c40b88e703fe07e442583a906921544194832d028620b41c381fd03f20eec3b287271a4e074a416c3a9070e22b41dd8c570eca247c39381d3018e118c40f432991ce205c28f884b069215441ce83291159154642585a1001a007c2d9868902ca23647d6814b11623a02194c36906ce205c425834911ce0ea42b98c57097a247c49b855108de0ca429b47fb897a24da28fc8e7102e0ce41dc88390a3e0ea425e88e4863f19bc3fd431d873a0c7418f8fad05ce20b486c88a8902f239c2d485b30a02336442b88170a9e11bc0b084a10d32140420088ce902f239c66c8857108a0ce41c385a10b661a1c43489370a9a0eec3b287271f56075c0a18d2b11520f2c172891508c6205a434c5a10b661a1c4738cd910ae21141a88339070e151c1dd87650e4e075c0a18d2b1a1a239c66c833912ee21161d1929d1089215e19c85a10b661a246ab88b1070e215c49b88a307460e9c94e886890af0e1c42b88d925564c04393835d2361215e1c388a325ea0e8c1d3929d10ad355e28085730a9e120c7d681b31a93100491a4cd999b2239c28085a10b661a242d485a103f607e464986090f8534ee19f88ca99b333641b0839d0772348269bc39d1a351fbe17887ee9a6714cc6c54d2b83fe07e488c4d27817e0a92690c1fb03fa0e3c96882c69a3707fc0fc832f18e20cb2686c8ad05be2242675c57503d533660ff81f919b11cb61d4872c91cf16cc2d48697075207e447888e70d26491469d87e3113e1c9c75982911179205e40f9209102d147e37091f88653003400f83e723a2147c194816499b71d8c7d38fa11131336619681612205234e8129380852b3434714829511a5245e1d288450fe222d2469c2931c3d234629f905e91473efc1dd48a1870e224a25ec3870979209642281fb076e0e1c1dd87630eca3e9c7d08727113220948bb8868913333b48ee8fb6912715942a083bb0ecf4cdc3b34845874e216241ac56509ea200629f85808ff7050c7d647f183f607f41da881a8ef3158c36d463189e22342299c533106a2112299c14d0296234a20bc41705e20b9c3fd441790120ba4450438f871e224c17388b8871f0b4416d88a0820304041d8838f113d0ae615c82b71c9d0e3e16888b48203040435c8369221e105c1c785a102021ae42d786310a66117c48b45338b4216cc35c86891b860ba42328800882f0e3c2d085b302021ae434485af115a34cc20b86311b86187422f88a2882f0e3c2d085b302021ae43448d330ef10e3e7ce8ceb082e0e3c0804417869a4bba1c7c87f03f607e429987f11a3109ee053934282030404006801b002a07f40ff839b06fe026c07484611aad04062d085b3071e040413d889f19b20e5c1df84170d12226466d8d1b1d0a052c69b4cdb913234ac30f8cda90e7104c20d84a4882f040413d8cd9072e226444f838f0b4207ec2d981f9037e0d4c34488731a4222c42528417210521ce2d085b30d1200340fc801b10e602940704cd9913e0e3c0fe81ff06fe07e41498cd89133)) (q (ReplayFast.packedGroup 6 0xe48318e9100aa078c3bb870d08323bd40cf8253010d078e0018edf08321d2c77a90f31e1906a60d490291dd106a68be8df900b23b540018edf04ba06a403887cf23363c2475985e10b8a0fdc018877b1c5e40ac82c812b108d06a6724917d1bf2016476a80031dbe106477a81a907e61dec3c0902b0e1a43cc55b8f0d23723aca0d4c1a900b2000c76f802d089e114c091825d234e474c38387051e1a40ac82c90852372441475985950e7e1d348f5847d07c5000e201800308223bf2001c00303c61d44786840f025d078e001840f088a110c77a8e2f1e0a078c759825b05e606540cf83011d21078e0f1844b1d85078e00185df049e08a40f187070e0a4164842849507ce103c200844508863bd47748e2f1e0a43b41038e9107023aca24ac0030ea23c343568ef5092a46cc22a41e383c611560328eb28603012c1f3907283c7120c717844500061d448d981e31e1908a676a860100fa000c22a8e2f045210047748059193e112c75942299d8609fc1148eb323720c0224cce9111ae392222ac4551da9112e00185d9085e112c76a4455800611143a883008897103c378442f84ca3212161cd3f1e09078e24a812f8d5a3bd205bc0651d85021608a81e3016d000e2088efd00063acc32b8f09085e17642088efd0886103c3068ef50c5e1ab478886c71e19000e0018e490822104c2188f051bf201947618efd010a3ba402c8c9f0cae38bc78480b1025619c2042c0651d863bf404285fd05864312001c40300063acc0328ec308223bf412a8e7d006a014c4288c9f08aa1c1c7178f0520b217442258d01093204bc1478f0d0c6e021222ac4110863196477e40039cfa000c0148402885f196478240038006100e2098df88007104477e8e7d0246098420181a3032e3b5474880031d8631f43a7870b2731000e13291a900ea08c487d8ee90562176c2fb800308aa3c22201c26111aa3b0c2178ee92052100c13286951de910be13088d51d86048c32c91891e0a303c78443018d5e3c32042c6571e1101960428df900ca102c7744085810a3bf4032823d88123ba2042c0651dd2196404286571e0a0ac44148f08810b015c11e87a90e8e0212032c30100ca089e20e8df880cb0c042f480650056089c7178031024a16dc2df87c105623c143258f08844f00ac180823d08223b7c2e282270e0a1cf43b688512102321c724828f085a1dba113c5e900ca1d1c872822721323c22180c0651dfa16ec2178df900620c02217cefd0cae08f43f78ca10e7a1d0c3a390850eea31f47b090a70826159c76f8d090e9a10c4217922f08d61e4a3f7cefd060338bc2f48065047a1fbc6fc8301010b00ac2dd87050e7a021417490808fdf16ec11e87ef0e7a1db432c8f051e22104c76f803902ee1d34104828f08f619dc8718f0c8fdf1d1c8808c7d1c911f0640a909d08c51dbe09580e68de31acc77a46958d663b5232dc02d223518a60058007031d189e099819902f116ce1c381f0853700cc14d45af89fa332a1edc54707b516a62b1925e8b43054c5794551839a3f0a241c057224d118e02b88dc888300f43b7441789f2233a1fcc57714610e3e2a78482870306cc1fc431d8ab218a2105c5c5041509ee1b6827a8623110446042758b9a09d2181c627199d0bfe0198d0a85b300cc60e42d38066346215dc0331a450ae688a8d34856f1ae47e442b587364732159c36b26bd00c60188ca4854700cc188427b86f621e20ffd1b9055107f690e92570f5d07e623984a083e31bc42c0408191e61eba00dc3a10c5a489a00ac8551fbd003644f81fd03fe003400a8399265e1864000801b0102046a00fc2b91cd60ad47a4401b8036231c0f882dd103d006e0fe81f907320a9405f932f0c32369200ac00d113e07f40fc801b265e0aa47cc8381074202fc46580150576242200ac8cb017e0c7400f82d9074a0b4c13d80dd002a0ce415188911a7a33ea151c0bf03f607e445e87250e5e1f747de82ff06061d741598ea684f7207c2a6833f26e1007e15d88c68037003400f801a82371ae4983401f85b622d200dc619113e006c05f801f0546186400081fd03fe1ae413d401f9b4a242200dc89f03fa07e4152889f0c320e84484839d119a4bd44808c790fb61c0489781430a9a323c41e801b0b5e1684317401b8b4216cc3448cd4801b227c006801b003e046c0fe81f91012154448482b705523e6405f88cd0577153495988bc856f202430c8551121207ec0fe81f905de220c62c82a506c20b1c31d888b0f82196c30080a904f9007e00f889e83e30e640f8401b801a227c00d811b108a0e6435c81f082371fc442e82b70236242215bc1fd03fe0ada08dc1fb03f2222c3f187331131006e006889f03fa07e400d801f121220f408d872f0fba31e430c8f991d36233208dc54d03fa07e445e8c8f017e3f54466401f83f64b443fe401b8d72211420b400d913e006c08d83b9082e046c0fe81f905761534006861918f21f6c38088bd017e0a941ce88cb191e1fba006c1fd07720c74006801f03f20aa47cc80bf02ca232c45e872f0fba3ef433786e9219d0ade35c83a1265e1864000827b81020dfa08dc1fb070e046c15b87f103fa07fc0fc827b0d720e846a6932f054a217c30c80bf0a9600049ba937084f70e1c0fc87f110da222c49a411b84f60bb41a488268037227c1c782ed0236) (ReplayFast.packedGroup 6 0xf449578dda8ba30c8c7cc40d181a223b22e0c3a726e116fe307902c8b6f1a8c36045b58aee061c0f745958162070c6e4803b004515ae37f87e71bb9150e08381030045137629f88d3202912e636e86d08913154c36e8592863f3eac393912f063e3ef205bc573016d11fe103802307d6128222ac6831fc50f3e33b8ef2852f1a6c00140d188ca03441dc8297102615b425c429788be034414b848912210a5e06883a9052d0f3633b848a852f3ffc3c883ce81a311fc22a8c41052e119441083cd07a2117c068880e892b0eb48c2445588aa0a5c23287f288ff0a5c232880a886f1c9c8a543cf8ada11fa14bc45508be0a5c1e78c6f0c32310443088650ada125220ac5050b250f3e1e783d111ea23f42b6863d082a115a14bc3cd079e0f4421b890b11ea0a5c47e443787a60f3c1e884dd086e24842b6863d08ae15343c94437879a0f3c1e8854318f603b42a580c9086e1e0c3c6856d08b1150e1e683cf07a221bc14bc5490c3a18f42b68435052e115a26ec3cd07a224b4068891089130f341e88f390a96230a22ac455075e0f4422f84651222122440744bb8c7a461222ac45508ca204c2b883cf07a212ea25cc3cf07a2204c40584b9246512ee7da84b98c7a486a22ac571079e0f4425c845508b210563c7854b082912e6078845588aa0bc447e86dd097112561e983d10a9603248ce448787124b3a22ac455090e15c41e983d10a9a1d7c37a87d10fc612547de44b9879a0f3c77584011dc1126605281c2892b1a8c6284487890e24b2244c63d1039121e23281191041115622a83cd079e3b8c2008ed8890702940e3447f879e0f4431e845681a31874068445589c213fc2858455109215ac1e983cf0d26121c25c445589fe1414241879508fe13842b58455090f408c3f2925488ff24c42a3847e8907141427f84e10f3a120c28784550a8e24c2241c50509fe120c2b7856b124d120e3ce84e107a60f4422a89310f4611fe27083cd07a60534244445587a60f3c0b984ba88a7088c0f7444f89ea28aa225c0450045110e1f085111a0510c61839027105910be2a483d8882b0f441e986f4881b241c0e94403872a08921f9c0430e52059a0d4c03903510f8e1d48389270e14fc1dd86ab0d62481c9b343e1875a0f26322906887031514278879a860f14f41ec4301848e094c78e42f380924afa161c10b05910ade094910c801b003447142af801a1ed2149c00d121909be0068938823f003408f40d5801a0352007c00d001d097e00688b684af0034457424f801a19f211ec00d19e108a6006889a844f00341574223801a2202108c00d056d061e0068186840f003443541fb801a219a0f1c00d10b505be006816e837b00342da4023801a008a0d4c74d0b8a1be2013c5e3004d040620a824704a63932006c101001a236a080c1a902010036173800c83530a3c006419d89460fb20bbc93318e63c7c1278f2e825f14fc7cb40e58d26000a05bc46f09f21362044c3b50235021e1088ca880cb40a430b4057842a22aa02ac05b015a1bca018c0452169000e0328ec300623bf432b8f090bee0224782860d0ca200c477e80871dea101c77485dd1e22164404480031dbe015c6fc802d00aa392442881230e0e1c14848902b210a114c22793c920ee4414216854308d6119c8ce808b817e04c2044c0310861021e0188efd0cae3c240328ec300ae37e40438f050112014c8ec8e48811300c477e86ad1e1a1acc76a80651d86015c6fc805500063b7c8988e7d01123acc2eb842e811300b4149873f09e63272043c0310006015c2708d9280cb00c477e86571e1201947748659058501960328eb300ae37e40188efd0cb23c140438125024638bc724804505421124072408780623bf402b8df900063b7c01683ef083e19647828f11060e3c343578ed50b221374474847b090e12ac73e81bd0a19015e0188efd0cae19647848f051e22183420d8ef50d5a3c342e786c71afd01560188efd04c2095412f8df91d663b541e48f0d00623bf420d812e806f1b1c1fa4031844e015476a80311d86015c01b8eb30b9a09cc23187d31e11015e0188ec308aa1d3c3858749205600c476180551daa000c76f919904e639f46418f0d247a120c717405580623b0c02b80031dbe00b412580371d6601543a4874f20561c2c3bf8c89010e3bd40ca81a3033a39f47488135081a1d147748f0d214e3d842e0856707c243e4211854308fe1e7a02ac055047902160378085262101560188ec3049643c201bc0b70063015473e80031dbe00dc1348eb30b8a09bc6fc826d1daa08ec0fd84091dd201640188e2f01161c1c82c80888117000c76f802d10a2309424c408980063b7c01b82691d6617141378df908123ba402c80311c5e00b41368ed50476022c0bb8f05051e112488b876f1e121c44724405580063b7c01b826f1bf209b476a82691d6608ec04487430e16317411e4037806e3acc8be8df900063b7c02a8e7d04a6102477480590f6e088c0f18ed4806f00dc8be8df902463924038919a8113095c0444037835245f46fc80031dbe015473e803708123ba402c80830e0e40ac6418f0d0b921d020f1c74b1e1906a68be8df900aa39f40d181971daa418c748405580aa17c40018edf083a37e420c84091dea3ba42f3805920c63b5412e91d31cca3c3202ac1a923323acc11380031dbe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x155c251867b0d3108460e685e90caa122c3f28bed0d7211bc2bb85570a6e0e8427d857b19ca28ac48190d50bf21b9c10847e59fbe216c3ed87e517b9144e39387b124c1122e32a85e90af6122c2a08f970f621c9c7d592ab10a63f7c9c18bf289172f9c29d92ab0e4e1ec43e685810cee144c24546558bd22e220c5c5410ac203242119111031641c22f4c5410caa3e5c3d887271e723e540a1859f23ae17a45c5459f90ba150432a8f970f721bb43d78fa10af6167c9c184668b3f15ec371863910aa140c42f84ef0b3e21447bf485f87c62eba42ec5410bd3158c2f447e58e0220b232ac5410ac6160c3dc86ed0fc916fe90484ef0ca908462df821090b7472463891d688872a0c2218a7082431504090485981de2da242bc56324550226141808890ab0d544108ed690a720b49bf815317bd21463529366909f0fa420f484b839e2472424c35510423df23f7c7ef01ae008a03dc07b129a052c4d24847874e4b32422c35510423b2a41ec0fd132d20d60379044905303bc0788b78904f184c411c0b9085520864118820904b13bc5b5482386920cfc50a4821943a0d145c4481fa1962e843398b9a903b0bec2d290fa902f13bc4e3864f132d205627789ae90274be44d1480f9012158c2c087b90dda26a41f189b4901713bc4b0480989de13d44a647ef8fde008a403d2bf1003013420f47fb8db61fd65da864516b51fce1d487f1875a2d6a229c3b508a51fbe431906a859b006423b8e0481270d44106809305991f961d492cd17191e6e0c1879a8f9f29e42218aa68f9b13bc5f347c189ea13bc51e45a3885616ac2d186988f6f0db488a88628f6b15dc1da8faf03d6061411147a989de2a6a3d1c5031b711e7e0c192408f3b48cc4af479b82fa008a1a1c7b30686180c8f7479390c60dfa3c8c56124c11dbe03980228ccf15ec0bc870f01a105e63a780d10dba2f5c0bc89b10cce2c9a0bcc74f01a21b745eb874f0f2203440bc839b24fe1dbc4d841798f221d3c068839b136205e48bc876e8f231d3c06886dd13621e4416e8b828f231a6c2a0800310864efa0bcc1790c5a3fa405f854107b21ec43938749172105e60bc8bc30f621c9c4168b908f03036c91d83328eff08347eb82a90d8e350a3bdc43d08cd19f618d8c0b148d15be078856f232218f4827462f8c5e0b1219bc31b0cf905e6183858509ea28da002c179066e0012333c563252911e6333813d08f11dde03a87048eb718ac31281bc8e1f1b4423340d197b226c438780d113621d3c1cc875b24fe1dbe1778ae88edb401417d475b93621a6c00182dd277d1d3e4d882f117711d3617782e915810b569df82d515d11d2e961914d229e17c43fe4749871a07621e7c4ef079d1d1603481928e7f310c85847118c3236d2387ccb5164d1c36073870b8dee38c237cd00525b918de1ca854d0c3a35ac66344378e4e312a093c12714f603cc5544393872618da217c42f086e1ec237bc0c9018e2cf2068c0d117b104be37c8a6c81a304bc17889b080ab034402a46f581a21f32002c0d100091bc606886f68ddf0344377412f825e117c3788a370a9226c430e80c918f21f643c387cb147d1bc637a86f08df346445a246f58dea117c09746f5936204bc386870f0e16384c1d786f91f521bd2387c3b118f64e74087926d196a3a6c59e8ba507321c148bc882315ed1c364d8812f0e1a3e8c385857507664e748b08d0e8e1b49b45bb470ba4da2a8a378c12f13621bc422f8be08de315348a580c90c3a1cac3c387cb17d11bae208849e8d8b067c749412781de03c45bd406399da018c093412f825e1b12321c6430daa179422b412f825e1bc437547059b1e063a378c53f177217f45e546eb825e26c41788bf6825f04bc362c6eb181915ae2b586c48dd726c452384391d362ec22c6c561147d04be3788bd91362163451f9297025e311c501458d8de22f642c686eb13611be6662914b16791bae1d981cd0e0a1be41cc86ea8df31be494b8e9b16311c161cb87050506478415182a718c60a92382c6f9252e2c9a37ccb450ac61be237accb516891bc65ec853f10862d8a2c6c9b10de216345238bf5156210e45d883a70fea1d8c7d38ce1180916365ec858d0ac6183e29f860e8b1b1bc45dc41218b1a048499846f193621bc437a8c0d1562384c6068b51087249ac5d846f58dea2e0a378c9b10de22a443828a490aca384c383d29514051c161d88705050615942a0830b09ea30fa382c565164e1be627a929a8dd73fec37546f39ff61ec2378c9b115221bcc52486f114211bce4d88a910de62a445c2864f180d1bd6558864f18091bce3798fa70f5e20d2379cd1116c51bc63ad87af025e28fa118d279046201d479446b78c060e2c1a186b68d833e8481f46af876a2fbc0f5817b04451a5632292188c8315bc32080fd209e41ba33ec50d1ded19c66638655a6521f6a317c13b0c5d19461a481f08c6f482c81292608c5f01d40c746178c8a4d82307c4030c1b19549b045fd8c7a4d822f4c5830f721bb497c45df8e4e3eac2ef45e38ec61ebc3e883bb10021ac446845e1822e392a2efc0d1072a153489781d9198e04cc017870e89073e9c90b848319d9176e36e92368bb3325c62f448381a219d402d8e9b1fbe362c3ed8133029e1c040bc88bd20ea1c721e9c0ed253d0f46284848281a303442b1854107a6) (ReplayFast.packedGroup 6 0x1ec65982a884e30f9c13848b58422018c3b885411073193441c88b0915f018c8e4807b02d222ba458c95516162652457d0971cf508d635c82a5054e02d4364853680c708440319237046917868aa8116846b084403185e125ce08d2456d1c923ae0c940b245e18c9a018c785821107320f141d983c70bc2048c6fd8277100522ae85f92ac8f9f1f3c26d48a98ac248ba44dc4fb09a9175e14187df05f622a4298837e81af0d4c13f40638af60844031889b0652228c63280d70ffa01c485890bd2039035e2bd821100c6226c19488a324e6319414183990dbe42f47f18fe7203a0a9c2eb930b01ae1e6c80290b10d1a01cc27e87df09b522a628184d8914742ec38985f724e60a0c1cc86df200642f48028fe31fce4074153868d26160d4c11580d7187a13f4103879b038d226e194821100c615ec85e901d01be3fcc3da84dfa17a407414183b12452037c1cc82a70dbe40148018fe322d61f7c10f868d04ca11bc389908b2162226c039806f023614ac26f489fa62e42d4429489b87620a0c1cc835705f640143fe922926192246005820f103900c614183990061220e36486251c09220614181cd0f6a4c2c06f886d06ad21fe037904690f3000410d886f8c32351a425c677155d1ede0798a5887cb081c0e5406380c608441cc884b022e4bfc8db81cd0aee0ecc6bb83e50f6e0f04436c2a3054921a69899082909708443b880630469204631e8a0e846b0bbc11a480f8836106400b42358a8208d23f7c9f3241227ba394c46f11ed1c0e1fd85ed09b507fe31681ff1fc5111687a81d4888702e494343e5876631941ab83c084bf16748054235846a1c0c1f24235959e1cc4527406384220e6412f83c10766045c1b8836d06d608ec2bd86df0c9a3f2c233930b0c5a3f8c2ac830305560a9c05f80d7087e1114221807d0152025c20d840b04ce1fbc425855d046a018c8eb81430e51110e2bd86df04e2110c281880e84e313ec138444390d213842c287af0f623e8439384428f9f11d434c47c78bf2444a2dec041007a1282034c06900da48d2138c1e307f6181420f425f84e213ec12f4447873215dc3b8911503d606148db8863023d097e13884e10b0a1ec439387af1f4208442bd83bd069a30e4233825f0887111c95586fd16ae3ed4221444797923ed43e7425f873215dc3b8911503d606146bb91b710c6097c22382aa8533391c0918df684e308441de834d06a615ec138846f08ce474414c8117236e15dc34581ea853315ec108839906a609c4237846723a2050c8e483bd069a1dc414c80970816411426d84d70b7a149c2ae9305017e1ca62a08810853311bc8e891c90cca0f9c6ec844901be32b43458cb902ca0dfc6cd801305321f1c36f827d0c0a078a1eec7bd18861ca2138c271022e09c410883bd069a0e642bd81cd0aee119c6878d77050a02e41ee82ab054a111c019853684e308441a683530af61dc4233886900fa107413886df0c9a18b415480bf00c621ae32b8eec80c7277c3e080f100c521a62a088688caf195c77848698ed237644ef80bf0aca1c0c2c187af0f623e9c39381d903aa0d6c1c681df0336281a433c4db08ea1f7a018d01d00620a9a409c0ef1025219696082aa90c33bb41248eb88e531ca40c4485f83961d4420f485d80823ff242cd1b704bf0ecc2bb81cd03d6097c05c84c090a70a0c1cc9243203906460c88de11bda069c6f748518ee20842125cecb1bde092c75c48178b323c9a40ac53107b9204e0788b7e9023160c3d8872703a9203e3cd81c88fcb073c82b47c7a06608e426d476d8a7e14f451d470f902230ca28fc3b1073242ec389851f200a400c849909e8a3f0ec414182372176004c3b643e59086293a1eec52f20260dfa10ac7c7065640ea108c67f042208543d283dd0651085633f83e50af608544dd85bf0e1e26fa10ac67f07ca0ca43688541042a1f943988bb4842b19fc19483e5102608442bb83b5101e4cac3da81eb1dee3f6420d8419042a147c8688ae2901f0a0c1ce917f101e0854962481387ca204c2a088431321204e33f83e506521b4440a8ef70a06204a40ac4ef05ba2daa409c5410b0a1ec4393884316d62dc42a28a0a901f15dc0c084528fcb2a842df8a9a82eb16040ba87ae8c6318c48138544810302047cb45af8aae16ba3b3c76710b22a623b3c0f101e629d21f2c67f0652084417883e50a063bdc32a881487cb19fc19486d104220bc42a0880f09f60f9232ac16123ad0f9621682fd051e3bdc40484ef23920f9c1f291d68b3f205c405443582b6474203bc46f09aa01dc86e43dd885a11bc23d821105fa0a3c2bd86e907b90f961958ee107ca3ad21eed1c907ce3b841f284fb23a20cac75a43298af6119a108c2110a820ca44cf89b90b3e26ec7cb87b10e4e1e147d5937f0286475c4db84231fbe26fc1d08557255a0f7421a86190cfe40b22cfc5610a27144c95544598ac2108c22c4329891608442a089a307063c4c194856312be1d9c96743298422268c2cf84fb08de158c62a894b21aa1a4419488128bd30cfc1d481f0891715042fe42118bd2195424582110fca15047cb87b10e4e20b49bf814323ae1cc454b47e5953215942a09293105a4dfc5ee867b8286475a108c48b09f611bc32a85e9042215047cb87b10e4e3eac416937f2562050c8eb8a29120643542fc8fdf17ca)) (q (ReplayFast.packedGroup 6 0x457c22b48c189d614f42be87b11f5622dc9168a94917f01642b1853d09ea16043d78fa1152232547db48bb8216470459a48b98d36039245bc3af174d22d65b18ddd179522ce83e8a728b6f1a4c9be43e387120ea42b1938707c6178c3b28fa11f5616dc9b3489596162f720eacbe5165a20e45ee4059912a07542b1805900c6252494a89fc80b3225402c85a70a8207544ed8b0b1469225602c889503aa22cc2b185a700c64a5459048b383aa016444a85a7135522560ea8a8b075e13d42c287af1f423ffc5df44839fbe120c3e84827912a1612234d03d03f60e848028078865311a43af41d583aa0ca21edc82707b610aa0eac1d50aee156c02c48af8bfa27720eac1d5115e275a458c57b25f522be0ea853d0aca160c3d78fa11f6a2882456c34d229107560ea832891333e847d39217113205c46df4891819e254a447c5fd14d10f6e14582c6860f0414084802284672c2c5da41d5911e0754456938f0f621c9c9a582e714c50756447805903aa0a0c2bd86e710920e74183872704661a043d291651dc20f6c401c359251a3b5a1edc2fd050608ec1068fd71d6a02fc1ed81a8860f1ec418342338af621241198a9483ab15ec29e86e71122200c76b87af1f4e33b40ea921701da02fc0d0813108363bda401c3590f5e3e9c7d088991f6e09b440148ad8aca14f469787b10e4e13d49b98349115907563d787b11f4e1c9c90b819903a922b62b2853d0b021ec43dc87270dda0d2c9b948a998d209f244fcb0b1685223e4478059113e158c54a88a50bb2298a452c6b90ac60ec41cc828318aa229453f489f913e0162452d1e11147363c8b586190c5600046748d1303f60424645489f876214f444887af0f620c2c393828318b62c2c59148918aca14f4697488f8d7e01642bd86df246e48141cb86bf0c6a3c1c74d88328dab158c95286d49117193436f8f0a80b301645ae8541075a0f241d68a350f2718fc3c9487989ea13bc500486f96162d7a30ac61508550f6630e862114dd0f564f7815313cd09862b285d880b30ca41ea886f09ea193408e853d095621e4778841b080e103c20c8df51dce3b7477c80590bba00b4130910a87ab0f5408e857b076615dc3b881eb01da040c0b88497030e0ce41ec84f51115185630a837e91170094326853d0b0a1ebc3d9878d0e4606b443c8ef11152101c20c8ee71df21774130909087b314f444587af07b1222e3c68a210ac2492a437c53d10dd220631e8a7690f3210c028486f9086274c436cb0b141d21a699d8ef690b3001c4484695875a1a522dec2f10b7921461ce9258907315849d0466780c6199a15bc067056d20be08e8878901f3fcc14183b124e20e644364801874e223a3fdccad19a503060ca80c08fe3047445246518a7e0e2427a86508b6715042d9479389ea419a381c61d261d1be62fe8b568c2f2c2c5b4457f98b62cba143c13300a90a161428287085508ce1ce888b0afe08ca2f0c60315e115fe106835887ab15fc1ea8b5d0bc228d42a0861687ab14f42bf86f91086283c2b183d50b051be62bf853d0bf90f561a483d48bc30e9427a83490b0a1ee41c38ccc8aff0f842bf8b6717ba15842a087028aff14f41f086f916d213d42b0857f0f5e3e842f0470389ea05d237cc3e109ea14f45da86b58ac205d21f0ca2b141628a429e83e08cd307ec7eb45e18ac61fc43fd45d78c7e26522dec2dd05d22c222cfc9c10c462612146c429051914ae0928dec89bf1a0c2534303871a434a108d35d03b1018e1088063246e0c0c03182110af6137c9398c6507620a0c1cc86df217a228c35c8fe7203a422c08f92290b3e060c802852b0bad167e1d882830732407465686f92451137e1088063060649cc632839924fe227c1d8839921761c4c801900510e201e46a3859e86070844031857b06060ca426f8ff28607084403183031fe5167e1d8828307324074656875925b910de000886f24e10c0e108806307620e64440832884673eac21b41ff90d2005a0c2cc771edd018e10881ff18ca061408b806309fa150483d830280c7018c10881ff18ca167c2f041ff846607fc03184fb1dee150427a85bc846707fc0c280630d6a19a470382330c0617c477f46b583fe1b4419446699012381c4078ef68b7b210c4a04177900205da0ffc18503fe16f427d907a8b7b15ec0ff86df00c6202433483290d72018c10885590a8216f442c87708b7b158c2de4669830a41ea2f0c5630a8216f62c0882f116107fe0c280630b7a178433484fb0af61b7c1088399002e0ca418e90bd23ae182490981ff00861a2c38145e180c606142de88090bc219a685288b48bc3203c223ceb9048e37ba034c069088d16f64b4893d0b770eb431f84f51165111e2de80aa886f48fc21b430380c608443b8883884d718fc35a418584220e640c285e104d509c6334879284d708440c2823b00c60a3c2a083c710a220e4819826b04ca09b46fd8eb51dfe3bac2dd8c2a830b09c4108818507320c0a0c2c329042209c41de811704220d341a9857703d606148db8447115a18b431c88ae86070f041d9811684e30ca410883990af609c445a826b04ce0f041b690bd054d09c6194821100c60e642bd88b50ee215042b1864d060642f436f8fe304e2167c2c087b10e4e22dc1e0916f06d60db405f8fcb03aa050c03d8503039522de1a9834d04ca) (ReplayFast.packedGroup 6 0x231430e87031b4a33243e887db019a18f47d38701242e0a6c0f0408d81a607ec3cd808d039103e65dd804501f216241888d5f06760ac408e84bb05da2972166c0ed050d03e602285a1059a03e419d8a928c573e849198aaa8b431b9c16d864d226a2df225dc571070e0ea41a58d7b0eca18f41af84ba8b130b9c1768ac28acf1b0444c44bb8ae20e1c2a583a906964dc4400892b0ec603340998fa700aa078207cc2830ae22f341c392330c7a1f8c6bd872701f236b2240c38d23fe19dc80d4469a54639921e6cb35076a042c0bd817f117607ec8f840f9a06e03e219dcb35076a042c0bd817f08d1024e14180928653055c0ae80228127024c334431185da0b6c56a42cd85ce2ca2154c36d06d60d447e541f788d613941e641f583ea07dc3ae4287884612ea13ec7950b4109d62b3928284d34804235848084971a4c508423d8ae20ca4630420193d20cec50a41ff8a9e128a0f6c39511fd018683e80608277371492e4045808a289208fc54b0c42033c62d91f30f95021e317811a808b080402280870dba198a043c6dd243d01160228087145227ec310854b18b6033c39587870f9628aa07cc54b268d021e17389f880c3485c676813301f20012022c04508ca0a1a022c2010b1211942a9858b0b22021c20e8409082218ac02286090e821f4c2f6800307420b248068359076a273c39f824b1fd21a8c35586c71da5011614183a10d72181421b806117de0ed4086811b008a220c335875a80c30e842a9811f0c4a191c030827304da416c39f82c880c31b1c31285530c560e8435c813b04f20b24150908b230e018209dc437050608ac13482cd20b61cfc188922910aa08f49b181790bce211208fc23b07421b4c6548fe904d209cc1068c430eb220840c491131d0e3b2475b87ab0005021e2c8858b08ca154c043835910560e84141843705523fa4621908f083e40a40ff89e8810f162c232828307421ae421b808717de07b41da810d023607ac09d811f0446220c050820f0cd609f4116875a810f164423282830742204436380870e7e3f5c13a43559baa08d60018fe11de61a9c77d4087874220443638625086e021c2c8858b0506154c35c8355118634fc164822d257606f432d8475046a220a1aac437059a0f7403a80971fae0d5413f48c390aa05e434d85e700063bb43508ef290ab135c26d84750fbe470a408cca9041a2042415c6c70f8512361d086d324264922022c28319523fa4022826910550aa61d086d3055223248d982ac85531ae41f49213091a460c79082a890633c54924482ba16a0b12315c3a10c5617243694087874218ac04342cd831a06242b982cc8cb7083413ac3550f85018611d828307423fa41528fd70d8e09d41398821108a01847698ec70cb637b2408c35510423b3c32c8ecc8cc719343eb8f0a8b13080423285531a0a0e8481686250d9e1ae4408882b09fe1624203874f0d363bac00184b71d264584215866290573bdc2c985750ae61d3c34d818d000612c474948118f4a2152143c2870eaf282c1788940850f0b6c16e894684030a1c10086de850f080451c8a4b0c3a477c100830911864b9c4f18a4b1472384c3ab42019186080414389fd08ca0ba44a442879186289c1008635050e187440842878c3a48b41e58da5019a1f443ed8fa71f421c04897828713ea37744ff42879056047415891fd13a2485c6768fb5050d20460738e290192033c49f4201943e289c100926d12891f5e31f88108403287c51382010fae48b43e88fa10f1a20c46ee8a209063274c63d8a0f01da15b492547d7944e080408e87578ae218741ca922d1b4a4c943e887db019a20c47d38fa10e02485c6768fb505370a1c89742018c3a00041cc83b1050647f47f983391c260e549168da50fae02fc3ab901d101e0a944ea8201053619d480044958846125237ac1330de9232e17389fc918f05c405b48c39186231c51c8a2911960bc44a448cba3fa0b6c50648c7919a232c46382f1128923364618a1d144a0b6c8fe8a089187230c50f48cb94660bc44a748c7a4da251a461c9d711862874513861d245a0f2c6d28c5313f20bb405f8a09203227a2461c3af144228745138a1525e23ed2460c53f261d22fe0a5814d174506b602c81ad11722f0a45bcb671bba2f7245ac289004516f62de897a8a2b14542ec48a58a1a38e219bc57b066d1456310851490ef0e741418cf90aa11fde1b98365066106b640c81ac8e2713745b8470d86b621da0d6c1ad0e1a1c4c2b184eb0a7a15f43d78fa10f1a1ec43bb89ac8e27158c275853d0afa1ebc7d087b10e4e1c4a386c0590e191c4e43b835b24891c364d881790cce1c320d6c713114a06b4275855f0a7a16043d787b11f421e345da8777884618f43fb8ff4835b0ecc275855f0a7a01642c087b30e461ddc0858b3504ca05c4314916101d204c403e80a7035a22ec19c8cb68eef14f42af85810f5e3e8437e878d11862d7a2cbc59716ad1c4e452853d00b2158c38985d90b06210c59987b116da1c9c1da810b0ab62cd41418c8f0a520b143bb8b9c8e27229402c856318be1ebc3d88fa10e4e22d41328c5b164d099608583b307320a0c7f990bb0e2622ec802900310e2099465448a580b214f44528bb9116e2a22452c8bf0ac613ac29e88b70afa1ec43938843118229cc62d88a514c5230e2118ff50c7a))) (q (q (ReplayFast.packedGroup 6 0x14436a422f84da08bc142859716aa319414e459796de2d6a142c26d050a11842df428584da0a14503898d271e1ebc7d084f50ac64a6c58285970ccd0a162db826d050a16fe02c81ad141a284429e84e90d261f5c36a4285850a25042b18541252a160c4fa87af0cce3e843eb876a850b17dc14285bf131e0a142c286670af6190422a86df125e19a61778ac88c831ec439387af1f421a4c922835b22ea3fd45bc45bf8b7e263a2fbc98f09ea018c2dfc56325362c1a2dbc26d045e2d6a2c6c5a524c5162627a89f68abb22e40bc45498cd60bea299c0c9018e2c4a268d297173112f694d8b1c892b2c049048afc88a714b42294331869a0cc223fc8bd18f202fc388446388c634a450244638b7e32d450044538aaa0f9c25343e589c2471a1ebc98721b2262a1e6d29b16850ede2a0824c861f15040d74301946a1cd44ff42a1875a1e4a136c541108508be16d822f0a821be2131c4e904c5093627485b6845f08bc16d826d07520a740c0824d0d82138404c815d16be07042b083390b650a7634d93bf00050a1627a84e9142109b61dc857b0dce0a743d2828509de09b214ec54110320f8c50942858a8217f45bc426d84da161213bc5410bfa2dfa136c7af1f4248cc5af42598abe1632126c6c102ba1b040c08099038508be16d822f131d090e65788c0845f0b6c11782e5160d08fe274855f07ad08be1dc80630e9e157c2a0826304570ee4274874e840b1564316831083f700ec86141afa7024b7c3d7416789fa0f9206cc55508fd034e912867902a60c3a066c00b000e064a053c0a7019a096411f8f3e819b3cac1268f18814f3d4c79182431e6d023e7778df3034a39da045ce751cde067c6f0403588c215241d086b9011600d40e6808f05061c7c08583b50112344c03c82c51b1e03640fd85f7045601d43ad84531062146c9b5408f806a022c06681950a92029c04792e6814f022c37387a5019a06546b38bbb1a2e029a01ac08b0a920e8435c803501a60a0c8f083b11145034e045803501a624bc14e40d38a9200d404580cd032a023e14e83a1041a0d343bf878101b2034c17b808e81a70d347e5836d1f3900d606681951ace152404580350dce03340ca9065050608ba047c08f02cd00d60668195006a27c41ac8f7c814f12f45e94035819a15240458035200e02fc0ca8d67014d00d606681950a92022c3738157076e1e943408d67041a08ec17e828f0d7218640008ed71d6a034c36583150a66046c73f8035040a1cf43a187470eea06bc74987bd07da3b841428eff04ee09b43258dfb1d8a118c7854285a27e3bdc14284c0835f065c0cd8bbb17a60e1c0d740d3832a359c10683a10d9e14e4069833506e608be7eb80bf014d034e0a1892b1775023e90986830efe32340fd82f9011e1d6c117924c814f2eec68e80d28117152404580a70506073438f8089166a401492d40a797260334180808b076215241418bc51526152c185931e81172e4c18080cd079a022c053877101da4b4c5e282871799029e5b28bc505422a4a045c0cd032a0c0424a835722662d9497e83ad0db21f8c393814b071a2f145e6854b050e076c07680a701151256651818d0cd112060038164860303340ca884885530a1429b42a19f721f8c393932281a7133c5e240cd88c2152406683a1008a034c97391fb246e0f141e3836d069e1b342ae40d38a92033402280d324e63e6c154829d96ca0b5c57540d38a920e84066804509a2036414e80d305060ec493f82a7043e089e2cc90031a49034e14e854901b2034c05f83a10542120494482271e5207ac076812924f2146c3699183060112065e28a9316ca19045e642a18a9233449758a930b123eda14ec54901a602fc1d086b90c320a7415086c90d8e000424a829b076249fc855811b0a3e0ce417a810903f604fc3f288830af2467c5c9848117a5125606c80d30e0215741138f2901da04a493c830198ca1a6c899864d25d612541808e168abb2a4c975855d1f6e180c3df470186a6028c13c82810be2412420c863380ea0722246c557091916263f1872717262f141c6854b03b113462a483a1019a011493887010a92033402284d122de0d4c2c4863316c9134606680450d921b1c2c4861916ca4bac2a483a10d72055c26886338e060b5c2aec63309291346938835301463fc4098836d054a140c10785870392003c0be80b902da11bc29b855d09a2324463b87be8e070b5c52e40cd8a924e0c066470185060ec493f8853054a046c005885905f640143fe46c1a53e45fc2a1429f875e1a4c14f46699a621a6c8998e9e8cc7184c84f465b98d20a02319cad501fa2bfa315c0a50a12072a2d0d15120c60b0a24ad2eb15aa2be424a8afe81d30d5c314916101d2029c098458998ca055a2a4cb2908c22f1408f8bcc879b0d145c9433b8d064722188c39f0e4100160a4800483e7173c308863282af1a6c899800281f30cfc1d48c56819b2f145dd80f9008a03340ab81f305362acc2a487030c561f4214dc283079907ce0f985490e061f447d0923305ce2d1a0f9c2e716a5055e07c81570a921c0c3e88fa124660b6c5be415785b62e1a066c0f9008a03340ab81f305da2baa0f9c1f301270d4404941f397b618741d48dad03e5033607c80cc82af1b9431a8bff1e0d024e049815710a103361c3854b0ae20ea408e82db170e) (ReplayFast.packedGroup 6 0x20c7498257225a3b84111802502c639fc09983591dae06640aa871b08ce1dcc21683de8107009c12784ab00520bf437c80790216341c087810d076a1c141ac93150c523b5c6fd800f04ba39fc0d185f480f3020c03c8029049e157c17e86f9076a118409182831175048e0d58395024506ae0d6876d0b061ec47d581230602331c41c89fc824706b43b68a410bfa28ca041c029004e093c25582fd0df20ed472581e706b24c5476b8dfb04ba048c83f407980521c7c1274029804e0bf439e86f8804f15ec373802705fa45e437c40278af6009c17e86f90052042c23340298af61b9c1cb86df004e1f1412784ab05fa1be41da81cd1e520e0484985510052484c62291bb0ec100a62bd87c505fa1be41da824f09561b9c79483810aa2009c0418466804f15ec37382fd0df215ec0138029076a01e42aa912d0446058c1f581eb0a4a137c36f4079849e12ac18d857b0a1a0bf437c8029021e009c34d8e8b000612dc77191470bde21aa014cf29004f0bf437c8029021645e40134029872e093c25582fd0df20ed42bd80291f3a01e436f86290702020c341921324ea0cd424e84490261020e17e86f9076a093c25583810c523e7445d91e10b4215ec286831b20e63bb404182bf0cad020e77683b51f3a0e5c1619003043a196419a90e31ddd009e17e86f90052043c0f28397049e12ac1da857b0782396c98a818f004e1b7c2aa86b90d06114c7e94027849e12ac31482fd0df2043c0868397076a07342bd850d063637bc67788a70e0a0b0415e90c31de23ae40138e2480530bf437c91790051014e116860504fd00a61cb824f0abe12ac17e86f9076a15ec01483d70672438479485250dbe1a6c0b8862922c24c54341921308aa0c7407092750cda0f946458dd906e6150419a85810286396c3d980750e460b240d59151002e24f2014c24f09560c6c2bd850d05fa1be41da81dd039a0ac41eb8f291c821b7c98a8def0ed200a4141862d0ff500a602984ab22c218a483980e11cea389401480ad01fe1c5c3848083029a26ba1ebc2fd0df20e5c8c5438186e618ba127c44f05fa1be41da824f0b4e3e741328b2705c62ba2127c57b0cce093c02c89b101a205e407386f70f4a19f4452424f849e1c44068424f8cce113c17e86f9049e111c086810f098e0bf437c86e90b0a1ec43938fab08c60f5c177917907010f5e1eb860b08662732263c4fb23ae17942ff446388c61d6a24ac4190836131a1c0c6e90b0a1ec47d587270fde0e0424a874725421514562475b929e48244a64747960620e455f438192f20e044ba473d872e0ed41e245ff82b6008a263c10f021a0ed40e68281098e09fa127c24f088f1dc4227424f8676113c333824f05fa1be437485850f621c9c2bb83b5039a45e40f584c523c2111c4308eed057a09541518eaa888f10748318446898f0af410988a689831f3c26b424f85fa1be419d84e1080e10642c287af0f1a1c842b0824e88b70e5c456424f81da156435c8577072e0ed40e681eb0982131c2108425087a116c9b5824f0c7617fc15e907923c11c863d8872714422f242198b22898b150426285f5927a0ba44f244c5898a053457344c583ae0e4455c444f898a1c8439e85410bea06b422783e3149117d623084c484f70b1480290030bea09ea03cc10b076a0734141839d0ffe037468980788e7b0bf42d386f88e43131417e86f90b4e1c0a374c80910f24a5c3e044c58e7a0bf437c874f0af601643da80250aee0ed40f5842d00c607343a386e9098a138427785e50e4228b23a3c57b20a20164031855906221b9c3cb877b09823bdc995880905ca21e239ec2fd0df21d3c2bd80590f6a009421683b50e7a1ba427a84c48bcb11bc90844c58aee07ac4348ef70006131477585e50e7f1064207841b1dfe3b846fd907721ce441239ec57705fa1be41da857b00b207ac0e686b90ab20c4427a857b0dce3bdc3bd84c08e430b9c500471f89561c0e2bd86e70e051c460bc87038f4a0cda380c7b127491be613685b68deb1afc31f888a8d9725943658a6e8d9b3e5c3d887270cf6075a365d29715591ad635a895e8d93018c4df83cb130119c64c08393137519ae07e80ef1395177e27789868b630eac2d842a197da2f9c1c98b2e81eb13bc53540818b6e0a8407a82db0a8202045f4444f835a28ba07ac5b7054219ac22782db0aca16dc07a854101022fb41ca84ef27562f9c42d8bdc81eb16dc1d58565023a19c42a08a43186a160402d80f50f623eac5f688f91f8a177a227c44f05b616da227c5b7054215044268081089e16bc3e64671a52241ba150c22f0b6e0a8416d8a9c854308bc2db866b0d920b6c5508395054219c427087a902c211bc8e88a970ac64eaa338c3950d9619c454b46cb8ac60b4416b840314ca295430c80dd200d0a862a082a113b11b262db82db045e16dc33586c90b5e15043d4826a8d93016436480dd0c5a401c16d82d714a91b2616d82d114c900161c38541074e1594277926102a2464c52187b101f603dc393800503b105462a083a70aca1ebc3d88fa70e4e3e4c0f08f95268e05440a480548d8313a4068468180b61bd40eb4679815a177a335c6670b79190619481ca8bef15049c087af1f4222ca061c39126ee030c002c1d7005e00122dbc22f0b6d16fe2a0886c8b6f29cc2cbc54110dd0a16228827480a3)) (q (ReplayFast.packedGroup 6 0xbf400781f104f60e1c1d380e10aca11ec0ca8541038e0a2c1218f9309c207541d385650292178a13dc00f03e249cc13d42438aca30b43dc86ed15720d1c9a741e1801e49cc2b28b1f0a820784160858283c3003c93981f1163e15942c187b10e4e003c62d8f511765075600781610e4e1cbc3b287dd269e234419c8242838f0bb456241499f4e07840fa868081c3003c0f880e124e604740b0857b06a2028c0ea82bf05860b9c1d385650a820a2c7c98171038e13840a48b2a8587150458f82c127022ee2160c7b11f56182c5de42bfa4e61e5a0eac00f01c2028c1a881f10aca058427e85af038e05c40ea83a71f260b9c145cfa7070e178c59541d5801e49cc0f885af051615940b082bf23ae17640ea42bf98be475c596428b8f5e1ec47d38fab1f262ef47e28b1e81c303840f89309001d0a1659b898122962cb213dc67f0f49093e1f18a948457072c0e084e1269907ce4c08119165d07c601381f103e6298a102cb0b165d07ce0f8822b03e207cc2b285410b021ec43938f95268e00bc3d78fa71f2604cc09082b1113a06d20f9c27b03e30b9c0f88151804e003c9398a88818704841d383910a8215942c0919320ce290c3d787b100b61c9c1af80c3050a05420f8c2e703e21504007927316162f9a0f8c4ef0a82003c0ca83af035e15942a085810f621c9c1c88c351486016c1af80c282930e9c1ca85650b02464c52187b100b61c9c1af867903b103d605481c881c3003c07080f50b5e15743d240f581ea009c0a4880b0a8213bc0dccb0b138d052607a802712b215042b2858112fe1ec439387af1f4e00949bb80cb056226bc4028149036b2c2c90b805519d903d60dc80f5036a13bc12782ef157d06d62b284e909de4a545a540f58372009c07a82e1036906e60f88d4b037107c6694802714c506e61778ab881c3003c0708161037208140f980d103e21b248eb89b683e713a40f940e1840a06e401381f101c1081614582050543159494a42058516003c102816103e613840dc802705420d3c6aa866f17c61b2a150d29715310a2e0dc827b83e22c7a102c1f10409093e27092a10ace1c92115c4ef1649081610285410372159439882a0840b07cc0dc8027001e49cc3d441f383e606e40f889a881c303842b2895a83e706e401381f1049e34a453241f1a4e6003a0dcc00f037209ec0f9822b040a19541d384e103e225e44b383cb12e108162ef82df0409090e3378d54837309ec2a081f30aca06e42c087b10e4e3eac1a389790486259a13dc12103e70ee40f9425d8192031c533424f8aca4cf2108c387100106e62b285810f721bb40dc848726c907ce0138a4c83e3159417582df0ace0e142f1898a837315941d381f105d60e120dac4ef14b506a681481a921f5038633889be804f003c127802701b72cd40bf817b02160ed404c80a301c1009e007824f166a05fc0bd83b5253a009c1a8802d83722cd408583b5026203842d08029008e107a013c00f049e2cd40bf817b0ab6146c085802d076a15ec06d802723e203541cf86e7062207cc3674027801e093c59a817f02f6042c1da802703960574070402781b60e7c127800f166a0ed408581b52382009c09840db801e093c2b1810b005a036c8f880bf0a82160c3d887270421036e007802d0af61b8c76b83b5253a1a6c00180db0d563bda06dc00f049e00b42bd86e302160ed494e869b00062cd40da825d04f6036c45d427b864e0c5c8ca813084bb3b5c3528f0e84af04340878640849f00b41da800f253a08b645c874e840b13bc4ba402d876a3e6c007c02d040a003c2a08a1d07c6289a016c205005a0bf437c80dd0506006c02c8702840b00b406e82fd0df222c48f083b1073a0a0c35c88a281bb0374016400f805a003c06ec1230ccd003e007857b05fa1be401681ad040a1b7c91b839d050603747eb83591dae0d2427a85410aca16043798bbc801f15ec17e86f9001e00b40d682050dbe48dc11686670abe2a2454a83a90ca108b617e86f9001e00b491b828301ba3f5c4014205850608147f1862d0ba2478210ecf97154d00b601681ad00b208560918a22842711cc21a41e582462ba20d4c5fb09b500b6230802d08f60bf40f287a50426138427480d108de47241f391d71dc208541928eb51dae09440d4421383ca3bdc01681e509f61e940f3c12301a107962ae802d0af60cec36f402d8af607943738337095610b43748ef7080e1064207841b1dd63bfc7708dfb0bba00b439f41e585fa1be400791790dd216143d887210e4e13141778541161625620d5d1710f61068e1738a028333410c894403f807e4cfa0aac63d17cd048e25588b881c322d411b408385160b2a013c373232900961c8854103ad003e17e86f90af6020c0858467004e0094041800f0476093c25582fd0df20cdc1f3847b225a3b8411181a904263ad2007c2fd0df2009c0128083021a08ec12784ab066e341c1f3847b0aaa3b8427481a91dee3ad41098223001e04f4253832706461252041c2fd0df2009c012845b0476093c2af84ab076a079c38183371a0e0e04041855108c2048a041c2fd0df20ed47d785271a0e079c2af84ab0c5245841c085510246038421683e7260a38c477086112396342475a40798c0a181c0de4029a06a09ec16440258052009c12784ab05fa1be42bd807902160434087833708f6) (ReplayFast.packedGroup 6 0xe4c4d34123824614ec27788268247054c277812282a7016c1cd853b01a600b4013880b12ae19dc0a986b712a249fc35a8954835714ec0a9812082a308648b381ca81a7034c0a88541161609f4065c5410aca047415880cb0b0500962a08565045607240a18171271200920a8c02d151e034e27780d2824315940d5858081a7048402d81510af61b7c8fd802d004e29fc1c88a9514a6080c80480d3151d06d61858c3e82a30484013802d00b6150453f8a8f073619dc0a9815103b22a320a8c7af0f623e843aa86fd071629cc93f8a528243047409140f9826a064a061c1c9038214240b6405b805a016c061856301f207cc5ac9295137103e65328a99252e256a061c05b0a82030c09082e701f104ce5858984820f0e1c1d48106824715942a0858104d6032a02dc12300b611842a082050a8215942ec889481971ebc7d392170f621c9c2a08391004a4ddc06581331f4e0ebc0fa81b482632c2c5cc412380b600b4544405183a20142083c33f1125016e061805b08c20b9c1c385410aca048c3d787b10f723e9c39386ed1f263e549678171020d048e62f8f971671041e19c814307a1030e2a082e7005a223a02dc05b005a11840618a9b166209845ef40c38a82009c061872b0e4e1e1c3d881070aca160a083ca65152e033c28a40c38186048a02dc10700b604c417381c7164904c6098802705ce13bc58b4131870e15041d385650b66290c2c0833902e21ec4393914103ad041e083802d02a2150409881c70439054601384ef1509041e0168107005a1504098815083b315842be405b805a009c27084610a82016c11f85650b021ec439381d8847f2a040e38a9a83b3030c5988123a5562c42061cc5b004a2f7c0a98b9680b711842a084e1024615941d385810f721bb496684e10a8215942c087b10e4e464c1d38a4300b61ebc0ca8027070e16cc0eb81d90b6204cc0178837015a030c44b8b13162a1bbc211871d04ea189a091c02d020e1504270812282a316042b081c7154d04c63d8872725560b9c53541238706158c2f44107804e0b9c530410382da073c86340eb8afe2f72028c5550a6e109c06c402d805a048c02880eb18ca039c4d881790e1503ae0988123005a1d3c2bb818121be014407581030a821a442b1858310ae1ec439392950509040e0288131024600b43a780eb0a82009c18185770302437c34884fd08de135c1f78563253e03b494e8653074609a436c87e30fce3eac37f86c30b3e11743228459132503ae0988123005a1d3c081805180a200b41d9812318ca05e481880d080a304c40168123004e1d3c94f8051020e13f423785770302135c03981152392109c0588c232609014627e846f0aee060426b83b501d601cc0868050820f13f423785770302135c86f85f9039a1ae482e842503c64722081c5770302437c0e684fd08de135c2ab86b9099217e434c85ab085602e494f40f98bfa2612028c20723a100b6028802d08c204c406d8bc307962c9a028c55f005a14fc230802700a203e437d8b0e81f3157c29f87350c46033c3ec8787254e1bec5c640518abe14fc37d8b8a805b04c406d805101f200b459382d116c500b65ec802d177103e6230813101b601440138bc3172203e459340518262036c11f8541020615042af869309d20144168815082071a4c2748103005a090c5e7410389d21a4c1218bb481b74a7c0838103040e060427e8498805b2cd40bd817f01b60e6c8558fef005909ee5b6848b16f509a64e5899b0d2a2712131c63d0bad093e2b18b8116ea098a0a8c175164504c61278c6502a204c413482e5164904c61278c65026205444c382e71375093e0a8824f0ac609ec60084e9079909ee94b8b2484d32cc494b8be6849f04c40f8424d89d2090a0f8c8b91361054609881510ac6144c0f8802718ca267c2688b1083e3009c4ce81f116324a5c5d541f18ac6009c27181e1a5362c3a0a8c1310a7605440a9833f12550546013815105ca2c3a0a8c027133904c6098815103e231945e881510a82078413d8bc083c3054409881f10a8209340f040998ac64a741d1836b03024a7c2a0892b0b66050c27081410132070a0f8cbb7164a0b3c5b0413182a2009c06d810b0ac615045c78131017e160c813874882a3054411781c7a5561c9c38040998132150a0a8c53b0ac605440e381f104d24a4c9554151966a05ec0bf86530ac6042c06d853b02a2093c15f828b05824aac39387b118bd0b0601385d916310afe5e1828b8a764e543d8872726ae04c213dc4e904f509f61688b7884f7157c2be87af0f623e843c68777179109a66328027172107c62b1826909c607c2134c46b09c6158c013857d0f624abc5c684231715093e1348563057e009c145827b004e0a2c5d9827d165e2ccc1278b0884fb1fcc90087251f421de45da8645104909ee2b1857d04fa1ec45b3827b16110afe013828b0ca62f845998be9019e480421187250e561c9c3af87870f6241c423e857c851708bc3298b9c84fb15f40ba87b117ba2cbc13dc727240109a60138b890abe2ecc5da8269163d093e1e98694848718f436a41f18afa09f43d841e1838e31945b084ef03ab4efc02841c781b62cd4085817f02f6054606a81308293057404f81ca804f0bf401386f881c315041d581ae804f09ec0a480e1004e1504127414982a203860f082e703c2)))) (q (q (q (ReplayFast.packedGroup 6 0x42c2af826d045e00949c2802d075215040408276805b0234136802d1321042e1368541021626442fe8994805b042c017826d005a4e14389822e805b00b44fa82e51415042e2a0811d0ac609b4017822f0b061ec439382f1021503860178c55045d028e0178c65117100be0988005005e028c2db8ce513a5028e2dd802f02620eb4002854107922772017c02f0b6e159462a802f026200142df402f826204cc017854107561e4a017c0e10c9e150400281c1005e28fc37e8a1b0fc61c9c0514133800a07043278541027e05540998ba882ab4ac493b8724827f1bf450d8a3d17d64aaa099c4f104d504c62b181330cce04c413681b914bd04ce2fb81318a8207f43338131026615942c187b10e4e00942db92b1252a27d2099cfa30263306c07086670c9e0b444c2411b936a32ac4d540818102160a06ec96501ba29f2069c81301a5042e1c69348820f20b45d9410585e20b9c4c3405980b2018c01240fb804a281494b8a4081ef0fbc44d40f3905a2f1a074c1c71489037607980ef1559036e06e894281b31c9c3a440d38cd6266a056c2dd05d20bbc55a40998a36149402682f30941021e2558086811b13a42a080050d26090c510405388c200be0028059035a288c0fe8005035a00bc4ed805913c2157c62f87b10f5e1e347d0853d011900be04c8053005d026600281ad0a82026445789d8813300142a0800f035a02b404c8a1705ce27dc3ff863b26c1026600281ad143a001402c81ad01a6068c00280d3035a232c002854100b206b49c087b10e4e316c04c40d38ffe18ec2a09360815b06b400283e1000a15040d687d726c102664948a02811b1ddc4ee4053800a01642bd80530dbe499c0464053966a042c0e683b1000a01642bd8053092e009c074408d966a042c1d886df092e48dc074402f800a15040d68059011a288c2a0802e811b01640d68a11010f283c125824c80a70a0c043402f89d20eb402c81ad04b215f43d78fa102ea456436c401b9f561c9c1ca8c7903b6186405f916e800b009401780050762006c14180ac800b006c2a080050466006c012802f0a820e9c08388a1068e014c04980d915d9014e1f18b94800b006c2a08233003600bc1d38053056215040ca811d035e2c2c47080051791014e04680250742006c01780a50a8215ec2ab87970dce40b4312822902620e9c4508339068e014c56b408d8036041c2a0823280370094017808d24e60a6c2d68399240a15ec36f801b14fe2a3c5468a530cee13bc1a18790811b0094017829b15120094017829b0a8217f45464081871a1ec418287b8805f00bc2a088430b2d00be2b18081005e02942a08099075a034c31f87790fd21e2416b857d24c213845488025014a2a3c5468a5306a618ac230815f02b22a2c0468d630d29034e012839918ca3fbc16b8ae8813300941cc8a730c9a31947f782310d36174c9df8ad31e8e091c70b408189d212ac2a0830f075a0752017c541010200bc2db81c105b604c2017c081075e00bc1d7854120d218fc30b402f871a15940ca811d108e0cfc07b87630eca2004393802e8103009404c85b701a60edc04040d381a60b6c540409981f6026408d83a9020a158c1d680da8237026407d8541023613a41d6869304862da208dc3a509ba09da082ca75154206ac7ef40db96e22db406d85b9176d03ee04c83a301f60ea41d6827b253a29d207dc099004a15ec37386d10a824e043d78fa109d212ac0e3857b0dce041407d88b6820b0e940ec824e81330c3c0e385410132158c2c187af1f421b6c0aa863f0ba6036c53a4099867e4b343b18fa10ac61b6c2e9809903ad03ee274855f095615042be87af0f623e843c68777023503de2b283a7020902b62b185411a9d01862b18541036900be7d08c511f6e3e9c2b18541071a071c3a4937f03ea02b4017814700c2015602a845101f603dc3af86f1096a197c236411b96d241f45f44105867e4cb200dc28300360ec41cc927f246e49cc2ab848d0c321b1c000811b0a3e04fc08281090266081c97b857881b30e2429f85650c1a0892028c05101b107b62a390108113073404441c185fa1be209fc13f0a9106b60ca81ac82ef08ec0bb41338d72220a097c56d0c85034e14d822e804b034c0128b591645034e016802514c5032e2c187b10e4e3eac0e0405b80b615942a081330b061ebc3d88fa70e4e04bc051c67b26fd016e2a0802714c229a4536838d0d9900960518565252a032c2a083af1616009405481ec804b028c2b292950196034c284805b004a0d4c0f6c2e312e5032e23080a30aca17642a08b0b01960b445b941d98a123bda0e0c47f03d9028e051802d0ac607020dcd29512a9028e02d80d3004e15ec0ec91fb06a614242c3815f0dbe125c1cd8557076206e405141d9805a118417185630bb2295a0e0d29512b1030e65f8f048147028c14082790be24124009800700ea030a0dcd0eb04421b4a069c0d3005a06e45358541113d06e606981c7004e2c3a0d5cff90df9054e1c681aa82474e845d740d3805a034c0918153054200b4069812302a615040dc415392c24a5c5534123824607040a981d90a06009c31c83ce83b300b49348027150e159427784bc82a7048c01380d3005a076497a89570aca054a0ecc1c7134d070609180d301a2138c2af929b0abe009c0e041d78c7e22020e0c1c702a7) (ReplayFast.packedGroup 6 0x5f40ac81408123425431990fa804f009c5a740739ce637b4928926e80e3387471a81a71c6d019e1ec8a670c3e2a92010c98318de07b43108156800303b40e681d1039e000430c802100e61c54011807100ce024410d92710136260c63781ab1f4a048204dd17924e2000430c85350a46113420888a8812300840398715039e0744011936f000218641bc8367054e3fcc139875280e701cc0e781cd0121008603981cf039a0084048c3070212024404d804301aa01148c38c99182e065c660402186ce0ec41e080010c3201cc1bc81cf06ce0ec4089843724e20a9c06f82b7247a008443a80710182085c3e98752818349c406f80010c320de41b382a7039e14c4961804d02ca04ac640822101820f52110c0010cb232c2089c1d1039a044c000861900e2019c9b78c17044231bc10d80010c3214d42918983089a104444289670c3e25e2110c133048e3372095d2cb0442001c010407386ce0ec41e08073021204ac04d407386a60d3c0008619039e0744006837906ce1c54011807100e6088411282a72186086c95e8966844b0d4c1a781cf03a20034403850b0265088696592bf110a30c41248c1e840b081410ec063040507ce01281f2843338441238f40842b0d8c70641e3a27e1e840f142079dda12bc7724005800a4baa01ac005006901160028044840b00146d64203800a26ca0fec005161907d60028b8683e700144de41ed800a270a0f1c00509ed07860028b6483b700145c941d9800a2f120eac0051775071e0028bda838300145e941b9800a2fc20dac005181906be0028a92835b001454f41ab800a258a0d1c00517f1062e0028b1a830f00145cf4185800a28920bac0051495055e002898882ab00145944153800a2d4a0a7c005168d051e0028b3e827f00145a64133800a2baa098c0051811048e0028bcc824300144e4410b800a2aca083c3af0ae20c7c3f1873318a2077c34888c681f7141425240f38a160722074c591083d038612a82531865036e28291b281b337ec3628ef6816302c409492e881971c3467040af8d761af40de40a3818e032455e408d8a563882040c36122d9018e002843880c300140ab405b8bce02bc001405980b22a143398a8680b319d442540579bee3bec779931d1d81015602a818518ee3d5c3558f8680ab19bc3d38c771ee21ac47ac405380a62c0c33a8adc80a719cc33b8ae0805f0014184402d8aea1aba013c61f0c3a2cea012c005224900760029132801f0a0c1ce887700ae0a92002c01d004e003c0028062803b014c00e802d00b210bc2b1853f004a015465a8583080600bc589401d805a016421780e101b20154333810700b6007450c405b8cce13ac083402f8f6218643938fab225e22f47de8143017e19bc8f6402d80aa2e542b180e100aa0164016802f252a1622017c059005a158c02a81e0805b016406c839b0ac603842a0802d0cce00bc31684e90d263fa42c08c13017e329a017c54100aa06b49c08a190f620324017405980aa2672017c7270ff206ba012c055005a158c02d86bf0a7e009401780610246016458b402580b614fc2b180550b021ec4393912f0102041c012807b25362c5c31889f68103016c29f85630b021ec47d58fbd01021afc178881e8103016c2b180550c1e267a02dc56300aa016c01789a5252a2c5c2748666805f015427884e3005e199c06d929513ed01864d282f11735016e2a0856300aa16043d787b11f421c9c3ca805b035a023404080610ccd02062a085630b021ec439387af1f420154051929b162e020458a40a392fa10cc4d2408d975e2eb4040c84122e901867f1866f03da2e3a02dc05b00aa285202dc5410ac6160402a802d004a0a0c06c83b100c2016c53f8cd11fce2e5202dc7af0f621e143938055171626745c7818b171901560298054803b158c270801d0aaa15041f380ca803b12ac2a08563005a15ec178801d00b3311c2c1405580b60154046805909ea071c274866701a2020442d80fb129d0206074894d24d6280202cc0590d81016e029808d014600b41d8805509d2199c37484f50ac6199c085846f01e615642a086b909c200b402d81cd0aee14dc21284270b061ec4393937f02861ca425183eb03c616d4111818707f217e491a405b8ac61504040866701e64a5402d4081810224ea085c9b1252a4a3a079c1ad00b21c1c4d840a381b2001405140d981c2028e41080a2811b0154274802e80ab15042b185810f621c9c9588055011a001401689d70b4e085202ac08d023a159401682b10a820e340a981210b02053c0a387af0f6203647d08fa7075e33b490b8fb718a207d402a408d811a03cc2b185410b021ec43938fab2562405451340f3805a15ec012802f0a8230dc3d887270e9202fc0988107203a26d408580f2826300bc26e802f186e1ee437692f91779042e85e9236820f00b433383990de630da046c563011a03842a085810f621c9c9588749017e251494d843113f200b480e862d143d0386012806380c61a6c072802e811b158c04685410b021ec439392b1128a4a6c21889f9270a287a051c57b25b50236012802f011a30dc3d88727270a0bc4083408d805e158c2a085810f5e3e842d489a8810f475c89d91c881032c2c4a5402d8ac60384136802d141200be01280050ccd00b6136802d0a82021a016c0a3011a09b43ab802f011a)) (q (ReplayFast.packedGroup 6 0xdc40dd8351037e05b40e18595213506fe2a7846f246a08ac29b41bb8302140407a41b781be12ac0dd4187823a0bc40c340df801a037c16e82e9160d037e0068cd105ba19a2006c00d009f0ba417880df002a0552006c3b5253a013c0068cd10375013e1da929d0d36000c34981b680530bbc17482f1157500361da929d03760ed493d8f9b005a002c5f7810d0aea07ac94e8923023a142c22f800d0052039c02781bf2072163411a404f9f361c64208804f03660f041b2822722a248520dfd27b109e18e411a402985060e6401292370052089c074884f22c906ee08e822c836f04743a7817923f61d32095c0a9003d049e08b811500de4e72059c69301a1027e1c3840c803f07ec0fa801f0c0609dc052834f036e4e740df809f0d36117c205841d02ae26c40688179092631bc15a92a3209a48dc08b85d3024e398a04fc1f5037e06dc1a780950352027c205841d09b6097c10f9082803f06dc0fd81f5273a294c05981fb03ea02941a781b7273a06fc0dd812b0dba124c089855318de117c12492a3239e413484a9237022e007c14e412b825625e408c8b00825721f409540b383f607d4052834f036e4e74059860314a225ac08c8ada816707d40fd841d04f61a6c205845f037e06dc41f824d012a029404f834f0ae6044c14087ed09820ef41df8477102a205c0068271016603dc4198e3a84f702940fa834f036e06fc205815709b626c41778ade84ef02940fd81b7037e06ec13b869b081609ec20e815684f7153c0bc8248846719bc7d68052840f1a4c7b841f5814a027c0fd81b704f615cc22f81f503d600b41d1818721ae03b411941f584f607ec0df81bb03ea1074052845f08260ce40ca8207017e09f41d48287099e2572143c2eb1842295a13ec95b05de2952103c4ab08be081c13e895b050b032454b427d85da294a13dc0a5045909360e881cf0019092e073824c840f386c7128e270212388a0fac1f5014a092c13d874e83eb06fc052824b04fa1d3c0db81190d26000c20581f522121784103427d8e9e26a413dc3390e59092e0fd81b7037e0ce413d845f03ba09f4177824a850315cc866840b1bbd09f61a587631f423144348826a84f707ec052845f067209ec4b881a712dd09ee05282ed135109de2a78413255909ae20584da830f061c4b782d71321061e17782dd159504860908186840f081c74641218ad21a4c09041fb803a0294101405189fa01420abc15704d504de09a813682770dec09d40218c3200820bac39702e904a609481fa84eb133423c420188ca00120c2c0b907b5059619e8ad681bb08040b289ea8027004c24040d381a603720a7c14f030904b6148812c84e705e43a7927d01a10146237807721ba05f4028415782ae3a8c25b8f7080b7016c444426d85060e641d8837e84d73a847b284b11ecd09a622f80b084cb185429b4261883e117c3a8425984b21edc527425981de03c456741538ae6054a127c43f20b9093631a808700ce38a2125caef14aa15bc57842358d3608d2124c5930826454a121c1cb03220112031c1c300c508fe27983f084670bb416d8acd050e2b3a00ec11d003908be34989b0845702e43b7422981924b5a112c75925b10766237912083a707647c481d31f2107660ec86a10d5a3e020eccf8b0d463dca0e9c6a71efd07062b883af1f4e3e8490b86d924aa05c434880b70e9d03de29989a0810f0974448895c810703240638b3a80c7022c02240618856184c0414015802a0072012c3990e95005601a86df004a080c1cc920503c20f1c1a78035038e076c00a8122804b04749738224803b0894101806303b600941148185068a3a6c0a581c70d7201841ae93010382155c04387e30f1e03dc00e8ff5024503de0e6857708de048c29b856d0c7a10847fa84570d2203da043c06303b60e343938755105a074c18681d9018e19bc7f1815480c3018c0ed80250452061474d81c702960d141c6806102463ffc3f187270eaa20b49558c8f03a607640e08511018e021c681815505ea02240f0422998ca0182112c1af0406046409142218a02070a0a0c54d0281086e1c68387030d085e05d837e83330a2495480bd058a400c80286628053066401441fd8d262a420fac59d1e9507ce2c6869c83c70bfc12382d8836b052c0a68bae835706ac9c98afa8357187c30e8abc83470e3c0258fac82eb0d341964153a272164a0a7c33d03b5051e10682a7182246fc4314109890a078a06fc1f3000b06ac01a8109000a037a084c10902a605d40d1814f24661f8c7d58cab028d068e0a983b5021207343ff829b0506400c802881b10e20a0c0918185122648cc0ed87e30ff636820bac2e702a706ac0ea4109835600d40d18109006a06ac0d185a7036a05d414d82e702a505d601a81a3133205d20d5c035038e06ac0f6c12303da11840ec41ed8a9a033c0a041ab835609940aa41ab8d7e1b7c97383950356053c0fe856d264a051e23081468357048c7e287d11f4237740f041a785b612ea06fc64d01bd06867788df5033e3a3a0cbce8f1de2068476841378ea204dc896935082cb08041a08a1682af12b42578ea48117022c0ab8197034a3a2a0abcdef0336378a0a0c61d18da48b209dc379055104ae48c848282430ea409d41138ae61404244410985b607d206fc6e51e15035626685a30a6d03062a784148137) (ReplayFast.packedGroup 6 0x13e0ea812f02460b6c17381e1025a1f8c3f586ed02aa3fec1a5839d009d04be00e8035038d036e06d8005803a0014101412da4660752094c69f19c503fe23b87ec81fb07440e78022818b425c02c86731051017e4d589ad072a331c3e8878d1f42152c2118fb50c7a15b40a08ff5025e3774917875f08ae0314259805f01fe1df41fb40f58192031c59c40f3935a03f44c740cf938a033c4c540db875e0ea40d64051804218d47824015872e080c06d80150a0a014417b813706590146285839721420cb4199836b05f217541e186dd0d0d005606d805101e61d4402583ed0b960052079c33310ba090a028c0db072e03cc09b875102c24d8c8ad832f06ea0ddc101848f0a9e162c200853701ea014426a80d5002202e478b904480a301440c68923031d03d61018e0903e103ce101824301e607c206dc1292366080c06d854f00660e5c096857308de122409d8413048604dc61d80f5093504b60948ff30406036c8d9864d04c604b402884130f7504b60cb8fb3008904a610180db236631d48bc93090c9a098c022812900a2065a094c2030042036c2b98489082218d432682631f063d6c3598f74821f02cc132410d872e0d347ce820d26c60fd485c40f388de104c89b409d813a00b206ece610d4a397a032c573205201943f640b3842e14da056c1ab0185026e6a281e4811b193c0984035806a080a039c61b03c501460c69161076608042ba8d0e809f053c0ea4047883648e2017c13d21fd00a62a788ab1f59003e00e818700520a0c007802f0aea0142007c04706b200740c38029008e117c022811d009e00bc1da810f021a003c15b90b5008633ac31484ff0321013e0178047009e0074014828f030e0ed4087810d0aea117c022811d03d602b431484ff1d96023403e841d08264c4c0398ecd01363b1a046c08d00860642056c11d223a038c046409b9a3e3aa2040d145035101461da91c103dd013e06e804f05d60592027cae306822e22023c003001a00be17782f1005e046452a402f85de2bc200fc01f0d561a8c72b401f9cda1ac472c401584be0152001c01d008e007c0068015005e0d4c02781290005013e1a98c3b078e047434d85730f3e08e402790ef0152161c0798c93026a133408b8049004637642c7912a809f0d4c34d879f04720142017c01d003e0d4c1e386dd005e000c12f91a326124302017c01d003e0d4c1e386dd008e0054348804f005e0d4c1e386dd010218e499a806b041a43ac2c34081882e40cc028c0a904fd013e08e80b2805f0d4c1e386dd0f3e00bc2048416805f18e499a90490152161c1958278803f011c00e8015009e000c04d811300a2007c02b91e50251007e00e8113001a04741a7801f0c7200bc040409b803a013c072818080a3011c056801d0a9e0e640278015023a04fc2b980b708de05f404d83c106da0dbc1b8853700a203d204dc01d009e04fc20b846f016e153c00a81b308021282027c047003a005408e80ad0d36097c85b81130ea6013c817809b0f860d3c1de802f1e1d026e0568399001a04747cd83c1005e007c040c1170531013e34d81130ae6153c237804f195a117c890404f8d3611bc8fc854f022615cc29b804f06d60db41de809b01ea093c21e808081eb0e64890916f054e02d4621844a809f1a6c2b9811304be0e647cd83c121823eb40d181b302b248d41fe8270808f007400a83b11f3649ec02383c106ca0d9c1b4804f0a9e03d409f857308de14dc096825f216e43043e1412d88de15cc20b805109b240a40c291c081eb013c00e8047002a03d43e1812900061a6c208838e82533f9476986ab1de503d600e80471fe60ec493d8f9b002a04742c691130006117c05480e7011a1aac0dd40578006305435586a91dd9013e023801500ae161c1d88f9b1fe6003408e913d01ea027402740f5802a0ec47cd816d026a03d2090d08b02d9015e00e83b124f63e6c31c804707820d947f98015023a05440178ed31d62094402b913d1c5a117c05140579da605447588251038a072c8e081291cf604b47164047803a0ec493d8f9b056200541a9801f02420e641418025027e15cc40a80470c72062c0e18065002e014c02b8e7a83170e6414183b1102a0d4c0d9932709b208dc8ed883f000209b2023c12107320a0c00e83b11f3649ec1a9813f102a007c00a811d008e06cc0c581b8808f0a0c0e191372382013402382a4824300741d8927b1f3600540df812103ce163488981f508de105c200913683eb007493d813e83cf3eb409f4121837e0d4c00f801d076249ec7cd863902420054006811d1bee0a640928dc9216238b20dfc353003e00741d8927b1f3604740d9818b037218e46fb8299024a4b1c71641b983660d4c00f801d076249ec7cd801502b2057c09f8573016e097c41f90c119fa06fc14c418b803a0ec493d80150cde048409f85731a920e3a09fc11d03cd04861a9801d24f63e6c017c2ef00a50056285811d0a0600543a7821d04360814090850b0a12047428180150e9e0bc40fb81b8802b140c284850b002a0474017817905d204fc10e81f7031506de3498178830304740bc80d1078e1a6c93d835300060ec416a40df822e3762023c0472349013e98b8dd8801b013c006811d01be16f40c38181036e1d3a0ddcdef024a38920c0c575039a140494e8181253e46dc97f836106da))) (q (q (ReplayFast.packedGroup 6 0xf1c07080d30dae1f8c4c7854d05a2006c4bf40519f360dac1a780db078e0384326839700c63de47af86b30d623e147c79353266a023407987a3209218245688050803f0d3c06d8b6f022e0f1c326806302f21a6c0fd8003045e3de473484e5107a2a3a00ec34f003a098c02b80bd18ca045c0eb801f01de03c45af401f82260d3c031801f0b921a1c23a8409006d02f6096801d869e0f1c0db818b083a0d3c1e3807d0262062c1cb8f9b06d64d4c1b8836d16de045c0708c3b00c6072c0e4815d0f36007405e853708ea023434380e7065e007c086888701a632fc30e8bc1135619cc14c418b831619341a78f550d563db20c5c34f0c02015a096c6930ba5018e0968161011a018c0c5834f0f76104c0f781db16de1d120c5c0db031608b2031c063025607120c5c10b031616bc37041eb81c202340f542018e9e061406841f581b607d204cc22f0131033e06780c7019e03245a0402b86d200aa0ffc50f0b8107e62e29021041507d607281788147028c6134121a62e04820f5c05f139507a60f481eb076a46da0f7c10b02b607e20c6cfc11cca0d3c0fa41539ef6054c276814f008a3f041a787ba82a7139402f89cc8133098c84b8f8e80bb453440b92a302a1016e91b8399078a0db402d88650c96171c1e3835723ea036c0d0828f083242dc8a684110812169440b8153030a0544292868d037202640d9800304c608bc4d88e691ec63de479881ef00ba3da202dc3c7246e0d3c022841922a242dc20e840902a6063402d41fb8c7e0a720d0c1ff03f5016e02d81a083ff07fc1cc80db0762000414192290402080c8a792c284070a0c1d891e1229e1fea100c00101b60ec40ff8283245217ac30380af04da422c7f99005263107fe1cc81fb01b640741419317054a203c63f87e10ff907ee06d811683ef11bc09c405b80b6174a0b7c07302dd07d63dd933483df3a742578f3a81e710740988125014a02340c28c650152029e08b864d04c600ec3018e6301e62562040c0a9083a04c40928185011a04ac04a80a51fe618d400180210076180c0408f531ed61aac02840818102097c8f380a683db219c0df41e789a6015a0f1c1310981037695a828c803f007c06e8e50819708a43c1878b1f4e1cbc06541d9824a1b1c31a8437026207620f0c5cf205d076e23781b883b3042c0ec41d589a60152032c0b70f8e0592002c0650009027604e8004838f088400241c19c1200120dfc7ed000906e689b8004824f049c00241af89720012014c029000906b61308004834b070400241a383fe00120a9c1530009067e0d18004832f3104002411382260012060c0c10009062e918800481d303a400240fb81f60012083c107000900b60168004830f176c00241858912001205bc0b70009060620b800482e709bc002416b97de00120b2c38f000905667d6800482ab4e740024151892600120a7d3910009052e93d8004828331ec002413f98de001209dd1f9000904de15a80048267435c00241318ae60012097c4f9000904b628380048253141400241258a020012091c4ff0009042e2a780048213142c00240ff8aea0012070c6dd0009036e2328004811b117c00240878b26001203ec58f000901ee2c5800480e7154c0024037901a0012015c0050a5214842618593005600dc00285290a5e102435d86bd00f2107423290b709aa05e434981e50f92094c15d4037800a1ae429485210b261b84232845f006e01cc03e807b06a6021c00186030075021e35c82d301c2013a03dc85f0f5a1972039c005006e1ae429485210b261b84232845f00e601ec209808d1b3a02346a886b10d5636dc0438dba811b1eb49d680878d72468c12f890502c2430203dc85f185e0c8461940738d7204ac1a9870f009f000c01dc05f12f100de00285290a42164c2058401006e07241ff93ad1b3a05ac6a84037800a1ae437081950a5214bc1a78353048a40a403981e5095613640d9883b046632ec6ba8da7021236da01ad2530dd500ce4b58ae115b218dc56d402b898600ac00285290a424ee42c9402b800a14a429785210986164c0158413083a00d422f846500661ae41bb803b24a2013c19a8905006e4cd467b8cbd03564254841404f864a127c8c7403b869a1b82015c005006a130c22f80450076326c17e8cef18321cec094819f064a330c67f802b04b60904679906319bd00ae39d85c3005608243a1877521e6339c20886ad19e500d600284c308be0114232804f006a00ec64d822518320494627403b99de069460c4035800a130c22f804508ca00cc1bd840b082601ec4828087197a0a9400286b90a5e14a4290859308be34b4205804508ca0dec1b8875904d200ec43a8f17011a05e48518035151e075c2738da2811b0f7426b40878d7218d467b88330296326a03dc005008a14a4290859300660dec1be83710d7214bc112816924de00f48908019026a03fc156829302f200d4043806718cd013e00284c308ca117c290852f009e20ec64d84a300f5013e019837b06fa14a429086b90a5e08940b49121055a260c67b403582e6330a00ec409220d0016027801d000a036c01a92fa800b078437a8005003a00d4046810a81b7055400e8203006a07b40e34093902e4532027c1d5009e0b6c0f0404f803a04bc0ea804f01b6001410181af02463ed417682e70266055404992f103b5) (ReplayFast.packedGroup 6 0x107a034c0b7038217e4200911302c9019607087a4809f065c1788bb50ada18f40cb8bb30ad62d6c032835b009e1462032c63d009e4862030c7e106a9017e24f80fb08e6001e003926e80bb0e5c198405b8d262f0a02bd0530a6d014e06d810b08de01a2028c0a1012e008a027c0ed02d501360ff8210809707dc0df403581fe07a2012c05f1369008623981b88003000413693191a29007e00f8003008a01fc57d8e9b15b1007e0108003023a009407f801f1bf50096001804505de2bec56c8a570a9a4bd41d78c2915ea041c57b402180420bbc56c402181c2000c02282ef1d362bea00fc04524a2030493788bf1cfd0076572834d178e3a6c5c5400f81b6003c00e89ab130e0f2c16889cd132e0b8c070813708b625d200ec00f01b6039c041801f167632d400e8bfc803f49b41748b4f003b0384718400f801e2f7c598811f17cd003e06d8104800f06c400180a501521074003800f12d9001e0548109025607143e191b900ae025482587d4800b03fc0a240038212001c00280a5000607c2003c01d0042001c002801f01ae013404d401f800a1a6c00e801f030a0084003802b004a07340aa8141076605fc0bd80350462345440e802d057a1634025837f03960efc0e9403586a6334432d4025803a001401283530b0e013c0e4401d869e0072012c01f000a001c81a80db0402023434d8021009a009403e8035009e055c69c800304aa25b2027c07501f100d600f8185004200140e180cd00ea46ec0c985990b1a04f40ce4025800e007c0c280c10c72074a00fc007000a1a6c012834f06a600d403d801f0386074c02791bb24ca16341d8814a809f0014003803500f600941a7835302ee079201ac4010041009603d83c680430014003841f206a035c06d829703ca0bbc117401f800e06b40e9401b8b564bb200bc19900c1001e0038017000a07d200bc3c701b60d3c1a98411003e17240a78017078a006c1b2822723e9005e0a89151000a0ec400b401f878e0d4c8a8808d0822001406d86090e82006c1d883b303f6016c622813f01a2000c0a9401b878e0d4c8a88411000a036c1a7814b078a06341b2814f058e005e0018098800f1a6c002c00502260494003810b00c611bc2048411006a00dc3308164800f036c002841d002e0d3c1a98007011a0174234811318ca006c029801f034242d40d5804e8037001420e8017069e0d4c00d8007257e11a4089887b0006425a00dc5f120c643ec99381c6800f001400b8353069e11a420e808d02260494632800700421c6498b801f0036418c0d4401b88d2006c8a882c88043001c0048005002e0d4c1a78469083a0234089812518ca009483d811122a2007c001909704c63d141238e14803f014c14c803a8037040443d80c501a5005e002841d011a044c09281cb002e0634049801f0bda17c400d80430092030c8b7802080370014092801f0bda17c4089808d002e024c20e818d003645ec028401b800a049420e81cb039205f400d401f800a107409281cb039205f400f806500373fcc00d816c80cb001400b86090b9a1674092841d0122044c0468093031a1a64028c4bf0159007e00280170c121734092841d0122044c0468093031a072c0a48043003e00846ff8053009f028c71e4021897e06aa00fc09322dd005e0928005083a07240be81830396023408980170c6a04347f9816d22ae335a00bc125000a10740e4817d039602340898017000a181c0468125083a072c0e4811318ca007c28e852d04ea11d403c868701ce013c98b80c31bb20082027c02b02621e6c081828d22f2193200fc08d01ce044c0028125081200dc302841d039607240be818302e2050c046802b18ca04c434c801f0b5610ac004816d22f2006a00fc01f0042019c3f883af0ae214dc9c581df0a72033c222401f99ea14dc03e83c6802f04348de916e800b0014001808101e5001600180db003e0d3c1a98017009a044c092896d0c06013c23780051a81013e31c90971e5a094c7084017802e014400f8113024a107c1a9834f00ca013a00bc12501b6014400f8017038e044c20f834f00ca488c63281210531005e00f8125083e0d4c1a7805100ca044c029801f06a6049420f9029002d014600f8353024a0d3c08981b303b6000c027c63901b6107c814909712da180c10c401f811a0144092804f00c6072c0d6841f23664d8c00f915a80a304940f381c8809f013c09281c90396044c31c813502da012c0ea841e809f0234027401f824a072c0e4818306520e5c0158051011a007a028c1d10262107c26584d300fa015433280b2809f04940e481cb003e107c26980550cca132c0c180db0056044c098810b02c204ec0ec815f02ce16340e880dd0a6e208c05a804f01660e640289285033201aa028c13b024a07240c181670396007c20f84d300aa00ac098810b03a2132c02780db03b2037429b88231ca602ec08981610b1a319487d91c10a2e0964053404f824a07240c18167026200ac00f841f0996042c0e88537017602d409d80db09a601540ec81cb02c2044c1b091730556145c964804e803f04940e587510f8500768f0801b869e036c1e3801b003e000c0f5401b81b6006c00182628037000c06d801b0d22007200dc34f01b63e6c1d1836b16de045c1e380e10c9a0e5c0318051234635cc0a1801b1caa399c3588e5c8037)) (q (ReplayFast.packedGroup 6 0x11a016c0cd00090096078806700e1008634d801e803b4a8c00e401f800e006c091826b000e048c0ca802f081600da00ec639235a0e6c070816e80370a5c02681fc800f02340028155003a0bf40ca800701421a2c0a08197004604a40128413083a21cc068801b004237942c684ed044619248644007832a00140a080ed0082030c0aa80cb003a0bf40cb808d0046001c094802501f6400c20e80d11bca13b4864401d811a00141d9801f003a3e740028155032a04a400a80bc803b007c0028155032e065400e8129002a032c0688873083a00cc27681f30c06081a00fc01f000a0ecc7ce801f003b08ec002814101620ecc0cb8b9500520e641e080b9003900a600281970c6a20cc07b8e28803f00140a080b1032a055406580ed076602dc05f8041003e18a40918029004f00140cb823f010e009a014c005032e18d47778edb1d5e38a4279809b0071007e00480050282007c4078104803f00140cb8b950172007a003c1290216017c003868908e206e200dc68b003603ea012c077005210140c0400b8036208a002c0051172034a002c08d013e1ae403981950246038c0128005005a002c01a840b07fa022c06381f700ad00d602681950382012c054400b813e01cc35c808d01c600940918005005a0654004800b01ce031c028803d06b21a3a016c123016611bc0e08089081602d40458043012500160998005006a028c0164025813e0234012804d013e01cc0918063011a0654041808700b6043c54c8a650c7a0e8406e8e2b1fd21b1c030402d8c9a029c7158083013200b2059c04d032a033c054c23f151d029e04187f4813f020c5de80b9011a2eca026c0f9009a2f3c05980a70172023459c404d813e013407080c0813f0134059809f01c2023404a80f51c61027e02680030166027c06480a901361cbc3ee920914820a7c27980d1011a048c04a8e24819327fc86c8b48813f2d0c0538c02809b020c06f80b30192023401580f5008a313408180d302463894279800f021611bc0448421009a2f74075854b01de1c92026c3a70692027c0cd804c8207023402280b301ea0324276829f1c4a04a400740c98166023404a40b3811a044402280b307720e9c1c38349019223bc1dd8bfb02061d8a059c0b303ba044c326805b01c23c2c31f8b5e80b71fd402d41138166061c5da40b3811a044402280b317ba02e45f641118106037e0018bb48167037c0594107841a05d206fce13179d02ce0598b7f0e7243645bd810716f1014e0718088809f10a40444025809e009200ac01500a5007e00f802481b7009406d80de806b036c01a410f850a0092019c0db006503d607a8024821b036c112410983760092023c015008d00360068024820b036c093410381b60692080c015021d03fe06d824a81ef036c07b40f982320092060c015018103ce06d84a881e3097401240ef802a08f2076c0db223900c606d803081cf036c98b40e3905e009206ec0db07b9035e06d875881ab036c0bc40d381b61d3a068c0db01a1033e06d83f2819b00540c2408581b60212065c0db088103266108024818f376401240c581b64c42061c0db24a102fe06d9312817b036c98a40bb81b64ba205cd26d004902de00a911481673e8c01240ad802a0ae2055c0db002a35da054cc490049029e65a8024814b00547e940a381b642d204ec0db0155026e063802481330324012409581b6039a049c0db01c5024606d81148113005429b408785d20092041c2f1004901fe16e802480c70054043405781b6005480b8056805b00b4012405b81b6009408b864d0ece3912016c2dd16cd009600a80db011a00b402d81850049016e0918082805b036c4d480db011a00b40228349070e3fac4d6402d81b60ea402d83b9011a26ac016874f253e0b344d6402d8752491406d805b011a1f8c7d5811b00c60b6c17382ed131e25fc4b6802d0112083c10a405b81b601fc04883b900b60e1c04983ba8123036c03f809900c60d1c04a895120320b9c4bf407f81b602641588063011a26ac0d382e7068e0cfc4bf807f0121026606d82db131d01fe06d896d2032263a031c0db011a02fc4d5809900c60ea426782ed05b60ce406d810912b2263c4b6809d00fd018e06d83a7011a039c04c8759188602fc4d5854b099e4d1c17683390e561e1c4b680630c321f2c4d6409981b602fc04689ab0752133c04ac0db067e2672049c7631f421e72048c0db1339004609780108107036c0f840818216249203fc25702d500e601c81f880f704a4109407980e60aba03bc12f03b501d609781c080c70e740a3405b875e036c1d4895a80770054085801b09223812011c02305fa3a6c0da8639000605a43cc40239d362f5200ac13100462f2c06d81310a36008c13986191362034400a80ff052e2a44065805b05d206bc5934023826222e200ac0db026208b2008c10b00c604c4237802b00f201ec00a8537011a008c00880d500ed008e09a9045004602e40a0401580f601e403181cd106a4884822807501b6060412f8065011a42cc00a8165083e444c3029108802b036c208803b111a005201dc0db007501ee06d8079026204ec237806503b6056403d81d1039e008c03b8075222617b4046824300770d344178c17110a00ea03dc02b072e042c29b843b04860ef418a810e80f3058c1f481da80d711c424786970bda) (q (ReplayFast.packedGroup 5 0x334005802300020e5c1cc80950051000601580090016001c045800f00020044013808e802300140a081cd032a0aac018837301090006002800f07660f1403e802b0282073406680070012022c0c881950c6a1cdc40b8d2d08860294000808506e6085415182fa800300043fe400f805600141d98141039a033400380090322025405580d704da00c439b88171a5a4c64159400b800a05040e680cd000e002404581910216018c01583bf001e00440d1800b01110046085800507660654296846f0159003e015810b000a0ecc05b81cd000e06540088629015a458490788a6801301340098009000e06540078123011a005454780cf09e6042200ac123000e00140088068802706540b4800f011a00ac237810b00a6003c0ca8169005611bc085801300120014003808d021a015c06d83b1002d003e00d8009800a00540708007032a07340aa800f02d21a2c094808d001200ac01d819f0102035407283ff00d5003e0028155032a04d40a0806f031e00141cb8155028201bc0b983b3039a005400381950022048c0469073223e00240248091101e45e400c9061000a038431a8007052a003c86c84f31bfa2b1200cc123011a03a426984cb00fa00ac08083130632015200ac015032a03040b440158182005400c8005032a27b472d815500350066002839722ba006c00ac0c1002a06544f68005072e4554822401582460364003c015000e008400e80a1032a41cc09c8046800f01340108123000e007400a80050032007c02e834d06661fdc1b582f9041a31ac1338055010e01fc3ef82c714bd007600c80070826059400d4015800e065400e8129002a006a00ec1950186001c00e801b21fe048c135401d803a008200fc04d000a001c54784f300320544012401d809a001400f8007151e13cc00c815102460074012c059029a3a0a00ec04d000e001400c839702462a3c2798151216e009401f82f90d321f7c046801c804b42dc0038195018643fc091809d00da078c2f9808d009a001c54784f3000a00640a8801c803f01340038a8f09e60654002801902a2032c079806d0036048c26d808d03c607b485b801d902e432200cc1950042048c00c8015003e468c010812300590066026801d0042048c00f8661000e00140ca834d005e00cc34280350032056c17b807b0176041c31a8024806b11bc0858097014203f40288035037a02bc027403587f6062403a4033809a007c017902f000e00840f08ac70b364cd43238a8f09e6048c864402f809a001400e83970042048c00f800700ca038403c8a8f08b613cc0eb8f7a803b06540108123000a007c00e801508de028420981b90d16) (ReplayFast.packedGroup 2 0x400680028003023400080448007000c02680831511000e0008003011a0112000c00102460014003869b032e039406840078002048c00d4001800a00240ca8001000e022c04680dd01c600ac00580c7018a21fc136400b809a0014000808d019a03fa000c08d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29905 : (runProg 6 (evenMask 217) (s29905,get4 s29905 0) p29905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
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
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h27 h56 h60 h63 h64 h78 h80 h88 h91 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3998,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z4959,Z883,Z883⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5817 u103 103),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2628,Z6803,Z2628,Z2628⟩⟩,⟨⟨Z162,(R (R Z4268 u27 27) u91 91),Z162,Z162⟩,⟨(R Z1041 u88 88),Z5236,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2145,Z6130,Z2145,Z2145⟩,⟨Z2990,Z7245,Z2990,Z2990⟩⟩,⟨⟨Z323,Z4526,Z323,Z323⟩,⟨Z1321,(R Z5395 u103 103),Z1321,Z1321⟩,⟨Z2275,(R (R Z6342 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3337,(R (R Z7479 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z545,Z4802,Z545,Z545⟩,⟨Z1500,Z5566,Z1500,Z1500⟩,⟨(R (R Z2458 u16 16) u64 64),Z6576,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3651,(R Z7832 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,(R (R (R Z4994 u27 27) u91 91) u103 103),Z934,Z934⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨(R u56 Z2750 56),(R (R Z6935 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u100 Z183 100),Z4326,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1140,Z5266,Z1140,Z1140⟩,⟨Z2184,Z6190,Z2184,Z2184⟩,⟨(R u60 Z3054 60),Z7364,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u24 Z356 24),Z4615,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1347,(R (R Z5445 u27 27) u91 91),Z1347,Z1347⟩,⟨(R u109 Z2316 109),Z6394,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3433,Z7516,Z3433,Z3433⟩⟩,⟨⟨Z575,Z4829,Z575,Z575⟩,⟨(R u93 Z1535 93),Z5606,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6638,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4088,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,(R Z5034 u103 103),Z992,Z992⟩,⟨Z1960,Z6024,Z1960,Z1960⟩,⟨(R u56 Z2797 56),(R (R Z7075 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u14 Z249 14),(R Z4392 u103 103),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1190,Z5321,Z1190,Z1190⟩,⟨Z2219,(R (R Z6234 u16 16) u80 80),Z2219,Z2219⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7420 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z455,Z4737,Z455,Z455⟩,⟨Z1427,Z5479,Z1427,Z1427⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6444,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3491,Z7620,Z3491,Z3491⟩⟩,⟨⟨(R Z612 u80 80),(R Z4868 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5673 u27 27) u91 91),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z6676,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4219,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1008 24),Z5209,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6078,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u113 Z2921 113),Z7156,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4481 u27 27) u91 91) u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1213 24),Z5350,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2242,(R (R Z6306 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z501,Z4777,Z501,Z501⟩,⟨(R u93 Z1484 93),(R (R Z5525 u27 27) u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2384 45),Z6536,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3613,Z7730,Z3613,Z3613⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4931,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1735 u36 36),Z5719,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2587 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4006,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,(R (R Z4967 u27 27) u91 91),Z907,Z907⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5830 u103 103),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6813,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z166 u36 36),Z4280,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u93 Z1082 93),(R (R Z5247 u27 27) u91 91),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2158,Z6150,Z2158,Z2158⟩,⟨(R Z2994 u124 124),(R (R Z7298 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z332,Z4546,Z332,Z332⟩,⟨Z1328,Z5420,Z1328,Z1328⟩,⟨(R u100 Z2283 100),Z6350,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3353,(R (R Z7484 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z559 u91 91),Z4808,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1504 29),(R (R Z5587 u27 27) u91 91),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u104 Z2466 104),Z6584,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3677,(R Z7841 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4060,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z960 u27 27),Z5003,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1917 109),Z5994,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2777,(R (R Z6941 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u100 Z187 100),Z4342,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1144 u88 88),(R Z5286 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2188,Z6198,Z2188,Z2188⟩,⟨(R u60 Z3061 60),(R (R Z7400 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z380,(R Z4628 u103 103),Z380,Z380⟩,⟨Z1352,(R (R Z5449 u27 27) u91 91),Z1352,Z1352⟩,⟨(R u109 Z2320 109),Z6408,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3454,Z7550,Z3454,Z3454⟩⟩,⟨⟨Z585,(R (R Z4838 u27 27) u91 91),Z585,Z585⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5625 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2514 113),Z6648,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4099,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z996 24),Z5045,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u104 Z1966 104),Z6034,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7080 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z262 14),Z4416,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1197 u88 88),(R (R Z5328 u27 27) u91 91),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2229,Z6254,Z2229,Z2229⟩,⟨Z3198,(R (R Z7435 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R u14 Z466 14),Z4742,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u60 Z1432 60),(R Z5486 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2337 45),Z6498,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3500,(R Z7629 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R Z616 u80 80),(R Z4878 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5680 u27 27) u91 91) u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),Z6694,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4226,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1019,(R Z5214 u103 103),Z1019,Z1019⟩,⟨Z2083,Z6086,Z2083,Z2083⟩,⟨(R u113 Z2934 113),Z7168,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4492 u27 27) u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R Z5357 u27 27) u91 91),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u60 Z2248 60),(R (R Z6314 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7459 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R Z508 u78 78),Z4785,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1488 93),(R Z5534 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6548,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3619,Z7792,Z3619,Z3619⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4940 u27 27) u91 91),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u100 Z1753 100),(R Z5726 u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2591 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4016,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,Z4973,Z922,Z922⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5958,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2714 113),Z6871,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u100 Z174 100),Z4306,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 Z1107 24),(R (R Z5252 u27 27) u91 91),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2172,Z6162,Z2172,Z2172⟩,⟨Z2999,(R (R Z7305 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z347,(R Z4591 u103 103),Z347,Z347⟩,⟨Z1335,Z5432,Z1335,Z1335⟩,⟨(R u45 Z2299 45),Z6366,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3373,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z563 u91 91),Z4815,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5592 u27 27) u91 91),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u104 Z2478 104),Z6592,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3684,(R Z7852 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4065,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z983 u91 91),Z5007,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1942,Z6006,Z1942,Z1942⟩,⟨(R Z2782 u120 120),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4370,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,Z5298,Z1148,Z1148⟩,⟨Z2199,Z6210,Z2199,Z2199⟩,⟨(R u60 Z3068 60),(R (R Z7408 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4651,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1356,Z5457,Z1356,Z1356⟩,⟨(R u109 Z2324 109),Z6422,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,Z7562,Z3460,Z3460⟩⟩,⟨⟨Z593,(R (R Z4843 u27 27) u91 91),Z593,Z593⟩,⟨(R u93 Z1581 93),Z5638,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),Z6658,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3759⟩⟩,⟨⟨⟨Z88,Z4196,Z88,Z88⟩,⟨(R u24 Z1000 24),Z5195,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1993,Z6046,Z1993,Z1993⟩,⟨(R (R Z2839 u103 103) u127 127),Z7121,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z270,Z4436,Z270,Z270⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5333,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2234,Z6272,Z2234,Z2234⟩,⟨Z3208,(R (R Z7440 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R u14 Z477 14),Z4768,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1453,Z5494,Z1453,Z1453⟩,⟨(R u109 Z2357 109),Z6512,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3506,Z7716,Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4922,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5687 u27 27) u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z6704,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4248,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1029,Z5222,Z1029,Z1029⟩,⟨(R u109 Z2115 109),Z6096,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2947 60),(R (R Z7188 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z309,(R (R Z4506 u27 27) u91 91),Z309,Z309⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5365 u103 103),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2255,(R (R Z6326 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3320,(R (R Z7470 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z512,Z4790,Z512,Z512⟩,⟨(R u93 Z1492 93),Z5540,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6556,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3635,Z7821,Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4947,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1783,Z5733,Z1783,Z1783⟩,⟨(R u113 Z2605 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4024,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,Z4982,Z930,Z930⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z5972 u16 16) u80 80),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2734,(R (R Z6886 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z178,Z4318,Z178,Z178⟩,⟨Z1127,(R Z5260 u103 103),Z1127,Z1127⟩,⟨Z2179,(R (R Z6174 u16 16) u80 80),Z2179,Z2179⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),Z7318,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z351 u103 103),Z4600,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1343,Z5437,Z1343,Z1343⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6380,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3395,Z7496,Z3395,Z3395⟩⟩,⟨⟨Z568,Z4821,Z568,Z568⟩,⟨(R u93 Z1528 93),(R Z5600 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R Z6600 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4074 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z988 u91 91),Z5024,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R Z1948 u40 40),Z6016,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2786 u120 120),(R Z7021 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4378,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1158 24),(R (R Z5315 u27 27) u91 91),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2210,Z6222,Z2210,Z2210⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7416 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z441 65),Z4688,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R Z5473 u103 103),Z1413,Z1413⟩,⟨Z2329,Z6430,Z2329,Z2329⟩,⟨Z3465,Z7599,Z3465,Z3465⟩⟩,⟨⟨Z601,(R Z4851 u103 103),Z601,Z601⟩,⟨Z1606,(R (R Z5657 u27 27) u91 91),Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z6666,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4206 u27 27) u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1004,(R Z5200 u103 103),Z1004,Z1004⟩,⟨(R Z1999 u40 40),Z6064,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7126,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z285,Z4462,Z285,Z285⟩,⟨(R u24 Z1209 24),Z5343,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2238,(R (R Z6294 u16 16) u80 80),Z2238,Z2238⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7446 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z489,(R (R Z4772 u27 27) u91 91),Z489,Z489⟩,⟨(R (R Z1464 u91 91) u124 124),Z5514,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 Z2363 109),Z6524,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3569,Z7721,Z3569,Z3569⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4926,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5696 u27 27) u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4260,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1036 u88 88),Z5228,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2133,(R (R Z6110 u16 16) u80 80),Z2133,Z2133⟩,⟨Z2965,(R (R Z7198 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z317,(R Z4521 u103 103),Z317,Z317⟩,⟨(R u93 Z1287 93),Z5385,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2269,(R (R Z6334 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3328,(R (R Z7475 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z536 u27 27),Z4797,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1496 93),(R Z5559 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6564,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3642,Z7828,Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4954 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1791,Z5745,Z1791,Z1791⟩,⟨(R u113 Z2615 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4000,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z894,Z4960,Z894,Z894⟩,⟨(R u100 Z1846 100),(R Z5821 u103 103),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z6805 u64 64),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z163 u36 36),Z4270,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u93 Z1070 93),(R Z5239 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2150,Z6134,Z2150,Z2150⟩,⟨Z2991,Z7275,Z2991,Z2991⟩⟩,⟨⟨Z328,Z4528,Z328,Z328⟩,⟨Z1322,Z5401,Z1322,Z1322⟩,⟨(R u100 Z2277 100),(R (R Z6344 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3339,(R (R Z7480 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z547,Z4804,Z547,Z547⟩,⟨(R u29 Z1501 29),Z5572,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6578,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3671,Z7833,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4044,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R (R Z4996 u27 27) u91 91),Z936,Z936⟩,⟨(R u45 Z1873 45),Z5986,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2754,(R (R Z6936 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z184,Z4334,Z184,Z184⟩,⟨Z1141,Z5279,Z1141,Z1141⟩,⟨Z2185,Z6192,Z2185,Z2185⟩,⟨(R u60 Z3055 60),Z7377,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u24 Z359 24),Z4616,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1348,(R (R (R Z5446 u27 27) u91 91) u103 103),Z1348,Z1348⟩,⟨(R u109 Z2317 109),Z6396,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3434,Z7517,Z3434,Z3434⟩⟩,⟨⟨Z579,(R Z4830 u103 103),Z579,Z579⟩,⟨Z1553,Z5618,Z1553,Z1553⟩,⟨(R u113 Z2511 113),Z6640,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4092 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,Z5036,Z993,Z993⟩,⟨(R u104 Z1962 104),(R Z6026 u64 64),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z2804 63),(R (R Z7077 u16 16) u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u14 Z255 14),Z4396,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1193,Z5322,Z1193,Z1193⟩,⟨Z2222,(R (R Z6236 u16 16) u80 80),Z2222,Z2222⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7421 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z459,Z4738,Z459,Z459⟩,⟨(R u60 Z1428 60),(R Z5481 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2334 45),(R Z6446 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3495,(R Z7622 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R Z613 u80 80),Z4871,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z5674 u27 27) u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2531 49),Z6680,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4220,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1009,(R (R Z5210 u27 27) u91 91),Z1009,Z1009⟩,⟨(R u104 Z2071 104),Z6080,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u113 Z2927 113),Z7159,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4484 u27 27) u91 91) u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z5352 u27 27) u91 91),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2243,(R (R Z6308 u16 16) u80 80),Z2243,Z2243⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7454 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z505,Z4779,Z505,Z505⟩,⟨(R u93 Z1485 93),(R (R Z5526 u27 27) u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6542,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3614,Z7764,Z3614,Z3614⟩⟩,⟨⟨Z767,Z4932,Z767,Z767⟩,⟨(R Z1736 u36 36),Z5720,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2588 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4007,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,Z4968,Z908,Z908⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5838,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2682 49),Z6815,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z167 u36 36),Z4288,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u93 Z1083 93),(R (R Z5249 u27 27) u91 91),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2159,Z6154,Z2159,Z2159⟩,⟨(R Z2995 u124 124),(R (R Z7300 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z334,Z4547,Z334,Z334⟩,⟨Z1329,Z5424,Z1329,Z1329⟩,⟨(R u100 Z2286 100),Z6352,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3357,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z560,Z4811,Z560,Z560⟩,⟨(R u29 Z1505 29),(R (R Z5589 u27 27) u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u104 Z2469 104),Z6586,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3679,(R Z7842 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4061,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z968,(R Z5004 u103 103),Z968,Z968⟩,⟨(R Z1920 u103 103),Z5996,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2778,(R (R Z6942 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z188,Z4344,Z188,Z188⟩,⟨(R Z1145 u88 88),(R Z5287 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2189,Z6200,Z2189,Z2189⟩,⟨(R u60 Z3062 60),(R (R Z7404 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4632 u103 103),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1353,(R (R Z5452 u27 27) u91 91),Z1353,Z1353⟩,⟨(R u109 Z2321 109),Z6410,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3455,Z7552,Z3455,Z3455⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4840 u27 27) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5626 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R Z6652 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4114,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z997,Z5049,Z997,Z997⟩,⟨Z1969,Z6038,Z1969,Z1969⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z4422 u27 27) u91 91),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1198 u88 88),Z5329,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2230,Z6256,Z2230,Z2230⟩,⟨Z3201,(R (R Z7437 u16 16) u80 80),Z3201,Z3201⟩⟩,⟨⟨(R u14 Z471 14),(R Z4743 u103 103),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u60 Z1433 60),Z5488,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6500,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3501,Z7712,Z3501,Z3501⟩⟩,⟨⟨(R Z617 u80 80),(R Z4881 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1659,(R (R (R Z5681 u27 27) u91 91) u103 103),Z1659,Z1659⟩,⟨(R u113 Z2551 113),Z6696,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4228,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,Z5215,Z1023,Z1023⟩,⟨(R u45 Z2084 45),Z6090,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),(R Z7169 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4494 u27 27) u91 91),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u24 Z1218 24),(R (R Z5358 u27 27) u91 91),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2249,(R (R Z6316 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3317,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z509,Z4786,Z509,Z509⟩,⟨(R u93 Z1489 93),Z5535,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),Z6550,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3620,Z7818,Z3620,Z3620⟩⟩,⟨⟨(R Z773 u80 80),Z4941,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1756,(R Z5727 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2602 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4019 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,Z4977,Z923,Z923⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5962,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2719 113),(R Z6873 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z175,Z4314,Z175,Z175⟩,⟨(R u24 Z1108 24),(R (R Z5253 u27 27) u91 91),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2176,(R Z6166 u64 64),Z2176,Z2176⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4592 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1336,Z5434,Z1336,Z1336⟩,⟨(R u45 Z2302 45),Z6368,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3375,Z7490,Z3375,Z3375⟩⟩,⟨⟨(R Z564 u91 91),Z4817,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1509 29),(R (R Z5593 u27 27) u91 91),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2484 u80 80),Z6594,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4068,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z984 u91 91),Z5010,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1943,Z6008,Z1943,Z1943⟩,⟨(R Z2783 u120 120),Z6956,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4372,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1149 24),Z5305,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2203,Z6212,Z2203,Z2203⟩,⟨(R u60 Z3072 60),(R (R Z7409 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4652,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,Z5458,Z1357,Z1357⟩,⟨(R u109 Z2325 109),Z6424,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3462,(R Z7565 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z594,(R (R Z4844 u27 27) u91 91),Z594,Z594⟩,⟨(R u93 Z1582 93),(R (R Z5654 u27 27) u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),Z6660,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4198,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1001 24),(R (R Z5196 u27 27) u91 91),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1995,Z6050,Z1995,Z1995⟩,⟨(R u56 Z2841 56),Z7122,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z276,Z4442,Z276,Z276⟩,⟨(R u24 Z1206 24),Z5334,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2235,Z6278,Z2235,Z2235⟩,⟨Z3209,(R (R Z7441 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u14 Z478 14),Z4769,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1456,Z5501,Z1456,Z1456⟩,⟨(R u109 Z2358 109),Z6516,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3547,Z7718,Z3547,Z3547⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4923,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5688 u27 27) u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6708 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4254,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1030,(R (R Z5223 u27 27) u91 91),Z1030,Z1030⟩,⟨(R u109 Z2116 109),(R Z6098 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2958 60),(R (R Z7191 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z310,(R (R Z4508 u27 27) u91 91),Z310,Z310⟩,⟨(R u24 Z1222 24),Z5368,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u60 Z2258 60),(R (R Z6328 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3321,(R (R Z7471 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z519,(R Z4791 u103 103),Z519,Z519⟩,⟨(R u93 Z1493 93),(R Z5551 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6558,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3637,(R Z7822 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4950,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1787 u36 36),Z5736,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2612 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4028,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,(R Z4983 u103 103),Z931,Z931⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5974,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2743,(R (R Z6902 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R u100 Z180 100),Z4320,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1128,Z5261,Z1128,Z1128⟩,⟨Z2180,(R (R Z6176 u16 16) u80 80),Z2180,Z2180⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),Z7323,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),Z4602,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1344,Z5438,Z1344,Z1344⟩,⟨(R u109 Z2313 109),Z6382,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3417,Z7498,Z3417,Z3417⟩⟩,⟨⟨Z569,Z4824,Z569,Z569⟩,⟨(R u93 Z1530 93),Z5601,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),Z6630,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4076 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,Z5027,Z989,Z989⟩,⟨(R u104 Z1951 104),Z6018,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2787,Z7022,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z239 65),Z4386,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z5316,Z1167,Z1167⟩,⟨Z2211,Z6224,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7417 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z446 65),Z4734,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1424,Z5474,Z1424,Z1424⟩,⟨(R u45 Z2330 45),Z6434,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3467,Z7603,Z3467,Z3467⟩⟩,⟨⟨Z605,Z4852,Z605,Z605⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5658 u27 27) u91 91),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6668,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4208 u27 27) u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1005,Z5201,Z1005,Z1005⟩,⟨(R Z2001 u40 40),Z6066,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z7152,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z286,(R (R Z4470 u27 27) u91 91),Z286,Z286⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5344 u103 103),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2239,(R (R Z6296 u16 16) u80 80),Z2239,Z2239⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7448 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z495,Z4773,Z495,Z495⟩,⟨(R u29 Z1468 29),(R (R Z5521 u27 27) u91 91),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2381 u78 78),Z6528,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3570,Z7723,Z3570,Z3570⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4928,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5700 u27 27) u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R (R Z6733 u16 16) u80 80),Z2575,Z2575⟩,Z3878⟩⟩,⟨⟨⟨Z139,Z4262,Z139,Z139⟩,⟨(R Z1037 u88 88),Z5229,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2136,Z6114,Z2136,Z2136⟩,⟨Z2978,(R (R Z7199 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z318,(R Z4522 u103 103),Z318,Z318⟩,⟨(R Z1304 u91 91),Z5388,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u100 Z2270 100),(R (R Z6336 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3331,(R (R Z7476 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z539,Z4799,Z539,Z539⟩,⟨(R u93 Z1497 93),(R Z5560 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R Z6566 u64 64),Z2435,Z2435⟩,⟨Z3644,(R Z7829 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4955,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1799 100),(R Z5789 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2616 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4001 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z904,Z4964,Z904,Z904⟩,⟨(R u100 Z1848 100),(R Z5823 u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2664 100),Z6809,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R Z164 u36 36),Z4272,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u93 Z1076 93),Z5240,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2151,Z6142,Z2151,Z2151⟩,⟨Z2992,(R Z7291 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z329,Z4534,Z329,Z329⟩,⟨Z1323,Z5418,Z1323,Z1323⟩,⟨(R u100 Z2279 100),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3351,(R (R Z7481 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z551,(R Z4805 u103 103),Z551,Z551⟩,⟨(R u29 Z1502 29),Z5575,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6580,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3672,Z7838,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z35,Z4054,Z35,Z35⟩,⟨(R Z958 u27 27),(R (R Z4997 u27 27) u91 91),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u109 Z1905 109),Z5988,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,(R (R Z6939 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u100 Z185 100),Z4336,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1142 u88 88),Z5283,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2186,Z6194,Z2186,Z2186⟩,⟨(R u60 Z3056 60),Z7386,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4624 u103 103),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1349,(R (R Z5447 u27 27) u91 91),Z1349,Z1349⟩,⟨(R u109 Z2318 109),(R Z6398 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3451,Z7532,Z3451,Z3451⟩⟩,⟨⟨Z580,Z4831,Z580,Z580⟩,⟨(R u29 Z1555 29),Z5619,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z6642,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z994 24),Z5040,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u104 Z1963 104),(R Z6028 u64 64),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2807 63),(R (R Z7078 u16 16) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u14 Z256 14),Z4401,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1195 u88 88),Z5325,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2224,Z6238,Z2224,Z2224⟩,⟨(R Z3183 u61 61),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u14 Z460 14),(R (R Z4739 u27 27) u91 91),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u60 Z1429 60),(R Z5482 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2335 45),(R Z6448 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3496,Z7627,Z3496,Z3496⟩⟩,⟨⟨(R Z614 u80 80),Z4874,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5675 u27 27) u91 91),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z6690,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4223 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1017,Z5211,Z1017,Z1017⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6082,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2928 113),Z7161,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z296,(R (R Z4486 u27 27) u91 91),Z296,Z296⟩,⟨(R u24 Z1215 24),(R (R Z5354 u27 27) u91 91),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u60 Z2245 60),(R (R Z6310 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7455 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R Z506 u78 78),Z4782,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1486 93),(R (R Z5527 u27 27) u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z6544,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3615,Z7776,Z3615,Z3615⟩⟩,⟨⟨Z768,Z4937,Z768,Z768⟩,⟨Z1737,Z5723,Z1737,Z1737⟩,⟨(R u49 Z2589 49),Z6766,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z920,Z4970,Z920,Z920⟩,⟨(R u100 Z1852 100),Z5855,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2708 113),(R Z6817 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z172,Z4292,Z172,Z172⟩,⟨(R u93 Z1088 93),(R (R (R Z5250 u27 27) u91 91) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2170,Z6156,Z2170,Z2170⟩,⟨(R Z2996 u124 124),(R (R Z7301 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z340,Z4548,Z340,Z340⟩,⟨Z1330,Z5426,Z1330,Z1330⟩,⟨(R Z2291 u124 124),Z6358,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3359,(R (R Z7486 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z561 u91 91),Z4813,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R (R Z5590 u27 27) u91 91) u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u104 Z2472 104),Z6588,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3680,(R Z7845 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4062,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,Z5005,Z969,Z969⟩,⟨Z1924,Z6002,Z1924,Z1924⟩,⟨Z2780,(R (R Z6943 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z195 1),Z4362,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,(R Z5290 u103 103),Z1146,Z1146⟩,⟨Z2197,Z6206,Z2197,Z2197⟩,⟨(R u60 Z3066 60),(R (R Z7405 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4643 u103 103),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1354,Z5455,Z1354,Z1354⟩,⟨(R u109 Z2322 109),Z6414,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3456,Z7554,Z3456,Z3456⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4841 u27 27) u91 91) u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5630 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2516 113),Z6654,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z998,Z5193,Z998,Z998⟩,⟨Z1975,(R (R Z6042 u16 16) u80 80),Z1975,Z1975⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7082,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z265 14),Z4426,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1199 u88 88),Z5331,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2231,Z6258,Z2231,Z2231⟩,⟨Z3206,(R (R Z7438 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨(R u14 Z472 14),Z4744,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1450,Z5489,Z1450,Z1450⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6508,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3503,Z7713,Z3503,Z3503⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4887,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5682 u27 27) u91 91) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6698 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4246,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1024,Z5216,Z1024,Z1024⟩,⟨Z2107,Z6092,Z2107,Z2107⟩,⟨Z2942,Z7170,Z2942,Z2942⟩⟩,⟨⟨Z300,(R (R Z4495 u27 27) u91 91),Z300,Z300⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z5361 u27 27) u91 91),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u60 Z2252 60),(R (R Z6322 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3318,(R (R Z7468 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4787 u27 27) u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1490 93),Z5536,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6552,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3632,Z7819,Z3632,Z3632⟩⟩,⟨⟨(R Z774 u80 80),(R Z4944 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1763,(R Z5730 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2603 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4020 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R (R Z4979 u27 27) u91 91),Z926,Z926⟩,⟨(R u100 Z1858 100),Z5966,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2726 113),Z6878,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u100 Z176 100),Z4316,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u24 Z1111 24),(R (R Z5256 u27 27) u91 91),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2177,Z6170,Z2177,Z2177⟩,⟨(R u60 Z3007 60),Z7311,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z349 u103 103),Z4594,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1337,(R Z5435 u103 103),Z1337,Z1337⟩,⟨(R u45 Z2303 45),Z6374,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3382,Z7494,Z3382,Z3382⟩⟩,⟨⟨Z565,(R Z4818 u103 103),Z565,Z565⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5596 u27 27) u91 91),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2490 49),Z6596,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4070,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R Z5021 u103 103),Z985,Z985⟩,⟨(R Z1945 u40 40),Z6010,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2784 u120 120),Z6987,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4374 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1154 24),Z5313,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2205,Z6218,Z2205,Z2205⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4656,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,Z5459,Z1358,Z1358⟩,⟨(R u109 Z2326 109),Z6426,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3463,Z7582,Z3463,Z3463⟩⟩,⟨⟨Z595,(R (R Z4847 u27 27) u91 91),Z595,Z595⟩,⟨(R u93 Z1593 93),(R (R (R Z5655 u27 27) u91 91) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),Z6662,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4200,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1002 24),Z5197,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1996,Z6058,Z1996,Z1996⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7124,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z277,Z4448,Z277,Z277⟩,⟨(R u24 Z1207 24),Z5335,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2236,Z6282,Z2236,Z2236⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7442 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z483,Z4770,Z483,Z483⟩,⟨(R (R Z1462 u91 91) u124 124),Z5510,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 Z2360 109),Z6518,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3564,Z7719,Z3564,Z3564⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4924,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5691 u27 27) u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6710 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4256,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1031,Z5224,Z1031,Z1031⟩,⟨(R u109 Z2121 109),Z6102,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2959 60),(R (R Z7195 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z314,Z4519,Z314,Z314⟩,⟨Z1254,Z5383,Z1254,Z1254⟩,⟨(R u60 Z2261 60),(R (R Z6330 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3323,(R (R Z7472 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z521,Z4792,Z521,Z521⟩,⟨(R u93 Z1494 93),Z5552,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z6560,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3639,Z7823,Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4952,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1788 u36 36),Z5738,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2613 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4032,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,(R (R Z4991 u27 27) u91 91),Z932,Z932⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5976,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u56 Z2748 56),Z6912,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z181,(R (R Z4321 u27 27) u91 91),Z181,Z181⟩,⟨Z1131,Z5262,Z1131,Z1131⟩,⟨Z2182,Z6178,Z2182,Z2182⟩,⟨(R (R Z3049 u91 91) u124 124),Z7330,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z353,Z4604,Z353,Z353⟩,⟨Z1345,Z5441,Z1345,Z1345⟩,⟨(R u109 Z2314 109),Z6386,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3424,Z7499,Z3424,Z3424⟩⟩,⟨⟨Z573,(R (R Z4826 u27 27) u91 91),Z573,Z573⟩,⟨(R u93 Z1531 93),Z5602,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z6632,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z990 24),(R Z5029 u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u104 Z1953 104),Z6020,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u63 (R u56 Z2795 56) 63),Z7028,(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨Z244,Z4388,Z244,Z244⟩,⟨Z1186,Z5318,Z1186,Z1186⟩,⟨Z2212,Z6228,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7418 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z447 65),Z4735,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1425,Z5475,Z1425,Z1425⟩,⟨(R u45 Z2331 45),Z6438,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3488,Z7612,Z3488,Z3488⟩⟩,⟨⟨Z607,Z4854,Z607,Z607⟩,⟨Z1639,(R (R Z5661 u27 27) u91 91),Z1639,Z1639⟩,⟨(R u49 Z2528 49),(R Z6672 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4210,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1006 24),Z5203,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z2002 u40 40),Z6068,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2895 49),Z7154,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z289,(R (R Z4472 u27 27) u91 91),Z289,Z289⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5345,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2240,(R (R Z6298 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3306,(R (R Z7449 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z499,Z4775,Z499,Z499⟩,⟨(R u29 Z1473 29),(R (R Z5523 u27 27) u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R Z6532 u64 64),Z2382,Z2382⟩,⟨Z3589,Z7724,Z3589,Z3589⟩⟩,⟨⟨Z724,(R Z4929 u103 103),Z724,Z724⟩,⟨Z1712,(R Z5717 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2578 49),Z6734,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3879⟩⟩,⟨⟨⟨Z141,(R (R Z4265 u27 27) u91 91),Z141,Z141⟩,⟨(R Z1038 u88 88),Z5233,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2138,Z6118,Z2138,Z2138⟩,⟨Z2979,(R (R Z7200 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z320,(R Z4523 u103 103),Z320,Z320⟩,⟨Z1307,(R Z5390 u103 103),Z1307,Z1307⟩,⟨Z2272,(R (R Z6338 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3333,(R (R Z7477 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z542,Z4800,Z542,Z542⟩,⟨(R u93 Z1498 93),(R Z5561 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6568 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3645,Z7830,Z3645,Z3645⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4957,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1800 100),Z5800,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2617 113),Z6799,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4002 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z906,Z4966,Z906,Z906⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5826 u103 103),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u100 Z2670 100),Z6811,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R Z165 u36 36),Z4278,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u93 Z1077 93),Z5245,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨(R Z2993 u124 124),(R (R Z7296 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z331,Z4536,Z331,Z331⟩,⟨Z1327,(R (R Z5419 u27 27) u91 91),Z1327,Z1327⟩,⟨Z2281,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2281,Z2281⟩,⟨Z3352,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z556,Z4806,Z556,Z556⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5579,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6582,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3675,Z7840,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4058,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z959,(R (R Z5000 u27 27) u91 91),Z959,Z959⟩,⟨(R u109 Z1906 109),Z5990,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R (R Z6940 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u100 Z186 100),(R Z4340 u103 103),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1143 u88 88),(R Z5285 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2187,Z6196,Z2187,Z2187⟩,⟨(R u60 Z3060 60),(R (R Z7398 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4627 u103 103),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1351,(R (R Z5448 u27 27) u91 91),Z1351,Z1351⟩,⟨(R u109 Z2319 109),Z6406,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3452,Z7537,Z3452,Z3452⟩⟩,⟨⟨Z581,Z4836,Z581,Z581⟩,⟨(R u29 Z1556 29),Z5623,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),Z6644,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4096,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z995 24),Z5042,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u104 Z1964 104),Z6030,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7079 u16 16) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z261 14),Z4414,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1196 u88 88),Z5327,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2225,Z6242,Z2225,Z2225⟩,⟨Z3195,(R (R Z7434 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u14 Z465 14),Z4740,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u60 Z1431 60),(R Z5483 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6494,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3498,Z7628,Z3498,Z3498⟩⟩,⟨⟨Z615,(R Z4876 u103 103),Z615,Z615⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5678 u27 27) u91 91),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z6692,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4224 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,Z5213,Z1018,Z1018⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z6084,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u113 Z2933 113),Z7167,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4490 u27 27) u91 91),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z5356 u27 27) u91 91),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2246,(R (R Z6312 u16 16) u80 80),Z2246,Z2246⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7457 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z507 u78 78),Z4784,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1487 93),Z5533,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2393 45),Z6546,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3618,Z7785,Z3618,Z3618⟩⟩,⟨⟨(R Z771 u80 80),Z4939,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u100 Z1749 100),(R Z5725 u103 103),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2590 49),Z6770,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4015,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,(R Z4971 u103 103),Z921,Z921⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5954,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u113 Z2713 113),Z6834,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z173,Z4296,Z173,Z173⟩,⟨Z1095,(R (R Z5251 u27 27) u91 91),Z1095,Z1095⟩,⟨Z2171,Z6158,Z2171,Z2171⟩,⟨(R Z2998 u124 124),(R (R Z7303 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z343,(R Z4590 u103 103),Z343,Z343⟩,⟨Z1333,(R (R Z5431 u27 27) u91 91),Z1333,Z1333⟩,⟨(R u45 Z2297 45),Z6362,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3372,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4814 u27 27) u91 91),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1507 29),(R (R Z5591 u27 27) u91 91),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u104 Z2475 104),Z6590,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3682,Z7849,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4064,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z972,Z5006,Z972,Z972⟩,⟨Z1931,Z6004,Z1931,Z1931⟩,⟨(R Z2781 u120 120),(R (R Z6944 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u1 Z201 1),Z4364,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1147 u88 88),Z5296,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2198,Z6208,Z2198,Z2198⟩,⟨(R u60 Z3067 60),(R (R Z7406 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4644 u103 103),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1355,(R Z5456 u103 103),Z1355,Z1355⟩,⟨(R u109 Z2323 109),Z6416,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3458,(R Z7556 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4842 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5636,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2517 113),Z6656,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3758⟩⟩,⟨⟨⟨Z87,Z4194,Z87,Z87⟩,⟨Z999,Z5194,Z999,Z999⟩,⟨Z1990,(R (R Z6044 u16 16) u80 80),Z1990,Z1990⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7106 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z267 14),Z4428,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u24 Z1203 24),(R Z5332 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2232,Z6270,Z2232,Z2232⟩,⟨Z3207,(R (R Z7439 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u14 Z476 14),Z4749,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1451,Z5492,Z1451,Z1451⟩,⟨(R u109 Z2356 109),Z6510,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3505,Z7715,Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4921,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5685 u27 27) u91 91) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6700 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4247,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1025,Z5220,Z1025,Z1025⟩,⟨(R u109 Z2110 109),Z6094,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,(R (R Z7173 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z308,(R (R Z4496 u27 27) u91 91),Z308,Z308⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5364,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u60 Z2254 60),(R (R Z6324 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3319,(R (R Z7469 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z511 u78 78),Z4788,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1491 93),Z5537,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2397 45),Z6554,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3633,Z7820,Z3633,Z3633⟩⟩,⟨⟨Z776,Z4945,Z776,Z776⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4022,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z927,Z4980,Z927,Z927⟩,⟨(R u100 Z1860 100),(R (R Z5970 u16 16) u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2731,Z6879,Z2731,Z2731⟩⟩,⟨⟨(R u100 Z177 100),Z4317,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1114,Z5259,Z1114,Z1114⟩,⟨Z2178,Z6172,Z2178,Z2178⟩,⟨(R (R Z3046 u124 124) u127 127),Z7313,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z350 u103 103),Z4596,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1342,Z5436,Z1342,Z1342⟩,⟨(R u45 Z2306 45),Z6378,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3385,Z7495,Z3385,Z3385⟩⟩,⟨⟨Z567,Z4819,Z567,Z567⟩,⟨(R u93 Z1527 93),Z5599,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R Z6598 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4072,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z986 u91 91),Z5023,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1946 u40 40),Z6014,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2785,Z7017,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4376 u27 27) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1155 24),Z5314,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2209,Z6220,Z2209,Z2209⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7412 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4666,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,Z5462,Z1359,Z1359⟩,⟨(R u109 Z2328 109),Z6428,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3464,Z7583,Z3464,Z3464⟩⟩,⟨⟨Z599,Z4850,Z599,Z599⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5656 u27 27) u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2524 49),Z6664,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4202,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1003,Z5199,Z1003,Z1003⟩,⟨(R Z1998 u40 40),Z6062,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7125,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z283,Z4452,Z283,Z283⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z5340 u27 27) u91 91),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2237,Z6284,Z2237,Z2237⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z488,Z4771,Z488,Z488⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5513 u103 103),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2361 109),Z6520,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3566,Z7720,Z3566,Z3566⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4925 u27 27) u91 91),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5693 u27 27) u91 91),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6712 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4258,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,(R Z5227 u103 103),Z1035,Z1035⟩,⟨(R u109 Z2122 109),Z6106,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2962 60),(R (R Z7197 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z315,Z4520,Z315,Z315⟩,⟨(R u93 Z1286 93),Z5384,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2264 u36 36),(R (R Z6332 u16 16) u80 80),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3327,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z525,Z4793,Z525,Z525⟩,⟨(R u93 Z1495 93),Z5553,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),Z6562,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3641,Z7824,Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4953,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1789 u36 36),Z5741,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2614 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R (R Z4993 u27 27) u91 91),Z933,Z933⟩,⟨(R u100 Z1868 100),Z5978,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u56 Z2749 56),(R (R Z6932 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z4322 u27 27) u91 91),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1139,Z5263,Z1139,Z1139⟩,⟨Z2183,Z6182,Z2183,Z2183⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z7351,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z354,Z4614,Z354,Z354⟩,⟨Z1346,(R (R Z5443 u27 27) u91 91),Z1346,Z1346⟩,⟨(R u109 Z2315 109),Z6390,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3427,(R Z7500 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z574,Z4827,Z574,Z574⟩,⟨(R u93 Z1533 93),Z5603,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),Z6636,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z991,(R Z5030 u103 103),Z991,Z991⟩,⟨(R u104 Z1954 104),Z6022,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7069 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z247,(R Z4390 u103 103),Z247,Z247⟩,⟨Z1187,Z5320,Z1187,Z1187⟩,⟨Z2214,(R Z6232 u64 64),Z2214,Z2214⟩,⟨Z3158,(R (R Z7419 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z452 65),Z4736,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1426 60),Z5476,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2332 45),Z6442,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3489,Z7618,Z3489,Z3489⟩⟩,⟨⟨Z611,Z4857,Z611,Z611⟩,⟨Z1645,(R (R (R Z5672 u27 27) u91 91) u103 103),Z1645,Z1645⟩,⟨(R u49 Z2529 49),Z6674,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4218,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1007 24),Z5208,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6074,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u49 Z2907 49),Z7155,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z292,(R (R Z4478 u27 27) u91 91),Z292,Z292⟩,⟨(R u24 Z1212 24),Z5346,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2241,(R (R Z6300 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7451 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z500,(R Z4776 u103 103),Z500,Z500⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R Z5524 u27 27) u91 91) u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2383 45),Z6534,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3591,Z7728,Z3591,Z3591⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4930,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1734 u36 36),Z5718,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2579 49),Z6735,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3880⟩⟩,⟨⟨⟨Z158,(R (R Z4266 u27 27) u91 91),Z158,Z158⟩,⟨(R Z1040 u88 88),(R (R Z5235 u27 27) u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2144,Z6126,Z2144,Z2144⟩,⟨Z2989,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2989,Z2989⟩⟩,⟨⟨Z321,(R Z4524 u103 103),Z321,Z321⟩,⟨Z1311,(R Z5392 u103 103),Z1311,Z1311⟩,⟨(R u100 Z2273 100),(R (R Z6340 u16 16) u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3335,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z543,(R (R Z4801 u27 27) u91 91),Z543,Z543⟩,⟨(R u93 Z1499 93),(R Z5564 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6574,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3649,(R Z7831 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4958 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1817 u103 103),Z5809,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2626,Z6801,Z2626,Z2626⟩,Z3996⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29905 ok29905)
